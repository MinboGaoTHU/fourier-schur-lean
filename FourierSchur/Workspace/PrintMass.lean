import FourierSchur.Workspace.PrintDraw
import FourierSchur.PulseCircuits.RegisterLoadingFrontTM
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.CircuitAssembly.DyadicBinary
import FourierSchur.CircuitAssembly.Budget
import FourierSchur.TensorPowers.Depth
import FourierSchur.SchurTransform.LabelConversion
import FourierSchur.Recursion.RecursiveTransformIntervals
import FourierSchur.CollectiveSwaps.Outer
import FourierSchur.CollectiveSwaps.WideBranches

-- Main Space Print Mass
section

/-! A quadratic bound in the size of the ordinary recursion tree.
Accumulating wire offsets costs at most the sum of the binary lengths
on the path. Every node is counted with its full multiplicity. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.MainSpacePrint.Loop
open EffectiveLibraryBits A2TM TMList
open RecursionNodePrint (mass mass_single mass_nil mass_append sweep first spread empty freeze)
variable {l r : List Entry} {k n : ℕ}

theorem size_add (x y : ℕ) : EffectiveLibraryBits.size (x+y) ≤ EffectiveLibraryBits.size x + EffectiveLibraryBits.size y := by
  apply TMRequest.size_bound
  rw [pow_add]
  exact lt_of_lt_of_le (show x+y < (x+1)*(y+1) by nlinarith [Nat.zero_le (x*y)])
    (Nat.mul_le_mul (TMRequest.value_lt x) (TMRequest.value_lt y))

theorem mass_turn (l : List Entry) : mass (turn l) = mass l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [show x::l = [x]++l from rfl,turn_append,mass_append,mass_append,ih,
      show turn [x] = [flip x] from rfl,mass_single,mass_single,add_comm]
    rcases x with ⟨e,b,p⟩
    simp only [flip,size_pair,size_bool]

theorem mass_shift (p : ℕ) (l : List Entry) :
    mass (l.map (offset p)) ≤ mass l + 2*EffectiveLibraryBits.size p*l.length := by
  induction l with
  | nil => simp [mass_nil]
  | cons x l ih =>
    rw [show x::l = [x]++l from rfl,List.map_append,mass_append,mass_append,List.map_cons,List.map_nil,
      mass_single,mass_single,List.length_append,List.length_singleton,mul_add,mul_one]
    rcases x with ⟨e,b,t⟩
    simp only [offset,size_pair]
    have := size_add p t
    omega

def Room (n : ℕ) (l : List Entry) : Prop := l.length ≤ n ∧ mass l ≤ n^2

theorem Room.one (x : Entry) : Room (mass [x]) [x] := by
  rw [Room,mass_single,List.length_singleton]
  exact ⟨by omega,Nat.le_self_pow (by decide) _⟩

theorem Room.empty (n : ℕ) : Room n [] := ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem Room.mono (h : Room n l) (hk : n ≤ k) : Room k l :=
  ⟨h.1.trans hk,h.2.trans (Nat.pow_le_pow_left hk _)⟩

theorem Room.append (h : Room n l) (h' : Room k r) : Room (n+k) (l++r) := by
  rw [Room,List.length_append,mass_append]
  exact ⟨Nat.add_le_add h.1 h'.1,(Nat.add_le_add h.2 h'.2).trans (by nlinarith [Nat.zero_le (n*k)])⟩

theorem Room.place (h : Room n l) (x : Entry) :
    Room (mass [x]+n) (insert x.2.2 x.2.1 l) := by
  have hb : Room n (order x.2.1 l) := by
    rw [order]
    split
    · refine ⟨?_,(mass_turn _).le.trans h.2⟩
      simpa only [turn,List.length_map,List.length_reverse] using h.1
    · exact h
  have hp : EffectiveLibraryBits.size x.2.2 ≤ mass [x] := by
    rcases x with ⟨e,b,t⟩
    simp only [mass_single,size_pair]
    omega
  rw [Room,insert,List.length_map]
  refine ⟨hb.1.trans (Nat.le_add_left _ _), (mass_shift _ _).trans ?_⟩
  exact (Nat.add_le_add hb.2
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp) hb.1)).trans (by nlinarith)

variable (F : Recipe) (L : ℕ)

def cost (f : ℕ → ℕ → ℕ → ℕ) (x : Entry) :=
  if x.1.1 then f x.1.2.1.val x.1.2.2.1.val x.1.2.2.2.1.val else 0

def paid (f : ℕ → ℕ → ℕ → ℕ) (l : List Entry) := (l.map (cost f)).sum

theorem unfold_all (d : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (l : List Entry)
    (h : ∀ x ∈ l, x.1.1 = true →
      Room (cost f x) (run F L d x.1.2.1.val x.1.2.2.1.val x.1.2.2.2.1.val)) :
    Room (mass l + paid f l) (sweep (step F L) d l) := by
  induction l with
  | nil => rw [empty]; exact Room.empty _
  | cons x l ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have he : Room (mass [x] + cost f x) (sweep (step F L) d [x]) := by
      by_cases hx : x.1.1
      · cases d with
        | zero => exact (Room.one x).mono (Nat.le_add_right ..)
        | succ d =>
          rw [expand F L d x hx]
          exact (h x List.mem_cons_self hx).place x
      · rw [literal F L d x hx]
        exact (Room.one x).mono (Nat.le_add_right ..)
    rw [show x::l = [x]++l from rfl,spread,mass_append,show paid f ([x]++l) =
      cost f x + paid f l from List.sum_cons]
    exact (he.append ht).mono (by omega)

end FourierSchur.MainSpacePrint.Loop

end
end

-- Interaction Layer General Reverse
section

/-! The adjoint takes the same slot requests in reverse order.
The inverse bound applies to arbitrary superpositions of the output
columns of the specified map. -/
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open scoped Classical

def Both (V : Family) (lib : Library) (H M d w D L G R e : ℕ)
    (A h δ : ℝ) (v : Σ n, Circuit n) : Prop :=
  let B := M*L^e
  let t := Real.exp (-Real.pi*h)
  let ε := Real.exp (-A*L)
  (∃ l, Trace V lib H M d D B (cap M D L e) v l ∧
    Trace V lib H M d D B (cap M D L e) ⟨v.1,dagger v.2⟩ l.reverse) ∧
  Calls V lib H M d D G B δ v ∧
  v.2.length ≤ B*(1+R) ∧ (dagger v.2).length ≤ B*(1+R) ∧
  ∀ hd : 1 ≤ d,
    let x := Order.column (M:=M) (w:=w) hd
    PortAction v.2 (x 1) (x t) ε ∧ PortAction (dagger v.2) (x t) (x 1) ε

theorem Physical.both {V : Family} {lib : Library} {H M d w D L G R e : ℕ}
    {A h δ : ℝ} {v : Σ n, Circuit n}
    (hv : Physical V lib H M d w D L G R e A h δ v) :
    Both V lib H M d w D L G R e A h δ v := by
  obtain ⟨⟨l,tr⟩,hc,hb,ha⟩ := hv
  refine ⟨⟨l,tr,tr.dagger⟩,hc,hb,?_,fun hd => ⟨ha hd,(ha hd).symm⟩⟩
  rw [dagger_cost]
  exact hb

end FourierSchur.InteractionLayerGeneral

end
end

-- Main Tensor Actual Node
section

/-! Attach the binary segmentation plan to the actual dimensional ledger
of a local Fourier circuit, retaining the gate certificate and errors.
This statement does not identify the existing dense word's interval size
with that of the rescheduled node. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainTensor
open Model QueryPhysical RecursionNode
open RowHalvingPrint (Token)
open MainPhysical (at_node childPrice childAccuracy joinBank)
open TransformReduction (Machine Resources ChildSupply degree)
open TransformReduction.Local (tokens ledger box)
open Recursion (Node weight)
open GateBounds (narrow)
open LabelConversion (digits)
variable {V T : Machine} {table : ℕ → ℕ → ℕ → Library} {K e m W b : ℕ} {p B : ℝ}

def coverage (Y : Node m W B) (p : ℝ) (b : ℕ) : Prop :=
  ∀ calls tensors : List (ℕ × ℕ), List.ofFn Y.d = calls.map Prod.fst →
    List.ofFn Y.a = tensors.map Prod.fst →
    let s := binarySegment m W (compression p b)
    let zs := dispatch W s calls tensors
    Y.work p (compression p b) + (zs.map (fun z => allowance p b z.1 z.2.1)).sum ≤
      allowance p b m W ∧
    (zs.map (fun z => weight p z.1 z.2.1)).sum ≤ 3*weight p m W/4 ∧
    ∀ z ∈ zs, 2 ≤ z.1 ∧ z.1 < m ∧ 1 ≤ z.2.1 ∧ z.2.1 ≤ z.1 ∧
      ∀ R : ℕ, Nat.clog 2 m ≤ R →
        (∀ k ∈ calls, digits k.2 ≤ depthBits R m + (2*R+8)) →
        (∀ k ∈ tensors, Nat.clog 2 k.1 ≤ R ∧ k.2 ≤ depthBits R m) →
        2*z.1 ≤ m ∧ digits z.2.2 ≤ depthBits R z.1 ∧ depthBits R z.1 ≤ totalBits R

theorem covered (Y : Node m W B) (hp : 0 < p) (hm : 2 ≤ m) (hw : 1 ≤ W)
    (hb : 2 ≤ b) (hB : B = (b:ℝ)) : coverage Y p b := by
  subst B
  intro calls tensors hc ht s zs
  obtain ⟨hx,hd⟩ := compression_valid hp hb
  have he : s = Recursion.segmentSize (Recursion.radius m W) (compression p b) :=
    binary_segment_eq _ _ _
  refine ⟨keyed_step Y hp hm hw hb hc ht,?_,?_⟩
  · unfold zs
    rw [he]
    exact dispatch_budget Y hp hx hd hc ht
  intro z hz
  have ht' := hz
  unfold zs at ht'
  rw [he] at ht'
  obtain ⟨hl,hu,hw₁,hw₂⟩ := dispatch_strict Y hm hw hx hc ht ht'
  refine ⟨hl,hu,hw₁,hw₂,?_⟩
  intro R hm' hd' ht₀
  have hX : 1 < compression p b := by exact_mod_cast hx
  exact precision_descent Y hm hX hm' hc hd' ht₀ hz

def actual_cover (V T : Machine) (table : ℕ → ℕ → ℕ → Library)
    (K e : ℕ) (p : ℝ) : Prop :=
  ∃ (J q : ℝ) (c : ℕ), 0 < J ∧ 0 < q ∧
  ∀ a : ℝ, 0 < a → let A := ⌈a⌉₊
  ∀ {L m W : ℕ}, 1000+64*(A:ℝ) ≤ L → K ≤ L^2 →
    2 ≤ m → 1 ≤ W → W ≤ m → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    let g := childPrice J q L A
    let r := degree c e 0
    let lib := joinBank table (L^2)
    ∃ (ts : Token → List ℕ) (Y : Node m W ((L:ℝ)^r)),
      Resources V T lib L m W A e ts c r ∧
      List.ofFn Y.d = copies 22 (capacities L m W) ∧
      List.ofFn Y.a = copies 22 ((tokens L m W A).flatMap (ledger ts)) ∧
      coverage Y p (L^r) ∧
      ChildSupply L m W A g (fun _ => childAccuracy L A) ∧
      (narrow Main.data m W).both
        (m*(L:ℝ)^c + 22*((tokens L m W A).map (fun x => ((box T L x).length:ℝ))).sum +
          22*invoice g (fourierChildren L m W)) (Real.exp (-a*L))

theorem cover_node (hp : 0 < p) (h : at_node V T table K e) : actual_cover V T table K e p := by
  obtain ⟨J,q,c,hJ,hq,h⟩ := h
  refine ⟨J,q,c,hJ,hq,?_⟩
  intro a ha A L m W haL hK hm hw hw' hm' he g r lib
  obtain ⟨ts,Y,hf,hd,ht,hs,hgate⟩ := h a ha haL hK hw hw' hm' he
  have hL : 2 ≤ L := by
    exact_mod_cast (show (2:ℝ) ≤ L by linarith [Nat.cast_nonneg (α:=ℝ) A])
  have hb : 2 ≤ L^r :=
    hL.trans (Nat.le_self_pow (by unfold r degree; omega) _)
  exact ⟨ts,Y,hf,hd,ht,covered Y hp hm hw hb (Nat.cast_pow _ _).symm,hs,hgate⟩

end FourierSchur.MainTensor

end
end

-- Main Space Print Scan
section

/-! Prefix offsets for the opening, middle and closing markers of a
rectangle split. A marker releases the previous child, emits a local
program, and reserves a fresh initial block for the next child. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.MainSpacePrint.Loop
open EffectiveLibraryBits A2TM TMList
open RecursionNodePrint (mass mass_append mass_single mass_nil single_fast append_fast)
open EffectiveLibraryBinary (nat_sub)
open SmallUniform (nplus)
open Polynomial (X eval_X eval_add eval_one eval_mul eval_ofNat)

abbrev Marker := ℕ × ℕ × Rows Entry
abbrev Located := ℕ × Rows Entry
abbrev Result := ℕ × Rows Located
abbrev TapeState := Rows Marker × Result

def move (r : Result) (z : Marker) : Result :=
  (r.1-z.1+z.2.1,Rows.mk (r.2.vals ++ [(r.1-z.1,z.2.2)]))

def firstMarker (z : Rows Marker) := z.vals[0]?.getD (0,0,Rows.mk [])
def advance (s : TapeState) : TapeState :=
  (Rows.mk (s.1.vals.drop 1),move s.2 (firstMarker s.1))
def initial (l : List Marker) : TapeState := (Rows.mk l,0,Rows.mk [])
def readout (l : List Marker) := (l.foldl move (0,Rows.mk [])).2.vals

theorem advance_cons (x : Marker) (l : List Marker) (r : Result) :
    advance (Rows.mk (x::l),r) = (Rows.mk l,move r x) := rfl

theorem advance_all (l : List Marker) (r : Result) :
    advance^[l.length] (Rows.mk l,r) = (Rows.mk [],l.foldl move r) := by
  induction l generalizing r with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons,Function.iterate_succ_apply,advance_cons,ih,List.foldl_cons]

def remaining (s : TapeState) := mass s.1.vals + EffectiveLibraryBits.size s.2.1
def produced (s : TapeState) := mass s.2.2.vals

theorem advance_size (x : Marker) (l : List Marker) (r : Result) :
    let s : TapeState := (Rows.mk (x::l),r)
    remaining (advance s) ≤ remaining s ∧
      produced (advance s) ≤ produced s + (4*remaining s+1) := by
  intro s
  rw [show advance s = (Rows.mk l,move r x) from rfl]
  obtain ⟨b,c,t⟩ := x
  have h := (size_add (r.1-b) c).trans (Nat.add_le_add_right
    (TMRequest.size_mono (Nat.sub_le _ b)) _)
  have he := TMRequest.size_mono (Nat.sub_le r.1 b)
  simp only [remaining,produced,s,move,show (b,c,t)::l = [(b,c,t)]++l from rfl,
    mass_append,mass_single,size_pair]
  constructor <;> omega

theorem next_size (s : TapeState) (h : s.1.vals ≠ []) :
    remaining (advance s) ≤ remaining s ∧
      produced (advance s) ≤ produced s + (4*remaining s+1) := by
  obtain ⟨⟨l⟩,r⟩ := s
  cases l with
  | nil => exact (h rfl).elim
  | cons x l => exact advance_size x l r

theorem iter_size (l : List Marker) (k : ℕ) (hk : k ≤ l.length) :
    let s := advance^[k] (initial l)
    s.1.vals = l.drop k ∧ remaining s ≤ mass l ∧ produced s ≤ k*(4*mass l+1) := by
  induction k with
  | zero => exact ⟨rfl,by exact le_rfl,by simp [produced,initial,mass_nil]⟩
  | succ k ih =>
    intro s
    let t := advance^[k] (initial l)
    obtain ⟨e,h₁,h₂⟩ := ih (by omega)
    change t.1.vals = _ at e
    have h : t.1.vals ≠ [] := by
      intro h
      have he := congrArg List.length e
      rw [h,List.length_nil,List.length_drop] at he
      omega
    have hb := next_size t h
    have es : s = advance t := Function.iterate_succ_apply' _ _ _
    rw [es]
    refine ⟨?_,hb.1.trans h₁,hb.2.trans ?_⟩
    · change t.1.vals.drop 1 = _
      rw [e,List.drop_drop]
    · rw [Nat.succ_mul k (4*mass l+1)]
      exact Nat.add_le_add h₂ (Nat.add_le_add_right (Nat.mul_le_mul_left _ h₁) _)

attribute [local irreducible] EffectiveLibraryBits.Fast
theorem advance_fast : Fast advance := by
  have i := fast_id (α:=TapeState)
  have hx : Fast (fun s : TapeState => firstMarker s.1) :=
    (fast_get ((0,0,Rows.mk []) : Marker)).comp (i.fst.pair (fast_const []))
  have hs := nat_sub.comp (i.snd.fst.pair hx.fst)
  have ha := fast_append.comp (i.snd.snd.pair (fast_singleton.comp (hs.pair hx.snd.snd)))
  exact (fast_drop.comp (i.fst.pair (fast_const [false]))).pair
    ((nplus hs hx.snd.fst).pair ha)

theorem bound_length (l : List Marker) : l.length ≤ mass l := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    rw [List.length_cons,show x::l = [x]++l from rfl,mass_append,mass_single]
    omega

theorem readout_fast : Fast (fun q : Rows Marker => Rows.mk (readout q.vals)) := by
  have hi : Fast (fun q : Rows Marker => initial q.vals) := fast_id.pair (fast_const _)
  have h := EffectiveLibraryBits.iterate fast_length hi advance_fast
    (2*X+1+1+X*(4*X+1)) (by
      intro l k hk
      rw [List.length_replicate] at hk
      obtain ⟨_,ha,hb⟩ := iter_size l.vals k hk
      have hc := hb.trans (Nat.mul_le_mul_right _ (hk.trans (bound_length _)))
      generalize advance^[k] (initial l.vals) = t at ha hc ⊢
      obtain ⟨r,a,p⟩ := t
      simp only [remaining,produced] at ha hc
      simp only [size_pair,eval_add,eval_mul,eval_ofNat,eval_X,eval_one]
      change EffectiveLibraryBits.size r + EffectiveLibraryBits.size a ≤ EffectiveLibraryBits.size l at ha
      change EffectiveLibraryBits.size p ≤ EffectiveLibraryBits.size l * (4*EffectiveLibraryBits.size l+1) at hc
      omega)
  simpa only [List.length_replicate,initial,advance_all,readout] using h.snd.snd

def placed (l : List Marker) :=
  (readout l).flatMap (fun p => insert p.1 false p.2.vals)

theorem placed_fast {α : Type} [Data α] {l : α → List Marker}
    (hl : Fast (fun i => Rows.mk (l i))) :
    Fast (fun i => Rows.mk (placed (l i))) := by
  have h := fast_id (α:=α × Located)
  have hc := insert_fast h.snd.fst (fast_const false)
    (l:=fun i : α × Located => i.2.2.vals) h.snd.snd
  exact (fast_flatMap hc).comp (fast_id.pair (readout_fast.comp hl))

end FourierSchur.MainSpacePrint.Loop

end
end

-- Main Space Print Tree
section

/-! The time bound for printing the routed recursion is output-sensitive.
A single auxiliary traversal of the call tree pays for all intermediate
frontiers, even when a child is referenced in several orientations. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainSpacePrint.Loop
open EffectiveLibraryBits A2TM TMList
open RecursionNodePrint (Job line line_fast line_valid forest_next usable usable_fast child_usable
  sweep sweep_fast mass mass_append mass_nil single_fast append_fast)
open RecursionNode (fourierChildren)

def key (x : Entry) := (x.1.2.1.val,x.1.2.2.1.val,x.1.2.2.2.1.val)
def refs (l : List Entry) := l.flatMap (fun x => if x.1.1 then [key x] else [])

def Proper (F : Recipe) : Prop := ∀ {L m w : ℕ}, usable L m w → ∀ a : ℕ,
  (refs (F L m w a)).Perm ((fourierChildren L m w).map (fun i => (i.1,i.2,a+7)))

theorem paid_refs (f : ℕ → ℕ → ℕ → ℕ) (l : List Entry) :
    paid f l = ((refs l).map (fun i => f i.1 i.2.1 i.2.2)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change cost f x + paid f l = _
    rw [ih]
    cases h : x.1.1 <;> simp [refs,h,key,cost]

def panel (F : Recipe) (L : ℕ) (z : Job) :=
  [child z.1.val z.2.1.val z.2.2.1.val] ++ F L z.1.val z.2.1.val z.2.2.1.val

def budget (F : Recipe) (L d m w a : ℕ) := (line L d m w a).flatMap (panel F L)
def reserve (F : Recipe) (L d m w a : ℕ) := mass (budget F L d m w a)

variable {F : Recipe} {L m w : ℕ}

theorem flat_sum {α : Type} (l : List α) (g : α → List Entry) :
    mass (l.flatMap g) = (l.map (fun i => mass (g i))).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons,mass_append,ih,List.map_cons,List.sum_cons]

theorem reserve_next (hp : Proper F) (hu : usable L m w) (d a : ℕ) :
    reserve F L (d+1) m w a = mass [child m w a] + mass (F L m w a) +
      paid (reserve F L d) (F L m w a) := by
  have hb : budget F L (d+1) m w a =
      ([child m w a] ++ F L m w a) ++
      (fourierChildren L m w).flatMap (fun i => budget F L d i.1 i.2 (a+7)) := by
    rw [budget,line_valid hu,forest_next hu,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.flatMap_assoc]
    refine congrArg (List.append _) ?_
    apply List.flatMap_congr
    intro i hi
    rw [budget,line_valid (child_usable hu hi).1]
  rw [reserve,hb,mass_append,mass_append,flat_sum,paid_refs,
    ((hp hu a).map (fun i => reserve F L d i.1 i.2.1 i.2.2)).sum_eq,List.map_map]
  rfl

theorem bounded (hp : Proper F) (hu : usable L m w) (d a k : ℕ) (hk : k ≤ d) :
    Room (reserve F L d m w a) (run F L k m w a) := by
  induction d generalizing m w a k with
  | zero =>
    obtain rfl : k = 0 := by omega
    rw [reserve,budget,line_valid hu]
    change Room (mass (([child m w a] ++ F L m w a) ++ [])) [child m w a]
    rw [List.append_nil,mass_append]
    exact (Room.one _).mono (Nat.le_add_right ..)
  | succ d ih =>
    rw [reserve_next hp hu]
    cases k with
    | zero => exact (Room.one _).mono ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
    | succ k =>
      rw [run_succ]
      refine (unfold_all F L k (reserve F L d) (F L m w a) ?_).mono (by omega)
      intro x hx he
      have hm : key x ∈ refs (F L m w a) :=
        List.mem_flatMap.mpr ⟨x,hx,by simp [he]⟩
      obtain ⟨i,hi,eq⟩ := List.mem_map.mp ((hp hu a).mem_iff.mp hm)
      have hu' : usable L x.1.2.1.val x.1.2.2.1.val := by
        have h₁ := congrArg Prod.fst eq
        have h₂ := congrArg (fun z => z.2.1) eq
        change i.1 = x.1.2.1.val at h₁
        change i.2 = x.1.2.2.1.val at h₂
        rw [← h₁,← h₂]
        exact (child_usable hu hi).1
      rw [cost,if_pos he]
      exact ih hu' _ k (by omega)

def seed (L m w a : ℕ) := if usable L m w then [child m w a] else []
def script (F : Recipe) (L d m w a : ℕ) := sweep (step F L) d (seed L m w a)

section
variable {α : Type} [Data α] {l n v a d : α → ℕ}

theorem budget_fast (h : Local F) (hl : Small l) (hd : Small d) (hn : Small n)
    (hv : Small v) (ha : Small a) :
    Fast (fun i => Rows.mk (budget F (l i) (d i) (n i) (v i) (a i))) := by
  have j := fast_id (α:=α × Job)
  have x := Small.of_fast j.snd.fst
  have y := Small.of_fast j.snd.snd.fst
  have z := Small.of_fast j.snd.snd.snd.fst
  have hp : Fast (fun i : α × Job => Rows.mk (panel F (l i.1) i.2)) :=
    append_fast (single_fast (child_fast x y z)) (h (hl.comp j.fst) x y z)
  exact (fast_flatMap hp).comp (fast_id.pair (line_fast hl hd hn hv ha))

theorem script_fast (h : Local F) (hp : Proper F) (hl : Small l) (hd : Small d)
    (hn : Small n) (hv : Small v) (ha : Small a) :
    Fast (fun i => Rows.mk (script F (l i) (d i) (n i) (v i) (a i))) := by
  have hs : Fast (fun i => Rows.mk (seed (l i) (n i) (v i) (a i))) := by
    simp only [seed,apply_ite Rows.mk]
    exact (usable_fast hl hn.binary hv.binary).branch
      (single_fast (child_fast hn hv ha)) (fast_const (Rows.mk []))
  obtain ⟨P,hP⟩ := EffectiveLibraryTime.Writes.output_bound (budget_fast h hl hd hn hv ha)
  have j := fast_id (α:=α × Entry)
  refine sweep_fast (d:=d) (start:=fun i => seed (l i) (n i) (v i) (a i))
    (g:=fun i => step F (l i)) hd hs (step_fast h (hl.comp j.fst) j.snd) (P^2) ?_
  intro i k hk
  rw [Polynomial.eval_pow]
  unfold seed
  split
  next hu => exact (bounded hp hu (d i) (a i) k hk).2.trans (Nat.pow_le_pow_left (hP i) _)
  next => rw [RecursionNodePrint.empty,mass_nil]; exact Nat.zero_le _

end
end FourierSchur.MainSpacePrint.Loop

end
end

-- Main Space Print Catalog
section

/-! One physical dispatcher for all ordinary subcircuits. Prefixes
0 through 4 address the direct Fourier, permutation, row extension,
terminal encoding and Hodge programs. Other prefixes are available to
the orientation and register-handling programs. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.MainSpacePrint.Catalog
open EffectiveLibraryBits SmallUniform
open RecursiveTransform (select selector)
open TransformReduction (Machine)
open InteractionLayerNext (Printed)

def bank : Machine := fun i => ⟨rawWidth i,rawCapacity i⟩

theorem bank_printed : Printed bank :=
  ⟨rawWidth_fast,rawCapacity_print,TMAdjoint.uniform_dagger rawCapacity_print⟩

def chooseAt (n : ℕ) (V U : Machine) : Machine :=
  select (fun i => V i.unpair.2) U (fun i => decide (i.unpair.1 = n))

theorem print_on (n : ℕ) {V U : Machine} (hv : Printed V) (hu : Printed U) :
    Printed (chooseAt n V U) := by
  have h := uniform_reindex hv.2.1 TMPair.unpair.snd
  exact selector ⟨hv.1.comp TMPair.unpair.snd,h,TMAdjoint.uniform_dagger h⟩ hu
    (EffectiveLibraryBinary.nat_eq.comp (TMPair.unpair.fst.pair (fast_const n)))

theorem at_key (n : ℕ) (V U : Machine) (j : ℕ) : chooseAt n V U (Nat.pair n j) = V j := by
  simp [chooseAt,select]

theorem at_rest {m n : ℕ} (h : m ≠ n) (V U : Machine) (j : ℕ) :
    chooseAt n V U (Nat.pair m j) = U (Nat.pair m j) := by
  have h₁ : decide ((Nat.pair m j).unpair.1 = n) = false := by simp [h]
  rw [chooseAt,select,h₁]
  rfl

def machine (V E R H S : Machine) := chooseAt 0 bank (chooseAt 1 V (chooseAt 2 E (chooseAt 3 R (chooseAt 4 H S))))

variable {V E R H S : Machine}

theorem printed (hv : Printed V) (he : Printed E) (hr : Printed R) (hh : Printed H)
    (hs : Printed S) : Printed (machine V E R H S) :=
  print_on _ bank_printed (print_on _ hv (print_on _ he (print_on _ hr (print_on _ hh hs))))

theorem branch0 (j : ℕ) : machine V E R H S (Nat.pair 0 j) = bank j := by
  rw [machine,at_key]

theorem branch1 (j : ℕ) : machine V E R H S (Nat.pair 1 j) = V j := by
  rw [machine,at_rest (by decide),at_key]

theorem branch2 (j : ℕ) : machine V E R H S (Nat.pair 2 j) = E j := by
  rw [machine,at_rest (by decide),at_rest (by decide),at_key]

theorem branch3 (j : ℕ) : machine V E R H S (Nat.pair 3 j) = R j := by
  rw [machine,at_rest (by decide),at_rest (by decide),at_rest (by decide),at_key]

theorem branch4 (j : ℕ) : machine V E R H S (Nat.pair 4 j) = H j := by
  rw [machine,at_rest (by decide),at_rest (by decide),at_rest (by decide),at_rest (by decide),at_key]

theorem remaining {m : ℕ} (hm : 5 ≤ m) (j : ℕ) :
    machine V E R H S (Nat.pair m j) = S (Nat.pair m j) := by
  rw [machine,at_rest (by omega),at_rest (by omega),at_rest (by omega),
    at_rest (by omega),at_rest (by omega)]

end FourierSchur.MainSpacePrint.Catalog

end
end

-- Interaction Layer General Endpoint
section

/-! A single physical printer, chosen by its uniform clock algorithm,
is shared by all positive sizes and by both exceptional branches. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral.Broadcast
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open MainPhysical (hardware operative interpret)
open RegisterBus.Schedule (Timing Good)
open scoped Classical

variable {V B : Family} {J K t : ℕ}

theorem complete (A C p : ℝ) (h : hardware V t K) (hv : Printed V)
    (hp : Printed B) (ht : 10 ≤ t)
    (hb : letI : Timing := ⟨⌈p⌉₊⟩; loadAt B t J) :
    letI : Timing := ⟨⌈p⌉₊⟩
    ∃ u, Good funded u ∧
    let s := sizeCost t
    let T := machineAt A C p s (driver V B u t)
    Printed T ∧ ∀ L ≥ startAt A C p (thresholdAt J) K, ∀ M d w D a b : ℕ, 0 < b →
      let z := -((a:ℝ)/b)
      let key := request L M d w D a b
      let e := exponentAt p s
      let H := scale A C p * L
      Range C p L M d w D z →
      operative V t A C p L M d w D e z (interpret T key) ∧
      ∃ lib G R δ, G ≤ H^t ∧ R ≤ H^t ∧ δ ≤ Real.exp (-required A C p*L) ∧
        let rate := (max 1 M / D + 1)^3 * R
        Ready V lib H M D G rate δ ∧ Physical V lib H M d w D L G rate e A z δ (T key) := by
  letI : Timing := ⟨⌈p⌉₊⟩
  obtain ⟨u,hu,hprint,hdevice⟩ := installed_tables hv hp ht hb
  have hs : 4 ≤ sizeCost t := by unfold sizeCost; omega
  exact ⟨u,hu,deployment (p:=p) h hprint hdevice hs A C⟩

end FourierSchur.InteractionLayerGeneral.Broadcast

end
end

-- Main Space Print Public
section

/-! A single Turing machine prints every primitive instruction of the
expanded control program, in time polynomial in the public capacity,
the size of the binary input and the independent gate precision. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.MainSpacePrint.Loop
open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (Address clock depth natural width public_input natural_fast width_fast
  clock_small depth_small)
open EffectiveLibraryBits EffectiveLibraryTime A2TM TMList
open SmallUniform (callKey parse_call)
variable {F : Recipe}

def instructions (F : Recipe) (K : ℕ) (x : Instance) :=
  (script F (clock K x) (depth K x) (natural x) (width x) 1).map output

theorem writes_instructions (h : Local F) (hp : Proper F) (K : ℕ) :
    Writes RowCircuitGenerator.cost (query params)
      (fun q => code (Rows.mk (instructions F K q.1))) := by
  have hn := RowCircuitGenerator.bounded (f:=natural) natural_fast (fun _ => le_rfl)
  have hw := RowCircuitGenerator.bounded (f:=width) width_fast (fun x => by
    unfold natural width
    split
    · exact min_le_right ..
    · exact le_rfl)
  have hx := EffectiveLibraryInteger.tuple (f:=fun q : Instance × ℕ => callKey q.1)
    (g:=fun q => (Ix.mk (natural q.1),Ix.mk (width q.1))) public_input
    (EffectiveLibraryInteger.tuple hn hw)
  have hi := fast_id (α:=ℕ × Ix × Ix)
  have hm := script_fast h hp ((clock_small K).comp hi.fst)
    ((depth_small K).comp hi.fst) (Small.of_fast hi.snd.fst) (Small.of_fast hi.snd.snd)
    (Small.const 1)
  have j := fast_id (α:=(ℕ × Ix × Ix) × Entry)
  have ho : Fast (fun i : (ℕ × Ix × Ix) × Entry => output i.2) :=
    j.snd.fst.snd.snd.snd.snd.pair j.snd.snd
  have ht := (fast_map ho).comp (fast_id.pair hm)
  simpa only [parse_call,instructions] using ht.apply
    (u:=fun q : Instance × ℕ => (callKey q.1,Ix.mk (natural q.1),Ix.mk (width q.1))) hx

end FourierSchur.MainSpacePrint.Loop

end
end

-- Main Space Print Price
section

/-! Price an independently printed circuit using only its verified call
transcript. No claim of equality of unlabelled gates is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSpacePrint
open Model QueryPhysical EffectiveLibraryBits EffectiveLibraryTime TMList
open TransformReduction (Machine)
open RowCircuitGenerator (Address valid clock factor factor_pos cost)
open InteractionLayerNext (Printed Layer61)
open RowEncoding (Lock names count locked_length target)
open FourierSchur.Uniform (Instance params)
open SmallUniform (targetCost)
open Recursion (weight)
open MainSwap.Direct (Source identified)

theorem count_join {L : ℕ} (h : 2 ≤ L) (m e a b : ℕ) :
    count L m e a + count L m e b ≤ count L m e (max a b + 1) := by
  have hL : (2:ℝ) ≤ L := by exact_mod_cast h
  have h₁ : (1:ℝ) ≤ L := by linarith
  have mono (s : ℕ) (hs : s ≤ max a b) : count L m e s ≤ count L m e (max a b) := by
    unfold RowEncoding.count
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ h₁ (Nat.add_le_add_right hs _)) (by positivity)) (by positivity)
  refine (add_le_add (mono a (le_max_left ..)) (mono b (le_max_right ..))).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right hL (by unfold RowEncoding.count; positivity :
    0 ≤ count L m e (max a b))).trans_eq ?_
  unfold RowEncoding.count
  rw [show max a b + 1 + 6 = max a b + 6 + 1 by omega,pow_succ]
  ring

variable {V T : Machine} {lib : ℕ → Library} {t K e c r : ℕ} {v : ℝ}

theorem priced (layer : Layer61 V T t K e) (hv : 0 ≤ v)
    (source : Source V lib t K v r) (c : ℕ) :
    ∃ J b : ℝ, 0 < J ∧ 0 < b ∧
      ∀ {x : Instance}, valid x → ∀ {n k : ℕ} {U : Circuit n},
        Billed (Extended (Lock T)) U k (names K x true) →
        (k:ℝ) ≤ 2*(x.1:ℝ) + count (clock K x) x.1 e c →
        (U.length:ℝ) ≤ targetCost (weight v) J b x := by
  obtain ⟨a,build⟩ := identified layer hv source
  let d := (max c a + 1)+7+2*e*(1+⌈v⌉₊)+r+1
  have hd : 0 < d := by unfold d; omega
  refine ⟨factor K ^ d,d,pow_pos (factor_pos K) _,Nat.cast_pos.mpr hd,?_⟩
  intro x hx n k U hbill hk
  obtain ⟨_,_,u,j,_,_,_,_,_,hb,_,_,_,_,_,_,_,_,hlen,_⟩ := build hx
  have hlog : U.length + j = k + u.length := by
    rw [locked_length hbill,locked_length hb]
    omega
  have hbound : (U.length:ℝ) ≤ (k:ℝ) + (u.length:ℝ) :=
    by exact_mod_cast (Nat.le_add_right U.length j).trans_eq hlog
  have hl : 2 ≤ clock K x := by
    obtain ⟨ht,_⟩ := RowCircuitGenerator.ticks_bounds K hx
    unfold clock
    omega
  refine hbound.trans ((add_le_add hk hlen).trans ?_)
  refine le_trans ?_ (target K (max c a + 1) e r hv hx)
  linarith only [count_join hl x.1 e c a]

theorem Page.whole (p : Page T) (s : Instance → List Address)
    (layer : Layer61 V T t K e) (hv : 0 ≤ v) (source : Source V lib t K v r)
    (hp : Printed p.machine)
    (hs : Writes cost (query params) (fun q => code (Rows.mk (s q.1))))
    (h : p.Performs s K e c) : Whole T K e v := by
  obtain ⟨J,b,hJ,hb,hprice⟩ := priced layer hv source c
  refine ⟨_,_,c,J,b,hJ,hb,p.uniform s hs hp,?_⟩
  intro x hx
  obtain ⟨hw,k,hk,hl,hn,ha⟩ := p.calibrated s h hx
  exact ⟨hw,k,hk,hl,hn,hprice hx hk hl,ha⟩

end FourierSchur.MainSpacePrint

end
end

-- Main Space Print Transfer
section

/-! Transfer a concrete binary program to the public input. The
ordinary bill comes from the physical length of the *same* assembled
circuit. Its transcript fixes the remaining cost exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainSpacePrint
open Model QueryPhysical SmallUniform EffectiveLibraryBits EffectiveLibraryTime TMList
open TransformReduction (Machine Box widths)
open RowCircuitGenerator (Address valid clock cost eps)
open RowEncoding (Lock names count locked_length)
open InteractionLayerNext (Layer61 Printed)
open MainSwap.Direct (Source)
open FourierSchur.Uniform (Instance params)
variable {T A : Machine} {l : List Address} {u : Box}

def route (s : Instance → List Address) (x : Instance) := (s x).map (issue 0)

theorem Draws.fits_register (h : Draws A l u) :
    u.1 ≤ RowCircuitGenerator.register (widths (positioned A)) (l.map (issue 0)) := by
  obtain ⟨a,ha,eq⟩ := h.full
  have h₁ := RowCircuitGenerator.fits (widths (positioned A))
    (as:=l.map (issue 0)) (a:=issue 0 a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
  rwa [issue_size,Nat.zero_add,eq] at h₁

theorem Draws.length_eq (h : Draws A l u) :
    ∀ N : ℕ, u.1 ≤ N → (cells A N 0 l).length = u.2.length := by
  intro N hn
  rw [cells,RowCircuitGenerator.block_length,h.length,List.map_map]
  · simp only [Function.comp_def,TransformReduction.data,positioned,issue]
    congr 1
    apply List.map_congr_left
    intro x _
    let j := (Nat.pair x.1 (0 + x.2.2)).unpair
    have h₀ := RecursiveCompiler.leave_length j.2 (A j.1)
    exact h₀.trans (congrArg (fun k => (A k).2.length) (congrArg Prod.fst (Nat.unpair_pair x.1 (0 + x.2.2))))
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    rw [issue_size,Nat.zero_add]
    exact (h.fits _ hb).trans hn

namespace Page
variable (p : Page T) (s : Instance → List Address)

def Runs (K e c : ℕ) : Prop :=
  ∀ x : Instance, valid x →
    let Q := GateBounds.narrow Main.data x.1 x.2.1
    ∃ U : Box, ∃ h : Q.wires ≤ U.1, ∃ k : ℕ,
      Draws p.machine (s x) U ∧
      p.logbook (s x) = names K x true ∧
      Billed (Extended (Lock T)) U.2 k (names K x true) ∧
      (k:ℝ) ≤ count (clock K x) x.1 e c ∧
      ∀ y z, Q.valid y z → ‖y‖ = 1 →
        ‖run U.2 (ReachPad h y) - ReachPad h z‖ ≤ eps x

theorem performs {K e c : ℕ} (h : p.Runs s K e c) :
    p.shifted.Performs (route s) K e c := by
  intro x hx Q
  obtain ⟨U,a,k,hd,hn,hb,hk,ha⟩ := h x hx
  have hw : U.1 ≤ p.shifted.width (route s) x := hd.fits_register
  have he : p.shifted.logbook (route s x) = names K x true :=
    (p.logbook_issue 0 (s x)).trans hn
  refine ⟨a.trans hw,he,?_,?_⟩
  · have hr := p.shifted.block_bill (N:=p.shifted.width (route s) x) (route s x)
      (fun _ h => RowCircuitGenerator.fits _ h)
    rw [he] at hr
    have hp := locked_length hr
    have hlen := hd.length_eq _ hw
    change (p.shifted.raw (route s) x).length = _ at hlen
    rw [locked_length hb] at hlen
    change (p.shifted.raw (route s) x).length = _ at hp
    have ht : p.shifted.charge (route s x) = k := Nat.add_right_cancel (hp.symm.trans hlen)
    rwa [ht]
  · intro y z hy hz
    have hg : run (p.shifted.raw (route s) x) = run (widen hw U.2) := hd.run_at hw
    rw [hg,← ReachPad_comp a hw,← ReachPad_comp a hw,widen_run,← map_sub,
      LinearIsometry.norm_map]
    exact ha y z hy hz

theorem runs_whole {V : Machine} {lib : ℕ → Library} {t K e c r : ℕ} {v : ℝ}
    (layer : Layer61 V T t K e) (hv : 0 ≤ v) (source : Source V lib t K v r)
    (hp : Printed p.machine)
    (hs : Writes cost (query params) (fun q => code (Rows.mk (s q.1))))
    (h : p.Runs s K e c) : Whole T K e v :=
  p.shifted.whole (route s) layer hv source (positioned_printed hp)
    (lower_writes hs) (p.performs s h)

end Page
end FourierSchur.MainSpacePrint

end
end
