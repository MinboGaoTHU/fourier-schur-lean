import FourierSchur.Recursion.RecursiveTransformMixed
import FourierSchur.Recursion.PermutationCallsBill

-- Signed Transposition Ledger
section

/-! Chronological pricing with the actual locks, including the two ordinary signed circuits. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.SignedTransposition
open Model Model.Generation SmallUniform EffectiveLibraryBits

open scoped Classical
variable {n M d v : ℕ}

open TransformReduction (Machine Box)
open PermutationNetwork (job)
open InteractionLayerNext.Rows (directed)
open PermutationCalls (Budget)
open RecursiveCompiler (amount)
variable {L r w A i : ℕ} {T E V : Machine} {l j k : List ℕ} {X Y Z : ℕ}

theorem tableaux_amount (L M r w A i : ℕ) :
    amount (tableaux (job L M r w A i)) ≤ SignPost.cost M := by
  have h := tableaux_budget L M r w A i
  unfold footprint at h
  unfold amount
  omega

theorem images_amount (L M r w A i : ℕ) :
    amount (images (job L M r w A i)) ≤ SignSort.preCost M := by
  have h := images_budget L M r w A i
  unfold footprint at h
  unfold amount
  omega

theorem steps_budget (L M r w A i : ℕ) {e a b : Box}
    (he : Budget T e l X) (ha : Budget T a j Y) (hb : Budget T b k Z) :
    Budget T (steps (job L M r w A i) e a b) (l++j.reverse++k)
      (X+Y+Z+(SignPost.cost M+SignSort.preCost M)) := by
  have ht : Budget T (tableaux (job L M r w A i)) [] (SignPost.cost M) :=
    (Budget.gates _).weaken (tableaux_amount L M r w A i)
  have hi : Budget T (images (job L M r w A i)) [] (SignSort.preCost M) :=
    (Budget.gates _).weaken (images_amount L M r w A i)
  have h := (((ht.seq he).seq ha.rev).seq hi).seq hb
  simp only [List.nil_append,List.append_nil] at h
  exact h.weaken (by omega)

theorem turn_budget (he : Budget T (E (job L M w r A i)) l X)
    (ha : Budget T (V (job L M w r A i)) j Y)
    (hb : Budget T (V (job L M r w A i)) k Z) :
    Budget T (turn E V (job L M r w A i)) (l++j.reverse++k)
      (X+Y+Z+(SignPost.cost M+SignSort.preCost M)) := by
  rw [turn_job]
  exact steps_budget L M r w A i he ha hb

theorem turn_budget_reverse (he : Budget T (E (job L M w r A i)) l X)
    (ha : Budget T (V (job L M w r A i)) j Y)
    (hb : Budget T (V (job L M r w A i)) k Z) :
    Budget T (directed (turn E V (job L M r w A i)) true) (l++j.reverse++k).reverse
      (X+Y+Z+(SignPost.cost M+SignSort.preCost M)) :=
  (turn_budget he ha hb).rev

end FourierSchur.SignedTransposition

end
end

-- Recursive Transform Invoice
section

/-! Direct Fourier calls now count as ordinary gates. Each shift call
uses the certified tensor sequence for its own ticket and direction. -/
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
open Model QueryPhysical
open TransformReduction (Machine Box data widths actual)
open RowCircuitGenerator (clock valid lineGate block natural restore entries)
open SmallUniform (widen)
variable {T V : Machine} {lib : Library} {ts : Ticket → List ℕ}
  {K e N : ℕ} {b : Bool} {x : Instance}

def amountDue (L e : ℕ) (z : Cell) :=
  if z.2.1 then rawAmount (input L z) else
    (RowHalvingPrint.decode z.2.2.2.2.2.1).change.cap * ((L^2)^e)

theorem put_bill {u : Box} (b : Bool) (h : u.1 ≤ N) :
    ∃ g ≤ amountAt u, Billed (Extended lib) (put N b u) g [] := by
  rw [put,dif_pos h]
  refine ⟨_,?_,Billed.gates _⟩
  rw [SmallUniform.widen_length]
  cases b <;> simp [orient,amountAt,dagger_cost]

theorem piece_bill (z : Cell) (hf : (fork T (switch L z).1).1 ≤ N)
    (ht : ∀ t ∈ finish z, actual V T lib L e t.2 (ts t.2)) :
    ∃ g ≤ amountDue L e z,
      Billed (Extended lib) (lineGate (data (fork T)) N (switch L z)) g
        ((finish z).flatMap (segment ts)) := by
  rw [line_put]
  by_cases hd : z.2.1
  · have hcost : amountDue L e z = amountAt (fork T (switch L z).1) := by
      simp only [switch,if_pos hd,amountDue,input,direct,terminal_amount]
    rw [hcost,finish,if_pos hd,List.flatMap_nil]
    exact put_bill _ hf
  · obtain ⟨g,hg,hfwd,hrev⟩ :=
      (ht (z.1,z.2.2.2.2.2) (by simp [finish,hd])).1.2.2.1
    simp only [switch,if_neg hd,dispatched,fork_shift,finish,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,amountDue] at hf ⊢
    rw [put,dif_pos hf]
    refine ⟨g,hg,?_⟩
    unfold orient segment
    dsimp only
    by_cases hz : z.1
    · simp only [if_pos hz]
      exact hrev.place (SmallUniform.widenLayout hf)
    · simp only [if_neg hz]
      exact hfwd.place (SmallUniform.widenLayout hf)

theorem block_bill (xs : List Cell)
    (h : ∀ z ∈ xs, (fork T (switch L z).1).1 ≤ N)
    (ht : ∀ t ∈ xs.flatMap finish, actual V T lib L e t.2 (ts t.2)) :
    ∃ g ≤ (xs.map (amountDue L e)).sum,
      Billed (Extended lib) (block (data (fork T)) N (xs.map (switch L))) g
        ((xs.flatMap finish).flatMap (segment ts)) := by
  induction xs with
  | nil => exact ⟨0,Nat.zero_le _,.gates []⟩
  | cons z xs ih =>
    rw [List.flatMap_cons] at ht
    obtain ⟨g,hg,hb⟩ := piece_bill z (h _ List.mem_cons_self)
      (fun a ha => ht a (List.mem_append.mpr (.inl ha)))
    obtain ⟨j,hj,hc⟩ := ih (fun t ht => h _ (List.mem_cons_of_mem _ ht))
      (fun a ha => ht a (List.mem_append.mpr (.inr ha)))
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.flatMap_append,List.map_cons]
    exact ⟨_,Nat.add_le_add hg hj,hb.seq hc⟩

def amountFor (L e : ℕ) (t : Ticket) :=
  (RowHalvingPrint.decode t.1).change.cap * ((L^2)^e)

theorem due_split (L e : ℕ) (xs : List Cell) :
    (xs.map (amountDue L e)).sum =
    (((showAll tickets xs).map (directInput L)).map rawAmount).sum +
    (((xs.flatMap finish).map Prod.snd).map (amountFor L e)).sum := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    rw [show z::xs = [z] ++ xs from rfl,List.map_append,List.sum_append,ih,
      show_append,List.map_append,List.map_append,List.sum_append,List.flatMap_append,
      List.map_append,List.map_append,List.sum_append,add_add_add_comm]
    congr 1
    obtain ⟨b,c,y⟩ := z
    cases b <;> cases c <;>
      simp [amountDue,show_single,showOne,tickets,finish,read_tag,amountFor,input]

theorem payment (hx : valid x) (hp : (RowEncoding.names K x b).Perm (RowEncoding.markers K x))
    (ht : ∀ t ∈ (entries K x).vals, actual V T lib (clock K x) e t (ts t)) :
    ∃ g ≤ RowCircuitGenerator.directVolume K x +
        (((entries K x).vals.map (amountFor (clock K x) e)).sum),
      Billed (Extended lib) (interleaved T K b x) (2*natural x+g)
        (RowEncoding.script K x ts b) := by
  have hm := (catalog_public K hx b).map (directInput (clock K x))
  rw [direct_projection] at hm
  have hv := RecursiveTransform.tickets hp
  have ha : ∀ z ∈ (program K x b).vals.flatMap finish,
      actual V T lib (clock K x) e z.2 (ts z.2) := by
    rw [projects]
    intro z hz
    exact ht _ (hv.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩))
  obtain ⟨g,hg,hb⟩ := block_bill (N:=span T K b x) _ (fun _ hz => piece_fits T hz) ha
  rw [due_split,projects,(hm.map rawAmount).sum_eq,(hv.map (amountFor _ e)).sum_eq] at hg
  rw [projects,expand_script] at hb
  refine ⟨g,hg,?_⟩
  rw [← RowCircuitGenerator.padding_size
    (Serial.fits_pad (fork T) (fun q => mixed K q b) x)]
  exact (Billed.gates _).seq hb

end FourierSchur.RecursiveTransform.Terminal

end
end

-- Recursive Transform Small
section

/-! The common binary generator already implements both actions at a
direct root, on the same gate list as the charged pair of idle gates.
The local cut predicate is arbitrary. -/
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
open Model
open TransformReduction (Machine)
open RowCircuitGenerator (clock depth natural valid eps padding padding_size)
open SmallUniform (PacketBoth)
variable {K : ℕ} {x : Instance}

def root (x : Instance) : Cell := (false,request x.1 (RowCircuitGenerator.width x) 1)

theorem direct_program (hx : valid x) (hs : x.1 ≤ ((clock K x)^5)^4) :
    (program K x true).vals = [root x] := by
  have hu := (RowCircuitGenerator.capacity K hx).1
  simp only [program,chronology,oriented,if_true,seed,(RowCircuitGenerator.cap hx).2.2.1,if_pos hu]
  exact run_terminal _ _ hs

theorem pad (T : Machine) (K : ℕ) (x : Instance) :
    SmallCycleControl.registers 0 ≤ span T K true x :=
  Serial.fits_pad (fork T) (fun q => mixed K q true) x

theorem direct_circuit (T : Machine) (hx : valid x) (hs : x.1 ≤ ((clock K x)^5)^4) :
    interleaved T K true x =
      padding (pad T K x) x.1 ++ piece T K true x (root x) := by
  unfold interleaved Serial.calls
  rw [(RowCircuitGenerator.cap hx).2.2.1]
  apply congrArg (List.append _)
  change RowCircuitGenerator.block _ (span T K true x)
    ((program K x true).vals.map (switch (clock K x))) = _
  rw [direct_program hx hs,List.map_singleton,RowCircuitGenerator.block,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]
  rfl

theorem pad_packet {N n : ℕ} {C : Circuit N} {hn : SchurSlice.W n ≤ N}
    {G δ : ℝ} (b : SmallCycleControl.registers 0 ≤ N) (k : ℕ) (h : PacketBoth hn C G δ) :
    PacketBoth hn (padding b k ++ C) (2*k+G) δ := by
  constructor
  · rw [List.length_append,padding_size,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact add_le_add le_rfl h.1
  · intro cut u v hu hv
    have h' := h.2 cut u v hu hv
    rw [run_dagger] at h' ⊢
    simp only [RowEncoding.no_effect]
    exact h'

theorem direct_both (T : Machine) :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ (K : ℕ) (x : Instance), valid x →
    x.1 ≤ ((clock K x)^5)^4 → ∃ h : SchurSlice.W x.1 ≤ span T K true x,
      PacketBoth h (interleaved T K true x)
        (2*x.1+(x.1:ℝ)*J*(clock K x:ℝ)^e) (eps x) := by
  obtain ⟨J,e,hJ,ha⟩ := direct_actions T
  refine ⟨J,e,hJ,?_⟩
  intro K x hx hs
  have hm : root x ∈ (program K x true).vals := by rw [direct_program hx hs]; exact List.mem_cons_self
  obtain ⟨h,hh⟩ := ha K x hx true (root x) hm rfl
  have hc : PacketBoth ((SmallUniform.rootFit (input (clock K x) (root x))).trans h)
      (piece T K true x (root x))
      ((x.1:ℝ)*J*(clock K x:ℝ)^e) (Real.exp (-(1:ℝ)*clock K x)) := by
    simpa only [orient,root,request,Bool.false_eq_true,if_false,Nat.cast_one] using hh
  have hf := hc.mono le_rfl (RowCircuitGenerator.capacity K hx).2.2.2.1
  rw [direct_circuit T hx hs]
  exact ⟨_,pad_packet (pad T K x) x.1 hf⟩

end FourierSchur.RecursiveTransform.Terminal

end
end

-- Recursive Transform Leaf Layout
section

/-! Placement on the printed common register. The block associated
to each leaf is literally the three displayed gate lists inside the
public machine, with no intervening gates. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Rectangle
open Model
open FourierSchur.Uniform (Instance)
open RowCircuitGenerator (Address clock traversal valid den lineGate)
open RecursionNodePrint (Record)
open RecursionNode (Site program)
open SmallUniform (rootFit rootQFT rootWidth widen PacketBoth)
open TransformReduction (data widths)
variable {K d v L N n : ℕ} {x : Instance} {r : Record}

abbrev board (K : ℕ) (x : Instance) := Terminal.Serial.width bank (agenda K) x

theorem slice (hx : valid x) (hr : r ∈ (traversal K x).vals)
    (hq : Site.leaf d v ∈ program (clock K x) r.1 r.2.1) :
    ∃ a b, agenda K x = a ++ plan (clock K x) (d*v) v ++ b := by
  obtain ⟨i,j,hij⟩ := List.append_of_mem hr
  obtain ⟨p,q,hpq⟩ := List.append_of_mem hq
  have he : jobs (clock K x) r = (program (clock K x) r.1 r.2.1).flatMap (leaf (clock K x)) := by
    simp only [traversal,(RowCircuitGenerator.cap hx).2.2.1] at hr
    exact jobs_eq (RowCircuitGenerator.capacity K hx).1 hr
  refine ⟨i.flatMap (jobs (clock K x)) ++ p.flatMap (leaf (clock K x)),
    q.flatMap (leaf (clock K x)) ++ j.flatMap (jobs (clock K x)),?_⟩
  simp only [agenda,hij,List.flatMap_append,List.flatMap_cons,he,hpq,leaf,List.append_assoc]

theorem three_slots (T : TransformReduction.Machine) (j k : ℕ) (h : widths T j ≤ N) :
    let c := widen h (data T j)
    RowCircuitGenerator.block (data T) N [(j,true,k),(j,false,k),(j,true,k)] =
      dagger c ++ c ++ dagger c := by
  simp only [RowCircuitGenerator.block,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc,lineGate,dif_pos h,RowCircuitGenerator.gates,if_true,
    Bool.false_eq_true,if_false,Terminal.reverse_widen]

theorem triple_gates (h : rootWidth (n,v,den L) ≤ N) :
    let c := widen h (rootQFT (n,v,den L))
    RowCircuitGenerator.block (data bank) N (plan L n v) = dagger c ++ c ++ dagger c := by
  have u := three_slots (N:=N) bank (SmallUniform.rootKey (n,v,den L)) (slot L n v)
  simp only [widths,data,bank] at u
  simp only [plan,rootWidth,rootQFT] at h ⊢
  exact u h

def Located (K : ℕ) (x : Instance) (z : Instance) (G δ : ℝ) :=
  ∃ h : rootWidth z ≤ board K x,
    let c := widen h (rootQFT z)
    PacketBoth ((rootFit z).trans h) c G δ ∧
    ∃ a b : Circuit (board K x),
      Terminal.Serial.calls bank (agenda K) x = a ++ (dagger c ++ c ++ dagger c) ++ b

theorem locate {G δ : ℝ} (hx : valid x) (hr : r ∈ (traversal K x).vals)
    (hq : Site.leaf d v ∈ program (clock K x) r.1 r.2.1)
    (hp : PacketBoth (rootFit (d*v,v,den (clock K x)))
      (rootQFT (d*v,v,den (clock K x))) G δ) :
    Located K x (d*v,v,den (clock K x)) G δ := by
  let L := clock K x
  let z : Instance := (d*v,v,den L)
  obtain ⟨a,b,hs⟩ := slice hx hr hq
  have ha : (SmallUniform.rootKey z,true,slot L (d*v) v) ∈ agenda K x := by
    rw [hs]
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have hw := RowCircuitGenerator.fits (widths bank) ha
  simp only [widths,bank] at hw
  have ht : rootWidth z ≤ board K x := by unfold rootWidth board Terminal.Serial.width;exact hw
  refine ⟨ht,RowCircuitGenerator.widen_packet hp ht,?_,?_,?_⟩
  · exact RowCircuitGenerator.padding (Terminal.Serial.fits_pad bank (agenda K) x)
      (RowCircuitGenerator.natural x) ++ RowCircuitGenerator.block (data bank) (board K x) a
  · exact RowCircuitGenerator.block (data bank) (board K x) b
  · have hg := triple_gates (L:=L) (n:=d*v) (v:=v) ht
    dsimp only at hg
    rw [← hg]
    have eq := congrArg (RowCircuitGenerator.block (data bank) (board K x)) hs
    change RowCircuitGenerator.padding (Terminal.Serial.fits_pad bank (agenda K) x) (RowCircuitGenerator.natural x) ++ RowCircuitGenerator.block (data bank) (board K x) (agenda K x) = _
    rw [eq]
    simp only [L,RowCircuitGenerator.block,List.flatMap_append,List.append_assoc]

theorem placed :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ (K : ℕ) (x : Instance), valid x →
      ∀ r ∈ (traversal K x).vals, ∀ d v, Site.leaf d v ∈ program (clock K x) r.1 r.2.1 →
        Located K x (d*v,v,den (clock K x)) ((d*v:ℕ)*J*(clock K x:ℝ)^e)
          (Real.exp (-(((r.2.2.1+7:ℕ):ℝ)*clock K x))/80) := by
  obtain ⟨J,e,hJ,h⟩ := public_price
  exact ⟨J,e,hJ,fun K x hx r hr d v hq => locate hx hr hq ((h K x hx).2 r hr d v hq)⟩

end FourierSchur.RecursiveTransform.Rectangle

end
end

-- Signed Transposition Physical
section

/-! Algorithm 5.1 signed branch with the actual Algorithm 5.3 circuits on both orientations. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.SignedTransposition
open Model Model.Generation SmallUniform EffectiveLibraryBits

open scoped Classical
variable {n M d v : ℕ}

open TransformReduction (Machine)
open PermutationNetwork (job)
open InteractionLayerNext (Printed)
open InteractionLayerNext.Rows (directed)
open PermutationCalls (Budget action machine printed Children Prepared ledger overhead after regular)
open RowHalvingScale (Input)
open MainPhysical (Ordered)
open QueryPhysical (Library)
open RecursiveCompiler (amount)
open RecursiveCompiler.Direct (Enc)
open InitCapacity (factor)
open RowRecursionPrice (tolerance)
variable {L t K e A i : ℕ} {T U V E P Q : Machine} {B δ : ℝ} {lib : Library}
    {l j₁ j₂ k₁ k₂ : List ℕ} {X Y₁ Y₂ Z₁ Z₂ : ℕ}

def signed (E U T P Q : Machine) := turn E (machine U T P Q)

theorem signed_print (he : Printed E) (hu : Printed U) (ht : Printed T)
    (hp : Printed P) (hq : Printed Q) :
    Printed (signed E U T P Q) :=
  turn_print he (printed hu ht hp hq)

/-- Both actual halvings, both terminal inverse extensions and both
initializers act at the printed keys. The two recursive pairs of children
stay inside their respective calls, including for the adjoint. -/
theorem compiled
    (he : Printed E) (hu : Printed U) (ht : Printed T) (hp : Printed P) (hq : Printed Q)
    (hT : Ordered V T t K e) (hn : K ≤ L^2)
    (h₁ : Input L M v d) (h₂ : Input L M d v)
    (ha : ((d*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hB : 0 ≤ B) (hb : 16*(factor A B+1) ≤ (L:ℝ))
    (hs₁ : regular V lib t L M v d A) (hs₂ : regular V lib t L M d v A)
    (hA : 0 < (A:ℝ)) (hL : 840+5*B+((A:ℝ)+1) ≤ (L:ℝ))
    (hd : 2 ≤ d) (hv : 2 ≤ v) :
    let z := job L M v d A i
    let w := job L M d v A i
    let ε := Real.exp (-(A:ℝ)*L)
    let η := tolerance A L
    let C := signed E U T P Q
    let keys := l ++ (after L M v d A j₁ j₂).reverse ++ after L M d v A k₁ k₂
    let fee := X + (amount (U z) + Y₁ + Y₂ + overhead L M v A e) +
      (amount (U w) + Z₁ + Z₂ + overhead L M d A e) + (SignPost.cost M + SignSort.preCost M)
    Enc (E z) M v d (by omega) δ →
    Prepared (U z) h₁ A (ε/2) → Prepared (U w) h₂ A (ε/2) →
    Children (P z) (Q z) h₁ η η → Children (P w) (Q w) h₂ η η →
    Budget T (E z) l X → Budget T (P z) j₁ Y₁ → Budget T (Q z) j₂ Y₂ →
    Budget T (P w) k₁ Z₁ → Budget T (Q w) k₂ Z₂ →
    Printed C ∧ Enc (C w) M d v (by omega) (δ+ε+ε) ∧
      Budget T (C w) keys fee ∧ Budget T (directed (C w) true) keys.reverse fee := by
  intro z w ε η C keys fee hE a₁ a₂ c₁ c₂ bE b₁ b₂ b₃ b₄
  have hav : ((v*d:ℕ):ℝ) ≤ Real.exp (B*L) := by rw [Nat.mul_comm v d]; exact ha
  have hη : 0 ≤ η := (Real.exp_pos _).le
  have hsum : η+η ≤ 2*tolerance A L := by unfold η; rw [two_mul]
  have first : MapsImages (machine U T P Q) L M v d A i hv ε :=
    action ht hT hn h₁ hav hB hb hs₁ hA hL hη hη (ε:=ε/2) le_rfl hsum i U P Q a₁ c₁
  have last : MapsImages (machine U T P Q) L M d v A i hd ε :=
    action ht hT hn h₂ ha hB hb hs₂ hA hL hη hη (ε:=ε/2) le_rfl hsum i U P Q a₂ c₂
  have pre := ledger ht hT hn h₁ hav hB hb hs₁ hA i U P Q b₁ b₂
  have post := ledger ht hT hn h₂ ha hB hb hs₂ hA i U P Q b₃ b₄
  have hpaid : Budget T (C w) keys fee :=
    turn_budget (E:=E) (V:=machine U T P Q) bE pre post
  exact ⟨signed_print he hu ht hp hq,
    turn_port (E:=E) (V:=machine U T P Q) hd hv hE first last,hpaid,hpaid.rev⟩

end FourierSchur.SignedTransposition

end
end
