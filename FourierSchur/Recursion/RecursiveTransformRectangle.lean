import FourierSchur.Recursion.RecursiveTransformIntervals
import FourierSchur.RowOperations.RowCircuitGeneratorInput
import FourierSchur.Uniformity.Program
import FourierSchur.Permutations.SignedTransposition
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.CircuitPrimitives.FockUnitaryPulseFull
import FourierSchur.CollectiveSwaps.Paths
import FourierSchur.Recursion.Twin

-- Recursive Transform Rectangle
section

/-! A rectangular leaf of the row recursion contains three Fourier
occurrences. The three references resolve to one concrete binary
small-capacity device at the common precision. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Rectangle
open FourierSchur.Uniform (Instance)
open Model QueryPhysical
open TransformReduction (Machine)
open RowCircuitGenerator (Address den)
open RowEncoding (Lock)
open RowRecursionLedger (Encoder Fourier triple)
open SmallUniform (rootKey rootQFT rootFit PacketBoth)
open RecursionNodePrint (usable usable_iff)
open EffectiveLibraryBits A2TM TMList
variable {L m W n v d A : ℕ}

def bank : Machine := fun i => ⟨SmallUniform.rawWidth i,SmallUniform.rawCapacity i⟩

theorem bank_printed : InteractionLayerNext.Printed bank :=
  ⟨SmallUniform.rawWidth_fast,SmallUniform.rawCapacity_print,
    TMAdjoint.uniform_dagger SmallUniform.rawCapacity_print⟩

def slot (L n v : ℕ) := Nat.pair (rootKey (n,v,den L)) 0

def plan (L n v : ℕ) : List Address :=
  let a := rootKey (n,v,den L)
  let j := slot L n v
  [(a,true,j),(a,false,j),(a,true,j)]

theorem plan_from {α : Type} [Data α] {a j : α → ℕ} (ha : Fast a) (hj : Fast j) :
    Fast (fun i => Rows.mk [(a i,true,j i),(a i,false,j i),(a i,true,j i)]) := by
  have hu := RecursionNodePrint.single_fast (ha.pair ((fast_const true).pair hj))
  have hv := RecursionNodePrint.single_fast (ha.pair ((fast_const false).pair hj))
  exact RecursionNodePrint.append_fast hu (RecursionNodePrint.append_fast hv hu)

theorem plan_print {α : Type} [Data α] {l s w : α → ℕ} (hl : Small l) (hs : Fast s)
    (_hw : Fast w) :
    Fast (fun i => Rows.mk (plan (l i) (s i) (w i))) := by
  simp only [plan,slot,SmallUniform.rootKey]
  have ha := SmallUniform.coherentRequest_fast.comp
    (RowHalvingPrint.binaryPair_fast hs (RowCircuitGenerator.den_fast hl))
  have hj := RowHalvingPrint.binaryPair_fast ha (fast_const 0)
  exact plan_from ha hj

theorem inserted {N b : ℕ} {C : Circuit N} {G δ : ℝ}
    {hN : SchurSlice.W n ≤ N} (p : PacketBoth hN C G δ) (h : Lock bank N b C) :
    Fourier (Lock bank) n v 0 δ [b] := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hN
  refine ⟨a,C,0,by simp,.call (.seed h),?_⟩
  intro x y hv hx
  have he := (p.2 (fun i => Tableaux.width i.2.1 ≤ v) x y hv hx).1
  rw [ReachPad_add] at he
  exact he

theorem slot_read (L n v : ℕ) : (slot L n v).unpair.1 = rootKey (n,v,den L) := by
  rw [slot,Nat.unpair_pair]

theorem keyed {i b : ℕ} (h : b.unpair.1 = i) :
    Lock bank (SmallUniform.rawWidth i) b (SmallUniform.rawCapacity i) := by
  subst i
  exact Lock.print b

theorem literal (L n v : ℕ) :
    Lock bank (SmallUniform.rootWidth (n,v,den L)) (slot L n v) (rootQFT (n,v,den L)) := by
  unfold SmallUniform.rootQFT SmallUniform.rootWidth
  exact keyed (slot_read L n v)

theorem direct :
    ∃ J : ℝ, ∃ e : ℕ, 0 < J ∧ ∀ {L n v A : ℕ}, usable L n v →
    2 ≤ n → n ≤ ((L^5)^4) → A+1 ≤ L →
    let z := (n,v,den L)
    PacketBoth (rootFit z) (rootQFT z) (n*J*(L:ℝ)^e) (Real.exp (-((A:ℝ)*L))/80) ∧
    Fourier (Lock bank) n v 0 (Real.exp (-((A:ℝ)*L))/80) [slot L n v] := by
  obtain ⟨J,e,hJ,h⟩ := RowCircuitGenerator.terminal_bounds
  refine ⟨J,e,hJ,?_⟩
  intro L n v A hu hn hs ha z
  let r := RecursionNodePrint.record L n v (A+1)
  have hr : r ∈ RecursionNodePrint.table L 0 n v (A+1) := by
    rw [RecursionNodePrint.table,RecursionNodePrint.line_valid hu]
    exact List.mem_cons_self
  have hh := h hu hn (by omega : A+1+7*0 ≤ L) r hr hs
  have hx : Real.exp (-((A+1:ℕ):ℝ)*L) ≤ Real.exp (-((A:ℝ)*L))/80 := by
    have hl : (100:ℝ) ≤ L := by exact_mod_cast ((usable_iff ..).mp hu).1
    have he : 80 ≤ Real.exp L := by linarith [Real.add_one_le_exp (L:ℝ)]
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 80)).mpr
    refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,Nat.cast_add,Nat.cast_one]
    congr 1
    ring
  exact ⟨hh.mono le_rfl hx,inserted (hh.mono le_rfl hx) (literal L n v)⟩

open RowHalvingScale (TracedMove)
open FourierSchur.RecursiveTransform.Interval (fold times)

def Executed {X : Type} {a b : ℕ} (x : X → Space a) (y : X → Space b) (L n v : ℕ)
    (g δ : ℝ) : Prop :=
  ∃ N, ∃ hx : a ≤ N, ∃ hy : b ≤ N, ∃ zs : List (Interval bank N), ∃ t : Circuit N,
    let c := fold zs t
    zs.map Interval.code = plan L n v ∧
    (times zs t : ℝ) ≤ g ∧
    c.length = times zs t + 3*(rootQFT (n,v,den L)).length ∧
    ∀ {I : Type} [Fintype I] (f : I → X) (z : I → ℂ),
      let u := ∑ i, z i • x (f i)
      let w := ∑ i, z i • y (f i)
      ‖run c (ReachPad hx u) - ReachPad hy w‖ ≤ δ*‖u‖ ∧
      ‖run (dagger c) (ReachPad hy w) - ReachPad hx u‖ ≤ δ*‖w‖

def amountAt (u : TransformReduction.Box) := u.2.length
theorem slot_price (L n v : ℕ) :
    amountAt (bank (slot L n v).unpair.1) = (rootQFT (n,v,den L)).length := by
  simp only [amountAt,bank,SmallUniform.rootQFT,SmallUniform.rootWidth]
  exact congrArg (fun z => (SmallUniform.rawCapacity z).length) (slot_read L n v)

theorem execute {X : Type} {a b : ℕ} {x : X → Space a} {y : X → Space b} {g δ : ℝ}
    (h : TracedMove (Lock bank) x y g δ ((plan L n v).map (fun a => a.2.2))) :
    Executed x y L n v g δ := by
  obtain ⟨N,hx,hy,c,k,hk,hb,ha⟩ := h.circuit
  obtain ⟨ps,hu,hg,hl,hv⟩ := MainSwap.Direct.trace hb
  have sync : ∀ a ∈ plan L n v, a.2.2.unpair.1 = a.1 := by
    simp [plan,slot]
  obtain ⟨zs,t,hr⟩ := Interval.gaps ps hv hl sync
  rw [← hu,← hg] at hr
  obtain ⟨hc,ht,hs⟩ := hr
  refine ⟨N,hx,hy,zs,t,?_⟩
  dsimp only
  rw [hc,ht]
  refine ⟨hs,hk,?_,?_⟩
  · rw [RowEncoding.locked_length hb]
    change k + (((plan L n v).map (fun a => a.2.2)).map
      (fun z => amountAt (bank z.unpair.1))).sum = _
    simp only [plan,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      slot_price,add_zero]
    omega
  · intro I _ f z
    refine ⟨ha f z,?_⟩
    rw [← h.iso f z,run_dagger,← LinearIsometryEquiv.norm_map (run c),map_sub,
      LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
    exact ha f z

open RecursionNode (sites convertPair)
theorem from_plan {r s u y : ℕ} (hb : 16 ≤ L^5)
    (h : Encoding.Plan (L^5) m W r s u y) (hs : 2 ≤ s)
    (hz : RecursionNode.Site.leaf d v ∈ sites L m r s u) : 2 ≤ d := by
  have hh : 16^2 ≤ (L^5)^2 := Nat.pow_le_pow_left hb _
  have notpair (x y : ℕ) : RecursionNode.Site.leaf d v ∉ convertPair x y := by
    unfold convertPair
    split <;> simp
  induction h with
  | @leaf r s u hv ho hm hw ht =>
    rw [sites,if_pos ht] at hz
    cases List.mem_singleton.mp hz
    exact hs
  | @node r s u a p w t q hv ho hm hw ht ha hp hw' hc upper lower iha ihb =>
    rw [sites,if_neg (not_le.mpr ht)] at hz
    dsimp only at hz
    rw [← ha,← hp,← hw'] at hz
    have h₁ := hc.transposeUpper.1
    have h₂ := hc.transposeLower.1
    rcases List.mem_append.mp hz with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact iha (by omega) h
        · exact (notpair _ _ h).elim
      · simp at h
    · rcases List.mem_append.mp h with h | h
      · exact ihb (by omega) h
      · exact (notpair _ _ h).elim

theorem height (hu : usable L m W)
    (hq : RecursionNode.Site.leaf d v ∈ RecursionNode.program L m W) : 2 ≤ d := by
  obtain ⟨hL,hw,hw',hm⟩ := (usable_iff ..).mp hu
  have hb : 16 ≤ L^5 := (by decide : 16 ≤ 4^5).trans (Nat.pow_le_pow_left (by omega : 4 ≤ L) _)
  rw [RecursionNode.program] at hq
  split at hq
  · simp at hq
  next h =>
    obtain ⟨a,ha⟩ := Encoding.plan_exists hb hw hw' le_rfl le_rfl
      (Encoding.logarithmic_depth (by omega) hw' hm)
    rcases List.mem_append.mp hq with hq | hq
    · have : 16^4 ≤ (L^5)^4 := Nat.pow_le_pow_left hb _
      exact from_plan hb ha (by omega) hq
    · simp at hq

theorem ledger :
    ∃ C J : ℝ, ∃ c e : ℕ, 0 < J ∧ ∀ {L m W d v A : ℕ}, usable L m W →
    (m:ℝ) ≤ Real.exp L → 1 ≤ A → A+1 ≤ L →
    RecursionNode.Site.leaf d v ∈ RecursionNode.program L m W →
    let n := d*v
    let z := (n,v,den L)
    PacketBoth (rootFit z) (rootQFT z) (n*J*(L:ℝ)^e) (Real.exp (-((A:ℝ)*L))/80) ∧
    ∀ hd : 1 ≤ d, Encoder (Lock bank) m d v hd (C*n*(L:ℝ)^c) (Real.exp (-((A:ℝ)*L)))
      ((plan L n v).map (fun a => a.2.2)) ∧
      Executed (fun q : RectEncoder.Label n d v => NandCompiler.ket (RectEncoder.input q))
        (RectEncoder.output hd) L n v (C*n*(L:ℝ)^c) (Real.exp (-((A:ℝ)*L))) := by
  obtain ⟨C,c,h⟩ := RowRecursionLedger.rectangle_uniform 1 zero_le_one
  obtain ⟨J,e,hJ,ht⟩ := direct
  refine ⟨C,J,c,e,hJ,?_⟩
  intro L m W d v A hu₀ he ha ha' hq n z
  have hd := height hu₀ hq
  obtain ⟨hL,hw,hw',hm⟩ := (usable_iff ..).mp hu₀
  obtain ⟨hv,_,ho,hs,harea⟩ := (RecursionNode.schedule (by omega : 4 ≤ L) hw hw' hm).1 _ hq
  have hu : usable L n v := (usable_iff ..).mpr
    ⟨hL,hv,Nat.le_mul_of_pos_left _ (by omega : 0 < d),harea.trans hm⟩
  have hn : 2 ≤ n := hd.trans (Nat.le_mul_of_pos_right d hv)
  have hb : n ≤ (L^5)^4 := by
    unfold n
    rw [show (L^5)^4 = ((L^5)^2)*((L^5)^2) by ring]
    exact Nat.mul_le_mul hs (ho.trans hs)
  obtain ⟨hp,hf⟩ := ht hu hn hb ha'
  refine ⟨hp,?_⟩
  intro hd'
  have ht := h (A:=A) (L:=L) (by exact_mod_cast ha) (N:=n) (d:=d) (v:=v) rfl hd hv
    (by exact_mod_cast (by omega : 1 ≤ L)) (by exact_mod_cast (by omega : A ≤ L))
    (by rw [one_mul]; exact (Nat.cast_le.mpr harea).trans he) hf
  rw [mul_zero,zero_add] at ht
  unfold Encoder RowRecursionChild.cap
  rw [min_eq_right harea]
  exact ⟨ht,execute (L:=L) (n:=n) (v:=v) ht⟩

end FourierSchur.RecursiveTransform.Rectangle

end
end

-- Signed Transposition Machine
section

/-! Signed tableau transpose followed later by the inverse sign on the images. Each routine runs on its own padded space and also prints its adjoint. -/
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

def back (M : ℕ) : Box := ⟨backWidth M,backEnd M⟩
def front (M : ℕ) : Box := ⟨cap M none,dagger (pulse M none)⟩

def tableaux : Machine := fun z => back (capacity z)
def images : Machine := fun z => front (capacity z)

theorem tableaux_print : Printed tableaux := by
  have hm := capacity_fast
  have hw := MainShort.d_fast hm
  have ht := nplus hw (fast_const 1)
  have hs := MainShort.swap_print hm
  have hb := nplus (nplus (bridgeRoom_fast ht ht hs hs)
      (kickRoom_fast hw (MainShort.phase_print hm (some true))))
      (kickRoom_fast hw (MainShort.phase_print hm (some false)))
  have hu := pvTie_print (pvTie_print (MainShort.uniform_flip hm)
    (MainShort.uniform_sign hm (some true))) (MainShort.uniform_sign hm (some false))
  exact ⟨hb,hu,TMAdjoint.uniform_dagger hu⟩

theorem images_print : Printed images := by
  have hm := capacity_fast
  have h := TMAdjoint.uniform_dagger (MainShort.uniform_sign hm none)
  exact ⟨kickRoom_fast (MainShort.d_fast hm) (MainShort.phase_print hm none),
    h,TMAdjoint.uniform_dagger h⟩

theorem on_fourier (L r w A i : ℕ) (x : Domain M d v) :
    Maps (tableaux (job L M r w A i)) (fourier x) (fourier (twist x)) 0 := by
  rw [tableaux,capacity_job]
  refine ⟨MainShort.back_fit M,MainShort.back_fit M,?_⟩
  change ‖run (backEnd M) (ReachPad (MainShort.back_fit M) (GateBounds.load (F M).output
    (GateBounds.qft YoungForm.young x.val.val))) -
    ReachPad (MainShort.back_fit M) (GateBounds.load (F M).output
      (GateBounds.qft YoungForm.young (SignReduction.pre x.val.val)))‖ ≤ 0
  rw [MainShort.back_load,SignReduction.identity YoungForm.young (SignReduction.pre x.val.val),
    SignReduction.twice,sub_self,norm_zero]

theorem on_images (L r w A i : ℕ) (x : Domain M d v) :
    Maps (images (job L M r w A i)) (InitWires.src (twist x).val) (InitWires.src x.val) 0 := by
  rw [images,capacity_job]
  refine ⟨MainShort.pulse_fit M none,MainShort.pulse_fit M none,?_⟩
  change ‖run (dagger (pulse M none)) (ReachPad (MainShort.pulse_fit M none)
    (GateBounds.load (F M).input (SignReduction.pre x.val.val))) -
    ReachPad (MainShort.pulse_fit M none) (GateBounds.load (F M).input x.val.val)‖ ≤ 0
  rw [run_dagger,← MainShort.front_load,LinearIsometryEquiv.symm_apply_apply,sub_self,norm_zero]

def footprint (b : Box) := b.1 + b.2.length

theorem tableaux_budget (L M r w A i : ℕ) :
    6*footprint (tableaux (job L M r w A i)) ≤ SignPost.cost M := by
  rw [tableaux,capacity_job]
  exact back_budget M

theorem images_budget (L M r w A i : ℕ) :
    6*footprint (images (job L M r w A i)) ≤ SignSort.preCost M := by
  rw [images,capacity_job]
  exact front_budget M

theorem budget_job (L M r w A i : ℕ) :
    6*(footprint (tableaux (job L M r w A i)) + footprint (images (job L M r w A i))) ≤
      SignPost.cost M + SignSort.preCost M := by
  rw [tableaux,images,capacity_job,footprint,footprint,← Nat.add_assoc]
  exact budget M

theorem price (L M r w A i : ℕ) :
    (tableaux (job L M r w A i)).1 + (tableaux (job L M r w A i)).2.length +
      (images (job L M r w A i)).1 + (images (job L M r w A i)).2.length ≤
        SignPost.cost M + SignSort.preCost M := by
  have h := budget_job L M r w A i
  unfold footprint at h
  omega

end FourierSchur.SignedTransposition

end
end

-- Recursive Transform Keys
section

/-! Interleaved printing of direct Fourier calls and deformed basis
changes. A pair tag selects a concrete generated family. The operation
count is exactly the two individual volumes plus the public padding. -/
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

def direct (L : ℕ) (x : Cell) : Address :=
  let n := x.2.2.1.val
  let w := x.2.2.2.1.val
  let a := x.2.2.2.2.1.val
  (Nat.pair 1 (rootKey (n,w,den L)),x.1,tag n w a)

def switch (L : ℕ) (x : Cell) : Address :=
  if x.2.1 then direct L x else
    let z := dispatched L (x.1,x.2.2.2.2.2)
    (Nat.pair 0 z.1,z.2)

def mixed (K : ℕ) (x : Instance) (b : Bool) := (program K x b).vals.map (switch (clock K x))

theorem switch_fast {α : Type} [Data α] {l : α → ℕ} {z : α → Cell} (hl : Small l) (hz : Fast z) :
    Fast (fun i => switch (l i) (z i)) := by
  have p := hz.snd.snd
  have n := (Small.of_fast p.fst).binary
  have w := (Small.of_fast p.snd.fst).binary
  have a := (Small.of_fast p.snd.snd.fst).binary
  have h := TMPair.pair.comp (n.pair (TMPair.pair.comp (w.pair a)))
  have k := SmallUniform.coherentRequest_fast.comp
    (RowHalvingPrint.binaryPair_fast n (RowCircuitGenerator.den_fast hl))
  have ht := (TMPair.pair.comp ((fast_const 1).pair k)).pair (hz.fst.pair h)
  have ha := RowCircuitGenerator.address_fast hl.binary p.snd.snd.snd
  have hs := (TMPair.pair.comp ((fast_const 0).pair ha.fst)).pair
    (hz.fst.pair (RowEncoding.pack_fast.comp ha))
  exact hz.snd.fst.branch ht hs

theorem mixed_binary (K : ℕ) (b : Bool) : Writes cost (query params)
    (fun q => code (Rows.mk (mixed K q.1 b))) := by
  have h := fast_id (α:=Ix × Cell)
  have k := switch_fast (Small.of_fast h.fst) h.snd
  have hl := ((RowCircuitGenerator.clock_small K).comp (fast_id (α:=ℕ)))
  have ht : Writes cost (query params) (fun q => code (Ix.mk (clock K q.1))) := by
    simpa only [SmallUniform.parse_call] using
      (show Fast (fun z => Ix.mk (clock K (SmallUniform.callParse z))) from hl).apply
        (u:=fun q : Instance × ℕ => SmallUniform.callKey q.1) RowCircuitGenerator.public_input
  exact (fast_map k).apply (u:=fun q : Instance × ℕ => (Ix.mk (clock K q.1),program K q.1 b))
    (EffectiveLibraryInteger.tuple (f:=fun q : Instance × ℕ => Ix.mk (clock K q.1))
      (g:=fun q => program K q.1 b) ht (binary K b))

def directInput (L j : ℕ) : Instance := (j.unpair.1,j.unpair.2.unpair.1,den L)

def rawAmount (z : Instance) := (rootQFT z).length

theorem terminal_amount (T : Machine) (z : Instance) :
    amountAt (fork T (Nat.pair 1 (rootKey z))) = rawAmount z := by
  rw [fork_terminal]
  rfl

theorem shift_amount (T : Machine) (j : ℕ) :
    amountAt (fork T (Nat.pair 0 j)) = amountAt (T j) :=
  congrArg amountAt (fork_shift T j)

theorem read_tag (L n w a : ℕ) :
    directInput L (tag n w a) = (n,w,den L) := by
  simp [directInput,tag]

theorem split_volume (T : Machine) (L : ℕ) (xs : List Cell) :
    ((xs.map (switch L)).map (fun a => (fork T a.1).2.length)).sum =
    (((xs.flatMap finish).map (dispatched L)).map (fun a => (T a.1).2.length)).sum +
    ((showAll tickets xs).map (fun j => (rootQFT (directInput L j)).length)).sum := by
  change ((xs.map (switch L)).map (fun a => amountAt (fork T a.1))).sum =
    (((xs.flatMap finish).map (dispatched L)).map (fun a => amountAt (T a.1))).sum +
    ((showAll tickets xs).map (fun j => rawAmount (directInput L j))).sum
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show x::xs = [x] ++ xs from rfl,List.map_append,List.map_append,List.sum_append,ih,
      List.flatMap_append,List.map_append,List.map_append,List.sum_append,show_append,
      List.map_append,List.sum_append,add_add_add_comm]
    congr 1
    rcases x with ⟨b,c,v⟩
    cases c <;> cases b <;> simp [show_single,showOne,tickets,switch,direct,finish,
      terminal_amount,shift_amount,read_tag]

theorem direct_projection (K : ℕ) (x : Instance) :
    ((RowCircuitGenerator.traversal K x).vals.flatMap
      (catalog (clock K x))).map (directInput (clock K x)) = RowCircuitGenerator.terminals K x := by
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro r _
  by_cases h : r.1 ≤ ((clock K x)^5)^4 <;> simp [RowCircuitGenerator.tip,
    RowCircuitGenerator.settings,catalog,directInput,tag,h]

end FourierSchur.RecursiveTransform.Terminal

end
end

-- Recursive Transform Leaf Machine
section

/-! Print the three small Fourier subcalls for every rectangular
leaf in the public traversal, in record and site order. The address
list retains every occurrence, including repeated identical rectangles. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Rectangle
open FourierSchur.Uniform (Instance params)
open Model Model.Generation
open RowCircuitGenerator (Address clock cost traversal valid)
open RecursionNodePrint (Record Statement usable)
open RecursionNode (Site)
open EffectiveLibraryTime EffectiveLibraryBits A2TM TMList

def leaf (L : ℕ) : Site → List Address
  | .leaf d v => plan L (d*v) v
  | _ => []

def jobs (L : ℕ) (r : Record) :=
  (r.2.2.2.1.vals.map Prod.fst).flatMap (leaf L)

def agenda (K : ℕ) (x : Instance) :=
  (traversal K x).vals.flatMap (jobs (clock K x))

theorem jobs_eq {L m w d A : ℕ} (hu : usable L m w) {r : Record}
    (hr : r ∈ RecursionNodePrint.table L d m w A) :
    jobs L r = (RecursionNode.program L r.1 r.2.1).flatMap (leaf L) := by
  rw [jobs,(RecursionNodePrint.all_records hu d A r hr).2.1]

theorem leaf_fast {α : Type} [Data α] {L : α → ℕ} {z : α → Site}
    (hl : Small L) (hz : Fast z) : Fast (fun i => Rows.mk (leaf (L i) (z i))) := by
  refine RecursionNodePrint.select_site hz (fun i q => Rows.mk (leaf (L i) q))
    (fast_const (Rows.mk [])) ?_ (fun _ _ _ => fast_const (Rows.mk []))
    (fun _ _ _ => fast_const (Rows.mk []))
  intro s v hs hv
  exact plan_print hl (SmallUniform.nprod hs hv) hv

theorem jobs_fast {α : Type} [Data α] {L : α → ℕ} {r : α → Record}
    (hl : Small L) (hr : Fast r) : Fast (fun i => Rows.mk (jobs (L i) (r i))) := by
  have h := fast_id (α:=α × Statement)
  have hs := (fast_map h.snd.fst).comp (fast_id.pair hr.snd.snd.snd.fst)
  have t := fast_id (α:=α × Site)
  exact bind_fast (fun i => (r i).2.2.2.1.vals.map Prod.fst)
    (fun i => leaf (L i)) hs (leaf_fast (hl.comp t.fst) t.snd)

theorem agenda_binary (K : ℕ) : Writes cost (query params)
    (fun q => code (Rows.mk (agenda K q.1))) := by
  have h := fast_id (α:=Ix × Record)
  have k := jobs_fast (Small.of_fast h.fst) h.snd
  have hl := ((RowCircuitGenerator.clock_small K).comp (fast_id (α:=ℕ)))
  have ht : Writes cost (query params) (fun q => code (Ix.mk (clock K q.1))) := by
    simpa only [SmallUniform.parse_call] using
      (show Fast (fun z => Ix.mk (clock K (SmallUniform.callParse z))) from hl).apply
        (u:=fun q : Instance × ℕ => SmallUniform.callKey q.1) RowCircuitGenerator.public_input
  exact (fast_flatMap k).apply (u:=fun q : Instance × ℕ => (Ix.mk (clock K q.1),traversal K q.1))
    (EffectiveLibraryInteger.tuple (f:=fun q : Instance × ℕ => Ix.mk (clock K q.1))
      (g:=fun q => traversal K q.1) ht (RowCircuitGenerator.print_tree K))

theorem printed (K : ℕ) :
    Uniform params (Terminal.Serial.width bank (agenda K)) (Terminal.Serial.calls bank (agenda K)) ∧
    Uniform params (Terminal.Serial.width bank (agenda K)) (fun x => dagger (Terminal.Serial.calls bank (agenda K) x)) := by
  have h := Terminal.Serial.uniform_calls (agenda K) (agenda_binary K) bank_printed
  exact ⟨h,TMAdjoint.uniform_dagger h⟩

theorem empty {x : Instance} (hx : valid x = false) (K : ℕ) :
    Terminal.Serial.calls bank (agenda K) x = [] := by
  rw [← List.length_eq_zero_iff,Terminal.Serial.calls_length]
  simp [RowCircuitGenerator.natural,hx,Terminal.Serial.volume,agenda,(RowCircuitGenerator.invalid K hx).1]

def amount (xs : List Address) := (xs.map (fun a => (bank a.1).2.length)).sum

theorem amount_plan (L n v : ℕ) :
    amount (plan L n v) = 3 * (SmallUniform.rootQFT (n,v,RowCircuitGenerator.den L)).length := by
  simp only [amount,plan,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  simp only [bank,SmallUniform.rootQFT,SmallUniform.rootWidth]
  omega

theorem sum_bound {α : Type} (xs : List α) (f : α → List Address) (w : α → ℕ)
    (B : ℝ) (h : ∀ i ∈ xs, (amount (f i) : ℝ) ≤ w i * B) :
    (amount (xs.flatMap f) : ℝ) ≤ (xs.map w).sum * B := by
  induction xs with
  | nil => simp [amount]
  | cons i xs ih =>
    have e : amount ((i::xs).flatMap f) = amount (f i) + amount (xs.flatMap f) := by
      rw [List.flatMap_cons,amount,List.map_append,List.sum_append]
      rfl
    rw [e,Nat.cast_add,List.map_cons,List.sum_cons,Nat.cast_add,add_mul]
    exact add_le_add (h _ List.mem_cons_self) (ih (fun j hj => h _ (List.mem_cons_of_mem _ hj)))

end FourierSchur.RecursiveTransform.Rectangle

end
end

-- Signed Transposition Steps
section

/-! Algorithm 5.1, signed turn of a rectangular encoder with both permutation calls on their actual binary addresses. -/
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
open RecursiveCompiler (permuted)
variable {L r w A i : ℕ} {U V E : Machine} {δ ε η : ℝ}

/-- In order, signed transpose, recursive encoder, inverse old permutation,
inverse sign on the image register, and the new forward permutation. -/
def steps (z : ℕ) (e a b : Box) :=
  chain (chain (chain (chain (tableaux z) e) (directed a true)) (images z)) b

def turn (E V : Machine) : Machine :=
  fun z => steps z (E (exchanged z)) (V (exchanged z)) (V z)

theorem turn_job (E V : Machine) (L M r w A i : ℕ) :
    turn E V (job L M r w A i) = steps (job L M r w A i) (E (job L M w r A i))
      (V (job L M w r A i)) (V (job L M r w A i)) := by
  simp only [turn,exchanged_job]

theorem steps_print {E P Q : Machine} (he : Printed E) (hp : Printed P) (hq : Printed Q) :
    Printed (fun z => steps z (E z) (P z) (Q z)) := by
  have h : Printed (fun z => directed (P z) true) :=
    ⟨hp.1,hp.2.2,TMAdjoint.uniform_dagger hp.2.2⟩
  exact chain_printed (chain_printed (chain_printed (chain_printed tableaux_print he) h)
    images_print) hq

theorem turn_print (he : Printed E) (hv : Printed V) : Printed (turn E V) :=
  steps_print (he.reindex exchanged_fast) (hv.reindex exchanged_fast) hv

def MapsImages (V : Machine) (L M r w A i : ℕ) (hr : 2≤r) (ε : ℝ) : Prop :=
  ∀ x : Domain M r w, Maps (V (job L M r w A i)) (InitWires.src x.val) (permuted hr x) ε

theorem steps_action (L r w A i : ℕ) (hd : 2≤d) (hv : 2≤v)
    (x : Domain M d v) {e a b : Box}
    (he : Maps e (fourier (twist x)) (permuted hv (twist x)) δ)
    (ha : Maps a (InitWires.src (twist x).val) (permuted hv (twist x)) ε)
    (hb : Maps b (InitWires.src x.val) (permuted hd x) η) :
    Maps (steps (job L M r w A i) e a b) (fourier x) (permuted hd x) (δ+ε+η) := by
  have h := ((((on_fourier L r w A i x).seq he).seq ha.reverse).seq
    (on_images L r w A i x)).seq hb
  rw [zero_add,add_zero] at h
  exact h

theorem turn_action (hd : 2≤d) (hv : 2≤v)
    (he : ∀ y : Domain M v d, Maps (E (job L M v d A i)) (fourier y) (permuted hv y) δ)
    (ha : MapsImages V L M v d A i hv ε)
    (hb : MapsImages V L M d v A i hd η) (x : Domain M d v) :
    Maps (turn E V (job L M d v A i)) (fourier x) (permuted hd x) (δ+ε+η) := by
  rw [turn_job]
  exact steps_action L d v A i hd hv x (he (twist x)) (ha (twist x)) (hb x)

theorem turn_reverse (hd : 2≤d) (hv : 2≤v)
    (he : ∀ y : Domain M v d, Maps (E (job L M v d A i)) (fourier y) (permuted hv y) δ)
    (ha : MapsImages V L M v d A i hv ε)
    (hb : MapsImages V L M d v A i hd η) (x : Domain M d v) :
    Maps (directed (turn E V (job L M d v A i)) true) (permuted hd x) (fourier x) (δ+ε+η) :=
  (turn_action hd hv he ha hb x).reverse

end FourierSchur.SignedTransposition

end
end
