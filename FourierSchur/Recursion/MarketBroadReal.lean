import FourierSchur.Recursion.MarketByCapInduct

-- Recursive Compiler Market Broad Real
section

/-! One actual decoded call simultaneously supplies the physical action and the price. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Broad
open Model QueryPhysical InteractionLayerNext
open TransformReduction (Machine)
open MainPhysical (Ordered PhysicalAction)
open RowHalvingPrint (explicitJ requestAt Token decode callCode state)
open RowHalvingScale (Input Call calls Valid)
open PermutationNetwork (Ready job runAt key recover)
open RecursiveCompiler (Maps)
open RowEncoding (Lock label)
open InitLaunch (Domain)
variable {L M r v t K e N A i d : ℕ} {T V : Machine} {lib : Library}
  {a : Call} {x : Token} {θ ε : ℝ}

open MainSwap.Wide (Pool Raw)

def Ready (V : Machine) (lib : Library) (t N M : ℕ) (a : Call) :=
  ∃ G δ, G ≤ N^t ∧ Pool V lib N M a.D G δ

theorem supplied (hT : Raw V T t K e) (hn : K ≤ N)
    (h : Input L M r v) (ha : a ∈ calls L M r v i)
    (hv : Valid M r N a) (hi : Ready V lib t N M a) :
    let c := T (key N (recover L r v a))
    RowExtension.Paid lib c.2 (M*N^e) (M*N^e) (((M:ℝ)/r)*(N:ℝ)^e) ∧ PhysicalAction c M a.change.alphabet a.change.limit
      (Real.exp (-Real.pi*a.z)) (Real.exp (-(N:ℝ))) := by
  obtain ⟨hx,he⟩ := PermutationNetwork.recover_call h ha
  let b := recover L r v a
  have hv' : Valid M r N (decode b) := by rw [show decode b = a from he]; exact hv
  obtain ⟨hp,hb⟩ := PermutationNetwork.denominator h hx hv'
  have hz : -((b.2.2.1:ℝ)/b.2.2.2) = a.z := congrArg Call.z he
  have hm : b.1.1 = M := (congrArg (fun c : Call => c.change.cap) he).trans hv.1
  have hd : b.1.2.1 = a.change.alphabet := congrArg (fun c : Call => c.change.alphabet) he
  have hw : b.1.2.2.1 = a.change.limit := congrArg (fun c : Call => c.change.limit) he
  have hD : b.2.1 = a.D := congrArg Call.D he
  obtain ⟨G,δ,hg,hs⟩ := hi
  have q := hT N hn M a.change.alphabet a.change.limit a.D b.2.2.1 b.2.2.2 lib G δ
  dsimp only at q
  rw [hz] at q
  obtain ⟨⟨_,ht⟩,hact⟩ := q (PermutationNetwork.valid_input h hv) hp hb hg hs
  intro C
  change RowExtension.Paid lib (T (key N b)).2 _ _ _ ∧ PhysicalAction (T (key N b)) _ _ _ _ _
  rw [key,hm,hd,hw,hD]
  refine ⟨?_,hact⟩
  obtain ⟨_,_,⟨g,hg,hf,_⟩,hw',hh⟩ := ht
  have high := RowHalvingPaid.peak_le h hv.2.2.2.1 (N^e)
  unfold InteractionLayerPrice.peak at high
  rw [Nat.cast_pow] at high
  exact ⟨g,hg,_,⟨hw',fun i hi => (hh i hi).trans high⟩,hf⟩

end FourierSchur.PermutationCalls.Broad

end
end

-- Recursive Compiler Market Broad Round
section

/-! One half step with only the jump charged as ordinary gates. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Broad
open Model QueryPhysical InteractionLayerNext
open TransformReduction (Machine)
open MainPhysical (Ordered PhysicalAction)
open RowHalvingPrint (explicitJ state initialWidth bridgeKey)
open RowHalvingScale (Input Call calls base)
open PermutationNetwork (Ready job runAt jump)
open RecursiveCompiler (Maps)
open RowRecursionPrice (tolerance)
open InitLaunch (Domain)
open InitCapacity (factor)
variable {L M r v t K e A i d d' : ℕ} {T V : Machine} {lib : Library} {B : ℝ}

open MainSwap.Wide (Pool Raw)

def regular (V : Machine) (lib : Library) (t L M r v A : ℕ) :=
  ∀ c ∈ calls L M r v (explicitJ L M r A), Ready V lib t (L^2) M c

theorem round_action (hT : Raw V T t K e) (hn : K ≤ L^2) (h : Input L M r v)
    (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A)
    (hi : i < explicitJ L M r A) :
    let j := axis L M r A i
    let z := step T L M r v A i
    (jump (bridgeKey M j)).2.length ≤ 48*M*(initialWidth L M r A+1) ∧
    ∃ hj : 2 ≤ j, ∃ hr : r ≤ j, ∀ y : Domain M r v,
      Maps z (state (by omega : 2 ≤ 2*j) (by omega) 1 y)
        (state hj hr 1 y) (3*tolerance A L) := by
  intro j z
  have h₁ : 4 ≤ (L:ℝ) ∧ (A:ℝ)+1+B+2 ≤ L ∧ (A:ℝ)+1 ≤ L := by
    have := Nat.cast_nonneg (α:=ℝ) A
    unfold factor at hb
    constructor
    · linarith
    constructor <;> linarith
  have hl : 4 ≤ L := by exact_mod_cast h₁.1
  obtain ⟨hv,_⟩ := PermutationNetwork.accuracy h ha hB hb
  obtain ⟨_,hu,hd,_⟩ := RowHalvingPrint.paired L M r v hi
  obtain ⟨h₂,h₃⟩ := RowHalvingPrint.level_parameter h hl hi
  have hu' := List.mem_of_getElem? hu
  have hd' := List.mem_of_getElem? hd
  obtain ⟨wu,pu⟩ := supplied hT hn h hu' (hv _ hu') (hs _ hu')
  obtain ⟨wd,pd⟩ := supplied hT hn h hd' (hv _ hd') (hs _ hd')
  rw [h₂] at pu
  rw [h₃] at pd
  obtain ⟨hj,hr,wm,lm,mid⟩ :=
    PermutationNetwork.jump_action h ha hB h₁.2.1 hi
  refine ⟨lm,hj,hr,?_⟩
  intro y
  have hj' : 2≤2*j := hj.trans (Nat.le_mul_of_pos_left _ (by decide : 0<2))
  have hr' : r≤2*j := hr.trans (Nat.le_mul_of_pos_left _ (by decide : 0<2))
  have up := on_state (d:=2*RowHalvingPrint.level L r (explicitJ L M r A) i) hj' hr' pu y
  have down := on_state hj hr pd y
  have hm := select_run mid y
  have hloss : Real.exp (-((L^2:ℕ):ℝ)) ≤ Real.exp (-((A:ℝ)+1)*L) := by
    rw [Real.exp_le_exp,Nat.cast_pow,pow_two,neg_mul,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right h₁.2.2 (by positivity)
  have q := pasted up hm down hloss
  unfold z step
  rw [PermutationNetwork.runAt_eq T h hu,PermutationNetwork.runAt_eq T h hd]
  rw [neg_mul] at q
  exact q

end FourierSchur.PermutationCalls.Broad

end
end

-- Recursive Compiler Market Broad Loop
section

/-! Action and transcript of all paired levels in order. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Broad
open Model QueryPhysical
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ state initialWidth requestAt pairBits)
open RowHalvingScale (Input base)
open PermutationNetwork (job)
open RecursiveCompiler (Maps)
open RowRecursionPrice (tolerance)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open RowEncoding (Lock label)
variable {L M r v t K e A i d d' : ℕ} {T V : Machine} {lib : Library} {B : ℝ}

open MainSwap.Wide (Pool Raw)

theorem loop_action (hT : Raw V T t K e) (hn : K ≤ L^2) (h : Input L M r v)
    (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A) (j : ℕ) :
    let z := loop T (job L M r v A j)
    let J := explicitJ L M r A
    let hr : r ≤ base L r := Nat.le_add_right _ _
    let hd : 2 ≤ base L r := (RowHalvingScale.data h).2.2.1.trans hr
    (∃ g ≤ charge L M r A, Billed (Extended (Lock T)) z.2 g (transcript L M r v A)) ∧
    ∀ y : Domain M r v, Maps z
      (state (hd.trans (RowHalving.base_le _ J)) (hr.trans (RowHalving.base_le _ J)) 1 y)
      (state hd hr 1 y) (loss L M r A) := by
  intro z J hr hd
  let q := job L M r v A j
  have eq : ticks q = J := ticks_job ..
  have hk : 0 < ticks q := eq.symm ▸ positive_depth h A
  have body := fun i (hi : i < ticks q) =>
    round_action hT hn h ha hB hb hs (show i < explicitJ L M r A from hi.trans_eq eq)
  have same (i : ℕ) : selectStep T (Nat.pair q i) = step T L M r v A i := at_job ..
  constructor
  · have hh := Line.billed (U:=selectStep T) (k:=ticks) (q:=q) (s:=names L M r v A)
      (lib:=Lock T) (g:=48*M*(initialWidth L M r A+1)) (fun i hi => by
        rw [same i]
        exact ⟨_,(body i hi).1,step_bill T L M r v A i⟩)
    rw [eq,pairs] at hh
    exact hh
  intro y
  have hy (i : ℕ) (hi : i < ticks q) :
      Maps (selectStep T (Nat.pair q i)) (point h y J i)
        (point h y J (i+1)) (3*tolerance A L) := by
    rw [same i]
    obtain ⟨hj,hj',u⟩ := (body i hi).2
    exact at_step h y (hi.trans_eq eq) (d:=2*axis L M r A i) rfl
      (by omega) (by omega) (u y)
  have hh := Line.maps (U:=selectStep T) (point h y J) hk hy
  rw [eq] at hh
  exact at_zero h y J hd hr hh

end FourierSchur.PermutationCalls.Broad

end
end

-- Recursive Compiler Market Broad End
section

/-! Common physical terminal calls for the final four slots. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Broad
open Model QueryPhysical
open InteractionLayerNext (Printed Installed chain chain_printed)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ state pairBits)
open RowHalvingScale (Input base calls undo)
open PermutationNetwork (job)
open RecursiveCompiler (Maps permuted amount)
open RecursiveCompiler.Direct (inverseEnd Enc)
open RowRecursionPrice (tolerance retained delta boundary)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open RowEncoding (Lock label)
variable {L M r v t K e A i : ℕ} {T V E F U : Machine} {lib : Library} {B η ζ ε : ℝ}

open MainSwap.Wide (Pool Raw)

theorem closing (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hB : 0 ≤ B) (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A) :
    let N := L^2
    (M:ℝ) ≤ Real.exp N ∧ ((base L r+v:ℕ):ℝ) ≤ Real.exp N ∧
    ∃ G ε, G ≤ N^t ∧ Pool V lib N M (base L r+v) G ε := by
  let c := undo L r v ⟨M,r,v,false⟩
  have hc : c ∈ calls L M r v (explicitJ L M r A) := by
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨⟨M,r,v,false⟩,
      List.mem_reverse.mpr (by simp [RowRecursionPrice.changes]),rfl⟩))
  have hv := (PermutationNetwork.accuracy h ha hB hb).1 c hc
  exact ⟨hv.2.2.1,hv.2.2.2.2.2.2.2.2.2.1,hs c hc⟩

theorem terminal (ht : Printed T) (hT : Raw V T t K e) (hn : K ≤ L^2)
    (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hB : 0 ≤ B) (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A)
    (hp : 0 < (A:ℝ)) (hL : 840+5*B+((A:ℝ)+1) ≤ (L:ℝ))
    (hη : 0 ≤ η) (hζ : 0 ≤ ζ) (E F : Machine) (i : ℕ) :
    let z := job L M r v A i
    let d := 2*delta L r
    let c := highRows L r
    let w := RowRecursionPrice.width M r v
    let hr := (RowHalvingScale.data h).2.2.1
    let hd : 1 ≤ d := (by have := (RowHalvingScale.data h).2.2.2.2.2.1; unfold d; omega)
    let hc : 1 ≤ c := by unfold c highRows; unfold d at hd; omega
    Enc (E z) (RowRecursionChild.cap M c w) c w hc η →
    Enc (F z) (boundary L M r v) d w hd ζ →
    ∀ y : Domain M r v, Maps (inverseEnd T E F z)
      (state (hr.trans (Nat.le_add_right r (delta L r))) (Nat.le_add_right _ _) 1 y)
      (permuted hr y) (6*tolerance A L + (η+ζ)) := by
  intro z d c w hr hd hc hE hF
  obtain ⟨hm,hw,G,ε,hg,hi⟩ := closing h ha hB hb hs
  have hA : ((A:ℝ)+1)*L ≤ ((L^2:ℕ):ℝ) := by
    rw [Nat.cast_pow,pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hs' := (RowHalvingScale.cut h).1
  have hh : retained L r + (2*delta L r + (base L r-r)) = base L r := by
    have h' : r ≤ base L r := Nat.le_add_right _ _
    omega
  have hd' : 2 ≤ retained L r+2*delta L r := hs'.symm ▸ hr
  have hc' : 2 ≤ retained L r+(2*delta L r+(base L r-r)) := by omega
  refine shift_domain hd' hc' hs' hh (by omega) (fun y => ?_) hr
  exact RecursiveCompiler.Direct.Broad.execute (E:=E) (F:=F) ht hT hn h hp hA hm hw hg hi
    ha hL hη hζ A i y hE hF

end FourierSchur.PermutationCalls.Broad

end
end

-- Recursive Compiler Market Broad Machine
section

/-! Action of the actual permutation machine, including both children. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Broad
open Model QueryPhysical
open InteractionLayerNext (Printed Installed chain chain_printed)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ state pairBits)
open RowHalvingScale (Input base calls undo)
open PermutationNetwork (job)
open RecursiveCompiler (Maps permuted amount)
open RecursiveCompiler.Direct (inverseEnd Enc)
open RowRecursionPrice (tolerance retained delta boundary)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open RowEncoding (Lock label)
variable {L M r v t K e A i : ℕ} {T V E F U : Machine} {lib : Library} {B η ζ ε : ℝ}

open MainSwap.Wide (Pool Raw)

theorem action (ht : Printed T) (hT : Raw V T t K e) (hn : K ≤ L^2)
    (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hB : 0 ≤ B) (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A)
    (hp : 0 < (A:ℝ)) (hL : 840+5*B+((A:ℝ)+1) ≤ (L:ℝ))
    (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hε : ε ≤ Real.exp (-(A:ℝ)*L)/2) (hc : η+ζ ≤ 2*tolerance A L)
    (i : ℕ) (U E F : Machine) :
    let z := job L M r v A i
    Prepared (U z) h A ε → Children (E z) (F z) h η ζ →
    ∀ y : Domain M r v, Maps (machine U T E F z) (InitWires.src y.val)
      (permuted (RowHalvingScale.data h).2.2.1 y) (Real.exp (-(A:ℝ)*L)) := by
  intro z hu ch y
  have h₁ := (loop_action hT hn h ha hB hb hs i).2 y
  have h₂ := terminal ht hT hn h ha hB hb hs hp hL hη hζ E F i ch.1 ch.2 y
  exact ((hu y).seq (h₁.seq h₂)).weaken (accumulated h ha hB hb hε hc)

end FourierSchur.PermutationCalls.Broad

end
end

-- Recursive Compiler Market Broad Meter
section

/-! Bill the exact number of ordinary gates alongside the ordered list of row calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Broad
open Model QueryPhysical
open InteractionLayerNext (Printed Installed chain chain_printed)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ state pairBits)
open RowHalvingScale (Input base calls undo)
open PermutationNetwork (job)
open RecursiveCompiler (Maps permuted amount)
open RecursiveCompiler.Direct (inverseEnd Enc)
open RowRecursionPrice (tolerance retained delta boundary)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open RowEncoding (Lock label)
variable {L M r v t K e A i : ℕ} {T V E F U : Machine} {lib : Library} {B η ζ ε : ℝ}

open InteractionLayerNext.Rows (directed execute pack)
open RecursiveCompiler (Cell leave)
open RowHalvingPrint (rowToken finishCode)

open MainSwap.Wide (Pool Raw)

def Meter (T : Machine) (c : Cell) (xs : List ℕ) (a : ℕ) :=
  ∃ g, Billed (Extended (Lock T)) c.2 g xs ∧ g ≤ a

variable {u w p : Cell} {x y : List ℕ} {b c f : ℕ}

theorem Meter.has (h : Meter T u x b) : Has T u x := by
  obtain ⟨k,a,_⟩ := h
  exact ⟨k,a⟩

theorem Meter.gates (u : Cell) : Meter T u [] (amount u) :=
  ⟨_,.gates u.2,Nat.le_add_right ..⟩

theorem Meter.weaken (h : Meter T u x b) (hc : b ≤ c) : Meter T u x c := by
  obtain ⟨k,a,w⟩ := h
  exact ⟨k,a,w.trans hc⟩

theorem Meter.seq (h : Meter T u x b) (g : Meter T w y c) :
    Meter T (chain u w) (x++y) (b+c) := by
  obtain ⟨k,a,hk⟩ := h
  obtain ⟨j,d,hj⟩ := g
  refine ⟨k+j,chain_paid (u:=u) (v:=w) a d,?_⟩
  exact Nat.add_le_add hk hj

theorem Meter.rev (h : Meter T u x b) : Meter T (directed u true) x.reverse b := by
  obtain ⟨k,a,hk⟩ := h
  exact ⟨k,a.dagger,hk⟩

theorem Meter.refund (h : Meter T u x b) (g : Meter T w y c)
    (hp : Has T p (x++y)) (hl : p.2.length ≤ u.2.length + w.2.length + f) :
    Meter T p (x++y) (b+c+f) := by
  obtain ⟨k,a,hk⟩ := h
  obtain ⟨j,d,hj⟩ := g
  obtain ⟨s,l⟩ := hp
  refine ⟨s,l,?_⟩
  rw [RowEncoding.locked_length a,RowEncoding.locked_length d,
    RowEncoding.locked_length l,List.map_append,List.sum_append] at hl
  omega

theorem box (T : Machine) (a b : ℕ) (s : Bool) (h : b.unpair.1 = a) :
    Meter T (directed (T a) s) [b] 0 := by
  have u := Lock.print (T:=T) b
  rw [h] at u
  refine ⟨0,?_,le_rfl⟩
  cases s
  · exact .call (.seed u)
  · exact .call (.inverse (.seed u))

theorem fixed (T : Machine) (L M r v A i : ℕ) (hi : i < 4) :
    let c := execute T i (jobRows L M r v)
    Meter T c [terminalLabel L M r v A (3-i)] 0 := by
  intro z
  apply box
  rw [terminalLabel,(RowEncoding.tag_read ..).2,jobRows,InteractionLayerNext.Rows.index_eq]
  interval_cases i <;> rfl

end FourierSchur.PermutationCalls.Broad

end
end

-- Recursive Compiler Market Broad Refund
section

/-! All uncalled wires are spectators. Only four row cells and the routing gates enter the transcript. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Broad
open Model QueryPhysical
open InteractionLayerNext (Printed Installed chain chain_printed)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ state pairBits)
open RowHalvingScale (Input base calls undo)
open PermutationNetwork (job)
open RecursiveCompiler (Maps permuted amount)
open RecursiveCompiler.Direct (inverseEnd Enc)
open RowRecursionPrice (tolerance retained delta boundary)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open RowEncoding (Lock label)
variable {L M r v t K e A i : ℕ} {T V E F U : Machine} {lib : Library} {B η ζ ε : ℝ}

open RecursiveCompiler
open InteractionLayerNext.Rows (execute directed)
variable {b c : ℕ} {x y : List ℕ} {p q : Cell}

open MainSwap.Wide (Pool Raw)

theorem bill_pass {d N : ℕ} (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (hv : N ≤ M)
    (ha : Meter T p x b) (hz : Meter T q y c) :
    Meter T (pass hm hn N p q) (x++y) (b+c+AppendRoute.fee M) := by
  apply ha.refund hz
  · have u := (ha.has.carry (RowExtensionPrinter.Stage.pairSize M)).seq
      ((Has.gates (separator hm hn)).seq ((hz.has.carry (RowExtensionPrinter.Stage.header M)).seq
        (Has.gates (cutter hm d N))))
    simp only [List.nil_append,List.append_nil] at u
    exact u
  · have u := Ledger.routes hm hn hv
    simp only [pass,InteractionLayerNext.chain_length,leave_length]
    omega

theorem bill_suffix {d : ℕ} (hm : 1 ≤ M) (hs : r+d ≤ 2*M)
    (ha : Meter T p x b) (hz : Meter T q y c) :
    Meter T (Tail.suffix hm hs p q) (x++y) (b+c+AppendRoute.fee M) := by
  apply ha.refund hz
  · exact (ha.has.carry _).seq ((Has.gates _).seq ((Has.gates _).seq hz.has))
  · have u := Ledger.tail_routes hm hs
    dsimp only [Erase.gate] at u
    simp only [Tail.suffix,InteractionLayerNext.chain_length,leave_length]
    omega

theorem middle_meter (h : Input L M r v) (A i : ℕ) (E F : Machine) :
    let z := job L M r v A i
    Meter T (Direct.middle E F z) []
      ((E z).2.length+(F z).2.length+AppendRoute.fee M) := by
  intro z
  have hl := Direct.cost h Permutation.idle Permutation.idle A i
  change amount (Direct.middle Permutation.idle Permutation.idle z) ≤ 0+0+_ at hl
  unfold amount at hl
  refine ⟨_,.gates _,?_⟩
  rw [Permutation.delta_middle]
  omega

end FourierSchur.PermutationCalls.Broad

end
end

-- Recursive Compiler Market Broad Count
section

/-! The four terminal calls cost no additional work for idle wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Broad
open Model QueryPhysical
open InteractionLayerNext (Printed Installed chain chain_printed)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ state pairBits)
open RowHalvingScale (Input base calls undo)
open PermutationNetwork (job)
open RecursiveCompiler (Maps permuted amount)
open RecursiveCompiler.Direct (inverseEnd Enc)
open RowRecursionPrice (tolerance retained delta boundary)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open RowEncoding (Lock label)
variable {L M r v t K e A i : ℕ} {T V E F U : Machine} {lib : Library} {B η ζ ε : ℝ}

open RecursiveCompiler
open InteractionLayerNext.Rows (execute directed)
variable {b c : ℕ} {x y : List ℕ} {p q : Cell}

open MainSwap.Wide (Pool Raw)

theorem bill_begin (T : Machine) (h : Input L M r v) (A i : ℕ) :
    let f := terminalLabel L M r v A
    Meter T (Tail.beginInverse T (job L M r v A i)) [f 0,f 1]
      (0 + 0 + AppendRoute.fee M) := by
  intro f
  rw [Tail.beginInverse,request_eq,Tail.exact_job (RowHalvingScale.extension h)]
  exact (bill_suffix _ _ (fixed T L M r v A 2 (by decide))
    (fixed T L M r v A 3 (by decide))).rev

theorem bill_finish (T : Machine) (h : Input L M r v) (A i : ℕ) :
    let f := terminalLabel L M r v A
    Meter T (RecursiveCompiler.recover T (job L M r v A i)) [f 2,f 3]
      (0 + 0 + AppendRoute.fee M + gap M r) := by
  intro f
  rw [recover_eq,terminalPass,request_eq,pack_pass (RowHalvingScale.extension h)]
  have hy : amount (Erase.gate (RowExtensionPrinter.Stage.pairSize M)
      (pairBits M (retained L r+2*delta L r))) ≤ gap M r := by
    rw [(RowHalvingScale.cut h).1]
    exact Erase.fee _ _
  exact (bill_pass _ _ (RowRecursionPrice.boundary_ok (RowHalvingScale.extension h)).2.2
    (fixed T L M r v A 0 (by decide)) (fixed T L M r v A 1 (by decide))).rev.seq
      ((Meter.gates _).weaken hy)

theorem terminal_price (h : Input L M r v) (A i : ℕ) (T E F : Machine) :
    let z := job L M r v A i
    Meter T (inverseEnd T E F z) (tailKeys L M r v A [] [])
      ((E z).2.length+(F z).2.length+3*AppendRoute.fee M+gap M r) := by
  intro z
  dsimp only [z]
  have d := middle_meter (T:=T) h A i E F
  exact ((bill_begin T h A i).seq (d.seq (bill_finish T h A i))).weaken (by omega)

end FourierSchur.PermutationCalls.Broad

end
end

-- Recursive Compiler Market Broad Ledger
section

/-! The actual machine is billed once per subcall in order, without charging its workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Broad
open Model QueryPhysical
open InteractionLayerNext (Printed Installed chain chain_printed)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ state pairBits)
open RowHalvingScale (Input base calls undo)
open PermutationNetwork (job)
open RecursiveCompiler (Maps permuted amount)
open RecursiveCompiler.Direct (inverseEnd Enc)
open RowRecursionPrice (tolerance retained delta boundary)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open RowEncoding (Lock label)
variable {L M r v t K e A i : ℕ} {T V E F U : Machine} {lib : Library} {B η ζ ε : ℝ}

open RowHalvingPrint (callCode requestAt)
variable {b c : ℕ} {x y : List ℕ}

open MainSwap.Wide (Pool Raw)

theorem ledger (ht : Printed T) (hT : Raw V T t K e) (hn : K ≤ L^2)
    (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hB : 0 ≤ B) (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A)
    (hp : 0 < (A:ℝ)) (i : ℕ) (U E F : Machine) :
    let z := job L M r v A i
    Meter T (machine U T E F z) (codes L M r v A)
      (amount (U z) + (E z).2.length + (F z).2.length + overhead L M r A e) := by
  intro z
  obtain ⟨⟨g,hg,hg'⟩,_⟩ := loop_action hT hn h ha hB hb hs i
  have p : Meter T (loop T z) (transcript L M r v A) (charge L M r A) :=
    ⟨g,hg',hg⟩
  have t := terminal_price h A i T E F
  have eq : after L M r v A [] [] = codes L M r v A := by rw [codes_eq];rfl
  rw [← eq]
  refine ((Meter.gates (U z)).seq (p.seq t)).weaken ?_
  dsimp only [z]
  unfold overhead
  omega

end FourierSchur.PermutationCalls.Broad

end
end

-- Recursive Compiler Market Broad Cover
section

/-! Read each occupied entry with its actual order and dimension bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Permutation.Broad
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed Installed chain)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base calls)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered hardware access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance)
open Direct.Explicit
open Direct.Explicit.Lane (rectangle)
variable {L M r v t K e A i N n d j : ℕ} {V T U E F : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library}

open RowExtension (Paid Covers)
open RowHalvingPrint (Token decode callCode)
open RowHalvingScale (Call Valid)
open PermutationNetwork (Ready key recover)
open RowEncoding (Lock label)

open MainSwap.Wide (Pool Raw)

theorem coverage (hT : Raw V T t K e) (hn : K ≤ L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : PermutationCalls.Broad.regular V lib t L M r v A) :
    Covers (Lock T) lib (fun _ => M*(L^2)^e) (fun _ => M*(L^2)^e)
      (((M:ℝ)/r)*((L^2:ℕ):ℝ)^e) (PermutationCalls.codes L M r v A) := by
  intro b h n c hu
  cases hu
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  have h₁ : decode z ∈ calls L M r v (explicitJ L M r A) := by
    rw [← RowHalvingPrint.callCode_eq]
    exact List.mem_map_of_mem hz
  have ok := (PermutationNetwork.accuracy x ha hB hb).1 _ h₁
  have p := (PermutationCalls.Broad.supplied hT hn x h₁ ok (hs _ h₁)).1
  rw [PermutationNetwork.recover_token x hz] at p
  rw [(RowEncoding.tag_read L (z,A)).2]
  exact p

end FourierSchur.RecursiveCompiler.Permutation.Broad

end
end

-- Recursive Compiler Market Broad Net
section

/-! Sum the real terminal costs with multiplicity without counting reserved qubits. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed)
open RowHalvingScale (Input rect fourier)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance width boundary)
open Direct.Explicit (Box)
variable {L M r v t K e A i N n d j w : ℕ} {V T : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library} {X : Family}

open Direct.Explicit
open RowEncoding (Lock)
open Permutation (material scale constant area)

open MainSwap.Wide (Pool Raw)

theorem net (X : Family) (ht : Printed T) (ho : Raw V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : PermutationCalls.Broad.regular V lib t L M r v A)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    let z := job L M r v A i
    ∃ g ≤ material L M r A e + total X L M r v,
      Billed (Extended (Lock T)) (device X T z).2 g (PermutationCalls.codes L M r v A) := by
  intro z
  have cost := PermutationCalls.Broad.ledger ht ho hn x ha hB hb hs hp i PermutationPreparation.machine
    (block X 3) (block X 2)
  have hm := (PermutationCalls.Broad.closing x ha hB hb hs).1
  have w := clipping X x hm A i
  have hr := (RowHalvingScale.data x).2.2.1
  have init : amount (PermutationPreparation.machine z) ≤ M*(L^2)^8 :=
    PermutationPreparation.machine_rate (hr.trans x.site) (by omega) x.site
      ((Nat.cast_le.mpr x.area).trans ha) hB hb v i
  obtain ⟨g,f,hg⟩ := cost
  refine ⟨g,?_,f⟩
  unfold material
  dsimp only [z] at init w hg
  omega

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end

-- Recursive Compiler Market Broad Base
section

/-! Square-constrained row requests to an arbitrary generated bank. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open MainSwap.Wide (Pool Raw)
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Type} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)

open RowRecursionPrint.Stage (allowance)
open RowExtension (Paid)
open Ledger (serial spectator)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}
open MainPhysical (Ordered access joinBank)
open Splice (gap peak)
variable {table : ℕ → ℕ → ℕ → Library}

theorem raise_four {z : ℕ} {P Q : ℝ} (h : P≤Q) (a : Ledger.Broad.four T lib J P z) :
    Ledger.Broad.four T lib J Q z :=
  ⟨Splice.raise_peak a.1 h, Splice.raise_peak a.2.1 h, Splice.raise_peak a.2.2.1 h,
    Splice.raise_peak a.2.2.2 h⟩

def InstalledAt (V : Machine) (table : ℕ → ℕ → ℕ → Library) (t L M : ℕ) :=
  ∀ D : ℕ, 0<M → 1≤D → M≤D^2 → (D:ℝ)≤Real.exp (L^2:ℕ) →
    ∃ G δ, G≤(L^2)^t ∧ Pool V (joinBank table (L^2)) (L^2) M D G δ

structure Context (V T : Machine) (table : ℕ → ℕ → ℕ → Library) (t K e L m d : ℕ) (α : ℝ) : Prop where
  printed : Printed T
  ordered : Raw V T t K e
  loaded : ∀ {M}, M≤m → InstalledAt V table t L M
  large : 100≤L
  positive : 1≤d
  narrow : d≤m
  finite : m≤4^L
  bounded : (m:ℝ)≤Real.exp L
  accuracy : 0<α
  clock : Permutation.start K ⌈α⌉₊ 2 ≤ L

variable (env : Context V T table t K e L m d α)
include env

theorem area (hu : u≤m) (hw : w≤m) : ((u*w:ℕ):ℝ) ≤ Real.exp (2*L) := by
  rw [two_mul,Real.exp_add,Nat.cast_mul]
  exact mul_le_mul ((Nat.cast_le.mpr hu).trans env.bounded) ((Nat.cast_le.mpr hw).trans env.bounded)
    (by positivity) (Real.exp_pos _).le

theorem clocks : K≤L^2 ∧ (α+1)*L ≤ ((L^2:ℕ):ℝ) ∧
    840+5*2+(α+1)≤(L:ℝ) ∧ (m:ℝ)≤Real.exp (L^2:ℕ) := by
  obtain ⟨k,_,g⟩ := Permutation.stages env.clock
  have b : α≤(⌈α⌉₊:ℝ) := Nat.le_ceil _
  have c : α+1≤(L:ℝ) := by linarith
  refine ⟨k,?_,by linarith,env.bounded.trans (Real.exp_le_exp.mpr ?_)⟩
  · rw [Nat.cast_pow,pow_two]
    exact mul_le_mul_of_nonneg_right c (by positivity)
  · exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) L

theorem dimension (x : Input L M u s w) (h : M≤m) :
    ((s+w:ℕ):ℝ) ≤ Real.exp (L^2:ℕ) := by
  have a : (s:ℝ)+w ≤ 5*(m:ℝ) := by
    exact_mod_cast (show s+w≤5*m by have := x.site;have := x.upper;have := x.narrow;omega)
  have l : 100≤(L:ℝ) := by exact_mod_cast env.large
  have b : 5≤Real.exp L := by linarith [Real.add_one_le_exp (L:ℝ)]
  rw [Nat.cast_add,Nat.cast_pow]
  refine a.trans ((mul_le_mul b env.bounded (by positivity) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)

open Branch (height)

theorem bank (x : Input L M u s w) (h : M≤m) :
    ∃ G θ, G ≤ (L^2)^t ∧ Pool V (joinBank table (L^2))
      (L^2) M (s+w) G θ := by
  have p := (RowRecursionPrice.scale x).2.2.2
  have b : 1≤s+w := by have := x.extend;omega
  have ha : M≤(s+w)^2 := x.area.trans (by rw [sq];exact Nat.mul_le_mul (by omega) (by omega))
  exact env.loaded h _ p b ha (dimension env x h)

theorem ledger (x : Input L M u s w) (h : M≤m) (hw : w≤d) :
    Ledger.Broad.four T (joinBank table (L^2)) (M*(L^2)^e) (peak L m d e)
      (pack (L^2) L M u s w) := by
  obtain ⟨a,b,_,c⟩ := clocks env
  obtain ⟨G,θ,g,v⟩ := bank env x h
  exact raise_four (height x hw h e) (Ledger.Broad.issue env.printed env.ordered a x env.accuracy b
    ((Nat.cast_le.mpr h).trans c) (dimension env x h) g v)

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end

-- Recursive Compiler Market Broad Values
section

/-! Retain the specialized six-call and individual charge statements with the broad API. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed)
open RowHalvingScale (Input rect fourier)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance width boundary)
open Direct.Explicit (Box)
variable {L M r v t K e A i N n d j w : ℕ} {V T : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library} {X : Family}

open Direct.Explicit
open RowEncoding (Lock)
open Permutation (material scale constant area)

open MainSwap.Wide (Pool Raw)

def lengths (X : Family) (p : ℕ × ℕ) := (X p.1 p.2).2.length
def total (X : Family) (L M r v : ℕ) := ((fourier L M r v).map (lengths X)).sum

theorem six (X : Family) (L M r v : ℕ) :
    total X L M r v = 3*(X (rect L M r v) v).2.length+
      3*(X (boundary L M r v) v).2.length := by
  simp only [total,RowHalvingScale.fourier,List.map_append,List.sum_append,List.map_replicate,
    List.sum_replicate,lengths,smul_eq_mul]

theorem named (X : Family) (hd : 2≤d) (hw : 1≤w) (h : d*w ≤ M) (hm : (M:ℝ)≤Real.exp N) (v : ℕ) :
    (endcap X N d w v).2.length ≤ Lane.coefficient*M*(N+2)^5 + 3*(X (d*w) v).2.length := by
  have a := Nat.le_mul_of_pos_right d hw
  have b := Nat.le_mul_of_pos_left w (by omega : 0<d)
  unfold endcap
  rw [full _ hd hw]
  exact (cell_length (hd.trans a) hd a b ((Nat.cast_le.mpr h).trans hm) _).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)) _)

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end

-- Recursive Compiler Market Broad Fork
section

/-! Compose the physical action at an internal request. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open MainSwap.Wide (Pool Raw)
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)

open RowRecursionPrint.Stage (allowance)
open RowExtension (Paid)
open Ledger (serial spectator)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}
open InteractionLayerNext (Installed)
open RowExtension.Integrated (fields_fast)
open RowRecursionChild (cap)
open Direct (guard_pos)
open Branch (branch branch_print Valid encode up_pos prepare prepare_charge ordinaryCost)
open Splice (gap peak)
open MainPhysical (joinBank)
variable {table : ℕ → ℕ → ℕ → Library}

open MainSwap.Wide (Pool Raw)

theorem lower_run (ht : Printed T) (ho : Raw V T t K e) (hk : K≤N)
    (x : Input L M u s w) (hX : complete X (tolerance α L/8)) (ha : 0<α) (hA : (α+1)*L≤N)
    (hm : (M:ℝ)≤Real.exp N) (hs : ((s+w:ℕ):ℝ)≤Real.exp N)
    (hg : G≤N^t) (hi : Pool V lib N M (s+w) G θ)
    (hb : (M:ℝ)≤Real.exp (B*L)) (hL : 840+5*B+(α+1)≤(L:ℝ))
    (hη : 0≤η) :
    let r := retained L u
    let d := 2*delta L u
    let v := width M u w
    let hd : 2≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d;omega)
    Enc F (RowRecursionChild.cap M (d+(s-u)) v) (d+(s-u)) v (by omega) η →
    Valid r d (s-u) w M hd (lower X T (pack N L M u s w) F)
      (6*tolerance α L+tolerance α L+η) := by
  intro r d v hd hF ψ
  let z := pack N L M u s w
  have hD := request_run x hA hX
  have g := Insertion.Broad.full_action (E:=F) (F:=request X z)
    ht ho hk x ha hA hm hs hg hi hb hL hη (Real.exp_pos _).le ψ hF hD
  unfold lower Insertion.program
  rw [Insertion.work_eq x]
  exact g.1

theorem node (ht : Printed T) (ho : Raw V T t K e) (hk : K≤N)
    (x : Input L M u s w) (hX : complete X (tolerance α L/8)) (ha : 0<α) (hA : (α+1)*L≤N)
    (hm : (M:ℝ)≤Real.exp N) (hs : ((s+w:ℕ):ℝ)≤Real.exp N)
    (hg : G≤N^t) (hi : Pool V lib N M (s+w) G θ)
    (hb : (M:ℝ)≤Real.exp (B*L)) (hL : 840+5*B+(α+1)≤(L:ℝ))
    (hδ : 0≤δ) (hη : 0≤η) :
    let v := width M u w
    let p := RowRecursionPrice.rows L u s
    let hu : 1≤u := (by obtain ⟨a,b,_⟩ := RowRecursionPrice.scale x;omega)
    let hp : 1≤p := (by have g := (RowRecursionPrice.dimensions x).2.1; have := x.extend; unfold p;omega)
    Enc E (RowRecursionChild.cap M u w) u w hu δ →
    Enc F (RowRecursionChild.cap M p v) p v hp η →
    Enc (fork X T M u w (pack N L M u s w) E F) M s w (by have := x.extend;omega)
      (δ+(6*tolerance α L+tolerance α L+η)) := by
  intro v p hu hp he hf
  obtain ⟨a,b,c,_⟩ := RowRecursionPrice.dimensions x
  have hd : 2≤2*delta L u := by have := (RowRecursionPrice.cut_ok x).2.1;omega
  have hM := (RowRecursionPrice.scale x).2.2.2
  have z := x.upper.trans (Nat.mul_le_mul_left 2 x.site)
  refine fork_run hM (up_pos x) hd z hδ a c he ?_
  apply lower_run ht ho hk x hX ha hA hm hs hg hi hb hL hη
  have transport (i j : ℕ) (e : i=j) (a : 1 ≤ i) (b : 1 ≤ j)
      (g : Enc F (RowRecursionChild.cap M j v) j v b η) :
      Enc F (RowRecursionChild.cap M i v) i v a η := by
    subst j
    exact g
  exact transport _ _ b _ hp hf

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end

-- Recursive Compiler Market Broad Branch
section

/-! Add both row routes and the three child visits. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open MainSwap.Wide (Pool Raw)
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)

open RowRecursionPrint.Stage (allowance)
open RowExtension (Paid)
open Ledger (serial spectator)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}
open InteractionLayerNext (Installed)
open RowExtension.Integrated (fields_fast)
open RowRecursionChild (cap)
open Direct (guard_pos)
open Branch (branch branch_print Valid encode up_pos prepare prepare_charge ordinaryCost)
open Splice (gap peak)
open MainPhysical (joinBank)
variable {table : ℕ → ℕ → ℕ → Library}

open MainSwap.Wide (Pool Raw)

theorem fork_charge (x : Input L M u s w) (hm : (M:ℝ)≤Real.exp N)
    (q : Ledger.Broad.four T lib b₀ H (pack N L M u s w))
    (he : Paid lib E.2 J X₀ H) (hf : Paid lib F.2 j Y H)
    (hg : Paid lib (X (2*delta L u*width M u w) (width M u w)).2 l Z H) :
    let z := pack N L M u s w
    Strict.UniformStop.bothWays lib (fork X T M u w z E F)
      (J+j+ordinaryCost M N b₀+3*l) (X₀+Y+4*b₀+3*Z) H := by
  intro z
  have p := (RowRecursionPrice.scale x).2.2.2
  have n := up_pos x
  have hu : u≤2*M := x.site.trans (by omega)
  have a := prepare_charge (E:=E) p n hu (min_le_left _ _) he
  have b := Ledger.Broad.linear x q (fun _ => F) (request X) hf (request_bill (X:=X) x hm hg)
  rw [fork_eq X p n]
  have g := serial (x:=prepare p n u E) (y:=lower X T z F) a b
  exact Permutation.price g (by unfold ordinaryCost;omega) (by omega)

open Branch (Setup clocks ledger bank dimension unitCost base ordinary_bound)
variable (env : Setup V T table t K e L m d α)
include env

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end

-- Recursive Compiler Market Broad Rotor
section

/-! Full-space swap implementation of the rotor step of recursive substitution. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open MainSwap.Wide (Pool Raw)
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed)
open RowHalvingScale (Input rect fourier)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance width boundary)
open Direct.Explicit (Box)
variable {L M r v t K e A i N n d j w : ℕ} {V T : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library} {X : Family}

theorem equipped (h : InstalledAt V table t L M)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) :
    PermutationCalls.Broad.regular V (joinBank table (L^2)) t L M r v A := by
  have hr := (RowHalvingScale.data x).2.2.1
  intro a y
  obtain ⟨_,hm,_,hD,ha',_,_,_,_,he,_⟩ := (PermutationNetwork.accuracy x ha hB hb).1 a y
  exact h a.D hm (by omega) ha' he

theorem device_maps (ht : Printed T) (ho : Raw V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (h : InstalledAt V table t L M)
    (hp : 0 < (A:ℝ)) (hL : 840+5*B+((A:ℝ)+1) ≤ (L:ℝ)) (i : ℕ)
    (hf : complete X (tolerance A L/8)) :
    let u := device X T (job L M r v A i)
    ∀ y : InitLaunch.Domain M r v,
      let a := InitWires.src y.val
      let b := permuted (RowHalvingScale.data x).2.2.1 y
      let err := Real.exp (-(A:ℝ)*L)
      Maps u a b err ∧ Maps (Insertion.undo u) b a err := by
  intro u y
  have he : 0 ≤ tolerance A L := (Real.exp_pos _).le
  have q := PermutationCalls.Broad.action ht ho hn x ha hB hb (equipped h x ha hB hb)
    hp hL he he le_rfl (by rw [two_mul]) i PermutationPreparation.machine (block X 3) (block X 2)
    (PermutationPreparation.prepared x A i) (children x hB hb i hf) y
  exact ⟨q,q.reverse⟩

open Direct.Explicit
open RowEncoding (Lock)
open Permutation (material scale constant area)

theorem tariff (X : Family) (ht : Printed T) (ho : Raw V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (h : InstalledAt V table t L M)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    let u := device X T (job L M r v A i)
    let b := constant * scale M (L^2) e
    Strict.UniformStop.bothWays (joinBank table (L^2)) u
      (b + total X L M r v) (scale M (L^2) e) (((M:ℝ)/r)*((L^2:ℕ):ℝ)^e) := by
  intro u b
  have p := equipped h x ha hB hb
  obtain ⟨g,hg,q⟩ := net X ht ho hn x ha hB hb p hp i
  have f := (Permutation.Broad.coverage ho hn x ha hB hb p).expand q
  have eq : ((PermutationCalls.codes L M r v A).map (fun _ => M*(L^2)^e)).sum =
      Permutation.area L M r A e := by
    rw [List.map_const',List.sum_replicate,Permutation.label_count,smul_eq_mul]
    rfl
  rw [eq] at f
  obtain ⟨a,c⟩ := Permutation.budget x ha hB hb e
  change g ≤ material L M r A e + total X L M r v at hg
  exact Permutation.price (X:=u) f (by unfold b;omega) c

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end

-- Recursive Compiler Market Broad Orient
section

/-! Full-space swap implementation of the orient step of recursive substitution. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open MainSwap.Wide (Pool Raw)
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed)
open RowHalvingScale (Input rect fourier)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance width boundary)
open Direct.Explicit (Box)
variable {L M r v t K e A i N n d j w : ℕ} {V T : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library} {X : Family}

open RowExtension (Paid)
open Ledger (serial)
open Direct (Enc)
open InteractionLayerNext (chain_printed)
open InteractionLayerNext.Rows (directed)
open SignedTransposition (exchanged exchanged_fast exchanged_job steps)
open Strict.UniformStop (bothWays dual)
open Splice (peak raise_peak peak_bound steps_paid gap terminal terminal_action)
open Permutation (start)
variable {E : Cell} {U : Machine} {a δ : ℝ} {J k : ℕ}

theorem site_port (ht : Printed T) (ho : Raw V T t K e) (h : InstalledAt V table t L M)
    (hX : complete X (tolerance ⌈a⌉₊ L/8)) (ha : 0<a) (hB : 0≤B) (hx : ((r*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L)
    (x : Input L M r w) (hw : w ≤ d) (i : ℕ) :
    let z := job L M r w ⌈a⌉₊ i
    Permutation.exact_output x (device X T z) a ∧
    Paid (joinBank table (L^2)) (device X T z).2
      (portFee X L M r w e) (M*L^(2*(e+8))) (peak L M d e) := by
  obtain ⟨hn,hb,hr⟩ := Permutation.stages hL
  rw [add_assoc (840+5*B)] at hr
  have hg := tariff X ht ho hn x hx hB hb h (ha.trans_le (Nat.le_ceil a)) i
  unfold Permutation.scale at hg
  rw [Nat.cast_pow,← pow_mul,← pow_mul] at hg
  refine ⟨?_,raise_peak hg.1 (peak_bound x hw e)⟩
  intro y
  have q := device_maps ht ho hn x hx hB hb h (ha.trans_le (Nat.le_ceil a)) hr i hX y
  have le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (Nat.le_ceil a))
    (Nat.cast_nonneg (α:=ℝ) L))
  exact ⟨q.1.weaken le,q.2.weaken le⟩

theorem closing (ht : Printed T) (ho : Raw V T t K e) (h : InstalledAt V table t L M)
    (hX : complete X (tolerance ⌈a⌉₊ L/8)) (ha : 0<a) (hB : 0≤B) (hx : ((M*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L) (x : Input L M M w) (i : ℕ)
    (he : Enc E M M w (by have := (RowHalvingScale.data x).2.2.1;omega) δ)
    (hp : Paid (joinBank table (L^2)) E.2 J k (peak L M w e)) :
    let z := close X T (job L M M w ⌈a⌉₊ i) E
    (∃ hw : RectRegisters.W M ≤ z.1,
      Direct.Explicit.Restricted.Action (F:=directed z true) w hw (δ+gap a L)) ∧
    bothWays (joinBank table (L^2)) z (J+portFee X L M M w e)
      (k+M*L^(2*(e+8))) (peak L M w e) := by
  obtain ⟨f,p⟩ := site_port ht ho h hX ha hB hx hL x le_rfl i
  let u := device X T (job L M M w ⌈a⌉₊ i)
  exact ⟨Splice.terminal_action (p:=E) (u:=u) (RowHalvingScale.data x).2.2.1 he (fun y => (f y).1),
    dual (serial (x:=E) (y:=directed u true) hp p.dagger)⟩

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end
