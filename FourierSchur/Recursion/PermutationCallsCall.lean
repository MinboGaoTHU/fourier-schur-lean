import FourierSchur.RowOperations.RowExtensionPrinterChain
import FourierSchur.CircuitPrimitives.PermutationNetworkPair
import FourierSchur.RowOperations.RowCircuitGeneratorInput
import FourierSchur.PulseCircuits.RegisterLoadingCut
import FourierSchur.CollectiveSwaps.Paths
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.PulseGeneration.Flag
import FourierSchur.Recursion.Direct

-- Permutation Calls Call
section

/-! The two changes in a halving round are actual ordered gates. The
direction bit selects a dagger and does not alter the device key. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls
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

theorem supplied (hT : Ordered V T t K e) (hn : K ≤ N)
    (h : Input L M r v) (ha : a ∈ calls L M r v i)
    (hv : Valid M r N a) (hi : Ready V lib t N M a) :
    let c := T (key N (recover L r v a))
    c.1 ≤ M*N^e ∧ PhysicalAction c M a.change.alphabet a.change.limit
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
  obtain ⟨G,R,δ,hg,hs⟩ := hi
  have q := hT N hn M a.change.alphabet a.change.limit a.D b.2.2.1 b.2.2.2 lib G R δ
  dsimp only at q
  rw [hz] at q
  obtain ⟨⟨_,ht⟩,hact⟩ := q (PermutationNetwork.valid_input h hv) hp hb hg hs
  change (T (key N b)).1 ≤ _ ∧ PhysicalAction (T (key N b)) _ _ _ _ _
  rw [key,hm,hd,hw,hD]
  exact ⟨ht.1,hact⟩

theorem on_state {c : PermutationNetwork.Device} (hd : 2 ≤ d) (hr : r ≤ d)
    (h : PhysicalAction c M d v θ ε) (y : Domain M r v) :
    Maps c (state hd hr 1 y) (state hd hr θ y) ε := by
  have p := h (by omega)
  have hp : RowHalvingPrint.pairBits M d ≤ c.1 := by
    obtain ⟨hw,_⟩ := p
    exact hw
  exact ⟨hp,hp,Order.half_error hd hr p zero_lt_one hp y⟩

theorem signed_call (T : Machine) (L a : ℕ) (x : Token) :
    let c := Rows.directed (T (key (L^2) x)) x.1.2.2.2
    Billed (Extended (Lock T)) c.2 0 [label L (x,a)] := by
  have h := Lock.print (T:=T) (label L (x,a))
  rw [(RowEncoding.tag_read L (x,a)).2] at h
  dsimp only [Rows.directed]
  split
  · exact .call (.inverse (.seed h))
  · exact .call (.seed h)

theorem billed_at (T : Machine) (L M r v A i : ℕ) :
    Billed (Extended (Lock T)) (runAt T (job L M r v A i)).2 0
      [label L (requestAt L M r v (explicitJ L M r A) i,A)] := by
  rw [runAt,PermutationNetwork.fetch_job]
  exact signed_call T L A _

end FourierSchur.PermutationCalls

end
end

-- Permutation Calls Line
section

/-! Print the successive pairs on one common register bank. The last
width is counted twice so that the index used on *all* binary inputs is
bounded by the same sum, including the formal empty range. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Line
open Model SmallUniform InteractionLayerNext QueryPhysical
open EffectiveLibraryBits A2TM
open RecursiveCompiler (Maps)

abbrev UnitGate := Σ n, Circuit n
abbrev Table := ℕ → UnitGate
def select (k : ℕ → ℕ) (q i : ℕ) := Nat.pair q (min i (k q - 1))
def room (k : ℕ → ℕ) (U : Table) (q : ℕ) :=
  ((List.range (k q + 1)).map (fun i => (U (select k q i)).1)).sum

variable {k : ℕ → ℕ} {U : Table} {q i j : ℕ}

theorem at_index (hi : i < k q) : select k q i = Nat.pair q i := by
  unfold select
  rw [min_eq_left (by omega)]

theorem fits (k : ℕ → ℕ) (U : Table) (q i : ℕ) :
    (U (select k q i)).1 ≤ room k U q := by
  have bound (l : List ℕ) (n : ℕ) (hn : n ∈ l) : n ≤ l.sum := by
    induction l with
    | nil => simp at hn
    | cons b bs ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hn with rfl | hn
      · exact Nat.le_add_right _ _
      · exact (ih hn).trans (Nat.le_add_left _ _)
  refine bound _ _ (List.mem_map.mpr ⟨min i (k q - 1),List.mem_range.mpr (by omega),?_⟩)
  simp only [select,min_assoc,min_self]

theorem room_bound {W : ℕ} (hk : 0 < k q)
    (h : ∀ i < k q, (U (Nat.pair q i)).1 ≤ W) :
    room k U q ≤ (k q + 1)*W := by
  have b (l : List ℕ) :
      (l.map (fun i => (U (select k q i)).1)).sum ≤ l.length*W := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm _ W]
      exact Nat.add_le_add (h (min i (k q - 1)) (by omega)) ih
  simpa only [List.length_range,room] using b (List.range (k q + 1))

def row (k : ℕ → ℕ) (U : Table) (q i : ℕ) : Circuit (room k U q) :=
  widen (fits k U q i) (U (select k q i)).2

def build (k : ℕ → ℕ) (U : Table) (q : ℕ) : UnitGate :=
  ⟨room k U q,(List.range (k q)).flatMap (row k U q)⟩

theorem select_fast {α : Type} [Data α] {a b : α → ℕ}
    (hk : Fast k) (ha : Fast a) (hb : Fast b) :
    Fast (fun z => select k (a z) (b z)) :=
  TMPair.pair.comp (ha.pair (min_fast.comp
    (hb.pair (EffectiveLibraryBinary.nat_sub.comp ((hk.comp ha).pair (fast_const 1))))))

theorem room_fast (hk : Small k) (hu : Printed U) : Fast (room k U) := by
  have p := fast_id (α:=ℕ × Ix)
  exact fast_sum (f:=fun q i => (U (select k q i)).1) (hk.add (Small.const 1))
    (hu.1.comp (select_fast hk.binary p.fst (Small.of_fast p.snd).binary))

theorem printed (hk : Small k) (hu : Printed U) (hn : ∀ z, 1 ≤ (U z).2.length) :
    Printed (build k U) := by
  have hw := room_fast hk hu
  have ht := hu.reindex (select_fast hk.binary TMPair.unpair.fst TMPair.unpair.snd)
  have ha := widen_uniform ht.2.1 (hw.comp TMPair.unpair.fst)
    (fun z => fits k U z.unpair.1 z.unpair.2)
  have hl (z : ℕ) (l : List ℕ) : l.length ≤ (l.flatMap (row k U z)).length := by
    induction l with
    | nil => exact le_rfl
    | cons i l ih =>
      rw [List.length_cons,List.flatMap_cons,List.length_append,row,widen_length]
      have := hn (select k z i)
      omega
  have hf := uniform_range (row k U) hw hk.binary
    (fun z => by simpa only [List.length_range,rows] using hl z (List.range (k z))) ha
  exact ⟨hw,hf,TMAdjoint.uniform_dagger hf⟩

theorem row_bill {lib : Library} {g : ℕ} {s : List ℕ} (hi : i < k q)
    (h : Billed (Extended lib) (U (Nat.pair q i)).2 g s) :
    Billed (Extended lib) (row k U q i) g s := by
  have ht : Billed (Extended lib) (U (select k q i)).2 g s := by
    rw [at_index hi]
    exact h
  exact ht.place (widenLayout (fits k U q i))

theorem billed {lib : Library} {g : ℕ} {s : ℕ → List ℕ}
    (h : ∀ i < k q, ∃ a ≤ g, Billed (Extended lib) (U (Nat.pair q i)).2 a (s i)) :
    ∃ a ≤ k q*g, Billed (Extended lib) (build k U q).2 a ((List.range (k q)).flatMap s) := by
  have aux (l : List ℕ) (hl : ∀ i ∈ l, i < k q) :
      ∃ a ≤ l.length*g, Billed (Extended lib) (l.flatMap (row k U q)) a (l.flatMap s) := by
    induction l with
    | nil => exact ⟨0, Nat.zero_le _, .gates []⟩
    | cons i l ih =>
      have hi := hl i List.mem_cons_self
      obtain ⟨a,ha,hb⟩ := h i hi
      obtain ⟨b,hc,hd⟩ := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      refine ⟨a+b,?_,(row_bill hi hb).seq hd⟩
      rw [List.length_cons,Nat.succ_mul]
      omega
  simpa only [List.length_range,build] using aux (List.range (k q)) (fun _ h => List.mem_range.mp h)

end FourierSchur.PermutationCalls.Line

end
end

-- Permutation Calls Round
section

/-! One actual halving round. The paid alphabet changes bracket the
sole ordinary instruction, a reversible removal of the high letter bits. -/
set_option autoImplicit false
set_option maxHeartbeats 1240000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls
open Model SmallUniform QueryPhysical InteractionLayerNext
open TransformReduction (Machine)
open RowHalvingPrint (explicitJ level initialWidth requestAt bridgeKey)
open PermutationNetwork (job runAt jump)
open RowEncoding (Lock label)
open EffectiveLibraryBits A2TM

def axis (L M r A i : ℕ) := level L r (explicitJ L M r A) i
def step (T : Machine) (L M r v A i : ℕ) :=
  chain (runAt T (job L M r v A (2*i))) (chain
    (jump (bridgeKey M (axis L M r A i))) (runAt T (job L M r v A (2*i+1))))

def ticks (q : ℕ) :=
  explicitJ (Nat.clog 2 q.unpair.1.unpair.1) q.unpair.2.unpair.1
    q.unpair.2.unpair.2.unpair.1 (Nat.clog 2 q.unpair.1.unpair.2)

def selectStep (T : Machine) (z : ℕ) :=
  let q := z.unpair.1
  step T (Nat.clog 2 q.unpair.1.unpair.1) q.unpair.2.unpair.1
    q.unpair.2.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.2.unpair.1
    (Nat.clog 2 q.unpair.1.unpair.2) z.unpair.2

def loop (T : Machine) : Machine := Line.build ticks (selectStep T)

theorem ticks_job (L M r v A j : ℕ) : ticks (job L M r v A j) = explicitJ L M r A := by
  simp only [ticks,job,Nat.unpair_pair,Nat.clog_pow 2 _ (by decide)]

theorem at_job (T : Machine) (L M r v A j i : ℕ) :
    selectStep T (Nat.pair (job L M r v A j) i) = step T L M r v A i := by
  simp only [selectStep,job,Nat.unpair_pair,Nat.clog_pow 2 _ (by decide)]

theorem ticks_small : Small ticks := by
  have q := TMPair.unpair.comp TMPair.unpair.fst
  have w := TMPair.unpair.comp TMPair.unpair.snd
  have u := TMPair.unpair.comp w.snd
  exact RowHalvingPrint.explicitJ_small (RowHalvingPrint.small_clog.comp q.fst)
    w.fst u.fst (RowHalvingPrint.small_clog.comp q.snd)

theorem axis_fast {l m u a i : ℕ → ℕ} (hl : Small l) (hm : Fast m)
    (hu : Fast u) (ha : Small a) (hi : Fast i) :
    Fast (fun z => axis (l z) (m z) (u z) (a z) (i z)) := by
  have hj := RowHalvingPrint.explicitJ_small hl hm hu ha
  have hs := small_of_cap (EffectiveLibraryBinary.nat_sub.comp
    (hj.binary.pair (nplus hi (fast_const 1)))) hj (fun _ => Nat.sub_le _ _)
  exact nprod (A2TMSqrt.power hs) (RowHalvingPrint.base_fast hl.binary hu)

theorem selected {T : Machine} (ht : Printed T) : Printed (selectStep T) := by
  have top := TMPair.unpair.comp TMPair.unpair.fst
  have q := TMPair.unpair.comp top.fst
  have w := TMPair.unpair.comp top.snd
  have u := TMPair.unpair.comp w.snd
  have y := TMPair.unpair.comp u.snd
  have l := RowHalvingPrint.small_clog.comp q.fst
  have a := RowHalvingPrint.small_clog.comp q.snd
  have h := PermutationNetwork.runAt_printed ht
  have hx := nprod (fast_const 2) TMPair.unpair.snd
  have h₁ := h.reindex (PermutationNetwork.job_fast l w.fst u.fst y.fst a hx)
  have h₂ := h.reindex (PermutationNetwork.job_fast l w.fst u.fst y.fst a
    (nplus hx (fast_const 1)))
  have hb := PermutationNetwork.jump_printed.reindex
    (RowHalvingPrint.bridgeKey_fast w.fst (axis_fast l w.fst u.fst a TMPair.unpair.snd))
  exact chain_printed h₁ (chain_printed hb h₂)

theorem occupied (T : Machine) (L M r v A i : ℕ) :
    1 ≤ (step T L M r v A i).2.length := by
  have h (z : ℕ) : 1 ≤ (jump z).2.length :=
    (RowHalvingPrint.shrink_fee (Nat.succ_pos z.unpair.1) (2*z.unpair.2) z.unpair.2).1
  rw [step,chain_length,chain_length]
  exact (h _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))

theorem loop_printed {T : Machine} (ht : Printed T) : Printed (loop T) :=
  Line.printed ticks_small (selected ht) (fun _ => occupied T _ _ _ _ _ _)

def names (L M r v A i : ℕ) :=
  [label L (requestAt L M r v (explicitJ L M r A) (2*i),A),
   label L (requestAt L M r v (explicitJ L M r A) (2*i+1),A)]

theorem chain_paid {lib : Library} {u v : Line.UnitGate} {a b : ℕ} {s t : List ℕ}
    (h : Billed (Extended lib) u.2 a s) (g : Billed (Extended lib) v.2 b t) :
    Billed (Extended lib) (chain u v).2 (a+b) (s++t) :=
  (h.place (widenLayout (le_max_left u.1 v.1))).seq
    (g.place (widenLayout (le_max_right u.1 v.1)))

theorem step_bill (T : Machine) (L M r v A i : ℕ) :
    Billed (Extended (Lock T)) (step T L M r v A i).2
      (jump (bridgeKey M (axis L M r A i))).2.length (names L M r v A i) := by
  let u := jump (bridgeKey M (axis L M r A i))
  have p := chain_paid (u:=u) (v:=runAt T (job L M r v A (2*i+1)))
    (.gates u.2) (billed_at T L M r v A (2*i+1))
  have h := chain_paid (u:=runAt T (job L M r v A (2*i))) (v:=chain u
    (runAt T (job L M r v A (2*i+1)))) (billed_at T L M r v A (2*i)) p
  rw [zero_add] at h
  exact h

end FourierSchur.PermutationCalls

end
end

-- Permutation Calls Round Action
section

/-! A physical round starts and ends at deformation one. No residual
letter register is kept after the packed shrink. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls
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

def slotWidth (L M r A e : ℕ) :=
  max (M*(L^2)^e) (12*M*(initialWidth L M r A+1))

def regular (V : Machine) (lib : Library) (t L M r v A : ℕ) :=
  ∀ c ∈ calls L M r v (explicitJ L M r A), Ready V lib t (L^2) M c

theorem select_run {X : Type} {m n : ℕ} {u : PermutationNetwork.Device}
    {x : X → Space m} {y : X → Space n} {ε : ℝ}
    (h : PermutationNetwork.Runs u x y ε) (z : X) : Maps u (x z) (y z) ε := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b,(h z).1⟩

theorem pasted {X U Y : RecursiveCompiler.Cell} {m n a b : ℕ}
    {x : Space m} {z : Space n} {w : Space a} {y : Space b} {δ ε : ℝ}
    (i : Maps X x z δ) (j : Maps U z w ε) (k : Maps Y y w δ) (q : δ ≤ ε) :
    Maps (chain (Rows.directed X false) (chain U (Rows.directed Y true))) x y (3*ε) :=
  (i.seq (j.seq k.reverse)).weaken (by linarith only [q])

theorem round_action (hT : Ordered V T t K e) (hn : K ≤ L^2) (h : Input L M r v)
    (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A)
    (hi : i < explicitJ L M r A) :
    let j := axis L M r A i
    let z := step T L M r v A i
    z.1 ≤ slotWidth L M r A e ∧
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
  refine ⟨?_,lm,hj,hr,?_⟩
  · unfold z step
    rw [chain_width,chain_width,PermutationNetwork.runAt_eq T h hu,
      PermutationNetwork.runAt_eq T h hd]
    exact max_le (wu.trans (le_max_left _ _))
      (max_le (wm.trans (le_max_right _ _)) (wd.trans (le_max_left _ _)))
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

end FourierSchur.PermutationCalls

end
end

-- Permutation Calls Line Run
section

/-! Accumulated norm error at each prefix of the common-bank driver.
The intermediate words may have different lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.PermutationCalls.Line
open Model SmallUniform
open RecursiveCompiler (Maps)
variable {k : ℕ → ℕ} {U : Table} {q i n m : ℕ} {ε : ℝ}

theorem row_maps {x : Space n} {y : Space m} (hi : i < k q)
    (h : Maps (U (Nat.pair q i)) x y ε) :
    Maps ⟨room k U q,row k U q i⟩ x y ε := by
  have h' : Maps (U (select k q i)) x y ε := by
    rw [at_index hi]
    exact h
  obtain ⟨a,b,e⟩ := h'
  have j := fits k U q i
  refine ⟨a.trans j,b.trans j,?_⟩
  change ‖run (widen j (U (select k q i)).2) (ReachPad (a.trans j) x) -
    ReachPad (b.trans j) y‖ ≤ ε
  rw [← ReachPad_comp a j,← ReachPad_comp b j,widen_run,← map_sub,LinearIsometry.norm_map]
  exact e

theorem maps {w : ℕ → ℕ} (x : ∀ i, Space (w i)) (hk : 0 < k q)
    (h : ∀ i < k q, Maps (U (Nat.pair q i)) (x i) (x (i+1)) ε) :
    Maps (build k U q) (x 0) (x (k q)) ((k q:ℝ)*ε) := by
  let runTo (i : ℕ) := (List.range i).flatMap (row k U q)
  have init := row_maps hk (h 0 hk)
  obtain ⟨a,_⟩ := init
  have aux (i : ℕ) (hi : i ≤ k q) :
      Maps ⟨room k U q,runTo i⟩ (x 0) (x i) ((i:ℝ)*ε) := by
    induction i with
    | zero =>
      refine ⟨a,a,?_⟩
      change ‖ReachPad a (x 0) - ReachPad a (x 0)‖ ≤ (↑(0:ℕ):ℝ)*ε
      simp
    | succ i ih =>
      obtain ⟨b,c,e⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨_,d,f⟩ := row_maps hi (h i hi)
      refine ⟨b,d,?_⟩
      change ‖run (runTo (i+1)) (ReachPad b (x 0)) - ReachPad d (x (i+1))‖ ≤ _
      have hr : runTo (i+1) = runTo i ++ row k U q i := by
        simp [runTo,List.range_succ]
      rw [hr,run_append,Nat.cast_succ,add_mul,one_mul]
      refine (norm_sub_le_norm_sub_add_norm_sub _
        (run (row k U q i) (ReachPad c (x i))) _).trans (add_le_add ?_ f)
      rw [← map_sub,LinearIsometryEquiv.norm_map]
      exact e
  exact aux _ le_rfl

end FourierSchur.PermutationCalls.Line

end
end

-- Permutation Calls Loop
section

/-! The complete physical halving loop, at a single binary address.
Its bill counts the two real T gates per round, in execution order,
and only the intervening packed converters as ordinary gates. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls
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

theorem positive_depth (h : Input L M r v) (A : ℕ) : 0 < explicitJ L M r A := by
  obtain ⟨hl,hu,hr,hm,_,_,_,_,hd⟩ := RowHalvingScale.data h
  by_contra! hn
  have hh := (RowHalvingPrint.explicitJ_le (by omega : 0 < r)).mp hn
  have hpos : 0 < size (base L r) 0 := (show 0 < r by omega).trans_le
    ((Nat.le_add_right _ _).trans (RowHalving.base_le ..))
  have hg := (InitSchedule.iff_fits hpos).mp hh
  simp only [size,pow_zero,one_mul] at hg
  have hx : M ≤ M * 2^(InitSchedule.precision A L) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have ha := (Nat.pow_le_pow_left hx 2).trans hg
  have hc := (Nat.mul_le_mul_right M (show 3 ≤ M by have := h.site; omega))
  rw [pow_two] at ha
  have := h.site
  omega

def charge (L M r A : ℕ) := explicitJ L M r A * (48*M*(initialWidth L M r A+1))
def width (L M r A e : ℕ) := (explicitJ L M r A+1)*slotWidth L M r A e
def loss (L M r A : ℕ) := (explicitJ L M r A:ℝ)*(3*tolerance A L)
def transcript (L M r v A : ℕ) :=
  (List.range (2*explicitJ L M r A)).map
    (fun i => label L (requestAt L M r v (explicitJ L M r A) i,A))

theorem pairs (L M r v A : ℕ) :
    (List.range (explicitJ L M r A)).flatMap (names L M r v A) = transcript L M r v A := by
  have aux (k : ℕ) (f : ℕ → ℕ) :
      (List.range k).flatMap (fun i => [f (2*i),f (2*i+1)]) =
        (List.range (2*k)).map f := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ,List.flatMap_append,ih,show 2*(k+1) = 2*k+1+1 by omega,
        List.range_succ,List.range_succ]
      simp [List.append_assoc]
  exact aux _ (fun i => label L (requestAt L M r v (explicitJ L M r A) i,A))

def point (h : Input L M r v) (y : Domain M r v) (J i : ℕ) :
    Space (pairBits M (size (base L r) (J-i))) :=
  state ((RowHalvingScale.data h).2.2.1.trans ((Nat.le_add_right _ _).trans
    (RowHalving.base_le ..))) ((Nat.le_add_right _ _).trans (RowHalving.base_le ..)) 1 y

theorem at_step (h : Input L M r v) (y : Domain M r v) {J : ℕ} (hi : i < J)
    (hu : d = 2*size (base L r) (J-(i+1))) (hd : 2 ≤ d) (hr : r ≤ d)
    {w : ℕ} {b : Space w} {c : Line.UnitGate} {ε : ℝ} :
    Maps c (state hd hr 1 y) b ε → Maps c (point h y J i) b ε := by
  have he : d = size (base L r) (J-i) := by
    rw [show J-i = J-(i+1)+1 by omega,RowHalving.size_next]
    exact hu
  clear hu
  subst d
  exact fun g => g

theorem at_zero (h : Input L M r v) (y : Domain M r v) (J : ℕ)
    (hd : 2 ≤ base L r) (hr : r ≤ base L r)
    {n : ℕ} {b : Space n} {c : Line.UnitGate} {ε : ℝ} :
    Maps c b (point h y J J) ε → Maps c b (state hd hr 1 y) ε := by
  have aux {d : ℕ} (hd' : 2 ≤ d) (hr' : r ≤ d) (he : d = base L r) :
      Maps c b (state hd' hr' 1 y) ε → Maps c b (state hd hr 1 y) ε := by
    subst d
    exact id
  exact aux (d:=size (base L r) (J-J)) (hd.trans (RowHalving.base_le ..))
    (hr.trans (RowHalving.base_le ..)) (by simp [size])

theorem loop_action (hT : Ordered V T t K e) (hn : K ≤ L^2) (h : Input L M r v)
    (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A) (j : ℕ) :
    let z := loop T (job L M r v A j)
    let J := explicitJ L M r A
    let hr : r ≤ base L r := Nat.le_add_right _ _
    let hd : 2 ≤ base L r := (RowHalvingScale.data h).2.2.1.trans hr
    z.1 ≤ width L M r A e ∧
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
  · have hh := Line.room_bound (U:=selectStep T) (W:=slotWidth L M r A e) hk
      (fun i hi => (congrArg Sigma.fst (same i)).le.trans (body i hi).1)
    rw [eq] at hh
    exact hh
  constructor
  · have hh := Line.billed (U:=selectStep T) (k:=ticks) (q:=q) (s:=names L M r v A)
      (lib:=Lock T) (g:=48*M*(initialWidth L M r A+1)) (fun i hi => by
        rw [same i]
        exact ⟨_,(body i hi).2.1,step_bill T L M r v A i⟩)
    rw [eq,pairs] at hh
    exact hh
  intro y
  have hy (i : ℕ) (hi : i < ticks q) :
      Maps (selectStep T (Nat.pair q i)) (point h y J i)
        (point h y J (i+1)) (3*tolerance A L) := by
    rw [same i]
    obtain ⟨hj,hj',u⟩ := (body i hi).2.2
    exact at_step h y (hi.trans_eq eq) (d:=2*axis L M r A i) rfl
      (by omega) (by omega) (u y)
  have hh := Line.maps (U:=selectStep T) (point h y J) hk hy
  rw [eq] at hh
  exact at_zero h y J hd hr hh

end FourierSchur.PermutationCalls

end
end

-- Permutation Calls End
section

/-! The last two pairs use the same ordered alphabet supplier as the
halving loop. Their bounds and address are derived from the original
schedule. The two child encoders are inserted between these pairs. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls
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

def highRows (L r : ℕ) := 2*delta L r + (base L r-r)

def machine (U T E F : Machine) (z : ℕ) :=
  chain (U z) (chain (loop T z) (inverseEnd T E F z))

theorem printed (hu : Printed U) (ht : Printed T) (he : Printed E) (hf : Printed F) :
    Printed (machine U T E F) :=
  chain_printed hu (chain_printed (loop_printed ht) (RecursiveCompiler.Direct.binary ht he hf))

theorem closing (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hB : 0 ≤ B) (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A) :
    let N := L^2
    (M:ℝ) ≤ Real.exp N ∧ ((base L r+v:ℕ):ℝ) ≤ Real.exp N ∧
    ∃ G R ε, G ≤ N^t ∧ Installed V lib N M (base L r+v) G R ε := by
  let c := undo L r v ⟨M,r,v,false⟩
  have hc : c ∈ calls L M r v (explicitJ L M r A) := by
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨⟨M,r,v,false⟩,
      List.mem_reverse.mpr (by simp [RowRecursionPrice.changes]),rfl⟩))
  have hv := (PermutationNetwork.accuracy h ha hB hb).1 c hc
  exact ⟨hv.2.2.1,hv.2.2.2.2.2.2.2.2.2.1,hs c hc⟩

theorem shift_domain {d s : ℕ} {u : Line.UnitGate} (hd : 2 ≤ d) (hs : 2 ≤ s)
    (he : d = r) (hw : s = base L r) (hr : d ≤ s)
    (f : ∀ y : Domain M d v, Maps u (state hs hr 1 y) (permuted hd y) ε) :
    ∀ hx : 2 ≤ r, ∀ y : Domain M r v, Maps u
      (state (hx.trans (Nat.le_add_right r (delta L r))) (Nat.le_add_right _ _) 1 y)
      (permuted hx y) ε := by
  subst d s
  exact fun _ => f

theorem terminal (ht : Printed T) (hT : Ordered V T t K e) (hn : K ≤ L^2)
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
  obtain ⟨hm,hw,G,R,ε,hg,hi⟩ := closing h ha hB hb hs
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
  exact RecursiveCompiler.Direct.execute (E:=E) (F:=F) ht hT hn h hp hA hm hw hg hi
    ha hL hη hζ A i y hE hF

end FourierSchur.PermutationCalls

end
end
