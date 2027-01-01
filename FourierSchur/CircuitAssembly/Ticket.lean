import FourierSchur.CircuitAssembly.Charge
import FourierSchur.Workspace.Ledger
import FourierSchur.Discretization.GridGroverInput
import FourierSchur.CircuitAssembly.Budget
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.Workspace.Core
import FourierSchur.Recursion.TapePrice

-- Main Install Ticket
section

/-! Refine every actual library insertion to its original request.
The refined bill uses the request identifier as its label. Forgetting it
recovers the list of dimensions in the layer bill, in the same order.
Adjoints reverse both lists. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.MainInstall.Ticket
open Model Control QueryPhysical
open OriginalAlphabet
open PulseSlot.Variable PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Digit
open PulseSlot.Variable.Physical.Digit.Unified (poolWith)
open Query.Wire (fan fanAccuracy fan_level sites height)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
variable [e : Source]
variable {n b z g M d L r : ℕ} {A a : ℝ} {C : Circuit n} {l : List ℕ}

def named (A : ℝ) (r : ℕ) (a : ℝ) (M d L : ℕ) : Library :=
  fun m y U =>
    (SparseFees.active A r a M d L y ∧
      PulseSlot.Visit.parts (SparseFees.fanBox A r a y) (sizeCall y) 0 m (sizeCall y) U) ∨
    (Digit.active A r a M d L y ∧
      PulseSlot.Visit.parts (targetWith A r a y) (sizeCall y) 0 m (sizeCall y) U)

theorem recover (h : poolWith A r a M d L n b C) :
    ∃ y, sizeCall y = b ∧ named A r a M d L n y C := by
  rcases h with ⟨y,h,hp⟩ | ⟨y,h,hp⟩
  · exact ⟨y,hp.1.symm,Or.inl ⟨h,rfl,hp.2⟩⟩
  · exact ⟨y,hp.1.symm,Or.inr ⟨h,rfl,hp.2⟩⟩

theorem extend (h : Extended (poolWith A r a M d L) n b C) :
    ∃ y, sizeCall y = b ∧ Extended (named A r a M d L) n y C := by
  induction h with
  | seed h =>
    obtain ⟨y,he,hp⟩ := recover h
    exact ⟨y,he,.seed hp⟩
  | inverse _ ih =>
    obtain ⟨y,he,hp⟩ := ih
    exact ⟨y,he,.inverse hp⟩
  | conjugate _ ih =>
    obtain ⟨y,he,hp⟩ := ih
    exact ⟨y,he,.conjugate hp⟩
  | layout f _ ih =>
    obtain ⟨y,he,hp⟩ := ih
    exact ⟨y,he,.layout f hp⟩

theorem translate (h : Billed (Extended (poolWith A r a M d L)) C g l) :
    ∃ ys : List ℕ, ys.map sizeCall = l ∧ Billed (Extended (named A r a M d L)) C g ys := by
  induction h with
  | gates V => exact ⟨[],rfl,.gates V⟩
  | call h =>
    obtain ⟨y,rfl,hp⟩ := extend h
    exact ⟨[y],rfl,.call hp⟩
  | seq _ _ ih ij =>
    obtain ⟨ys,rfl,hy⟩ := ih
    obtain ⟨zs,rfl,hz⟩ := ij
    exact ⟨ys ++ zs,by rw [List.map_append],.seq hy hz⟩

theorem forget (h : Extended (named A r a M d L) n z C) :
    Extended (poolWith A r a M d L) n (sizeCall z) C := by
  induction h with
  | seed h =>
    rcases h with ⟨ha,hp⟩|⟨ha,hp⟩
    · exact .seed (Or.inl ⟨_,ha,hp⟩)
    · exact .seed (Or.inr ⟨_,ha,hp⟩)
  | inverse _ ih => exact .inverse ih
  | conjugate _ ih => exact .conjugate ih
  | layout f _ ih => exact .layout f ih

theorem restore (h : Billed (Extended (named A r a M d L)) C g l) :
    Billed (Extended (poolWith A r a M d L)) C g (l.map sizeCall) := by
  induction h with
  | gates V => exact .gates V
  | call h => exact .call (forget h)
  | seq _ _ ih ij => rw [List.map_append]; exact .seq ih ij

def activeAt (A : ℝ) (r : ℕ) (a : ℝ) (M d L z : ℕ) :=
  SparseFees.active A r a M d L z ∨ Digit.active A r a M d L z

theorem entry (h : Extended (named A r a M d L) n z C) : activeAt A r a M d L z := by
  induction h with
  | seed h => exact h.imp And.left And.left
  | inverse _ ih => exact ih
  | conjugate _ ih => exact ih
  | layout _ _ ih => exact ih

theorem all_active (h : Billed (Extended (named A r a M d L)) C g l) :
    ∀ z ∈ l, activeAt A r a M d L z := by
  induction h with
  | gates => simp
  | call h => simpa using entry h
  | seq _ _ ih ij =>
    intro y hy
    exact (List.mem_append.mp hy).elim (ih y) (ij y)

omit e in
theorem fan_height (h : activeAt A r a M d L z) : Fan.Request.level (fan z) = L :=
  (fan_level z).trans (h.elim (fun t => t.1) (fun t => t.1))

def dense (z : ℕ) : Prop := 2^Physical.field z.unpair.1 ≤ sites z

instance denseDecidable (z : ℕ) : Decidable (dense z) :=
  inferInstanceAs (Decidable (2^Physical.field z.unpair.1 ≤ sites z))

def wordLength (A : ℝ) (r : ℕ) (a : ℝ) (z : ℕ) : ℕ :=
  if dense z then (targetWith A r a z).length else (SparseFees.fanBox A r a z).length

omit e in
theorem parts_length {k w : ℕ} {T : Circuit w} (h : PulseSlot.Visit.parts T k 0 n k C) :
    C.length = T.length := by
  rcases h.2 with h|h
  · exact PulseSlot.Visit.block_length_zero h rfl
  · exact (PulseSlot.Visit.block_length_zero h rfl).trans (dagger_cost _)

theorem length (h : Extended (named A r a M d L) n z C) :
    C.length = wordLength A r a z := by
  induction h with
  | seed h =>
    rcases h with ⟨ha,hp⟩|⟨ha,hp⟩
    · rw [wordLength,if_neg (show ¬ dense _ from not_le.mpr (SparseFees.inputs ha).2.2.2.2)]
      exact parts_length hp
    · rw [wordLength,if_pos (show dense _ from (Digit.inputs ha).2.2.2.2)]
      exact parts_length hp
  | inverse _ ih => rw [dagger_cost,ih]
  | conjugate _ ih => rw [List.length_map,ih]
  | layout _ _ ih => rw [place_length,ih]

theorem sum_length (h : Billed (Extended (named A r a M d L)) C g l) :
    C.length = g + (l.map (wordLength A r a)).sum := by
  induction h with
  | gates V => simp
  | call h => simpa only [List.map_singleton,List.sum_singleton,zero_add] using length h
  | seq _ _ ih ij =>
    rw [append_cost,ih,ij,List.map_append,List.sum_append]
    omega

theorem exact_charge (h : Billed (Extended (poolWith A r a M d L)) C g l) :
    ∃ ys : List ℕ, ys.map sizeCall = l ∧ ys.reverse.map sizeCall = l.reverse ∧
      Billed (Extended (named A r a M d L)) C g ys ∧
      Billed (Extended (named A r a M d L)) (dagger C) g ys.reverse ∧
      C.length = g + (ys.map (wordLength A r a)).sum ∧
      (dagger C).length = g + (ys.reverse.map (wordLength A r a)).sum ∧
      ∀ y ∈ ys, Fan.Request.level (fan y) = L := by
  obtain ⟨ys,rfl,hp⟩ := translate h
  exact ⟨ys,rfl,by rw [List.map_reverse],hp,hp.dagger,sum_length hp,sum_length hp.dagger,
    fun y hy => fan_height (all_active hp y hy)⟩

end FourierSchur.MainInstall.Ticket

end
end

-- Main Install Open
section

/-! Unrestricted binary segment lengths. The finite price merely supplies
the auxiliary bank field. Recursive estimates use Ticket.charge and do
not multiply this price by the number of calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
variable [engine : FourierSchur.MainInstall.Source]
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlusWith Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInputWith bundleWith evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extentWith Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWorkWith machineCircuitWith machineRowWith machineRowsWith machineSizeWith)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWorkWith Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

open QueryPhysical (Library squares)
open GridPrinter.Request (key)
open QueryPulseThreshold (callBits)
variable {D L M₀ : ℕ}
open QueryPhysical (Compiles digitalStep)
open Query.Wire (nativeOrder nativeWorks generated_order machine_liveWith parts_close closesUnderWires)
attribute [local irreducible] HaarFinalParam.bits Physical.field machineSizeWith

open Unified (Range Fragment band)

theorem unpriced_slots [FourierSchur.MainInstall.Fits engine] [FourierSchur.MainInstall.FastWidth engine] (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (ht : Fast T) (hu : Uniform parameters _ Z)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ∃ V : ∀ z, Circuit (machineSizeWith A r a T z), ∃ G : Polynomial ℕ,
      Fast (machineSizeWith A r a T) ∧ Uniform parameters _ V ∧
      ∀ M D L, Range A r a L M D →
        Fragment (menuWith A r a M D L) V A r a L M D G (fun K => band L D ≤ K) := by
  obtain ⟨V,X,F,S,hw,hf,_,h⟩ := orderedWith hA r ha ht hu hb hz
  refine ⟨V,X+F+S+ActiveKeys.radiusRule countPower,hw,hf,?_⟩
  rintro M₀ D L ⟨hl,hd,hD,hM⟩ K j hk hm hj hs
  let z := request L K D j
  have h₁ : 1 ≤ L := (by decide : 1 ≤ 240).trans
    (machine_ready (max_le_iff.mp hl).2).2.1
  have ht₀ := encode h₁ hd hk hm hj hD hM hs hl
  obtain ⟨hl',hd',hD',hK',hk'⟩ := inputs ht₀
  obtain ⟨hx,_,hs₀,⟨g,hg,hu₀,hi₀⟩,he⟩ := h z hl' hd' hD' hK' hk'
  have hw₀ := record_stepWith X F S ht₀ hx hg hs₀ hu₀ hi₀ he
  have ek : sites z = K := (Query.Wire.unpack_key h₁ hk hj).2.2.1
  have ej : cutoff z = j := (Query.Wire.unpack_key h₁ hk hj).2.2.2
  rw [ek,ej] at hw₀
  exact hw₀

end FourierSchur.PulseSlot.Variable.Physical.Digit

namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model QueryPhysical OriginalAlphabet
open Query.Wire (fan fanInput fanAccuracy height cutoff ambient sites)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open DigitalPulse.Edge.Echo.Local (trigger)
open MainInstall (Source Fits FastWidth)
variable [e : Source] {A a : ℝ} {r L M D z : ℕ}

def Supplied (A : ℝ) (r : ℕ) (a : ℝ) (V : ℕ → Σ n, Circuit n) (G : Polynomial ℕ) :=
  Generated V ∧ ∀ M D L, Range A r a L M D →
    ∀ K j, 0 < K → K ≤ M → j ≤ D →
    Receipt (poolWith A r a M D L) (V (request L K D j)) A r a L K j D G

theorem provision [Fits e] [FastWidth e] (hA : 0 ≤ A) (r : ℕ)
    (ha : (power countPower:ℝ) ≤ a) :
    ∃ V G, Supplied A r a V G := by
  obtain ⟨T,P,Z,ht,hu,_,hz⟩ := DiscreteGaussianSpec.gaussian
  obtain ⟨S,X,_,hs,hf,hi⟩ := sparse_issued (P:=P) hA r ha ht hu
    (fun c h => (hz c h).1) (fun c h => (hz c h).2)
  obtain ⟨F,Y,hw,hg,hj⟩ := unpriced_slots (P:=P) hA r ha ht hu
    (fun c h => (hz c h).1) (fun c h => (hz c h).2)
  refine ⟨chosen S F,X+Y,choose_generated hs hw hf hg,?_⟩
  intro M D L hr K j hk hm hd
  exact join_records (level_one hr) (hi M D L hr).2 (hj M D L hr) hk hm hd

def tableEntry (A : ℝ) (r : ℕ) (a : ℝ) (D L k j : ℕ) :=
  (trigger (e.word (fanAccuracy A r) a (Fan.Request.ask (0,0,L,D,j) (k-1) 0))).length

def finitePrice (A : ℝ) (r : ℕ) (a : ℝ) (M D L : ℕ) :=
  (SparseFees.fanPrice A r a).eval L +
    ∑ k : Fin (M+1), ∑ j : Fin (D+1), tableEntry A r a D L k.val j.val

theorem finite_entry (h : Digit.active A r a M D L z) :
    (targetWith A r a z).length ≤ finitePrice A r a M D L := by
  let k : Fin (M+1) := ⟨sites z,Nat.lt_succ_of_le h.2.2.1⟩
  let j : Fin (D+1) := ⟨cutoff z,Nat.lt_succ_of_le ((min_le_left _ _).trans h.2.1.le)⟩
  have hg : (targetWith A r a z).length = tableEntry A r a D L k.val j.val := by
    unfold targetWith ClockLift.Device.gatesWith fan fanInput tableEntry
    rw [h.1,h.2.1]
    rfl
  rw [hg]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.single_le_sum (f:=fun i : Fin (M+1) =>
    ∑ t : Fin (D+1), tableEntry A r a D L i.val t.val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
  exact Finset.single_le_sum (f:=fun t : Fin (D+1) => tableEntry A r a D L k.val t.val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

theorem finite_price (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a) (r M D L : ℕ) :
    Priced (poolWith A r a M D L) (finitePrice A r a M D L) := by
  intro n b C hc
  rcases hc with h | ⟨y,h,hp⟩
  · exact (SparseFees.price_menu hA r ha M D L _ _ _ h).trans
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have hb : b = sizeCall y := hp.1
  subst b
  have hw : 1 ≤ (sizeCall y)^2 := Nat.one_le_pow _ _
    ((by decide : 1 ≤ 2).trans (ClockLift.Device.cap _))
  exact (MainInstall.Ticket.parts_length hp).trans_le
    ((finite_entry h).trans (Nat.le_mul_of_pos_left _ hw))

theorem Supplied.installed {V : ℕ → Σ n, Circuit n} {G : Polynomial ℕ}
    (hp : Supplied 1 10 growthRate V G)
    (hL : QueryPulseThreshold.threshold ((1:ℝ)+4+6) 1 10 ≤ L)
    (hr : Range 1 10 growthRate L M D) (hM : 0 < M) :
    LayerEquipment.Installed V (poolWith 1 10 growthRate M D L) L M D
      (G.eval L) (finitePrice 1 10 growthRate M D L) (precisionAt 1 10 L) := by
  have hv := hp.2 M D L hr
  refine ⟨hL,Digit.charge 1 10 L,?_,?_⟩
  · intro d hd hd'
    have hs : Query.Wire.closesUnderWires (poolWith (engine:=e) 1 10 growthRate M D L) := combined_closed (lib:=SparseFees.menu 1 10 growthRate M D L) (lib':=menuWith (engine:=e) 1 10 growthRate M D L) (SparseFees.menu_closed 1 10 growthRate M D L)
      (menu_closedWith 1 10 growthRate M D L)
    exact ⟨fun K j hk hm _ hj => recorded.compiles (hv K j hk hm (hj.trans hd')) hs,
      finite_price (a:=growthRate) (A:=1) zero_le_one le_rfl _ _ _ _,(Real.exp_pos _).le,hM,hd,hd'⟩
  · intro K j hk hm _ hj
    exact LayerEquipment.slot_of_record (hv K j hk hm hj)

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Main Install Subcalls
section

/-! Charge the four actual narrow children of each active segment.
A request with an inactive-row table incurs only its polynomial rate.
For a dense request the controlled forward and reverse executions are
both covered by the factor in trigger_bound. No child allocation or
circuit length is counted in the ordinary term. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7700
noncomputable section
namespace FourierSchur.MainInstall.Ticket
open Model QueryPhysical EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Digit
open PulseSlot.Variable.Physical.Digit.Unified (poolWith)
open Query.Wire (fan fanAccuracy)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open SmallUniform (pvParameter psRoot psRootExtra pvOpen)
open FourierSchur.Uniform (params)
open Model.Generation (Uniform)
open SchurSlice (W)
open MainTensor (Shears diagonal diagonalWidth compact compactSource countDriver stride)
open DigitalPulse.Edge.Echo.Local (trigger_bound)
open Fan.Request (depth)
open ClockLift.Request (capacity)
variable {τ : ℝ} {F : Shears τ} {D : MainCount.Driver} {B : pvParameter → ℕ}
variable {U : ∀ x : pvParameter, Circuit (W x.1+B x)} {S : ℕ → ℕ} {P : Polynomial ℕ}
variable {s : Source} {A a : ℝ} {M d L r z g n : ℕ} {C : Circuit n} {l : List ℕ}

def Installed (s : Source) (F : Shears τ) (D : MainCount.Driver)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (S : ℕ → ℕ) (P : Polynomial ℕ) : Prop :=
  ∀ (A a : ℝ) (y : ℕ),
    (⟨s.cols A a y,s.word A a y⟩ : Σ m, Circuit m) =
      ⟨Tensor.width F D (diagonalWidth B) S P A a y,Tensor.program F D (diagonal U) S P A a y⟩

theorem recursive (F : Shears τ) (D : MainCount.Driver)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (hs : Fast S)
    (hb : Fast (fun y => B (pvOpen y))) (hu : Uniform params (fun x => W x.1 + B x) U)
    (h : Recursive.Requests U S) (P : Polynomial ℕ) :
    Installed (Recursive.installed F D U hs hb hu h P) F D U S P := fun _ _ _ => rfl

theorem actual (hτ : Rank.omega < τ) :
    Installed (compactSource hτ) (compact hτ) countDriver psRoot stride
      (MainTensor.compact_ready hτ).choose := fun _ _ _ => rfl

def hops (S : ℕ → ℕ) (A : ℝ) (r : ℕ) (a : ℝ) (z : ℕ) : List pvParameter :=
  if dense z then
    MainTensor.keys (sizeCall z) (S (fan z)) (depth (fanAccuracy A r) a (fan z))
  else []

def ordinary (F : Shears τ) (D : MainCount.Driver) (S : ℕ → ℕ)
    (A : ℝ) (r : ℕ) (a : ℝ) (L z : ℕ) :=
  let u := depth (fanAccuracy A r) a (fan z)
  if dense z then 30 * (2*(u+1) + (Tensor.raw F D MainTensor.omitted S (fan z) u).length)
  else (sizeCall z)^2 * (SparseFees.fanPrice A r a).eval L

def childFee (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (xs : List pvParameter) :=
  (xs.map (fun i => (U i).length)).sum

theorem dense_length (h : Installed s F D U S P) (A a : ℝ) (y : ℕ) :
    let u := depth A a y
    (s.word A a y).length = 2*(u+1) +
      ((Tensor.raw F D MainTensor.omitted S y u).length +
        childFee U (MainTensor.keys (capacity y) (S y) u)) := by
  intro u
  have e := congrArg (fun p : Σ m, Circuit m => p.2.length) (h A a y)
  exact e.trans (Recursive.exact_length F D U S P A a y)

theorem price_one (h : Installed s F D U S P) (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hz : activeAt A r a M d L z) :
    wordLength (e:=s) A r a z ≤ ordinary F D S A r a L z +
      30 * childFee U (hops S A r a z) := by
  rcases hz with hz|hz
  · obtain ⟨hl,_,hD,hK,hs⟩ := SparseFees.inputs hz
    have h₀ : ¬ dense z := not_le.mpr hs
    have hp := SparseFees.fan_price hA ha hl hD hK hs
    simp only [ordinary,hops,wordLength,if_neg h₀,childFee,List.map_nil,List.sum_nil,
      mul_zero,add_zero,← hz.1]
    exact hp _ (sizeCall z) _ ⟨rfl,Or.inl .base⟩
  · have h₀ : dense z := (Digit.inputs hz).2.2.2.2
    simp only [wordLength,hops,ordinary,if_pos h₀]
    refine (trigger_bound (s.word (fanAccuracy A r) a (fan z))).2.trans_eq ?_
    rw [dense_length h]
    unfold sizeCall
    ring

theorem price_named (h : Installed s F D U S P) (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hc : Billed (Extended (named (e:=s) A r a M d L)) C g l) :
    C.length ≤ g + (l.map (ordinary F D S A r a L)).sum +
      30*childFee U (l.flatMap (hops S A r a)) := by
  induction hc with
  | gates V => simp [childFee]
  | call hp =>
    rw [length hp]
    simpa only [List.map_singleton,List.sum_singleton,List.flatMap_singleton,zero_add] using price_one h hA ha (entry hp)
  | seq _ _ ih ij =>
    rw [append_cost,List.flatMap_append,List.map_append,List.sum_append]
    unfold childFee at ih ij ⊢
    rw [List.map_append,List.sum_append,Nat.mul_add]
    omega

structure Paid (s : Source) (F : Shears τ) (D : MainCount.Driver)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (S : ℕ → ℕ)
    (A : ℝ) (r : ℕ) (a : ℝ) (M d L : ℕ) (C : Circuit n) (g : ℕ)
    (l ys : List ℕ) : Prop where
  dimensions : ys.map sizeCall = l
  level : ∀ y ∈ ys, Fan.Request.level (fan y) = L
  forward : Billed (Extended (named (e:=s) A r a M d L)) C g ys
  backward : Billed (Extended (named (e:=s) A r a M d L)) (dagger C) g ys.reverse
  exact_count : C.length = g + (ys.map (wordLength (e:=s) A r a)).sum
  forward_cost : C.length ≤ g + (ys.map (ordinary F D S A r a L)).sum +
    30*childFee U (ys.flatMap (hops S A r a))
  reverse_cost : (dagger C).length ≤ g + (ys.reverse.map (ordinary F D S A r a L)).sum +
    30*childFee U (ys.reverse.flatMap (hops S A r a))

theorem charge (h : Installed s F D U S P) (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hc : Billed (Extended (poolWith (engine:=s) A r a M d L)) C g l) :
    ∃ ys, Paid s F D U S A r a M d L C g l ys := by
  obtain ⟨ys,hb,_,hf,hr,he,_,hv⟩ := exact_charge hc
  exact ⟨ys,hb,hv,hf,hr,he,price_named h hA ha hf,price_named h hA ha hr⟩

theorem charge_actual (hτ : Rank.omega < τ) (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hc : Billed (Extended (poolWith (engine:=compactSource hτ) A r a M d L)) C g l) :
    ∃ ys, Paid (compactSource hτ) (compact hτ) countDriver psRoot stride A r a M d L C g l ys :=
  charge (actual hτ) hA ha hc

end FourierSchur.MainInstall.Ticket

end
end

-- Main Install Invoice
section

/-! Translate the request bill to the recurrence. Only dense tokens are
expanded. Thirty is the bound from the physical controlled gate compiler.
The unmultiplied list retains the actual requests and their order. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400
noncomputable section
namespace FourierSchur.MainInstall.Ticket
open Model QueryPhysical OriginalAlphabet
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open Query.Wire (fan fanAccuracy)
open SmallUniform (pvParameter)
open SchurSlice (W)
open MainTensor (keys)
open RecursionNode (tensorCalls invoice invoice_flat)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {A a : ℝ} {r z b k : ℕ} {S : ℕ → ℕ} {ys : List ℕ}

def ranks (ys : List ℕ) := (ys.filter (fun z => decide (dense z))).map sizeCall
def loaded (ys : List ℕ) := (ranks ys).flatMap (fun b => List.replicate 30 b)

theorem rank_one (z : ℕ) (zs : List ℕ) :
    ranks (z :: zs) = if dense z then sizeCall z :: ranks zs else ranks zs := by
  by_cases h : dense z <;> simp [ranks,h]

theorem rank_weight (ys : List ℕ) : squares (ranks ys) ≤ squares (ys.map sizeCall) := by
  induction ys with
  | nil => exact le_rfl
  | cons z zs ih =>
    rw [rank_one]
    unfold squares at ih ⊢
    split
    · simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add_left ih ((sizeCall z)^2)
    · rw [List.map_cons,List.map_cons,List.sum_cons]
      exact ih.trans (Nat.le_add_left ..)

theorem loaded_weight (ys : List ℕ) : squares (loaded ys) ≤ 30*squares (ys.map sizeCall) := by
  rw [squares,loaded,repeated]
  exact Nat.mul_le_mul_left _ (rank_weight ys)

theorem loaded_rank {y : ℕ} (h : y ∈ loaded ys) : y ∈ ys.map sizeCall := by
  obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp h
  have he := (List.mem_replicate.mp hy).2
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
  exact List.mem_map.mpr ⟨z,(List.mem_filter.mp hz).1,he.symm⟩

theorem pairs (A a : ℝ) (r : ℕ) (hc : ∀ y ∈ ys, dense y → max 1 (S (fan y)) = k) :
    (ys.flatMap (hops S A r a)).map pair = (ranks ys).flatMap (tensorCalls k) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have ht := ih (fun z hz => hc z (.tail _ hz))
    rw [List.flatMap_cons,List.map_append,ht,rank_one,hops]
    by_cases h : dense y
    · rw [if_pos h,if_pos h,key_pairs,hc y (.head _) h,List.flatMap_cons]
    · rw [if_neg h,if_neg h,List.map_nil,List.nil_append]

theorem key_range {x : pvParameter} (h : x ∈ hops S A r a z) :
    dense z ∧ x.1 = x.2.1 ∧ 2 ≤ x.1 ∧ x.1 ≤ max 1 (S (fan z)) ∧
      x.1 ≤ (sizeCall z)^2 ∧ x.2.2 = 3*Tensor.quota S (fan z)
        (Fan.Request.depth (fanAccuracy A r) a (fan z)) := by
  by_cases hd : dense z
  · rw [hops,if_pos hd,keys] at h
    obtain ⟨⟨i,j⟩,hi,rfl⟩ := List.mem_map.mp h
    have he : i = j := MainTensor.square_mem hi
    subst j
    obtain ⟨ha,hb,hc⟩ := MainTensor.child_range hi
    exact ⟨hd,rfl,ha,hb,hc,rfl⟩
  · simp [hops,hd] at h

theorem child_small {x : pvParameter} (h : x ∈ ys.flatMap (hops S A r a))
    (hc : ∀ y ∈ ys, dense y → max 1 (S (fan y)) = k) :
    x.1 = x.2.1 ∧ 2 ≤ x.1 ∧ x.1 ≤ k := by
  obtain ⟨y,hy,ht⟩ := List.mem_flatMap.mp h
  obtain ⟨hd,he,hm,hk,_⟩ := key_range ht
  exact ⟨he,hm,hk.trans_eq (hc y hy hd)⟩

theorem child_sum {xs : List pvParameter} {f : ℕ → ℕ → ℝ}
    (h : ∀ x ∈ xs, ((U x).length:ℝ) ≤ f x.1 x.2.1) :
    (childFee U xs:ℝ) ≤ invoice f (xs.map pair) := by
  induction xs with
  | nil => simp [childFee,invoice]
  | cons x xs ih =>
    have h' := ih (fun z hz => h z (.tail _ hz))
    simp only [childFee,List.map_cons,List.sum_cons,Nat.cast_add,invoice] at h' ⊢
    exact add_le_add (h x (.head _)) h'

theorem invoice_bound {f : ℕ → ℕ → ℝ}
    (hc : ∀ y ∈ ys, dense y → max 1 (S (fan y)) = k)
    (h : ∀ x ∈ ys.flatMap (hops S A r a), ((U x).length:ℝ) ≤ f x.1 x.2.1) :
    30*(childFee U (ys.flatMap (hops S A r a)):ℝ) ≤
      invoice f ((loaded ys).flatMap (tensorCalls k)) := by
  have hp := child_sum (U:=U) h
  rw [pairs A a r hc] at hp
  rw [invoice_flat] at hp ⊢
  rw [loaded,repeated]
  exact mul_le_mul_of_nonneg_left hp (by norm_num)

end FourierSchur.MainInstall.Ticket

end
end

-- Main Install Toll
section

/-! The ordinary cost uses a single polynomial in the physical clock level.
It is independent of the substituted child family and the number of segments. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7200
noncomputable section
namespace FourierSchur.MainInstall.Ticket
open Model OriginalAlphabet OriginalAlphabet.ClockLift QueryPhysical
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open Query.Wire (fan fanAccuracy fan_level fan_dim fan_limit)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open Vacua.Print (registerRule)
open Fan.Request (depth)
open ClockLift.Request (capacity)
open Device (cap)
open RecursionNode (residueCost segmentList segment_cover)
open Polynomial (eval_mul eval_add eval_ofNat eval_one eval_comp)
variable {p A a : ℝ} {M d L r k z : ℕ} {S : ℕ → ℕ}

theorem room_bound (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hz : Digit.active A r a M d L z) :
    let u := depth (fanAccuracy A r) a (fan z)
    Nat.clog 2 (sizeCall z) ≤ u ∧ u ≤ (registerRule (fanAccuracy A r) a).eval L := by
  obtain ⟨hl,_,hD,hK,_⟩ := Digit.inputs hz
  have hb := (Vacua.Print.magnitude (z:=fan z) (Query.Wire.fanAccuracy_pos hA r) ha
    (ActiveKeys.machine_ready (threshold_fan hl)).2.1
    (by rw [fan_dim,fan_level]; exact hD) (by rw [fan_limit,fan_level]; exact hK)).2
  have hv := digits_le (fanAccuracy A r) a (fan z)
  rw [fan_level,hz.1] at hv
  exact ⟨(Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hb,hv⟩

def Tariff (F : MainTensor.Shears (2+p)) (D : MainCount.Driver) (A : ℝ) (r : ℕ) (a : ℝ)
    (Q : Polynomial ℕ) : Prop :=
  ∀ {M d L z : ℕ} (S : ℕ → ℕ), Digit.active A r a M d L z →
    (ordinary F D S A r a L z:ℝ) ≤ 30*residueCost p (max 1 (S (fan z))) (sizeCall z) * (Q.eval L:ℕ)

theorem tariff (F : MainTensor.Shears (2+p)) (D : MainCount.Driver)
    (hp : Rank.omega < 2+p) (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a) (r : ℕ) :
    ∃ Q, Tariff F D A r a Q := by
  obtain ⟨G,⟨P,hP⟩,hg⟩ := MainTensor.outside_cost F D hp
  let R := registerRule (fanAccuracy A r) a
  refine ⟨2*(R+1+P.comp R),?_⟩
  intro M d L z S hz
  obtain ⟨hb,hu⟩ := room_bound hA ha hz
  have hv := hg (v:=depth (fanAccuracy A r) a (fan z)) (R:=R.eval L) (cap (fan z))
    (S (fan z)) (hb.trans hu) hu
  have hd : dense z := (Digit.inputs hz).2.2.2.2
  simp only [ordinary,if_pos hd,eval_mul,eval_ofNat,eval_add,eval_one,eval_comp,hP]
  exact residue_bound (cap (fan z)) ((by norm_num : (0:ℝ) ≤ 2).trans
    (Rank.two_le_omega.trans hp.le)) hu hv

variable {F : MainTensor.Shears (2+p)} {D : MainCount.Driver} {Q : Polynomial ℕ}

theorem ordinary_sum (h : Tariff F D A r a Q) (ys : List ℕ)
    (hc : ∀ y ∈ ys, dense y → max 1 (S (fan y)) = k)
    (hv : ∀ y ∈ ys, activeAt A r a M d L y) :
    (((ys.map (ordinary F D S A r a L)).sum:ℕ):ℝ) ≤
      ((squares (ys.map sizeCall) * (SparseFees.fanPrice A r a).eval L:ℕ):ℝ) +
      ((loaded ys).map (residueCost p k)).sum * (Q.eval L:ℕ) := by
  rw [loaded,repeated]
  induction ys with
  | nil => simp [ranks,squares]
  | cons y ys ih =>
    have ht := ih (fun z hz => hc z (.tail _ hz)) (fun z hz => hv z (.tail _ hz))
    have hsq : squares ((y :: ys).map sizeCall) =
        (sizeCall y)^2 + squares (ys.map sizeCall) := by simp [squares]
    rw [List.map_cons,List.sum_cons,Nat.cast_add,hsq,Nat.add_mul,Nat.cast_add,rank_one]
    rcases hv y (.head _) with hz|hz
    · have hd : ¬ dense y := not_le.mpr (SparseFees.inputs hz).2.2.2.2
      rw [if_neg hd,ordinary,if_neg hd]
      exact (add_le_add le_rfl ht).trans_eq (by ring)
    · have hd : dense y := (Digit.inputs hz).2.2.2.2
      have he := h S hz
      rw [hc y (.head _) hd] at he
      rw [if_pos hd,List.map_cons,List.sum_cons]
      have hs : (0:ℝ) ≤ (((sizeCall y)^2 * (SparseFees.fanPrice A r a).eval L:ℕ):ℝ) :=
        Nat.cast_nonneg _
      exact (add_le_add he ht).trans ((le_add_of_nonneg_left hs).trans_eq (by ring))

end FourierSchur.MainInstall.Ticket

end
end

-- Main Install Node
section

/-! A section 3 node made directly from the named occurrences in a physical
layer. Its tensor list includes the controlled-call factor, so the children
are paid at their unscaled recursive rates. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7900
noncomputable section
namespace FourierSchur.MainInstall.Ticket
open Model QueryPhysical OriginalAlphabet Recursion
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open Query.Wire (fan)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open SmallUniform (pvParameter)
open SchurSlice (W)
open RecursionNode (residueCost invoice tensorCalls tensorRows reserve rows_bill node_bill sum_list_get)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {s : Source} {p A a J X : ℝ} {M d L r k m w n g : ℕ} {S : ℕ → ℕ} {C : Circuit n}
variable {F : MainTensor.Shears (2+p)} {D : MainCount.Driver} {Q : Polynomial ℕ}
variable {l ys calls : List ℕ} {f : ℕ → ℕ → ℝ}

theorem Paid.node (h : Paid s F D U S A r a M d L C g l ys)
    (hc : ∀ i ∈ calls, 2 ≤ i) (hh : 2*calls.sum ≤ m)
    (hm : (30:ℝ)*squares l ≤ (m:ℝ)*J)
    (hb : ∀ b ∈ l, (b:ℝ) ≤ radius m w * J) :
    ∃ E : Node m w J, List.ofFn E.d = calls ∧ List.ofFn E.a = loaded ys := by
  have ht := loaded_weight ys
  rw [h.dimensions] at ht
  refine build_node _ _ hc hh (le_trans (by exact_mod_cast ht) hm) ?_
  intro b hz
  apply hb
  rw [← h.dimensions]
  exact loaded_rank hz

theorem Paid.row_budget (h : Paid s F D U S A r a M d L C g l ys)
    (hq : Tariff F D A r a Q)
    (hc : ∀ y ∈ ys, dense y → max 1 (S (fan y)) = k)
    (hf : ∀ x ∈ ys.flatMap (hops S A r a), ((U x).length:ℝ) ≤ f x.1 x.2.1) :
    (C.length:ℝ) ≤ (g:ℝ) + ((squares l * (SparseFees.fanPrice A r a).eval L:ℕ):ℝ) +
      ((tensorRows k (loaded ys)).map (reserve (Q.eval L:ℕ) p f)).sum := by
  have hu := ordinary_sum hq ys hc (all_active h.forward)
  rw [h.dimensions] at hu
  have hi := invoice_bound (U:=U) hc hf
  have hb := (Nat.cast_le (α:=ℝ)).mpr h.forward_cost
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hb
  rw [rows_bill]
  exact hb.trans ((add_le_add (add_le_add le_rfl hu) hi).trans_eq (by ring))

theorem Paid.node_budget (h : Paid s F D U S A r a M d L C g l ys)
    (hq : Tariff F D A r a Q)
    (hc : ∀ y ∈ ys, dense y → max 1 (S (fan y)) = segmentSize (radius m w) X)
    (hf : ∀ x ∈ ys.flatMap (hops S A r a), ((U x).length:ℝ) ≤ f x.1 x.2.1)
    (E : Node m w J) (hd : List.ofFn E.d = calls) (ht : List.ofFn E.a = loaded ys)
    (hj : ((Q.eval L:ℕ):ℝ) ≤ J)
    (hg : (g:ℝ) + ((squares l * (SparseFees.fanPrice A r a).eval L:ℕ):ℝ) ≤ m*J) :
    (C.length:ℝ) + invoice f (calls.map (fun i => (i,min w i))) ≤ E.work p X + E.children X f := by
  exact combine E hd ht hj hg (h.row_budget hq hc hf)

theorem Paid.reduction (h : Paid s F D U S A r a M d L C g l ys)
    (hq : Tariff F D A r a Q)
    (hc : ∀ y ∈ ys, dense y → max 1 (S (fan y)) = segmentSize (radius m w) X)
    (hf : ∀ x ∈ ys.flatMap (hops S A r a), ((U x).length:ℝ) ≤ f x.1 x.2.1)
    (hn : ∀ i ∈ calls, 2 ≤ i) (hh : 2*calls.sum ≤ m)
    (hm : (30:ℝ)*squares l ≤ (m:ℝ)*J)
    (hb : ∀ b ∈ l, (b:ℝ) ≤ radius m w * J)
    (hj : ((Q.eval L:ℕ):ℝ) ≤ J)
    (hg : (g:ℝ) + ((squares l * (SparseFees.fanPrice A r a).eval L:ℕ):ℝ) ≤ m*J) :
    ∃ E : Node m w J, List.ofFn E.d = calls ∧ List.ofFn E.a = loaded ys ∧
      (C.length:ℝ) + invoice f (calls.map (fun i => (i,min w i))) ≤ E.work p X + E.children X f ∧
      ((dagger C).length:ℝ) + invoice f (calls.map (fun i => (i,min w i))) ≤
        E.work p X + E.children X f := by
  obtain ⟨E,hd,ht⟩ := h.node hn hh hm hb
  have e := h.node_budget hq hc hf E hd ht hj hg
  exact ⟨E,hd,ht,e,by rw [dagger_cost]; exact e⟩

end FourierSchur.MainInstall.Ticket

end
end

-- Main Install Family
section

/-! Install arbitrary binary segmentation, including the exact recurrence
stride. Circuit width and the ordinary tariff are uniform in this choice.
The narrow circuit selected at each child may itself be a recursive program. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
noncomputable section
namespace FourierSchur.MainInstall.Family
open Model Model.Generation QueryPhysical EffectiveLibraryBits OriginalAlphabet
open PulseSlot.Variable.Physical.Digit.Unified
open SmallUniform (pvParameter pvOpen psRoot psRootExtra psRoot_uniform psRoot_oracle)
open SchurSlice (W)
open FourierSchur.Uniform (params)
open MainTensor (Shears diagonal compact compact_fit countDriver psRootExtra_fast)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Ticket (Paid charge)
variable {τ A a : ℝ} {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {S : ℕ → ℕ}

def Provides (F : Shears τ) (D : MainCount.Driver)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (S : ℕ → ℕ) (A : ℝ) (r : ℕ) (a : ℝ) :=
  ∃ (s : Source) (P : Polynomial ℕ) (V : ℕ → Σ n, Circuit n) (G : Polynomial ℕ),
    Ticket.Installed s F D U S P ∧ FastWidth s ∧ Fits s ∧
    Supplied (e:=s) A r a V G ∧
    ∀ {M d L g n : ℕ} {l : List ℕ} {C : Circuit n},
      Billed (Extended (poolWith (engine:=s) A r a M d L)) C g l →
        ∃ ys, Paid s F D U S A r a M d L C g l ys

theorem make {F : Shears τ} {D : MainCount.Driver} {s : Source} {P : Polynomial ℕ}
    (h : Ticket.Installed s F D U S P) (hf : FastWidth s) (hw : Fits s)
    (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) : Provides F D U S A r a := by
  letI : FastWidth s := hf
  letI : Fits s := hw
  obtain ⟨V,G,hg⟩ := provision (e:=s) hA r ha
  exact ⟨s,P,V,G,h,hf,hw,hg,fun hc => Ticket.charge h hA ha hc⟩

theorem next (F : Shears τ) (D : MainCount.Driver) (hF : F.Compact D)
    (hs : Fast S) (hb : Fast (fun y => B (pvOpen y))) (hu : Uniform params (fun x => W x.1+B x) U)
    (h : Recursive.Requests U S) {X : Polynomial ℕ}
    (hw : ∀ z d i, Recursive.Called S z i → B (Recursive.slot S z d i) ≤
      (ClockLift.Request.capacity z)^2 * X.eval (Tensor.radius z d))
    (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    Provides F D U S A r a := by
  obtain ⟨P,hp,hq⟩ := Recursive.tight F D U hs hb hu h hF hw
  exact make (Ticket.recursive F D U hs hb hu h P) hp hq hA r ha

theorem start (F : Shears τ) (D : MainCount.Driver) (hF : F.Compact D) (hs : Fast S)
    (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    Provides F D psRoot S A r a := by
  obtain ⟨P,hP⟩ := MainTensor.compact_root F D hF
  have hw : Tensor.Admissible F D psRootExtra S P :=
    fun z d => hP (v:=d) (R:=Tensor.radius z d) (ClockLift.Device.cap z) (S z)
      (le_max_right _ _) (le_max_left _ _)
  let h := Tensor.children_of_oracle psRoot psRoot_oracle S
  let s := Tensor.source F D psRoot P hs psRootExtra_fast psRoot_uniform h
  have he : Ticket.Installed s F D psRoot S P := fun _ _ _ => rfl
  exact make he (Tensor.source_fast F D psRoot hs psRootExtra_fast psRoot_uniform h hw)
    (Tensor.source_fits F D psRoot hs psRootExtra_fast psRoot_uniform h hw) hA r ha

theorem generated (hτ : Rank.omega < τ) (hs : Fast S)
    (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    Provides (compact hτ) countDriver psRoot S A r a :=
  start _ _ (compact_fit hτ) hs hA r ha

open Recursion (segmentSize radius)

theorem at_node {p : ℝ} (hp : Rank.omega < 2+p) :
    ∃ (F : Shears (2+p)) (D : MainCount.Driver) (Q : Polynomial ℕ),
      F.Compact D ∧ Ticket.Tariff F D 1 10 growthRate Q ∧
      ∀ (m w : ℕ) (X : ℝ), Provides F D psRoot
        (fun _ => segmentSize (radius m w) X) 1 10 growthRate := by
  obtain ⟨F,D,hF⟩ := MainTensor.compact_exists hp
  obtain ⟨Q,hQ⟩ := Ticket.tariff F D hp (a:=growthRate) (A:=1) zero_le_one le_rfl 10
  exact ⟨F,D,Q,hF,hQ,fun _ _ _ => start F D hF (fast_const _) zero_le_one 10 le_rfl⟩

end FourierSchur.MainInstall.Family

end
end

-- Main Install Certificate
section

/-! One recursion step for an entire layer transcript. Starting with
the actual layer bill, the arithmetic on each recursive child
uses its own precision index and its executed gates. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
noncomputable section
namespace FourierSchur.MainInstall.Ticket
open Model QueryPhysical OriginalAlphabet Recursion
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open PulseSlot.Variable.Physical.Digit.Unified (Supplied poolWith growthRate)
open Query.Wire (fan fanAccuracy)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open SmallUniform (pvParameter psRoot)
open SchurSlice (W)
open MainTensor (Shears)
open Vacua.Print (registerRule)
open RecursionNode (invoice)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {s : Source} {p A a X : ℝ} {M d L r m w n g H : ℕ} {C : Circuit n}
variable {S : ℕ → ℕ} {F : Shears (2+p)} {D : MainCount.Driver} {Q : Polynomial ℕ}
variable {l ys calls : List ℕ} {x : pvParameter}

def limit (A : ℝ) (r : ℕ) (a : ℝ) (L : ℕ) : ℕ :=
  2^(3*(registerRule (fanAccuracy A r) a).eval L+8)

def envelope (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (q i j : ℕ) : ℝ :=
  ((Finset.Icc 10 q).sup (fun t => (U (i,j,t)).length) : ℕ)

theorem Paid.precision (h : Paid s F D U S A r a M d L C g l ys)
    (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a) (hx : x ∈ ys.flatMap (hops S A r a)) :
    10 ≤ x.2.2 ∧ x.2.2 ≤ limit A r a L := by
  obtain ⟨y,hy,ht⟩ := List.mem_flatMap.mp hx
  obtain ⟨hd,_,_,_,_,he⟩ := key_range ht
  rcases all_active h.forward y hy with hz|hz
  · exact (not_le.mpr (SparseFees.inputs hz).2.2.2.2 hd).elim
  · obtain ⟨hb,hu⟩ := room_bound hA ha hz
    rw [he]
    exact precision_cap (S (fan y)) (hb.trans hu) hu

theorem Paid.recurse (h : Paid s F D U S A r a M d L C g l ys)
    (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a) (hx : x ∈ ys.flatMap (hops S A r a)) :
    ((U x).length:ℝ) ≤ envelope U (limit A r a L) x.1 x.2.1 := by
  apply Nat.cast_le.mpr
  exact Finset.le_sup (f:=fun t => (U (x.1,x.2.1,t)).length)
    (Finset.mem_Icc.mpr (h.precision hA ha hx))

def coefficient (H : ℕ) (Q : Polynomial ℕ) (A : ℝ) (r : ℕ) (a : ℝ) (L : ℕ) :=
  factor H ((SparseFees.fanPrice A r a).eval L) (Q.eval L)

def spacing (m w : ℕ) (X : ℝ) (_ : ℕ) := segmentSize (radius m w) X

structure Certificate (s : Source) (F : Shears (2+p)) (D : MainCount.Driver)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (Q : Polynomial ℕ)
    (A : ℝ) (r : ℕ) (a : ℝ) (M d L m w H : ℕ) (X : ℝ)
    (C : Circuit n) (g : ℕ) (l ys calls : List ℕ)
    (E : Node m w (coefficient H Q A r a L)) : Prop where
  paid : Paid s F D U (spacing m w X) A r a M d L C g l ys
  direct : List.ofFn E.d = calls
  tensors : List.ofFn E.a = loaded ys
  support : ∀ x ∈ ys.flatMap (hops (spacing m w X) A r a),
    x.1 = x.2.1 ∧ 2 ≤ x.1 ∧ x.1 < m ∧ 10 ≤ x.2.2 ∧ x.2.2 ≤ limit A r a L
  forward :
    let f := envelope U (limit A r a L)
    (C.length:ℝ) + invoice f (calls.map (fun i => (i,min w i))) ≤ E.work p X + E.children X f
  inverse :
    let f := envelope U (limit A r a L)
    ((dagger C).length:ℝ) + invoice f (calls.map (fun i => (i,min w i))) ≤ E.work p X + E.children X f

theorem Paid.certificate (h : Paid s F D U (spacing m w X) A r a M d L C g l ys)
    (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a) (hq : Tariff F D A r a Q)
    (hm : 2 ≤ m) (hx : 1 < X) (hn : ∀ i ∈ calls, 2 ≤ i) (hh : 2*calls.sum ≤ m)
    (hg : g ≤ m*H) (hs : squares l ≤ m*H)
    (hr : ∀ b ∈ l, (b:ℝ) ≤ radius m w * (H:ℝ)) :
    ∃ E, Certificate s F D U Q A r a M d L m w H X C g l ys calls E := by
  have hc : ∀ y ∈ ys, dense y → max 1 (spacing m w X (fan y)) = segmentSize (radius m w) X :=
    fun _ _ _ => max_eq_right (size_pos _ _)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := reserve_mass ((SparseFees.fanPrice A r a).eval L) (Q.eval L) hg hs hr
  obtain ⟨E,hd,ht,hf,hi⟩ := h.reduction hq hc
    (f:=envelope U (limit A r a L)) (fun x he => h.recurse hA ha he) hn hh h₁ h₂ h₃ h₄
  refine ⟨E,h,hd,ht,?_,hf,hi⟩
  intro x he
  obtain ⟨heq,hlo,hhi⟩ := child_small he hc
  exact ⟨heq,hlo,hhi.trans_lt (size_lt hm hx),h.precision hA ha he⟩

theorem layer {V : ℕ → Σ n, Circuit n} {v : Σ n, Circuit n}
    {K d' : ℕ} {R : ℝ} {P : Polynomial ℕ}
    (h : Installed s F D U (spacing m w X) P)
    (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a) (hq : Tariff F D A r a Q)
    (hm : 2 ≤ m) (hx : 1 < X) (hn : ∀ i ∈ calls, 2 ≤ i) (hh : 2*calls.sum ≤ m)
    (tr : InteractionLayerNext.Trace V (poolWith (engine:=s) A r a M d L) L M d' d K R v l)
    (hk : K ≤ m*H) (hr : R ≤ radius m w * (H:ℝ)) :
    ∃ g ≤ K, ∃ ys E, Certificate s F D U Q A r a M d L m w H X v.2 g l ys calls E := by
  obtain ⟨_,_,⟨g,hg,hb,_⟩,hs,hp⟩ := tr
  obtain ⟨ys,hy⟩ := charge h hA ha hb
  exact ⟨g,hg,ys,hy.certificate hA ha hq hm hx hn hh (hg.trans hk) (hs.trans hk)
    (fun b hm => (hp b hm).trans hr)⟩

end FourierSchur.MainInstall.Ticket

end
end

-- Recursive Compiler Tensor Cost
section

/-! Charge each printed row by its register count. The same trace witnesses the set of used wire labels. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical SmallUniform Control
open MainTensor.Live (Active liveCost billed_active)
open TransformReduction (Machine)
open InteractionLayerNext (chain Trace)
open InteractionLayerNext.Rows (directed)
open RowEncoding (Lock)
variable {T V : Machine} {J J' K K' n m : ℕ} {x y : Cell} {c f : Circuit n}

def Cost (T : Machine) {n : ℕ} (c : Circuit n) (J : ℕ) : Prop :=
  ∃ g l, Billed (Extended (Lock T)) c g l ∧ g+(l.map (liveCost T)).sum ≤ J

theorem Cost.active (h : Cost T c J) : Active c (2*J) := by
  obtain ⟨g,l,hb,hj⟩ := h
  obtain ⟨xs,hx,h⟩ := billed_active hb
  exact ⟨xs,by omega,h⟩

theorem Cost.gates (T : Machine) (c : Circuit n) : Cost T c c.length :=
  ⟨_,[],.gates c,by simp⟩

theorem Cost.row (T : Machine) (z : ℕ) : Cost T (T z).2 (T z).1 := by
  have h : Lock T (T z).1 (Nat.pair z 0) (T z).2 := by
    have eq : (Nat.pair z 0).unpair.1 = z := by rw [Nat.unpair_pair]
    exact Eq.mp (congrArg (fun q => Lock T (T q).1 (Nat.pair z 0) (T q).2) eq)
      (Lock.print (T:=T) (Nat.pair z 0))
  exact ⟨0,[Nat.pair z 0],.call (.seed h),by simp [liveCost]⟩

theorem Cost.relax (h : Cost T c J) (hj : J≤K) : Cost T c K := by
  obtain ⟨g,l,hb,hg⟩ := h
  exact ⟨g,l,hb,hg.trans hj⟩

theorem Cost.dagger (h : Cost T c J) : Cost T (Model.dagger c) J := by
  obtain ⟨g,l,hb,hg⟩ := h
  exact ⟨g,l.reverse,hb.dagger,by simpa only [List.map_reverse,List.sum_reverse] using hg⟩

theorem Cost.direction (h : Cost T x.2 J) (b : Bool) : Cost T (directed x b).2 J := by
  cases b
  · exact h
  · exact h.dagger

theorem Cost.conjugate (h : Cost T c J) :
    Cost T (c.map QuerySegmentsConjugate.gate) J := by
  obtain ⟨g,l,hb,hg⟩ := h
  exact ⟨g,l,hb.conjugate,hg⟩

theorem Cost.layout {a : ℕ} (h : Cost T c J) (e : Layout m n a) :
    Cost T (place e c) J := by
  obtain ⟨g,l,hb,hg⟩ := h
  exact ⟨g,l,hb.place e,hg⟩

theorem Cost.append (h : Cost T c J) (hf : Cost T f K) : Cost T (c++f) (J+K) := by
  obtain ⟨g,l,hb,hg⟩ := h
  obtain ⟨j,r,hd,hj⟩ := hf
  refine ⟨g+j,l++r,.seq hb hd,?_⟩
  rw [List.map_append,List.sum_append]
  omega

theorem serial (a : Cost T x.2 J) (b : Cost T y.2 K) : Cost T (chain x y).2 (J+K) :=
  (a.layout (widenLayout (le_max_left x.1 y.1))).append (b.layout (widenLayout (le_max_right x.1 y.1)))

theorem spectator (a : Cost T x.2 J) (m : ℕ) :
    Cost T (leave m x).2 J := a.layout (GridFlagAux.turn (Control.flat m x.1))

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Main Install Slot
section

/-! Instantiate a stage directly at the receipt of the printed slot.
The scalar and list hypotheses of the recurrence follow from the slot,
without a separate layer or an external price oracle. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
noncomputable section
namespace FourierSchur.MainInstall.Family
open Model QueryPhysical OriginalAlphabet Recursion
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open PulseSlot.Variable.Physical.Digit.Unified (Supplied poolWith growthRate Range Receipt callsAt)
open SmallUniform (pvParameter psRoot)
open SchurSlice (W)
open MainTensor (Shears)
open Ticket (Certificate spacing Tariff)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {p X : ℝ} {F : Shears (2+p)} {D : MainCount.Driver}
variable {m w K j d L : ℕ} {Q : Polynomial ℕ}

def Stage (F : Shears (2+p)) (D : MainCount.Driver)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (Q : Polynomial ℕ)
    (m w : ℕ) (X : ℝ) : Prop :=
  ∃ (s : Source) (P : Polynomial ℕ) (V : ℕ → Σ n, Circuit n) (G : Polynomial ℕ),
    Ticket.Installed s F D U (spacing m w X) P ∧ FastWidth s ∧ Fits s ∧
    Supplied (e:=s) 1 10 growthRate V G ∧
    ∀ {K j d L : ℕ}, Range 1 10 growthRate L m d → 0 < K → K ≤ m → j ≤ d →
      K ≤ d*w → K ≤ 3*d^2 →
      let z := request L K d j
      let v := V z
      let l := callsAt 1 10 growthRate z
      Receipt (poolWith (engine:=s) 1 10 growthRate m d L) v 1 10 growthRate L K j d G ∧
      v.1 ≤ K*G.eval L ∧
      ∃ g ≤ K*G.eval L, ∃ ys E,
        Certificate s F D U Q 1 10 growthRate m d L m w (2*G.eval L) X v.2 g l ys [] E

theorem chunk_ok {p g : ℕ} {l : List ℕ}
    (hd : 1 ≤ d) (hk : K ≤ m) (hw : K ≤ d*w) (ha : K ≤ 3*d^2)
    (hs : squares l ≤ K*p) (hg : g ≤ K*p)
    (hb : ∀ b ∈ l, (b:ℝ) ≤ max 1 ((K:ℝ)/d)*p) :
    RecursionNode.Good m w p ⟨K,d,l,g⟩ :=
  ⟨hd,hk,hw,ha,hs,hg,hb⟩

theorem stage (hp : Provides F D U (spacing m w X) 1 10 growthRate)
    (hq : Tariff F D 1 10 growthRate Q)
    (hm : 2 ≤ m) (hw : 1 ≤ w) (hx : 1 < X) : Stage F D U Q m w X := by
  obtain ⟨s,P,V,G,hi,hf,ht,hv,hr⟩ := hp
  refine ⟨s,P,V,G,hi,hf,ht,hv,?_⟩
  intro K j d L hL hk hk' hj hk₁ hk₂ z v l
  have hv' := hv.2 m d L hL K j hk hk' hj
  refine ⟨hv',hv'.2.1,?_⟩
  obtain ⟨_,_,⟨g,hg,hc,_⟩,hs,hb⟩ := hv'
  obtain ⟨ys,hy⟩ := hr (M:=m) (d:=d) (L:=L) (g:=g) (l:=l) (C:=v.2) hc.extend
  change squares l ≤ K*G.eval L at hs
  unfold squares at hs
  have hgood : RecursionNode.Good m w (G.eval L) ⟨K,d,l,g⟩ :=
    chunk_ok (l:=l) hL.2.1 hk' hk₁ hk₂ hs hg hb
  have hcap : K*G.eval L ≤ m*(2*G.eval L) :=
    Nat.mul_le_mul hk' (Nat.le_mul_of_pos_left _ (by decide))
  have hbound : ∀ b ∈ l, (b:ℝ) ≤ radius m w * ((2*G.eval L:ℕ):ℝ) := by
    intro b hmem
    have he : max 1 ((K:ℝ)/d) ≤ 2*radius m w :=
      RecursionNode.scale_radius (by omega) hw hgood
    refine (hb b hmem).trans ((mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans_eq ?_)
    push_cast
    ring
  change squares l ≤ K*G.eval L at hs
  exact ⟨g,hg,ys,hy.certificate zero_le_one le_rfl hq hm hx
    (by simp) (by simp) (hg.trans hcap) (hs.trans hcap) hbound⟩

theorem single_level (hp : Rank.omega < 2+p) :
    ∃ (F : Shears (2+p)) (D : MainCount.Driver) (Q : Polynomial ℕ),
      F.Compact D ∧ Tariff F D 1 10 growthRate Q ∧
      ∀ (m w : ℕ) (X : ℝ), 2 ≤ m → 1 ≤ w → 1 < X → Stage F D psRoot Q m w X := by
  obtain ⟨F,D,Q,hF,hQ,h⟩ := at_node hp
  exact ⟨F,D,Q,hF,hQ,fun m w X hm hw hx => stage (h m w X) hQ hm hw hx⟩

end FourierSchur.MainInstall.Family

end
end
