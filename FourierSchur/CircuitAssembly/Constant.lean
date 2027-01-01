import FourierSchur.CircuitAssembly.Ticket
import FourierSchur.CollectiveSwaps.Envelope
import FourierSchur.MatrixMultiplication.Device
import FourierSchur.TensorPowers.Depth
import FourierSchur.MainResults.Theorem
import FourierSchur.CircuitAssembly.Budget
import FourierSchur.ExteriorPowers.ExteriorFlowDockCode
import FourierSchur.CircuitAssembly.PhysicalSupply
import FourierSchur.CollectiveSwaps.One
import FourierSchur.Interactions.PriceChecked

-- Main Install Constant
section

/-! The level tariff is fixed before selecting a segment length or
choosing the recursive circuits. Only their common polynomial tape
reservation enters this tariff. -/
set_option autoImplicit false
set_option maxHeartbeats 310000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model QueryPhysical OriginalAlphabet OriginalAlphabet.ClockLift
open MainInstall (Source FastWidth Fits)
open NandCompiler (zeros ket)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open Vacua (precisionFactor)
open Vacua.Print (topRule volumeRule gateFee registerRule routerFee deviceFee)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open Query.Wire (fan fanAccuracy height sites cutoff ambient machineCircuitWith machineSizeWith
  fan_dim fan_level fan_limit nativeOrder generated_order machine_liveWith parts_close)
open ActiveKeys (machine_ready)
open Unified (Range Fragment band)
open scoped Classical
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit
  Fan.Request.dim Fan.Request.depth Fan.Request.exponent ActiveKeys.extentWith
  Query.Wire.fanAccuracy height sites Physical.field
variable {A a : ℝ} {r z : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}
variable {P : Polynomial ℕ}

def flatSpace (B R : Polynomial ℕ) :=
  routerFee R + (deviceFee R + B.eval₂ (Nat.castRingHom (Polynomial ℕ)) R + 200*R)

def flatRow (A : ℝ) (r : ℕ) (a : ℝ) (P B : Polynomial ℕ) (dual : Bool) :=
  topRule (fanAccuracy A r) (precisionFactor a) a dual +
    volumeRule * flatSpace B (registerRule (fanAccuracy A r) a) +
    Vacua.Print.overhead (fanAccuracy A r) a P

def flatCharge (Y T R Q G : Polynomial ℕ) :=
      let F := 12*Y + T*(2*R + Y + (2:Polynomial ℕ)*Q + G)
      2*Y+F+2*Y

theorem charge_eq (Y T R Q G : Polynomial ℕ) :
    flatCharge Y T R Q G =
      let F := 12*Y + T*(2*R + Y + (2:Polynomial ℕ)*Q + G)
      2*Y+F+2*Y := by
  rfl

def flatCover (X Y : Polynomial ℕ) := 7*X + 2*Y

theorem cover_eq (X Y : Polynomial ℕ) : flatCover X Y = 7*X + 2*Y := by
  rfl

def flatFee (A : ℝ) (r : ℕ) (a : ℝ) (P B : Polynomial ℕ) (dual : Bool) :=
      let X := fanAccuracy A r
      let C := precisionFactor a
      let Y := topRule X C a dual + volumeRule * flatSpace B (registerRule X a) +
        Vacua.Print.overhead X a P
      flatCharge Y (Series.tariff X C a dual) ActiveKeys.parityRule
        (Commands.polynomial X C a dual) (volumeRule * gateFee (registerRule X a))

def flatWidth (A : ℝ) (r : ℕ) (a : ℝ) (P B : Polynomial ℕ) :=
  flatCover (topRule (fanAccuracy A r) (precisionFactor a) a true +
    volumeRule * flatSpace B (registerRule (fanAccuracy A r) a) +
    Vacua.Print.overhead (fanAccuracy A r) a P) (topRule (fanAccuracy A r) (precisionFactor a) a false +
    volumeRule * flatSpace B (registerRule (fanAccuracy A r) a) +
    Vacua.Print.overhead (fanAccuracy A r) a P)

def flatBoth (A : ℝ) (r : ℕ) (a : ℝ) (P B : Polynomial ℕ) :=
  Query.Wire.halfRule (flatFee A r a P B true) + Query.Wire.halfRule (flatFee A r a P B false)

section
variable [e : Source] [Fits e]

theorem flatSpace_eq (R : Polynomial ℕ) : flatSpace e.reserve R =
    Vacua.Print.spaceFeeWith (engine:=e) R := by
  rfl

theorem flatFee_eq (A a : ℝ) (r : ℕ) (P : Polynomial ℕ) (dual : Bool) :
    flatFee A r a P e.reserve dual =
      let X := fanAccuracy A r
      let C := precisionFactor a
      let Y := topRule X C a dual + volumeRule * Vacua.Print.spaceFeeWith (engine:=e) (registerRule X a) +
        Vacua.Print.overhead X a P
      let F := 12*Y + Series.tariff X C a dual*(2*ActiveKeys.parityRule + Y +
        (2:Polynomial ℕ)*Commands.polynomial X C a dual + volumeRule * gateFee (registerRule X a))
      2*Y+F+2*Y := by
  delta flatFee
  have hr : flatSpace e.reserve = Vacua.Print.spaceFeeWith (engine:=e) (X:=Polynomial ℕ) :=
    funext (flatSpace_eq (e:=e))
  rw [hr]
  with_reducible refine charge_eq _ _ _ _ _

theorem flatWidth_eq (A a : ℝ) (r : ℕ) (P : Polynomial ℕ) :
    flatWidth A r a P e.reserve =
      7*(topRule (fanAccuracy A r) (precisionFactor a) a true +
    volumeRule * Vacua.Print.spaceFeeWith (engine:=e) (registerRule (fanAccuracy A r) a) +
    Vacua.Print.overhead (fanAccuracy A r) a P) + 2*(topRule (fanAccuracy A r) (precisionFactor a) a false +
    volumeRule * Vacua.Print.spaceFeeWith (engine:=e) (registerRule (fanAccuracy A r) a) +
    Vacua.Print.overhead (fanAccuracy A r) a P) := by
  delta flatWidth
  have hr : flatSpace e.reserve = Vacua.Print.spaceFeeWith (engine:=e) (X:=Polynomial ℕ) :=
    funext (flatSpace_eq (e:=e))
  rw [hr]
  with_reducible refine cover_eq _ _

theorem flat_mark (ha₀ : 0 ≤ a) (hA : 0 ≤ A)
    (ha : (power countPower:ℝ) ≤ a) (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    {Q : Loaders A r a} (hl : floorLevel A r a ≤ height z) (hd : 1 ≤ ambient z)
    (hD : (ambient z:ℝ) ≤ Real.exp (a*height z)) (hK : (sites z:ℝ) ≤ Real.exp (a*height z))
    (d : Bool) (hq : Tape.Runs (fanAccuracy A r) (precisionFactor a) a d (Fan.Request.input (fan z))
      (Q d (Fan.Request.input (fan z)))) (i : ℕ) :
    Visit.budget (targetWith A r a z) 0 (devicesWith A r a ha₀ T Z Q d (fan z) i)
      (calls A r a z d) (sites z * (flatFee A r a P e.reserve d).eval (height z)) := by
  obtain ⟨_,hL,hR,ht⟩ := machine_ready (threshold_fan hl)
  obtain ⟨hk,hj⟩ := Query.Wire.fanData_bounds z
  have hp := paymentWith (fanAccuracy A r) (precisionFactor a) a d ha₀ (Q d) alphabet
    (fraction A r) (fan z) (Query.Wire.fanAccuracy_pos hA r) ha hL
    (by rw [fan_dim]; exact hd) (by rw [fan_dim,fan_level]; exact hD)
    (by rw [fan_limit,fan_level]; exact hK) hk hj hR ht hq hb
  rw [← fan_limit,← fan_level]
  unfold calls targetWith devicesWith physicalWith
  rw [flatFee_eq (e:=e)]
  with_reducible exact (hp.2 i).1

theorem flat_width (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hl : floorLevel A r a ≤ height z) (hd : 1 ≤ ambient z)
    (hD : (ambient z:ℝ) ≤ Real.exp (a*height z)) (hK : (sites z:ℝ) ≤ Real.exp (a*height z)) :
    machineSizeWith A r a T z ≤ sites z * (flatWidth A r a P e.reserve).eval (height z) := by
  have ht (c : ℕ) (hc : 2 ≤ c) : T c ≤ P.eval c :=
    (Nat.le_add_right _ _).trans (hb c hc)
  have hb' := Query.Wire.machineSize_boundWith (engine:=e) (T:=T) (R₀:=P)
    hA ha (max_le_iff.mp hl).1 hd hD hK ht
  exact hb'.trans_eq (congrArg (fun q : Polynomial ℕ => sites z * q.eval (height z))
    (flatWidth_eq (e:=e) A a r P).symm)

end

theorem flat_slots (B : Polynomial ℕ) (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (ht : Fast T) (hu : Uniform parameters _ Z)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ∃ G : Polynomial ℕ, ∀ [e : Source] [Fits e] [FastWidth e], e.reserve = B →
      ∃ V : ∀ z, Circuit (machineSizeWith A r a T z),
        Fast (machineSizeWith A r a T) ∧ Uniform parameters _ V ∧
        ∀ M D L, Range A r a L M D →
          Fragment (menuWith A r a M D L) V A r a L M D G (fun K => band L D ≤ K) := by
  have ha₀ : 0 ≤ a := le_trans (Nat.cast_nonneg _) ha
  obtain ⟨Q,hq,hr⟩ := loaders A r a
  obtain ⟨S,hS⟩ := all_calls hA r a
  refine ⟨flatWidth A r a P B+(Query.Wire.halfRule (flatFee A r a P B true) + Query.Wire.halfRule (flatFee A r a P B false))+S+ActiveKeys.radiusRule countPower,?_⟩
  intro e he hf hp
  subst B
  let V := machineCircuitWith hA r a T (devicesWith A r a ha₀ T Z Q)
  obtain ⟨hw,hf',_⟩ := printedWith hA ha₀ ht hu hq
  have hh := generated_order (I:=Query.Wire.precision A r) (J:=sites) (T:=cutoff)
    (S:=machineSizeWith A r a T) (F:=V) (Query.Wire.precision_fast A r)
    hw (machine_liveWith A r a T) hf'
  refine ⟨fun z => nativeOrder (j:=cutoff z) (machine_liveWith A r a T z) (V z),hw,hh.1,?_⟩
  rintro M D L ⟨hl,hd,hD,hM⟩ K j hk hm hj hs
  let z := request L K D j
  have h₁ : 1 ≤ L := (by decide : 1 ≤ 240).trans
    (machine_ready (max_le_iff.mp hl).2).2.1
  have ht₀ := encode h₁ hd hk hm hj hD hM hs hl
  obtain ⟨hl',hd',hD',hK',hk'⟩ := inputs ht₀
  have hq₀ := hr z hl' hd'
  have hm₀ := combinedWith (Q:=Q) (R:=flatFee A r a P e.reserve)
    hA ha₀ ha hl' hd' hD' hk' hz hq₀
    (fun d => flat_mark (Q:=Q) ha₀ hA ha hb hl' hd' hD' hK' d (hq₀ d))
  obtain ⟨g,hg,hg₁,hg₂⟩ := billedWith hA ha hl' hD' (flatFee A r a P e.reserve) hm₀.1
  obtain ⟨_,hv,hi,hw'⟩ := hm₀.2.native_paid hg₁ hg₂ (parts_close _ _ _)
  have hx := flat_width hA ha hb hl' hd' hD' hK'
  have hs₀ := (Visit.parts_weight (uses A r a z) (sizeCall z)).trans_le (hS z hl' hd')
  have hw₀ := record_stepWith (flatWidth A r a P e.reserve)
    (Query.Wire.halfRule (flatFee A r a P e.reserve true) + Query.Wire.halfRule (flatFee A r a P e.reserve false))
    S ht₀ hx hg hs₀ hv hi hw'
  have ek : sites z = K := (Query.Wire.unpack_key h₁ hk hj).2.2.1
  have ej : cutoff z = j := (Query.Wire.unpack_key h₁ hk hj).2.2.2
  unfold z at ek ej
  simpa only [ek,ej] using! hw₀

namespace Unified
theorem fixed_provision (B : Polynomial ℕ) (hA : 0 ≤ A) (r : ℕ)
    (ha : (power countPower:ℝ) ≤ a) :
    ∃ G : Polynomial ℕ, ∀ [e : Source] [Fits e] [FastWidth e], e.reserve = B →
      ∃ V, Supplied A r a V G := by
  obtain ⟨T,P,Z,ht,hu,_,hz⟩ := DiscreteGaussianSpec.gaussian
  obtain ⟨S,X,_,hs,hf,hi⟩ := sparse_issued (P:=P) hA r ha ht hu
    (fun c h => (hz c h).1) (fun c h => (hz c h).2)
  obtain ⟨Y,hh⟩ := flat_slots B (P:=P) hA r ha ht hu
    (fun c h => (hz c h).1) (fun c h => (hz c h).2)
  refine ⟨X+Y,?_⟩
  intro e he ht₀ hb
  obtain ⟨F,hw,hg,hj⟩ := hh hb
  refine ⟨chosen S F,choose_generated hs hw hf hg,?_⟩
  intro M D L hr K j hk hm hd
  exact join_records (level_one hr) (hi M D L hr).2 (hj M D L hr) hk hm hd

end Unified
end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Main Space Print Family
section

/-! # One binary controlled generator for arbitrary recursive subcircuits

Only the slot capacity is polynomial in the level here. The device bill
uses the exact transcript, so no additional polynomial premise on the
recursive gate count is required. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainInstall
open Model QueryPhysical OriginalAlphabet EffectiveLibraryBits LayerEquipment
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
open MainTensor (Shears)
open SmallUniform (pvParameter pvOpen)
open FourierSchur.Uniform (params)
open SchurSlice (W)
open OriginalAlphabet.ClockLift.Request (capacity)
open scoped Real
universe u
variable {τ : ℝ} {B : pvParameter → ℕ} {S : ℕ → ℕ}
variable {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {F : Shears τ} {D : MainCount.Driver} {P G : Polynomial ℕ} {s : Source}
variable {V : ℕ → Σ n, Circuit n}

def Binary.price (s : Source) := finitePrice (e:=s) 1 10 growthRate

theorem Binary.supplied (h : Supplied (e:=s) 1 10 growthRate V G) :
    Binary.Ready.{u} s V G (Binary.price s) := by
  apply Binary.issue h.1
  refine ⟨max (floorLevel 1 10 growthRate) (QueryPulseThreshold.threshold ((1:ℝ)+4+6) 1 10),?_⟩
  intro L hL M D hM hD hm hd
  obtain ⟨hr,ht⟩ := max_le_iff.mp hL
  have he : Real.exp L ≤ Real.exp (growthRate * L) :=
    Real.exp_le_exp.mpr (le_mul_of_one_le_left (Nat.cast_nonneg L) growth_one)
  have ha : Range 1 10 growthRate L M D := ⟨hr,hD,hd.trans he,hm.trans he⟩
  exact ⟨h.installed ht ha hM,h.2 M D L ha⟩

theorem Family.ready (h : Family.Provides F D U S 1 10 growthRate) :
    ∃ (s : Source) (P : Polynomial ℕ) (V : ℕ → Σ n, Circuit n) (G : Polynomial ℕ),
      Ticket.Installed s F D U S P ∧ FastWidth s ∧ Fits s ∧
      Binary.Ready.{u} s V G (Binary.price s) ∧
      ∀ {M d L g n : ℕ} {l : List ℕ} {C : Circuit n},
        Billed (Extended (Binary.library s M d L)) C g l →
          ∃ ys, Ticket.Paid s F D U S 1 10 growthRate M d L C g l ys := by
  obtain ⟨E,P,T,G,h₁,h₂,h₃,h₄,h₅⟩ := h
  exact ⟨E,P,T,G,h₁,h₂,h₃,Binary.supplied h₄,h₅⟩

theorem Family.build (F : Shears τ) (D : MainCount.Driver) (hF : F.Compact D)
    (hs : Fast S) (hb : Fast (fun y => B (pvOpen y)))
    (hu : Model.Generation.Uniform params (fun x => W x.1+B x) U)
    (h : Recursive.Requests U S) {X : Polynomial ℕ}
    (hw : ∀ z d i, Recursive.Called S z i → B (Recursive.slot S z d i) ≤
        (capacity z)^2 * X.eval (Tensor.radius z d)) :
    ∃ (s : Source) (P : Polynomial ℕ) (V : ℕ → Σ n, Circuit n) (G : Polynomial ℕ),
      Ticket.Installed s F D U S P ∧ FastWidth s ∧ Fits s ∧
      Binary.Ready.{u} s V G (Binary.price s) ∧
      ∀ {M d L g n : ℕ} {l : List ℕ} {C : Circuit n},
        Billed (Extended (Binary.library s M d L)) C g l →
          ∃ ys, Ticket.Paid s F D U S 1 10 growthRate M d L C g l ys :=
  Family.ready (Family.next F D hF hs hb hu h hw (A:=1) (a:=growthRate)
    zero_le_one 10 le_rfl)

namespace Batch
variable {M d L R n r : ℕ} {x : ℕ → Key} {off : ℕ → ℕ} {fee : ℕ → ℕ → ℕ → ℕ}

theorem pay (hi : Ticket.Installed s F D U S P)
    (hw : LayerEquipment.Installed V (Binary.library s M R L)
       L M R (G.eval L) (fee M R L) (precisionAt 1 10 L))
    (hd : d≤R) (hx : ∀ j<r, Valid M d (x j))
    (hf : Fits V L R n r off x) :
    ∃ g ≤ cost V L R r x + (pairs r x).sum*G.eval L,
    ∃ l : List ℕ, squares l ≤ (pairs r x).sum*G.eval L ∧
      InteractionLayerNext.Receipt V (Binary.library s M R L) L M d R
        (max 1 ((M:ℝ)/R)*G.eval L) (gates V L R n r off x) (cost V L R r x) g (pairs r x) l ∧
      ∃ ys, Ticket.Paid s F D U S 1 10 growthRate M R L (gates V L R n r off x) g l ys := by
  obtain ⟨g,hg,l,hl,ht⟩ := receipt hw hd hx hf
  exact ⟨g,hg,l,hl,ht,Ticket.charge hi zero_le_one le_rfl ht.inner⟩

theorem node {p J : ℝ} {m w : ℕ} {A : Shears (2+p)} {calls : List ℕ}
    (hi : Ticket.Installed s A D U S P)
    (hw : LayerEquipment.Installed V (Binary.library s M R L)
       L M R (G.eval L) (fee M R L) (precisionAt 1 10 L))
    (hd : d≤R) (hx : ∀ j<r, Valid M d (x j))
    (hf : Fits V L R n r off x)
    (hc : ∀ i ∈ calls, 2 ≤ i) (hh : 2*calls.sum ≤ m)
    (hm : (30:ℝ)*((pairs r x).sum*G.eval L:ℕ) ≤ (m:ℝ)*J)
    (hb : max 1 ((M:ℝ)/R)*G.eval L ≤ Recursion.radius m w * J) :
    ∃ g ≤ cost V L R r x + (pairs r x).sum*G.eval L,
    ∃ (l ys : List ℕ) (E : Recursion.Node m w J),
      Ticket.Paid s A D U S 1 10 growthRate M R L (gates V L R n r off x) g l ys ∧
      List.ofFn E.d = calls ∧ List.ofFn E.a = Ticket.loaded ys := by
  obtain ⟨g,hg,l,hl,ht,ys,hy⟩ := pay (G:=G) (fee:=fee) hi hw hd hx hf
  have hm' : (30:ℝ)*squares l ≤ (m:ℝ)*J :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) (by norm_num : (0:ℝ)≤30)).trans hm
  obtain ⟨E,he,he'⟩ := hy.node hc hh hm' (fun b hz => (ht.cap b hz).trans hb)
  exact ⟨g,hg,l,ys,E,hy,he,he'⟩

end Batch
end FourierSchur.MainInstall

end
end

-- Main Space Print Closure
section

/-! Binary control streams on the recursive installation.
Generation has no validity hypothesis. Correctness and the two capacity
charges concern precisely the same gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainInstall
open Model QueryPhysical OriginalAlphabet EffectiveLibraryBits
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
open MainTensor (Shears)
open SmallUniform (pvParameter)
open SchurSlice (W)
open Sequencer (atIndex)
open scoped Real
universe u
variable {τ : ℝ} {B : pvParameter → ℕ} {S : ℕ → ℕ}
variable {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {F : Shears τ} {D : MainCount.Driver} {P G : Polynomial ℕ} {s : Source}
variable {V : ℕ → Σ n, Circuit n} {price : ℕ → ℕ → ℕ → ℕ}
variable {M d L R n r : ℕ} {off : ℕ → ℕ}

namespace Sequencer
theorem load_pay {x : ℕ → Item} (hi : Ticket.Installed s F D U S P)
    (hw : InteractionLayerNext.Installed V (Binary.library s M R L)
       L M R (G.eval L) (price M R L) (precisionAt 1 10 L))
    (hd : d ≤ R) (hn : 0<n)
    (hx : ∀ j<r, eligible M d (x j)) (ho : ∀ j<r, off j + (x j).1*G.eval L ≤ n) :
    let ks := (List.range r).map (fun j => (x j).1)
    let c := load V L R hn r off x
    ∃ g ≤ 2*r + ks.sum*G.eval L, ∃ l : List ℕ, squares l ≤ ks.sum*G.eval L ∧
      InteractionLayerNext.Receipt V (Binary.library s M R L) L M d R (max 1 ((M:ℝ)/R)*G.eval L)
        c (2*r) g ks l ∧
      ∃ ys, Ticket.Paid s F D U S 1 10 growthRate M R L c g l ys := by
  obtain ⟨_,_,g,hg,l,hl,ht⟩ := load_verified hw hd hn hx ho
  exact ⟨g,hg,l,hl,ht,Ticket.charge hi zero_le_one le_rfl ht.inner⟩
end Sequencer

namespace Batch

def Charged (s : Source) (F : Shears τ) (D : MainCount.Driver)
    (U : ∀ z : pvParameter, Circuit (W z.1+B z)) (S : ℕ → ℕ)
    (V : ℕ → Σ n, Circuit n) (G : Polynomial ℕ)
    (M d L R : ℕ) (hn : 0<n) (r : ℕ) (off : ℕ → ℕ) (x : ℕ → Key) :=
  let C := guarded V L R hn r off x
  (∀ z, run C z = run (gates V L R n r off x) z) ∧
  C.length = total V L R ((List.range r).map x) + 2*r ∧
  ∃ g ≤ mass r x * (16*G.eval L+16), ∃ l : List ℕ, squares l ≤ 2*mass r x*G.eval L ∧
    InteractionLayerNext.Receipt V (Binary.library s M R L) L M d R
      (max 1 ((M:ℝ)/R)*G.eval L) C (cost V L R r x + 2*r) g (pairs r x) l ∧
    ∃ ys, Ticket.Paid s F D U S 1 10 growthRate M R L C g l ys

theorem close (hi : Ticket.Installed s F D U S P)
    (h : Binary.Ready.{u} s V G price)
    {f g w k : ℕ → ℕ} {a : ℕ → ℕ → ℕ} {y : ℕ → ℕ → Key}
    (hf : Fast f) (hg : Fast g) (hw : Fast w) (hn : ∀ q, 0<w q) (hk : Fast k)
    (ha : Fast (atIndex a)) (hy : Fast (atIndex y)) :
    InteractionLayerNext.Printed (fun q => ⟨w q,guarded V (f q) (g q) (hn q) (k q) (a q) (y q)⟩) ∧
    ∃ T : ℕ, ∀ q M d : ℕ, 0<M → 1≤g q → T ≤ f q →
      (M:ℝ) ≤ Real.exp (f q) → (g q:ℝ) ≤ Real.exp (f q) → d ≤ g q →
      (∀ j<k q, Valid M d (y q j)) →
      (∀ j<k q, a q j + (y q j).1*(16*G.eval (f q)+14) ≤ w q) →
      Charged s F D U S V G M d (f q) (g q) (hn q) (k q) (a q) (y q) := by
  obtain ⟨T,hT⟩ := h.bank
  refine ⟨guarded_printed h.plain hf hg hw hn hk ha hy,T,?_⟩
  intro q M d hM hd ht hM' hd' hdg hx ho
  have hs := (hT (f q) ht M (g q) hM hd hM' hd').1
  have hs' := LayerEquipment.installed_switch.{u} hs hd hM' hd'
  have hit := fits_of_valid hs' hdg hx ho
  obtain ⟨g',he,l,hl,hr⟩ := guarded_receipt hs hdg (hn q) hx hit
  exact ⟨guarded_run V _ _ _ _ _ _,guarded_length (hn q) hit,
    g',he,l,hl,hr,Ticket.charge hi zero_le_one le_rfl hr.inner⟩

end Batch
end FourierSchur.MainInstall

end
end

-- Main Install Schedule
section

/-! One level polynomial for all binary segmentation functions and
all child implementations with the stated common width. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7800
noncomputable section
namespace FourierSchur.MainInstall.Family
open Model EffectiveLibraryBits OriginalAlphabet
open SmallUniform (pvParameter psRoot)
open SchurSlice (W)
open MainTensor (Shears diagonal diagonalWidth)
open Ticket (Tariff rescale)
open Recursive (Narrow)
open PulseSlot.Variable.Physical.Digit.Unified (Supplied fixed_provision growthRate)
variable {p : ℝ} {P R G : Polynomial ℕ}

def Standard (F : Shears (2+p)) (D : MainCount.Driver) (P R G : Polynomial ℕ) : Prop :=
  ∀ {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}, Narrow U P →
    ∀ {S : ℕ → ℕ}, Fast S →
      ∃ (s : Source) (V : ℕ → Σ n, Circuit n), Ticket.Installed s F D U S R ∧
        FastWidth s ∧ Fits s ∧ Supplied (e:=s) 1 10 growthRate V G

theorem standard (F : Shears (2+p)) (D : MainCount.Driver) (hF : F.Compact D)
    (P : Polynomial ℕ) : ∃ R G, Standard F D P R G := by
  obtain ⟨R,hR⟩ := MainTensor.compact_width F D hF (rescale P)
  obtain ⟨G,hG⟩ := fixed_provision (Tensor.reserve R) (a:=growthRate) (A:=1) zero_le_one 10 le_rfl
  refine ⟨R,G,?_⟩
  intro B U h S hs
  let e := Recursive.installed F D U hs h.width h.prints (h.requests S) R
  have ht : Tensor.Admissible F D (diagonalWidth B) S R := by
    intro z d
    exact hR (B:=diagonalWidth B) (v:=d) (R:=Tensor.radius z d) (ClockLift.Device.cap z) (S z)
      (le_max_right _ _) (le_max_left _ _) (h.fit S z d)
  letI hf : FastWidth e := Tensor.source_fast F D (diagonal U) hs
    (MainTensor.diagonal_fast h.width) (MainTensor.diagonal_uniform h.prints)
    (Recursive.runs U (h.requests S)) ht
  letI hw : Fits e := Tensor.source_fits F D (diagonal U) hs
    (MainTensor.diagonal_fast h.width) (MainTensor.diagonal_uniform h.prints)
    (Recursive.runs U (h.requests S)) ht
  obtain ⟨V,hV⟩ := hG (e:=e) rfl
  exact ⟨e,V,Ticket.recursive F D U hs h.width h.prints (h.requests S) R,hf,hw,hV⟩

theorem standard_seed (hτ : Rank.omega < 2+p) :
    ∃ (F : Shears (2+p)) (D : MainCount.Driver) (P R G Q : Polynomial ℕ),
      F.Compact D ∧ Narrow psRoot P ∧ Standard F D P R G ∧ Tariff F D 1 10 growthRate Q := by
  obtain ⟨F,D,Q,hF,hQ,_⟩ := at_node hτ
  obtain ⟨P,hP⟩ := Recursive.root_narrow
  obtain ⟨R,G,h⟩ := standard F D hF P
  exact ⟨F,D,P,R,G,Q,hF,hP,h,hQ⟩

end FourierSchur.MainInstall.Family

end
end

-- Main Install Contract
section

/-! Apply the contractive tariff to the actual child keys, including
their precision. An interval of length one vacuously pays its children. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8300
noncomputable section
namespace FourierSchur.MainInstall.Ticket
open Model QueryPhysical Recursion OriginalAlphabet
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open PulseSlot.Variable.Physical.Digit.Unified (growthRate poolWith)
open SmallUniform (pvParameter)
open SchurSlice (W)
open MainTensor (Shears allowance compression binarySegment binary_segment_eq)
open Query.Wire (fan)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {s : Source} {p : ℝ} {L d b M m w n g H : ℕ} {C : Circuit n}
variable {F : Shears (2+p)} {D : MainCount.Driver} {Q : Polynomial ℕ} {l ys : List ℕ}

def stepSize (p : ℝ) (m w b : ℕ) (_ : ℕ) :=
  binarySegment m w (compression p b)

def Local (p : ℝ) (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (m w b L : ℕ) :=
  ∀ i q, 2 ≤ i → i ≤ binarySegment m w (compression p b) →
    10 ≤ q → q ≤ limit 1 10 growthRate L →
    ((U (i,i,q)).length:ℝ) ≤ allowance p b i i

theorem Local.base (hu : min (w^2) m ≤ compression p b) : Local p U m w b L := by
  intro i q hi hs
  rw [short_split hu] at hs
  omega

variable {S : ℕ → ℕ}

theorem Paid.local_budget
    (h : Paid s F D U S 1 10 growthRate M d L C g l ys)
    (hc : Local p U m w b L)
    (hv : ∀ y ∈ ys, S (fan y) = binarySegment m w (compression p b)) :
    ∀ x ∈ ys.flatMap (hops S 1 10 growthRate),
      ((U x).length:ℝ) ≤ allowance p b x.1 x.2.1 := by
  rintro ⟨i,j,q⟩ hx
  have hs : ∀ y ∈ ys, dense y →
      max 1 (S (fan y)) = binarySegment m w (compression p b) :=
    fun y hy _ => by
      rw [hv y hy]
      exact max_eq_right (le_max_left 1 _)
  obtain ⟨he,hi,ht⟩ := child_small hx hs
  change i = j at he
  subst j
  exact hc _ _ hi ht (h.precision zero_le_one le_rfl hx).1 (h.precision zero_le_one le_rfl hx).2

theorem Paid.total {calls : List ℕ}
    (h : Paid s F D U S 1 10 growthRate M d L C g l ys)
    (hp : 0 < p) (hm : 2 ≤ m) (hw : 1 ≤ w) (hb : 2 ≤ b)
    (hq : Tariff F D 1 10 growthRate Q)
    (hh : factor H ((SparseFees.fanPrice 1 10 growthRate).eval L) (Q.eval L) ≤ b)
    (hg : g ≤ m*H) (hs : squares l ≤ m*H)
    (hr : ∀ a ∈ l, (a:ℝ) ≤ radius m w * (H:ℝ))
    (hc : Local p U m w b L)
    (hv : ∀ y ∈ ys, S (fan y) = binarySegment m w (compression p b))
    (hn : ∀ i ∈ calls, 2 ≤ i) (ht : 2*calls.sum ≤ m) :
    let bill := RecursionNode.invoice (allowance p b) (calls.map (fun i => (i,min w i)))
    (C.length:ℝ) + bill ≤ allowance p b m w ∧
      ((dagger C).length:ℝ) + bill ≤ allowance p b m w := by
  intro bill
  have he : ∀ y ∈ ys, dense y →
      max 1 (S (fan y)) = segmentSize (radius m w) (compression p b) := by
    intro y hy _
    rw [hv y hy,binary_segment_eq,max_eq_right (size_pos _ _)]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := purse_mass _ _ hh hg hs hr
  obtain ⟨E,_,_,hf,hi⟩ := h.reduction hq he (h.local_budget hc hv) hn ht h₁ h₂ h₃ h₄
  have hx := MainTensor.fixed_step E hp hm hw hb
  exact ⟨hf.trans hx,hi.trans hx⟩

theorem Paid.contract
    (h : Paid s F D U (stepSize p m w b) 1 10 growthRate M d L C g l ys)
    (hp : 0 < p) (hm : 2 ≤ m) (hw : 1 ≤ w) (hb : 2 ≤ b)
    (hq : Tariff F D 1 10 growthRate Q)
    (hh : factor H ((SparseFees.fanPrice 1 10 growthRate).eval L) (Q.eval L) ≤ b)
    (hg : g ≤ m*H) (hs : squares l ≤ m*H)
    (hr : ∀ a ∈ l, (a:ℝ) ≤ radius m w * (H:ℝ))
    (hc : Local p U m w b L) :
    (C.length:ℝ) ≤ allowance p b m w ∧ ((dagger C).length:ℝ) ≤ allowance p b m w := by
  simpa only [RecursionNode.invoice,List.map_nil,List.sum_nil,add_zero] using
    h.total (calls:=[]) hp hm hw hb hq hh hg hs hr hc (fun _ _ => rfl) (by simp) (by simp)

theorem trace_total {V : ℕ → Σ n, Circuit n} {v : Σ n, Circuit n}
    {K d' : ℕ} {R : ℝ} {P : Polynomial ℕ} {calls : List ℕ}
    (h : Installed s F D U (stepSize p m w b) P)
    (hp : 0 < p) (hm : 2 ≤ m) (hw : 1 ≤ w) (hb : 2 ≤ b)
    (hq : Tariff F D 1 10 growthRate Q)
    (hh : factor H ((SparseFees.fanPrice 1 10 growthRate).eval L) (Q.eval L) ≤ b)
    (hc : Local p U m w b L)
    (hn : ∀ i ∈ calls, 2 ≤ i) (ht : 2*calls.sum ≤ m)
    (tr : InteractionLayerNext.Trace V (poolWith (engine:=s) 1 10 growthRate M d L) L M d' d K R v l)
    (hk : K ≤ m*H) (hr : R ≤ radius m w * (H:ℝ)) :
    let bill := RecursionNode.invoice (allowance p b) (calls.map (fun i => (i,min w i)))
    ∃ g ≤ K, ∃ ys, Paid s F D U (stepSize p m w b) 1 10 growthRate M d L v.2 g l ys ∧
      (v.2.length:ℝ) + bill ≤ allowance p b m w ∧
      ((dagger v.2).length:ℝ) + bill ≤ allowance p b m w := by
  intro bill
  obtain ⟨_,_,⟨g,hg,ht₀,_⟩,hs,hr₀⟩ := tr
  obtain ⟨ys,hy⟩ := charge h zero_le_one le_rfl ht₀
  exact ⟨g,hg,ys,hy,hy.total hp hm hw hb hq hh (hg.trans hk) (hs.trans hk)
    (fun a ha => (hr₀ a ha).trans hr) hc (fun _ _ => rfl) hn ht⟩

end FourierSchur.MainInstall.Ticket

end
end

-- Exterior Tint Dock Many
section

/-! The prepared exchange block with arbitrary reference sectors. Both
lengths and both masks can vary with that reference. The reference is
carried through the common binary circuit and does not enter its price. -/
set_option autoImplicit false
set_option maxHeartbeats 281000
set_option maxRecDepth 10200
set_option synthInstance.maxHeartbeats 390000
set_option synthInstance.maxSize 2150
noncomputable section
namespace FourierSchur.ExteriorFlow.Dock
open Model (Bits Layout Circuit Space dagger run)
open Control (flat place)
open Model.Generation (Uniform)
open SmallEraseTM (parameters uniform_flat)
open EffectiveLibraryBits (Fast)
open OriginalAlphabet.PulseAddress.Bank.All
open OriginalAlphabet.PulseAddress (accuracy)
open OriginalAlphabet.GridPrinter (fadd)
open OriginalAlphabet.RationalPair (library)
open PulseSlot.Variable (Frame)
open PulseSlot.Variable.Physical.Prepare (branched sampledKey key_injective)
open HaarLoops (States)
open PaddedPhysical (countPower SetZero blockHamiltonian)
open HaarFinalParam (bits)
open ExteriorTint.Local (stack reference reference_paid issued_price invoice_bound
  sizeFactor constant exponent)
open ExteriorTint.Masked (branch_norm)
open Program.Machine (groups rank precision domain device Paid oracle_of_whole)
open PulseGrid (evolutionReady)
open NandCompiler (zeros)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {A C R B a p : ℝ} {dual : Bool} {x K : ℕ} {N : ℕ → ℕ}

attribute [local irreducible] groups rank d
set_option genInjectivity false in
set_option genSizeOf false in
structure Row (x K : ℕ) where
  k : ℕ
  l : ℕ
  hk : k ≤ d x*d x
  hl : l ≤ d x*d x
  c : PulseSlot.Variable.Frame (groups x K) (rank x K) K k
  f : PulseSlot.Variable.Frame (groups x K) (rank x K) K l
  ψ : States k l (2^groups x K) (2^rank x K)
  zero : SetZero (k:=k) (l:=l) (s:=2^groups x K * 2^rank x K) ψ

abbrev spanAt (N : ℕ → ℕ) (A C R B a : ℝ) (dual : Bool) (x K : ℕ) :=
  W N A C R B a dual x K (labels a x K) (copies B a x)

def Row.input (r : Row x K) (N : ℕ → ℕ) (A C R B a : ℝ) (dual : Bool)
    (hL : 240 ≤ L x) : Space (spanAt N A C R B a dual x K) :=
  branched (split_bits x K) (domain x K) hL dual r.c r.f r.ψ a
    (zeros (spare N A C R B a dual x K (copies B a x)))

def Row.output (r : Row x K) (N : ℕ → ℕ) (B : ℝ)
    (hL : 240 ≤ L x) (i : Fin (digits A C x)) (u : Fin (outer R a dual x)) :
    Space (spanAt N A C R B a dual x K) :=
  let y := QueryPrecision.evolution (blockHamiltonian r.k r.l (2^groups x K*2^rank x K) dual)
    (2^groups x K*2^rank x K:ℕ) (angle i u) r.ψ
  branched (split_bits x K) (domain x K) hL dual r.c r.f y a
    (zeros (spare N A C R B a dual x K (copies B a x)))

theorem Row.norm (r : Row x K) (N : ℕ → ℕ) (A C R B a : ℝ) (dual : Bool)
    (hL : 240 ≤ L x) : ‖r.input N A C R B a dual hL‖ = ‖r.ψ‖ :=
  (stage_error (ExteriorJoin.accuracy_pos B a (L x)) (width A C R B a dual x)
    (32*precision B a x) (device N B a x K) dual (library.sampler (domain x K) hL a)
    (PulseSlot.Variable.Physical.Prepare.key_injective (split_bits x K) (domain x K) hL a) r.c r.f r.ψ).1

def Coherent (N : ℕ → ℕ) (K : ℕ) (B : ℝ) (hL : 240 ≤ L x)
    (i : Fin (digits A C x)) (u : Fin (outer R a dual x))
    {M : ℕ} (S : Circuit (spanAt N A C R B a dual x K + M)) : Prop :=
  ∀ {J : Type} [Fintype J] {tag : J → Bits M}, Function.Injective tag →
    ∀ r : J → Row x K,
      let E := flat (spanAt N A C R B a dual x K) M
      let X := stack E tag (fun z => (r z).input N A C R B a dual hL)
      let Y := stack E tag (fun z => (r z).output N B hL i u)
      ‖X‖^2 = ∑ z, ‖(r z).ψ‖^2 ∧
        ‖Model.run S X - Y‖ ≤ 3*Real.exp (-B*L x)*‖X‖ ∧
        ‖Model.run (dagger S) Y - X‖ ≤ 3*Real.exp (-B*L x)*‖X‖

theorem coherent {hL : 240 ≤ L x} {i : Fin (digits A C x)} {u : Fin (outer R a dual x)}
    {S : Circuit (spanAt N A C R B a dual x K)}
    (hS : ∀ r : Row x K, ‖Model.run S (r.input N A C R B a dual hL) - r.output N B hL i u‖ ≤
      3*Real.exp (-B*L x)*‖r.ψ‖) (M : ℕ) :
    Coherent N K B hL i u (place (flat _ M) S) := by
  intro J _ tag ht r E X Y
  constructor
  · unfold X stack
    rw [branch_norm E ht]
    simp only [Row.norm]
  · apply reference S E ht (fun z => (r z).input N A C R B a dual hL)
      (fun z => (r z).output N B hL i u) (by positivity)
    intro z
    rw [Row.norm]
    exact hS _

end FourierSchur.ExteriorFlow.Dock

end
end
