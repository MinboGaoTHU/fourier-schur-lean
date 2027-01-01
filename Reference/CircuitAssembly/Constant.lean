import Reference.CircuitAssembly.Ticket
import Reference.CollectiveSwaps.Envelope
import Reference.MatrixMultiplication.Device
import Reference.TensorPowers.Depth
import Reference.MainResults.Theorem
import Reference.CircuitAssembly.Budget
import Reference.ExteriorPowers.ExteriorFlowDockCode
import Reference.CircuitAssembly.PhysicalSupply
import Reference.CollectiveSwaps.One
import Reference.Interactions.PriceChecked

-- Main Install Constant
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      2*Y+F+2*Y := by sorry

def flatCover (X Y : Polynomial ℕ) := 7*X + 2*Y

theorem cover_eq (X Y : Polynomial ℕ) : flatCover X Y = 7*X + 2*Y := by sorry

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
    Vacua.Print.spaceFeeWith (engine:=e) R := by sorry

theorem flatFee_eq (A a : ℝ) (r : ℕ) (P : Polynomial ℕ) (dual : Bool) :
    flatFee A r a P e.reserve dual =
      let X := fanAccuracy A r
      let C := precisionFactor a
      let Y := topRule X C a dual + volumeRule * Vacua.Print.spaceFeeWith (engine:=e) (registerRule X a) +
        Vacua.Print.overhead X a P
      let F := 12*Y + Series.tariff X C a dual*(2*ActiveKeys.parityRule + Y +
        (2:Polynomial ℕ)*Commands.polynomial X C a dual + volumeRule * gateFee (registerRule X a))
      2*Y+F+2*Y := by sorry

theorem flatWidth_eq (A a : ℝ) (r : ℕ) (P : Polynomial ℕ) :
    flatWidth A r a P e.reserve =
      7*(topRule (fanAccuracy A r) (precisionFactor a) a true +
    volumeRule * Vacua.Print.spaceFeeWith (engine:=e) (registerRule (fanAccuracy A r) a) +
    Vacua.Print.overhead (fanAccuracy A r) a P) + 2*(topRule (fanAccuracy A r) (precisionFactor a) a false +
    volumeRule * Vacua.Print.spaceFeeWith (engine:=e) (registerRule (fanAccuracy A r) a) +
    Vacua.Print.overhead (fanAccuracy A r) a P) := by sorry

theorem flat_mark (ha₀ : 0 ≤ a) (hA : 0 ≤ A)
    (ha : (power countPower:ℝ) ≤ a) (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    {Q : Loaders A r a} (hl : floorLevel A r a ≤ height z) (hd : 1 ≤ ambient z)
    (hD : (ambient z:ℝ) ≤ Real.exp (a*height z)) (hK : (sites z:ℝ) ≤ Real.exp (a*height z))
    (d : Bool) (hq : Tape.Runs (fanAccuracy A r) (precisionFactor a) a d (Fan.Request.input (fan z))
      (Q d (Fan.Request.input (fan z)))) (i : ℕ) :
    Visit.budget (targetWith A r a z) 0 (devicesWith A r a ha₀ T Z Q d (fan z) i)
      (calls A r a z d) (sites z * (flatFee A r a P e.reserve d).eval (height z)) := by sorry

theorem flat_width (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hl : floorLevel A r a ≤ height z) (hd : 1 ≤ ambient z)
    (hD : (ambient z:ℝ) ≤ Real.exp (a*height z)) (hK : (sites z:ℝ) ≤ Real.exp (a*height z)) :
    machineSizeWith A r a T z ≤ sites z * (flatWidth A r a P e.reserve).eval (height z) := by sorry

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
          Fragment (menuWith A r a M D L) V A r a L M D G (fun K => band L D ≤ K) := by sorry

namespace Unified
theorem fixed_provision (B : Polynomial ℕ) (hA : 0 ≤ A) (r : ℕ)
    (ha : (power countPower:ℝ) ≤ a) :
    ∃ G : Polynomial ℕ, ∀ [e : Source] [Fits e] [FastWidth e], e.reserve = B →
      ∃ V, Supplied A r a V G := by sorry

end Unified
end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Main Space Print Family
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Binary.Ready.{u} s V G (Binary.price s) := by sorry

theorem Family.ready (h : Family.Provides F D U S 1 10 growthRate) :
    ∃ (s : Source) (P : Polynomial ℕ) (V : ℕ → Σ n, Circuit n) (G : Polynomial ℕ),
      Ticket.Installed s F D U S P ∧ FastWidth s ∧ Fits s ∧
      Binary.Ready.{u} s V G (Binary.price s) ∧
      ∀ {M d L g n : ℕ} {l : List ℕ} {C : Circuit n},
        Billed (Extended (Binary.library s M d L)) C g l →
          ∃ ys, Ticket.Paid s F D U S 1 10 growthRate M d L C g l ys := by sorry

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
          ∃ ys, Ticket.Paid s F D U S 1 10 growthRate M d L C g l ys := by sorry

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
      ∃ ys, Ticket.Paid s F D U S 1 10 growthRate M R L (gates V L R n r off x) g l ys := by sorry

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
      List.ofFn E.d = calls ∧ List.ofFn E.a = Ticket.loaded ys := by sorry

end Batch
end FourierSchur.MainInstall

end
end

-- Main Space Print Closure
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ∃ ys, Ticket.Paid s F D U S 1 10 growthRate M R L c g l ys := by sorry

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
      Charged s F D U S V G M d (f q) (g q) (hn q) (k q) (a q) (y q) := by sorry

end Batch
end FourierSchur.MainInstall

end
end

-- Main Install Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (P : Polynomial ℕ) : ∃ R G, Standard F D P R G := by sorry

theorem standard_seed (hτ : Rank.omega < 2+p) :
    ∃ (F : Shears (2+p)) (D : MainCount.Driver) (P R G Q : Polynomial ℕ),
      F.Compact D ∧ Narrow psRoot P ∧ Standard F D P R G ∧ Tariff F D 1 10 growthRate Q := by sorry

end FourierSchur.MainInstall.Family

end
end

-- Main Install Contract
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem Local.base (hu : min (w^2) m ≤ compression p b) : Local p U m w b L := by sorry

variable {S : ℕ → ℕ}

theorem Paid.local_budget
    (h : Paid s F D U S 1 10 growthRate M d L C g l ys)
    (hc : Local p U m w b L)
    (hv : ∀ y ∈ ys, S (fan y) = binarySegment m w (compression p b)) :
    ∀ x ∈ ys.flatMap (hops S 1 10 growthRate),
      ((U x).length:ℝ) ≤ allowance p b x.1 x.2.1 := by sorry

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
      ((dagger C).length:ℝ) + bill ≤ allowance p b m w := by sorry

theorem Paid.contract
    (h : Paid s F D U (stepSize p m w b) 1 10 growthRate M d L C g l ys)
    (hp : 0 < p) (hm : 2 ≤ m) (hw : 1 ≤ w) (hb : 2 ≤ b)
    (hq : Tariff F D 1 10 growthRate Q)
    (hh : factor H ((SparseFees.fanPrice 1 10 growthRate).eval L) (Q.eval L) ≤ b)
    (hg : g ≤ m*H) (hs : squares l ≤ m*H)
    (hr : ∀ a ∈ l, (a:ℝ) ≤ radius m w * (H:ℝ))
    (hc : Local p U m w b L) :
    (C.length:ℝ) ≤ allowance p b m w ∧ ((dagger C).length:ℝ) ≤ allowance p b m w := by sorry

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
      ((dagger v.2).length:ℝ) + bill ≤ allowance p b m w := by sorry

end FourierSchur.MainInstall.Ticket

end
end

-- Exterior Tint Dock Many
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (hL : 240 ≤ L x) : ‖r.input N A C R B a dual hL‖ = ‖r.ψ‖ := by sorry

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
    Coherent N K B hL i u (place (flat _ M) S) := by sorry

end FourierSchur.ExteriorFlow.Dock

end
end
