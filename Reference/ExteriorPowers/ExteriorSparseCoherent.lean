import Reference.ExteriorPowers.ExteriorSparseApply
import Reference.QueryCircuits.QueryKeyCost
import Reference.CircuitAssembly.Constant
import Reference.MatrixMultiplication.Device
import Reference.CollectiveSwaps.WideBranches
import Reference.ExteriorPowers.ExteriorFlowOrbitCharge
import Reference.CollectiveSwaps.WideOutput
import Reference.MainResults.PhysicalImplementation

-- Exterior Sparse Coherent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coherent local action on the direct sum of all live columns of
one sparse directory position. Both the unused row contents and the
active group can vary from column to column. The exchange circuit is
placed once. The error is charged to the full input norm. -/
set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 6650
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1700
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open Model Control
open ShuffleLift (slot slot_run)
open ExteriorHaar (W route routing rawGroups standardHamilton)
open ExteriorTint.Local (Fiber route_norm)
open ExteriorFlow (phase Choice install install_data)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorDual (reverse_distance)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {p k l K m L t w b : ℕ} {M ε : ℝ}

abbrev liveSize (m K p t b w : ℕ) := ExteriorDual.Sparse.span m K p (headBits t (b*b)+w)

def placed (K p : ℕ) (i : Fin m) (hN : nativeWidth t (b*b) b ≤ w+1) (hb : 1+1 ≤ b)
    (dual : Bool) (U : Circuit (w+1)) :=
  place (flat (liveSize m K p t b w) (witnessWidth K p m)) (advance K p i hN hb dual U)

theorem placed_trace (K p : ℕ) (i : Fin m) (hN : nativeWidth t (b*b) b ≤ w+1) (hb : 1+1 ≤ b)
    (dual : Bool) (U : Circuit (w+1)) :
    DigitalPulse.Edge.Guard.Trace U (placed K p i hN hb dual U) b := by sorry

variable (cL : PulseSlot.Variable.Frame p 0 K k) (cR : PulseSlot.Variable.Frame p 0 K l)
    (v : Choice) (i : Fin m) (d : Bool) (y : ℝ) (U : Circuit (w+1))
    (hN : nativeWidth t (b*b) b ≤ w+1) (hb : 1+1 ≤ b)
    (X : Column p k l v → Fin m → Bits (headBits t (b*b)+w))

def lane (x : W k l (2^p) 1) (next : Bool) (z : Live cL cR v i) :
    Space (liveSize m K p t b w) :=
  let G := Classical.choose z.property
  let Y := rawGroups k l 1 d v G y x
  let Z := phase (standardHamilton k l 1 d v.1 v.2.1 z.val.1) (-y) Y
  resident (localFrames z.val.2 (Classical.choose_spec z.property)) i (X z.val) hN hb y
    (Fiber.read z.val.2 (if next then Z else Y))

def subtotal (x : W k l (2^p) 1) (next : Bool) :=
  ∑ z, slot (flat _ _) (witnessWord cL cR v i z) (lane cL cR v i d y hN hb X x next z)

theorem live_expense (x : W k l (2^p) 1) :
    let C := placed K p i hN hb (v.1 && d) U
    let S := subtotal cL cR v i d y hN hb X x
    ‖run C (S false) - S true‖^2 =
      ∑ z : Column p k l v, expense cL cR v i d y U hN hb (X z) x z.2 := by sorry

theorem live_action {x : W k l (2^p) 1} {hg : ∃ s : ℕ, 2^p = 2^s}
    (hu : SwapAction U t (b*b) b ε) (hε : 0 ≤ ε) (hy : |y| ≤ 1)
    (hL : 0 < L) (hM : 0 ≤ M) (hMb : M ≤ b) (hx : Supported m x)
    (hP : (install k l 1 hg d v).bad (install_data v d) L b M x = 0) :
    let C := placed K p i hN hb (v.1 && d) U
    let R := route k l (routing 1 hg d v) x
    let S := subtotal cL cR v i d y hN hb X R
    ‖run C (S false) - S true‖ ≤ tariff t (b*b) b ε * ‖x‖ ∧
      ‖run (dagger C) (S true) - S false‖ ≤ tariff t (b*b) b ε * ‖x‖ := by sorry

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Main Install Discharge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Instantiate the polynomial once for all substitutions. The base case
uses the generated root family, and the recursive step prices only children
of strictly smaller size with their generated precisions. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8200
noncomputable section
namespace FourierSchur.MainInstall.Family
open Model QueryPhysical OriginalAlphabet Recursion EffectiveLibraryBits
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open PulseSlot.Variable.Physical.Digit.Unified (Supplied poolWith growthRate Range Receipt callsAt)
open SmallUniform (pvParameter psRoot)
open SchurSlice (W)
open MainTensor (Shears allowance compression binarySegment)
open Ticket (Paid Tariff stepSize Local purse)
open Recursive (Narrow)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {p : ℝ} {F : Shears (2+p)} {D : MainCount.Driver}
variable {m w d L b : ℕ} {P R G Q : Polynomial ℕ}

def tariffPoly (G Q : Polynomial ℕ) := purse G (SparseFees.fanPrice 1 10 growthRate) Q

theorem tariffPoly_lower (G Q : Polynomial ℕ) (L : ℕ) :
    2 ≤ (tariffPoly G Q).eval L ∧
    Ticket.factor (2*G.eval L) ((SparseFees.fanPrice 1 10 growthRate).eval L) (Q.eval L) ≤
      (tariffPoly G Q).eval L := by sorry

def Settled (F : Shears (2+p)) (D : MainCount.Driver)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (R G : Polynomial ℕ) (m w b L : ℕ) : Prop :=
  ∃ (s : Source) (V : ℕ → Σ n, Circuit n),
    Ticket.Installed s F D U (stepSize p m w b) R ∧ FastWidth s ∧ Fits s ∧
    Supplied (e:=s) 1 10 growthRate V G ∧
    ∀ {K j d : ℕ}, Range 1 10 growthRate L m d → 0 < K → K ≤ m → j ≤ d →
      K ≤ d*w → K ≤ 3*d^2 →
      let z := request L K d j
      let v := V z
      let l := callsAt 1 10 growthRate z
      Receipt (poolWith (engine:=s) 1 10 growthRate m d L) v 1 10 growthRate L K j d G ∧
      v.1 ≤ K*G.eval L ∧
      ∃ g ≤ K*G.eval L, ∃ ys, Paid s F D U (stepSize p m w b) 1 10 growthRate m d L v.2 g l ys ∧
        (v.2.length:ℝ) ≤ allowance p b m w ∧ ((dagger v.2).length:ℝ) ≤ allowance p b m w

theorem Standard.settle (h : Standard F D P R G) (hq : Tariff F D 1 10 growthRate Q)
    (hu : Narrow U P) (hp : 0 < p) (hm : 2 ≤ m) (hw : 1 ≤ w)
    (hb : (tariffPoly G Q).eval L ≤ b) (hc : Local p U m w b L) :
    Settled F D U R G m w b L := by sorry

theorem installed_level (hτ : Rank.omega < 2+p) :
    ∃ (F : Shears (2+p)) (D : MainCount.Driver) (P R G A : Polynomial ℕ),
      F.Compact D ∧ Narrow psRoot P ∧ Standard F D P R G ∧
      ∀ {m w b L : ℕ}, 2 ≤ m → 1 ≤ w → A.eval L ≤ b →
        binarySegment m w (compression p b) < m ∧
        (min (w^2) m ≤ compression p b → Settled F D psRoot R G m w b L) ∧
        ∀ {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)},
          Narrow U P → Local p U m w b L → Settled F D U R G m w b L := by sorry

end FourierSchur.MainInstall.Family

end
end

-- Main Install Levels
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One binary slot printer works simultaneously for all levels. On a
level its segment size and tariff are computed from the level stored
in the actual fan key, including on each occurrence in a mixed bill. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800
noncomputable section
namespace FourierSchur.MainInstall.Family
open Model QueryPhysical EffectiveLibraryBits OriginalAlphabet Recursion
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open PulseSlot.Variable.Physical.Digit.Unified (Supplied poolWith growthRate)
open SmallUniform (pvParameter psRoot polynomial_fast)
open SchurSlice (W)
open Fan.Request (level level_fast)
open MainTensor (Shears binarySegment compression compression_fast allowance)
open Ticket (Tariff Paid Local)
open Recursive (Narrow)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {p : ℝ} {F : Shears (2+p)} {D : MainCount.Driver}
variable {P R G Q : Polynomial ℕ} {m w : ℕ → ℕ}

def levels (p : ℝ) (m w : ℕ → ℕ) (A : Polynomial ℕ) (z : ℕ) :=
  binarySegment (m (OriginalAlphabet.Fan.Request.level z)) (w (OriginalAlphabet.Fan.Request.level z)) (compression p (A.eval (OriginalAlphabet.Fan.Request.level z)))

theorem levels_fast (p : ℝ) (hm : Fast m) (hw : Fast w) (A : Polynomial ℕ) :
    Fast (levels p m w A) := by sorry

def PrintedLevels (F : Shears (2+p)) (D : MainCount.Driver)
    (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (R G A : Polynomial ℕ) (m w : ℕ → ℕ) : Prop :=
  ∃ (s : Source) (V : ℕ → Σ n, Circuit n),
    Ticket.Installed s F D U (levels p m w A) R ∧ FastWidth s ∧ Fits s ∧
    Supplied (e:=s) 1 10 growthRate V G ∧
    ∀ {M d L g n : ℕ} {C : Circuit n} {l : List ℕ},
      Billed (Extended (poolWith (engine:=s) 1 10 growthRate M d L)) C g l →
      ∃ ys, Paid s F D U (levels p m w A) 1 10 growthRate M d L C g l ys ∧
      ∀ {calls : List ℕ}, 2 ≤ m L → 1 ≤ w L →
        (∀ i ∈ calls, 2 ≤ i) → 2*calls.sum ≤ m L →
        g ≤ m L*(2*G.eval L) → squares l ≤ m L*(2*G.eval L) →
        (∀ a ∈ l, (a:ℝ) ≤ radius (m L) (w L) * ((2*G.eval L:ℕ):ℝ)) →
        Local p U (m L) (w L) (A.eval L) L →
        let f := allowance p (A.eval L)
        let bill := RecursionNode.invoice f (calls.map (fun i => (i,min (w L) i)))
        (C.length:ℝ) + bill ≤ f (m L) (w L) ∧ ((dagger C).length:ℝ) + bill ≤ f (m L) (w L)

theorem Standard.levels (h : Standard F D P R G) (hq : Tariff F D 1 10 growthRate Q)
    (hu : Narrow U P) (hp : 0 < p) (hm : Fast m) (hw : Fast w) :
    PrintedLevels F D U R G (tariffPoly G Q) m w := by sorry

theorem all_levels (hτ : Rank.omega < 2+p) :
    ∃ (F : Shears (2+p)) (D : MainCount.Driver) (P R G A : Polynomial ℕ),
      F.Compact D ∧ Narrow psRoot P ∧
      ∀ {m w : ℕ → ℕ}, Fast m → Fast w →
        PrintedLevels F D psRoot R G A m w ∧
        ∀ {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)},
          Narrow U P → PrintedLevels F D U R G A m w := by sorry

end FourierSchur.MainInstall.Family

end
end

-- Exterior Flow Spin Axis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary segmentation for square swap requests. Every fan call
retains the ambient dimension and level of the parent slot. -/
set_option autoImplicit false
set_option maxHeartbeats 1980000
set_option maxRecDepth 7500
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Orbit
open Model (Circuit)
open MainInstall (Source)
open MainInstall.Ticket (Local Paid all_active index_digits rescale rescale_eval)
open MainInstall.Recursive (Narrow Rate)
open MainTensor (Shears binarySegment compression allowance compression_fast ratePower)
open PulseSlot.Variable.Physical.Query.Wire (fan fanAccuracy fan_dim)
open PulseSlot.Variable.Physical.Digit.Unified (growthRate)
open OriginalAlphabet.Fan.Request (dim level level_fast input_fast)
open PulseSlot.Variable.Physical.Vacua.Print (registerRule)
open SmallUniform (pvParameter polynomial_fast npow)
open SchurSlice (W)
open EffectiveLibraryBits (Fast)
open Recursion (radius weight)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
  {p : ℝ} {s : Source} {D : MainCount.Driver} {F : Shears (2+p)}
  {n b L g : ℕ} {C : Circuit n} {ys l : List ℕ}
  {A Q : Polynomial ℕ}

def stride (p : ℝ) (A : Polynomial ℕ) (z : ℕ) :=
  binarySegment ((OriginalAlphabet.Fan.Request.dim z)^2) (OriginalAlphabet.Fan.Request.dim z) (compression p (A.eval (OriginalAlphabet.Fan.Request.level z)))

theorem stride_fast (p : ℝ) (A : Polynomial ℕ) : Fast (stride p A) := by sorry

attribute [local irreducible] Nat.unpair Nat.sqrt OriginalAlphabet.Fan.Request.dim OriginalAlphabet.Fan.Request.level fan
theorem stride_eq (h : Paid s F D U (stride p A) 1 10 growthRate (b^2) b L C g l ys) :
    ∀ y ∈ ys, stride p A (fan y) = binarySegment (b^2) b (compression p (A.eval L)) := by sorry

def room := registerRule (fanAccuracy 1 10) growthRate + Polynomial.X

def reserve (Q : Polynomial ℕ) := (rescale Q).comp room

theorem local_price (h : Rate p U Q) (hp : 0 < p)
    (hb : 2 ≤ b) (hl : Nat.clog 2 b ≤ L)
    (ha : 2 ≤ A.eval L) (hq : (reserve Q).eval L ≤ A.eval L) :
    Local p U (b^2) b (A.eval L) L := by sorry

theorem square_weight (hb : 2 ≤ b) :
    weight p (b^2) b = (b:ℝ)^(2+p) := by sorry

theorem square_radius (b : ℕ) : radius (b^2) b = b := by sorry

end FourierSchur.ExteriorFlow.Exchange.Orbit

end
end

-- Main Install Seed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A concrete base interval can contain many real Fourier calls. Its
tariff uses the length of the generated list and the registered precision,
independently of any recursive family hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7800
noncomputable section
namespace FourierSchur.MainInstall.Family
open Model OriginalAlphabet SmallUniform
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open PulseSlot.Variable.Physical.Digit.Unified (growthRate)
open Query.Wire (fanAccuracy)
open Vacua.Print (registerRule)
open MainTensor (Shears compression binarySegment)
open Ticket (Local Tariff)
open Recursive (Narrow)
variable {p : ℝ} {m w b L : ℕ}

def degree := registerRule (fanAccuracy 1 10) growthRate

theorem root_pay (hp : 0 < p) :
    ∃ A : Polynomial ℕ, ∀ {m w b L : ℕ}, A.eval L ≤ b →
      binarySegment m w (compression p b) ≤ min b (2^(2*degree.eval L)) →
      Local p psRoot m w b L := by sorry

theorem installed_seed (hτ : Rank.omega < 2+p) :
    ∃ (F : Shears (2+p)) (D : MainCount.Driver) (P R G A : Polynomial ℕ),
      F.Compact D ∧ Narrow psRoot P ∧ Standard F D P R G ∧
      ∀ {m w b L : ℕ}, 2 ≤ m → 1 ≤ w → A.eval L ≤ b →
        binarySegment m w (compression p b) ≤ min b (2^(2*degree.eval L)) →
        Settled F D psRoot R G m w b L := by sorry

end FourierSchur.MainInstall.Family

end
end

-- Exterior Flow Orbit Children
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reprice the physical descendants of one square request at their
actual precision keys. The factor thirty covers the controlled occurrences. -/
set_option autoImplicit false
set_option maxHeartbeats 1720000
set_option maxRecDepth 7350
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Boost
open Model (Circuit)
open MainInstall (Source)
open MainInstall.Ticket (Paid all_active index_digits rescale_eval dense childFee
  child_small hops invoice_bound loaded loaded_weight loaded_rank)
open MainInstall.Recursive (Rate)
open MainTensor (Shears)
open PulseSlot.Variable.Physical.Query.Wire (fan fan_dim)
open PulseSlot.Variable.Physical.Digit.Unified (growthRate)
open SmallUniform (pvParameter)
open SchurSlice (W)
open QueryPhysical (squares)
open Recursion (weight radius)
open RecursionNode (invoice invoice_flat tensorCalls)
open Orbit (reserve room)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
  {u p r : ℝ} {s : Source} {D : MainCount.Driver} {F : Shears (2+u)}
  {n b k L g : ℕ} {C : Circuit n} {ys l : List ℕ} {Q : Polynomial ℕ}
  (h : Paid s F D U (widthAt k) 1 10 growthRate (b^2) b L C g l ys)
include h

theorem segment_eq (hb : 1 ≤ b) :
    ∀ y ∈ ys, dense y → max 1 (widthAt k (fan y)) = size k b := by sorry

theorem child_rate (hu : Rate p U Q) (hb : 1 ≤ b) (hl : Nat.clog 2 b ≤ L) :
    ∀ x ∈ ys.flatMap (hops (widthAt k) 1 10 growthRate),
      ((U x).length:ℝ) ≤ childRate p ((reserve Q).eval L) x.1 x.2.1 := by sorry

theorem descendants (hu : Rate p U Q) (hb : 1 ≤ b) (hl : Nat.clog 2 b ≤ L)
    (hp : 0 ≤ p) (hs : (1-loss k/2)*p ≤ r) :
    30*(childFee U (ys.flatMap (hops (widthAt k) 1 10 growthRate)):ℝ) ≤
      (squares (loaded ys):ℝ) * ((b:ℝ)^r *
        (4*(2:ℝ)^⌈p/2⌉₊ * (((reserve Q).eval L:ℕ):ℝ))) := by sorry

theorem loaded_total : squares (loaded ys) ≤ 30*squares l := by sorry

theorem loaded_body {G : ℕ} (hb : 1 ≤ b) (hg : 1 ≤ G) (hu : 0 < u)
    (hc : ∀ a ∈ l, (a:ℝ) ≤ b*G) (hs : u+loss k ≤ r) :
    ((loaded ys).map (RecursionNode.residueCost u (size k b))).sum ≤
      (squares (loaded ys):ℝ) * ((b:ℝ)^r * ((2*(G:ℝ)^2+1)*(G:ℝ)^⌈u⌉₊)) := by sorry

end FourierSchur.ExteriorFlow.Exchange.Boost

end
end

-- Exterior Flow Orbit Meter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Certify all square instances with a single binary printer. Charging
uses the very fan keys that occur in the machine's expanded gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 2160000
set_option maxRecDepth 8200
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1600
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Orbit
open Model (Circuit dagger)
open MainInstall (Source)
open MainInstall.Ticket (Local Paid Installed charge)
open MainInstall.Recursive (Narrow Rate)
open MainInstall.Family (Standard tariffPoly tariffPoly_lower)
open MainTensor (Shears allowance)
open PulseSlot.Variable.Physical.Digit (request)
open PulseSlot.Variable.Physical.Digit.Unified (poolWith Supplied Range Receipt callsAt growthRate)
open SmallUniform (pvParameter)
open SchurSlice (W)
open Recursion (radius)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
  {p : ℝ} {s : Source} {D : MainCount.Driver} {F : Shears (2+p)}
  {b L : ℕ} {V : ℕ → Σ n, Circuit n}
  {A P Q R G : Polynomial ℕ}

theorem meter (hp : 0 < p) (hi : Installed s F D U (stride p A) R)
    (hv : Supplied (e:=s) 1 10 growthRate V G)
    (ht : MainInstall.Ticket.Tariff F D 1 10 growthRate Q)
    (hb : 2 ≤ b) (hl : Range 1 10 growthRate L (b^2) b)
    (ha : (tariffPoly G Q).eval L ≤ A.eval L) :
    let v := V (request L (b^2) b b)
    let l := callsAt 1 10 growthRate (request L (b^2) b b)
    Receipt (poolWith (engine:=s) 1 10 growthRate (b^2) b L) v 1 10 growthRate L (b^2) b b G ∧
      ∃ g ≤ b^2*G.eval L, ∃ ys, Paid s F D U (stride p A) 1 10 growthRate (b^2) b L v.2 g l ys ∧
      (Local p U (b^2) b (A.eval L) L →
        (v.2.length:ℝ) ≤ allowance p (A.eval L) (b^2) b ∧
        ((dagger v.2).length:ℝ) ≤ allowance p (A.eval L) (b^2) b) := by sorry

theorem package (hτ : Rank.omega < 2+p) (hu : Narrow U P) (Q₀ : Polynomial ℕ) :
    ∃ (s : Source) (V : ℕ → Σ n, Circuit n) (G A : Polynomial ℕ),
      Supplied (e:=s) 1 10 growthRate V G ∧
      ∀ b L : ℕ, 2 ≤ b → Range 1 10 growthRate L (b^2) b →
      let v := V (request L (b^2) b b)
      2 ≤ A.eval L ∧ (reserve Q₀).eval L ≤ A.eval L ∧
        (Local p U (b^2) b (A.eval L) L →
          (v.2.length:ℝ) ≤ allowance p (A.eval L) (b^2) b ∧
          ((dagger v.2).length:ℝ) ≤ allowance p (A.eval L) (b^2) b) := by sorry

end FourierSchur.ExteriorFlow.Exchange.Orbit

end
end

-- Exterior Flow Orbit Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Retain the real input while changing just the classical request
for the physical square-position printer. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 8100
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1550
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Orbit
open Model (Circuit)
open MainInstall (Source)
open MainTensor (allowance ratePower)
open PulseSlot.Variable.Physical.Digit (request floorLevel)
open PulseSlot.Variable.Physical.Digit.Unified (scale scale_level scale_exponent bitsAt
  linear_time Supplied growthRate precise real_reference)
open ExteriorJoin (SwapAction)
open ExteriorMask (device device_range clock_slope real_swap exponent_mono relax)
variable {s : Source} {V : ℕ → Σ n, Circuit n} {G A : Polynomial ℕ}
    {b t : ℕ} {p : ℝ}

def start := max 32 (max (floorLevel 1 10 growthRate)
  (QueryPulseThreshold.threshold (1+4+6) 1 10))
def width := bitsAt 1 10 (scale 4) * start
def level (t : ℕ) := scale 4 * (start*(2*t))

theorem start_min : 32 ≤ start := by sorry

theorem start_pos : 1 ≤ start := by sorry

theorem start_floor : floorLevel 1 10 growthRate ≤ start := by sorry

theorem width_min : 32 ≤ width := by sorry

theorem short_clock (he : (b:ℝ) ≤ Real.exp t) :
    (b:ℝ) ≤ Real.exp (2*((2*t:ℕ):ℝ)) := by sorry

theorem level_digits (he : (b:ℝ) ≤ Real.exp t) : Nat.clog 2 b ≤ level t := by sorry

theorem square_run (hv : Supplied (e:=s) 1 10 growthRate V G)
    (hb : 1 ≤ b) (ht : 1 ≤ t) (he : (b:ℝ) ≤ Real.exp t) :
    SwapAction (ExteriorMask.device V start b (2*t)).2 (width*(2*t)) (b^2) b
      (Real.exp (-((2*t:ℕ):ℝ))) := by sorry

def price (p : ℝ) (A : Polynomial ℕ) :=
  16 * (A.comp (Polynomial.C (scale 4*start*2) * Polynomial.X))^ratePower p

theorem allowance_eq (hb : 2 ≤ b) :
    allowance p (A.eval (level t)) (b^2) b =
      (b:ℝ)^(2+p) * (((price p A).eval t:ℕ):ℝ) := by sorry

end FourierSchur.ExteriorFlow.Exchange.Orbit

end
end

-- Exterior Flow Orbit Envelope
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The incoming elementary charge, sparse calls, tensor arithmetic,
and Fourier calls all use one common polynomial envelope. -/
set_option autoImplicit false
set_option maxHeartbeats 2530000
set_option maxRecDepth 7950
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Boost
open Model (Circuit)
open MainInstall (Source)
open MainInstall.Ticket (Paid all_active Tariff childFee ordinary_sum loaded)
open MainInstall.Recursive (Rate)
open MainTensor (Shears)
open PulseSlot.Variable.Physical.Digit.Unified (growthRate)
open OriginalAlphabet.SparseFees (fanPrice)
open SmallUniform (pvParameter)
open SchurSlice (W)
open QueryPhysical (squares)
open Orbit (reserve)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
  {u p r : ℝ} {s : Source} {D : MainCount.Driver} {F : Shears (2+u)}
  {n b k L g : ℕ} {C : Circuit n} {ys l : List ℕ} {G Q T : Polynomial ℕ}

def surcharge := fanPrice 1 10 growthRate

def assembled (G S T R : Polynomial ℕ) (i j : ℕ) : Polynomial ℕ :=
  G + (G*S + 30*G*((2*(G+1)^2+1)*(G+1)^i)*T) + 30*G*(4*2^j*R)

def envelope (u p : ℝ) (G T Q : Polynomial ℕ) :=
  assembled G surcharge T (reserve Q) ⌈u⌉₊ ⌈p/2⌉₊

theorem aggregate {m h s w X Y Z W V : ℝ} (hb : 1 ≤ b) (hr : 0 ≤ r)
    (hh : h ≤ (b:ℝ)^2*X) (hs : s ≤ (b:ℝ)^2*X) (hw : w ≤ 30*s)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) (hW : 0 ≤ W) (hV : 0 ≤ V)
    (cost : m ≤ h+(s*Y+w*((b:ℝ)^r*Z)*W)+w*((b:ℝ)^r*V)) :
    m ≤ (b:ℝ)^(2+r)*(X+(X*Y+30*X*Z*W)+30*X*V) := by sorry

theorem poly_eval (G S T R : Polynomial ℕ) (i j L : ℕ) :
    (((assembled G S T R i j).eval L : ℕ):ℝ) =
    (G.eval L:ℕ)+(((G.eval L:ℕ):ℝ)*(S.eval L:ℕ)+
    30*(G.eval L:ℕ)*((2*(((G.eval L:ℕ).succ):ℝ)^2+1)*(((G.eval L:ℕ).succ):ℝ)^i)*(T.eval L:ℕ))+
    30*(G.eval L:ℕ)*(4*(2:ℝ)^j*(R.eval L:ℕ)) := by sorry

theorem estimate (G S T R : Polynomial ℕ) (i j L : ℕ) (m l : ℝ)
    (h : m ≤ l*((G.eval L:ℕ)+(((G.eval L:ℕ):ℝ)*(S.eval L:ℕ)+
    30*(G.eval L:ℕ)*((2*(((G.eval L:ℕ).succ):ℝ)^2+1)*(((G.eval L:ℕ).succ):ℝ)^i)*(T.eval L:ℕ))+
    30*(G.eval L:ℕ)*(4*(2:ℝ)^j*(R.eval L:ℕ)))) : m ≤ l*(((assembled G S T R i j).eval L : ℕ):ℝ) := by sorry

attribute [local irreducible] widthAt MainInstall.Ticket.loaded
theorem priced (h : Paid s F D U (widthAt k) 1 10 growthRate (b^2) b L C g l ys)
    (ht : Tariff F D 1 10 growthRate T) (hU : Rate p U Q)
    (hb : 1 ≤ b) (hl : Nat.clog 2 b ≤ L) (hu : 0 < u) (hp : 0 ≤ p)
    (hr : u+loss k ≤ r) (hr' : (1-loss k/2)*p ≤ r)
    (hg : g ≤ b^2*G.eval L) (hs : squares l ≤ b^2*G.eval L)
    (hc : ∀ a ∈ l, (a:ℝ) ≤ b*((G.eval L+1:ℕ):ℝ)) :
    (C.length:ℝ) ≤ (b:ℝ)^(2+r)*(((envelope u p G T Q).eval L:ℕ):ℝ) := by sorry

end FourierSchur.ExteriorFlow.Exchange.Boost

end
end

-- Exterior Flow Orbit Capacity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A polynomial tape bound on every positive key. An out-of-range
key is sent to the one-letter case if its binary length is too large. -/
set_option autoImplicit false
set_option maxHeartbeats 1720000
set_option maxRecDepth 7950
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Boost
open Model (Circuit)
open MainInstall (Source)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open PulseSlot.Variable.Physical.Digit.Unified (Supplied Generated growthRate scale)
open ExteriorMask (device device_print device_range)
open Orbit (level start width start_min start_floor short_clock level_digits)
open Pad (issue issue_print space)
open SmallUniform (index_fast)
open OriginalAlphabet.GridPrinter (fmul)
open EffectiveLibraryBits EffectiveLibraryTime Computability
open EffectiveLibraryBinary (nat_le)
variable {s : Source} {V : ℕ → Σ n, Circuit n} {G A : Polynomial ℕ} {a b t : ℕ}

def safe (b t : ℕ) := if Nat.clog 2 b ≤ 2*t then b else 1

theorem safe_fast : Fast (fun z => safe (Nat.unpair z).1 (Nat.unpair z).2) := by sorry

theorem safe_ok (he : (b:ℝ) ≤ Real.exp t) : safe b t = b := by sorry

theorem safe_range (hb : 1 ≤ b) (t : ℕ) :
    1 ≤ safe b t ∧ safe b t ≤ b ∧ Nat.clog 2 (safe b t) ≤ 2*t ∧
    (safe b t:ℝ) ≤ Real.exp (2*((2*t:ℕ):ℝ)) := by sorry

def actual (V : ℕ → Σ n, Circuit n) (z : ℕ) :=
  let t := (Nat.unpair z).2
  issue (ExteriorMask.device V Orbit.start) width (safe (Nat.unpair z).1 t) t (32*t)

theorem actual_print (hv : Generated V) : Generated (actual V) := by sorry

theorem actual_pos (V : ℕ → Σ n, Circuit n) (z : ℕ) : 1 ≤ (actual V z).1 := by sorry

def lift (P : Polynomial ℕ) := P.comp (Polynomial.C (scale 4*Orbit.start*2)*Polynomial.X)

theorem lift_eval (P : Polynomial ℕ) (t : ℕ) : (lift P).eval t = P.eval (Orbit.level t) := by sorry

def tape (G : Polynomial ℕ) := Polynomial.C (80+4*width)*Polynomial.X + lift G

theorem extra (ha : 1 ≤ a) (ht : 1 ≤ t) (hc : Nat.clog 2 a ≤ 2*t) :
    nativeWidth (32*t) (a^2) a + (2*(width*(2*t))+4) ≤ a^2*((80+4*width)*t) := by sorry

theorem actual_space (hv : Supplied (e:=s) 1 10 growthRate V G)
    (hb : 1 ≤ b) (ht : 1 ≤ t) :
    (actual V (Nat.pair b t)).1 ≤ b^2 * (tape G).eval t := by sorry

end FourierSchur.ExteriorFlow.Exchange.Boost

end
end

-- Exterior Flow Orbit Issued
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lifting physical square costs to a reciprocal-accuracy printer.
The child occurrences used to verify the length bound are strictly smaller
than the current square capacity. -/
set_option autoImplicit false
set_option maxHeartbeats 241000
set_option maxRecDepth 8100
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Orbit
open Model (Circuit)
open MainInstall.Ticket (Local)
open MainInstall.Recursive (Narrow Rate)
open MainTensor (binarySegment compression)
open PulseSlot.Variable.Physical.Digit.Unified (Generated)
open SmallUniform (pvParameter)
open SchurSlice (W)
open ExteriorMask (device device_print device_range)
open ExteriorJoin (SwapAction)
open MainSwap (Hypothesis precision)
open Pad (issue issue_length issue_action exponent writer writer_print)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
  {p τ : ℝ} {P Q : Polynomial ℕ}

theorem issued (hτ : Rank.omega < 2+p) (hu : Narrow U P) (Q : Polynomial ℕ) :
    ∃ (V : ℕ → Σ n, Circuit n) (A : Polynomial ℕ),
      Generated V ∧
      ∀ b t : ℕ, 2 ≤ b → 1 ≤ t → (b:ℝ) ≤ Real.exp t →
        let Y := ExteriorMask.device V start b (2*t)
        let g := A.eval (level t)
        2 ≤ g ∧ (reserve Q).eval (level t) ≤ g ∧
        binarySegment (b^2) b (compression p g) < b^2 ∧
        SwapAction Y.2 (width*(2*t)) (b^2) b (Real.exp (-((2*t:ℕ):ℝ))) ∧
        (Local p U (b^2) b g (level t) →
          (Y.2.length:ℝ) ≤ (b:ℝ)^(2+p) * (((price p A).eval t:ℕ):ℝ)) := by sorry

theorem writer_pair (V : ℕ → ℕ → Σ n, Circuit n) (c b q : ℕ) :
    writer V c (Nat.pair b q) = issue V c b (exponent b q) (precision b q) := by sorry

attribute [local irreducible] Pad.issue ExteriorMask.device ExteriorJoin.SwapAction
theorem recursive (hτ : Rank.omega < 2+p) (hu : Narrow U P) (Q : Polynomial ℕ) :
    ∃ (D : ℕ → Σ n, Circuit n) (A : Polynomial ℕ) (C : ℝ) (d : ℕ),
      Generated D ∧ 0 < C ∧
      ∀ b q : ℕ, 2 ≤ b → 3 ≤ q →
        let Y := D (Nat.pair b q)
        let L := level (exponent b q)
        let g := A.eval L
        2 ≤ g ∧ (reserve Q).eval L ≤ g ∧
        binarySegment (b^2) b (compression p g) < b^2 ∧
        SwapAction Y.2 (precision b q) (b^2) b (1/(q:ℝ)) ∧
        (Local p U (b^2) b g L →
          (Y.2.length:ℝ) ≤ (b:ℝ)^(2+p) * (C * Real.log ((b:ℝ)*q)^d)) := by sorry

theorem transfer (hτ : Rank.omega < 2+p) (hu : Narrow U P) (hcost : Rate p U Q) :
    Hypothesis (2+p) := by sorry

theorem from_fourier (hτ : Rank.omega < τ) (hu : Narrow U P) (hcost : Rate (τ-2) U Q) :
    Hypothesis τ := by sorry

end FourierSchur.ExteriorFlow.Exchange.Orbit

end
end

-- Exterior Flow Orbit Improve
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One finite improvement. Both space and time concern the same
uniform circuit, including padding, sign extension, and reversal. -/
set_option autoImplicit false
set_option maxHeartbeats 2510000
set_option maxRecDepth 8750
set_option synthInstance.maxHeartbeats 305000
set_option synthInstance.maxSize 1750
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange
open Model (Circuit)
open MainInstall (Source)
open MainInstall.Recursive (Narrow Rate)
open MainInstall.Ticket (Tariff Installed charge)
open MainTensor (Shears)
open PulseSlot.Variable.Physical.Digit (request)
open PulseSlot.Variable.Physical.Digit.Unified (Supplied growthRate Range)
open ExteriorMask (device device_range)
open MainPhysical.Improve (step)
open SmallUniform (pvParameter)
open SchurSlice (W)
open Orbit (level start start_min start_floor short_clock level_digits width width_min
  square_radius square_run)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
  {p u r : ℝ} {s : Source} {D : MainCount.Driver} {F : Shears (2+u)}
  {P Q R G T : Polynomial ℕ} {k a b L : ℕ} {V : ℕ → Σ n, Circuit n}

namespace Boost

theorem length (hi : Installed s F D U (widthAt k) R)
    (hv : Supplied (e:=s) 1 10 growthRate V G)
    (ht : Tariff F D 1 10 growthRate T) (hU : Rate p U Q)
    (hb : 1 ≤ b) (hL : Range 1 10 growthRate L (b^2) b)
    (hl : Nat.clog 2 b ≤ L) (hu : 0 < u) (hp : 0 ≤ p) :
    ((V (request L (b^2) b b)).2.length:ℝ) ≤
      (b:ℝ)^(2+MainPhysical.Improve.step u k p) * (((envelope u p G T Q).eval L:ℕ):ℝ) := by sorry

theorem actual_pair (V : ℕ → Σ n, Circuit n) (b t : ℕ) (h : (b:ℝ) ≤ Real.exp t) :
    actual V (Nat.pair b t) =
      Pad.issue (ExteriorMask.device V Orbit.start) Orbit.width b t (32*t) := by sorry

attribute [local irreducible] Pad.issue ExteriorMask.device ExteriorJoin.SwapAction
theorem make (hr : 0 ≤ r) (hv : Supplied (e:=s) 1 10 growthRate V G)
    (h : ∀ b L : ℕ, 1 ≤ b → Range 1 10 growthRate L (b^2) b → Nat.clog 2 b ≤ L →
      ((V (request L (b^2) b b)).2.length:ℝ) ≤ (b:ℝ)^r * ((P.eval L:ℕ):ℝ)) :
    Book r := by sorry

end Boost

theorem improve (hτ : Rank.omega < 2+u) (k : ℕ) (hp : 0 ≤ p)
    (hU : Narrow U P) (hr : Rate p U Q) :
    Book (2+MainPhysical.Improve.step u k p) := by sorry

end FourierSchur.ExteriorFlow.Exchange

end
end
