import Reference.ExteriorPowers.ExteriorFlowDockCode
import Reference.ExteriorPowers.ExteriorFlowDockActive
import Reference.ExteriorPowers.ExteriorFlowFixed
import Reference.SparsePulses.SampleFull
import Reference.PulseCircuits.PortIntro
import Reference.CollectiveSwaps.Outer
import Reference.Hecke.BasisChange
import Reference.CollectiveSwaps.WideOutput

-- Main Swap Dense Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The full operator error on the space of masks and inactive letters. -/
set_option autoImplicit false
set_option maxHeartbeats 272000
set_option maxRecDepth 9800
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 2300
noncomputable section
namespace FourierSchur.MainSwap.Dense
open Model Model.Generation PulseGrid
open SmallEraseTM (parameters)
open PulseSlot.Variable PulseSlot.Variable.Physical
open Query.Wire (sites high low height ambient cutoff budget supplyBits fanAccuracy)
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet (bill designCoefficient)
open ExteriorFlow
open ExteriorFlow.Program.Machine (groups rank domain compile Accurate Ledger Oracle generated_oracle)
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open scoped Classical

variable {A a : ℝ} {r z e : ℕ} {b : Bool}
    {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

open OriginalAlphabet.ActiveKeys (Stamp)
open OriginalAlphabet.Retained (weight weight_bound)
open Query.Wire (ambient_fits cutoff_fits sites_pos)
open PulseCompact (defect)
attribute [local instance 9000] HaarLoops.space_complete

attribute [local irreducible] All.L All.d
theorem Window.steps_ok {Q : Table A r a b} (h : Window D e Q z) (hz : Zone A r a z)
    (t u : ℕ) (v : Sectors (high z) (Query.Wire.low z) (sites z)) (hv : permitted v) :
    Packet.Steps (Dock.split_bits (X z) (sites z)) (domain (X z) (sites z)) hz.large b
      (Stamp.entry v) (Stamp.exitWord v)
      (All.angle (index A r z t) (order A r a b z u))
      (Real.exp (-(fanAccuracy A r+1+1)*height z)) (code D Q z t u) := by sorry

theorem Window.defect_at {Q : Table A r a b} (h : Window D e Q z) (hz : Zone A r a z)
    (t : Fin (supplyBits A r z+2)) (u : ℕ)
    (hu : u < Rows.outer (height z) (fanAccuracy A r) a b)
    (x : inputs (high z) (Query.Wire.low z) (sites z)) (hx : ‖x‖ = 1) :
    let y := OriginalAlphabet.Retained.weight _ t*((2^high z*2^Query.Wire.low z:ℕ):ℝ)/ambient z
    let s := Rows.turn (height z) (fanAccuracy A r) a b y u
    ‖defect (body D hz.nonneg Q z t.val u) (fit N A r a b z) (state x)
      (state (evolveAt b s x))‖ ≤ Real.exp (-(fanAccuracy A r+1+1)*height z) := by sorry

theorem Window.correct {Q : Table A r a b} (h : Window D e Q z) (hz : Zone A r a z)
    (t : Fin (supplyBits A r z+2))
    (hc : Restrict.Fits (high z) (Query.Wire.low z) (sites z) (cutoff z) (ambient z))
    (v : Restrict.Raw (high z) (Query.Wire.low z) (sites z) (cutoff z) (ambient z)) :
    let E := packet (cutoff_fits z) (ambient_fits z) hc
    ‖defect (channel D hz.nonneg Q z t.val) (Nat.le_add_right _ (work N A r a b z))
        (E v) (E (Restrict.act b (OriginalAlphabet.Retained.weight _ t) v))‖ ≤ ‖v‖*Real.exp (-(fanAccuracy A r)*height z) := by sorry

def channels (D : ∀ z, Circuit (N z)) (ha : 0 ≤ a) (Q : ∀ b, Table A r a b) :
    Native.Rows (work N A r a) := fun b => channel D ha (Q b)

theorem works {E : Bool → ℕ} {Q : ∀ b, Table A r a b}
    (h : ∀ b, Window D (E b) (Q b) z) (hz : Zone A r a z) :
    Native.Works A r z (channels D hz.nonneg Q) := by sorry

end FourierSchur.MainSwap.Dense

end
end

-- Main Swap Dense Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common alphabet per request, even after all signed rows and their inverses. -/
set_option autoImplicit false
set_option maxHeartbeats 540100
set_option maxRecDepth 9800
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 2300
noncomputable section
namespace FourierSchur.MainSwap.Dense
open Model Model.Generation PulseGrid
open SmallEraseTM (parameters)
open PulseSlot.Variable PulseSlot.Variable.Physical
open Query.Wire (sites high low height ambient cutoff budget supplyBits fanAccuracy)
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet (bill designCoefficient)
open ExteriorFlow
open ExteriorFlow.Program.Machine (groups rank domain compile Accurate Ledger Oracle generated_oracle)
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open scoped Classical

variable {A a : ℝ} {r z e : ℕ} {b : Bool}
    {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

open ExteriorFlow.Program.Machine (alphabet precision)
open HaarFinalParam (degree)
open Native (Account)
variable {t T R : ℕ}

def cap (z t b : ℕ) :=
  b = ExteriorFlow.Program.Machine.alphabet (X z) (sites z) ∧ (b:ℝ) ≤
    max 1 ((sites z:ℝ)/ambient z)*((height z)^t:ℕ)

def charge (a : ℝ) (e : ℕ) := max (max e 16+1) ((Packet.seedFee a).natDegree+1)+1
def fee (A : ℝ) (r : ℕ) (a : ℝ) (e : ℕ) := bill (fanAccuracy A r) a+charge a e+12

theorem Zone.seed_fee (hz : Zone A r a z) :
    (Packet.seedFee a).eval (height z) ≤ (height z)^((Packet.seedFee a).natDegree+1) := by sorry

theorem add_rates {x y L K m n : ℕ} (hL : 2 ≤ L) (hx : x ≤ L^m) (hy : y ≤ L^n) :
    K*x+K*y ≤ K*L^(max m n+1) := by sorry

theorem Window.body_bill {Q : Table A r a b} (h : Window D e Q z) (hz : Zone A r a z)
    (ht : ExteriorFlow.Program.Machine.precision (target A r) a (X z) ≤ T) (he : degree countPower+1 ≤ t)
    (i u : ℕ) : Account D T R (cap z t) (sites z*height z^charge a e)
      (body D hz.nonneg Q z i u) := by sorry

theorem Window.channel_bill {Q : Table A r a b} (h : Window D e Q z) (hz : Zone A r a z)
    (ht : ExteriorFlow.Program.Machine.precision (target A r) a (X z) ≤ T) (he : degree countPower+1 ≤ t)
    (i : ℕ) : Account D T R (cap z t) (sites z*height z^fee A r a e)
      (channel D hz.nonneg Q z i) := by sorry

def envelope (A : ℝ) (r : ℕ) (a : ℝ) (E : Bool → ℕ) :=
  max (fee A r a (E true)) (fee A r a (E false))

theorem paid {E : Bool → ℕ} {Q : ∀ b, Table A r a b} (hA : 0 ≤ A)
    (h : ∀ b, Window D (E b) (Q b) z) (hz : Zone A r a z)
    (ht : ExteriorFlow.Program.Machine.precision (target A r) a (X z) ≤ T) (he : degree countPower+1 ≤ t) :
    let c := Native.emit hA r (work N A r a) (channels D hz.nonneg Q) z
    Query.Wire.nativeWorks c (Query.Wire.precision A r z) (sites z) (cutoff z) (ambient z)
        (Real.exp (-(budget A r)*height z)) ∧
      Native.Receipt D T R (cap z t) (sites z*height z^(envelope A r a E+8)) c := by sorry

end FourierSchur.MainSwap.Dense

end
end

-- Main Swap Dense Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform binary generation from the problem key down to each physical gate. -/
set_option autoImplicit false
set_option maxHeartbeats 223000
set_option maxRecDepth 9800
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 2300
noncomputable section
namespace FourierSchur.MainSwap.Dense
open Model Model.Generation PulseGrid
open SmallEraseTM (parameters)
open PulseSlot.Variable PulseSlot.Variable.Physical
open Query.Wire (sites high low height ambient cutoff budget supplyBits fanAccuracy)
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet (bill designCoefficient)
open ExteriorFlow
open ExteriorFlow.Program.Machine (groups rank domain compile Accurate Ledger Oracle generated_oracle)
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open scoped Classical

variable {A a : ℝ} {r z e : ℕ} {b : Bool}
    {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd)
open SmallUniform (indexed)
open Query.Wire (sites_fast high_fast low_fast height_fast ambient_fast cutoff_fast
  supplyBits_fast sites_pos)
open ExteriorFlow.Program.Machine (outer_fast)

attribute [local irreducible] All.L All.d
theorem field_fast : Fast (fun z => 2^Query.Wire.high z*2^Query.Wire.low z) := by sorry

theorem plan {Y : ℕ → ℕ} (hy : Fast Y) :
    Rows.Plan (fun z => sites (Y z)) (fun z => Query.Wire.high (Y z)) (fun z => Query.Wire.low (Y z))
      (fun z => cutoff (Y z)) := by sorry

theorem room_fast (A : ℝ) (r : ℕ) (a : ℝ) (b : Bool) (hn : Fast N) :
    Fast (room N A r a b) := by sorry

theorem passes_fast (a : ℝ) : Fast (passes a) := by sorry

theorem work_fast (A : ℝ) (r : ℕ) (a : ℝ) (b : Bool) (hn : Fast N) :
    Fast (work N A r a b) := by sorry

theorem body_uniform {Q : Table A r a b} (ha : 0 ≤ a) (hq : Uniform parameters _ Q)
    (hn : Fast N) (hd : Uniform parameters _ D)
    {Y T V : ℕ → ℕ} (hy : Fast Y) (ht : Fast T) (hv : Fast V) :
    Uniform parameters (fun z => work N A r a b (Y z))
      (fun z => body D ha Q (Y z) (T z) (V z)) := by sorry

theorem channel_uniform {Q : Table A r a b} (ha : 0 ≤ a) (hq : Uniform parameters _ Q)
    (hn : Fast N) (hd : Uniform parameters _ D) :
    Uniform parameters _ (indexed (channel D ha Q)) := by sorry

def output (D : ∀ z, Circuit (N z)) (hA : 0 ≤ A) (ha : 0 ≤ a) (Q : ∀ b, Table A r a b)
    (z : ℕ) : Σ n, Circuit n :=
  ⟨_,Native.emit hA r (work N A r a) (channels D ha Q) z⟩

theorem output_generated {Q : ∀ b, Table A r a b} (hA : 0 ≤ A) (ha : 0 ≤ a)
    (hq : ∀ b, Uniform parameters _ (Q b)) (hn : Fast N) (hd : Uniform parameters _ D) :
    Digit.Unified.Generated (output D hA ha Q) := by sorry

end FourierSchur.MainSwap.Dense

end
end

-- Main Swap Dense Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One binary family, uniform in request, dimension and precision. -/
set_option autoImplicit false
set_option maxHeartbeats 117000
set_option maxRecDepth 9800
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 2300
noncomputable section
namespace FourierSchur.MainSwap.Dense
open Model Model.Generation PulseGrid
open SmallEraseTM (parameters)
open PulseSlot.Variable PulseSlot.Variable.Physical
open Query.Wire (sites high low height ambient cutoff budget supplyBits fanAccuracy)
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet (bill designCoefficient)
open ExteriorFlow
open ExteriorFlow.Program.Machine (groups rank domain compile Accurate Ledger Oracle generated_oracle)
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open scoped Classical

variable {A a : ℝ} {r z e : ℕ} {b : Bool}
    {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

open EffectiveLibraryBits QueryPhysical
open OriginalAlphabet.PulseAddress (accuracy accuracy_large)
open ExteriorFlow.Program.Machine (precision)
open HaarFinalParam (degree)

def threshold (A : ℝ) (r : ℕ) (a : ℝ) :=
  evolutionThreshold a (accuracy (target A r) a) +
    ExteriorJoin.factor (target A r) a + (designCoefficient a+1) +
      (2*bill (fanAccuracy A r) a)^2 + PulseSlot.allSizes (budget A r) 1 + (Packet.seedFee a).eval 1

theorem target_pos (hA : 0 ≤ A) (r : ℕ) : 0 < target A r := by sorry

theorem zone (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hL : threshold A r a ≤ height z) (hd : 1 ≤ ambient z)
    (hd' : (ambient z:ℝ) ≤ Real.exp (a*height z))
    (hk : (sites z:ℝ) ≤ Real.exp (a*height z))
    (hs : 2^bits (height z) countPower (ambient z) ≤ sites z) : Zone A r a z := by sorry

def Good (D : ∀ z, Circuit (N z)) (A : ℝ) (r : ℕ) (a : ℝ) (e : ℕ)
    (V : ℕ → Σ n, Circuit n) :=
  ∀ z, Zone A r a z → ∀ T, ExteriorFlow.Program.Machine.precision (target A r) a (X z) ≤ T → ∀ R,
    Query.Wire.nativeWorks (V z).2 (Query.Wire.precision A r z) (sites z)
      (cutoff z) (ambient z) (Real.exp (-(budget A r)*height z)) ∧
    ∃ n ≤ sites z*height z^e, ∃ l, Billed (MainSwap.library D T R) (V z).2 n l ∧
      Billed (MainSwap.library D T R) (dagger (V z).2) n l ∧
      squares l ≤ sites z*height z^e ∧ ∀ b ∈ l, cap z e b

attribute [local irreducible] All.L All.d
theorem run_with_width (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (hn : Fast N) (hd : Uniform parameters N D) (ho : Oracle D) :
    ∃ (V : ℕ → Σ n, Circuit n) (t : ℕ), degree countPower+1 ≤ t ∧
      Digit.Unified.Generated V ∧ (∀ z, (V z).1 = Native.span A r (work N A r a) z) ∧
      Good D A r a t V := by sorry

theorem run (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (hn : Fast N) (hd : Uniform parameters N D) (ho : Oracle D) :
    ∃ (V : ℕ → Σ n, Circuit n) (t : ℕ), degree countPower+1 ≤ t ∧
      Digit.Unified.Generated V ∧ Good D A r a t V := by sorry

end FourierSchur.MainSwap.Dense

end
end

-- Exterior Flow Fixed Window
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The clock level and the alphabet are properties of a request.
Every signed digit, every orientation and every Haar label asks for
precisely the same exchange. This also holds for their adjoints. -/
set_option autoImplicit false
set_option maxHeartbeats 540100
set_option maxRecDepth 9800
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 2300
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange
open Model (Circuit)
open Model.Generation (Uniform)
open SmallEraseTM (parameters)
open PulseSlot.Variable.Physical.Query.Wire (sites ambient height budget fanAccuracy)
open MainSwap.Dense (X target Zone Window Table bank channel body)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open Program.Machine (precision alphabet key generated_table alphabet_min)
open OriginalAlphabet.PulseAddress.Bank.All (L)
open ExteriorJoin (SwapAction)
variable {A a : ℝ} {r z : ℕ} {b : Bool}
    {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

def time (A : ℝ) (r : ℕ) (a : ℝ) (z : ℕ) := precision (target A r) a (X z)
def dim (z : ℕ) := alphabet (X z) (sites z)

def Ready (D : ∀ z, Circuit (N z)) (t : ℕ) :=
  ∀ b : ℕ, 2 ≤ b → (b:ℝ) ≤ Real.exp t →
    SwapAction (D (Nat.pair b t)) (32*t) (b^2) b (Real.exp (-(t:ℝ)))

theorem device (hz : Zone A r a z) (h : Ready D (time A r a z)) :
    SwapAction (D (key (target A r) a (X z) (sites z))) (32*time A r a z)
      ((dim z)^2) (dim z) (Real.exp (-(time A r a z:ℝ))) := by sorry

theorem ready_freeze {t : ℕ} (h : Ready D t) : Ready (freeze D t) t := by sorry

theorem window (hA : 0 ≤ A) (r : ℕ) (b : Bool) (ha : (power countPower:ℝ) ≤ a) :
    ∃ (e : ℕ) (Q : Table A r a b), Uniform parameters (bank A r a b) Q ∧
      ∀ {N : ℕ → ℕ} (D : ∀ z, Circuit (N z)) {z : ℕ}, Zone A r a z →
        Ready D (time A r a z) → Window D e Q z := by sorry

theorem fixed_channel (D : ∀ z, Circuit (N z)) (ha : 0 ≤ a)
    (Q : Table A r a b) (z i : ℕ) :
    channel (freeze D (time A r a z)) ha Q z i = channel D ha Q z i := by sorry

end FourierSchur.ExteriorFlow.Exchange

end
end

-- Main Swap Dense Large
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Conversion of the general dense clock to Algorithm 5.1's digital
keys. Each real precision is bounded by L cubed; no rounding up to a
larger exchange alphabet is made. -/
set_option autoImplicit false
set_option maxHeartbeats 540100
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 2300
noncomputable section
namespace FourierSchur.MainSwap.Dense
open Model EffectiveLibraryBits
open SmallEraseTM (parameters)
open PulseSlot.Variable.Physical
open Digit.Unified (growthRate growth_one Generated)
open Query.Wire (sites high low height ambient cutoff unpack_key)
open OriginalAlphabet.PulseAddress.Bank
open ExteriorFlow.Program.Machine (precision precisionFactor Oracle)
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open Direct (rawKey)
open TransformReduction (Machine)
open scoped Classical

variable {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)} {e : ℕ} {V : Machine}

def initial :=
  max (threshold 1 10 growthRate) (precisionFactor (target 1 10) growthRate)

theorem large (h : Good D 1 10 growthRate e V) (r k : ℕ) :
    Wide.Large V D r e initial k := by sorry

theorem physical (hn : Fast N) (hd : Generation.Uniform parameters N D)
    (ho : Oracle D) (r : ℕ) :
    ∃ (V : Machine) (t K : ℕ), Generated V ∧ 2 ≤ t ∧ Wide.Physical V D r t K := by sorry

end FourierSchur.MainSwap.Dense

end
end

-- Main Swap Dense Space
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An area estimate for the exchange device. A single precision is
shared by all the subrows, including the vacuum. -/
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.MainSwap.Dense.Limits
open PulseSlot.Variable.Physical.Query.Wire (sites ambient high low height)
open ExteriorFlow.Program.Machine (device precision precision_bounds groups rank alphabet key)
open ExteriorFlow.Program.DenseCost (repeatCount dense_limits direct_bounds)
open PaddedPhysical (countPower)
open OriginalAlphabet.PulseAddress.Bank.All (L d)

def Size (N : ℕ → ℕ) (P : Polynomial ℕ) :=
  ∀ b t : ℕ, 1 ≤ b → 1 ≤ t → N (Nat.pair b t) ≤ b^2 * P.eval t

theorem poly_bound (P : Polynomial ℕ) :
    ∃ e : ℕ, ∀ {t L : ℕ}, 2 ≤ L → 1 ≤ t → t ≤ L^3 → P.eval t ≤ L^e := by sorry

variable {N : ℕ → ℕ} {P : Polynomial ℕ} {A a : ℝ} {r : ℕ}

theorem packed {j w b p m K g h e f : ℕ}
    (hn : N g ≤ b^2 * P.eval h) (hP : P.eval h ≤ L w^f)
    (hL : 4 ≤ L w)
    (hm : ExteriorTint.Masked.allowance K j p b m (repeatCount (L w) countPower) +
      2*(2*m+4) ≤ K*L w^e)
    (hg : 2^j*b^2 ≤ K*L w^e) :
    ExteriorTint.Masked.workSize K j p b m (N g) ≤ K*L w^(e+f+1) := by sorry

theorem device_fit (hA : 0 ≤ A) (r : ℕ) (a : ℝ) (h : Size N P) :
    ∃ t : ℕ, ∀ z, Zone A r a z →
      device N (target A r) a (X z) (sites z) ≤ sites z*height z^t := by sorry

end FourierSchur.MainSwap.Dense.Limits

end
end

-- Exterior Flow Fixed Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same binary family works for any installed exchange.  Action
and fees at a request only use its single precision level. -/
set_option autoImplicit false
set_option maxHeartbeats 177000
set_option maxRecDepth 9800
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 2300
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange
open Model (Circuit dagger)
open Model.Generation (Uniform)
open SmallEraseTM (parameters)
open EffectiveLibraryBits (Fast)
open QueryPhysical (Billed squares)
open PulseSlot.Variable.Physical.Query.Wire (sites ambient height cutoff budget nativeWorks)
open PulseSlot.Variable.Physical.Digit.Unified (Generated)
open MainSwap.Dense (X target Zone Window Table bank channel body cap fee envelope
  output output_generated works channels)
open HaarFinalParam (power degree)
open PaddedPhysical (countPower)
open Program.Machine (precision alphabet key generated_table alphabet_min)
open ExteriorJoin (SwapAction)
variable {A a : ℝ} {r z t k n g : ℕ} {b : Bool} {c c' : ℝ}
    {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)} {S : Circuit n}

/-- Each charged block is the exchange of the indicated dimension at
exactly level t or its adjoint. The per-call accuracy includes workspace. -/
def Charged (D : ∀ z, Circuit (N z)) (t g : ℕ) (c : ℝ) {n : ℕ} (S : Circuit n) :=
  ∃ f ≤ g, ∃ l : List ℕ, squares l ≤ g ∧
    Billed (fixed D t) S f l ∧ Billed (fixed D t) (dagger S) f l ∧
    ∀ b ∈ l, 2 ≤ b ∧ (b:ℝ) ≤ c ∧
      SwapAction (D (Nat.pair b t)) (32*t) (b^2) b (Real.exp (-(t:ℝ)))

theorem Charged.weaken (h : Charged D t g c S) (hg : g ≤ k) (hc : c ≤ c') :
    Charged D t k c' S := by sorry

theorem Charged.ordinary (hg : S.length ≤ g) : Charged D t g c S := by sorry

def limit (K M L e : ℕ) := max 1 ((K:ℝ)/M)*((L^e:ℕ):ℝ)

theorem tighten (hr : Ready D t)
    (h : MainSwap.Native.Receipt (freeze D t) t 0 (cap z k) g S) :
    Charged D t g (limit (sites z) (ambient z) (height z) k) S := by sorry

def Serves (D : ∀ z, Circuit (N z)) (A : ℝ) (r : ℕ) (a : ℝ) (e : ℕ)
    (V : ℕ → Σ n, Circuit n) :=
  ∀ z, Zone A r a z → Ready D (time A r a z) →
    nativeWorks (V z).2 (PulseSlot.Variable.Physical.Query.Wire.precision A r z)
      (sites z) (cutoff z) (ambient z) (Real.exp (-(budget A r)*height z)) ∧
    Charged D (time A r a z) (sites z*height z^e) (limit (sites z) (ambient z) (height z) e)
      (V z).2

theorem series (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    ∃ t : ℕ, ∀ {N : ℕ → ℕ} (D : ∀ z, Circuit (N z)), Fast N → Uniform parameters N D →
      ∃ V : ℕ → Σ n, Circuit n, Generated V ∧ Serves D A r a t V := by sorry

end FourierSchur.ExteriorFlow.Exchange

end
end

-- Main Swap Dense Tree
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! I.2. Eliminate the digital pulse supply from the recursive gate
count. The gate error, both directions and the dimension invoice are
attached to the very same circuit. The generated pulse family and
the tree program are included in the witness. -/
set_option autoImplicit false
set_option maxHeartbeats 540100
set_option maxRecDepth 8200
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3100
noncomputable section
namespace FourierSchur.MainSwap
open Model EffectiveLibraryBits
open SmallEraseTM (parameters)
open PulseSlot.Variable.Physical.Digit.Unified (Generated)
open Recursion (weight)
open ExteriorFlow.Program.Machine (oracle_of_whole)
open FourierSchur.Uniform (Instance)
open TransformReduction (Machine)
open RowCircuitGenerator (valid)
open scoped Classical

variable {p : ℝ}

def Program (p : ℝ) (cost : ℕ → ℕ → ℝ) :=
  ∃ (C : ℝ) (d : ℕ) (w : ℕ → ℕ) (D : ∀ z, Circuit (w z)),
    0 < C ∧ Fast w ∧ (∀ z, 1 ≤ w z) ∧ Generation.Uniform parameters w D ∧
    Generation.Uniform parameters w (fun z => dagger (D z)) ∧ Whole p C d D ∧
    ∃ (V : Machine) (t K H e : ℕ) (T : Machine) (J c : ℝ),
      Generated V ∧ 2 ≤ t ∧ Wide.Physical V D 0 t K ∧
      0 < J ∧ 0 < c ∧ Wide.Layer V T t H e ∧ Direct.Public H ∧
      Fast (fun q => (T q).1) ∧ (∀ q, (T q).1 = Wide.room V e q) ∧
      ∀ x : Instance, valid x → Direct.Fourier D H 0 e cost J c x

theorem recursive_gates (hp : 2 ≤ p) (hyp : Hypothesis p) : Program p (weight (p-2)) := by sorry

theorem quadratic_gates (hyp : Hypothesis 2) : Program 2 (fun n _ => (n:ℝ)) := by sorry

end FourierSchur.MainSwap

end
end

-- Main Swap Wide Generated
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The swap family, digital pulse instances, materialized controlled
layers and their row-extension wrappers all have uniform printers. -/
set_option autoImplicit false
set_option maxHeartbeats 540100
set_option maxRecDepth 7600
noncomputable section
namespace FourierSchur.MainSwap
open Model EffectiveLibraryBits
open SmallEraseTM (parameters)
open Recursion (weight)
open ExteriorFlow.Program.Machine (oracle_of_whole)
open FourierSchur.Uniform (Instance)
open TransformReduction (Machine)
open RowCircuitGenerator (valid)
open InteractionLayerNext (Printed)
open MainPhysical (interpret)
open RegisterLoading.Device (loader normal printed)

variable {p : ℝ}

def Materialized (p : ℝ) (cost : ℕ → ℕ → ℝ) :=
  ∃ (C : ℝ) (d : ℕ) (w : ℕ → ℕ) (D : ∀ z, Circuit (w z)),
    0 < C ∧ Fast w ∧ (∀ z, 1 ≤ w z) ∧ Generation.Uniform parameters w D ∧
    Generation.Uniform parameters w (fun z => dagger (D z)) ∧ Whole p C d D ∧
    ∃ (V T : Machine) (t K H e : ℕ) (J c : ℝ),
      0 < J ∧ 0 < c ∧ Printed V ∧ 2 ≤ t ∧ Wide.Physical V D 0 t K ∧
      Printed T ∧ Printed (InteractionLayerNext.Rows.dynamic T) ∧
      Wide.Layer V (interpret T) (max 10 (max t 40)) H e ∧ Direct.Public H ∧ RawCalls.Sheets T H ∧
      (∀ q, (interpret T q).1 = (T q).1 ∧ (interpret T q).2.length = (T q).2.length) ∧
      ∀ x : Instance, valid x → Wide.Exposed V T D H 0 e cost J c x

theorem direct_program (hp : 2 ≤ p) (hyp : Hypothesis p) : Materialized p (weight (p-2)) := by sorry

theorem quadratic_program (hyp : Hypothesis 2) :
    Materialized 2 (fun n _ => (n:ℝ)) := by sorry

end FourierSchur.MainSwap

end
end

-- Main Swap Dense Room
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bound all work registers of a single digital call, including the
design seed, the clock, two mask registers, and the padding tray. -/
set_option autoImplicit false
set_option maxHeartbeats 162000
set_option maxRecDepth 8000
noncomputable section
namespace FourierSchur.MainSwap.Dense.Limits
open PulseSlot.Variable PulseSlot.Variable.Physical
open Query.Wire (sites high low height ambient budget fanAccuracy sites_pos)
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet (designCoefficient)
open ExteriorFlow
open ExteriorFlow.Program.Machine (device precision precision_bounds)
open PaddedPhysical (countPower)
variable {A a : ℝ} {r z e : ℕ} {b : Bool}
    {N : ℕ → ℕ} {P : Polynomial ℕ}

theorem plus {L K i j m n : ℕ} (hL : 2 ≤ L) (hi : i ≤ K*L^m) (hj : j ≤ K*L^n) :
    i+j ≤ K*L^(max m n+1) := by sorry

attribute [local irreducible] All.L All.d
theorem frame_cost (hz : Zone A r a z) :
    Masked.total (sites z) (high z) (Query.Wire.low z) +
      Prepare.effort (high z+Query.Wire.low z) (passes a z) +
      Packet.extent (sites z) (high z) (Query.Wire.low z) ≤ sites z*height z^((Packet.seedFee a).natDegree+1) := by sorry

def stage (A : ℝ) (r : ℕ) (a : ℝ) (b : Bool) :=
  Program.bankExponent (budget A r) 1 (fanAccuracy A r) (target A r) a b

theorem head_bound (hA : 0 ≤ A) (hz : Zone A r a z) (b : Bool) :
    Dock.head (budget A r) 1 (fanAccuracy A r) (target A r) a b (X z) ≤
      sites z*height z^(max (stage A r a b) 4+1) := by sorry

def side (A : ℝ) (r : ℕ) (a : ℝ) (e : ℕ) (b : Bool) :=
  max ((Packet.seedFee a).natDegree+1) (max 16 (max (max (stage A r a b) 4+1) e+1)+1)+1

theorem side_cost (hA : 0 ≤ A) (hz : Zone A r a z) (b : Bool)
    (hs : device N (target A r) a (X z) (sites z) ≤ sites z*height z^e) :
    work N A r a b z ≤ sites z*height z^side A r a e b := by sorry

theorem span_cost (hA : 0 ≤ A) (r : ℕ) (a : ℝ) (h : Size N P) :
    ∃ v : ℕ, ∀ z, Zone A r a z →
      Native.span A r (work N A r a) z ≤ sites z*height z^v := by sorry

end FourierSchur.MainSwap.Dense.Limits

end
end

-- Exterior Flow Fixed Length
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Literal circuit lengths for both directions, with no control
overhead on the exchange sublists. -/
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange
open Model (Circuit dagger dagger_cost)
open QueryPhysical (Billed squares)
open PulseSlot.Visit (Block)
open Control (place_length)
open PulseRoutePlace (relabel_length)
open ExteriorJoin (SwapAction)
variable {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}
    {m n b t g e : ℕ} {c : ℝ} {S : Circuit n} {F : Circuit m} {l : List ℕ}

theorem block_size (h : Block F S e) (he : e = 0) : S.length = F.length := by sorry

theorem cell_size (h : fixed D t n b S) : S.length = (D (Nat.pair b t)).length := by sorry

def listed (D : ∀ z, Circuit (N z)) (t : ℕ) (l : List ℕ) :=
  (l.map (fun b => (D (Nat.pair b t)).length)).sum

theorem measured (h : Billed (fixed D t) S g l) : S.length = g + listed D t l := by sorry

def Manifest (D : ∀ z, Circuit (N z)) (t g : ℕ) (c : ℝ) {n : ℕ} (S : Circuit n) :=
  ∃ f ≤ g, ∃ l : List ℕ, squares l ≤ g ∧
    Billed (fixed D t) S f l ∧ Billed (fixed D t) (dagger S) f l ∧
    S.length = f + listed D t l ∧ (dagger S).length = f + listed D t l ∧
    ∀ b ∈ l, 2 ≤ b ∧ (b:ℝ) ≤ c ∧
      SwapAction (D (Nat.pair b t)) (32*t) (b^2) b (Real.exp (-(t:ℝ)))

theorem Charged.manifest (h : Charged D t g c S) : Manifest D t g c S := by sorry

end FourierSchur.ExteriorFlow.Exchange

end
end
