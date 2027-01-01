import Reference.CollectiveSwaps.DenseError
import Reference.ExteriorPowers.ExteriorTintPlace
import Reference.ExteriorPowers.ExteriorFlowClockedError
import Reference.ExteriorPowers.ExteriorFlowDockActive
import Reference.CollectiveSwaps.WideOutput
import Reference.Recursion.MarketByCapInduct
import Reference.ExteriorPowers.ExteriorFlowDockCode

-- Exterior Flow Fixed Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! From the printed integer clock to arbitrary retained times. The
multipliers for the data clock and for the exchange clock are fixed
before the implementation or the lengths are given. -/
set_option autoImplicit false
set_option maxHeartbeats 540100
set_option maxRecDepth 8500
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1650
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange
open Model (Circuit)
open PulseSlot.Variable.Physical.Query.Wire (sites ambient height cutoff budget nativeWorks unpack_key)
open PulseSlot.Variable.Physical.Digit (request)
open PulseSlot.Variable.Physical.Digit.Unified (bitsAt precisionAt scale scale_level scale_exponent
  precise real_reference RealAction linear_time)
open MainSwap.Dense (target threshold zone Zone)
open Program.Machine (precisionFactor)
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
variable {A C a : ℝ} {r z t K L j M e : ℕ}
    {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)} {V : ℕ → Σ n, Circuit n}

def multiplier (A : ℝ) (r : ℕ) (a : ℝ) := precisionFactor (target A r) a

theorem multiplier_pos (A : ℝ) (r : ℕ) (a : ℝ) : 0 < multiplier A r a := by sorry

theorem Serves.at_request (h : Serves D A r a e V) (hA : 0 ≤ A)
    (ha : (power countPower:ℝ) ≤ a) (hl : 1 ≤ L) (hL : threshold A r a ≤ L)
    (hk : 0 < K) (hj : 0 < j) (hjm : j ≤ M)
    (hu : (K:ℝ) ≤ Real.exp (a*L)) (hm : (M:ℝ) ≤ Real.exp (a*L))
    (hd : 2^bits L countPower M ≤ K) (hr : Ready D (multiplier A r a*L)) :
    let S := (V (request L K M j)).2
    nativeWorks S (bitsAt A r L) K j M (precisionAt A r L) ∧
      Charged D (multiplier A r a*L) (K*L^e) (limit K M L e) S := by sorry

theorem limit_mono {u v : ℕ} (K M : ℕ) (h : L^e ≤ u^v) :
    limit K M L e ≤ limit K M u v := by sorry

theorem Serves.scaled (h : Serves D A r a e V) (hA : 0 < A)
    (ha : (power countPower:ℝ) ≤ a) (ha₁ : 1 ≤ a)
    (hl : scale C ≤ L) (hL : threshold A r a ≤ L)
    (ht : QueryPulseThreshold.threshold (A+4+6) 1 r ≤ L)
    (hk : 0 < K) (hj : 0 < j) (hjm : j ≤ M)
    (hu : (K:ℝ) ≤ Real.exp (C*L)) (hm : (M:ℝ) ≤ Real.exp (C*L))
    (hd : 2^bits (scale C*L) countPower M ≤ K)
    (hr : Ready D (multiplier A r a * scale C * L)) :
    let S := (V (request (scale C*L) K M j)).2
    Charged D (multiplier A r a * scale C * L) (K*L^(2*e)) (limit K M L (2*e)) S ∧
      RealAction S (bitsAt A r (scale C)*L) K j M (Real.exp (-A*L)) := by sorry

end FourierSchur.ExteriorFlow.Exchange

end
end

-- Recursive Compiler Market Broad Source
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Use the stated uniform oracle hypothesis, including the endpoint, without any width assumption. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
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

open RecursiveCompiler.Substitution (Device)
open RecursiveCompiler
open MainPhysical (joinBank)
open QueryPhysical (Library)
open RecursionNode (Weighted charges)
variable {t K e L : ℕ} {V T : Machine} {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)}

theorem raw_source (hp : 2 ≤ p) (hyp : Hypothesis p) :
    ∃ (Y T V : Machine) (t K e d : ℕ) (C : ℝ), Printed Y ∧ Printed T ∧ Printed V ∧
      0<C ∧ Whole p C d (fun z => (Y z).2) ∧ Wide.Raw V T t K e ∧
      Wide.Source V (fun l => library (fun z => (Y z).2) (l^3) 0) t K (p-2) (3*d+1) := by sorry

end FourierSchur.MainSwap

end
end

-- Main Swap Dense Native
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The polynomial-space exchange oracle gives a native family whose
slot space is bounded by the same clock as its ordinary gates. -/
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

theorem compact_output (P : Polynomial ℕ) (h : Limits.Size N P)
    (hv : ∀ z, (V z).1 = Native.span 1 10 (work N 1 10 growthRate) z) :
    ∃ t : ℕ, Wide.Fits V t initial 0 := by sorry

end FourierSchur.MainSwap.Dense

namespace FourierSchur.MainSwap.Direct
open Model
open TransformReduction (Machine)
open ExteriorFlow.Exchange (Book)
open ExteriorFlow.Program.Machine (oracle_of_whole)
open PulseSlot.Variable.Physical.Digit.Unified (growthRate)

theorem native_source {p : ℝ} (h : Book p) :
    ∃ (C : ℝ) (d : ℕ) (w : ℕ → ℕ) (D : ∀ z, Circuit (w z)) (V : Machine) (t K : ℕ),
      0 < C ∧ Whole p C d D ∧ InteractionLayerNext.Printed V ∧ 10 ≤ t ∧ Native V D 0 t K := by sorry

end FourierSchur.MainSwap.Direct

end
end

-- Exterior Flow Reduction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Proposition I.1.  The public binary request selects the actual
algorithm before any quantum data is supplied. The small-ratio branch
can pay the whole Gaussian circuit as ordinary gates. The large-ratio
branch uses alternating tensors and a single linearly scaled precision
for all its exchange sublists. -/
set_option autoImplicit false
set_option maxHeartbeats 540100
set_option maxRecDepth 8900
set_option synthInstance.maxHeartbeats 305000
set_option synthInstance.maxSize 1800
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange
open Model (Circuit)
open Model.Generation (Uniform)
open SmallEraseTM (parameters)
open EffectiveLibraryBits (Fast fast_const)
open PulseSlot.Variable.Physical.Digit (request)
open PulseSlot.Variable.Physical.Digit.Unified (bitsAt scale scale_level RealAction Generated
  chosen choose_sparse choose_dense choose_generated pull)
open OriginalAlphabet.GridPrinter (fmul)
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
variable {A C a : ℝ} {r K L j M e : ℕ}
    {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)} {S W : ℕ → Σ n, Circuit n}

def deploy (S W : ℕ → Σ n, Circuit n) :=
  chosen (fun z => (S z).2) (fun z => (W z).2)

theorem deploy_generated (hs : Generated S) (hw : Generated W) : Generated (deploy S W) := by sorry

theorem at_request (S W : ℕ → Σ n, Circuit n)
    (hl : 1 ≤ L) (hk : 0 < K) (hj : j ≤ M) :
    deploy S W (request L K M j) =
      if K < 2^bits L countPower M then S (request L K M j) else W (request L K M j) := by sorry

/-- The retained real time is rounded only at the external clock.
A positive constant t, independent even of the oracle implementation,
specifies all exchange calls at error exp(-t L). -/
theorem proposition_I_1 (A C : ℝ) (r : ℕ) (hA : 0 < A) :
    ∃ L₀ e t : ℕ, 0 < t ∧
      ∀ {N : ℕ → ℕ} (D : ∀ z, Circuit (N z)), Fast N → Uniform parameters N D →
      ∃ V : ℕ → Σ n, Circuit n, Generated V ∧
        (∀ H S M J : ℕ → ℕ, Fast H → Fast S → Fast M → Fast J →
          Generated (fun z => V (request (scale C * H z) (S z) (M z) (J z)))) ∧
        ∀ L K j M : ℕ, L₀ ≤ L → 0 < K → 0 < j → j ≤ M →
          (K:ℝ) ≤ Real.exp (C*L) → (M:ℝ) ≤ Real.exp (C*L) → Ready D (t*L) →
          let U := (V (request (scale C*L) K M j)).2
          Manifest D (t*L) (K*L^e) (limit K M L e) U ∧
            RealAction U (bitsAt A r (scale C)*L) K j M (Real.exp (-A*L)) := by sorry

end FourierSchur.ExteriorFlow.Exchange

end
end

-- Recursive Compiler Market Exact Mask
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Masking unused precision indices preserves every emitted channel. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9800
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 2300
noncomputable section
namespace FourierSchur.MainSwap.Dense.Specific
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

open ExteriorFlow.Program.Machine (key generated_table alphabet alphabet_min precision_bounds)

def onlyAt (D : ∀ z, Circuit (N z)) (t z : ℕ) : Circuit (N z) :=
  if z.unpair.2 = t then D z else []

theorem match_key (D : ∀ z, Circuit (N z)) (x k : ℕ) (B a : ℝ) :
    onlyAt D (ExteriorFlow.Program.Machine.precision B a x) (ExteriorFlow.Program.Machine.key B a x k) = D (ExteriorFlow.Program.Machine.key B a x k) := by sorry

def fixed (D : ∀ z, Circuit (N z)) (A : ℝ) (r : ℕ) (a : ℝ) (z : ℕ) :=
  onlyAt D (ExteriorFlow.Program.Machine.precision (target A r) a (X z))

theorem bank_pair (A : ℝ) (r : ℕ) (b : Bool)
    (ha : (power countPower:ℝ) ≤ a) (ht : 0 < target A r) (h : Oracle D) :
    ∃ (e : ℕ) (Q : Table A r a b), Uniform parameters (bank A r a b) Q ∧
      ∀ z, Zone A r a z → Window D e Q z ∧ Window (fixed D A r a z) e Q z := by sorry

theorem local_channel (Q : Table A r a b) (ha : 0 ≤ a) (z t : ℕ) :
    channel (fixed D A r a z) ha Q z t = channel D ha Q z t := by sorry

end FourierSchur.MainSwap.Dense.Specific

end
end

-- Exterior Flow Implementation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A witness for every oracle call in Proposition I.1. The two binary
printers and their reverse printers are shared across all legal inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 540100
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 1650
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange
open Model (Circuit)
open EffectiveLibraryBits (Fast)
open PulseSlot.Variable.Physical.Digit (request)
open PulseSlot.Variable.Physical.Digit.Unified (bitsAt scale RealAction Generated)

theorem implemented (A C : ℝ) (r : ℕ) (hA : 0 < A) :
    ∃ (L₀ e t : ℕ) (D V : ℕ → Σ n, Circuit n), 0 < t ∧ Generated D ∧ Generated V ∧
      Program.Machine.Oracle (fun z => (D z).2) ∧
      (∀ H S M J : ℕ → ℕ, Fast H → Fast S → Fast M → Fast J →
        Generated (fun z => V (request (scale C * H z) (S z) (M z) (J z)))) ∧
      ∀ L K j M : ℕ, L₀ ≤ L → 0 < K → 0 < j → j ≤ M →
        (K:ℝ) ≤ Real.exp (C*L) → (M:ℝ) ≤ Real.exp (C*L) →
        let U := (V (request (scale C*L) K M j)).2
        Manifest (fun z => (D z).2) (t*L) (K*L^e) (limit K M L e) U ∧
          RealAction U (bitsAt A r (scale C)*L) K j M (Real.exp (-A*L)) := by sorry

end FourierSchur.ExteriorFlow.Exchange

end
end

-- Recursive Compiler Market Exact Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single precision suffices for every token of both orientations. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9800
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 2300
noncomputable section
namespace FourierSchur.MainSwap.Dense.Specific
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
theorem exact_paid {E : Bool → ℕ} {Q : ∀ b, Table A r a b} (hA : 0 ≤ A)
    (h : ∀ b, Window D (E b) (Q b) z) (hh : ∀ b, Window (fixed D A r a z) (E b) (Q b) z) (hz : Zone A r a z)
    (ht : ExteriorFlow.Program.Machine.precision (target A r) a (X z) ≤ T) (he : degree countPower+1 ≤ t) :
    let c := Native.emit hA r (work N A r a) (channels D hz.nonneg Q) z
    Query.Wire.nativeWorks c (Query.Wire.precision A r z) (sites z) (cutoff z) (ambient z)
        (Real.exp (-(budget A r)*height z)) ∧
      Native.Receipt (fixed D A r a z) T R (cap z t) (sites z*height z^(envelope A r a E+8)) c := by sorry

end FourierSchur.MainSwap.Dense.Specific

end
end

-- Recursive Compiler Market Exact Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single generated family with fees certified at the used precision. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9800
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 2300
noncomputable section
namespace FourierSchur.MainSwap.Dense.Specific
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
def Good (D : ∀ z, Circuit (N z)) (A : ℝ) (r : ℕ) (a : ℝ) (e : ℕ)
    (V : ℕ → Σ n, Circuit n) :=
  ∀ z, Zone A r a z → ∀ T, ExteriorFlow.Program.Machine.precision (target A r) a (X z) ≤ T → ∀ R,
    Query.Wire.nativeWorks (V z).2 (Query.Wire.precision A r z) (sites z)
      (cutoff z) (ambient z) (Real.exp (-(budget A r)*height z)) ∧
    ∃ n ≤ sites z*height z^e, ∃ l, Billed (MainSwap.library (fixed D A r a z) T R) (V z).2 n l ∧
      Billed (MainSwap.library (fixed D A r a z) T R) (dagger (V z).2) n l ∧
      squares l ≤ sites z*height z^e ∧ ∀ b ∈ l, cap z e b

theorem run_with_width (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (hn : Fast N) (hd : Uniform parameters N D) (ho : Oracle D) :
    ∃ (V : ℕ → Σ n, Circuit n) (t : ℕ), degree countPower+1 ≤ t ∧
      Digit.Unified.Generated V ∧ (∀ z, (V z).1 = Native.span A r (work N A r a) z) ∧
      Good D A r a t V := by sorry

end FourierSchur.MainSwap.Dense.Specific

end
end

-- Recursive Compiler Market Exact Merge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The small family uses no calls. All other slots share the same precision. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Wide.Specific
open Model QueryPhysical
open TransformReduction (Machine)
open PulseSlot.Variable.Physical.Query.Wire (nativeWorks)
open PulseSlot.Variable.Physical.Digit.Unified (Generated select select_fast select_uniform)
open PaddedPhysical (countPower)
open RecursionNode (dial digitalTolerance)
open Ratio (small small_fast)
open Direct (rawKey)
open Moments (groupSize)
open HaarFinalParam (bits)
variable {K L B t e H k u j r d : ℕ} {V S : Machine}
  {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)}

open ExteriorFlow.Program.Machine (precisionFactor)
open PulseSlot.Variable.Physical.Digit.Unified (growthRate)
open Dense (target)

def factor := precisionFactor (target 1 10) growthRate

def locked (D : ∀ z, Circuit (w z)) (L : ℕ) :=
  Dense.Specific.onlyAt D (factor * L^2)

def Native (V : Machine) (D : ∀ z, Circuit (w z)) (r t K : ℕ) :=
  ∀ L : ℕ, 1000 ≤ L → K ≤ L →
  ∀ M B : ℕ, 0 < M → (M:ℝ) ≤ Real.exp L → M ≤ B^2 →
    (B:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) → Direct.Field V (locked D L) r t L M B

def Large (V : Machine) (D : ∀ z, Circuit (w z)) (r t K e : ℕ) :=
  ∀ L : ℕ, 1000 ≤ L → K ≤ L →
  ∀ u j B : ℕ, 0 < j → j ≤ B → (u:ℝ) ≤ Real.exp L → u ≤ B^2 →
    (B:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) →
    let s := bits (L^2) countPower B
    let g := groupSize u s
    (L^2)^(countPower+4+e) < B → s = Nat.clog 2 B →
    B ≤ 2^s → 2^s ≤ 2*B → 2^s < u → u ≤ 2^s*g → 2^s*g ≤ 2*u →
    (L^2)^e < g →
    let F := V (rawKey L u j B)
    let lib := library (locked D L) (L^3) r
    nativeWorks F.2 (dial L) u j B (digitalTolerance L) ∧
    ∃ n ≤ u*((L^2)^t), ∃ l, Billed lib F.2 n l ∧ Billed lib (dagger F.2) n l ∧
      squares l ≤ u*((L^2)^t) ∧ ∀ b ∈ l, (b:ℝ) ≤ max 1 ((u:ℝ)/B)*((L^2)^t:ℕ)

theorem measured {t' : ℕ} (h : Large V D r t K e) (hf : Fits V t' K e)
    (hs : Ratio.Works S (countPower+4+e) k H) :
    Native (join (countPower+4+e) S V) D r (max (max t k) t') (max K H) := by sorry

theorem native {t' : ℕ} (h : Large V D r t K e) (hf : Fits V t' K e) (hg : Generated V) :
    ∃ (T : Machine) (t₀ K₀ : ℕ), Generated T ∧ 10 ≤ t₀ ∧ Native T D r t₀ K₀ := by sorry

end FourierSchur.MainSwap.Wide.Specific

end
end

-- Recursive Compiler Market Exact Large
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual precision is fixed by the common parent clock. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 2300
noncomputable section
namespace FourierSchur.MainSwap.Dense.Specific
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
theorem large (h : Good D 1 10 growthRate e V) (r k : ℕ) :
    Wide.Specific.Large V D r e initial k := by sorry

end FourierSchur.MainSwap.Dense.Specific

end
end

-- Recursive Compiler Market Native
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Use the actual generated exchange circuit, without a gate exponent hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4100
noncomputable section
namespace FourierSchur.RecursiveCompiler.CompactSwap
open Model SmallUniform EffectiveLibraryBits
open ExteriorMask (Family supply_paid)
open ExteriorFlow.Exchange.Pad (issue issue_print issue_action)
open PulseSlot.Variable.Physical.Digit.Unified (Generated)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorJoin (SwapAction)
open scoped Classical
variable {b t c s e : ℕ} {V : Family}

open MainSwap
open PulseSlot.Variable.Physical.Digit.Unified (growthRate)
open QueryPhysical (Library Priced)
open TransformReduction (Machine)
open MainPhysical (joinBank)
open QueryPulseThreshold (threshold)
open Substitution (Device)
open Substitution.Selective (InstalledAt)
variable {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)} {T : Machine} {K L M r : ℕ}

def legal (D : ∀ z, Circuit (w z)) :=
  ∀ b t : ℕ, 1≤b → 1≤t → (b:ℝ)≤Real.exp t →
    SwapAction (D (Nat.pair b t)) (32*t) (b^2) b (Real.exp (-(t:ℝ)))

theorem native :
    ∃ (Y : Machine) (P : Polynomial ℕ) (V : Machine) (t K : ℕ),
      Generated Y ∧ (∀ b t : ℕ, 1≤b → 1≤t → (Y (Nat.pair b t)).1 ≤ b^2*P.eval t) ∧
      legal (fun z => (Y z).2) ∧ InteractionLayerNext.Printed V ∧
      MainSwap.Direct.Native V (fun z => (Y z).2) 0 t K := by sorry

end FourierSchur.RecursiveCompiler.CompactSwap

end
end

-- Recursive Compiler Market Quote
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Finiteness provides a bookkeeping price. Only occurrence charges enter the query bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4100
noncomputable section
namespace FourierSchur.RecursiveCompiler.CompactSwap
open Model SmallUniform EffectiveLibraryBits
open ExteriorMask (Family supply_paid)
open ExteriorFlow.Exchange.Pad (issue issue_print issue_action)
open PulseSlot.Variable.Physical.Digit.Unified (Generated)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorJoin (SwapAction)
open scoped Classical
variable {b t c s e : ℕ} {V : Family}

open MainSwap
open PulseSlot.Variable.Physical.Digit.Unified (growthRate)
open QueryPhysical (Library Priced)
open TransformReduction (Machine)
open MainPhysical (joinBank)
open QueryPulseThreshold (threshold)
open Substitution (Device)
open Substitution.Selective (InstalledAt)
variable {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)} {T : Machine} {K L M r : ℕ}

def catalog (D : ∀ z, Circuit (w z)) (_ _ N : ℕ) :=
  MainSwap.library D ((Nat.sqrt N)^3) 0

theorem bank (D : ∀ z, Circuit (w z)) (L : ℕ) :
    joinBank (catalog D) (L^2) = MainSwap.library D (L^3) 0 := by sorry

theorem quote_exists (D : ∀ z, Circuit (w z)) (L : ℕ) :
    ∃ R, Priced (MainSwap.library D L 0) R := by sorry

end FourierSchur.RecursiveCompiler.CompactSwap

end
end

-- Recursive Compiler Market License
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The dimension cap on each real request suffices to install every queried basis slot. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4100
noncomputable section
namespace FourierSchur.RecursiveCompiler.CompactSwap
open Model SmallUniform EffectiveLibraryBits
open ExteriorMask (Family supply_paid)
open ExteriorFlow.Exchange.Pad (issue issue_print issue_action)
open PulseSlot.Variable.Physical.Digit.Unified (Generated)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorJoin (SwapAction)
open scoped Classical
variable {b t c s e : ℕ} {V : Family}

open MainSwap
open PulseSlot.Variable.Physical.Digit.Unified (growthRate)
open QueryPhysical (Library Priced)
open TransformReduction (Machine)
open MainPhysical (joinBank)
open QueryPulseThreshold (threshold)
open Substitution (Device)
open Substitution.Selective (InstalledAt)
variable {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)} {T : Machine} {K L M r : ℕ}

def limit (K : ℕ) := max 1000 (max K (threshold ((1:ℝ)+4+6) 1 10))

theorem license (hv : MainSwap.Direct.Native T D 0 t K)
    (hL : (limit K)^2 ≤ L^2) (hm : 1≤M) (he : (M:ℝ)≤Real.exp L) :
    InstalledAt T (catalog D) (max t 40) L M := by sorry

theorem furnish :
    ∃ (Y : Machine) (P : Polynomial ℕ) (T : Machine) (K e B g : ℕ),
    Generated Y ∧ (∀ b t : ℕ, 1≤b → 1≤t → (Y (Nat.pair b t)).1 ≤ b^2*P.eval t) ∧
    legal (fun z => (Y z).2) ∧ InteractionLayerNext.Printed T ∧
    Device T (catalog (fun z => (Y z).2)) K e B g := by sorry

end FourierSchur.RecursiveCompiler.CompactSwap

end
end

-- Recursive Compiler Market Exact Install
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The generated swap family equipped with exact precision labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4100
noncomputable section
namespace FourierSchur.RecursiveCompiler.CompactSwap.Specific
open Model SmallUniform EffectiveLibraryBits
open ExteriorMask (Family supply_paid)
open ExteriorFlow.Exchange.Pad (issue issue_print issue_action)
open PulseSlot.Variable.Physical.Digit.Unified (Generated)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorJoin (SwapAction)
open scoped Classical
variable {b t c s e : ℕ} {V : Family}

open MainSwap
open PulseSlot.Variable.Physical.Digit.Unified (growthRate)
open QueryPhysical (Library Priced)
open TransformReduction (Machine)
open MainPhysical (joinBank)
open QueryPulseThreshold (threshold)
open Substitution (Device)
open Substitution.Selective (InstalledAt)
variable {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)} {T : Machine} {K L M r : ℕ}
theorem native :
    ∃ (Y : Machine) (P : Polynomial ℕ) (V : Machine) (t K : ℕ),
      Generated Y ∧ (∀ b t : ℕ, 1≤b → 1≤t → (Y (Nat.pair b t)).1 ≤ b^2*P.eval t) ∧
      legal (fun z => (Y z).2) ∧ InteractionLayerNext.Printed V ∧
      MainSwap.Wide.Specific.Native V (fun z => (Y z).2) 0 t K := by sorry

open MainSwap.Wide.Specific (locked)

def catalog (D : ∀ z, Circuit (w z)) (_ _ N : ℕ) :=
  MainSwap.library (locked D (Nat.sqrt N)) ((Nat.sqrt N)^3) 0

theorem bank (D : ∀ z, Circuit (w z)) (L : ℕ) :
    joinBank (catalog D) (L^2) = MainSwap.library (locked D L) (L^3) 0 := by sorry

theorem license (hv : MainSwap.Wide.Specific.Native T D 0 t K)
    (hL : (limit K)^2 ≤ L^2) (hm : 1≤M) (he : (M:ℝ)≤Real.exp L) :
    InstalledAt T (catalog D) (max t 40) L M := by sorry

theorem furnish :
    ∃ (Y : Machine) (P : Polynomial ℕ) (T : Machine) (K e B g : ℕ),
    Generated Y ∧ (∀ b t : ℕ, 1≤b → 1≤t → (Y (Nat.pair b t)).1 ≤ b^2*P.eval t) ∧
    legal (fun z => (Y z).2) ∧ InteractionLayerNext.Printed T ∧
    Device T (catalog (fun z => (Y z).2)) K e B g := by sorry

end FourierSchur.RecursiveCompiler.CompactSwap.Specific

end
end

-- Recursive Compiler Market Exact Strip
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every nonempty swap token is backed by the actual normalized evolution at a single clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4100
noncomputable section
namespace FourierSchur.RecursiveCompiler.CompactSwap.Specific
open Model SmallUniform EffectiveLibraryBits
open ExteriorMask (Family supply_paid)
open ExteriorFlow.Exchange.Pad (issue issue_print issue_action)
open PulseSlot.Variable.Physical.Digit.Unified (Generated)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorJoin (SwapAction)
open scoped Classical
variable {b t c s e : ℕ} {V : Family}

open MainSwap
open PulseSlot.Variable.Physical.Digit.Unified (growthRate)
open QueryPhysical (Library Priced)
open TransformReduction (Machine)
open MainPhysical (joinBank)
open QueryPulseThreshold (threshold)
open Substitution (Device)
open Substitution.Selective (InstalledAt)
variable {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)} {T : Machine} {K L M r : ℕ}

open MainSwap.Wide.Specific (locked factor)
open QueryPhysical

def swaps (D : ∀ z, Circuit (w z)) (N : ℕ) : Library :=
  fun _ b U =>
    let t := factor*N^2
    1≤b ∧ 1≤t ∧ (b:ℝ)≤Real.exp t ∧
    SwapAction (D (Nat.pair b t)) (32*t) (b^2) b (Real.exp (-(t:ℝ))) ∧
    PulseSlot.Visit.parts (D (Nat.pair b t)) b 0 _ b U

theorem strip (ha : legal D) {n a : ℕ} {U : Circuit n}
    (h : MainSwap.library (locked D L) (L^3) 0 n a U) :
    U.length = 0 ∨ swaps D L n a U := by sorry

theorem finish {n a g m d P u : ℕ} {U : Circuit n} (ha : legal D) (hl : 3≤L) (hp : P≤L)
    (hb : RowExtension.Paid (joinBank (catalog D) (L^2)) U
      (P*m*L^g+u) (P*m*L^g) (Splice.peak L m d a)) :
    RowExtension.Paid (swaps D L) U (m*L^(Reduction.envelope a g)+u) (m*L^(Reduction.envelope a g))
      (Reduction.radius L m d (Reduction.envelope a g)) := by sorry

end FourierSchur.RecursiveCompiler.CompactSwap.Specific

end
end

-- Recursive Compiler Market Exact Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The recursive transcript at the physical swap precision. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

open RecursionNode (fourierChildren requestList)
open PulseSlot.Variable.Physical.Digit.Unified (TensorOccurrence)
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open Reduction (tensor genuine clock envelope radius)
variable {P g : ℕ}

open CompactSwap.Specific (catalog swaps)
open CompactSwap (legal)
variable {W : ℕ → ℕ} {Y : ∀ z, Circuit (W z)}

def traced (Y : ∀ z, Circuit (W z)) (T : Machine) (c L j m d : ℕ) (α : ℝ) :=
  let X := forward T L j (α+9)
  let E := body T L α X m d
  let req := fourierChildren L m d
  let b := m*L^c
  forward T L (j+1) α m d = directed E true ∧
    Inverse E m d (gap α L) ∧
    (requestList L m d).map (fun p => insert L m d X p.1 p.2) =
      req.map (fun p => X p.1 p.2) ∧
    (∀ p ∈ req, 2≤p.1 ∧ p.1<m ∧ 1≤p.2 ∧ p.2=min d p.1 ∧
      accepts (X p.1 p.2) p.1 p.2 (gap (α+9) L)) ∧
    2*(req.map Prod.fst).sum≤m ∧
    bothWays (swaps Y L) E (b+volume X L m d) b (radius L m d c)

theorem trace_swap (h : Device T (catalog Y) K e P g) (ha : 0<α) (hl : enough K L (j+1) α)
    (hm : m≤2^(j+1)) (hd : 1≤d) (hw : d≤m) (he : (m:ℝ)≤Real.exp L)
    (hb : legal Y) (hp : P≤L) :
    traced Y T (envelope e g) L j m d α := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end
