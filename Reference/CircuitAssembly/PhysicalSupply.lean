import Reference.CircuitAssembly.DyadicBinary
import Reference.PulseCircuits.RegisterLoadingCut
import Reference.CircuitAssembly.Ticket
import Reference.ExteriorPowers.ExteriorFlowDenseMachine
import Reference.Interactions.PriceChecked
import Reference.ExteriorPowers.ExteriorFlowDockCode
import Reference.CollectiveSwaps.Reduction
import Reference.CollectiveSwaps.WideOutput

-- Main Physical Supply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 252000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical
open Model QueryPhysical
open TransformReduction (Machine OnClock)
open InteractionLayerNext (Layer61 Printed)
open RowCircuitGenerator (Ticket)
open RowHalvingPrint (decode)
open PulseSlot.Variable.Physical.Digit
open PulseSlot.Variable.Physical.Digit.Unified
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open MainInstall (Source)

def market (s : Source) := poolWith (engine:=s) 1 10 growthRate

def registered (s : Source) (V : Machine) (G : Polynomial ℕ) (t K : ℕ) :=
  admits V (market s) (finitePrice (e:=s) 1 10 growthRate)
    G (precisionAt 1 10) t K

variable {s : Source} {V T : Machine} {G : Polynomial ℕ} {t K e L : ℕ} {z : Ticket}

theorem register (hs : Supplied (e:=s) 1 10 growthRate V G) :
    Printed V ∧ ∃ t K : ℕ, 2 ≤ t ∧ registered s V G t K := by sorry

theorem registered.run (hs : registered s V G t K)
    (ht : Ordered V T t K e) (hn : K ≤ L^2) (hz : OnClock L z) :
    ∃ l, TransformReduction.actual V (interpret T) (atAddress (market s) L z) L e z l := by sorry

end FourierSchur.MainPhysical

end
end

-- Exterior Tint Invoice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Converting the actual marked call list to a gate bound. The
alphabet radius is divided by the true requested dimension, and
the power p−2 is nonnegative even at the linear endpoint p=2. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model (Circuit dagger)
open OriginalAlphabet.PulseAddress.Bank.All
open ExteriorFlow.Program.Machine (Paid precision)
open HaarFinalParam (degree)
open PaddedPhysical (countPower)
open MainSwap (Whole paid_cost surcharge)
open QueryPhysical (squares)
open scoped Classical
variable {p c B a : ℝ} {e f K x n : ℕ} {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

def radius (x K : ℕ) : ℝ :=
  ((4*max (d x) K*(L x)^degree countPower:ℕ):ℝ)/(d x:ℝ)

def invoice (p c B a : ℝ) (e f x K : ℕ) : ℝ :=
  ((K*L x^e:ℕ):ℝ) *
    (1+(radius x K)^(p-2)*(c*(precision B a x:ℝ)^f))

theorem issued_price (hp : 2 ≤ p) (hc : 0 < c) (hd : 1 ≤ d x)
    (hw : Whole p c f D) {S : Circuit n} (hs : Paid D e K B a x S) :
    (S.length:ℝ) ≤ invoice p c B a e f x K ∧
    ((dagger S).length:ℝ) ≤ invoice p c B a e f x K := by sorry

theorem endpoint_price (c B a : ℝ) (e f x K : ℕ) :
    invoice 2 c B a e f x K = ((K*L x^e:ℕ):ℝ)*(1+c*(precision B a x:ℝ)^f) := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Growth
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The gate bound has the claimed dependence on the original
capacity and dimension. The polynomial degree and its coefficient do
not depend on the binary request, including at p=2. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open OriginalAlphabet.PulseAddress.Bank.All
open ExteriorFlow.Program.Machine (precision precisionFactor)
open HaarFinalParam (degree)
open PaddedPhysical (countPower)
open scoped Classical
variable {p c : ℝ} {x : ℕ}

def sizeFactor (x K : ℕ) : ℝ := max 1 ((K:ℝ)/(d x:ℝ))

theorem sizeFactor_one (x K : ℕ) : 1 ≤ sizeFactor x K := by sorry

theorem radius_eq (hd : 1 ≤ d x) (K : ℕ) :
    radius x K = sizeFactor x K * (4*(L x:ℝ)^degree countPower) := by sorry

def constant (p c B a : ℝ) (f : ℕ) : ℝ :=
  1+(4:ℝ)^⌈p-2⌉₊ * (c*(precisionFactor B a:ℝ)^f)

def exponent (p : ℝ) (e f : ℕ) := e + (degree countPower*⌈p-2⌉₊+f)

theorem invoice_bound (hp : 2 ≤ p) (hc : 0 < c) (hd : 1 ≤ d x)
    (B a : ℝ) (e f K : ℕ) :
    invoice p c B a e f x K ≤ (K:ℝ) * (sizeFactor x K)^(p-2) *
      (constant p c B a f * (L x:ℝ)^exponent p e f) := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Reference Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single generated implementation for all reference-controlled
lengths and set-zero states with the same binary request. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1650
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model (Bits Circuit Layout run dagger)
open Model.Generation (Uniform)
open Control (place)
open OriginalAlphabet.PulseAddress (accuracy)
open OriginalAlphabet.PulseAddress.Bank.All
open PaddedPhysical (SetZero countPower)
open ExteriorFlow.Program.Machine (wires compile Paid generated)
open HaarFinalParam (bits)
open SmallEraseTM (parameters)
open PulseGrid (evolutionReady)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {B a c p : ℝ} {f : ℕ} {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

theorem generated_joint (A C R : ℝ) (dual : Bool)
    (ha : (HaarFinalParam.power countPower:ℝ) ≤ a) (hB : 0 < B)
    (hw : MainSwap.Whole p c f D) :
    ∃ (e : ℕ) (Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Bank.All.width A C R B a dual z)),
      Uniform parameters _ Q ∧ Uniform parameters _ (fun z => dagger (Q z)) ∧
      ∀ {x K : ℕ}, evolutionReady a (accuracy B a) (L x) →
        1 ≤ d x → (d x:ℝ) ≤ Real.exp (a*L x) → (K:ℝ) ≤ Real.exp (a*L x) →
        2^bits (L x) countPower (d x) ≤ K →
        ∀ (h : ℕ) (i : Fin (digits A C x)) (u : Fin (outer R a dual x))
          {n m : ℕ} (E : Layout n (wires N A C R B a dual x K h) m),
          let S := place E (compile (B:=B) D K h i u (Q x))
          Paid D e K B a x S ∧
          ∀ {I : Type} [Fintype I] {tag : I → Bits m}, Function.Injective tag →
            ∀ (sectors : I → Sector a x K h) (ψ : ∀ t, (sectors t).State),
              (∀ t, SetZero (ψ t)) →
              let X := joint N B i u E tag sectors ψ false
              let Y := joint N B i u E tag sectors ψ true
              ‖X‖^2 = (∑ t, ‖ψ t‖^2) ∧
              ‖run S X - Y‖ ≤ Real.exp (-B*L x)*‖X‖ ∧
              ‖run (dagger S) Y - X‖ ≤ Real.exp (-B*L x)*‖X‖ := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Binary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary printing and error for the same dense circuit, including
reference storage. The only exchange input is the original hypothesis.
In particular, the gate bound uses the length of the actual output
list in both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8100
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1650
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model (Bits Circuit run dagger)
open Model.Generation (Uniform)
open Control (place flat)
open EffectiveLibraryBits (Fast)
open OriginalAlphabet.PulseAddress (accuracy)
open OriginalAlphabet.PulseAddress.Bank.All
open OriginalAlphabet.GridPrinter (fadd)
open PaddedPhysical (SetZero countPower)
open ExteriorFlow.Program.Machine (wires compile Paid)
open HaarFinalParam (bits)
open SmallEraseTM (parameters uniform_flat)
open PulseGrid (evolutionReady)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {B a p : ℝ}

theorem binary_joint (A C R : ℝ) (dual : Bool)
    (ha : (HaarFinalParam.power countPower:ℝ) ≤ a) (hB : 0 < B)
    (hp : 2 ≤ p) (hx : MainSwap.Hypothesis p) :
    ∃ (c : ℝ) (e f : ℕ) (N : ℕ → ℕ) (D : ∀ z, Circuit (N z))
      (Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Bank.All.width A C R B a dual z)),
      0 < c ∧ Fast N ∧ Uniform parameters _ D ∧
      Uniform parameters _ (fun z => dagger (D z)) ∧ MainSwap.Whole p c f D ∧
      Uniform parameters _ Q ∧ Uniform parameters _ (fun z => dagger (Q z)) ∧
      ∀ {X K H M : ℕ → ℕ}, Fast X → Fast K → (∀ z, 0 < K z) → Fast H → Fast M →
        ∀ {I : ∀ z, Fin (digits A C (X z))} {U : ∀ z, Fin (outer R a dual (X z))},
          Fast (fun z => (I z).val) → Fast (fun z => (U z).val) →
          let W := fun z => wires N A C R B a dual (X z) (K z) (H z)
          let E := fun z => flat (W z) (M z)
          let S := fun z => place (E z) (compile (B:=B) D (K z) (H z) (I z) (U z) (Q (X z)))
          Fast (fun z => W z + M z) ∧ Uniform parameters _ S ∧
          Uniform parameters _ (fun z => dagger (S z)) ∧
          ∀ z, evolutionReady a (accuracy B a) (L (X z)) →
            1 ≤ d (X z) → (d (X z):ℝ) ≤ Real.exp (a*L (X z)) →
            (K z:ℝ) ≤ Real.exp (a*L (X z)) → 2^bits (L (X z)) countPower (d (X z)) ≤ K z →
            Paid D e (K z) B a (X z) (S z) ∧
            ((S z).length:ℝ) ≤ invoice p c B a e f (X z) (K z) ∧
            ((dagger (S z)).length:ℝ) ≤ invoice p c B a e f (X z) (K z) ∧
            ((S z).length:ℝ) ≤ (K z:ℝ) * (sizeFactor (X z) (K z))^(p-2) *
              (constant p c B a f * (L (X z):ℝ)^exponent p e f) ∧
            ∀ {J : Type} [Fintype J] {tag : J → Bits (M z)}, Function.Injective tag →
              ∀ (sectors : J → Sector a (X z) (K z) (H z)) (ψ : ∀ t, (sectors t).State),
                (∀ t, SetZero (ψ t)) →
                let v := joint N B (I z) (U z) (E z) tag sectors ψ false
                let y := joint N B (I z) (U z) (E z) tag sectors ψ true
                ‖v‖^2 = (∑ t, ‖ψ t‖^2) ∧
                ‖run (S z) v - y‖ ≤ Real.exp (-B*L (X z))*‖v‖ ∧
                ‖run (dagger (S z)) y - v‖ ≤ Real.exp (-B*L (X z))*‖v‖ := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Flow Dock Output
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exchanging a legal pair of masked rows.  The same printed sequence is
used for every initial vector and every occupied length. The free gates
and the swap dimensions are accounted for before placing any assumption
on the cost of one swap. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 10800
set_option synthInstance.maxHeartbeats 395000
set_option synthInstance.maxSize 1900
noncomputable section
namespace FourierSchur.ExteriorFlow.Dock
open Model (Circuit dagger)
open NandCompiler (zeros)
open PulseSlot.Variable (Frame)
open PulseSlot.Variable.Physical.Prepare (branched sampledKey)
open ExteriorTint.Local (Sector)
open HaarLoops (States)
open OriginalAlphabet.RationalPair (library)
open OriginalAlphabet.PulseAddress.Bank.All
open Program.Machine (groups rank device precision wires compile Accurate domain fits)
open HaarFinalParam (bits)
open PaddedPhysical (countPower SetZero blockHamiltonian)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {A C R B a : ℝ} {dual : Bool} {x K k l : ℕ}
    {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

open Model.Generation (Uniform)
open SmallEraseTM (parameters)
open Program.Machine (Ledger Oracle generated_oracle precision_bounds)
open OriginalAlphabet.PulseAddress (accuracy)
open PulseGrid (evolutionReady)

theorem produced (A C R : ℝ) (dual : Bool)
    (ha : (HaarFinalParam.power countPower:ℝ) ≤ a) (hB : 0 < B)
    (horacle : Oracle D) :
    ∃ (e : ℕ) (Q : ∀ z, Circuit (width A C R B a dual z)),
      Uniform parameters _ Q ∧ Uniform parameters _ (fun z => dagger (Q z)) ∧
      ∀ {x K : ℕ} (hL : evolutionReady a (accuracy B a) (L x)),
        1 ≤ d x → (d x:ℝ) ≤ Real.exp (a*L x) → (K:ℝ) ≤ Real.exp (a*L x) →
        2^bits (L x) countPower (d x) ≤ K → ExteriorJoin.factor B a ≤ L x →
        ∀ (i : Fin (digits A C x)) (u : Fin (outer R a dual x)),
          Ledger D e K B a x
            (code (B:=B) D K (labels a x K) (copies B a x) i u (Q x)) ∧
          ∀ {k l : ℕ}, k ≤ d x*d x → l ≤ d x*d x →
          ∀ (c : PulseSlot.Variable.Frame (groups x K) (rank x K) K k) (f : PulseSlot.Variable.Frame (groups x K) (rank x K) K l)
            (ψ : States k l (2^groups x K) (2^rank x K)), SetZero ψ →
            let q := copies B a x
            let X : States k l (2^groups x K) (2^rank x K) → Model.Space (W N A C R B a dual x K (labels a x K) q) := fun ξ => branched (split_bits x K) (domain x K) hL.1 dual c f ξ a
              (zeros (spare N A C R B a dual x K q))
            let y := QueryPrecision.evolution (blockHamiltonian k l (2^groups x K*2^rank x K) dual)
              (2^groups x K*2^rank x K:ℕ) (angle i u) ψ
            let V := code (B:=B) D K (labels a x K) q i u (Q x)
            ‖Model.run V (X ψ)-X y‖ ≤ 3*Real.exp (-B*L x)*‖ψ‖ ∧
            ‖Model.run (dagger V) (X y)-X ψ‖ ≤ 3*Real.exp (-B*L x)*‖ψ‖ := by sorry

end FourierSchur.ExteriorFlow.Dock

end
end

-- Exterior Flow Orbit Total
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual elementary gate count after expanding every exchange sublist.
The exponent p=2 is permitted and cancels the capacity ratio. -/
set_option autoImplicit false
set_option maxHeartbeats 1660000
set_option maxRecDepth 7300
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange
open Model (Circuit dagger)
open QueryPhysical (Billed squares)
open MainSwap (library Whole surcharge surcharge_nonneg paid_cost)
open PulseSlot.Variable.Physical.Digit (request)
open PulseSlot.Variable.Physical.Digit.Unified (bitsAt scale Generated RealAction)
variable {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)}
  {n g t K M L e d : ℕ} {p C : ℝ} {U : Circuit n} {l : List ℕ}

theorem to_library (h : Billed (fixed D t) U g l) (hl : ∀ b ∈ l, 2 ≤ b) :
    Billed (library D t 0) U g l := by sorry

theorem Manifest.raw (h : Manifest D t g (limit K M L e) U)
    (hp : 2 ≤ p) (hc : 0 < C) (hd : Whole p C d D) :
    (U.length:ℝ) ≤ (g:ℝ) + (g:ℝ) * (limit K M L e ^ (p-2) * surcharge C d t 0) := by sorry

theorem Manifest.total (h : Manifest D (t*L) (K*L^e) (limit K M L e) U)
    (hp : 2 ≤ p) (hc : 0 < C) (hd : Whole p C d D) (hl : 1 ≤ L) :
    (U.length:ℝ) ≤ K * max 1 ((K:ℝ)/M) ^ (p-2) *
      ((1+C*(t:ℝ)^d) * (L:ℝ)^(e + (e*⌈p-2⌉₊+d))) := by sorry

theorem expanded {A : ℝ} (hA : 0 < A) (H : ℝ) (r : ℕ) (hp : 2 ≤ p) (h : Book p) :
    ∃ (L₀ e t a : ℕ) (J : ℝ) (w : ℕ → ℕ) (D : ∀ z, Circuit (w z))
      (V : ℕ → Σ n, Circuit n),
      0 < t ∧ 0 < J ∧ Generated V ∧ Generated (fun z => ⟨w z,D z⟩) ∧
      ∀ L K j M : ℕ, L₀ ≤ L → 0 < K → 0 < j → j ≤ M →
        (K:ℝ) ≤ Real.exp (H*L) → (M:ℝ) ≤ Real.exp (H*L) →
        let U := (V (request (scale H*L) K M j)).2
        Manifest D (t*L) (K*L^e) (limit K M L e) U ∧
        RealAction U (bitsAt A r (scale H)*L) K j M (Real.exp (-A*L)) ∧
        (U.length:ℝ) ≤ K * max 1 ((K:ℝ)/M) ^ (p-2) * (J * (L:ℝ)^a) ∧
        (dagger U).length = U.length := by sorry

end FourierSchur.ExteriorFlow.Exchange

end
end
