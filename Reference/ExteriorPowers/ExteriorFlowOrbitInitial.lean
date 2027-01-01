import Reference.CollectiveSwaps.WideBranches
import Reference.MainResults.Theorem
import Reference.ExteriorPowers.ExteriorSparseCoherent
import Reference.CircuitAssembly.Constant

-- Exterior Flow Orbit Initial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The explicit four-power Fourier circuit is the first uniform
family. This also produces an unconditional improved exchange printer. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7100
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange
open MainInstall.Recursive (Narrow Rate root_narrow)
open SmallUniform (psRoot psRootExtra)
open MainPhysical.Improve (step)

theorem initial : ∃ P Q : Polynomial ℕ, Narrow psRoot P ∧ Rate 6 psRoot Q := by sorry

theorem first_book {u : ℝ} (hτ : Rank.omega < 2+u) (k : ℕ) :
    Book (2+MainPhysical.Improve.step u k 6) := by sorry

end FourierSchur.ExteriorFlow.Exchange

end
end

-- Exterior Tint Dock Actual
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The printed initialized circuit satisfies a relative error estimate
for coherent input with no extra multiplicative seed or reference cost.
The power of the size ratio is exactly p-2, including p=2. -/
set_option autoImplicit false
set_option maxHeartbeats 246000
set_option maxRecDepth 10400
set_option synthInstance.maxHeartbeats 395000
set_option synthInstance.maxSize 2100
noncomputable section
namespace FourierSchur.ExteriorFlow.Dock
open Model (Circuit dagger)
open Control (flat place)
open Model.Generation (Uniform)
open SmallEraseTM (parameters uniform_flat)
open EffectiveLibraryBits (Fast)
open OriginalAlphabet.PulseAddress.Bank.All
open OriginalAlphabet.PulseAddress (accuracy)
open OriginalAlphabet.GridPrinter (fadd)
open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open ExteriorTint.Local (reference_paid issued_price invoice_bound sizeFactor constant exponent)
open Program.Machine (Paid oracle_of_whole)
open PulseGrid (evolutionReady)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {B a p : ℝ}

attribute [local irreducible] Coherent Paid Fast Uniform digits outer width labels copies L d
attribute [local irreducible] Program.Machine.rank HaarFinalParam.bits Nat.clog Moments.groupBits
theorem binary_prepared (A C R : ℝ) (dual : Bool)
    (ha : (HaarFinalParam.power countPower:ℝ) ≤ a) (hB : 0 < B)
    (hp : 2 ≤ p) (hx : MainSwap.Hypothesis p) :
    ∃ (c : ℝ) (e f : ℕ) (N : ℕ → ℕ) (D : ∀ z, Circuit (N z))
      (Q : ∀ z, Circuit (width A C R B a dual z)),
      0 < c ∧ Fast N ∧ Uniform parameters _ D ∧
      Uniform parameters _ (fun z => dagger (D z)) ∧ MainSwap.Whole p c f D ∧
      Uniform parameters _ Q ∧ Uniform parameters _ (fun z => dagger (Q z)) ∧
      ∀ {X K M : ℕ → ℕ}, Fast X → Fast K → (∀ z, 0 < K z) → Fast M →
        ∀ {I : ∀ z, Fin (digits A C (X z))} {U : ∀ z, Fin (outer R a dual (X z))},
          Fast (fun z => (I z).val) → Fast (fun z => (U z).val) →
          let E := fun z => flat (spanAt N A C R B a dual (X z) (K z)) (M z)
          let S := fun z => place (E z) (code (B:=B) D (K z) (labels a (X z) (K z))
            (copies B a (X z)) (I z) (U z) (Q (X z)))
          Fast (fun z => spanAt N A C R B a dual (X z) (K z) + M z) ∧
          Uniform parameters _ S ∧ Uniform parameters _ (fun z => dagger (S z)) ∧
          ∀ z (hL : evolutionReady a (accuracy B a) (L (X z))),
            1 ≤ d (X z) → (d (X z):ℝ) ≤ Real.exp (a*L (X z)) →
            (K z:ℝ) ≤ Real.exp (a*L (X z)) → 2^bits (L (X z)) countPower (d (X z)) ≤ K z →
            ExteriorJoin.factor B a ≤ L (X z) →
            Paid D e (K z) B a (X z) (S z) ∧
            ((S z).length:ℝ) ≤ (K z:ℝ) * (sizeFactor (X z) (K z))^(p-2) *
              (constant p c B a f * (L (X z):ℝ)^exponent p e f) ∧
            ((dagger (S z)).length:ℝ) ≤ (K z:ℝ) * (sizeFactor (X z) (K z))^(p-2) *
              (constant p c B a f * (L (X z):ℝ)^exponent p e f) ∧
            Coherent N (K z) B hL.1 (I z) (U z) (S z) := by sorry

end FourierSchur.ExteriorFlow.Dock

end
end
