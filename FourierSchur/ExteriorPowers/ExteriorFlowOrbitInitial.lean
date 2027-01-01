import FourierSchur.CollectiveSwaps.WideBranches
import FourierSchur.MainResults.Theorem
import FourierSchur.ExteriorPowers.ExteriorSparseCoherent
import FourierSchur.CircuitAssembly.Constant

-- Exterior Flow Orbit Initial
section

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

theorem initial : ∃ P Q : Polynomial ℕ, Narrow psRoot P ∧ Rate 6 psRoot Q := by
  obtain ⟨P,hP⟩ := root_narrow
  obtain ⟨Q,hQ⟩ := MainInstall.Ticket.leaf_length
  refine ⟨P,P+Q,hP,?_⟩
  intro i q hi hq
  let R := Nat.clog 2 (2*i*q)
  have hh : 2*i*q ≤ 2^R := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
  have ht : i ≤ 2^(2*R) :=
    (show i ≤ 2*i*q from (show i ≤ 2*i by omega).trans
      (Nat.le_mul_of_pos_right _ (by omega))).trans
      (hh.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hu : q ≤ 2^(3*R+8) :=
    (Nat.le_mul_of_pos_left q (by omega : 0<2*i)).trans
      (hh.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hl : (psRoot (i,i,q)).length ≤ i^4*Q.eval R := by
    rw [psRoot,MainTensor.cast_length]
    case e => exact SmallUniform.psRootWidth _
    exact hQ hi hq ht hu
  have hw : psRootExtra (i,i,q) ≤ i^4*P.eval R :=
    (hP.tape i q hi hq).trans (Nat.mul_le_mul_right _ (le_self_pow₀ (by omega) (by decide)))
  have he : psRootExtra (i,i,q)+(psRoot (i,i,q)).length ≤ i^4*(P+Q).eval R := by
    rw [Polynomial.eval_add,Nat.mul_add]
    exact Nat.add_le_add hw hl
  rw [Recursion.weight_full (by norm_num : (0:ℝ)<6),
    show ((2:ℝ)+6)/2 = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact_mod_cast he

theorem first_book {u : ℝ} (hτ : Rank.omega < 2+u) (k : ℕ) :
    Book (2+MainPhysical.Improve.step u k 6) := by
  obtain ⟨_,_,hU,hr⟩ := initial
  exact improve hτ k (by norm_num) hU hr

end FourierSchur.ExteriorFlow.Exchange

end
end

-- Exterior Tint Dock Actual
section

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
            Coherent N (K z) B hL.1 (I z) (U z) (S z) := by
  obtain ⟨c,f,N,D,hc,hN,hD,hD',hw⟩ := MainSwap.whole_book hp hx
  obtain ⟨e,Q,hq,hq',h⟩ := produced A C R dual ha hB (oracle_of_whole hw)
  refine ⟨c,e,f,N,D,Q,hc,hN,hD,hD',hw,hq,hq',?_⟩
  intro X K M hX hK hK₁ hM I U hI hU E S
  obtain ⟨hW,hV,_⟩ := print_binary (I:=I) (U:=U) hq hN hD hX hK hK₁
    (labels_fast a hX hK) hI hU
  have hs : Uniform parameters _ S := uniform_flat hV M (fadd hW hM)
  refine ⟨fadd hW hM,hs,TMAdjoint.uniform_dagger hs,?_⟩
  intro z hL hd hd' hk hsize ht
  obtain ⟨hpaid,herr⟩ := h hL hd hd' hk hsize ht (I z) (U z)
  have hb := reference_paid (E z) hpaid.paid
  obtain ⟨hf,hg⟩ := issued_price hp hc hd hw hb
  have hr := invoice_bound hp hc hd B a e f (K z)
  refine ⟨hb,hf.trans hr,hg.trans hr,?_⟩
  exact coherent (fun r => (herr r.hk r.hl r.c r.f r.ψ r.zero).1) (M z)

end FourierSchur.ExteriorFlow.Dock

end
end
