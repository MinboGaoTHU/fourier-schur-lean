import FourierSchur.CircuitAssembly.DyadicBinary
import FourierSchur.PulseCircuits.RegisterLoadingCut
import FourierSchur.CircuitAssembly.Ticket
import FourierSchur.ExteriorPowers.ExteriorFlowDenseMachine
import FourierSchur.Interactions.PriceChecked
import FourierSchur.ExteriorPowers.ExteriorFlowDockCode
import FourierSchur.CollectiveSwaps.Reduction
import FourierSchur.CollectiveSwaps.WideOutput

-- Main Physical Supply
section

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
    Printed V ∧ ∃ t K : ℕ, 2 ≤ t ∧ registered s V G t K := by
  obtain ⟨l,t,ht,hp⟩ := polynomial_rates G G
  refine ⟨hs.1,t,max l (max (floorLevel 1 10 growthRate)
    (QueryPulseThreshold.threshold ((1:ℝ)+4+6) 1 10)),ht,?_⟩
  intro N hn
  obtain ⟨hn',hmax⟩ := max_le_iff.mp hn
  obtain ⟨hr,hT⟩ := max_le_iff.mp hmax
  refine ⟨(hp N hn').2.1,?_⟩
  intro M D hm hd hM hD
  have he : Real.exp N ≤ Real.exp (growthRate*N) :=
    Real.exp_le_exp.mpr (le_mul_of_one_le_left (Nat.cast_nonneg N) growth_one)
  exact hs.installed hT ⟨hr,hd,hD.trans he,hM.trans he⟩ hm

theorem registered.run (hs : registered s V G t K)
    (ht : Ordered V T t K e) (hn : K ≤ L^2) (hz : OnClock L z) :
    ∃ l, TransformReduction.actual V (interpret T) (atAddress (market s) L z) L e z l :=
  admits.local_run hs ht.layer hn hz

end FourierSchur.MainPhysical

end
end

-- Exterior Tint Invoice
section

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
    ((dagger S).length:ℝ) ≤ invoice p c B a e f x K := by
  rw [Model.dagger_cost,and_self]
  obtain ⟨g,cs,hg,hl,hb,h₀,_,_⟩ := hs
  have hr : ∀ r ∈ cs, (r:ℝ) ≤ radius x K := by
    intro r h
    unfold radius
    apply (le_div_iff₀ (show (0:ℝ) < d x by exact_mod_cast hd)).mpr
    rw [mul_comm]
    exact_mod_cast hb r h
  have hu := paid_cost hp hc hw h₀ hr
  unfold surcharge at hu
  rw [pow_zero,one_mul] at hu
  have hr₀ : 0 ≤ radius x K := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold invoice
  rw [mul_add,mul_one]
  exact hu.trans (add_le_add (Nat.cast_le.mpr hg)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)))

theorem endpoint_price (c B a : ℝ) (e f x K : ℕ) :
    invoice 2 c B a e f x K = ((K*L x^e:ℕ):ℝ)*(1+c*(precision B a x:ℝ)^f) := by
  rw [invoice,sub_self,Real.rpow_zero,one_mul]

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Growth
section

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

theorem sizeFactor_one (x K : ℕ) : 1 ≤ sizeFactor x K := le_max_left _ _

theorem radius_eq (hd : 1 ≤ d x) (K : ℕ) :
    radius x K = sizeFactor x K * (4*(L x:ℝ)^degree countPower) := by
  have hp : (0:ℝ) < d x := by exact_mod_cast hd
  unfold radius sizeFactor
  rcases le_total K (d x) with h|h
  · have h' : (K:ℝ)/(d x:ℝ) ≤ 1 := (div_le_iff₀ hp).mpr (by
      rw [one_mul]
      exact_mod_cast h)
    rw [max_eq_left h,max_eq_left h']
    push_cast
    field_simp <;> ring
  have h' : 1 ≤ (K:ℝ)/(d x:ℝ) := (le_div_iff₀ hp).mpr (by
    rw [one_mul]
    exact_mod_cast h)
  rw [max_eq_right h,max_eq_right h']
  push_cast
  ring

def constant (p c B a : ℝ) (f : ℕ) : ℝ :=
  1+(4:ℝ)^⌈p-2⌉₊ * (c*(precisionFactor B a:ℝ)^f)

def exponent (p : ℝ) (e f : ℕ) := e + (degree countPower*⌈p-2⌉₊+f)

theorem invoice_bound (hp : 2 ≤ p) (hc : 0 < c) (hd : 1 ≤ d x)
    (B a : ℝ) (e f K : ℕ) :
    invoice p c B a e f x K ≤ (K:ℝ) * (sizeFactor x K)^(p-2) *
      (constant p c B a f * (L x:ℝ)^exponent p e f) := by
  let H := 4*(L x:ℝ)^degree countPower
  let T := sizeFactor x K
  let t := ⌈p-2⌉₊
  have hL : (1:ℝ) ≤ L x := by exact_mod_cast (show 1 ≤ L x from Nat.succ_pos _)
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL)
  have hT : 1 ≤ T := sizeFactor_one _ _
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hs : 1 ≤ T^(p-2) := Real.one_le_rpow hT (sub_nonneg.mpr hp)
  have hv : 1 ≤ T^(p-2) * (L x:ℝ)^(degree countPower*t+f) :=
    one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ hL)
  have hh : H^(p-2) ≤ H^t := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hH (Nat.le_ceil _)
  have hi : (radius x K)^(p-2) ≤ T^(p-2)*H^t := by
    rw [radius_eq hd,Real.mul_rpow hT₀ (zero_le_one.trans hH)]
    exact mul_le_mul_of_nonneg_left hh (zero_le_one.trans hs)
  unfold invoice
  refine (mul_le_mul_of_nonneg_left
    (add_le_add hv (mul_le_mul_of_nonneg_right hi (by positivity)))
    (Nat.cast_nonneg _)).trans_eq ?_
  unfold H T t precision constant exponent
  push_cast
  simp only [mul_pow,pow_add,pow_mul]
  ring

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Reference Run
section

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
              ‖run (dagger S) Y - X‖ ≤ Real.exp (-B*L x)*‖X‖ := by
  obtain ⟨e,Q,hq,hq',h⟩ := generated A C R dual ha hB hw
  refine ⟨e,Q,hq,hq',?_⟩
  intro x K hL hd hd' hK hs r i u n m E S
  obtain ⟨hp,hc⟩ := h hL hd hd' hK hs r i u
  refine ⟨reference_paid E hp,?_⟩
  intro I hI tag hi sectors ψ hψ
  exact joint_error hc E hi sectors ψ hψ

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Binary
section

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
                ‖run (dagger (S z)) y - v‖ ≤ Real.exp (-B*L (X z))*‖v‖ := by
  obtain ⟨c,f,N,D,hc,hN,hD,hD',hw⟩ := MainSwap.whole_book hp hx
  obtain ⟨e,Q,hq,hq',h⟩ := generated_joint A C R dual ha hB hw
  refine ⟨c,e,f,N,D,Q,hc,hN,hD,hD',hw,hq,hq',?_⟩
  intro X K H M hX hK hK₁ hH hM I U hI hU W E S
  obtain ⟨hW,hV,_⟩ :=
    ExteriorFlow.Program.Machine.print (I:=I) (U:=U) hq hN hD hX hK hK₁ hH hI hU
  have hs : Uniform parameters _ S := uniform_flat hV M (fadd hW hM)
  refine ⟨fadd hW hM,hs,TMAdjoint.uniform_dagger hs,?_⟩
  intro z hL hd hd' hk hs'
  obtain ⟨hpaid,herr⟩ := h hL hd hd' hk hs' (H z) (I z) (U z) (E z)
  obtain ⟨hf,hb⟩ := issued_price hp hc hd hw hpaid
  exact ⟨hpaid,hf,hb,hf.trans (invoice_bound hp hc hd B a e f (K z)),herr⟩

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Flow Dock Output
section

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
            ‖Model.run (dagger V) (X y)-X ψ‖ ≤ 3*Real.exp (-B*L x)*‖ψ‖ := by
  obtain ⟨e,Q,hq,hq',hh⟩ := generated_oracle A C R dual ha hB horacle
  refine ⟨max e 16+1,Q,hq,hq',?_⟩
  intro x K hL hd hd' hk hs ht i u
  have hc := (precision_bounds hL ha hB hd' hk).2.2.2.2
  obtain ⟨hcost,haccurate⟩ := hh hL hd hd' hk hs (labels a x K) i u
  refine ⟨ledger hL.1 hs hc ht hcost,?_⟩
  intro k l h₀ h₁ c f ψ hψ
  exact action hL.1 hs hk haccurate h₀ h₁ c f ψ hψ

end FourierSchur.ExteriorFlow.Dock

end
end

-- Exterior Flow Orbit Total
section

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
    Billed (library D t 0) U g l := by
  induction h with
  | gates => exact .gates _
  | @call b F h =>
    have hb := hl b List.mem_cons_self
    exact .call ⟨t,le_rfl,h.1,by omega,h.2.1,0,le_rfl,h.2.2⟩
  | seq _ _ hi hj =>
    exact (hi (fun b hb => hl b (List.mem_append.mpr (.inl hb)))).seq
      (hj (fun b hb => hl b (List.mem_append.mpr (.inr hb))))

theorem Manifest.raw (h : Manifest D t g (limit K M L e) U)
    (hp : 2 ≤ p) (hc : 0 < C) (hd : Whole p C d D) :
    (U.length:ℝ) ≤ (g:ℝ) + (g:ℝ) * (limit K M L e ^ (p-2) * surcharge C d t 0) := by
  obtain ⟨f,hf,l,hs,hb,_,_,_,he⟩ := h
  have hu := to_library hb (fun b h => (he b h).1)
  have hn : 0 ≤ limit K M L e := by unfold limit;positivity
  exact (paid_cost hp hc hd hu (fun b h => (he b h).2.1)).trans
    (add_le_add (Nat.cast_le.mpr hf) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hs) (mul_nonneg (Real.rpow_nonneg hn _) (surcharge_nonneg hc _ _ _))))

theorem Manifest.total (h : Manifest D (t*L) (K*L^e) (limit K M L e) U)
    (hp : 2 ≤ p) (hc : 0 < C) (hd : Whole p C d D) (hl : 1 ≤ L) :
    (U.length:ℝ) ≤ K * max 1 ((K:ℝ)/M) ^ (p-2) *
      ((1+C*(t:ℝ)^d) * (L:ℝ)^(e + (e*⌈p-2⌉₊+d))) := by
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hl
  have hu : 1 ≤ max 1 ((K:ℝ)/M) := le_max_left ..
  have hs : (1:ℝ) ≤ (L:ℝ)^e := one_le_pow₀ hl'
  have he : ((L:ℝ)^e)^(p-2) ≤ ((L:ℝ)^e)^⌈p-2⌉₊ := by
    rw [← Real.rpow_natCast ((L:ℝ)^e)]
    exact Real.rpow_le_rpow_of_exponent_le hs (Nat.le_ceil _)
  have hm := Real.one_le_rpow hu (sub_nonneg.mpr hp)
  have h₁ : 1 ≤ max 1 ((K:ℝ)/M) ^ (p-2) * (L:ℝ)^(e*⌈p-2⌉₊+d) :=
    one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ hl')
  refine (h.raw hp hc hd).trans ?_
  simp only [limit,surcharge,pow_zero,one_mul,Nat.cast_mul,Nat.cast_pow,mul_pow]
  rw [Real.mul_rpow (by positivity) (by positivity)]
  have h₂ := mul_le_mul_of_nonneg_left he (show 0 ≤ max 1 ((K:ℝ)/M) ^ (p-2) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ C*((t:ℝ)^d*(L:ℝ)^d) by positivity)
  refine (add_le_add (le_mul_of_one_le_right (by positivity) h₁)
    (mul_le_mul_of_nonneg_left h₃ (by positivity))).trans_eq ?_
  simp only [pow_add,pow_mul]
  ring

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
        (dagger U).length = U.length := by
  obtain ⟨C,d,_,w,D,hc,hw,_,hd,hd',he,_⟩ := h
  obtain ⟨L₀,e,t,ht,h⟩ := proposition_I_1 A H r hA
  obtain ⟨V,hv,_,hV⟩ := h D hw hd
  refine ⟨max 1 L₀,e,t,e+(e*⌈p-2⌉₊+d),1+C*(t:ℝ)^d,w,D,V,ht,by positivity,
    hv,⟨hw,hd,hd'⟩,?_⟩
  intro L K j M hl hk hj hm hK hM U
  obtain ⟨hl₁,hl₀⟩ := max_le_iff.mp hl
  obtain ⟨hmf,ha⟩ := hV L K j M hl₀ hk hj hm hK hM
    (fun b hb hh => (he b _ (by omega) (Nat.mul_pos ht hl₁) hh).2)
  exact ⟨hmf,ha,hmf.total hp hc he hl₁,Model.dagger_cost U⟩

end FourierSchur.ExteriorFlow.Exchange

end
end
