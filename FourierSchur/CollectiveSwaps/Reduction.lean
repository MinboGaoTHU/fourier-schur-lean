import FourierSchur.CollectiveSwaps.DenseError
import FourierSchur.ExteriorPowers.ExteriorTintPlace
import FourierSchur.ExteriorPowers.ExteriorFlowClockedError
import FourierSchur.ExteriorPowers.ExteriorFlowDockActive
import FourierSchur.CollectiveSwaps.WideOutput
import FourierSchur.Recursion.MarketByCapInduct
import FourierSchur.ExteriorPowers.ExteriorFlowDockCode

-- Exterior Flow Fixed Scale
section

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

theorem multiplier_pos (A : ℝ) (r : ℕ) (a : ℝ) : 0 < multiplier A r a := by
  unfold multiplier precisionFactor
  omega

theorem Serves.at_request (h : Serves D A r a e V) (hA : 0 ≤ A)
    (ha : (power countPower:ℝ) ≤ a) (hl : 1 ≤ L) (hL : threshold A r a ≤ L)
    (hk : 0 < K) (hj : 0 < j) (hjm : j ≤ M)
    (hu : (K:ℝ) ≤ Real.exp (a*L)) (hm : (M:ℝ) ≤ Real.exp (a*L))
    (hd : 2^bits L countPower M ≤ K) (hr : Ready D (multiplier A r a*L)) :
    let S := (V (request L K M j)).2
    nativeWorks S (bitsAt A r L) K j M (precisionAt A r L) ∧
      Charged D (multiplier A r a*L) (K*L^e) (limit K M L e) S := by
  let z := request L K M j
  obtain ⟨hh,hm',hk',hj'⟩ := unpack_key hl hk hjm
  change height z = L at hh
  change ambient z = M at hm'
  change sites z = K at hk'
  change cutoff z = j at hj'
  have hz : Zone A r a z := zone hA ha (by rw [hh]; exact hL)
    (by rw [hm']; exact hj.trans_le hjm) (by rw [hh,hm']; exact hm)
    (by rw [hk',hh]; exact hu) (by rw [hh,hm',hk']; exact hd)
  have ht : time A r a z = multiplier A r a*L :=
    congrArg (multiplier A r a * ·) hh
  have h₀ := h z hz (by rw [ht]; exact hr)
  rw [ht,PulseSlot.Variable.Physical.Query.Wire.precision,hh,hm',hk',hj'] at h₀
  exact h₀

theorem limit_mono {u v : ℕ} (K M : ℕ) (h : L^e ≤ u^v) :
    limit K M L e ≤ limit K M u v :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (le_max_of_le_left zero_le_one)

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
      RealAction S (bitsAt A r (scale C)*L) K j M (Real.exp (-A*L)) := by
  intro S
  let H := scale C*L
  have hs : L ≤ H := scale_level C L
  have hn : 1 ≤ H := (Nat.succ_pos _).trans_le (hl.trans hs)
  have h₀ := scale_exponent C L
  have h₁ := h₀.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ha₁ (Nat.cast_nonneg H)))
  rw [Nat.mul_assoc] at hr
  obtain ⟨hnative,hc⟩ := h.at_request hA.le ha hn (hL.trans hs) hk hj hjm
    (hu.trans h₁) (hm.trans h₁) hd hr
  have he : H^e ≤ L^(2*e) := by
    rw [pow_mul,sq]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hl) e
  rw [Nat.mul_assoc,← linear_time]
  refine ⟨hc.weaken (Nat.mul_le_mul_left _ he) (limit_mono _ _ he),?_⟩
  refine real_reference hnative (hj.trans_le hjm) (Real.exp_pos _).le ?_
  have herr := precise (A:=A) (r:=r) (ht.trans hs) (hu.trans h₀)
    ((Nat.cast_le.mpr hjm).trans (hm.trans h₀)) hk (hj.trans_le hjm)
  exact herr.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hs) (neg_nonpos.mpr hA.le)))

end FourierSchur.ExteriorFlow.Exchange

end
end

-- Recursive Compiler Market Broad Source
section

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
      Wide.Source V (fun l => library (fun z => (Y z).2) (l^3) 0) t K (p-2) (3*d+1) := by
  obtain ⟨C,d,W,D,hC,hw,hw₁,hd,hd',whole⟩ := positive_book hp hyp
  obtain ⟨V,t,K,hg,ht,hp₀⟩ := Dense.physical hw hd (oracle_of_whole whole) 0
  let l := max 10 (max t 40)
  have hl : 10 ≤ l := le_max_left _ _
  have hs := (hp₀.raise (show t≤l by unfold l;omega)).source hC whole (by omega)
  obtain ⟨u,hu,ht₀,_,hr,_⟩ := Wide.raw_installed hl hg (printed 1)
    (Wide.connected (Wide.loader_raise normal (by unfold l;omega)))
  let H := max (max (max RegisterLoading.Device.minimum (InteractionLayerNext.Slot.bits 1)) CircuitPrinter.phaseCeiling)
    (max Wide.minimum (max K ⌈(22:ℝ)^0*C⌉₊))
  refine ⟨fun z => ⟨W z,D z⟩,_,V,l,H,CircuitPrinter.rank (l+17),d,C,⟨hw,hd,hd'⟩,ht₀,hg,hC,whole,?_,?_⟩
  · exact fun N hn => hr N ((le_max_left _ _).trans hn)
  · exact fun N hn hK => hs N hn ((le_max_right _ _).trans hK)

end FourierSchur.MainSwap

end
end

-- Main Swap Dense Native
section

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
    ∃ t : ℕ, Wide.Fits V t initial 0 := by
  obtain ⟨v,hu'⟩ := Limits.span_cost zero_le_one 10 growthRate h
  refine ⟨v,?_⟩
  intro L hl hi u j B hj hj' hu ha hb hr
  have h₀ : 240 ≤ L^2 := (show 240 ≤ L by omega).trans
    (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) L)
  have hs := (Ratio.large h₀ (hj.trans_le hj') ha hr).2.2.2.2.1
  let z := rawKey L u j B
  have h₁ : 1 ≤ L := by omega
  have h₂ : 1 ≤ L^2 := Nat.one_le_pow 2 L h₁
  have h₃ : L ≤ L^2 := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) L
  have h₄ : 0 < u := lt_of_le_of_lt (Nat.zero_le _) hs

  obtain ⟨hh,hd,hk,hc⟩ := unpack_key h₂ h₄ hj'
  change height z = L^2 at hh
  change ambient z = B at hd
  change sites z = u at hk
  change cutoff z = j at hc
  have hg : ((L^2:ℕ):ℝ) ≤ growthRate*((L^2:ℕ):ℝ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) growth_one
  obtain ⟨ht,_⟩ := max_le_iff.mp hi
  have hz : Zone 1 10 growthRate z := by
    apply zone zero_le_one le_rfl
    · rw [hh]
      exact ht.trans h₃
    · rw [hd]
      exact hj.trans_le hj'
    · rw [hh,hd]
      exact hb.trans (Real.exp_le_exp.mpr hg)
    · rw [hh,hk]
      exact hu.trans (Real.exp_le_exp.mpr ((Nat.cast_le.mpr h₃).trans hg))
    rw [hh,hk,hd]
    exact hs.le

  rw [hv]
  exact (hu' z hz).trans_eq (by rw [hk,hh])

end FourierSchur.MainSwap.Dense

namespace FourierSchur.MainSwap.Direct
open Model
open TransformReduction (Machine)
open ExteriorFlow.Exchange (Book)
open ExteriorFlow.Program.Machine (oracle_of_whole)
open PulseSlot.Variable.Physical.Digit.Unified (growthRate)

theorem native_source {p : ℝ} (h : Book p) :
    ∃ (C : ℝ) (d : ℕ) (w : ℕ → ℕ) (D : ∀ z, Circuit (w z)) (V : Machine) (t K : ℕ),
      0 < C ∧ Whole p C d D ∧ InteractionLayerNext.Printed V ∧ 10 ≤ t ∧ Native V D 0 t K := by
  obtain ⟨C,d,P,w,D,hC,hw,_,hu,_,hd,hp⟩ := h
  obtain ⟨V,e,_,hg,hv,h⟩ :=
    Dense.run_with_width zero_le_one 10 (a:=growthRate) le_rfl hw hu (oracle_of_whole hd)
  obtain ⟨_,hc⟩ := Dense.compact_output (V:=V) P hp hv
  obtain ⟨T,t,K,hg',ht,hT⟩ := Wide.native (Dense.large h 0 0) hc hg
  exact ⟨C,d,w,D,T,t,K,hC,hd,hg',ht,hT⟩

end FourierSchur.MainSwap.Direct

end
end

-- Exterior Flow Reduction
section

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

theorem deploy_generated (hs : Generated S) (hw : Generated W) : Generated (deploy S W) :=
  choose_generated hs.1 hw.1 hs.2.1 hw.2.1

theorem at_request (S W : ℕ → Σ n, Circuit n)
    (hl : 1 ≤ L) (hk : 0 < K) (hj : j ≤ M) :
    deploy S W (request L K M j) =
      if K < 2^bits L countPower M then S (request L K M j) else W (request L K M j) := by
  by_cases h : K < 2^bits L countPower M
  · rw [if_pos h]
    exact choose_sparse (fun z => (S z).2) (fun z => (W z).2) hl hk hj h
  · rw [if_neg h]
    exact choose_dense (fun z => (S z).2) (fun z => (W z).2) hl hk hj (le_of_not_gt h)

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
            RealAction U (bitsAt A r (scale C)*L) K j M (Real.exp (-A*L)) := by
  let a := max 1 (power countPower:ℝ)
  have ha : (power countPower:ℝ) ≤ a := le_max_right _ _
  have ha₁ : 1 ≤ a := le_max_left _ _
  obtain ⟨S,L₀,u,hs,_,sparse⟩ := Program.sparse_whole A C r hA
  obtain ⟨v,dense⟩ := series hA.le r ha
  let e := max u (2*v)
  let t := multiplier A r a * scale C
  let H := MainSwap.Dense.threshold A r a
  let T := QueryPulseThreshold.threshold (A+4+6) 1 r
  refine ⟨max (max L₀ (scale C)) (max H T),e,t,
    Nat.mul_pos (multiplier_pos ..) (Nat.succ_pos _),?_⟩
  intro N D hn hd
  obtain ⟨W,hw,hh⟩ := dense D hn hd
  have hg := deploy_generated hs hw
  refine ⟨deploy S W,hg,?_,?_⟩
  · intro F U M J hF hU hM hJ
    exact PulseSlot.Variable.Physical.Digit.Unified.pull hg (fmul (fast_const (scale C)) hF) hU hM hJ
  intro L K j M hL hk hj hjm hu hm hr
  rw [max_le_iff,max_le_iff,max_le_iff] at hL
  have hl : 1 ≤ L := (Nat.succ_pos _).trans_le hL.1.2
  have hn' : 1 ≤ scale C*L := hl.trans (scale_level C L)
  rw [at_request S W hn' hk hjm]
  by_cases h : K < 2^bits (scale C*L) countPower M
  · rw [if_pos h]
    obtain ⟨hc,_,hact⟩ := sparse L K j M hL.1.1 hk hj hjm hu hm h.le
    have hlen := (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hc)
    refine ⟨Charged.manifest (Charged.ordinary (hlen.trans ?_)),hact⟩
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (le_max_left ..))
  · rw [if_neg h]
    obtain ⟨hc,hact⟩ := hh.scaled hA ha ha₁ hL.1.2 hL.2.1 hL.2.2 hk hj hjm hu hm
      (le_of_not_gt h) hr
    have he : L^(2*v) ≤ L^e := Nat.pow_le_pow_right hl (le_max_right ..)
    exact ⟨(hc.weaken (Nat.mul_le_mul_left _ he) (limit_mono K M he)).manifest,hact⟩

end FourierSchur.ExteriorFlow.Exchange

end
end

-- Recursive Compiler Market Exact Mask
section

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
    onlyAt D (ExteriorFlow.Program.Machine.precision B a x) (ExteriorFlow.Program.Machine.key B a x k) = D (ExteriorFlow.Program.Machine.key B a x k) := by
  unfold onlyAt ExteriorFlow.Program.Machine.key
  rw [Nat.unpair_pair, if_pos rfl]

def fixed (D : ∀ z, Circuit (N z)) (A : ℝ) (r : ℕ) (a : ℝ) (z : ℕ) :=
  onlyAt D (ExteriorFlow.Program.Machine.precision (target A r) a (X z))

theorem bank_pair (A : ℝ) (r : ℕ) (b : Bool)
    (ha : (power countPower:ℝ) ≤ a) (ht : 0 < target A r) (h : Oracle D) :
    ∃ (e : ℕ) (Q : Table A r a b), Uniform parameters (bank A r a b) Q ∧
      ∀ z, Zone A r a z → Window D e Q z ∧ Window (fixed D A r a z) e Q z := by
  obtain ⟨e,Q,hq,_,hh⟩ := generated_table (budget A r) 1 (fanAccuracy A r) b ha ht
  refine ⟨e,Q,hq,?_⟩
  intro z hz
  have aux (F : ∀ z, Circuit (N z))
      (hf : F (ExteriorFlow.Program.Machine.key (target A r) a (X z) (sites z)) = D (ExteriorFlow.Program.Machine.key (target A r) a (X z) (sites z))) :
      Window F e Q z := by
    intro i u
    obtain ⟨hb,hc⟩ := hh F (x:=X z) (K:=sites z) hz.ready hz.positive hz.dim hz.bound hz.dense
      (Dock.labels a (X z) (sites z)) (index A r z i) (order A r a b z u)
    have hp := (precision_bounds (x:=X z) (K:=sites z) hz.ready ha ht hz.dim hz.bound).1
    have he := (ExteriorFlow.Program.size_device (x:=X z) (K:=sites z) (w:=ExteriorFlow.Program.Machine.rank (X z) (sites z))
      (target A r) hz.large hz.bound rfl hz.dense).2.1
    refine ⟨hb,hc ?_⟩
    rw [hf]
    exact h _ _ (alphabet_min _ _) hp he
  exact ⟨aux D rfl,aux _ (match_key _ _ _ _ _)⟩

theorem local_channel (Q : Table A r a b) (ha : 0 ≤ a) (z t : ℕ) :
    channel (fixed D A r a z) ha Q z t = channel D ha Q z t := by
  have he : body (fixed D A r a z) ha Q z t = body D ha Q z t := by
    funext u
    unfold body code Dock.code compile fixed
    rw [match_key]
  unfold channel
  rw [he]

end FourierSchur.MainSwap.Dense.Specific

end
end

-- Exterior Flow Implementation
section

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
          RealAction U (bitsAt A r (scale C)*L) K j M (Real.exp (-A*L)) := by
  obtain ⟨L₀,e,t,ht,h⟩ := proposition_I_1 A C r hA
  obtain ⟨D,hd,he⟩ := Pad.supply
  obtain ⟨V,hv,hg,hu⟩ := h (fun z => (D z).2) hd.1 hd.2.1
  refine ⟨max L₀ 1,e,t,D,V,ht,hd,hv,he,hg,?_⟩
  intro L K j M hL hk hj hjm ha hb
  obtain ⟨hl,hl'⟩ := max_le_iff.mp hL
  exact hu L K j M hl hk hj hjm ha hb (fun b h₂ => he b (t*L) h₂ (Nat.mul_pos ht hl'))

end FourierSchur.ExteriorFlow.Exchange

end
end

-- Recursive Compiler Market Exact Price
section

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
      Native.Receipt (fixed D A r a z) T R (cap z t) (sites z*height z^(envelope A r a E+8)) c := by
  refine Native.paid hA hz.full hz.large hz.power hz.size hz.dim (works h hz) ?_
  intro b j
  have hb := (hh b).channel_bill (R:=R) hz ht he j.val
  rw [local_channel] at hb
  refine hb.mono ?_
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right ((show 1 ≤ 240 by decide).trans hz.large)
  cases b
  · exact le_max_right ..
  exact le_max_left ..

end FourierSchur.MainSwap.Dense.Specific

end
end

-- Recursive Compiler Market Exact Run
section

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
      Good D A r a t V := by
  choose E Q hq hh using fun b => bank_pair A r b ha (target_pos hA r) ho
  have ha' : 0 ≤ a := (Nat.cast_nonneg _).trans ha
  let t := max (envelope A r a E + 8) (degree countPower+1)
  have ht : degree countPower + 1 ≤ t := le_max_right ..
  refine ⟨output D hA ha' Q,t,ht,output_generated hA ha' hq hn hd,fun _ => rfl,?_⟩
  intro z hz T hT R
  dsimp only [output]
  obtain ⟨ha₀,hp⟩ := exact_paid (R:=R) hA (fun b => (hh b z hz).1) (fun b => (hh b z hz).2) hz hT ht
  obtain ⟨n,hn',l,hb,hc,hs,hcap⟩ := hp.uniform (fun _ hm => hm.1)
  have hf : sites z*height z^(envelope A r a E + 8) ≤ sites z*height z^t :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      ((show 1 ≤ 240 by decide).trans hz.large) (le_max_left ..))
  exact ⟨ha₀,n,hn'.trans hf,l,hb,hc,hs.trans hf,hcap⟩

end FourierSchur.MainSwap.Dense.Specific

end
end

-- Recursive Compiler Market Exact Merge
section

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
    Native (join (countPower+4+e) S V) D r (max (max t k) t') (max K H) := by
  intro L hl hL M B _ he ha hb
  have h₁ : 1 ≤ L := by omega
  have h₂ : 240 ≤ L^2 := (show 240 ≤ L by omega).trans
    (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) L)
  have h₃ : 1 ≤ L^2 := by omega
  refine ⟨(L^2)^(max (max t k) t'),digitalTolerance L,le_rfl,(Real.exp_pos _).le,le_rfl,?_⟩
  intro u j hu hu' hj hj'
  have he' := (Nat.cast_le.mpr hu').trans he
  rcases le_or_gt u (B*(L^2)^(countPower+4+e)) with hlo | hhi
  · rw [join_small h₁ hu hj' hlo]
    have hw := (hs L ((le_max_right ..).trans hL) u j B hu hj hj' he' hb hlo).1
    have hk := Nat.mul_le_mul_left u (Nat.pow_le_pow_right h₃
      (show k ≤ max (max t k) t' by omega))
    obtain ⟨act,n,hn,hf,hi⟩ := Ratio.ordinary hs ((le_max_right ..).trans hL) hu hj hj'
      he' hb hlo (library (locked D L) (L^3) r)
    refine ⟨?_,⟨n,hn.trans hk,[],hf,hi,Nat.zero_le _,fun _ hm => False.elim (List.not_mem_nil hm)⟩,act⟩
    exact ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hw)).trans hk
  rw [join_large h₁ hu hj' hhi]
  obtain ⟨a,b,c,d,f,g,i,l⟩ := Ratio.large h₂ (hj.trans_le hj') (hu'.trans ha) hhi
  have hw := hf L hl ((le_max_left ..).trans hL) u j B hj hj' he' (hu'.trans ha) hb hhi
  obtain ⟨act,n,hn,z,hf,hi,hsq,hd⟩ :=
    h L hl ((le_max_left ..).trans hL) u j B hj hj' he' (hu'.trans ha) hb a b c d f g i l
  have ht := Nat.pow_le_pow_right h₃ (show t ≤ max (max t k) t' by omega)
  refine ⟨hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h₃ (le_max_right ..))),?_,act⟩
  exact ⟨n,hn.trans (Nat.mul_le_mul_left _ ht),z,hf,hi,hsq.trans (Nat.mul_le_mul_left _ ht),
    fun q hq => (hd q hq).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht)
      (le_max_of_le_left zero_le_one))⟩

theorem native {t' : ℕ} (h : Large V D r t K e) (hf : Fits V t' K e) (hg : Generated V) :
    ∃ (T : Machine) (t₀ K₀ : ℕ), Generated T ∧ 10 ≤ t₀ ∧ Native T D r t₀ K₀ := by
  obtain ⟨S,k,H,hs,_,ok⟩ := Ratio.build (countPower+4+e)
  have hw : Fits V (max 10 t') K e := by
    intro L hl hi u j B hj hj' hu ha hb hr
    apply (hf L hl hi u j B hj hj' hu ha hb hr).trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (pow_pos (by omega) _) (le_max_right ..))
  exact ⟨_,max (max t k) (max 10 t'),_,join_generated hs hg _,by omega,measured h hw ok⟩

end FourierSchur.MainSwap.Wide.Specific

end
end

-- Recursive Compiler Market Exact Large
section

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
    Wide.Specific.Large V D r e initial k := by
  intro L hl hi u j B hj hj' hu _ hb s g _ _ _ _ hs _ _ _ F lib
  let z := rawKey L u j B
  have h₁ : 1 ≤ L := by omega
  have h₂ : 1 ≤ L^2 := Nat.one_le_pow 2 L h₁
  have h₃ : L ≤ L^2 := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) L
  have h₄ : 0 < u := lt_of_le_of_lt (Nat.zero_le _) hs

  obtain ⟨hh,hd,hk,hc⟩ := unpack_key h₂ h₄ hj'
  change height z = L^2 at hh
  change ambient z = B at hd
  change sites z = u at hk
  change cutoff z = j at hc
  have hg : ((L^2:ℕ):ℝ) ≤ growthRate*((L^2:ℕ):ℝ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) growth_one
  obtain ⟨ht,hp⟩ := max_le_iff.mp hi
  have hz : Zone 1 10 growthRate z := by
    apply zone zero_le_one le_rfl
    · rw [hh]
      exact ht.trans h₃
    · rw [hd]
      exact hj.trans_le hj'
    · rw [hh,hd]
      exact hb.trans (Real.exp_le_exp.mpr hg)
    · rw [hh,hk]
      exact hu.trans (Real.exp_le_exp.mpr ((Nat.cast_le.mpr h₃).trans hg))
    rw [hh,hk,hd]
    exact hs.le
  have hT : ExteriorFlow.Program.Machine.precision (target 1 10) growthRate (X z) ≤ L^3 := by
    change precisionFactor (target 1 10) growthRate * height z ≤ _
    rw [hh,pow_succ' L 2]
    exact Nat.mul_le_mul_right _ hp
  obtain ⟨ha,n,hn,l,hf,hr,hsq,hcap⟩ := h z hz (L^3) hT r
  have hh' : fixed D 1 10 growthRate z = Wide.Specific.locked D L := by
    change onlyAt D (Wide.Specific.factor * height z) = _
    rw [hh]
    rfl
  rw [hh'] at hf hr
  unfold Query.Wire.precision at ha
  rw [hh,hk,hc,hd] at ha
  rw [hk,hh] at hn hsq
  refine ⟨Ratio.relax ha (Digit.charge 1 10 (L^2)),n,hn,l,hf,hr,hsq,?_⟩
  intro b hbl
  have hh' := (hcap b hbl).2
  rw [hk,hd,hh] at hh'
  exact hh'

end FourierSchur.MainSwap.Dense.Specific

end
end

-- Recursive Compiler Market Native
section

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
      MainSwap.Direct.Native V (fun z => (Y z).2) 0 t K := by
  obtain ⟨Y,P,hY,hp,ha⟩ := device
  have ho : ExteriorFlow.Program.Machine.Oracle (fun z => (Y z).2) :=
    fun b t hb ht he => ha b t (by omega) ht he
  obtain ⟨V,e,_,hg,hv,h⟩ :=
    MainSwap.Dense.run_with_width zero_le_one 10 (a:=growthRate) le_rfl hY.1 hY.2.1 ho
  obtain ⟨_,hc⟩ := MainSwap.Dense.compact_output (N:=fun z => (Y z).1) (V:=V) P hp hv
  obtain ⟨U,k,J,hu,_,hU⟩ := MainSwap.Wide.native (MainSwap.Dense.large h 0 0) hc hg
  exact ⟨Y,P,U,k,J,hY,hp,ha,hu,hU⟩

end FourierSchur.RecursiveCompiler.CompactSwap

end
end

-- Recursive Compiler Market Quote
section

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
    joinBank (catalog D) (L^2) = MainSwap.library D (L^3) 0 := by
  funext n a U
  apply propext
  have h : ((1:ℕ):ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) := by
    rw [Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  unfold joinBank catalog
  rw [Nat.sqrt_eq']
  exact ⟨fun ⟨_,_,_,_,_,_,hx⟩ => hx,fun hx => ⟨1,1,by decide,le_rfl,h,h,hx⟩⟩

theorem quote_exists (D : ∀ z, Circuit (w z)) (L : ℕ) :
    ∃ R, Priced (MainSwap.library D L 0) R := by
  let G (a t : ℕ) := (D (Nat.pair a t)).length
  let bound (a : ℕ) := (Finset.range (L+1)).sup (G a)
  refine ⟨(Finset.range (⌈Real.exp L⌉₊+1)).sup bound,?_⟩
  rintro n a U ⟨t,ht,_,ha,he,j,hj,hU⟩
  have h₁ : a ≤ ⌈Real.exp L⌉₊ := Nat.cast_le.mp
    ((he.trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr ht))).trans (Nat.le_ceil _))
  have h₂ : G a t ≤ bound a := Finset.le_sup (f:=G a) (Finset.mem_range.mpr (by omega))
  have h₃ : bound a ≤ (Finset.range (⌈Real.exp L⌉₊+1)).sup bound :=
    Finset.le_sup (f:=bound) (Finset.mem_range.mpr (by omega))
  have h₄ : U.length ≤ G a t := by
    have h := MainSwap.cell hU
    rw [show j=0 by omega,pow_zero,one_mul] at h
    exact h
  exact (h₄.trans (h₂.trans h₃)).trans (Nat.le_mul_of_pos_left _ (by positivity))

end FourierSchur.RecursiveCompiler.CompactSwap

end
end

-- Recursive Compiler Market License
section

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
    InstalledAt T (catalog D) (max t 40) L M := by
  have hl : limit K ≤ L := by nlinarith
  obtain ⟨hl,hk,hq⟩ := (show 1000≤L ∧ K≤L ∧ threshold ((1:ℝ)+4+6) 1 10 ≤ L by
    simpa only [limit,max_le_iff] using hl)
  intro B _ hb ha hu
  rw [bank]
  obtain ⟨G,δ,hG,hδ,hd,hf⟩ := hv L hl hk M B hm he ha hu
  obtain ⟨R,hR⟩ := quote_exists D (L^3)
  have hq' := hq.trans (Nat.le_self_pow (by decide : 2≠0) L)
  have hG' := hG.trans (Nat.pow_le_pow_right (by positivity) (le_max_left t 40))
  refine ⟨G,R,δ,hG',hq',hd,?_,fun u j hx hx' hj hj' => (hf u j hx hx' hj hj').slot⟩
  intro b h₁ h₂
  refine ⟨?_,hR,hδ,hm,h₁,h₂⟩
  intro u j hx hx' hj hj'
  exact (hf u j hx hx' hj (hj'.trans h₂)).compiles (MainSwap.Direct.closed _ _ _)

theorem furnish :
    ∃ (Y : Machine) (P : Polynomial ℕ) (T : Machine) (K e B g : ℕ),
    Generated Y ∧ (∀ b t : ℕ, 1≤b → 1≤t → (Y (Nat.pair b t)).1 ≤ b^2*P.eval t) ∧
    legal (fun z => (Y z).2) ∧ InteractionLayerNext.Printed T ∧
    Device T (catalog (fun z => (Y z).2)) K e B g := by
  obtain ⟨Y,P,V,t,K,hY,hp,hD,hv,h⟩ := native
  obtain ⟨T,J,e,hr⟩ := MainPhysical.Digital.row_printer hv (le_max_right t 40)
  obtain ⟨C,c,_,hc,hf⟩ := Splice.small_fee
  let N := max J ((limit K)^2)
  refine ⟨Y,P,T,N,e,_,_,hY,hp,hD,hr.1,
    Substitution.Selective.install (le_max_left J ((limit K)^2)) ?_ hr hf hc⟩
  intro L M _ hN hm he
  exact license h ((le_max_right _ _).trans hN) hm he

end FourierSchur.RecursiveCompiler.CompactSwap

end
end

-- Recursive Compiler Market Exact Install
section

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
      MainSwap.Wide.Specific.Native V (fun z => (Y z).2) 0 t K := by
  obtain ⟨Y,P,hY,hp,ha⟩ := device
  have ho : ExteriorFlow.Program.Machine.Oracle (fun z => (Y z).2) :=
    fun b t hb ht he => ha b t (by omega) ht he
  obtain ⟨V,e,_,hg,hv,h⟩ :=
    MainSwap.Dense.Specific.run_with_width zero_le_one 10 (a:=growthRate) le_rfl hY.1 hY.2.1 ho
  obtain ⟨_,hc⟩ := MainSwap.Dense.compact_output (N:=fun z => (Y z).1) (V:=V) P hp hv
  obtain ⟨U,k,J,hu,_,hU⟩ := MainSwap.Wide.Specific.native (MainSwap.Dense.Specific.large h 0 0) hc hg
  exact ⟨Y,P,U,k,J,hY,hp,ha,hu,hU⟩

open MainSwap.Wide.Specific (locked)

def catalog (D : ∀ z, Circuit (w z)) (_ _ N : ℕ) :=
  MainSwap.library (locked D (Nat.sqrt N)) ((Nat.sqrt N)^3) 0

theorem bank (D : ∀ z, Circuit (w z)) (L : ℕ) :
    joinBank (catalog D) (L^2) = MainSwap.library (locked D L) (L^3) 0 := by
  funext n a U
  apply propext
  have h : ((1:ℕ):ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) := by
    rw [Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  unfold joinBank catalog
  simp only [Nat.sqrt_eq']
  exact ⟨fun ⟨_,_,_,_,_,_,hx⟩ => hx,fun hx => ⟨1,1,by decide,le_rfl,h,h,hx⟩⟩

theorem license (hv : MainSwap.Wide.Specific.Native T D 0 t K)
    (hL : (limit K)^2 ≤ L^2) (hm : 1≤M) (he : (M:ℝ)≤Real.exp L) :
    InstalledAt T (catalog D) (max t 40) L M := by
  have hl : limit K ≤ L := by nlinarith
  obtain ⟨hl,hk,hq⟩ := (show 1000≤L ∧ K≤L ∧ threshold ((1:ℝ)+4+6) 1 10 ≤ L by
    simpa only [limit,max_le_iff] using hl)
  intro B _ hb ha hu
  rw [bank]
  obtain ⟨G,δ,hG,hδ,hd,hf⟩ := hv L hl hk M B hm he ha hu
  obtain ⟨R,hR⟩ := quote_exists (locked D L) (L^3)
  have hq' := hq.trans (Nat.le_self_pow (by decide : 2≠0) L)
  have hG' := hG.trans (Nat.pow_le_pow_right (by positivity) (le_max_left t 40))
  refine ⟨G,R,δ,hG',hq',hd,?_,fun u j hx hx' hj hj' => (hf u j hx hx' hj hj').slot⟩
  intro b h₁ h₂
  refine ⟨?_,hR,hδ,hm,h₁,h₂⟩
  intro u j hx hx' hj hj'
  exact (hf u j hx hx' hj (hj'.trans h₂)).compiles (MainSwap.Direct.closed _ _ _)

theorem furnish :
    ∃ (Y : Machine) (P : Polynomial ℕ) (T : Machine) (K e B g : ℕ),
    Generated Y ∧ (∀ b t : ℕ, 1≤b → 1≤t → (Y (Nat.pair b t)).1 ≤ b^2*P.eval t) ∧
    legal (fun z => (Y z).2) ∧ InteractionLayerNext.Printed T ∧
    Device T (catalog (fun z => (Y z).2)) K e B g := by
  obtain ⟨Y,P,V,t,K,hY,hp,hD,hv,h⟩ := native
  obtain ⟨T,J,e,hr⟩ := MainPhysical.Digital.row_printer hv (le_max_right t 40)
  obtain ⟨C,c,_,hc,hf⟩ := Splice.small_fee
  let N := max J ((limit K)^2)
  refine ⟨Y,P,T,N,e,_,_,hY,hp,hD,hr.1,
    Substitution.Selective.install (le_max_left J ((limit K)^2)) ?_ hr hf hc⟩
  intro L M _ hN hm he
  exact license h ((le_max_right _ _).trans hN) hm he

end FourierSchur.RecursiveCompiler.CompactSwap.Specific

end
end

-- Recursive Compiler Market Exact Strip
section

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
    U.length = 0 ∨ swaps D L n a U := by
  obtain ⟨v,_,hv,ha',he,j,hj,hp⟩ := h
  have hj' : j=0 := by omega
  subst j
  by_cases h : v = factor*L^2
  · have hw : locked D L (Nat.pair a v) = D (Nat.pair a v) := by
      unfold locked MainSwap.Dense.Specific.onlyAt
      rw [Nat.unpair_pair,if_pos h]
    rw [hw] at hp
    subst v
    exact Or.inr ⟨ha',hv,he,ha _ _ ha' hv he,hp⟩
  have hw : locked D L (Nat.pair a v) = [] := by
    unfold locked MainSwap.Dense.Specific.onlyAt
    rw [Nat.unpair_pair,if_neg h]
  have hh := MainSwap.cell hp
  rw [hw,List.length_nil,mul_zero] at hh
  exact Or.inl (Nat.eq_zero_of_le_zero hh)

theorem finish {n a g m d P u : ℕ} {U : Circuit n} (ha : legal D) (hl : 3≤L) (hp : P≤L)
    (hb : RowExtension.Paid (joinBank (catalog D) (L^2)) U
      (P*m*L^g+u) (P*m*L^g) (Splice.peak L m d a)) :
    RowExtension.Paid (swaps D L) U (m*L^(Reduction.envelope a g)+u) (m*L^(Reduction.envelope a g))
      (Reduction.radius L m d (Reduction.envelope a g)) := by
  rw [bank] at hb
  apply Reduction.retag (fun _ _ _ h => h) hl hp
  exact Trim.price (fun _ _ _ h => strip ha h) hb

end FourierSchur.RecursiveCompiler.CompactSwap.Specific

end
end

-- Recursive Compiler Market Exact Trace
section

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
    traced Y T (envelope e g) L j m d α := by
  obtain ⟨f,⟨q,r⟩,c,_,b⟩ := unfolded h ha hl hm hd hw he
  obtain ⟨hl₀,hs⟩ := max_le_iff.mp (here hl ha)
  refine ⟨rfl,f,occurrences hl₀ hd hw (Tree.bounded he) _,?_,b,
    CompactSwap.Specific.finish hb (by omega) hp q,CompactSwap.Specific.finish hb (by omega) hp r⟩
  intro p hx
  obtain ⟨h₂,hs₁,h₁,hd'⟩ := c p hx
  have hn := RecursionNode.member_le p.1 _ (List.mem_map.mpr ⟨p,hx,rfl⟩ :
    p.1 ∈ (fourierChildren L m d).map Prod.fst)
  have h' : p.1≤2^j := by rw [pow_succ] at hm;omega
  exact ⟨h₂,hs₁,h₁,hd',iterate h (by linarith : 0<α+9) (descend hl) h' h₁
    (hd'.le.trans (min_le_right ..)) ((Nat.cast_le.mpr hs₁.le).trans he)⟩

end FourierSchur.RecursiveCompiler.Substitution

end
end
