import FourierSchur.ExteriorPowers.ExteriorTintSocket
import FourierSchur.AlphabetCircuits.ScheduleTM
import FourierSchur.CircuitPrimitives.PulseCompactPhysical
import FourierSchur.ExteriorPowers.ExteriorTintOperationPrint
import FourierSchur.CollectiveSwaps.WideOutput
import FourierSchur.ExteriorPowers.ExteriorFlowBinary
import FourierSchur.ExteriorPowers.ExteriorFlowClockedError
import FourierSchur.AlphabetCircuits.HotControl
import FourierSchur.AlphabetCircuits.GridSurround
import FourierSchur.PulseCircuits.TapePrinted
import FourierSchur.ExteriorPowers.ExteriorTintPlace

-- Exterior Flow Dense Machine
section

/-! Derive every dimension and selector of the dense program from the
binary request. The exchange key uses the actual capacity and one fixed
multiple of the request level. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7600
noncomputable section
namespace FourierSchur.ExteriorFlow.Program.Machine
open Model Model.Generation EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex)
open OriginalAlphabet.GridPrinter (fadd fmul)
open OriginalAlphabet.GridPrinter.Request (parse_fast)
open OriginalAlphabet.Hot.Actual (pair_nat)
open OriginalAlphabet.WalkPrinter (power_fast)
open OriginalAlphabet.PulseAddress (small_width small_group slope)
open OriginalAlphabet.PulseAddress.Bank.All
open ExteriorTint.Masked (room workSize)
open ExteriorTint.Local (capacity_min repeats)
open PaddedPhysical (countPower)
open HaarFinalParam (bits degree)
open HaarTail (capacity)
variable {A C R B a : ℝ} {dual : Bool} {x : ℕ} {N : ℕ → ℕ}

def rank (x k : ℕ) := Moments.groupBits k (bits (L x) countPower (d x))
def groups (x k : ℕ) := bits (L x) countPower (d x)-rank x k
def alphabet (x k : ℕ) := capacity (2^rank x k) (L x) countPower
def precisionFactor (B a : ℝ) := OriginalAlphabet.PulseAddress.slope B a + (⌈a⌉₊ + degree countPower + 1)
def precision (B a : ℝ) (x : ℕ) := precisionFactor B a * L x
def key (B a : ℝ) (x k : ℕ) := Nat.pair (alphabet x k) (precision B a x)
def device (N : ℕ → ℕ) (B a : ℝ) (x k : ℕ) :=
  workSize k (groups x k) (rank x k) (alphabet x k) (32*precision B a x) (N (key B a x k))

def wires (N : ℕ → ℕ) (A C R B a : ℝ) (dual : Bool) (x k h : ℕ) :=
  width A C R B a dual x + (2*(32*precision B a x)+4) + room k (groups x k) (rank x k) +
    device N B a x k + h

def compile (D : ∀ z, Circuit (N z)) (k h : ℕ) (i : Fin (digits A C x))
    (u : Fin (outer R a dual x)) (Q : Circuit (width A C R B a dual x)) :
    Circuit (wires N A C R B a dual x k h) :=
  dense (B:=B) k (groups x k) (rank x k) (alphabet x k) (32*precision B a x) (repeats (L x)) h
    (capacity_min _ (Nat.succ_pos _)) i u Q (D (key B a x k))

variable {K H X : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

theorem print {Q : ∀ z, Circuit (width A C R B a dual z)}
    (hq : Uniform parameters _ Q) (hn : Fast N) (hf : Uniform parameters _ D)
    (hx : Fast X) (hk : Fast K) (hk₁ : ∀ z, 0 < K z) (hh : Fast H)
    {I : ∀ z, Fin (digits A C (X z))} {U : ∀ z, Fin (outer R a dual (X z))}
    (hi : Fast (fun z => (I z).val)) (hu : Fast (fun z => (U z).val)) :
    let M := fun z => wires N A C R B a dual (X z) (K z) (H z)
    let V := fun z => compile (B:=B) D (K z) (H z) (I z) (U z) (Q (X z))
    Fast M ∧ Uniform parameters M V ∧ Uniform parameters M (fun z => dagger (V z)) := by
  intro M V
  have hL := L_fast.comp hx
  have hd : Fast (fun z => d (X z)) := parse_fast.snd.snd.snd.fst.comp hx
  have h₀ := small_width hL hd
  have hr := small_group hk h₀
  have hj := h₀.sub hr
  have hl := power_fast hL (Small.const (degree countPower))
  have hy : Fast (fun z => alphabet (X z) (K z)) :=
    fmul (fmul (fast_const 2) (A2TMSqrt.power hr)) hl
  have ht := fmul (fast_const (precisionFactor B a)) hL
  have hm : Fast (fun z => repeats (L (X z))) := fmul (fast_const 2) hl
  have hkey := pair_nat hy ht
  exact dense_print (I:=I) (U:=U) hq hx hi hu hk hk₁ hj hr hy
    (fmul (fast_const 32) ht) (hn.comp hkey) hm
    (fun _ => Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _)))
    hh (fun z => capacity_min _ (Nat.succ_pos _)) (uniform_reindex hf hkey)

end FourierSchur.ExteriorFlow.Program.Machine

end
end

-- Exterior Tint Tariff
section

/-! The same bit depth that generates the pulse clock suffices to
absorb every copy of the positive-exchange precision and the rounding
of the active data across the full dense register. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5900
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 1600
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarFinalParam (degree power)
open PaddedPhysical (countPower)
open OriginalAlphabet.PulseAddress (accuracy accuracy_large slope clock_eq)
open PulseGrid (quality quality_pos clockDepth clock_bounds)
open scoped Classical
variable {L p j K : ℕ} {a B ε : ℝ}

def target (B a : ℝ) := quality ((accuracy B a+1)+1) a countPower

def roomExponent (a : ℝ) := a + (degree countPower:ℝ) + 2

def demand (B a : ℝ) := target B a + 1 + 2 + 4*roomExponent a + 2

theorem demand_clock (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hB : 0 < B)
    (hp : slope B a * L ≤ p) :
    ((2:ℝ)^p)⁻¹ ≤ Real.exp (-(demand B a)*L) := by
  have ht : 0 < target B a := quality_pos (A:=(accuracy B a+1)+1) (by linarith [accuracy_large B a]) ha
  have he := (clock_bounds hL ha ht).2
  rw [target,clock_eq] at he
  have h := one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^(slope B a*L))
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp)
  simp only [one_div] at h
  exact h.trans he

theorem repeats_bound (hL : 0 < L) (ha : (power countPower:ℝ) ≤ a) :
    (repeats L:ℝ) ≤ Real.exp (roomExponent a * L) := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hs : (2:ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp (L:ℝ)]
  have ht : (L:ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp (L:ℝ)]
  unfold repeats
  push_cast
  refine (mul_le_mul hs (pow_le_pow_left₀ (by positivity) ht (degree countPower))
    (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  unfold roomExponent
  have h₁ := (Nat.cast_nonneg (α:=ℝ) (power countPower)).trans ha
  nlinarith [Nat.cast_nonneg (α:=ℝ) L]

theorem demand_eq (B a : ℝ) : demand B a = (slope B a:ℝ)*Real.log 2 := by
  unfold demand target roomExponent accuracy OriginalAlphabet.PulseAddress.intercept quality
  ring

theorem rate_bound (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hB : 0 < B)
    (hp : slope B a * L ≤ p) (hj : ((2^j:ℕ):ℝ) ≤ Real.exp ((a+1)*L))
    (hK : (K:ℝ) ≤ Real.exp ((a+1)*L)^2)
    (hε : 0 ≤ ε) (he : ε ≤ Real.exp (-(demand B a)*L)) :
    rate j K p L ε ≤ Real.exp (-(target B a + 1)*L) := by
  let S := Real.exp (roomExponent a*L)
  let T := Real.exp (-(demand B a)*L)
  have h₀ : 0 ≤ roomExponent a := by
    unfold roomExponent
    linarith [Nat.cast_nonneg (α:=ℝ) (power countPower),Nat.cast_nonneg (α:=ℝ) (degree countPower)]
  have hm : Real.exp ((a+1)*L) ≤ S := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold roomExponent
    linarith [Nat.cast_nonneg (α:=ℝ) (degree countPower)]
  have hS : 1 ≤ S := Real.one_le_exp_iff.mpr (mul_nonneg h₀ (Nat.cast_nonneg _))
  have hS₀ : 0 ≤ S := zero_le_one.trans hS
  have hr : (repeats L:ℝ) ≤ S^2 := (repeats_bound (by omega : 0 < L) ha).trans
    (by rw [sq]; exact le_mul_of_one_le_right hS₀ hS)
  have hK' : (K:ℝ) ≤ S^2 := hK.trans (pow_le_pow_left₀ (by positivity) hm _)
  have hp' : ((2:ℝ)^p)⁻¹ ≤ T := demand_clock hL ha hB hp
  have hT : 0 ≤ T := hε.trans he
  have hℓ : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hs : (2:ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp (L:ℝ)]
  calc
    rate j K p L ε ≤ S*(S^2*T + T*S^2) := by
      unfold rate ExteriorJoin.tariff
      exact mul_le_mul (hj.trans hm)
        (add_le_add (mul_le_mul hr he hε (sq_nonneg _))
          (mul_le_mul hp' hK' (Nat.cast_nonneg _) hT)) (by positivity) hS₀
    _ = 2*(S*S^2*T) := by ring
    _ ≤ Real.exp L*(S*S^2*T) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ Real.exp (-(target B a+1)*L) := by
      unfold S T
      rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      push_cast
      unfold demand
      nlinarith [mul_nonneg h₀ (Nat.cast_nonneg (α:=ℝ) L)]

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Flow Dense Book
section

/-! The actual dense circuit calls exchange at fixed linear precision. The
dimension of each call, not just their total number, obeys (7.1). -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open Model QueryPhysical
open PaddedPhysical (countPower)
open HaarFinalParam (degree bits)
open HaarTail (capacity)
open OriginalAlphabet.PulseAddress (accuracy)
open Machine (precisionFactor precision)
open OriginalAlphabet.PulseAddress.Bank.All
open DenseCost (repeatCount dense_limits direct_bounds)
variable {A C R B a : ℝ} {dual : Bool} {x K j w : ℕ}
variable {W : ℕ → ℕ} {D : ∀ z, Circuit (W z)}

theorem size_device (B : ℝ) (hL : 240 ≤ L x)
    (hK : (K:ℝ) ≤ Real.exp (a*L x))
    (hr : 2^w = Moments.groupSize K (bits (L x) countPower (d x)))
    (hs : 2^bits (L x) countPower (d x) ≤ K) :
    let b := capacity (2^w) (L x) countPower
    1 ≤ b ∧ (b:ℝ) ≤ Real.exp (precision B a x : ℝ) ∧
      d x*b ≤ 4*max (d x) K*(L x)^degree countPower := by
  intro b
  have hd : d x ≤ 2^bits (L x) countPower (d x) :=
    (le_max_left (d x) _).trans (Nat.le_pow_clog (by decide) _)
  have hb : 1 ≤ b := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
    (Nat.one_le_pow _ _ (by omega : 1 ≤ L x))
  have hm : d x*b ≤ 4*max (d x) K*(L x)^degree countPower := by
    unfold b capacity
    rw [hr]
    exact Moments.alphabet_bound _ hd
  have hsize : 2^w ≤ K := by
    rw [hr]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_left _ _)).trans hs
  have hl : (240:ℝ) ≤ L x := by exact_mod_cast hL
  have hs' : ((2^w:ℕ):ℝ) ≤ Real.exp (a*L x) :=
    (show ((2^w:ℕ):ℝ) ≤ K by exact_mod_cast hsize).trans hK
  have h₂ : (2:ℝ) ≤ Real.exp (L x) := by linarith [Real.add_one_le_exp (L x:ℝ)]
  refine ⟨hb,?_,hm⟩
  unfold b capacity
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_pow (L x) (degree countPower)]
  refine (mul_le_mul (mul_le_mul h₂ hs' (by positivity) (by positivity))
    (power_limit (L x) (degree countPower)) (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,precision,precisionFactor]
  push_cast
  have hp : a ≤ (OriginalAlphabet.PulseAddress.slope B a:ℝ)+⌈a⌉₊ :=
    (Nat.le_ceil a).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  linarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (L x))]

theorem dense_tables (A C R B a : ℝ) (dual : Bool) :
    ∃ e : ℕ, ∀ {W : ℕ → ℕ} (D : ∀ z, Circuit (W z)) {x K j w : ℕ}, 240 ≤ L x → (K:ℝ) ≤ Real.exp (a*L x) →
      1 ≤ precision B a x → precision B a x ≤ L x^3 →
      Nat.clog 2 K ≤ L x ^ 2 →
      2^j = Moments.groupCount K (bits (L x) countPower (d x)) →
      2^w = Moments.groupSize K (bits (L x) countPower (d x)) →
      2^bits (L x) countPower (d x) ≤ K →
      ∀ (i : Fin (digits A C x)) (u : Fin (outer R a dual x))
        (Q : Circuit (width A C R B a dual x)),
      Q.length + (dagger Q).length ≤ 4*price A C R B a dual x →
      ∀ (h r : ℕ) (hb : 2^w+2^w ≤ capacity (2^w) (L x) countPower),
      let b := capacity (2^w) (L x) countPower
      let F := D (Nat.pair b (precision B a x))
      let body := dense (B:=B) K j w b (32*precision B a x) (repeatCount (L x) countPower) h hb i u Q F
      let q := pulses (accuracy B a) a (L x) * (2^j * repeatCount (L x) countPower)
      let cs := List.replicate q b
      q*b^2 ≤ K*L x^e ∧ d x*b ≤ 4*max (d x) K*(L x)^degree countPower ∧
        ∃ fee ≤ K*L x^e,
          Billed (MainSwap.library D (precision B a x) r) body fee cs ∧
          Billed (MainSwap.library D (precision B a x) r) (dagger body) fee cs ∧
          body.length = fee+q*F.length := by
  obtain ⟨c,hc⟩ := dense_limits countPower
  refine ⟨clockedExponent A C R B a dual c,?_⟩
  intro W D x K j w hL hK ht₁ ht₂ hk hg hr hs i u Q hq h r hb b F body
  have hp : 1 ≤ K := (show 1 ≤ 2^bits (L x) countPower (d x) from Nat.two_pow_pos _).trans hs
  obtain ⟨hz,he,ha⟩ := size_device B hL hK hr hs
  obtain ⟨hcost,harea⟩ := hc hL hk hg hr hs _ (Nat.mul_le_mul_left 32 ht₂)
  let V := fun z => directed K j w b (32*precision B a x) (repeatCount (L x) countPower) hb dual F
    (OriginalAlphabet.PulseAddress.choice (L x) z)
  have ht (z : ℕ) := directed_count K j w b (32*precision B a x) (repeatCount (L x) countPower)
    hb dual F (OriginalAlphabet.PulseAddress.choice (L x) z)
  obtain ⟨hsq,_,f,hf,h₁,h₂,hl⟩ := clocked_bill (D:=D) (h:=h) (B:=B)
    r hL hp i u Q hq V ht₁ hz he
    (fun z _ => (ht z).1) (fun z _ => (ht z).2) hcost harea
  rw [PulseSlot.Visit.parts_weight] at hsq
  exact ⟨hsq,ha,f,hf,h₁,h₂,hl⟩

theorem dense_book (A C R B a : ℝ) (dual : Bool) :
    ∃ e : ℕ, ∀ {x K j w : ℕ}, 240 ≤ L x → (K:ℝ) ≤ Real.exp (a*L x) →
      1 ≤ precision B a x → precision B a x ≤ L x^3 →
      Nat.clog 2 K ≤ L x ^ 2 →
      2^j = Moments.groupCount K (bits (L x) countPower (d x)) →
      2^w = Moments.groupSize K (bits (L x) countPower (d x)) →
      2^bits (L x) countPower (d x) ≤ K →
      ∀ (i : Fin (digits A C x)) (u : Fin (outer R a dual x))
        (Q : Circuit (width A C R B a dual x)),
      Q.length + (dagger Q).length ≤ 4*price A C R B a dual x →
      ∀ (h r : ℕ) (hb : 2^w+2^w ≤ capacity (2^w) (L x) countPower),
      let b := capacity (2^w) (L x) countPower
      let F := D (Nat.pair b (precision B a x))
      let body := dense (B:=B) K j w b (32*precision B a x) (repeatCount (L x) countPower) h hb i u Q F
      let q := pulses (accuracy B a) a (L x) * (2^j * repeatCount (L x) countPower)
      let cs := List.replicate q b
      q*b^2 ≤ K*L x^e ∧ d x*b ≤ 4*max (d x) K*(L x)^degree countPower ∧
        ∃ fee ≤ K*L x^e,
          Billed (MainSwap.library D (precision B a x) r) body fee cs ∧
          Billed (MainSwap.library D (precision B a x) r) (dagger body) fee cs ∧
          body.length = fee+q*F.length := by
  obtain ⟨e,h⟩ := dense_tables A C R B a dual
  exact ⟨e,h D⟩

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Tint Clocked
section

/-! Full clocked pulse in the masked exterior representation. Only
the positive-exchange approximation, the clock tape, and the initial
ensemble are inputs. Both signs use the same physical gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1600
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model (Circuit Bits Space)
open HaarLoops ExteriorHaar HaarFinalParam FockUnitary
open PaddedPhysical (countPower blockHamiltonian SetZero)
open HaarDynamics (chosen_count chosen_regime)
open OriginalAlphabet.PulseAddress (total accuracy accuracy_large slope)
open OriginalAlphabet.PulseAddress.Bank.All
open PulseGrid (quality evolutionReady)
open NandCompiler (ket zeros)
open ExteriorTint.Masked (room workSize shell shell_norm shell_sub)
open PulseSlot.Variable (Frame)
open ExteriorFlow.Program (encoded clocked_error dense)
open ExteriorFlow
open HaarTail (capacity)
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
variable {A C R B a G ε : ℝ} {dual : Bool} {x p n h k l K j w : ℕ}

theorem dense_error
    (hg : 2^j = Moments.groupCount K (bits (L x) countPower (d x)))
    (hr : 2^w = Moments.groupSize K (bits (L x) countPower (d x)))
    (hL : evolutionReady a (accuracy B a) (L x)) (ha : (HaarFinalParam.power countPower:ℝ) ≤ a)
    (hB : 0 < B) (hd : 1 ≤ d x) (hd' : (d x:ℝ) ≤ Real.exp (a*L x))
    (hG : 128*(a+1) ≤ G)
    (D : Haar.Design (2^j*2^w))
    (hD : D.Good (4*cut (L x) countPower) (Real.exp (-(G*cut (L x) countPower*L x))))
    (hk : k ≤ 2^j*2^w*2^w) (hl : l ≤ 2^j*2^w*2^w)
    (tags : Fin D.n → Bits h) (htags : Function.Injective tags)
    (i : Fin (digits A C x)) (u : Fin (outer R a dual x))
    {Q : Circuit (OriginalAlphabet.PulseAddress.Bank.All.width A C R B a dual x)} {s : Fin (cells A C R a dual x) → ℝ}
    (hs : Reads A C R B a dual x s)
    (hq : Model.run Q (ket (zeros _)) = ket (Timer.tape (ticks B a x) s))
    (hp : ticks B a x+1 ≤ p)
    (c : Frame j w K k) (f : Frame j w K l)
    {F : Circuit n}
    (hF : ExteriorJoin.SwapAction F p ((capacity (2^w) (L x) countPower)^2)
      (capacity (2^w) (L x) countPower) ε)
    (hε : 0 ≤ ε) (he : ε ≤ Real.exp (-(demand B a)*L x))
    (ψ : States k l (2^j) (2^w)) (hψ : SetZero ψ) (hn : ‖ψ‖ = 1) :
    let b := capacity (2^w) (L x) countPower
    let m := workSize K j w b p n
    let E := Control.flat (OriginalAlphabet.PulseAddress.Bank.All.width A C R B a dual x+(2*p+4)+room K j w+m) h
    let J := encoded (p:=p) (m:=m) dual D E tags (zeros _) (shell c f)
    let S := dense (B:=B) K j w b p (repeats (L x)) h
      (capacity_min w (show 0 < L x by have := hL.1; omega)) i u Q F
    let y := QueryPrecision.evolution (blockHamiltonian k l (2^j*2^w) dual)
      (2^j*2^w:ℕ) (angle i u) ψ
    ‖Model.run S (J ψ) - J y‖ ≤ Real.exp (-B*L x) ∧
    ‖Model.run (Model.dagger S) (J y) - J ψ‖ ≤ Real.exp (-B*L x) := by
  intro b m E J S y
  have hL₀ : 240 ≤ L x := hL.1
  have hpos : 0 < L x := by omega
  have hh := (chosen_regime hL₀ ha hd' hg hr).2.1
  have hj : ((2^j:ℕ):ℝ) ≤ Real.exp ((a+1)*L x) :=
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_right (2^j) (Nat.two_pow_pos w))).trans hh
  have hsize : max k l ≤ (2^j*2^w)^2 := by
    rw [sq]
    exact (max_le hk hl).trans (Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j)))
  have hK : ((max k l:ℕ):ℝ) ≤ Real.exp ((a+1)*L x)^2 := by
    refine (Nat.cast_le.mpr hsize).trans ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2
  have hprice := rate_bound hL₀ ha hB
    (show slope B a * L x ≤ p from (Nat.le_succ _).trans hp) hj hK hε he
  have hf : ∀ v z, ‖shell c f v-shell c f z‖ ≤ ‖v-z‖ := by
    intro v z
    rw [← shell_sub,shell_norm]
  refine clocked_error (P:=Alternating) (m:=m) hg hr hL ha hB hd hd' hG D hD hk hl
    tags htags i u hs hq hp (shell c f) hf
    (fun z => ExteriorFlow.Program.directed K j w b p (repeats (L x)) (capacity_min w hpos)
      dual F (OriginalAlphabet.PulseAddress.choice (L x) z))
    (fun v y u i hi z q => prefix_good (chosen_count hg) dual D v (L x) y u i hi z q)
    ?_ ψ hψ hn
  intro t _ v hv _ q loc price z hz hgood
  have hc := masked_step (w:=w) (j:=j) (L:=L x) (p:=p) (d:=dual) (U:=F) hpos hF hε hv c f hprice q (hg:=chosen_count hg) z hz hgood
  dsimp only [q,target] at hc
  dsimp only [m,b,loc,price,q,ExteriorFlow.Program.directed]
  with_reducible exact hc

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Flow Dense End
section

/-! One binary request has one circuit for all input vectors and seed
branches. The precision at every recursive exchange is the same fixed
multiple of L, including the inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8100
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1600
noncomputable section
namespace FourierSchur.ExteriorFlow.Program.Machine
open Model Model.Generation EffectiveLibraryBits
open QueryPhysical (Billed squares)
open SmallEraseTM (parameters)
open HaarFinalParam (bits cut degree)
open OriginalAlphabet.PulseAddress.Bank.All
open OriginalAlphabet.PulseAddress (accuracy accuracy_large clock_eq slope)
open PaddedPhysical (countPower blockHamiltonian SetZero)
open ExteriorTint.Local (demand demand_eq dense_error capacity_min)
open ExteriorTint.Masked (shell room)
open PulseSlot.Variable (Frame)
open HaarLoops (States)
open NandCompiler (zeros)
open PulseGrid (evolutionReady size_parameters)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {A C R B a p c : ℝ} {dual : Bool} {x K h e f : ℕ}
variable {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

theorem precision_bounds (hL : evolutionReady a (accuracy B a) (L x))
    (ha : (HaarFinalParam.power countPower:ℝ) ≤ a) (hB : 0 < B)
    (hd : (d x:ℝ) ≤ Real.exp (a*L x)) (hk : (K:ℝ) ≤ Real.exp (a*L x)) :
    1 ≤ precision B a x ∧ precision B a x ≤ L x^3 ∧ ticks B a x+1 ≤ 32*precision B a x ∧
    Real.exp (-(precision B a x : ℝ)) ≤ Real.exp (-(demand B a)*L x) ∧
    Nat.clog 2 K ≤ L x^2 := by
  obtain ⟨_,hK,_,ht,_⟩ := size_parameters ha (hB.trans_le (accuracy_large B a)) hL hd hk
  rw [clock_eq] at ht
  have h₀ : 240 ≤ L x := hL.1
  have h₁ : 80*(a+1)+1 ≤ (L x:ℝ) := hL.2.1
  have h₂ : 0 ≤ a := (Nat.cast_nonneg _).trans ha
  have hm : ⌈a⌉₊ + degree countPower + 1 ≤ L x := by
    have hu : (⌈a⌉₊:ℝ) + (degree countPower:ℝ) + 1 ≤ (L x:ℝ) := by
      unfold degree
      push_cast
      linarith [Nat.ceil_lt_add_one h₂]
    exact_mod_cast hu
  have hp : ticks B a x + 1 ≤ precision B a x := by
    unfold precision precisionFactor ticks
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_pos (Nat.succ_pos _) (show 0 < L x by omega)) _
  refine ⟨(Nat.succ_pos _).trans_le hp,?_,by omega,?_,hK⟩
  · have h₃ := Nat.mul_le_mul_right (L x) hm
    have h₄ : 2*(L x)^2 ≤ L x^3 := by
      rw [pow_succ' (L x) 2]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [← sq] at h₃
    unfold precision precisionFactor
    rw [Nat.add_mul]
    omega
  · have hlog : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hb : demand B a * L x ≤ (ticks B a x:ℝ) := by
      rw [demand_eq,ticks,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) hlog)
        (Nat.cast_nonneg _)
    rw [Real.exp_le_exp,neg_mul,neg_le_neg_iff]
    exact hb.trans (by exact_mod_cast (Nat.le_succ _).trans hp)

def Paid (D : ∀ z, Circuit (N z)) (e K : ℕ) (B a : ℝ) (x : ℕ)
    {n : ℕ} (S : Circuit n) : Prop :=
  ∃ (fee : ℕ) (cs : List ℕ), fee ≤ K*L x^e ∧ squares cs ≤ K*L x^e ∧
    (∀ z ∈ cs, d x*z ≤ 4*max (d x) K*(L x)^degree countPower) ∧
    Billed (MainSwap.library D (precision B a x) 0) S fee cs ∧
    Billed (MainSwap.library D (precision B a x) 0) (dagger S) fee cs ∧
    S.length = fee+cs.length*(D (key B a x K)).length

def visits (B a : ℝ) (x K : ℕ) :=
  pulses (accuracy B a) a (L x) * (2^groups x K * ExteriorTint.Local.repeats (L x))

def Ledger (D : ∀ z, Circuit (N z)) (e K : ℕ) (B a : ℝ) (x : ℕ)
    {n : ℕ} (S : Circuit n) : Prop :=
  let q := visits B a x K
  let b := alphabet x K
  q*b^2 ≤ K*L x^e ∧ d x*b ≤ 4*max (d x) K*(L x)^degree countPower ∧
    ∃ f ≤ K*L x^e,
      Billed (MainSwap.library D (precision B a x) 0) S f (List.replicate q b) ∧
      Billed (MainSwap.library D (precision B a x) 0) (dagger S) f (List.replicate q b) ∧
      S.length = f+q*(D (key B a x K)).length

theorem Ledger.paid {n : ℕ} {S : Circuit n} (h : Ledger D e K B a x S) :
    Paid D e K B a x S := by
  obtain ⟨hs,hd,f,hf,hb,hb',hl⟩ := h
  refine ⟨f,_,hf,?_,?_,hb,hb',?_⟩
  · rw [PulseSlot.Visit.parts_weight]
    exact hs
  · intro z hz
    rw [(List.mem_replicate.mp hz).2]
    exact hd
  · rw [List.length_replicate]
    exact hl

def Accurate (N : ℕ → ℕ) (K h : ℕ) (B : ℝ) (i : Fin (digits A C x))
    (u : Fin (outer R a dual x)) (S : Circuit (wires N A C R B a dual x K h)) : Prop :=
  let j := groups x K
  let w := rank x K
  let p := 32*precision B a x
  let m := device N B a x K
  let E := Control.flat (width A C R B a dual x + (2*p+4) + room K j w + m) h
  ∀ {k l : ℕ} {G : ℝ}, 128*(a+1) ≤ G →
    ∀ (T : Haar.Design (2^j*2^w)),
      T.Good (4*cut (L x) countPower) (Real.exp (-(G*cut (L x) countPower*L x))) →
    k ≤ 2^j*2^w*2^w → l ≤ 2^j*2^w*2^w →
    ∀ tags : Fin T.n → Bits h, Function.Injective tags →
    ∀ (v : PulseSlot.Variable.Frame j w K k) (z : PulseSlot.Variable.Frame j w K l)
      (ψ : States k l (2^j) (2^w)), SetZero ψ → ‖ψ‖ = 1 →
      let J : States k l (2^j) (2^w) → Space (wires N A C R B a dual x K h) := encoded (p:=p) (m:=m) dual T E tags (zeros _) (shell v z)
      let y := QueryPrecision.evolution (blockHamiltonian k l (2^j*2^w) dual)
        (2^j*2^w:ℕ) (angle i u) ψ
      ‖Model.run S (J ψ) - J y‖ ≤ Real.exp (-B*L x) ∧
      ‖Model.run (dagger S) (J y) - J ψ‖ ≤ Real.exp (-B*L x)

/-- The exchange operation alone.  No running time or cost assumption
about an implementation of this oracle is needed in the reduction. -/
def Oracle (D : ∀ z, Circuit (N z)) :=
  ∀ b t : ℕ, 2 ≤ b → 1 ≤ t → (b:ℝ) ≤ Real.exp t →
    ExteriorJoin.SwapAction (D (Nat.pair b t)) (32*t) (b^2) b (Real.exp (-(t:ℝ)))

theorem oracle_of_whole (h : MainSwap.Whole p c f D) : Oracle D :=
  fun b t hb ht he => (h b t (by omega) ht he).2

theorem alphabet_min (x K : ℕ) : 2 ≤ alphabet x K := by
  have hr : 1 ≤ 2^rank x K := Nat.two_pow_pos _
  exact (show 2 ≤ 2^rank x K + 2^rank x K by omega).trans
    (capacity_min _ (Nat.succ_pos _))

theorem generated_table (A C R : ℝ) (dual : Bool)
    (ha : (HaarFinalParam.power countPower:ℝ) ≤ a) (hB : 0 < B) :
    ∃ (e : ℕ) (Q : ∀ z, Circuit (width A C R B a dual z)),
      Uniform parameters _ Q ∧ Uniform parameters _ (fun z => dagger (Q z)) ∧
      ∀ {N : ℕ → ℕ} (D : ∀ z, Circuit (N z)) {x K : ℕ}, evolutionReady a (accuracy B a) (L x) →
        1 ≤ d x → (d x:ℝ) ≤ Real.exp (a*L x) → (K:ℝ) ≤ Real.exp (a*L x) →
        2^bits (L x) countPower (d x) ≤ K →
        ∀ (h : ℕ) (i : Fin (digits A C x)) (u : Fin (outer R a dual x)),
          let S := compile (B:=B) D K h i u (Q x)
          Ledger D e K B a x S ∧
            (ExteriorJoin.SwapAction (D (key B a x K)) (32*precision B a x)
              ((alphabet x K)^2) (alphabet x K) (Real.exp (-(precision B a x:ℝ))) →
            Accurate N K h B i u S) := by
  obtain ⟨e,he⟩ := dense_tables A C R B a dual
  obtain ⟨Q,hq,hq',hload⟩ := Timer.loaded_gate A C R B a dual
  refine ⟨e,Q,hq,hq',?_⟩
  intro N D x K hL hd hd' hK hs h i u S
  have h₀ : 240 ≤ L x := hL.1
  have hg : 2^groups x K = Moments.groupCount K (bits (L x) countPower (d x)) := rfl
  have hr : 2^rank x K = Moments.groupSize K (bits (L x) countPower (d x)) := rfl
  obtain ⟨ht,hc,hp,hε,hk⟩ := precision_bounds hL ha hB hd' hK
  obtain ⟨hcost,s,hread,hstart,_⟩ := hload x h₀ hd
  refine ⟨he D h₀ hK ht hc hk hg hr hs i u (Q x) hcost h 0 (capacity_min _ (Nat.succ_pos _)),?_⟩
  intro hF
  unfold Accurate
  intro j w p m E k l G hG T hT h₁ h₂ tags htags v z ψ hψ hn
  exact dense_error hg hr hL ha hB hd hd' hG T hT h₁ h₂ tags htags i u hread hstart hp v z
    hF (Real.exp_pos _).le hε ψ hψ hn

theorem generated_key (A C R : ℝ) (dual : Bool)
    (ha : (HaarFinalParam.power countPower:ℝ) ≤ a) (hB : 0 < B) :
    ∃ (e : ℕ) (Q : ∀ z, Circuit (width A C R B a dual z)),
      Uniform parameters _ Q ∧ Uniform parameters _ (fun z => dagger (Q z)) ∧
      ∀ {x K : ℕ}, evolutionReady a (accuracy B a) (L x) →
        1 ≤ d x → (d x:ℝ) ≤ Real.exp (a*L x) → (K:ℝ) ≤ Real.exp (a*L x) →
        2^bits (L x) countPower (d x) ≤ K →
        ∀ (h : ℕ) (i : Fin (digits A C x)) (u : Fin (outer R a dual x)),
          let S := compile (B:=B) D K h i u (Q x)
          Ledger D e K B a x S ∧
            (ExteriorJoin.SwapAction (D (key B a x K)) (32*precision B a x)
              ((alphabet x K)^2) (alphabet x K) (Real.exp (-(precision B a x:ℝ))) →
            Accurate N K h B i u S) := by
  obtain ⟨e,Q,hq,hq',h⟩ := generated_table A C R dual ha hB
  exact ⟨e,Q,hq,hq',h D⟩

theorem generated_oracle (A C R : ℝ) (dual : Bool)
    (ha : (HaarFinalParam.power countPower:ℝ) ≤ a) (hB : 0 < B)
    (hw : Oracle D) :
    ∃ (e : ℕ) (Q : ∀ z, Circuit (width A C R B a dual z)),
      Uniform parameters _ Q ∧ Uniform parameters _ (fun z => dagger (Q z)) ∧
      ∀ {x K : ℕ}, evolutionReady a (accuracy B a) (L x) →
        1 ≤ d x → (d x:ℝ) ≤ Real.exp (a*L x) → (K:ℝ) ≤ Real.exp (a*L x) →
        2^bits (L x) countPower (d x) ≤ K →
        ∀ (h : ℕ) (i : Fin (digits A C x)) (u : Fin (outer R a dual x)),
          let S := compile (B:=B) D K h i u (Q x)
          Ledger D e K B a x S ∧ Accurate N K h B i u S := by
  obtain ⟨e,Q,hq,hq',hh⟩ := generated_key (D:=D) A C R dual ha hB
  refine ⟨e,Q,hq,hq',?_⟩
  intro x K hL hd hd' hK hs h i u S
  obtain ⟨hb,hc⟩ := hh hL hd hd' hK hs h i u
  have ht := (precision_bounds hL ha hB hd' hK).1
  have he := (size_device (w:=rank x K) B hL.1 hK rfl hs).2.1
  exact ⟨hb,hc (hw (alphabet x K) (precision B a x) (alphabet_min x K) ht he)⟩

theorem generated_visits (A C R : ℝ) (dual : Bool)
    (ha : (HaarFinalParam.power countPower:ℝ) ≤ a) (hB : 0 < B)
    (hw : MainSwap.Whole p c f D) :
    ∃ (e : ℕ) (Q : ∀ z, Circuit (width A C R B a dual z)),
      Uniform parameters _ Q ∧ Uniform parameters _ (fun z => dagger (Q z)) ∧
      ∀ {x K : ℕ}, evolutionReady a (accuracy B a) (L x) →
        1 ≤ d x → (d x:ℝ) ≤ Real.exp (a*L x) → (K:ℝ) ≤ Real.exp (a*L x) →
        2^bits (L x) countPower (d x) ≤ K →
        ∀ (h : ℕ) (i : Fin (digits A C x)) (u : Fin (outer R a dual x)),
          let S := compile (B:=B) D K h i u (Q x)
          Ledger D e K B a x S ∧ Accurate N K h B i u S :=
  generated_oracle A C R dual ha hB (oracle_of_whole hw)

theorem generated (A C R : ℝ) (dual : Bool)
    (ha : (HaarFinalParam.power countPower:ℝ) ≤ a) (hB : 0 < B)
    (hw : MainSwap.Whole p c f D) :
    ∃ (e : ℕ) (Q : ∀ z, Circuit (width A C R B a dual z)),
      Uniform parameters _ Q ∧ Uniform parameters _ (fun z => dagger (Q z)) ∧
      ∀ {x K : ℕ}, evolutionReady a (accuracy B a) (L x) →
        1 ≤ d x → (d x:ℝ) ≤ Real.exp (a*L x) → (K:ℝ) ≤ Real.exp (a*L x) →
        2^bits (L x) countPower (d x) ≤ K →
        ∀ (h : ℕ) (i : Fin (digits A C x)) (u : Fin (outer R a dual x)),
          let S := compile (B:=B) D K h i u (Q x)
          Paid D e K B a x S ∧ Accurate N K h B i u S := by
  obtain ⟨e,Q,hq,hq',hh⟩ := generated_visits A C R dual ha hB hw
  refine ⟨e,Q,hq,hq',?_⟩
  intro x K hL hd hd' hK hs h i u
  obtain ⟨hb,hc⟩ := hh hL hd hd' hK hs h i u
  exact ⟨hb.paid,hc⟩

end FourierSchur.ExteriorFlow.Program.Machine

end
end

-- Exterior Flow Dense Design
section

/-! The seed register is exactly the one-hot word of the installed
rational walk. The encoding and the circuit share one concrete layout. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 8600
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 1800
noncomputable section
namespace FourierSchur.ExteriorFlow.Program.Machine
open Model Model.Generation EffectiveLibraryBits
open HaarFinalParam (bits)
open OriginalAlphabet.PulseAddress.Bank.All
open OriginalAlphabet.GridPrinter.Request (parse_fast)
open OriginalAlphabet.Hot.Actual (fast_length fast_choices fast_bits)
open OriginalAlphabet.RationalPair (library)
open OriginalAlphabet.Hot (key_injective)
open PaddedPhysical (countPower blockHamiltonian SetZero)
open ExteriorTint.Masked (shell room shell_norm)
open PulseSlot.Variable (Frame)
open HaarLoops (States)
open NandCompiler (zeros)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {A C R B a : ℝ} {dual : Bool} {x K k l : ℕ}

def seeds (a : ℝ) (x : ℕ) :=
  library.length (L x) (d x) a * library.choices (bits (L x) countPower (d x))

theorem seeds_fast (a : ℝ) : Fast (seeds a) :=
  OriginalAlphabet.GridPrinter.fmul (fast_length a L_fast parse_fast.snd.snd.snd.fst)
    (fast_choices (fast_bits countPower L_fast parse_fast.snd.snd.snd.fst))

theorem domain (x K : ℕ) : 2^groups x K * 2^rank x K = 2^bits (L x) countPower (d x) :=
  Moments.group_partition K _

theorem fits (v : PulseSlot.Variable.Frame (groups x K) (rank x K) K k) (hk : k ≤ d x*d x) :
    k ≤ 2^groups x K * 2^rank x K * 2^rank x K := by
  have hd : d x ≤ 2^bits (L x) countPower (d x) :=
    (le_max_left (d x) _).trans (Nat.le_pow_clog (by decide) _)
  rw [domain]
  exact Moments.padded_capacity le_rfl hd v.le hk

def embed (N : ℕ → ℕ) (A C R B a : ℝ) (dual : Bool) (hL : 240 ≤ L x)
    (v : PulseSlot.Variable.Frame (groups x K) (rank x K) K k) (z : PulseSlot.Variable.Frame (groups x K) (rank x K) K l)
    (ψ : States k l (2^groups x K) (2^rank x K)) :
    Space (wires N A C R B a dual x K (seeds a x)) :=
  let p := 32*precision B a x
  let m := device N B a x K
  let E := Control.flat (width A C R B a dual x + (2*p+4) + room K (groups x K) (rank x K) + m)
    (seeds a x)
  encoded (p:=p) (m:=m) dual (library.sampler (domain x K) hL a) E
    (OriginalAlphabet.Hot.key (domain x K) hL a) (zeros _) (shell v z) ψ

theorem embed_unit (N : ℕ → ℕ) (A C R B a : ℝ) (dual : Bool) (hL : 240 ≤ L x)
    (v : PulseSlot.Variable.Frame (groups x K) (rank x K) K k) (z : PulseSlot.Variable.Frame (groups x K) (rank x K) K l)
    (ψ : States k l (2^groups x K) (2^rank x K)) (hψ : ‖ψ‖ = 1) :
    ‖embed N A C R B a dual hL v z ψ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow]
  dsimp only [embed,encoded,bundle,wires]
  erw [tagged_energy _ _ (key_injective (domain x K) hL a)]
  simp only [physical,LinearIsometry.norm_map,shell_norm]
  exact ExteriorHaar.seed_energy (library.sampler (domain x K) hL a) dual ψ hψ

def Works (N : ℕ → ℕ) (K : ℕ) (B : ℝ) (hL : 240 ≤ L x) (i : Fin (digits A C x))
    (u : Fin (outer R a dual x)) (S : Circuit (wires N A C R B a dual x K (seeds a x))) : Prop :=
  ∀ {k l : ℕ}, k ≤ d x*d x → l ≤ d x*d x →
    ∀ (v : PulseSlot.Variable.Frame (groups x K) (rank x K) K k) (z : PulseSlot.Variable.Frame (groups x K) (rank x K) K l)
      (ψ : States k l (2^groups x K) (2^rank x K)), SetZero ψ → ‖ψ‖ = 1 →
      let J := embed N A C R B a dual hL v z
      let y := QueryPrecision.evolution
        (blockHamiltonian k l (2^groups x K*2^rank x K) dual)
        (2^groups x K*2^rank x K:ℕ) (angle i u) ψ
      ‖J ψ‖ = 1 ∧ ‖Model.run S (J ψ) - J y‖ ≤ Real.exp (-B*L x) ∧
        ‖Model.run (dagger S) (J y) - J ψ‖ ≤ Real.exp (-B*L x)

theorem concrete {N : ℕ → ℕ} (hL : 240 ≤ L x)
    {i : Fin (digits A C x)} {u : Fin (outer R a dual x)}
    {S : Circuit (wires N A C R B a dual x K (seeds a x))}
    (hS : Accurate N K (seeds a x) B i u S) : Works N K B hL i u S := by
  intro k l hk hl v z ψ hψ hn J y
  constructor
  · have hu := embed_unit (x:=x) (K:=K) (k:=k) (l:=l) N A C R B a dual hL v z ψ hn
    dsimp only [J]
    with_reducible exact hu
  dsimp only [Accurate] at hS
  have act := hS (k:=k) (l:=l) (OriginalAlphabet.coefficient_lower a) (library.sampler (domain x K) hL a)
    (library.sampler_good (domain x K) hL a) (fits v hk) (fits z hl)
    (OriginalAlphabet.Hot.key (domain x K) hL a) (key_injective (domain x K) hL a) v z ψ hψ hn
  dsimp only [J,y,embed]
  with_reducible exact act

end FourierSchur.ExteriorFlow.Program.Machine

end
end

-- Exterior Tint Place Bill
section

/-! Adding an idle reference preserves the printed query list,
precision, ordinary gate count and charged square sum exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model (Circuit Layout dagger)
open Control (place place_length)
open MainSwap (library)
open ExteriorFlow.Program.Machine (Paid)
open QueryPhysical (Billed)
open PulseSlot.Visit (dagger_embed)
open scoped Classical
variable {n m h g T r e K x : ℕ} {a B : ℝ} {N : ℕ → ℕ}
  {D : ∀ z, Circuit (N z)} {S : Circuit n} {cs : List ℕ}

theorem reference_bill (E : Layout m n h) (hs : Billed (library D T r) S g cs) :
    Billed (library D T r) (place E S) g cs := by
  induction hs with
  | gates F =>
    simpa only [place_length] using Billed.gates (lib:=library D T r) (place E F)
  | call hf =>
    obtain ⟨t,ht,ht',hb,hb',j,hj,hh,hf⟩ := hf
    refine Billed.call ⟨t,ht,ht',hb,hb',j,hj,hh,?_⟩
    exact hf.imp (fun h => .embed E h) (fun h => .embed E h)
  | seq _ _ h₁ h₂ =>
    rw [place,List.map_append]
    exact .seq h₁ h₂

theorem reference_paid (E : Layout m n h) (hs : Paid D e K B a x S) :
    Paid D e K B a x (place E S) := by
  obtain ⟨g,cs,hg,hcs,hb,h₀,h₁,h₂⟩ := hs
  refine ⟨g,cs,hg,hcs,hb,reference_bill E h₀,?_,(place_length E S).trans h₂⟩
  rw [dagger_embed]
  exact reference_bill E h₁

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Flow Dense Family
section

/-! One binary request printer for the dense segment and its inverse.
The key contains the problem, positive mask width, signed digit and
outer contraction index. There is no schedule or seed input. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8800
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 1800
noncomputable section
namespace FourierSchur.ExteriorFlow.Program.Machine
open Model Model.Generation EffectiveLibraryBits
open EffectiveLibraryBinary (nat_sub)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd)
open OriginalAlphabet.PulseAddress (total fast_total accuracy)
open OriginalAlphabet.PulseAddress.Bank (total_pos)
open OriginalAlphabet.PulseAddress.Bank.All
open PaddedPhysical (countPower)
open HaarFinalParam (bits degree)
open PulseGrid (evolutionReady)
variable {A C R B a p c : ℝ} {dual : Bool} {x K e f : ℕ}
variable {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

theorem outer_positive (R a : ℝ) (dual : Bool) (x : ℕ) : 0 < outer R a dual x := by
  have h := stride_pos R a dual x
  rw [stride_eq] at h
  exact Nat.pos_of_mul_pos_right h

theorem outer_fast (R a : ℝ) (dual : Bool) : Fast (outer R a dual) := by
  have he : outer R a dual = fun x => stride R a dual x / total (L x) := by
    funext x
    rw [stride_eq,Nat.mul_div_cancel _ (total_pos (show 0<L x from Nat.succ_pos _))]
  rw [he]
  exact TMDiv.nat_div.comp ((stride_fast R a dual).pair (fast_total.comp L_fast))

def request (x K i u : ℕ) := Nat.pair (Nat.pair x (K-1)) (Nat.pair i u)

def decode (D : ∀ z, Circuit (N z)) (Q : ∀ z, Circuit (width A C R B a dual z))
    (x K i u : ℕ) : Σ n, Circuit n :=
  let j : Fin (digits A C x) := ⟨min i (digits A C x-1),by
    have h : 0 < digits A C x := Nat.succ_pos _
    omega⟩
  let t : Fin (outer R a dual x) := ⟨min u (outer R a dual x-1),by
    have := outer_positive R a dual x
    omega⟩
  ⟨_,compile (B:=B) D K (seeds a x) j t (Q x)⟩

def printed (D : ∀ z, Circuit (N z)) (Q : ∀ z, Circuit (width A C R B a dual z))
    (z : ℕ) : Σ n, Circuit n :=
  decode D Q z.unpair.1.unpair.1 (z.unpair.1.unpair.2+1) z.unpair.2.unpair.1 z.unpair.2.unpair.2

theorem printed_at (D : ∀ z, Circuit (N z)) (Q : ∀ z, Circuit (width A C R B a dual z))
    (hk : 1 ≤ K) (i : Fin (digits A C x)) (u : Fin (outer R a dual x)) :
    printed D Q (request x K i.val u.val) =
      ⟨_,compile (B:=B) D K (seeds a x) i u (Q x)⟩ := by
  have hi : i.val ≤ digits A C x-1 := by omega
  have hu : u.val ≤ outer R a dual x-1 := by omega
  simp only [printed,request,Nat.unpair_pair,Nat.sub_add_cancel hk]
  simp only [decode,
    min_eq_left hi,min_eq_left hu]

def Generated (V : ℕ → Σ n, Circuit n) : Prop :=
  Fast (fun z => (V z).1) ∧ Uniform parameters _ (fun z => (V z).2) ∧
    Uniform parameters _ (fun z => dagger (V z).2)

theorem printer {Q : ∀ z, Circuit (width A C R B a dual z)}
    (hq : Uniform parameters _ Q) (hn : Fast N) (hf : Uniform parameters _ D) :
    Generated (printed D Q) := by
  let X := fun z : ℕ => z.unpair.1.unpair.1
  let I := fun z : ℕ => (⟨min z.unpair.2.unpair.1 (digits A C (X z)-1),by
    have h : 0 < digits A C (X z) := Nat.succ_pos _
    omega⟩ : Fin (digits A C (X z)))
  let U := fun z : ℕ => (⟨min z.unpair.2.unpair.2 (outer R a dual (X z)-1),by
    have := outer_positive R a dual (X z)
    omega⟩ : Fin (outer R a dual (X z)))
  have hx : Fast X := TMPair.unpair.fst.comp TMPair.unpair.fst
  have hi : Fast (fun z => (I z).val) := Timer.fast_min (TMPair.unpair.fst.comp TMPair.unpair.snd)
    (nat_sub.comp (((digits_fast A C).comp hx).pair (fast_const 1)))
  have hu : Fast (fun z => (U z).val) := Timer.fast_min (TMPair.unpair.snd.comp TMPair.unpair.snd)
    (nat_sub.comp (((outer_fast R a dual).comp hx).pair (fast_const 1)))
  exact print (I:=I) (U:=U) hq hn hf hx
    (fadd (TMPair.unpair.snd.comp TMPair.unpair.fst) (fast_const 1)) (fun _ => Nat.succ_pos _)
    ((seeds_fast a).comp hx) hi hu

def bound (p c : ℝ) (f e : ℕ) (B a : ℝ) (x K : ℕ) : ℝ :=
  let r := (4*max (d x) K*(L x)^degree countPower) / d x
  (K*(L x)^e:ℕ) + (K*(L x)^e:ℕ)*((r:ℝ)^(p-2) * MainSwap.surcharge c f (precision B a x) 0)

theorem paid_length {n : ℕ} {S : Circuit n} (hp : 2 ≤ p) (hc : 0 < c)
    (hw : MainSwap.Whole p c f D) (hd : 1 ≤ d x) (h : Paid D e K B a x S) :
    (S.length:ℝ) ≤ bound p c f e B a x K := by
  obtain ⟨g,cs,hg,hs,hc',hb,_⟩ := h
  let r := (4*max (d x) K*(L x)^degree countPower) / d x
  have h₀ : ∀ z ∈ cs, (z:ℝ) ≤ (r:ℝ) := by
    intro z hz
    exact Nat.cast_le.mpr ((Nat.le_div_iff_mul_le hd).mpr
      ((Nat.mul_comm z (d x)).trans_le (hc' z hz)))
  have h₁ := MainSwap.surcharge_nonneg hc f (precision B a x) 0
  exact (MainSwap.paid_cost hp hc hw hb h₀).trans
    (add_le_add (Nat.cast_le.mpr hg) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs)
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg r) _) h₁)))

theorem family (A C R : ℝ) (dual : Bool)
    (ha : (HaarFinalParam.power countPower:ℝ) ≤ a) (hB : 0 < B)
    (hp : 2 ≤ p) (hyp : MainSwap.Hypothesis p) :
    ∃ (c : ℝ) (f e : ℕ) (N : ℕ → ℕ) (D : ∀ z, Circuit (N z)) (V : ℕ → Σ n, Circuit n),
      0 < c ∧ Fast N ∧ Uniform parameters _ D ∧ Uniform parameters _ (fun z => dagger (D z)) ∧
      MainSwap.Whole p c f D ∧ Generated V ∧
      ∀ {x K : ℕ} (hL : evolutionReady a (accuracy B a) (L x)), 1 ≤ d x →
        (d x:ℝ) ≤ Real.exp (a*L x) → (K:ℝ) ≤ Real.exp (a*L x) →
        2^bits (L x) countPower (d x) ≤ K →
        ∀ (i : Fin (digits A C x)) (u : Fin (outer R a dual x)),
          ∃ S : Circuit (wires N A C R B a dual x K (seeds a x)),
            V (request x K i.val u.val) = ⟨_,S⟩ ∧
            Paid D e K B a x S ∧ (S.length:ℝ) ≤ bound p c f e B a x K ∧
              Works N K B hL.1 i u S := by
  obtain ⟨c,f,N,D,hc,hn,_,hf,hf',hw⟩ := MainSwap.positive_book hp hyp
  obtain ⟨e,Q,hq,_,h⟩ := generated A C R dual ha hB hw
  refine ⟨c,f,e,N,D,printed D Q,hc,hn,hf,hf',hw,printer hq hn hf,?_⟩
  intro x K hL hd hd' hk hs i u
  obtain ⟨hb,hs'⟩ := h hL hd hd' hk hs (seeds a x) i u
  exact ⟨_,printed_at D Q ((Nat.two_pow_pos _).trans_le hs) i u,hb,paid_length hp hc hw hd hb,
    concrete hL.1 hs'⟩

end FourierSchur.ExteriorFlow.Program.Machine

end
end

-- Exterior Tint Reference
section

/-! Coherent execution of the generated dense program. The two input
lengths, their physical frame masks, seed distributions, and auxiliary
labels can depend on the external reference. The circuit, clock, error
and call list are common to all occupied sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 7800
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1630
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model (Bits Circuit Layout Space run dagger)
open Model.Generation (Uniform)
open Control (place)
open HaarLoops (States)
open OriginalAlphabet.PulseAddress (accuracy)
open OriginalAlphabet.PulseAddress.Bank.All
open PaddedPhysical (SetZero countPower blockHamiltonian)
open ExteriorFlow.Program.Machine (wires rank groups precision device compile Accurate Paid generated)
open ExteriorTint.Masked (room)
open PulseSlot.Variable (Frame)
open HaarFinalParam (cut bits)
open SmallEraseTM (parameters)
open NandCompiler (zeros)
open PulseGrid (evolutionReady)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {A C R B a c p : ℝ} {dual : Bool} {x K h n m e f : ℕ}
    {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)}

attribute [local irreducible] groups rank L d
structure Sector (a : ℝ) (x K h : ℕ) where
  k : ℕ
  l : ℕ
  G : ℝ
  large : 128*(a+1) ≤ G
  T : Haar.Design (2^groups x K*2^rank x K)
  good : T.Good (4*cut (L x) countPower) (Real.exp (-(G*cut (L x) countPower*L x)))
  left : k ≤ 2^groups x K*2^rank x K*2^rank x K
  right : l ≤ 2^groups x K*2^rank x K*2^rank x K
  tags : Fin T.n → Bits h
  distinct : Function.Injective tags
  v : PulseSlot.Variable.Frame (groups x K) (rank x K) K k
  z : PulseSlot.Variable.Frame (groups x K) (rank x K) K l

namespace Sector
variable (s : Sector a x K h)

abbrev State := States s.k s.l (2^groups x K) (2^rank x K)

def embed (N : ℕ → ℕ) (A C R B : ℝ) (dual : Bool) :
    State s →ₗᵢ[ℂ] Space (wires N A C R B a dual x K h) :=
  let p := 32*precision B a x
  let m := device N B a x K
  let E := Control.flat (OriginalAlphabet.PulseAddress.Bank.All.width A C R B a dual x + (2*p+4) +
    room K (groups x K) (rank x K) + m) h
  coordinate (p:=p) (m:=m) dual s.T E s.tags (zeros (OriginalAlphabet.PulseAddress.Bank.All.width A C R B a dual x))
    s.v s.z s.distinct

def move (i : Fin (digits A C x)) (u : Fin (outer R a dual x)) : HaarTrace.Op (State s) :=
  QueryPrecision.evolution (blockHamiltonian s.k s.l (2^groups x K*2^rank x K) dual)
    (2^groups x K*2^rank x K:ℕ) (angle i u)

theorem run_error {i : Fin (digits A C x)} {u : Fin (outer R a dual x)}
    {S : Circuit (wires N A C R B a dual x K h)} (ha : Accurate N K h B i u S)
    (ψ : State s) (hψ : SetZero ψ) :
    let J := s.embed N A C R B dual
    ‖run S (J ψ) - J (s.move i u ψ)‖ ≤ Real.exp (-B*L x) * ‖J ψ‖ := by
  intro J
  exact relative S J (s.move i u)
    (fun y hy hn => (ha s.large s.T s.good s.left s.right s.tags s.distinct s.v s.z y hy hn).1)
    ψ hψ

end Sector

variable {I : Type} [Fintype I]

def joint (N : ℕ → ℕ) (B : ℝ) (i : Fin (digits A C x)) (u : Fin (outer R a dual x))
    (E : Layout n (wires N A C R B a dual x K h) m)
    (tag : I → Bits m) (sectors : I → Sector a x K h)
    (ψ : ∀ t, (sectors t).State) (last : Bool) : Space n :=
  stack E tag fun t =>
    let s := sectors t
    s.embed N A C R B dual (if last then s.move i u (ψ t) else ψ t)

theorem joint_error {i : Fin (digits A C x)} {u : Fin (outer R a dual x)}
    {S : Circuit (wires N A C R B a dual x K h)} (ha : Accurate N K h B i u S)
    (E : Layout n (wires N A C R B a dual x K h) m)
    {tag : I → Bits m} (ht : Function.Injective tag) (sectors : I → Sector a x K h)
    (ψ : ∀ t, (sectors t).State) (hψ : ∀ t, SetZero (ψ t)) :
    let X := joint N B i u E tag sectors ψ false
    let Y := joint N B i u E tag sectors ψ true
    ‖X‖^2 = (∑ t, ‖ψ t‖^2) ∧
    ‖run (place E S) X - Y‖ ≤ Real.exp (-B*L x)*‖X‖ ∧
    ‖run (dagger (place E S)) Y - X‖ ≤ Real.exp (-B*L x)*‖X‖ := by
  intro X Y
  let J := fun t => (sectors t).embed N A C R B dual
  have hX : X = stack E tag (fun t => J t (ψ t)) := rfl
  rw [hX]
  constructor
  · unfold stack
    rw [ExteriorTint.Masked.branch_norm E ht]
    exact Finset.sum_congr rfl fun t _ => by rw [LinearIsometry.norm_map]
  exact reference S E ht (fun t => J t (ψ t)) (fun t => J t ((sectors t).move i u (ψ t)))
    (Real.exp_pos _).le (fun t => (sectors t).run_error ha (ψ t) (hψ t))

end FourierSchur.ExteriorTint.Local

end
end
