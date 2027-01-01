import FourierSchur.PulseCircuits.PrepareSample
import FourierSchur.PulseCircuits.PaddedClock
import FourierSchur.AlphabetCircuits.Port
import FourierSchur.AlphabetCircuits.FanRequest
import FourierSchur.AlphabetCircuits.ActiveKeysPulse

-- Pulse Slot Vacua Print Design Price
section

/-! Bounds with coefficients fixed by the library. No comparison of its
calibration constant with the input level is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open Model Model.Generation EffectiveLibraryBits
open NandCompiler (zeros ket)
open SmallEraseTM (parameters)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open OriginalAlphabet.ClockLift.Stripe (merge)
open OriginalAlphabet.GridPrinter (fadd fmul)
open PulseRoutePlace (transport relabel run_relabel transport_ket relabel_length)
open TMAdjoint (uniform_append uniform_dagger)
variable {n s k a : ℕ} {S K A W : ℕ → ℕ}

open OriginalAlphabet (designCoefficient coefficient_lower PairLibrary)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits group_fast local_fast)
open OriginalAlphabet.Fan.Request (limit level dim exponent input_fast limit_fast level_fast
  prefixSize prefix_fast)
open OriginalAlphabet.ActiveKeys (start spectator spectator_fast)
open OriginalAlphabet.RationalPair (library)
open HaarFinalParam (bits cut power)
open PaddedPhysical (countPower)
open Prepare (loader seed effort)

open OriginalAlphabet.VacuumGrid (seedSize)
open Polynomial (X eval_X eval_C eval_mul eval_add eval_pow eval_ofNat eval_one)
open OriginalAlphabet (order order_upper)
variable {L d K₀ : ℕ} {u : ℝ}

theorem word_bound (hL : 240 ≤ L) (hu : (power countPower:ℝ) ≤ u)
    (hd : (d:ℝ) ≤ Real.exp (u*L)) : bits L countPower d ≤ designCoefficient u*L := by
  have he := (HaarFinalParam.padded_size hL hu hd).2.2
  rw [Nat.cast_pow,Nat.cast_ofNat] at he
  have h := Real.log_le_log (by positivity : (0:ℝ) < 2^bits L countPower d) he
  rw [Real.log_pow,Real.log_exp] at h
  have hb : (1:ℝ)/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h₁ := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) (bits L countPower d))
  have h₂ : 2*(u+1) ≤ (designCoefficient u:ℝ) := by
    have h₀ := le_trans (Nat.cast_nonneg _) hu
    linarith only [coefficient_lower u,h₀]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) L)
  exact_mod_cast (show (bits L countPower d:ℝ) ≤ (designCoefficient u:ℝ)*L by
    linarith only [h,h₁,h₃])

def price (b t q j : ℕ) := 2*(b^3*(library.constant*t^4044)+1)*j*q*j

theorem seed_bound (hL : 240 ≤ L) (hu : (power countPower:ℝ) ≤ u)
    (hd : (d:ℝ) ≤ Real.exp (u*L)) :
    let b := designCoefficient u*L
    let t := L^(countPower+4)
    let q := designCoefficient u*t*L
    let j := b*(library.count+1)
    seedSize L d u ≤ price b t q j := by
  intro b t q j
  have hb := word_bound hL hu hd
  have ht := order_upper hL countPower
  have hj : library.choices (bits L countPower d) ≤ j :=
    Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans hb)
  have hc : cut L countPower ≤ t :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans ht
  have hq : OriginalAlphabet.accuracy L countPower u ≤ q :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
  have hs (n : ℕ) :
      bits L countPower d ^ 3 * (library.constant * OriginalAlphabet.order L countPower ^ n) + 1 ≤
        b^3 * (library.constant * t ^ n) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_left hb 3)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht n))) _
  unfold price seedSize PairLibrary.length PairLibrary.steps
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (hs 4044)) hj) hq) hj

def walkRule (b t q j : Polynomial ℕ) (k n : ℕ) : Polynomial ℕ :=
  2*(b^3*(Polynomial.C k*t^n)+1)*j*q*j

theorem walkRule_eval (b t q j : Polynomial ℕ) (k n L : ℕ) :
    (walkRule b t q j k n).eval L =
      2*((b.eval L)^3*(k*(t.eval L)^n)+1)*(j.eval L)*(q.eval L)*(j.eval L) := by
  simp only [walkRule,eval_add,eval_mul,eval_pow,eval_ofNat,eval_C,eval_one]

def seedRule (u : ℝ) : Polynomial ℕ :=
  let b := Polynomial.C (designCoefficient u) * X
  let t := X^(countPower + 4)
  let q := Polynomial.C (designCoefficient u) * t * X
  let j := b * Polynomial.C (library.count + 1)
  walkRule b t q j library.constant 4044

theorem seedRule_eval (u : ℝ) (L : ℕ) :
    let b := designCoefficient u*L
    let t := L^(countPower+4)
    let q := designCoefficient u*t*L
    let j := b*(library.count+1)
    (seedRule u).eval L = price b t q j := by
  simp only [seedRule,walkRule_eval,eval_mul,eval_C,eval_X,eval_pow,price]

theorem seed_budget (hL : 240 ≤ L) (hu : (power countPower:ℝ) ≤ u)
    (hd : (d:ℝ) ≤ Real.exp (u*L)) : seedSize L d u ≤ (seedRule u).eval L :=
  (seed_bound hL hu hd).trans_eq (seedRule_eval u L).symm

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Print Design Budget
section

/-! The two physical seed registers, all masked positions and both directions
of the word loader cost at most the capacity times a fixed polynomial. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open Model Model.Generation EffectiveLibraryBits
open NandCompiler (zeros ket)
open SmallEraseTM (parameters)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open OriginalAlphabet.ClockLift.Stripe (merge)
open OriginalAlphabet.GridPrinter (fadd fmul)
open PulseRoutePlace (transport relabel run_relabel transport_ket relabel_length)
open TMAdjoint (uniform_append uniform_dagger)
variable {n s k a : ℕ} {S K A W : ℕ → ℕ}

open OriginalAlphabet (designCoefficient coefficient_lower PairLibrary)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits group_fast local_fast)
open OriginalAlphabet.Fan.Request (limit level dim exponent input_fast limit_fast level_fast
  prefixSize prefix_fast)
open OriginalAlphabet.ActiveKeys (start spectator spectator_fast)
open OriginalAlphabet.RationalPair (library)
open HaarFinalParam (bits cut power)
open PaddedPhysical (countPower)
open Prepare (loader seed effort)

open OriginalAlphabet.VacuumGrid (seedSize)
open Polynomial (X eval_X eval_C eval_mul eval_add eval_pow eval_ofNat eval_one)
open OriginalAlphabet (order order_upper)
variable {L d K₀ : ℕ} {u : ℝ}

open OriginalAlphabet.Fan

attribute [local irreducible] seedRule

def samplerRule (a : ℝ) : Polynomial ℕ :=
  2*(Polynomial.C (designCoefficient a)*X+3) + 96*seedRule a

theorem samplerRule_eval (a : ℝ) (L : ℕ) :
    (samplerRule a).eval L =
      2*(designCoefficient a*L+3) + 96*(seedRule a).eval L := by
  simp only [samplerRule,eval_add,eval_mul,eval_ofNat,eval_C,eval_X]

theorem tally {p w b N S₀ : ℕ} (hk : 1 ≤ K₀) (hb : p+w ≤ b) (hs : N ≤ S₀) :
    Masked.total K₀ p w + 2*N + (N+(K₀+K₀)*(23*N)) + (N+(K₀+K₀)*(23*N)) ≤
      K₀ * (2*(b+3)+96*S₀) := by
  calc
    _ = K₀*(2*(p+w+3)) + (4*N+K₀*(92*N)) := by unfold Masked.total; ring
    _ ≤ K₀*(2*(b+3)) + (K₀*(4*S₀)+K₀*(92*S₀)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hb _)))
        (Nat.add_le_add ((Nat.mul_le_mul_left 4 hs).trans (Nat.le_mul_of_pos_left _ hk))
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)))
    _ = _ := by ring

theorem sampler_budget (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) (z : ℕ)
    (hL : 240 ≤ Request.level z) (hu : (power countPower:ℝ) ≤ a)
    (hd : (dim z:ℝ) ≤ Real.exp (a*Request.level z)) :
    Masked.total (Request.limit z) (groupBits z) (localBits z) + memory a z +
      (sampler A C a dual ha z).length + (dagger (sampler A C a dual ha z)).length ≤
    Request.limit z * (samplerRule a).eval (Request.level z) := by
  have hb := word_bound hL hu hd
  rw [bit_sum z] at hb
  rw [dagger_cost,sampler_length,memory_size,samplerRule_eval]
  exact tally (Nat.succ_pos _) hb (seed_budget hL hu hd)

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Print Design Clock
section

/-! Include the wires of the spectator clock, including its command tables,
in the same linear-in-capacity accounting as the seed. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open Model Model.Generation EffectiveLibraryBits
open NandCompiler (zeros ket)
open SmallEraseTM (parameters)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open OriginalAlphabet.ClockLift.Stripe (merge)
open OriginalAlphabet.GridPrinter (fadd fmul)
open PulseRoutePlace (transport relabel run_relabel transport_ket relabel_length)
open TMAdjoint (uniform_append uniform_dagger)
variable {n s k a : ℕ} {S K A W : ℕ → ℕ}

open OriginalAlphabet (designCoefficient coefficient_lower PairLibrary)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits group_fast local_fast)
open OriginalAlphabet.Fan.Request (limit level dim exponent input_fast limit_fast level_fast
  prefixSize prefix_fast)
open OriginalAlphabet.ActiveKeys (start spectator spectator_fast)
open OriginalAlphabet.RationalPair (library)
open HaarFinalParam (bits cut power)
open PaddedPhysical (countPower)
open Prepare (loader seed effort)

open OriginalAlphabet.VacuumGrid (seedSize)
open Polynomial (X eval_X eval_C eval_mul eval_add eval_pow eval_ofNat eval_one)
open OriginalAlphabet (order order_upper)
variable {L d K₀ : ℕ} {u : ℝ}

open OriginalAlphabet.Fan
open OriginalAlphabet.GridPrinter.Request (Input)
open OriginalAlphabet (dataSize)
open OriginalAlphabet.PulseAddress.Bank (All.rate)
open OriginalAlphabet.Fan.Request (input)
attribute [local irreducible] seedRule

open OriginalAlphabet.Commands (size tape_size polynomial)
open OriginalAlphabet.Retained.Timed (clock)
open OriginalAlphabet.Tape (work index)

attribute [local irreducible] polynomial

def widthRule (x b : ℕ) (P Q : Polynomial ℕ) : Polynomial ℕ :=
  (2*(Polynomial.C x*X)+4) + (2*(Polynomial.C b*X+1) + P) + Q

theorem widthRule_eval (x b : ℕ) (P Q : Polynomial ℕ) (L : ℕ) :
    (widthRule x b P Q).eval L = (2*(x*L)+4) + (2*(b*L + 1) + P.eval L) + Q.eval L := by
  simp only [widthRule,eval_add,eval_mul,eval_C,eval_ofNat,eval_X,eval_one]

def clockRule (A C a : ℝ) (dual : Bool) : Polynomial ℕ :=
  widthRule (OriginalAlphabet.PulseAddress.Bank.All.rate A C) (designCoefficient a)
    (seedRule a) (polynomial A C a dual)

theorem clockRule_eval (A C a : ℝ) (dual : Bool) (L : ℕ) :
    (clockRule A C a dual).eval L =
      (2*(OriginalAlphabet.PulseAddress.Bank.All.rate A C*L)+4) +
        (2*(designCoefficient a*L + 1) + (seedRule a).eval L) +
        (polynomial A C a dual).eval L := by
  exact widthRule_eval _ _ _ _ _

theorem clock_size (A C a : ℝ) (dual : Bool) (k l L d j : ℕ) :
    let x : Input := (k,l,L,d,j)
    OriginalAlphabet.Commands.size A C a dual x =
      (2*(OriginalAlphabet.PulseAddress.Bank.All.rate A C*L)+4) +
       ((k+l)*(bits L countPower d+1)+seedSize L d a) +
       (work A C a dual x + work A C a dual x + index A C a dual x * 6) := by
  intro x
  unfold OriginalAlphabet.Commands.size OriginalAlphabet.Commands.extra
    OriginalAlphabet.Select.width OriginalAlphabet.Tape.width
    OriginalAlphabet.Opening.width OriginalAlphabet.Retained.Timed.clock
  simp only [Nat.add_assoc]
  rfl

theorem table_budget (A C a : ℝ) (dual : Bool) (k l j : ℕ)
    (hL : 240 ≤ L) (hd : 1 ≤ d) :
    let x : Input := (k,l,L,d,j)
    work A C a dual x + work A C a dual x + index A C a dual x * 6 ≤
      (polynomial A C a dual).eval L := by
  intro x
  obtain ⟨hi,hw⟩ := tape_size A C a dual k l j hL hd
  rw [OriginalAlphabet.Commands.eval A C a dual k l j (by omega : 1 ≤ L) d]
  dsimp only [x]
  omega

theorem clock_budget (A C a : ℝ) (dual : Bool) (k l j : ℕ)
    (hk : k ≤ K₀) (hl : l ≤ K₀) (hK : 1 ≤ K₀)
    (hL : 240 ≤ L) (hu : (power countPower:ℝ) ≤ a) (hd : 1 ≤ d)
    (hD : (d:ℝ) ≤ Real.exp (a*L)) :
    OriginalAlphabet.Commands.size A C a dual (k,l,L,d,j) ≤ K₀ * (clockRule A C a dual).eval L := by
  have hb := word_bound hL hu hD
  have he := seed_budget hL hu hD
  have ht := table_budget A C a dual k l j hL hd
  rw [clock_size,clockRule_eval,Nat.mul_add K₀,Nat.mul_add K₀,Nat.mul_add K₀ _ ((seedRule a).eval L),
    ← Nat.mul_assoc K₀ 2 (designCoefficient a * L + 1)]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_left _ hK)
    (Nat.add_le_add (Nat.mul_le_mul (by omega) (Nat.add_le_add_right hb _))
      (he.trans (Nat.le_mul_of_pos_left _ hK)))) (ht.trans (Nat.le_mul_of_pos_left _ hK))

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Print Design Initial
section

/-! Cost of the entire input register and the shared sampler in the two
directions, from the binary request. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open Model Model.Generation EffectiveLibraryBits
open NandCompiler (zeros ket)
open SmallEraseTM (parameters)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open OriginalAlphabet.ClockLift.Stripe (merge)
open OriginalAlphabet.GridPrinter (fadd fmul)
open PulseRoutePlace (transport relabel run_relabel transport_ket relabel_length)
open TMAdjoint (uniform_append uniform_dagger)
variable {n s k a : ℕ} {S K A W : ℕ → ℕ}

open OriginalAlphabet (designCoefficient coefficient_lower PairLibrary)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits group_fast local_fast)
open OriginalAlphabet.Fan.Request (limit level dim exponent input_fast limit_fast level_fast
  prefixSize prefix_fast)
open OriginalAlphabet.ActiveKeys (start spectator spectator_fast)
open OriginalAlphabet.RationalPair (library)
open HaarFinalParam (bits cut power)
open PaddedPhysical (countPower)
open Prepare (loader seed effort)

open OriginalAlphabet.VacuumGrid (seedSize)
open Polynomial (X eval_X eval_C eval_mul eval_add eval_pow eval_ofNat eval_one)
open OriginalAlphabet (order order_upper)
variable {L d K₀ : ℕ} {u : ℝ}

open OriginalAlphabet.Fan
open OriginalAlphabet.GridPrinter.Request (Input)
open OriginalAlphabet (dataSize)
open OriginalAlphabet.PulseAddress.Bank (All.rate)
open OriginalAlphabet.Fan.Request (input)
attribute [local irreducible] seedRule

attribute [local irreducible] samplerRule clockRule Nat.unpair

theorem large_level (z : ℕ) (hL : 240 ≤ Request.level z) :
    Request.level z = (input z).2.2.1 := by
  have h : Request.level z = (input z).2.2.1 - 1 + 1 := by
    simp only [Request.level,OriginalAlphabet.PulseAddress.Bank.All.L,
      OriginalAlphabet.PulseAddress.Bank.All.off,OriginalAlphabet.Tape.request,
      OriginalAlphabet.GridPrinter.Request.parse_key]
  omega

theorem prefix_budget (A C a : ℝ) (dual : Bool) (z : ℕ)
    (hk : (input z).1 ≤ Request.limit z) (hl : (input z).2.1 ≤ Request.limit z)
    (hL : 240 ≤ Request.level z) (hu : (power countPower:ℝ) ≤ a)
    (hd : 1 ≤ dim z) (hD : (dim z:ℝ) ≤ Real.exp (a*Request.level z)) :
    prefixSize A C a dual z ≤ Request.limit z * (clockRule A C a dual).eval (Request.level z) := by
  have e := large_level z hL
  rw [e] at hD hL ⊢
  exact clock_budget (L:=(input z).2.2.1) (d:=dim z) (K₀:=Request.limit z)
    A C a dual (input z).1 (input z).2.1 (input z).2.2.2.2 hk hl
    (Nat.succ_pos _) hL hu hd hD

theorem charge {B M W n n' K₀ : ℕ} {P Q : Polynomial ℕ} (L : ℕ)
    (h : B+M+n+n' ≤ K₀*P.eval L) (hw : W ≤ K₀*Q.eval L) :
    B+(M+W)+n+n' ≤ K₀*(P+Q).eval L := by
  rw [eval_add,Nat.mul_add]
  omega

theorem initial_budget (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) (z : ℕ)
    (hk : (input z).1 ≤ Request.limit z) (hl : (input z).2.1 ≤ Request.limit z)
    (hL : 240 ≤ Request.level z) (hu : (power countPower:ℝ) ≤ a)
    (hd : 1 ≤ dim z) (hD : (dim z:ℝ) ≤ Real.exp (a*Request.level z)) :
    initial A C a dual z + (sampler A C a dual ha z).length +
        (dagger (sampler A C a dual ha z)).length ≤
      Request.limit z * (samplerRule a + clockRule A C a dual).eval (Request.level z) := by
  unfold initial OriginalAlphabet.ActiveKeys.start OriginalAlphabet.ActiveKeys.spectator
  exact charge (P:=samplerRule a) (Q:=clockRule A C a dual) (Request.level z)
    (sampler_budget A C a dual ha z hL hu hD) (prefix_budget A C a dual z hk hl hL hu hd hD)

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Print Top
section

/-! The initial data, command block, working copy and all fan-out ports.
The enlarged clock width is charged to two original spans. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open Model Model.Generation EffectiveLibraryBits
open NandCompiler (zeros ket)
open SmallEraseTM (parameters)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open OriginalAlphabet.ClockLift.Stripe (merge)
open OriginalAlphabet.GridPrinter (fadd fmul)
open PulseRoutePlace (transport relabel run_relabel transport_ket relabel_length)
open TMAdjoint (uniform_append uniform_dagger)
variable {n s k a : ℕ} {S K A W : ℕ → ℕ}

open OriginalAlphabet (designCoefficient coefficient_lower PairLibrary)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits group_fast local_fast)
open OriginalAlphabet.Fan.Request (limit level dim exponent input_fast limit_fast level_fast
  prefixSize prefix_fast)
open OriginalAlphabet.ActiveKeys (start spectator spectator_fast)
open OriginalAlphabet.RationalPair (library)
open HaarFinalParam (bits cut power)
open PaddedPhysical (countPower)
open Prepare (loader seed effort)

open OriginalAlphabet.VacuumGrid (seedSize)
open Polynomial (X eval_X eval_C eval_mul eval_add eval_pow eval_ofNat eval_one)
open OriginalAlphabet (order order_upper)
variable {L d K₀ : ℕ} {u : ℝ}

open OriginalAlphabet.Fan
open OriginalAlphabet.GridPrinter.Request (Input)
open OriginalAlphabet (dataSize)
open OriginalAlphabet.PulseAddress.Bank (All.rate)
open OriginalAlphabet.Fan.Request (input)
attribute [local irreducible] seedRule

open OriginalAlphabet.Port (span)
open OriginalAlphabet.Fan (bytes)
open OriginalAlphabet.Fan.Request (slots rank depth costPoly)
open OriginalAlphabet.ActiveKeys (top)
open DigitalPulse.Edge (ticks)
attribute [local irreducible] samplerRule clockRule Nat.unpair

theorem span_bound (c : ℕ) : span (ticks c) ≤ 2 * span c := by
  unfold span ticks
  omega

theorem planes_bound (g c y : ℕ) :
    g*y + g*(span c+y) + g*(span (ticks c)+y) ≤ 4 * (g * (span c+y)) := by
  have h := Nat.mul_le_mul_left g (span_bound c)
  rw [Nat.mul_left_comm g 2] at h
  simp only [Nat.mul_add] at h ⊢
  omega

theorem top_aux (K p w m n g c : ℕ) :
    top K p w m n g c ≤ OriginalAlphabet.ActiveKeys.start K p w m +
      n*span c + 4 * (g * (span c+bytes (2^w) (2*c))) + 1 := by
  have h := planes_bound g c (bytes (2^w) (2*c))
  unfold OriginalAlphabet.ActiveKeys.top OriginalAlphabet.Coherent.held
    OriginalAlphabet.ClockLift.Active.offset OriginalAlphabet.ClockLift.Cell.head
    OriginalAlphabet.ClockLift.carry OriginalAlphabet.ClockLift.pre OriginalAlphabet.Fan.body
  omega

theorem command_budget (A C a : ℝ) (dual : Bool) (z : ℕ)
    (hL : 240 ≤ Request.level z) (hd : 1 ≤ dim z) :
    Request.count A C a dual z * span (depth A a z) ≤
      (OriginalAlphabet.Commands.polynomial A C a dual).eval (Request.level z) := by
  have e := large_level z hL
  rw [e] at hL ⊢
  have h := OriginalAlphabet.Port.bound A C a dual (input z).1 (input z).2.1
    (input z).2.2.2.2 (d:=dim z) hL hd
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans h

theorem fans_budget (A a : ℝ) (z : ℕ) (hL : 240 ≤ Request.level z) :
    Request.slots z * (span (depth A a z) + bytes (2^localBits z) (2*depth A a z)) ≤
      Request.limit z * (costPoly A a).eval (Request.level z) :=
  Request.budget A a z hL

abbrev topWidth (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  top (Request.limit z) (groupBits z) (localBits z)
    (OriginalAlphabet.ActiveKeys.spectator A C a dual (memory a) z)
    (Request.count A C a dual z) (Request.slots z) (depth A a z)

theorem top_bound (A C a : ℝ) (dual : Bool) (z : ℕ) :
    topWidth A C a dual z ≤ initial A C a dual z +
      Request.count A C a dual z * span (depth A a z) +
      4 * (Request.slots z * (span (depth A a z) + bytes (2^localBits z) (2*depth A a z))) + 1 :=
  top_aux _ _ _ _ _ _ _

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Print Top Budget
section

/-! A single fixed polynomial covers all wires up to the first routing
workspace, and the two sampler traversals. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open Model Model.Generation EffectiveLibraryBits
open NandCompiler (zeros ket)
open SmallEraseTM (parameters)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open OriginalAlphabet.ClockLift.Stripe (merge)
open OriginalAlphabet.GridPrinter (fadd fmul)
open PulseRoutePlace (transport relabel run_relabel transport_ket relabel_length)
open TMAdjoint (uniform_append uniform_dagger)
variable {n s k a : ℕ} {S K A W : ℕ → ℕ}

open OriginalAlphabet (designCoefficient coefficient_lower PairLibrary)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits group_fast local_fast)
open OriginalAlphabet.Fan.Request (limit level dim exponent input_fast limit_fast level_fast
  prefixSize prefix_fast)
open OriginalAlphabet.ActiveKeys (start spectator spectator_fast)
open OriginalAlphabet.RationalPair (library)
open HaarFinalParam (bits cut power)
open PaddedPhysical (countPower)
open Prepare (loader seed effort)

open OriginalAlphabet.VacuumGrid (seedSize)
open Polynomial (X eval_X eval_C eval_mul eval_add eval_pow eval_ofNat eval_one)
open OriginalAlphabet (order order_upper)
variable {L d K₀ : ℕ} {u : ℝ}

open OriginalAlphabet.Fan
open OriginalAlphabet.GridPrinter.Request (Input)
open OriginalAlphabet (dataSize)
open OriginalAlphabet.PulseAddress.Bank (All.rate)
open OriginalAlphabet.Fan.Request (input)
attribute [local irreducible] seedRule

open OriginalAlphabet.Port (span)
open OriginalAlphabet.Fan (bytes)
open OriginalAlphabet.Fan.Request (slots rank depth costPoly)
open OriginalAlphabet.ActiveKeys (top)
open DigitalPulse.Edge (ticks)
attribute [local irreducible] samplerRule clockRule Nat.unpair

def frameRule (P Q R : Polynomial ℕ) := P + Q + 4*R + 1

theorem frame_price (L : ℕ) (P Q R : Polynomial ℕ)
    {B U V i n n' : ℕ} (hK : 1 ≤ K₀) (hB : B ≤ i + U + 4*V + 1)
    (hP : i+n+n' ≤ K₀*P.eval L) (hQ : U ≤ Q.eval L) (hR : V ≤ K₀*R.eval L) :
    B+n+n' ≤ K₀*(frameRule P Q R).eval L := by
  have h := hQ.trans (Nat.le_mul_of_pos_left _ hK)
  simp only [frameRule,eval_add,eval_mul,eval_ofNat,eval_one,Nat.mul_add,Nat.mul_one,
    Nat.mul_left_comm K₀ 4]
  omega

def topRule (A C a : ℝ) (dual : Bool) :=
  frameRule (samplerRule a + clockRule A C a dual)
    (OriginalAlphabet.Commands.polynomial A C a dual) (costPoly A a)

theorem top_budget (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) (z : ℕ)
    (hk : (input z).1 ≤ Request.limit z) (hl : (input z).2.1 ≤ Request.limit z)
    (hL : 240 ≤ Request.level z) (hu : (power countPower:ℝ) ≤ a)
    (hd : 1 ≤ dim z) (hD : (dim z:ℝ) ≤ Real.exp (a*Request.level z)) :
    topWidth A C a dual z + (sampler A C a dual ha z).length +
        (dagger (sampler A C a dual ha z)).length ≤
      Request.limit z * (topRule A C a dual).eval (Request.level z) := by
  unfold topRule
  exact frame_price _ _ _ _ (Nat.succ_pos _) (top_bound A C a dual z)
    (initial_budget A C a dual ha z hk hl hL hu hd hD)
    (command_budget A C a dual z hL hd) (fans_budget A a z hL)

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Print Route
section

/-! Workspace of the stable routing pass. The two disjoint output banks
retain all mask and position information until the inverse traversal. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open PulseRoute (widthN)
open DigitalPulse.Edge (ticks)
open OriginalAlphabet.Fan
open OriginalAlphabet.Fan.Request (input depth rank)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits workspace)
open OriginalAlphabet.ClockLift.Request (capacity rounds)
open HaarFinalParam (power degree)
open PaddedPhysical (countPower)
open Polynomial (X eval_X eval_C eval_mul eval_add eval_pow eval_ofNat eval_one)
variable {K p w g b q c r N R : ℕ}

open OriginalAlphabet.GroupFlat (scratch half header room)
open DigitalPulse.Edge.Dispatch.Coordinate.Inline.Rates
  (scratchRate indexRate lookup sorter scan scratch_le portions)

def routerFee {X : Type} [CommSemiring X] (R : X) := 8*R + 3 + scratchRate R

theorem routerFee_eval (P : Polynomial ℕ) (L : ℕ) :
    (routerFee P).eval L = routerFee (P.eval L) := by
  simp only [routerFee,scratchRate,indexRate,lookup,DigitalPulse.Edge.Dispatch.Coordinate.Inline.Rates.scan,sorter,eval_add,eval_mul,eval_pow,
    eval_one,eval_ofNat]

theorem room_charge {n x y z : ℕ} (hn : 0 < n)
    (hx : x ≤ n*(2*R)) (hy : y ≤ n*(3*R)) (hz : z ≤ n*scratchRate R) :
    OriginalAlphabet.GroupFlat.width x y z ≤ n*routerFee R := by
  unfold OriginalAlphabet.GroupFlat.width SmallUniform.flatWidth SmallUniform.scratchSize routerFee
  simp only [Nat.mul_add,Nat.mul_left_comm n 2,Nat.mul_left_comm n 3,Nat.mul_left_comm n 8,
    Nat.mul_comm n 3] at *
  omega

theorem room_bound (hK : 0 < K) (hb : 0 < b) (h : widthN (K+g*b^2) ≤ R)
    (hp : p+2 ≤ R) (hw : w+1 ≤ R) :
    room K g (p+1) w (b^2) ≤ (K+g*b^2)*routerFee R := by
  have hn := Nat.add_pos_left hK (g*b^2)
  have hm := portions K g (b^2) (pow_pos hb 2) h (p:=p+1) hp hw
  exact room_charge hn ((Nat.le_add_right _ _).trans hm.2) hm.1
    (scratch_le hn (pow_pos hb 2) h hp hw)

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Print Route Input
section

/-! Common charges for a row, accounting for its actual physical bit widths. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open PulseRoute (widthN)
open DigitalPulse.Edge (ticks)
open OriginalAlphabet.Fan
open OriginalAlphabet.Fan.Request (input depth rank)
open OriginalAlphabet.ClockLift.Rack (groupBits localBits workspace)
open OriginalAlphabet.ClockLift.Request (capacity rounds)
open HaarFinalParam (power degree)
open PaddedPhysical (countPower)
open Polynomial (X eval_X eval_C eval_mul eval_add eval_pow eval_ofNat eval_one)
variable {K p w g b q c r N R : ℕ}

open BitCircuit (width)
open DigitalPulse.Arithmetic (Input)
open DigitalPulse.Edge.Binary.Order (inletCount)
open OriginalAlphabet.RowMove.Matrix (rowSize store)
variable {d u : ℕ}

structure RowRoom (K d u r b c R : ℕ) : Prop where
  pos : 0 < r
  large : 2*r ≤ b
  precision : 0 < c
  clock : ticks c ≤ R
  count : Nat.clog 2 (K+b^2+1) ≤ R
  label : Nat.clog 2 d ≤ R
  letter : Nat.clog 2 u ≤ R

namespace RowRoom
variable (h : RowRoom K d u r b c R)
include h

theorem capacity_pos : 0 < b := by
  have := h.pos
  have := h.large
  omega

theorem register_le : R ≤ b^2*R :=
  Nat.le_mul_of_pos_left _ (pow_pos h.capacity_pos 2)

theorem register_pos : 0 < b^2*R :=
  (Nat.lt_of_lt_of_le (Nat.succ_pos _) h.clock).trans_le h.register_le

theorem load_bits : Nat.clog 2 (b^2+1) ≤ R :=
  (Nat.clog_mono_right _ (by omega : b^2+1 ≤ K+b^2+1)).trans h.count

theorem digit_bits : Nat.clog 2 b ≤ R :=
  (Nat.clog_mono_right _ ((Nat.le_self_pow (by decide : 2 ≠ 0) b).trans
    (Nat.le_succ _))).trans h.load_bits

theorem blocks : r^2*(2*c) ≤ b^2*R := by
  have h₀ := h.large
  have h₁ := h.clock
  unfold ticks at h₁
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)

theorem board :
    width (Input r (2*c) (ticks c)) ≤ 12*(b^2*R) ∧
    OriginalAlphabet.Empty.front r (2*c) (ticks c) ≤ 12*(b^2*R) := by
  rw [OriginalAlphabet.Empty.front,PulseGrid.packet_width,PulseGrid.signal_width]
  have := h.clock.trans h.register_le
  have := h.register_pos
  have := h.blocks
  omega

theorem inlet : inletCount r c ≤ 12*(b^2*R) := by
  have he : inletCount r c = ticks c + 7 + 4*(r^2*(2*c)) := by
    unfold inletCount DigitalPulse.Edge.Binary.source DigitalPulse.Edge.Binary.dataStart
    ring
  rw [he]
  have hi := h.board.1
  rw [PulseGrid.packet_width] at hi
  exact hi

theorem flag : SmallUniform.flagWidth (K+b^2) ≤ 5*(b^2*R) := by
  have he : SmallCycleControl.bits (K+b^2) = Nat.clog 2 (K+b^2+1) := rfl
  rw [SmallUniform.flagWidth,he,SmallUniform.testWidth]
  have := h.count.trans h.register_le
  have := h.register_pos
  omega

end RowRoom

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end
