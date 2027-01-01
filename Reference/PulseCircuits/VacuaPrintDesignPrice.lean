import Reference.PulseCircuits.PrepareSample
import Reference.PulseCircuits.PaddedClock
import Reference.AlphabetCircuits.Port
import Reference.AlphabetCircuits.FanRequest
import Reference.AlphabetCircuits.ActiveKeysPulse

-- Pulse Slot Vacua Print Design Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (hd : (d:ℝ) ≤ Real.exp (u*L)) : bits L countPower d ≤ designCoefficient u*L := by sorry

def price (b t q j : ℕ) := 2*(b^3*(library.constant*t^4044)+1)*j*q*j

theorem seed_bound (hL : 240 ≤ L) (hu : (power countPower:ℝ) ≤ u)
    (hd : (d:ℝ) ≤ Real.exp (u*L)) :
    let b := designCoefficient u*L
    let t := L^(countPower+4)
    let q := designCoefficient u*t*L
    let j := b*(library.count+1)
    seedSize L d u ≤ price b t q j := by sorry

def walkRule (b t q j : Polynomial ℕ) (k n : ℕ) : Polynomial ℕ :=
  2*(b^3*(Polynomial.C k*t^n)+1)*j*q*j

theorem walkRule_eval (b t q j : Polynomial ℕ) (k n L : ℕ) :
    (walkRule b t q j k n).eval L =
      2*((b.eval L)^3*(k*(t.eval L)^n)+1)*(j.eval L)*(q.eval L)*(j.eval L) := by sorry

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
    (seedRule u).eval L = price b t q j := by sorry

theorem seed_budget (hL : 240 ≤ L) (hu : (power countPower:ℝ) ≤ u)
    (hd : (d:ℝ) ≤ Real.exp (u*L)) : seedSize L d u ≤ (seedRule u).eval L := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Print Design Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      2*(designCoefficient a*L+3) + 96*(seedRule a).eval L := by sorry

theorem tally {p w b N S₀ : ℕ} (hk : 1 ≤ K₀) (hb : p+w ≤ b) (hs : N ≤ S₀) :
    Masked.total K₀ p w + 2*N + (N+(K₀+K₀)*(23*N)) + (N+(K₀+K₀)*(23*N)) ≤
      K₀ * (2*(b+3)+96*S₀) := by sorry

theorem sampler_budget (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) (z : ℕ)
    (hL : 240 ≤ Request.level z) (hu : (power countPower:ℝ) ≤ a)
    (hd : (dim z:ℝ) ≤ Real.exp (a*Request.level z)) :
    Masked.total (Request.limit z) (groupBits z) (localBits z) + memory a z +
      (sampler A C a dual ha z).length + (dagger (sampler A C a dual ha z)).length ≤
    Request.limit z * (samplerRule a).eval (Request.level z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Print Design Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (widthRule x b P Q).eval L = (2*(x*L)+4) + (2*(b*L + 1) + P.eval L) + Q.eval L := by sorry

def clockRule (A C a : ℝ) (dual : Bool) : Polynomial ℕ :=
  widthRule (OriginalAlphabet.PulseAddress.Bank.All.rate A C) (designCoefficient a)
    (seedRule a) (polynomial A C a dual)

theorem clockRule_eval (A C a : ℝ) (dual : Bool) (L : ℕ) :
    (clockRule A C a dual).eval L =
      (2*(OriginalAlphabet.PulseAddress.Bank.All.rate A C*L)+4) +
        (2*(designCoefficient a*L + 1) + (seedRule a).eval L) +
        (polynomial A C a dual).eval L := by sorry

theorem clock_size (A C a : ℝ) (dual : Bool) (k l L d j : ℕ) :
    let x : Input := (k,l,L,d,j)
    OriginalAlphabet.Commands.size A C a dual x =
      (2*(OriginalAlphabet.PulseAddress.Bank.All.rate A C*L)+4) +
       ((k+l)*(bits L countPower d+1)+seedSize L d a) +
       (work A C a dual x + work A C a dual x + index A C a dual x * 6) := by sorry

theorem table_budget (A C a : ℝ) (dual : Bool) (k l j : ℕ)
    (hL : 240 ≤ L) (hd : 1 ≤ d) :
    let x : Input := (k,l,L,d,j)
    work A C a dual x + work A C a dual x + index A C a dual x * 6 ≤
      (polynomial A C a dual).eval L := by sorry

theorem clock_budget (A C a : ℝ) (dual : Bool) (k l j : ℕ)
    (hk : k ≤ K₀) (hl : l ≤ K₀) (hK : 1 ≤ K₀)
    (hL : 240 ≤ L) (hu : (power countPower:ℝ) ≤ a) (hd : 1 ≤ d)
    (hD : (d:ℝ) ≤ Real.exp (a*L)) :
    OriginalAlphabet.Commands.size A C a dual (k,l,L,d,j) ≤ K₀ * (clockRule A C a dual).eval L := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Print Design Initial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Request.level z = (input z).2.2.1 := by sorry

theorem prefix_budget (A C a : ℝ) (dual : Bool) (z : ℕ)
    (hk : (input z).1 ≤ Request.limit z) (hl : (input z).2.1 ≤ Request.limit z)
    (hL : 240 ≤ Request.level z) (hu : (power countPower:ℝ) ≤ a)
    (hd : 1 ≤ dim z) (hD : (dim z:ℝ) ≤ Real.exp (a*Request.level z)) :
    prefixSize A C a dual z ≤ Request.limit z * (clockRule A C a dual).eval (Request.level z) := by sorry

theorem charge {B M W n n' K₀ : ℕ} {P Q : Polynomial ℕ} (L : ℕ)
    (h : B+M+n+n' ≤ K₀*P.eval L) (hw : W ≤ K₀*Q.eval L) :
    B+(M+W)+n+n' ≤ K₀*(P+Q).eval L := by sorry

theorem initial_budget (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) (z : ℕ)
    (hk : (input z).1 ≤ Request.limit z) (hl : (input z).2.1 ≤ Request.limit z)
    (hL : 240 ≤ Request.level z) (hu : (power countPower:ℝ) ≤ a)
    (hd : 1 ≤ dim z) (hD : (dim z:ℝ) ≤ Real.exp (a*Request.level z)) :
    initial A C a dual z + (sampler A C a dual ha z).length +
        (dagger (sampler A C a dual ha z)).length ≤
      Request.limit z * (samplerRule a + clockRule A C a dual).eval (Request.level z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Print Top
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem span_bound (c : ℕ) : span (ticks c) ≤ 2 * span c := by sorry

theorem planes_bound (g c y : ℕ) :
    g*y + g*(span c+y) + g*(span (ticks c)+y) ≤ 4 * (g * (span c+y)) := by sorry

theorem top_aux (K p w m n g c : ℕ) :
    top K p w m n g c ≤ OriginalAlphabet.ActiveKeys.start K p w m +
      n*span c + 4 * (g * (span c+bytes (2^w) (2*c))) + 1 := by sorry

theorem command_budget (A C a : ℝ) (dual : Bool) (z : ℕ)
    (hL : 240 ≤ Request.level z) (hd : 1 ≤ dim z) :
    Request.count A C a dual z * span (depth A a z) ≤
      (OriginalAlphabet.Commands.polynomial A C a dual).eval (Request.level z) := by sorry

theorem fans_budget (A a : ℝ) (z : ℕ) (hL : 240 ≤ Request.level z) :
    Request.slots z * (span (depth A a z) + bytes (2^localBits z) (2*depth A a z)) ≤
      Request.limit z * (costPoly A a).eval (Request.level z) := by sorry

abbrev topWidth (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  top (Request.limit z) (groupBits z) (localBits z)
    (OriginalAlphabet.ActiveKeys.spectator A C a dual (memory a) z)
    (Request.count A C a dual z) (Request.slots z) (depth A a z)

theorem top_bound (A C a : ℝ) (dual : Bool) (z : ℕ) :
    topWidth A C a dual z ≤ initial A C a dual z +
      Request.count A C a dual z * span (depth A a z) +
      4 * (Request.slots z * (span (depth A a z) + bytes (2^localBits z) (2*depth A a z))) + 1 := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Print Top Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    B+n+n' ≤ K₀*(frameRule P Q R).eval L := by sorry

def topRule (A C a : ℝ) (dual : Bool) :=
  frameRule (samplerRule a + clockRule A C a dual)
    (OriginalAlphabet.Commands.polynomial A C a dual) (costPoly A a)

theorem top_budget (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) (z : ℕ)
    (hk : (input z).1 ≤ Request.limit z) (hl : (input z).2.1 ≤ Request.limit z)
    (hL : 240 ≤ Request.level z) (hu : (power countPower:ℝ) ≤ a)
    (hd : 1 ≤ dim z) (hD : (dim z:ℝ) ≤ Real.exp (a*Request.level z)) :
    topWidth A C a dual z + (sampler A C a dual ha z).length +
        (dagger (sampler A C a dual ha z)).length ≤
      Request.limit z * (topRule A C a dual).eval (Request.level z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Print Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (routerFee P).eval L = routerFee (P.eval L) := by sorry

theorem room_charge {n x y z : ℕ} (hn : 0 < n)
    (hx : x ≤ n*(2*R)) (hy : y ≤ n*(3*R)) (hz : z ≤ n*scratchRate R) :
    OriginalAlphabet.GroupFlat.width x y z ≤ n*routerFee R := by sorry

theorem room_bound (hK : 0 < K) (hb : 0 < b) (h : widthN (K+g*b^2) ≤ R)
    (hp : p+2 ≤ R) (hw : w+1 ≤ R) :
    room K g (p+1) w (b^2) ≤ (K+g*b^2)*routerFee R := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end

-- Pulse Slot Vacua Print Route Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem capacity_pos : 0 < b := by sorry

theorem register_le : R ≤ b^2*R := by sorry

theorem register_pos : 0 < b^2*R := by sorry

theorem load_bits : Nat.clog 2 (b^2+1) ≤ R := by sorry

theorem digit_bits : Nat.clog 2 b ≤ R := by sorry

theorem blocks : r^2*(2*c) ≤ b^2*R := by sorry

theorem board :
    width (Input r (2*c) (ticks c)) ≤ 12*(b^2*R) ∧
    OriginalAlphabet.Empty.front r (2*c) (ticks c) ≤ 12*(b^2*R) := by sorry

theorem inlet : inletCount r c ≤ 12*(b^2*R) := by sorry

theorem flag : SmallUniform.flagWidth (K+b^2) ≤ 5*(b^2*R) := by sorry

end RowRoom

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end
