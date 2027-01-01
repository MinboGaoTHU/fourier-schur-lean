import Reference.CollectiveSwaps.Seed
import Reference.PulseGeneration.PathSwitch
import Reference.ExteriorPowers.ExteriorDualRow
import Reference.Uniformity.BranchBchRate
import Reference.CollectiveSwaps.RatioLarge
import Reference.ExteriorPowers.ExteriorTintClock
import Reference.ExteriorPowers.ExteriorFlowBinary
import Reference.Hecke.BasisChange
import Reference.CircuitPrimitives.SmallUniformPathUpdate
import Reference.CollectiveSwaps.Outer
import Reference.Interactions.CollectiveSimulation
import Reference.PulseCircuits.Run
import Reference.CollectiveSwaps.One
import Reference.CollectiveSwaps.WideCeiling
import Reference.PulseCircuits.TapePrinted

-- Exterior Tint Place
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The squared error over the untouched labels can be transferred to
the actual run of a single placed circuit. Distinct labels may carry
arbitrarily different lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops Model Control
open ExteriorHaar (W)
open ShuffleLift (slot slot_run)
open scoped Classical
attribute [local instance 9000] space_complete
variable {k l r g K n m u : ℕ} {q w : Bool} {a : Fin g}

theorem reverse_defect (F : Circuit n) (x y : Space n) :
    ‖run (dagger F) y - x‖ = ‖run F x - y‖ := by sorry

namespace Fiber

def joined (e : Layout n m u) (tag : Fiber k l r q w a → Bits u)
    (X : Fiber k l r q w a → Space m) : Space n :=
  ∑ z, slot e (tag z) (X z)

theorem place_error (e : Layout n m u) {tag : Fiber k l r q w a → Bits u}
    (ht : Function.Injective tag) (F : Circuit m) (x : W k l g r)
    {X Y : Fiber k l r q w a → Space m} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ z, ‖run F (X z) - Y z‖ ≤ δ * ‖read z x‖) :
    ‖run (place e F) (joined e tag X) - joined e tag Y‖ ≤ δ*‖x‖ ∧
    ‖run (dagger (place e F)) (joined e tag Y) - joined e tag X‖ ≤ δ*‖x‖ := by sorry

end Fiber
end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Bits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Raw bit identity between a row emitted by the gather network and
the alphabet used by the exterior circuit. Padding is explicit, as are
the true count and its binary order. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model NandCompiler
open Tableaux (Word)
open BitCircuit (code)
open SmallUniform (digitInput)
open OriginalAlphabet
open scoped Classical
variable {k j d i u n m b p w K : ℕ}

theorem ordered_digits (x : Word k j) :
    code x ∘ RowMove.Field.order k j = code (digitInput x) := by sorry

theorem digit_pad {x : Word k i} {y : Word k j} {c : Fin d} {z : ℕ}
    (h : Nat.clog 2 d + k*Nat.clog 2 i ≤ n)
    (h' : Nat.clog 2 d + k*Nat.clog 2 j ≤ n)
    (he : i = j) (hc : c.val = z) (hv : ∀ t, (x t).val = (y t).val) :
    PulseSlot.padInput h (join (code c) (code x ∘ RowMove.Field.order k i)) =
    PulseSlot.padInput h' (join (RowMove.Field.label (Nat.clog 2 d) z) (code (digitInput y))) := by sorry

open PulseRoute (bank Source packed bank_some length_exact)
open PulseSparse (Requests)
open PulseSlot.Variable (Frame)
open PulseSlot.Variable.Physical.Masked.Link (source group)
open SiteWidth (Outside)
open OriginalAlphabet.GroupRows (field count bits)
open PulseCompact (OutsideOnly)

theorem active_digits (q : Requests (p+1) m) (hu : PulseRoute.Unique q)
    (a : Fin (2^p)) (i : Fin m) (hi : q i = some (group true a))
    (c : Frame p w K k) (s : Finset (Fin k)) (hs : s.card ≤ b^2)
    (x : Outside s (2*(2^p*2^w))) (hx : OutsideOnly (letters (2^w) a) s x)
    (v : Word s.card (2^w+2^w)) (h : field K m w b ≤ n)
    (h' : count K m + b^2 * Nat.clog 2 (2^w+2^w) ≤ n) :
    let y := source (c.fill (PulseCompact.insert (letters (2^w) a) s x v))
    PulseSlot.padInput h (bits (b:=b) (w:=w) ((bank (b^2) q y).2 i)) =
    PulseSlot.padInput h' (join (RowMove.Field.label (count K m) s.card)
      (code (digitInput (ExteriorMask.extend (b^2) (show 0 < 2^w+2^w by positivity) v)))) := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Join Vac Digits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A printer that receives the exponent of a dyadic denominator in
binary. It uses the bit count, so does not need a unary level parameter
or an exponentially large integer among the Fast outputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
variable {W Q f g : ℕ → ℕ}

theorem places_fast (hq : Fast Q) : Fast (fun z => fisherPlaces (2^Q z)) := by sorry

theorem digit_width (hw : Fast W) (hq : Fast Q) :
    Fast (fun z => fisherDigitWidth (W z) (2^Q z)) := by sorry

theorem digit_print (hw : Fast W) (hq : Fast Q) (h : ∀ z, 0<W z) :
    Uniform parameters (fun z => fisherDigitWidth (W z) (2^Q z))
      (fun z => fisherDigit (W z) (2^Q z)) := by sorry

theorem tape_width (hw : A2TM.Small f) (hq : Fast g) :
    Fast (fun j => cosetTapeWidth (f j) (2^g j)) := by sorry

theorem fisher_width (hw : A2TM.Small f) (hq : Fast g) :
    Fast (fun j => cosetFisherWidth (f j) (2^g j)) := by sorry

theorem tape_print (hw : A2TM.Small f) (hq : Fast g) (hp : ∀ j, 0<f j) :
    Uniform parameters (fun j => cosetTapeWidth (f j) (2^g j))
      (fun j => cosetTape (f j) (2^g j)) := by sorry

end FourierSchur.ExteriorJoin

end
end

-- Exterior Tint Alternating
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The local word extracted from a jointly alternating state is
itself alternating. Repeated letters have zero amplitude exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops HaarTrace Collective
open Tableaux (Word)
open ExteriorPulse (Row Slot)
open ExteriorHaar (W Register localData localField standardData standardHamilton)
open ExteriorTint.Masked (groupWord group_at)
open OriginalAlphabet (fullEntries fullHamiltonian)
open Finset (sum_congr sum_comm)
open WordCasimir (vec E)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {k l r g n m d : ℕ}
open ExteriorPulse (Order fill sgn weight)
open ExteriorHaar (initial)
open scoped BigOperators
variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]
open ExteriorDual (Orders reshape flatten Rows Long Letters Group Vector supported middle
  arrange arrange_exists permRows sortedRows rowScale rowSign orderAmplitude woven)

def insertOrders (q : Bool) (a : Fin g) (σ : Orders r) : Order (Bool × Fin g) r :=
  fun z => if z.1 = (q,a) then σ z.2 else 1

theorem insert_parity (q : Bool) (a : Fin g) (σ : Orders r) :
    parity (insertOrders q a σ) = ∏ i, rowSign (σ i) := by sorry

def reorder (σ : Orders r) (b : Field r) : Field r :=
  flatten (fun i => reshape b i ∘ (σ i).symm)

theorem reorder_at (σ : Orders r) (b : Field r) (i j : Fin r) :
    reorder σ b (finProdFinEquiv (i,j)) =
      b (finProdFinEquiv (i,(σ i).symm j)) := by sorry

theorem reorder_setWord (q : Bool) (a : Fin g) (σ : Orders r) (x : Register g r) (b : Field r) :
    setWord x q a (reorder σ b) = reindex (insertOrders q a σ) (setWord x q a b) := by sorry

def LocalSign (y : Block m r) :=
  ∀ (σ : Orders r) (w : ExteriorDual.Letters m r) (b : Field r),
    y (w,reorder σ b) = (∏ i, rowSign (σ i)) * y (w,b)

theorem slice_sign {v : W k l g r} (h : Alternating v) (q : Bool) (a : Fin g)
    (x : Register g r) (T : Data k l g r m) :
    LocalSign (slice q a x T v) := by sorry

def transposition (c i j : Fin r) : Orders r :=
  fun t => if t = c then Equiv.swap i j else 1

theorem transposition_sign (c i j : Fin r) (h : i ≠ j) :
    (∏ t, rowSign (transposition c i j t)) = -1 := by sorry

theorem transposition_eq (c i j : Fin r) (b : Field r) (h : reshape b c i = reshape b c j) :
    reorder (transposition c i j) b = b := by sorry

theorem LocalSign.outside {y : Block m r} (h : LocalSign y) (w : ExteriorDual.Letters m r) (b : Field r)
    (hb : b ∉ Set.range (arrange (r:=r))) : y (w,b) = 0 := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Slice Bounds
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual routed data on an exterior slice intertwine the collective units with the installed operators, with the dual orientation reversed twice. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops HaarTrace Collective
open ExteriorHaar (W Register localData standardData route routing route_data lettersByGroup group_letter)
open ExteriorFlow (Choice install install_data)
open TransportWords (filtration)
open WordCasimir (vec E V)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {k l g r m L b : ℕ} {M : ℝ} {d : Bool} {v : Choice} {hg : ∃ n : ℕ, g = 2^n}

def active (A : ExteriorHaar.Family k l g r) (a : Fin g) (flip : Bool)
    (i j : Fin (r+r)) : Module.End ℂ (W k l g r) :=
  if flip then -localData A a (finSumFinEquiv.symm j) (finSumFinEquiv.symm i)
  else localData A a (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

theorem active_route (p : HaarPulse.Pulse g r) (a : Fin g) (i j : Fin (r+r)) (x : W k l g r) :
    route k l p (active (ExteriorHaar.movedData k l p.dual p.which p.change)
      a (p.which && p.dual) i j x) =
    localData (standardData k l g r false p.which) a
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) (route k l p x) := by sorry

def observe (p : HaarPulse.Pulse g r) (a : Fin g) (q : Bool) (z : Register g r)
    (T : Data k l g r m) (w : Field r) : W k l g r →ₗ[ℂ] V m (r+r) :=
  (HaarPair.first w).comp ((slice q a z T).toLinearMap.comp (route k l p))

theorem observe_active {a : Fin g} {p : HaarPulse.Pulse g r}
    {T : Data k l g r m} (ht : Clause a p.which T)
    (q : Bool) (z : Register g r) (w : Field r) (i j : Fin (r+r)) (x : W k l g r) :
    observe p a q z T w (active (ExteriorHaar.movedData k l p.dual p.which p.change)
      a (p.which && p.dual) i j x) = E m i j (observe p a q z T w x) := by sorry

theorem good_slice [NeZero r] (hL : 0 < L) (hM : 0 ≤ M) (hb : (r:ℝ) * M ≤ b)
    (hr : r+r ≤ b) {a : Fin g} {T : Data k l g r m} (ht : Clause a v.1 T)
    (q : Bool) (z : Register g r) {x : W k l g r}
    (hx : (install k l r hg d v).bad (install_data v d) L b M x = 0) :
    let y := slice q a z T (route k l (routing r hg d v) x)
    (∀ w, HaarPair.first w y ∈ filtration m (r+r) b 0) ∧ (y ≠ 0 → m ≤ b^2) := by sorry

open ExteriorDual (woven dataWidth Orders orderAmplitude permRows flatten woven_perm total_norm)

theorem woven_dataWidth {y : Block m r} (hw : ∀ w, HaarPair.first w y ∈ filtration m (r+r) b 0)
    {f : ExteriorDual.Vector m r} (he : woven m r f = y) : dataWidth b f := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Recover
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Recover the full middle-degree vector. The normalization includes
all r independent factorials, also at the degenerate word length. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops HaarTrace Collective
open Tableaux (Word)
open ExteriorPulse (Row Slot)
open ExteriorHaar (W Register localData localField standardData standardHamilton)
open ExteriorTint.Masked (groupWord group_at)
open OriginalAlphabet (fullEntries fullHamiltonian)
open Finset (sum_congr sum_comm)
open WordCasimir (vec E)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {k l r g n m d : ℕ}
open ExteriorPulse (Order fill sgn weight)
open ExteriorHaar (initial)
open scoped BigOperators
variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]
open ExteriorDual (Orders reshape flatten Rows Long Letters Group Vector supported middle
  arrange arrange_exists permRows sortedRows rowScale rowSign orderAmplitude woven)

def sortedCoeff (r : ℕ) : ℂ := ∏ _ : Fin r, rowScale r

theorem sortedCoeff_ne (r : ℕ) : sortedCoeff r ≠ 0 := by sorry

theorem order_factor (σ : Orders r) :
    orderAmplitude σ = (∏ i, rowSign (σ i)) * sortedCoeff r := by sorry

def recover (y : Block m r) : Vector m r :=
  WithLp.toLp 2 fun z => if h : middle z.2 then
    (sortedCoeff r)⁻¹ * y (z.1,flatten (sortedRows z.2 h)) else 0

theorem recover_supported (y : Block m r) : supported (recover y) := by sorry

theorem reorder_sorted (z : Group r) (hz : middle z) (σ : Orders r) :
    reorder σ (flatten (sortedRows z hz)) = flatten (permRows z hz σ) := by sorry

theorem recover_woven {y : Block m r} (h : LocalSign y) : woven m r (recover y) = y := by sorry

theorem slice_alternating {v : W k l g r} (h : Alternating v) (q : Bool) (a : Fin g)
    (x : Register g r) (T : Data k l g r m) :
    let f := recover (slice q a x T v)
    supported f ∧ slice q a x T v = woven m r f ∧ ‖f‖ = ‖slice q a x T v‖ := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual prefix of any finite group schedule. Every next row
has the required degree, width, time and exchange orientation. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops HaarTrace Collective
open Tableaux (Word)
open ExteriorPulse (Row Slot)
open ExteriorHaar (W Register localData localField standardData standardHamilton)
open ExteriorTint.Masked (groupWord group_at)
open OriginalAlphabet (fullEntries fullHamiltonian)
open Finset (sum_congr sum_comm)
open WordCasimir (vec E)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {k l r g n m : ℕ}
open ExteriorPulse (Order fill sgn weight)
open ExteriorHaar (initial)
open scoped BigOperators
variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]
open ExteriorFlow (install install_data Choice)
open ExteriorHaar (route routing rawGroups)
open ExteriorDual (woven supported dataWidth)
open scoped ExteriorHaar
variable {hg : ∃ n : ℕ, g = 2^n} {L b : ℕ} {M : ℝ} {d : Bool} {v : Choice}

theorem Alternating.bad {x : W k l g r} (ha : Alternating x)
    (hg : ∃ n : ℕ, g = 2^n) (d : Bool) (v : Choice) (L b : ℕ) (M : ℝ) :
    Alternating ((install k l r hg d v).bad (install_data v d) L b M x) := by sorry

theorem Alternating.good {x : W k l g r} (ha : Alternating x)
    (hg : ∃ n : ℕ, g = 2^n) (d : Bool) (v : Choice) (L b : ℕ) (M : ℝ) :
    Alternating (x - (install k l r hg d v).bad (install_data v d) L b M x) := by sorry

theorem recovered_prefix [NeZero r] (hL : 0 < L) (hM : 0 ≤ M)
    (hb : (r:ℝ) * M ≤ b) (hr : r+r ≤ b) {a : Fin g} {T : Data k l g r m}
    (ht : Clause a v.1 T) (z : Register g r) {x : W k l g r}
    (ha : Alternating x) (hx : (install k l r hg d v).bad (install_data v d) L b M x = 0)
    (G : List (Fin g)) (t : ℝ) :
    let y := rawGroups k l r d v G t (route k l (routing r hg d v) x)
    let j := slice v.2.1 a z T y
    let f := recover j
    supported f ∧ dataWidth b f ∧ (j ≠ 0 → m ≤ b^2) ∧
    j = woven m r f ∧ ‖f‖ = ‖j‖ ∧
    slice v.2.1 a z T (ExteriorFlow.phase (standardHamilton k l r d v.1 v.2.1 a) (-t) y) =
      woven m r (ExteriorDual.pulse m r (v.1 && d) t f) := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Main Swap Ratio
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All bounded-ratio slots, even across the sparse/dense device
boundary, can be run and printed with an empty swap transcript. The
precision is exactly the clock of Algorithm 5.1. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Ratio
open Model QueryPhysical
open PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Digit (request polynomial_rates charge)
open PulseSlot.Variable.Physical.Digit.Unified
open Query.Wire (nativeWorks sites sites_fast height height_fast ambient ambient_fast unpack_key)
open RecursionNode (dial digitalTolerance)
open Direct (rawKey)
open EffectiveLibraryBits
open SmallUniform (nprod npow)
variable {K D j t L N k : ℕ}

def small (k q : ℕ) : Bool :=
  decide (sites q ≤ ambient q * height q ^ k)

theorem small_fast (k : ℕ) : Fast (small k) := by sorry

theorem branch (hN : 1 ≤ L) (hK : 0 < K) (hj : j ≤ D) (k : ℕ) :
    small k (rawKey L K j D) = decide (K ≤ D*(L^2)^k) := by sorry

def Works (V : ℕ → Σ n, Circuit n) (k t L₀ : ℕ) :=
  ∀ L ≥ L₀, ∀ K j D : ℕ, 0 < K → 0 < j → j ≤ D →
    (K:ℝ) ≤ Real.exp L → (D:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) → K ≤ D*(L^2)^k →
    let F := V (rawKey L K j D)
    F.1 + F.2.length + (dagger F.2).length ≤ K*((L^2)^t) ∧
    nativeWorks F.2 (dial L) K j D (digitalTolerance L)

theorem relax {n p : ℕ} {F : Circuit n} {ε δ : ℝ}
    (h : nativeWorks F p K j D ε) (hε : ε ≤ δ) : nativeWorks F p K j D δ := by sorry

theorem build (k : ℕ) :
    ∃ (V : ℕ → Σ n, Circuit n) (t L₀ : ℕ), Generated V ∧ 2 ≤ t ∧ Works V k t L₀ := by sorry

theorem ordinary {V : ℕ → Σ n, Circuit n} {L₀ : ℕ} (h : Works V k t L₀)
    (hl : L₀ ≤ L) (hk : 0 < K) (hj : 0 < j) (hj' : j ≤ D)
    (he : (K:ℝ) ≤ Real.exp L) (hd : (D:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ))
    (hr : K ≤ D*(L^2)^k) (lib : Library) :
    let F := V (rawKey L K j D)
    nativeWorks F.2 (dial L) K j D (digitalTolerance L) ∧
    ∃ g ≤ K*((L^2)^t), Billed lib F.2 g [] ∧ Billed lib (dagger F.2) g [] := by sorry

end FourierSchur.MainSwap.Ratio

end
end

-- Exterior Flow Widen Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Swap the two clock positions by a layout. Masks, words and workspace are shared. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 4600
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Pad
open Model (Bits Circuit Layout dagger)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast fast_const)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open Control (flat nest promote pack pack_promote pack_nest place)
open GridFlagAux (turn pack_turn)
open NandCompiler (join)
open Dock (Printed flat_printed)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open SmallUniform (widen widen_uniform index_fast)
open TMAdjoint (uniform_append uniform_dagger)
variable {p q d m n K b : ℕ}

def lanes (p q d m n : ℕ) : Layout (p+d+m+(q+n)) (q+d+m+n) p :=
  let base := nest (turn (flat (p+d+m) (q+n))) (flat q n)
  let line := nest (turn (flat n (p+d+m))) (nest (flat (p+d) m) (turn (flat p d)))
  let read := promote base line
  let data := promote read (nest (flat (p+m) n) (turn (flat p m)))
  promote data (turn (flat p n))

theorem positions (x : Bits p) (y : Bits q) (u : Bits d) (v : Bits m) (t : Bits n) :
    pack (lanes p q d m n) x (join (join (join y u) v) t) =
      join (join (join x u) v) (join y t) := by sorry

variable {P Q D M N H B : ℕ → ℕ}

theorem lanes_print (hp : Fast P) (hq : Fast Q) (hd : Fast D) (hm : Fast M) (hn : Fast N) :
    Printed (fun z => lanes (P z) (Q z) (D z) (M z) (N z)) := by sorry

def front (p q K b n : ℕ) :=
  load p q (1+(K+K)*1) ((K+K)*Nat.clog 2 b) n

def lines (p q K b n : ℕ) :=
  lanes (2*p+4) (2*q+4) (1+(K+K)*1) ((K+K)*Nat.clog 2 b) n

def space (p q K b n : ℕ) := nativeWidth p K b + (2*q+4+n)

def useWide (p q K b : ℕ) (F : Circuit n) : Circuit (space p q K b n) :=
  front p q K b n ++ place (lines p q K b n) (widen (Nat.le_add_left n (nativeWidth q K b)) F)
    ++ dagger (front p q K b n)

theorem generated {F : ∀ z, Circuit (N z)}
    (hp : Fast P) (hq : Fast Q) (hh : Fast H) (hb : Fast B) (hn : Fast N)
    (hf : Uniform parameters N F) :
    let R := fun z => space (P z) (Q z) (H z) (B z) (N z)
    let U := fun z => useWide (P z) (Q z) (H z) (B z) (F z)
    Fast R ∧ Uniform parameters R U ∧ Uniform parameters R (fun z => dagger (U z)) := by sorry

end FourierSchur.ExteriorFlow.Exchange.Pad

end
end

-- Exterior Flow Sparse Whole
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! I.1 at bounded K/D. The actual 7.1 circuit already costs K times
a polynomial here. Charge every gate as ordinary, with an empty list
of collective swaps. This covers the whole sparse regime, all masks,
both interactions, real retained times, and arbitrary reference systems. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1550
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open Model (Circuit dagger dagger_cost)
open QueryPhysical (Library Billed)
open EffectiveLibraryBits (Fast)
open PulseSlot.Variable.Physical.Digit (request floorLevel)
open PulseSlot.Variable.Physical.Digit.Unified
open HaarFinalParam (power bits cut cut_size)
open PaddedPhysical (countPower)
attribute [local instance] QueryPhysical.finiteBits

def Plain.{u} (V : Σ n, Circuit n) (b K j D e L : ℕ) (A : ℝ) : Prop :=
  V.1 + V.2.length + (dagger V.2).length ≤ K*L^e ∧
  (∀ lib : Library, Billed lib V.2 V.2.length [] ∧ Billed lib (dagger V.2) V.2.length []) ∧
  RealAction.{u} V.2 b K j D (Real.exp (-A*L))

theorem bounded_ratio (A C : ℝ) (r k : ℕ) (hA : 0 < A) :
    ∃ (V : ℕ → Σ n, Circuit n) (L₀ e : ℕ), Generated V ∧
      (∀ H S D₀ J : ℕ → ℕ, Fast H → Fast S → Fast D₀ → Fast J →
        Generated (fun i => V (request (scale C*H i) (S i) (D₀ i) (J i)))) ∧
      ∀ L K j D : ℕ, L₀ ≤ L → 0 < K → 0 < j → j ≤ D →
        (K:ℝ) ≤ Real.exp (C*L) → (D:ℝ) ≤ Real.exp (C*L) →
        K ≤ D*(scale C*L)^k →
        Plain (V (request (scale C*L) K D j)) (bitsAt A r (scale C)*L) K j D e L A := by sorry

theorem sparse_ratio {L K D : ℕ} (hl : 240 ≤ L) (hd : 1 ≤ D)
    (hk : K ≤ 2^bits L countPower D) : K ≤ D*L^(countPower+5) := by sorry

theorem sparse_whole (A C : ℝ) (r : ℕ) (hA : 0 < A) :
    ∃ (V : ℕ → Σ n, Circuit n) (L₀ e : ℕ), Generated V ∧
      (∀ H S D₀ J : ℕ → ℕ, Fast H → Fast S → Fast D₀ → Fast J →
        Generated (fun i => V (request (scale C*H i) (S i) (D₀ i) (J i)))) ∧
      ∀ L K j D : ℕ, L₀ ≤ L → 0 < K → 0 < j → j ≤ D →
        (K:ℝ) ≤ Real.exp (C*L) → (D:ℝ) ≤ Real.exp (C*L) →
        K ≤ 2^bits (scale C*L) countPower D →
        Plain (V (request (scale C*L) K D j)) (bitsAt A r (scale C)*L) K j D e L A := by sorry

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Widen State
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact embedding of a coherent section with both masks intact. -/
set_option autoImplicit false
set_option maxHeartbeats 1420000
set_option maxRecDepth 6100
set_option synthInstance.maxHeartbeats 255000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Pad
open Model (Bits clean run)
open ElementaryFixed (W val quant)
open BitCircuit (code)
open Tableaux (Word)
open NandCompiler (ket clean_ket)
open ShuffleLift (slot slot_ket)
open QueryPhysical (Controls Sections Supported digital pulse)
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState nativeWidth)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {p q K b : ℕ} {v : Sections p K b} {w : W p}

def On (w : W p) (v : Sections p K b) := ∀ c, v c ≠ 0 → w = c.1

def liftAt (q : ℕ) (w : W p) (v : Sections p K b) : Sections q K b :=
  fun c => if CTwoPackFixed.promote q w = c.1 then v (w,c.2) else 0

theorem lift_on (q : ℕ) (w : W p) (v : Sections p K b) :
    On (CTwoPackFixed.promote q w) (liftAt q w v) := by sorry

theorem lift_live {c : Controls q K} (h : liftAt q w v c ≠ 0) : v (w,c.2) ≠ 0 := by sorry

theorem lift_supported (hp : p ≤ q) (w : W p) (hv : QueryPhysical.Supported b v) :
    QueryPhysical.Supported b (liftAt q w v) := by sorry

theorem lift_clock (hp : p ≤ q)
    (hs : ∀ c, v c ≠ 0 → c.2.1 = false) :
    ∀ c, liftAt q w v c ≠ 0 → c.2.1 = false ∧ quant q (val w) = c.1 := by sorry

theorem On.evolve (h : On w v) : On w (pulse b digital v) := by sorry

theorem lift_step (q : ℕ) (w : W p) (v : Sections p K b) :
    liftAt q w (pulse b digital v) = pulse b (fun _ => val w) (liftAt q w v) := by sorry

theorem slices (h : On w v) :
    nativeState v =
      ∑ s : Bool, ∑ x : Bits K, ∑ y : Bits K, ∑ z : Tableaux.Word (K+K) b,
        v (w,s,x,y) z • ket (nativeCode (w,s,x,y) z) := by sorry

theorem insert (q n : ℕ) (h : On w v) :
    Model.run (front p q K b n) (clean _ (2*q+4+n) (nativeState v)) =
      slot (lines p q K b n) (code w)
        (clean _ n (nativeState (liftAt q w v))) := by sorry

theorem same_norm (q : ℕ) (h : On w v) :
    ‖nativeState (liftAt q w v)‖ = ‖nativeState v‖ := by sorry

end FourierSchur.ExteriorFlow.Exchange.Pad

end
end

-- Main Swap Safe
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Zero-width input keys lie outside the swap promise. Replacing them
by a fixed legal key gives a positive-width uniform printer on all inputs. -/
set_option autoImplicit false
set_option maxRecDepth 5600
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.MainSwap
open Model EffectiveLibraryBits SmallUniform A2TM
open SmallEraseTM (parameters)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorJoin (SwapAction)
variable {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)} {p C : ℝ} {d : ℕ}

theorem Whole.positive (h : Whole p C d D) {a t : ℕ}
    (ha : 1 ≤ a) (ht : 1 ≤ t) (he : (a:ℝ) ≤ Real.exp t) :
    1 ≤ w (Nat.pair a t) := by sorry

theorem positive_book (hp : 2 ≤ p) (hyp : Hypothesis p) :
    ∃ (C : ℝ) (d : ℕ) (w : ℕ → ℕ) (D : ∀ z, Circuit (w z)),
      0 < C ∧ Fast w ∧ (∀ z, 1 ≤ w z) ∧ Generation.Uniform parameters w D ∧
      Generation.Uniform parameters w (fun z => dagger (D z)) ∧ Whole p C d D := by sorry

theorem cube_action (h : Whole p C d D) {L b : ℕ}
    (hl : 1 ≤ L) (hb : 1 ≤ b) (he : (b:ℝ) ≤ Real.exp ((L^3:ℕ):ℝ)) :
    ((D (cubeKey L b)).length:ℝ) ≤ (b:ℝ)^p * (C*(L:ℝ)^(3*d)) ∧
    SwapAction (D (cubeKey L b)) (32*L^3) (b*b) b (Real.exp (-((L^3:ℕ):ℝ))) := by sorry

end FourierSchur.MainSwap

end
end

-- Exterior Flow Charges
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Each addressed call pays for its own physical embedding.  Device
repetitions are preserved, also when their addresses coincide. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open Model QueryPhysical PulseSlot.Visit MainSwap
open DigitalPulse.Edge.Guard (Trace inverted)
variable {W : ℕ → ℕ} {D : ∀ z, Circuit (W z)}
  {b m M h e τ p q j c K L R n t T w : ℕ} {A a : ℝ}

theorem trace_bill {S : Circuit n} (ht : 1 ≤ t) (hT : t ≤ T)
    (hw : 1 ≤ w) (he : (w:ℝ) ≤ Real.exp t)
    (hs : Trace (D (Nat.pair w t)) S j)
    (hf : S.length = q + j*(D (Nat.pair w t)).length) :
    Billed (library D T R) S q (List.replicate j w) ∧
      Billed (library D T R) (dagger S) q (List.replicate j w) := by sorry

theorem swap_book (A a : ℝ) (R : ℕ) (hL : 240 ≤ L)
    (layout : Layout M (e+(2*p+4)+b+m) h)
    (address : ℕ → Fin (τ+2) → Fin e) (U : ℕ → Circuit (2*p+4+b+m))
    (ht : 1 ≤ t) (hw : 1 ≤ w) (he : (w:ℝ) ≤ Real.exp t)
    (hs : ∀ i < OriginalAlphabet.PulseAddress.total L, Trace (D (Nat.pair w t)) (U i) j)
    (hu : ∀ i < OriginalAlphabet.PulseAddress.total L, (U i).length ≤ q+j*(D (Nat.pair w t)).length)
    (hcost : q+2*(2*p+4) ≤ K*L^c) (harea : j*w^2 ≤ K*L^c) :
    let S := segment A a L layout address U
    let J := pulses A a L*j
    let bill := List.replicate J w
    let B := K*L^(roundsExponent A a+c)
    squares bill ≤ B ∧ (∀ i ∈ bill, i = w) ∧
      ∃ fee ≤ B, Billed (library D t R) S fee bill ∧ Billed (library D t R) (dagger S) fee bill ∧
        S.length = fee+J*(D (Nat.pair w t)).length := by sorry

end FourierSchur.ExteriorFlow.Program

end
end
