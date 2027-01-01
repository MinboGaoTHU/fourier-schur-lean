import Reference.ExteriorPowers.ExteriorDualWoven
import Reference.Hecke.BasisChange
import Reference.ExteriorPowers.ExteriorTintClock
import Reference.ExteriorPowers.ExteriorDualRow
import Reference.ExteriorPowers.ExteriorFieldGroupsStandard
import Reference.Recursion.RecursionNodeBatch
import Mathlib.Analysis.Complex.ExponentialBounds
import Reference.RowOperations.RowHalvingPaidAssembly
import Reference.PulseGeneration.RouteInsertRateDense
import Reference.AlphabetCircuits.FanRequest

-- Exterior Mask Relative
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Applying the uniform retained-time bound to any magnitude and either polarity. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux SiteWidth PulseSlot.Masked QueryPhysical
open HaarPair (Joint)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {p k l K b n D : ℕ} {s t : Finset (Fin n)}

open PulseSlot.Variable.Physical.Query.Wire (nativeState nativeWidth native_norm)
open PulseSlot.Variable.Physical.Digit.Unified (RealAction)
open PulseCompact (defect)
open ElementaryFixed (quant)
universe u

theorem relative {F : Model.Circuit n} {ε : ℝ} (h : RealAction.{u} F p K b D ε) :
    ∃ w : nativeWidth p K b ≤ n, ∀ (v : Sections p K b) (T : Controls p K → ℝ),
      Supported D v → (∀ c, v c ≠ 0 → |T c| ≤ 1 ∧ quant p (T c) = c.1) →
      ‖defect F w (nativeState v) (nativeState (pulse D T v))‖ ≤ ε * ‖nativeState v‖ := by sorry

end FourierSchur.ExteriorMask

end
end

-- Exterior Dual Charged
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary generation and gate accounting of the reflected word step. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

variable {B R W P N : ℕ → ℕ}

theorem chain_uniform {M : ℕ → ℕ} {U : ∀ z, Circuit (W z)}
    (hm : Fast M) (hw : Fast W) (hu : Uniform parameters W U)
    (hl : ∀ z, 0 < (U z).length) :
    Uniform parameters W (fun z => chain (M z) (U z)) := by sorry

theorem step_print {U : ∀ z, Circuit (2*P z+4+N z+W z)}
    (hb : Fast B) (hr : Fast R) (hp : Fast P) (hn : Fast N) (hw : Fast W)
    (hnp : ∀ z, 0 < N z) (hu : Uniform parameters _ U) (hl : ∀ z, 0 < (U z).length) :
    let V := fun z => stepCircuit (P z) (N z) (divisions (B z) (R z)) (W z) (U z)
    Uniform parameters _ V ∧ Uniform parameters _ (fun z => dagger (V z)) ∧
      ∀ z, (V z).length = divisions (B z) (R z)*(U z).length+N z*(P z+3) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Join Words
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The ordinary short register and the prefix-masked physical input of an H⁺ call.
Clock bits are copied coherently, once for the pulse and once for its scalar correction. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState nativeWidth native_norm)
open ElementaryFixed (W quant)
open BitCircuit (code)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n r p k l j b K N M : ℕ}

open SmallValid (bits)
open SmallUniform
open ExteriorMask (ctrl mask double)
open PulseSlot.Variable.Physical.Query.Wire (masksAt fields field_read mask_read)
variable {v : ℕ → Bool} {X Y : DataBank} {z a m : ℕ}

abbrev timeBits (p : ℕ) := 2*p+4
abbrev headBits (p K : ℕ) := timeBits p+K
abbrev title (p K : ℕ) := timeBits p+(1+(K+K)*1)
abbrev short (p k l j : ℕ) := timeBits p+k*bits j+l*bits j
abbrev wide (p K b : ℕ) := headBits p K+nativeWidth p K b

def raw (q : W p) (u : Word k j) (w : Word l j) : Bits (short p k l j) :=
  join (join (code q) (code (digitInput u))) (code (digitInput w))

def active (K : ℕ) (hb : 0<b) (q : W p) (u : Word k b) (w : Word l b) :=
  join (join (code q) (mask K k)) (nativeCode (ctrl K k l q) (double K hb u w))

def castWord (h : j ≤ b) (w : Word l j) : Word l b := fun i => Fin.castLE h (w i)
def toCall (K : ℕ) (hb : 0<b) (h : j ≤ b) (q : W p) (u : Word k j) (w : Word l j) :=
  active K hb q (castWord h u) (castWord h w)

theorem fields_as_packed (w : Word (K+K) b) :
    fields (K:=K) w = code (digitInput w) := by sorry

theorem mask_at (q : W p) (i : Fin ((K+K)*1)) :
    masksAt (ctrl K k l q) i =
      if i.val < K then decide (i.val < k) else decide (i.val-K < l) := by sorry

def liftBank (z k j a : ℕ) : DataBank := fun i t =>
  if i < k ∧ t < bits j then wordAt a (bits j) i t else z

theorem lift_before (ha : a+k*bits j ≤ z) :
    Available (z+2) K (bits b) (liftBank z k j a) := by sorry

theorem lift_read (K : ℕ) (hb : 0<b) (h : j ≤ b) {w : Word k j}
    (hx : AtBits v a (code (digitInput w))) (hz : FixedPair v z) :
    storesLetters v (liftBank z k j a) (ExteriorMask.extend K hb (castWord h w)) := by sorry

def pairBank (z p k l K j : ℕ) : DataBank := fun i =>
  if i < K then liftBank z k j (0+timeBits p) i
  else liftBank z l j (0+(timeBits p+k*bits j)) (i-K)

theorem pair_before (p k l K j b : ℕ) :
    Available (short p k l j+2) (K+K) (bits b) (pairBank (short p k l j) p k l K j) := by sorry

theorem pair_read (K : ℕ) (hb : 0<b) (h : j ≤ b) {u : Word k j} {w : Word l j}
    (hu : AtBits v (0+timeBits p) (code (digitInput u)))
    (hw : AtBits v (0+(timeBits p+k*bits j)) (code (digitInput w))) (hz : FixedPair v z) :
    storesLetters v (pairBank z p k l K j) (double K hb (castWord h u) (castWord h w)) := by sorry

end FourierSchur.ExteriorJoin

end
end

-- Main Swap Rate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Appendix I.2. The input pairs an alphabet with an integer reciprocal
accuracy. The logarithmic fixed-point field represents the retained time.
There is no efficiency assumption on reading or predicting auxiliary size. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open ExteriorJoin (SwapAction)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open EffectiveLibraryBits SmallUniform
open SmallEraseTM (parameters)
variable {t d L A : ℕ} {p C c : ℝ}
variable {w J F : ℕ → ℕ} {D : ∀ x, Circuit (w x)}
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete

def precision (a q : ℕ) := 16*Nat.clog 2 (max a q)

def Hypothesis (p : ℝ) : Prop :=
  ∃ (w : ℕ → ℕ) (D : ∀ x, Circuit (w x)) (C : ℝ) (d : ℕ), 0 < C ∧
    Generation.Uniform parameters w D ∧
    ∀ a q : ℕ, 2 ≤ a → 3 ≤ q →
      let U := D (Nat.pair a q)
      (U.length:ℝ) ≤ (a:ℝ)^p * (C * Real.log ((a:ℝ)*q)^d) ∧
      SwapAction U (precision a q) (a^2) a (1/(q:ℝ))

def price (p C : ℝ) (d a t : ℕ) : ℝ := (a:ℝ)^p * (C*(t:ℝ)^d)

def rate (C : ℝ) (d : ℕ) := C*4^d+2

theorem rate_pos (hC : 0 < C) (d : ℕ) : 0 < rate C d := by sorry

theorem clock_bound (t : ℕ) : Real.exp t ≤ (2:ℝ)^(2*t) := by sorry

theorem log_bound (ha : 2 ≤ a) (hu : (a:ℝ) ≤ (2:ℝ)^(2*t)) :
    0 ≤ Real.log ((a:ℝ)*2^(2*t)) ∧ Real.log ((a:ℝ)*2^(2*t)) ≤ 4*t := by sorry

theorem price_bound (hp : 2 ≤ p) (hC : 0 < C) (ha : 2 ≤ a) (ht : 1 ≤ t)
    (hu : (a:ℝ) ≤ (2:ℝ)^(2*t)) :
    (a:ℝ)^p * (C * Real.log ((a:ℝ)*2^(2*t))^d) + 2*t ≤ price p (rate C d) (d+1) a t := by sorry

end FourierSchur.MainSwap

end
end

-- Exterior Mask Swap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Each implementation supplied by Proposition 7.1 acts as the swap call of Appendix I. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux SiteWidth PulseSlot.Masked QueryPhysical
open HaarPair (Joint)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {p k l K b n D : ℕ} {s t : Finset (Fin n)}

open PulseSlot.Variable.Physical.Digit.Unified (RealAction)
universe u

theorem real_swap {F : Model.Circuit n} {ε : ℝ} (h : RealAction.{u} F p K b b ε) :
    ExteriorJoin.SwapAction F p K b ε := by sorry

end FourierSchur.ExteriorMask

end
end

-- Exterior Dual Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual raw binary registers for Appendix I.1.  Each local discrepancy
is measured on the promised ideal input at that step. No assertion that
an approximate output remains in the promised subspace is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

open OriginalAlphabet.VacuumGrid (Words rawBits)
open ElementaryFixed (quant)
variable {b D M : ℕ}

def rawState (k r b M : ℕ) :
    HaarPair.Joint k (r*r) b →ₗᵢ[ℂ] Space (rawBits k (r*r) b + M) :=
  (clean _ M).comp (PulseGrid.wordRegister (Words k (r*r) b))

def clock (A a : ℝ) (L : ℕ) (t : ℝ) := code (quant (QueryPrecision.bits (A+a) L) t)

def ideal (v : HaarPair.Space k (r*r) b b) (t : ℝ) (j : ℕ) :=
  (singleCall k (r*r) b (duration b r t))^[j] v

theorem ideal_norm (v : HaarPair.Space k (r*r) b b) (t : ℝ) (j : ℕ) :
    ‖ideal v t j‖ = ‖v‖ := by sorry

theorem ideal_succ (v : HaarPair.Space k (r*r) b b) (t : ℝ) (j : ℕ) :
    ideal v t (j+1) = evolution k (r*r) b b false (duration b r t) (ideal v t j) := by sorry

abbrev stepWidth (p n k r b M : ℕ) := 2*p+4+n+(rawBits k (r*r) b + M)

def physicalPath (v : HaarPair.Space k (r*r) b b) (M : ℕ)
    (q : Bits (2*p+4)) (x : Bits n) (t : ℝ) (j : ℕ) : Space (stepWidth p n k r b M) :=
  attach q x (rawState k r b M (ideal v t j).val)

theorem binary_error (h : r+r ≤ b) (hr : 0 < r) (hw : r ≤ D) (hD : D ≤ b)
    {f : Vector k r} (hf : supported f) (hd : dataWidth D f) (A a : ℝ) (L : ℕ)
    (hn : (n:ℝ) ≤ Real.exp (a*L)) (x : Bits n) (hx : occupiedCount x = k)
    {t : ℝ} (ht : |t| ≤ 1)
    (U : Circuit (stepWidth (QueryPrecision.bits (A+a) L) n k r b M)) :
    let p := QueryPrecision.bits (A+a) L
    let q := clock A a L t
    let V := stepCircuit p n (divisions b r) (rawBits k (r*r) b + M) U
    let path := physicalPath (dualInput h hw hD hf hd) M q x t
    let start := attach q x (rawState k r b M (target h f))
    let goal := attach q x (rawState k r b M (target h (pulse k r true t f)))
    let e := (∑ i ∈ Finset.range (divisions b r), ‖run U (path i) - path (i+1)‖) +
        Real.exp (-A*L)*‖f‖
    ‖run V start - goal‖ ≤ e ∧ ‖run (dagger V) goal - start‖ ≤ e := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Join Codec
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact conversion between the compact words and the H⁺ binary input. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState nativeWidth native_norm)
open ElementaryFixed (W quant)
open BitCircuit (code)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n r p k l j b K N M : ℕ}

open SmallValid (bits)
open SmallUniform
open ExteriorMask (ctrl mask double)
open PulseSlot.Variable.Physical.Query.Wire (masksAt fields field_read mask_read)
variable {v : ℕ → Bool} {X Y : DataBank} {z a m : ℕ}

def oneMask (z k i : ℕ) := bitAddr z (decide (i<k))
def bothMasks (z K k l i : ℕ) :=
  bitAddr z (if i<K then decide (i<k) else decide (i-K<l))
def titlePorts (z p K k l : ℕ) :=
  joinAt (timeBits p) id (joinAt 1 (fun _ => z) (bothMasks z K k l))
def ports (p k l K j b : ℕ) :=
  let z := short p k l j
  joinAt (headBits p K) (joinAt (timeBits p) id (oneMask z k))
    (joinAt (title p K) (titlePorts z p K k l)
      (interleave (bits b) (pairBank z p k l K j)))

theorem clock_before (p k l j : ℕ) : Accepts (short p k l j+2) (timeBits p) id := by sorry

theorem const_before (z : ℕ) (u : ℕ → Bool) :
    Accepts (z+2) n (fun i => bitAddr z (u i)) := by sorry

def forward (p k l K j b : ℕ) : BinaryMap (short p k l j) (wide p K b) where
  count := 2
  rows := firstPair
  out := ports p k l K j b
  pos := Nat.add_pos_left (Nat.add_pos_left (Nat.succ_pos _) _) _
  safe := firstPair_safe _
  ready := by
    have hh := clock_before p k l j
    apply join_safe (join_safe hh (const_before _ _))
    exact join_safe (join_safe hh (join_safe (fun _ _ => by omega) (const_before _ _)))
      (interleave_safe (pair_before _ _ _ _ _ _))

theorem forward_run (K : ℕ) (hb : 0<b) (h : j ≤ b)
    (q : W p) (u : Word k j) (w : Word l j) :
    ComputesBits (forward p k l K j b) (raw q u w) (toCall K hb h q u w) := by sorry

def fromLetters (p K b i : ℕ) : DataBank :=
  fun a => wordAt (0+headBits p K+title p K) (bits b) (i+a)
def recoverPorts (p k K j b : ℕ) :=
  joinAt (timeBits p+k*bits j)
    (joinAt (timeBits p) id (interleave (bits j) (fromLetters p K b 0)))
    (interleave (bits j) (fromLetters p K b K))

theorem letters_before (h : j ≤ b) (hi : a+m ≤ K+K) :
    Available (wide p K b+2) m (bits j) (fromLetters p K b a) := by sorry

def backward (p : ℕ) (hk : k ≤ K) (hl : l ≤ K) (h : j ≤ b) :
    BinaryMap (wide p K b) (short p k l j) where
  count := 2
  rows := firstPair
  out := recoverPorts p k K j b
  pos := by unfold short timeBits;omega
  safe := firstPair_safe _
  ready := by
    apply join_safe
    · apply join_safe
      · intro i hi
        unfold wide headBits
        exact hi.trans_le (by omega)
      exact interleave_safe (letters_before (a:=0) h (by omega))
    exact interleave_safe (letters_before (a:=K) h (by omega))

theorem backward_run (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b) (h : j ≤ b)
    (q : W p) (u : Word k j) (w : Word l j) :
    ComputesBits (backward p hk hl h) (toCall K hb h q u w) (raw q u w) := by sorry

abbrev transferWidth (p k l K j b : ℕ) := short p k l j + wide p K b + 2 + 2 + 3
def transfer (p : ℕ) (hk : k ≤ K) (hl : l ≤ K) (h : j ≤ b) :
    Circuit (transferWidth p k l K j b) :=
  codec (forward p k l K j b) (backward p hk hl h)

theorem transfer_run (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b) (h : j ≤ b)
    (q : W p) (u : Word k j) (w : Word l j) :
    run (transfer p hk hl h) (ReachPad (by unfold transferWidth;omega) (ket (raw q u w))) =
      ReachPad (by change wide p K b ≤ _;unfold transferWidth;omega) (ket (toCall K hb h q u w)) := by sorry

theorem transfer_bound (p : ℕ) (hk : k ≤ K) (hl : l ≤ K) (h : j ≤ b) :
    (transfer p hk hl h).length ≤ 48 + short p k l j + 2*wide p K b := by sorry

end FourierSchur.ExteriorJoin

end
end

-- Main Swap Issued
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same H⁺ gate list and input/output controls at error exp(-T).
For the chosen binary reciprocal the clock has exactly 32T digits. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open ExteriorJoin (SwapAction)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open EffectiveLibraryBits SmallUniform
open SmallEraseTM (parameters)
variable {t d L A : ℕ} {p C c : ℝ}
variable {w J F : ℕ → ℕ} {D : ∀ x, Circuit (w x)}
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete

def Supplied (p C : ℝ) (d : ℕ) (D : ∀ x, Circuit (w x)) : Prop :=
  ∀ a q : ℕ, 2 ≤ a → 3 ≤ q →
    let U := D (Nat.pair a q)
    (U.length:ℝ) ≤ (a:ℝ)^p * (C * Real.log ((a:ℝ)*q)^d) ∧
    SwapAction U (precision a q) (a^2) a (1/(q:ℝ))

def frame (a t : ℕ) := nativeWidth (32*t) (a^2) a

theorem frame_pos (a t : ℕ) : 0 < frame a t := by sorry

theorem frame_fast (hF : Fast F) (hJ : Fast J) : Fast (fun i => frame (F i) (J i)) := by sorry

theorem request_precision (_ha : 2 ≤ a) (ht : 1 ≤ t) (hu : (a:ℝ) ≤ (2:ℝ)^(2*t)) :
    3 ≤ 2^(2*t) ∧ precision a (2^(2*t)) = 32*t := by sorry

theorem issue (h : Supplied p C d D) (ha : 2 ≤ a) (ht : 1 ≤ t)
    (hu : (a:ℝ) ≤ (2:ℝ)^(2*t)) :
    let U := D (key a t)
    (U.length:ℝ) ≤ (a:ℝ)^p * (C * Real.log ((a:ℝ)*2^(2*t))^d) ∧
    SwapAction U (32*t) (a^2) a (1/((2:ℝ)^(2*t))) := by sorry

theorem issue_paid (hp : 2 ≤ p) (hC : 0 < C) (h : Supplied p C d D)
    (ha : 2 ≤ a) (ht : 1 ≤ t) (hu : (a:ℝ) ≤ (2:ℝ)^(2*t))
    (hn : 0 < w (key a t)) :
    let V := D (key a t) ++ clockPad hn t
    (V.length:ℝ) ≤ price p (rate C d) (d+1) a t ∧
    SwapAction V (32*t) (a^2) a (Real.exp (-(t:ℝ))) := by sorry

end FourierSchur.MainSwap

end
end

-- Pulse Slot Port Exact Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Scale the integer level once for an arbitrary fixed exponential size constant.
This leaves all fixed-point precisions linear and both invoiced costs polynomial. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation QueryPhysical
open Query.Wire (nativeWorks nativeWidth nativeStep_iff nativeState native_norm dictionary dictionary_state)
open OriginalAlphabet
open PulseRoutePlace (transport)
open PulseCompact (defect)
open ElementaryFixed (quant)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n b j K D L r M : ℕ} {δ A a : ℝ}
variable {F : Circuit n} {I : Type*}

open HaarFinalParam (power)
open PaddedPhysical (countPower)

open EffectiveLibraryBits EffectiveLibraryTime

def scale (C : ℝ) := ⌈C⌉₊ + 1

theorem scale_exponent (C : ℝ) (L : ℕ) :
    Real.exp (C*L) ≤ Real.exp (1*((scale C*L : ℕ):ℝ)) := by sorry

theorem scale_level (C : ℝ) (L : ℕ) : L ≤ scale C * L := by sorry

theorem linear_time (A : ℝ) (r w L : ℕ) :
    bitsAt A r (w*L) = bitsAt A r w * L := by sorry

theorem scale_cost (G : Polynomial ℕ) (q : ℕ) :
    ∃ L₀ t : ℕ, ∀ L ≥ L₀, G.eval (q*L) ≤ L^t := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Exterior Dual Accuracy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The fixed accuracy exponent A+c+2 pays for all divisions and the
phase clock when the dimension is at most exp(cL). -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

open OriginalAlphabet.VacuumGrid (rawBits)
variable {b D M : ℕ}

theorem cumulative (A c : ℝ) (L : ℕ) (hL : 1 ≤ L)
    (hb : 0 < b) (hb' : (b:ℝ) ≤ Real.exp (c*L)) :
    ((divisions b r:ℝ)+1)*Real.exp (-(A+c+2)*L) ≤ Real.exp (-A*L) := by sorry

theorem budget (A c : ℝ) (L : ℕ) (hL : 1 ≤ L)
    (hb : 0 < b) (hb' : (b:ℝ) ≤ Real.exp (c*L)) (E : ℕ → ℝ)
    (s : ℝ) (hs : 0 ≤ s) (he : ∀ i < divisions b r, E i ≤ Real.exp (-(A+c+2)*L)*s) :
    (∑ i ∈ Finset.range (divisions b r), E i) + Real.exp (-(A+c+2)*L)*s ≤
      Real.exp (-A*L)*s := by sorry

theorem accumulated (h : r+r ≤ b) (hr : 0 < r) (hw : r ≤ D) (hD : D ≤ b)
    {f : Vector k r} (hf : supported f) (hd : dataWidth D f) (A a c : ℝ) (L : ℕ)
    (hL : 1 ≤ L) (hb : (b:ℝ) ≤ Real.exp (c*L))
    (hn : (n:ℝ) ≤ Real.exp (a*L)) (x : Bits n) (hx : occupiedCount x = k)
    {t : ℝ} (ht : |t| ≤ 1)
    (U : Circuit (stepWidth (QueryPrecision.bits (A+c+2+a) L) n k r b M)) :
    let p := QueryPrecision.bits (A+c+2+a) L
    let q := clock (A+c+2) a L t
    let V := stepCircuit p n (divisions b r) (rawBits k (r*r) b + M) U
    let path := physicalPath (dualInput h hw hD hf hd) M q x t
    let start := attach q x (rawState k r b M (target h f))
    let goal := attach q x (rawState k r b M (target h (pulse k r true t f)))
    (∀ i < divisions b r, ‖run U (path i) - path (i+1)‖ ≤
        Real.exp (-(A+c+2)*L)*‖path i‖) →
      ‖run V start - goal‖ ≤ Real.exp (-A*L)*‖f‖ ∧
      ‖run (dagger V) goal - start‖ ≤ Real.exp (-A*L)*‖f‖ := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Join Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Address formulas on arbitrary binary parameters for loading and erasing the H⁺ register. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState nativeWidth native_norm)
open ElementaryFixed (W quant)
open BitCircuit (code)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n r p k l j b K N M : ℕ}

open SmallValid (bits)
open SmallUniform
open ExteriorMask (ctrl mask double)
open PulseSlot.Variable.Physical.Query.Wire (masksAt fields field_read mask_read)
variable {v : ℕ → Bool} {X Y : DataBank} {z a m : ℕ}

open EffectiveLibraryBinary (nat_lt nat_eq nat_add nat_sub nat_mul)
variable {P S T H J B Z A : ℕ → ℕ}

theorem time_fast (hp : Fast P) : Fast (fun i => timeBits (P i)) := by sorry

theorem head_fast (hp : Fast P) (hh : Fast H) :
    Fast (fun i => headBits (P i) (H i)) := by sorry

theorem title_fast (hp : Fast P) (hh : Fast H) :
    Fast (fun i => title (P i) (H i)) := by sorry

theorem native_fast (hp : Fast P) (hh : Fast H) (hb : Fast B) :
    Fast (fun i => nativeWidth (P i) (H i) (B i)) := by sorry

theorem wide_fast (hp : Fast P) (hh : Fast H) (hb : Fast B) :
    Fast (fun i => wide (P i) (H i) (B i)) := by sorry

theorem short_fast (hp : Fast P) (hs : Fast S) (ht : Fast T) (hj : Fast J) :
    Fast (fun i => short (P i) (S i) (T i) (J i)) := by sorry

theorem lift_fast (hz : Fast Z) (hs : Fast S) (hj : Fast J) (ha : Fast A) :
    BinaryBank (fun i => liftBank (Z i) (S i) (J i) (A i)) := by sorry

theorem pair_fast (hz : Fast Z) (hp : Fast P) (hs : Fast S) (ht : Fast T)
    (hh : Fast H) (hj : Fast J) :
    BinaryBank (fun i => pairBank (Z i) (P i) (S i) (T i) (H i) (J i)) := by sorry

theorem one_fast (hz : Fast Z) (hs : Fast S) : TableBits (fun i => oneMask (Z i) (S i)) := by sorry

theorem both_fast (hz : Fast Z) (hh : Fast H) (hs : Fast S) (ht : Fast T) :
    TableBits (fun i => bothMasks (Z i) (H i) (S i) (T i)) := by sorry

theorem titlePorts_fast (hz : Fast Z) (hp : Fast P) (hh : Fast H) (hs : Fast S) (ht : Fast T) :
    TableBits (fun i => titlePorts (Z i) (P i) (H i) (S i) (T i)) := by sorry

theorem ports_fast (hp : Fast P) (hs : Fast S) (ht : Fast T) (hh : Fast H)
    (hj : Fast J) (hb : Fast B) :
    TableBits (fun i => ports (P i) (S i) (T i) (H i) (J i) (B i)) := by sorry

theorem from_fast (hp : Fast P) (hh : Fast H) (hb : Fast B) (ha : Fast A) :
    BinaryBank (fun i => fromLetters (P i) (H i) (B i) (A i)) := by sorry

theorem retrieve_fast (hp : Fast P) (hs : Fast S) (hh : Fast H) (hj : Fast J) (hb : Fast B) :
    TableBits (fun i => recoverPorts (P i) (S i) (H i) (J i) (B i)) := by sorry

theorem transfer_print (hp : Fast P) (hs : Fast S) (ht : Fast T) (hh : Fast H)
    (hj : Fast J) (hb : Fast B) (hk : ∀ i, S i ≤ H i) (hl : ∀ i, T i ≤ H i)
    (he : ∀ i, J i ≤ B i) :
    let F := fun i => forward (P i) (S i) (T i) (H i) (J i) (B i)
    let G := fun i => backward (P i) (hk i) (hl i) (he i)
    Fast (fun i => bridgeRoom (F i) (G i)) ∧
      Uniform parameters _ (fun i => codec (F i) (G i)) := by sorry

end FourierSchur.ExteriorJoin

end
end

-- Main Swap Primitive
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform H⁺ calls on binary scale families. The output includes a
binary-time width bound and both gate printers. The real exponent p in
the gate estimate is never rounded; rounding only allocates spare wires. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open ExteriorJoin (SwapAction)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open EffectiveLibraryBits SmallUniform
open SmallEraseTM (parameters)
variable {t d L A : ℕ} {p C c : ℝ}
variable {w J F : ℕ → ℕ} {D : ∀ x, Circuit (w x)}
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete

def reserve (p C : ℝ) (d a t : ℕ) := 2*(a^⌈p⌉₊ * (⌈C⌉₊*t^d))

theorem reserve_fast (p C : ℝ) (d : ℕ) (hF : Fast F) (hJ : Fast J) :
    Fast (fun x => reserve p C d (F x) (J x)) := by sorry

theorem reserve_le (hC : 0 < C) (ha : 2 ≤ a) {g : ℕ} (hg : (g:ℝ) ≤ price p C d a t) :
    2*g ≤ reserve p C d a t := by sorry

theorem primitive (hp : 2 ≤ p) (hyp : Hypothesis p) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ F J : ℕ → ℕ, Fast F → Fast J →
      (∀ z : ℕ, 2 ≤ F z) → (∀ z, 1 ≤ J z) →
      (∀ z, (F z:ℝ) ≤ (2:ℝ)^(2*J z)) →
      let size := fun z => frame (F z) (J z) + reserve p C d (F z) (J z)
      ∃ D : ∀ z, Circuit (size z), Fast size ∧
        Generation.Uniform parameters size D ∧
        Generation.Uniform parameters size (fun z => dagger (D z)) ∧
        ∀ z, ((D z).length:ℝ) ≤ price p C d (F z) (J z) ∧
          SwapAction (D z) (32*J z) ((F z)^2) (F z) (Real.exp (-(J z:ℝ))) := by sorry

end FourierSchur.MainSwap

end
end

-- Pulse Slot Port Exact Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Collective evolution at real times on the physically printed register.
One fixed forward and adjoint printer covers all lengths, masks, signs and widths. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation QueryPhysical
open Query.Wire (nativeWorks nativeWidth nativeStep_iff nativeState native_norm dictionary dictionary_state)
open OriginalAlphabet
open PulseRoutePlace (transport)
open PulseCompact (defect)
open ElementaryFixed (quant)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n b j K D L r M : ℕ} {δ A a : ℝ}
variable {F : Circuit n} {I : Type*}

open HaarFinalParam (power)
open PaddedPhysical (countPower)

open EffectiveLibraryBits EffectiveLibraryTime

theorem proposition_7_1 (A C : ℝ) (r : ℕ) (hA : 0 < A)
    (ha : (power countPower:ℝ) ≤ a) (ha₁ : 1 ≤ a) :
    ∃ (V : ℕ → Σ n, Circuit n) (G R : Polynomial ℕ) (L₀ t : ℕ),
      Published A r a V G R (pool A r a) ∧
      (∀ (H S D₀ J : ℕ → ℕ), Fast H → Fast S → Fast D₀ → Fast J →
        Generated (fun i => V (request (scale C*H i) (S i) (D₀ i) (J i)))) ∧
      ∀ L K j D : ℕ, L₀ ≤ L → 0 < K → 0 < j → j ≤ D →
        (K:ℝ) ≤ Real.exp (C*L) → (D:ℝ) ≤ Real.exp (C*L) →
        let N := scale C * L
        let z := request N K D j
        let b := bitsAt A r N
        let lib := pool A r a K D N
        let U := (V z).2
        b = bitsAt A r (scale C) * L ∧
        G.eval N ≤ L^t ∧
        recorded lib U b K j D (G.eval N) (precisionAt A r N) (callsAt A r a z) ∧
        RealAction U b K j D (Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Exterior Dual Across
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common sequence of calls for a coherent family of retained times.
External labels need not be reconstructed from their rounded clocks. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

open OriginalAlphabet.VacuumGrid (rawBits)
variable {b D M : ℕ}

theorem cross_reference {ι : Type*} (h : r+r ≤ b) (hr : 0 < r) (hw : r ≤ D) (hD : D ≤ b)
    (f : ι → Vector k r) (hf : ∀ i, supported (f i)) (hd : ∀ i, dataWidth D (f i))
    (hu : HasSum (fun i => ‖f i‖^2) 1)
    (A a c : ℝ) (L : ℕ) (hL : 1 ≤ L) (hb : (b:ℝ) ≤ Real.exp (c*L))
    (hn : (n:ℝ) ≤ Real.exp (a*L)) (x : ι → Bits n) (hx : ∀ i, occupiedCount (x i) = k)
    (t : ι → ℝ) (ht : ∀ i, |t i| ≤ 1)
    (U : Circuit (stepWidth (QueryPrecision.bits (A+c+2+a) L) n k r b M)) :
    let p := QueryPrecision.bits (A+c+2+a) L
    let q := fun i => clock (A+c+2) a L (t i)
    let V := stepCircuit p n (divisions b r) (rawBits k (r*r) b + M) U
    let path := fun i => physicalPath (dualInput h hw hD (hf i) (hd i)) M (q i) (x i) (t i)
    let start := fun i => attach (q i) (x i) (rawState k r b M (target h (f i)))
    let goal := fun i => attach (q i) (x i)
      (rawState k r b M (target h (pulse k r true (t i) (f i))))

    let E := fun i => ‖run V (start i) - goal i‖ ^ 2
    let F := fun i => ‖run (dagger V) (goal i) - start i‖ ^ 2
    (∀ i j, j < divisions b r → ‖run U (path i j) - path i (j+1)‖ ≤
        Real.exp (-(A+c+2)*L)*‖path i j‖) →
      (Summable E ∧ Real.sqrt (∑' i, E i) ≤ Real.exp (-A*L)) ∧
      (Summable F ∧ Real.sqrt (∑' i, F i) ≤ Real.exp (-A*L)) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Main Swap Book
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One uniform device covers all valid alphabet and time pairs. The same
generator and the same constants are used at all levels of the tree. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open ExteriorJoin (SwapAction)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open EffectiveLibraryBits SmallUniform
open SmallEraseTM (parameters)
variable {t d L A : ℕ} {p C c : ℝ}
variable {w J F : ℕ → ℕ} {D : ∀ x, Circuit (w x)}
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete

def alphabet (z : ℕ) := max 2 z.unpair.1
def steps (z : ℕ) :=
  if Nat.clog 2 (alphabet z) ≤ 2*z.unpair.2 then z.unpair.2 else Nat.clog 2 (alphabet z)

theorem alphabet_fast : Fast alphabet := by sorry

theorem steps_fast : Fast steps := by sorry

theorem steps_pos (z : ℕ) : 1 ≤ steps z := by sorry

theorem steps_fit (z : ℕ) : (alphabet z:ℝ) ≤ (2:ℝ)^(2*steps z) := by sorry

theorem steps_pair (ha : 2 ≤ a) (ht : (a:ℝ) ≤ Real.exp t) :
    alphabet (Nat.pair a t) = a ∧ steps (Nat.pair a t) = t := by sorry

def Legal (p C : ℝ) (d : ℕ) (D : ∀ z, Circuit (w z)) :=
  ∀ a t : ℕ, 2 ≤ a → (a:ℝ) ≤ Real.exp t →
    ((D (Nat.pair a t)).length:ℝ) ≤ price p C d a t ∧
    SwapAction (D (Nat.pair a t)) (32*t) (a^2) a (Real.exp (-(t:ℝ)))

theorem book (hp : 2 ≤ p) (hyp : Hypothesis p) :
    ∃ (C : ℝ) (d : ℕ) (w : ℕ → ℕ) (D : ∀ z, Circuit (w z)),
      0 < C ∧ Fast w ∧ Generation.Uniform parameters w D ∧
      Generation.Uniform parameters w (fun z => dagger (D z)) ∧ Legal p C d D := by sorry

end FourierSchur.MainSwap

end
end

-- Exterior Mask Supply Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single linear number of clock bits suffices for all lengths of both padded words. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux SiteWidth PulseSlot.Masked QueryPhysical
open HaarPair (Joint)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {p k l K b n D : ℕ} {s t : Finset (Fin n)}

open PulseSlot.Variable.Physical.Digit.Unified (bitsAt scale)
variable {c T s : ℕ}

theorem square_growth (h : (b:ℝ) ≤ Real.exp (2*T)) :
    ((b^2:ℕ):ℝ) ≤ Real.exp (4*T) := by sorry

theorem clock (hc : 32 ≤ c) (h : (b:ℝ) ≤ Real.exp (2*T)) (hk : k ≤ b^2) :
    ((2:ℝ)^(c*T))⁻¹ * k ≤ Real.exp (-(T:ℝ)) := by sorry

theorem clock_positive (r L : ℕ) (hL : 0 < L) : 0 < bitsAt 1 r L := by sorry

theorem clock_slope (hs : 32 ≤ s) :
    32 ≤ bitsAt 1 10 (scale 4) * s := by sorry

theorem exponent_mono (h : (b:ℝ) ≤ Real.exp (2*T)) (hs : 0 < s) :
    ((b^2:ℕ):ℝ) ≤ Real.exp (4*(↑(s*T:ℕ):ℝ)) ∧
    (b:ℝ) ≤ Real.exp (4*(↑(s*T:ℕ):ℝ)) := by sorry

end FourierSchur.ExteriorMask

end
end

-- Exterior Dual Same Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! When b is a multiple of r, b/r exact calls can share the retained
time word unchanged. In particular every sparse pulse (r=1) has this form. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

variable {b D m : ℕ}

def unscaled (k b r m : ℕ) (t : ℝ) := (singleCall k (r*r) b t)^[m]

theorem clock_multiple (hr : 0 < r) (hb : b = m*r) (t : ℝ) :
    (m:ℝ)*t = t*b/r := by sorry

theorem same_swap (h : r+r ≤ b) (hr : 0 < r) (hw : r ≤ D) (hD : D ≤ b)
    (hb : b = m*r) {f : Vector k r} (hf : supported f) (hd : dataWidth D f) (t : ℝ) :
    (unscaled k b r m t (forSwap h hw hD hf hd)).val =
      padJoint k (r*r) (alphabet h) (woven k r (pulse k r false t f)) := by sorry

theorem same_corrected (h : r+r ≤ b) (hr : 0 < r) (hw : r ≤ D) (hD : D ≤ b)
    (hb : b = m*r) {f : Vector k r} (hf : supported f) (hd : dataWidth D f) (t : ℝ) :
    correction k t • (unscaled k b r m t (dualInput h hw hD hf hd)).val =
      target h (pulse k r true t f) := by sorry

theorem same_norm (m : ℕ) (t : ℝ) (v : HaarPair.Space k (r*r) b b) :
    ‖unscaled k b r m t v‖ = ‖v‖ := by sorry

theorem same_precision (h : r+r ≤ b) (hr : 0 < r) (hw : r ≤ D) (hD : D ≤ b)
    (hb : b = m*r) {f : Vector k r} (hf : supported f) (hd : dataWidth D f)
    (p : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    let δ := decode p (code (ElementaryFixed.quant p t))
    ‖correction k δ • (unscaled k b r m t (dualInput h hw hD hf hd)).val -
      target h (pulse k r true t f)‖ ≤ ((2:ℝ)^p)⁻¹ * k * ‖f‖ := by sorry

end FourierSchur.ExteriorDual

end
end

-- Main Swap Scalar
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! For constant-letter words the masked positive interaction is a scalar,
the product of the two retained lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.MainSwap.One
open Model Model.Generation
open scoped Classical
open QueryPhysical (Controls Sections Words Supported fits pulse)
open PulseSlot.Variable.Physical.Query.Wire (nativeState nativeWidth nativeCode native_norm)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open ExteriorJoin (SwapAction)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n m K j p N k l : ℕ} {t δ : ℝ}
open NormedSpace (exp exp_series_hasSum_exp')
open TransportWords (wordMap)
open QueryPrecision (interaction evolution)

theorem vector_exp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (B : E →L[ℂ] E) (v : E) (z : ℂ) (h : B v = z • v) :
    exp B v = Complex.exp z • v := by sorry

def monoWord (n : ℕ) (a : Fin j) : Word n j := fun _ => a

def mono (n : ℕ) (a : Fin j) : EuclideanSpace ℂ (Word n j) :=
  wordMap n j (Collective.ket (monoWord n a))

theorem mono_apply (a : Fin j) (x : Word n j) :
    mono n a x = if x = monoWord n a then 1 else 0 := by sorry

theorem dwell {s u : Finset (Fin n)} (h : Disjoint s u) (a : Fin j) :
    interaction j s u false (mono n a) =
      ((s.card:ℂ) * (u.card:ℂ)) • mono n a := by sorry

def factor (D : ℝ) (s u : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (((-t/D : ℝ):ℂ)*Complex.I * ((s:ℂ)*(u:ℂ)))

theorem dwell_exp {s u : Finset (Fin n)} (h : Disjoint s u) (a : Fin j) (D t : ℝ) :
    evolution (interaction j s u false) D t (mono n a) =
      factor D s.card u.card t • mono n a := by sorry

end FourierSchur.MainSwap.One

end
end

-- Exterior Mask Supply Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Specializing the real-time printer to the two b²-site words. The fully expanded gate count is distinct from the width bound. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux SiteWidth PulseSlot.Masked QueryPhysical
open HaarPair (Joint)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {p k l K b n D : ℕ} {s t : Finset (Fin n)}

open PulseSlot.Variable.Physical.Digit (request floorLevel)
open PulseSlot.Variable.Physical.Digit.Unified
open Model (Circuit dagger)
open EffectiveLibraryBits (Fast)
open OriginalAlphabet.GridPrinter (fmul)
open ExteriorJoin (SwapAction)
variable {c T s e : ℕ}

abbrev Device := ℕ → Σ n, Circuit n
abbrev Family := ℕ → ℕ → Σ n, Circuit n

def device (U : Device) (s b T : ℕ) := U (request (scale 4 * (s*T)) (b^2) b b)

theorem device_print {U : Device} (hU : Generated U) (s : ℕ)
    (B T : ℕ → ℕ) (hb : Fast B) (ht : Fast T) :
    Generated (fun z => device U s (B z) (T z)) := by sorry

theorem device_range (hs : 32 ≤ s) (hf : floorLevel 1 10 growthRate ≤ s)
    (hb : 0 < b) (ht : 0 < T) (h : (b:ℝ) ≤ Real.exp (2*T)) :
    Range 1 10 growthRate (scale 4 * (s*T)) (b^2) b := by sorry

theorem device_expanded {U : Device} {G R : Polynomial ℕ}
    (hU : Published 1 10 growthRate U G R (pool 1 10 growthRate))
    (hs : 32 ≤ s) (hf : floorLevel 1 10 growthRate ≤ s)
    (hb : 0 < b) (ht : 0 < T) (h : (b:ℝ) ≤ Real.exp (2*T)) :
    let S := device U s b T
    S.1 + S.2.length + (dagger S.2).length ≤
      b^2 * (b^3 * (G+2*(G+G*R)).eval (scale 4 * (s*T))) := by sorry

end FourierSchur.ExteriorMask

end
end

-- Exterior Dual Addresses
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A sparse row carries a single exterior mode and w remaining wires.
Only the m payload bits in the expanded directory are made active. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Sparse
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

def rowWire (h : o+m ≤ R) (i : Fin m) : Fin (w+1) → Fin (R+m*w) :=
  Fin.cases ⟨o+i.val,by omega⟩
    fun j : Fin w => Fin.natAdd R (finProdFinEquiv (i,j))

theorem row_zero (h : o+m ≤ R) (i : Fin m) :
    (rowWire (w:=w) h i 0).val = o+i.val := by sorry

theorem row_next (h : o+m ≤ R) (i : Fin m) (j : Fin w) :
    rowWire h i j.succ = Fin.natAdd R (finProdFinEquiv (i,j)) := by sorry

theorem row_inj (h : o+m ≤ R) :
    Function.Injective (fun x : Fin m × Fin (w+1) => rowWire h x.1 x.2) := by sorry

def live (h : o+m ≤ R) (w : ℕ) : Fin (m*(w+1)) ↪ Fin (R+m*w) :=
  ⟨_, (row_inj (w:=w) h).comp finProdFinEquiv.symm.injective⟩

theorem live_at (h : o+m ≤ R) (i : Fin m) (a : Fin (w+1)) :
    live h w (finProdFinEquiv (i,a)) = rowWire h i a := by sorry

end Sparse
end FourierSchur.ExteriorDual

end
end
