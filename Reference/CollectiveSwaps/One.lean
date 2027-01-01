import Reference.ExteriorPowers.ExteriorJoinJoint
import Reference.AlphabetCircuits.ActiveKeysPulse
import Reference.AlphabetCircuits.ScheduleTM
import Reference.Uniformity.BranchBchRate
import Reference.Interactions.ShareNarrow
import Reference.ExteriorPowers.ExteriorDualWoven
import Reference.PulseCircuits.VacuaStability
import Reference.AlphabetCircuits.SourceMachine
import Reference.PulseGeneration.PathAccept
import Reference.PulseCircuits.PortIntro

-- Main Swap One
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A positive pulse on a one-letter alphabet, with the returned masks,
the same signed clock, the same relative error and exactly six extra gates. -/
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
open QueryPhysical (left right)
open QueryPrecision (interaction evolution)
variable {c : Controls p 1}
open TMAdjoint (uniform_append uniform_dagger)
variable {h : nativeWidth p 4 2 ≤ N} {W P : ℕ → ℕ}
variable {U : Circuit N} {D : ∀ z, Circuit (W z)}

def device (h : nativeWidth p 4 2 ≤ N) (U : Circuit N) : Circuit N :=
  frame h ++ U ++ dagger (frame h)

theorem cost (h : nativeWidth p 4 2 ≤ N) (U : Circuit N) :
    (device h U).length = U.length + 6 := by sorry

theorem action (h : nativeWidth p 4 2 ≤ N) (hU : SwapAction U p 4 2 δ) :
    SwapAction (device h U) p 1 1 δ := by sorry

theorem uniform (hw : Fast W) (hp : Fast P)
    (h : ∀ z, nativeWidth (P z) 4 2 ≤ W z)
    (hu : Generation.Uniform parameters W D) :
    Generation.Uniform parameters W (fun z => device (h z) (D z)) := by sorry

end FourierSchur.MainSwap.One

end
end

-- Exterior Dual Row Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A hybrid estimate on the physical tensor bank. Only slices of the
ideal intermediate states are tested, never perturbed states. -/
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

open Hot (bankLayout batch)
open Control (run_place)

abbrev RowSpace (m w : ℕ) := Space (m*(w+1))
def part (i : Fin m) (w : ℕ) := bankLayout (Hot.rows m (w+1)) i

def SliceBound (V : Circuit (w+1)) (δ : ℝ) (i : Fin m) (x y : RowSpace m w) :=
  ∀ t, ‖run V (split (part i w) x t) - split (part i w) y t‖ ≤
    δ * ‖split (part i w) x t‖

theorem row_bound {V : Circuit (w+1)} {δ : ℝ} (hd : 0 ≤ δ) (i : Fin m)
    (x y : RowSpace m w) (he : SliceBound V δ i x y) :
    ‖run (place (part i w) V) x - y‖ ≤ δ * ‖x‖ := by sorry

theorem sweep_bound (V : Circuit (w+1)) {δ : ℝ} (hd : 0 ≤ δ) (l : List (Fin m))
    (X : ℕ → RowSpace m w) (s : ℝ) (hs : ∀ j, ‖X j‖ ≤ s)
    (h : ∀ j (hj : j < l.length), SliceBound V δ l[j] (X j) (X (j+1))) :
    ‖run (batch (Hot.rows m (w+1)) (fun _ => V) l) (X 0) - X l.length‖ ≤
      (l.length:ℝ) * (δ*s) := by sorry

theorem process_error (a : Frame p 1 m K) (V : Circuit (w+1))
    (X : ℕ → RowSpace m w) {δ : ℝ} (hd : 0 ≤ δ) (s : ℝ) (hs : ∀ j, ‖X j‖ ≤ s)
    (h : ∀ i : Fin m, SliceBound V δ i (X i.val) (X (i.val+1))) :
    let U := process m K p V
    let x := encodeFrame a w (X 0)
    let y := encodeFrame a w (X m)
    ‖run U x - y‖ ≤ m * (δ*s) ∧ ‖run (dagger U) y - x‖ ≤ m * (δ*s) := by sorry

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Exterior Join Printer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary printers, exact call count and the local resource budget of the physical circuit. -/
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

open OriginalAlphabet (padJoint pairWords padJoint_read padJoint_out)
open ExteriorMask (ctrl mask double)
open ExteriorDual (attach supported dataWidth pulse unstar woven)
open PulseSlot.Variable.Physical.Query.Wire (dictionary dictionary_read)
open SmallCycleControl (tagged)
open OriginalAlphabet.RowMove (tagged_ket)
open ExteriorCompress (longSlice longWidth long_le)
open SmallUniform (digitInput widen widen_length widen_run widen_uniform carry_uniform)
open SmallValid (bits)
variable {D m : ℕ} {ε : ℝ}
open ExteriorDual (chain stepCircuit unscaled step_error chain_error occupiedCount)
open OriginalAlphabet.Retained (evolution)
open PulseSlot.Signed (decode)
open SchurControl (carry)
variable {U : Circuit N} {t : ℝ}
open ExteriorCompress (total hodge physical_open loaded)
open ExteriorDual (pulse_degree)
open OriginalAlphabet.ClockLift.Stripe (pad)
open DigitalPulse.Edge.Guard (Trace primitive inverted both_sides)
open OriginalAlphabet.GridPrinter (fadd fmul)
open TMAdjoint (uniform_append uniform_dagger)
open ExteriorCompress (level total_fast hodge_print hodge_limit total_limit)
open SmallUniform (nplus nprod index_fast)
variable {P S H R B C A : ℕ → ℕ}

theorem front_fast (hp : Fast P) (hs : Fast S) (hr : Fast R) :
    Fast (fun z => front (P z) (S z) (R z)) := by sorry

theorem base_fast (hp : Fast P) (hs : Fast S) (hr : Fast R) :
    Fast (fun z => baseWidth (P z) (S z) (R z)) := by sorry

theorem area_fast (hp : Fast P) (hs : Fast S) (hh : Fast H)
    (hr : Fast R) (hb : Fast B) (ha : Fast A) :
    Fast (fun z => area (P z) (S z) (H z) (R z) (B z) (A z)) := by sorry

theorem phase_print (hp : Fast P) (hs : Fast S) (hr : Fast R)
    (hrp : ∀ z, 0<R z) (dual : Bool) :
    Uniform parameters (fun z => baseWidth (P z) (S z) (R z))
      (fun z => phaseGate (P z) (S z) (hrp z) dual) := by sorry

theorem full_print {V : ∀ z, Circuit (A z)} (hp : Fast P) (hs : Fast S) (hh : Fast H)
    (hr : Fast R) (hb : Fast B) (ha : Fast A) (hm : Fast C)
    (hrp : ∀ z, 0<R z) (hk : ∀ z, S z ≤ H z) (hl : ∀ z, R z*R z ≤ H z)
    (he : ∀ z, R z+R z ≤ B z) (hu : Uniform parameters A V) (dual : Bool) :
    let W := fun z => area (P z) (S z) (H z) (R z) (B z) (A z)
    let F := fun z => full (P z) (C z) (hrp z) (hk z) (hl z) (he z) dual (V z)
    Fast W ∧ Uniform parameters W F ∧ Uniform parameters W (fun z => dagger (F z)) := by sorry

def fee (p k K r b m : ℕ) :=
  2*(50000*r^2*level r^3 + (48 + inputWidth p k r + 2*wide p K b)) +
    m*2 + K*(p+3)

theorem full_fee (p m : ℕ) (hr : 0<r) (hk : k ≤ K) (hl : r*r ≤ K)
    (h : r+r ≤ b) (dual : Bool) (U : Circuit N) :
    (full p m hr hk hl h dual U).length ≤ fee p k K r b m + m*U.length := by sorry

end FourierSchur.ExteriorJoin

end
end

-- Main Swap Whole
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One printer covers all positive alphabets, including the scalar case.
The threshold test changes only the three-gate preparation and its inverse. -/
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
open QueryPhysical (Library Billed squares squares_append)
open Recursion (radius weight radius_nonneg radius_one)
variable {T r e g : ℕ} {B S R : ℝ} {cs : List ℕ}
open OriginalAlphabet.PulseAddress (guard guard_uniform)
open TMAdjoint (uniform_append uniform_dagger)

def Whole (p C : ℝ) (d : ℕ) (D : ∀ z, Circuit (w z)) :=
  ∀ a t : ℕ, 1 ≤ a → 1 ≤ t → (a:ℝ) ≤ Real.exp t →
    ((D (Nat.pair a t)).length:ℝ) ≤ price p C d a t ∧
    SwapAction (D (Nat.pair a t)) (32*t) (a^2) a (Real.exp (-(t:ℝ)))

theorem Whole.legal (h : Whole p C d D) : Legal p C d D := by sorry

theorem two_le_width (ha : 2 ≤ a) (b : ℕ) :
    nativeWidth b 4 2 ≤ nativeWidth b (a^2) a := by sorry

theorem price_change (hp : 2 ≤ p) (hC : 0 < C) (ha : 1 ≤ a) (ht : 1 ≤ t) :
    price p C d (max 2 a) t + 6 ≤ price p ((2:ℝ)^p*C + 6) d a t := by sorry

theorem apply_frame (h : nativeWidth (32*t) 4 2 ≤ n)
    (ha : 1 ≤ a) (hs : SwapAction U (32*t) ((max 2 a)^2) (max 2 a) (Real.exp (-(t:ℝ)))) :
    let V := if decide (a = 1) then One.frame h else []
    (V ++ U ++ dagger V).length ≤ U.length + 6 ∧
    SwapAction (V ++ U ++ dagger V) (32*t) (a^2) a (Real.exp (-(t:ℝ))) := by sorry

theorem whole_book (hp : 2 ≤ p) (hyp : Hypothesis p) :
    ∃ (C : ℝ) (d : ℕ) (w : ℕ → ℕ) (D : ∀ z, Circuit (w z)),
      0 < C ∧ Fast w ∧ Generation.Uniform parameters w D ∧
      Generation.Uniform parameters w (fun z => dagger (D z)) ∧ Whole p C d D := by sorry

end FourierSchur.MainSwap

end
end

-- Exterior Dual Plug
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! In an exterior row the set-1 letter is the vacuum. Thus one stored
bit, inverted on entry and exit, suffices for the whole auxiliary word. -/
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

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

def shift (a j : ℕ) := if j < a then j+1 else if j = a then 0 else j

theorem shift_lt (a j : Fin (w+1)) : shift a.val j.val < w+1 := by sorry

def plug (a : Fin (w+1)) : Equiv.Perm (Fin (w+1)) := by
  let g : Fin (w+1) → Fin (w+1) := fun j => ⟨shift a.val j.val,shift_lt _ _⟩
  have he : Function.Injective g := by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    change shift a.val i.val = shift a.val j.val at hv
    unfold shift at hv
    split_ifs at hv <;> omega
  exact Equiv.ofBijective g ⟨he,Finite.surjective_of_injective he⟩

theorem plug_index (a j : Fin (w+1)) : (plug a j).val = shift a.val j.val := by sorry

theorem plug_bit (a : Fin (w+1)) : plug a a = 0 := by sorry

def anchored (a : Fin (w+1)) (V : Circuit (w+1)) :=
  [bitNot 0] ++ relabel (plug a) V ++ dagger [bitNot 0]

def pin (a : Fin (w+1)) :=
  (transport (plug a)).trans (run (dagger [bitNot (0 : Fin (w+1))]))

theorem anchor_run (a : Fin (w+1)) (V : Circuit (w+1)) (v : Space (w+1)) :
    run (anchored a V) (pin a v) = pin a (run V v) := by sorry

theorem anchor_cost (a : Fin (w+1)) (V : Circuit (w+1)) :
    (anchored a V).length = V.length+2 := by sorry

theorem anchor_trace (a : Fin (w+1)) {V : Circuit (w+1)} {T : Circuit n}
    {q : ℕ} (h : Trace T V q) : Trace T (anchored a V) q := by sorry

theorem anchor_print (hw : Fast W) {A : ∀ z, Fin (W z+1)} (ha : Fast (fun z => (A z).val))
    {V : ∀ z, Circuit (W z+1)} (hv : Uniform parameters _ V) :
    Uniform parameters _ (fun z => anchored (A z) (V z)) := by sorry

def privateBits (a : Fin (w+1)) (b : Bits (w+1)) : Bits w :=
  fun j => b ((plug a).symm j.succ)

theorem pin_ket (a : Fin (w+1)) (b : Bits (w+1)) :
    pin a (ket b) = ket (Fin.cons (!b a) (privateBits a b)) := by sorry

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Exterior Join Vac Sign
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The sign of a Fisher-Yates choice is the product of the phases of its nonzero distances. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 1000
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
open NandCompiler (ket join zeros)
open SchurControl (carry)
open SmallCycleControl (tagged)
open BitCircuit (code)
open ExteriorDual (rowScale rowSign)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {w r q n m k t N : ℕ} {F G H : ℕ → ℕ}

open SmallLayer (isWord)
open SmallReflection (phase phase_ket weight)
open SmallReflectionTM (reflect_length reflect_run)

def bitSign (x : RoutingRecord.Word w) : ℂ := if x=0 then 1 else -1

theorem isBlank (x : RoutingRecord.Word w) :
    weight (isWord (fun _ : Unit => zeros (w+1)) (join (cosetBit x) (zeros 1))) false =
      bitSign x := by sorry

theorem blank_action (x : RoutingRecord.Word w) :
    run (blankPhase false w) (basisPad (testWidth w) (cosetBit x)) =
      bitSign x • basisPad (testWidth w) (cosetBit x) := by sorry

abbrev choiceWidth (w : ℕ) := w + testWidth w
def choiceSign (w : ℕ) := carry w (blankPhase false w)
theorem choiceFit (w : ℕ) : w+w ≤ choiceWidth w := by sorry

theorem choice_run (x y : RoutingRecord.Word w) :
    let b := basisPad (choiceWidth w) (join (cosetBit x) (cosetBit y))
    run (choiceSign w) b = bitSign y • b := by sorry

abbrev signWidth (w : ℕ) := cosetParallelWidth w (choiceWidth w)
def signGate (w : ℕ) := cosetParallel (choiceFit w) (choiceSign w) (2^w)

theorem sign_cell (i : RoutingRecord.Word w) (x y : Fisher.Vec w) :
    let b := basisPad (signWidth w) (cosetDistanceWord x y)
    run (Control.place (cosetPairLayout i (choiceFit w)) (choiceSign w)) b =
      bitSign (y i) • b := by sorry

theorem bitSign_eq (i : RoutingRecord.Word w) (y : Fisher.Vec w) (hy : Fisher.Valid y) :
    rowSign (Equiv.swap i (Fisher.reflect y i)) = bitSign (y i) := by sorry

theorem sign_run_aux (x y : Fisher.Vec w) (hy : Fisher.Valid y) (hk : k ≤ 2^w) :
    let b := basisPad (signWidth w) (cosetDistanceWord x y)
    run (cosetParallel (choiceFit w) (choiceSign w) k) b =
      rowSign (Fisher.block (Fisher.reflect y) 0 k) • b := by sorry

theorem sign_run (x y : Fisher.Vec w) (hy : Fisher.Valid y) :
    let b := basisPad (signWidth w) (cosetDistanceWord x y)
    run (signGate w) b = rowSign (Fisher.block (Fisher.reflect y) 0 (2^w)) • b := by sorry

theorem choice_length (w : ℕ) : (choiceSign w).length = 2*(1+(w+1)*7)+1 := by sorry

theorem sign_length (w : ℕ) :
    (signGate w).length = 2^w * (2*(1+(w+1)*7)+1) := by sorry

theorem sign_print (hw : A2TM.Small F) :
    Fast (fun z => signWidth (F z)) ∧
      Uniform parameters (fun z => signWidth (F z)) (fun z => signGate (F z)) := by sorry

end FourierSchur.ExteriorJoin

end
end

-- Main Swap Library
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual gate lists for the swap branch. Each occurrence specifies its
clock precision, dimension, physical embedding and control depth. -/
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
open QueryPhysical (Library Billed squares squares_append)
open Recursion (radius weight radius_nonneg radius_one)
variable {T r e g : ℕ} {B S R : ℝ} {cs : List ℕ}

def library (D : ∀ z, Circuit (w z)) (T r : ℕ) : Library :=
  fun _ a U => ∃ t ≤ T, 1 ≤ t ∧ 1 ≤ a ∧ (a:ℝ) ≤ Real.exp t ∧
    ∃ j ≤ r, parts (D (Nat.pair a t)) a j _ a U

def surcharge (C : ℝ) (d T r : ℕ) : ℝ := 22^r * C * (T:ℝ)^d

theorem surcharge_nonneg (hC : 0 < C) (d T r : ℕ) : 0 ≤ surcharge C d T r := by sorry

theorem cell {V : Circuit m} {U : Circuit n} (h : parts V a e n a U) :
    U.length ≤ 22^e * V.length := by sorry

theorem occurrence (hC : 0 < C) (hD : Whole p C d D) (h : library D T r n a U) :
    1 ≤ a ∧ (U.length:ℝ) ≤ (a:ℝ)^p * surcharge C d T r ∧
    ∃ t ≤ T, SwapAction (D (Nat.pair a t)) (32*t) (a^2) a (Real.exp (-(t:ℝ))) := by sorry

theorem billed_pos (h : Billed (library D T r) U g cs) :
    ∀ a ∈ cs, 1 ≤ a := by sorry

theorem paid_cost (hp : 2 ≤ p) (hC : 0 < C) (hD : Whole p C d D)
    (h : Billed (library D T r) U g cs) (hb : ∀ a ∈ cs, (a:ℝ) ≤ R) :
    (U.length:ℝ) ≤ g + (squares cs:ℝ) * (R^(p-2) * surcharge C d T r) := by sorry

end FourierSchur.MainSwap

end
end

-- Exterior Dual Ledger
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Count every routine call in every allocated row, including inactive
rows. In the sparse regime r=1 the shared retained time is unchanged
and one group uses b positive swap calls. -/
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

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

variable {b q t L : ℕ}

def stage (m K p : ℕ) (a : Fin (w+1)) (V : Circuit (w+1)) :=
  process m K p (anchored a V)

theorem stage_trace {T : Circuit n} {V : Circuit (w+1)} (m K p : ℕ) (a : Fin (w+1))
    (h : Trace T V b) : Trace T (stage m K p a V) (m*b) := by sorry

theorem stage_length (m K p : ℕ) (a : Fin (w+1)) (V : Circuit (w+1)) :
    (stage m K p a V).length = 2*(Directory.circuit m K p 1).length + m*(V.length+2) := by sorry

theorem stage_paid (a : Fin (w+1)) (V : Circuit (w+1)) (h : 0 < m+K)
    (hw : PulseRoute.widthN (m+K) ≤ R) (hp : p+1 ≤ R) :
    (stage m K p a V).length ≤ 2*(m+K)*Directory.toll R + m*(V.length+2) := by sorry

theorem stage_print {M D P : ℕ → ℕ} (hm : Fast M) (hk : Fast D) (hp : Fast P)
    (hw : Fast W) (hm₁ : ∀ z, 0 < M z) {A : ∀ z, Fin (W z+1)} (ha : Fast (fun z => (A z).val))
    {V : ∀ z, Circuit (W z+1)} (hv : Uniform parameters _ V) :
    let D₀ := fun z => span (M z) (D z) (P z) (W z)
    let F := fun z => stage (M z) (D z) (P z) (A z) (V z)
    Fast D₀ ∧ Uniform parameters D₀ F ∧ Uniform parameters D₀ (fun z => dagger (F z)) := by sorry

def fee (t R q : ℕ) := 2*(t+1)*Directory.toll R + t*(q+2)

theorem stage_invoice (a : Fin (w+1)) (V : Circuit (w+1)) (h : 0 < K)
    (hw : PulseRoute.widthN (t*K+K) ≤ R) (hp : p+1 ≤ R)
    (T : Circuit n) (hv : V.length ≤ q+b*T.length) :
    (stage (t*K) K p a V).length ≤ K*fee t R q + (t*K*b)*T.length := by sorry

theorem square_charge (t K b : ℕ) :
    (t*(t*K*b))*b^2 = K*(t^2*b^3) := by sorry

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Exterior Join Vac Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Preparation of the normalized alternating sum of all permutations of a full row. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 1000
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
open NandCompiler (ket join zeros)
open SchurControl (carry)
open SmallCycleControl (tagged)
open BitCircuit (code)
open ExteriorDual (rowScale rowSign)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {w r q n m k t N : ℕ} {F G H : ℕ → ℕ}
open Fisher (permute)
open Coset (amp)
open TMAdjoint (uniform_append uniform_dagger)
open SmallValid (bits)

abbrev signedWidth (w q : ℕ) := cosetFisherWidth w q + signWidth w
theorem signedFirst (w q : ℕ) : cosetReflectWidth w ≤ signedWidth w q := by sorry

theorem signedTape (w q : ℕ) : cosetTapeWidth w q ≤ signedWidth w q := by sorry

theorem signedLast (w q : ℕ) : fisherSparseWidth w ≤ signedWidth w q := by sorry

theorem signedStep (w q : ℕ) : signWidth w ≤ signedWidth w q := by sorry

theorem signedFit (w q : ℕ) : 2^w*w+2^w*w ≤ signedWidth w q := by sorry

def signedChoices (hw : 0<w) (q : ℕ) : Circuit (signedWidth w q) :=
  widen (signedFirst w q) (cosetReflect hw) ++
  widen (signedTape w q) (cosetTape w q) ++
  widen (signedStep w q) (signGate w) ++
  widen (signedLast w q) (fisherSparse w)

def signedTarget (n : ℕ) (s : Fisher.Labels w) : Space n :=
  amp (Fisher.Orders s.val) • ∑ σ : Fisher.Orders s.val, rowSign σ.val •
    basisPad n (join (cosetVector s.val) (cosetVector (fun i => σ.val i)))

theorem signed_exact (hw : 0<w) (q : ℕ) (s : Fisher.Labels w) :
    run (widen (signedLast w q) (fisherSparse w))
      (run (widen (signedStep w q) (signGate w))
        (ReachPad (signedTape w q) (cosetPartial (cosetCellWidth w q) (Fisher.reflect s.val) (2^w)))) =
      signedTarget (signedWidth w q) s := by sorry

theorem signed_run (hw : 0<w) (hq : 0<q) (s : Fisher.Labels w) :
    ‖run (signedChoices hw q) (basisPad (signedWidth w q) (cosetVector s.val)) -
      signedTarget (signedWidth w q) s‖ ≤ 1/(q:ℝ) := by sorry

theorem signed_print (hw : A2TM.Small F) (hq : Fast G) (hp : ∀ i, 0<F i) :
    Fast (fun i => signedWidth (F i) (G i)) ∧
      Uniform parameters (fun i => signedWidth (F i) (G i))
        (fun i => signedChoices (hp i) (G i)) := by sorry

def profile (w q : ℕ) := (w+1)^5 + (w+SmallCycleControl.bits q+1)^2
theorem signed_bound (hw : 0<w) (q : ℕ) :
    signedWidth w q + (signedChoices hw q).length ≤ 40500030*2^w*profile w q := by sorry

end FourierSchur.ExteriorJoin

end
end

-- Exterior Dual Probe
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact little-endian position of the single exterior letter. Both
polarities have the same input and output encoding. -/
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

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeWidth field_read fields)
open ExteriorJoin (timeBits headBits title wide board embed SwapAction repeatGate tariff)
open ExteriorMask (ctrl mask double)
open ElementaryFixed (quant)
open Toffoli (flipAt)
variable {b q t : ℕ}

def sampleAt (hK : 0 < K) (hb : 1+1 ≤ b) : Fin ((K+K)*Nat.clog 2 b) :=
  finProdFinEquiv (Fin.natAdd K ⟨0,hK⟩,⟨0,Nat.clog_pos (by decide) hb⟩)

def probe (p : ℕ) (hK : 0 < K) (hb : 1+1 ≤ b) : Fin (wide p K b) :=
  right _ _ (right (title p K) _ (sampleAt hK hb))

def wire (hN : nativeWidth p K b ≤ w+1) (hK : 0<K) (hb : 1+1 ≤ b) :
    Fin (headBits p K + w + 1) :=
  Fin.castLE (Nat.add_le_add_left hN _) (probe p hK hb)

theorem wire_pos (hN : nativeWidth p K b ≤ w+1) (hK : 0<K) (hb : 1+1 ≤ b) :
    (wire hN hK hb).val = headBits p K + (title p K + Nat.clog 2 b * K) := by sorry

def solitary (x : Modes 1) : Long 1 := fun _ => x

def letters (K : ℕ) (hb : 1+1 ≤ b) (u : Letters k 1) (x : Modes 1) :=
  double K (show 0<b by omega) (ExteriorJoin.castWord hb u)
    (ExteriorJoin.castWord hb (solitary x))

theorem letters_own (hK : 0<K) (hb : 1+1 ≤ b) (u : Letters k 1) (x : Modes 1) :
    letters K hb u x (Fin.natAdd K ⟨0,hK⟩) = Fin.castLE hb x := by sorry

theorem letters_other (hK : 0<K) (hb : 1+1 ≤ b) (u : Letters k 1) (x y : Modes 1)
    (i : Fin (K+K)) (hi : i ≠ Fin.natAdd K ⟨0,hK⟩) :
    letters K hb u x i = letters K hb u y i := by sorry

theorem fields_at (hK : 0<K) (hb : 1+1 ≤ b) (u : Letters k 1) (x : Modes 1) :
    fields (K:=K) (letters K hb u x) (sampleAt hK hb) = x.val.testBit 0 := by sorry

def changeMode : Equiv.Perm (Modes 1) := Equiv.swap 0 1

theorem fields_change (hK : 0<K) (hb : 1+1 ≤ b) (u : Letters k 1) (x : Modes 1) :
    flipAt (sampleAt hK hb) (fields (K:=K) (letters K hb u x)) =
      fields (K:=K) (letters K hb u (changeMode x)) := by sorry

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Exterior Join Vac Cast
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Add the occupied-set bit to each letter and erase both Fisher registers. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 1000
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
open NandCompiler (ket join zeros)
open SchurControl (carry)
open SmallCycleControl (tagged)
open BitCircuit (code)
open ExteriorDual (rowScale rowSign)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {w r q n m k t N : ℕ} {F G H : ℕ → ℕ}
open Fisher (permute)
open Coset (amp)
open TMAdjoint (uniform_append uniform_dagger)
open SmallValid (bits)
open ExteriorDual (filled filled_middle filledRows)
open EffectiveLibraryBinary (nat_lt nat_eq nat_add nat_sub nat_mul)
abbrev PermRow (r : ℕ) := Equiv.Perm (Fin r)
abbrev nrow (r : ℕ) := r*bits (r+r)
abbrev pairW (w : ℕ) := 2^w*w+2^w*w

def rowPacked (σ : PermRow r) : Bits (nrow r) :=
  code (digitInput (fun i => Fin.natAdd r (σ i)))
def rowPair (σ : PermRow (2^w)) : Bits (pairW w) :=
  join (zeros (2^w*w)) (cosetVector (fun i => σ i))

theorem rowDigits (w : ℕ) : bits (2^w+2^w) = w+1 := by sorry

theorem highBit (i : RoutingRecord.Word w) (k : ℕ) (hk : k < bits (2^w+2^w)) :
    (2^w+i.val).testBit k = if k<w then i.val.testBit k else true := by sorry

def addSet (w : ℕ) : DataBank := fun i t =>
  if t<w then wordAt (2^w*w) w i t else pairW w+1

def toSet (w : ℕ) : BinaryMap (pairW w) (nrow (2^w)) where
  count := 2
  rows := firstPair
  out := interleave (bits (2^w+2^w)) (addSet w)
  pos := by rw [nrow,rowDigits];positivity
  safe := firstPair_safe _
  ready := by
    apply interleave_safe
    intro i hi t ht
    unfold addSet
    split
    · rename_i h
      exact (wordAt_before (2^w*w) (2^w) w i hi t h).trans_le (Nat.le_add_right ..)
    omega

def fromSet (hw : 0<w) : BinaryMap (nrow (2^w)) (pairW w) where
  count := 2
  rows := firstPair
  out := joinAt (2^w*w) (fun _ => nrow (2^w))
    (interleave w (wordAt 0 (bits (2^w+2^w))))
  pos := by unfold pairW;positivity
  safe := firstPair_safe _
  ready := by
    refine join_safe (fun _ _ => by omega) (interleave_safe ?_)
    intro i hi t ht
    exact (bareWords_ready (2^w) (2^w+2^w) i hi t (by rw [rowDigits];omega)).trans_le
      (Nat.le_add_right ..)

theorem toSet_run (σ : PermRow (2^w)) : ComputesBits (toSet w) (rowPair σ) (rowPacked σ) := by sorry

theorem fromSet_run (hw : 0<w) (σ : PermRow (2^w)) :
    ComputesBits (fromSet hw) (rowPacked σ) (rowPair σ) := by sorry

abbrev setWidth (w : ℕ) := pairW w + nrow (2^w) + 2 + 2 + 3
def setGate (hw : 0<w) : Circuit (setWidth w) := codec (toSet w) (fromSet hw)

theorem set_run (hw : 0<w) (σ : PermRow (2^w)) :
    run (setGate hw) (ReachPad (by unfold setWidth;omega) (ket (rowPair σ))) =
      ReachPad (by unfold setWidth;omega) (ket (rowPacked σ)) := by sorry

theorem set_fee (hw : 0<w) :
    (setGate hw).length ≤ 48 + pairW w + 2*nrow (2^w) := by sorry

theorem row_fast (hf : Fast F) : Fast (fun z => nrow (F z)) := by sorry

theorem addSet_fast (hf : Fast F) (hp : Fast (fun z => 2^F z)) :
    BinaryBank (fun z => addSet (F z)) := by sorry

set_option maxHeartbeats 28000
theorem removeSet_fast {A B C D : ℕ → ℕ} (ha : Fast A) (hb : Fast B) (hc : Fast C) (hd : Fast D) :
    TableBits (fun z => joinAt (A z) (fun _ => B z)
      (interleave (C z) (wordAt 0 (D z)))) := by sorry

theorem from_fast_set (h : Fast F) (g : Fast (fun z => 2^F z)) :
    TableBits (fun z => joinAt (2^F z * F z) (fun _ => nrow (2^F z))
      (interleave (F z) (wordAt 0 (bits (2^F z+2^F z))))) := by sorry

theorem to_print_set (h : Fast F) (g : Fast (fun z => 2^F z)) :
    BinaryPrinted (fun z => toSet (F z)) := by sorry

theorem from_print_set (h : Fast F) (g : Fast (fun z => 2^F z)) (hp : ∀ i, 0<F i) :
    BinaryPrinted (fun z => fromSet (hp z)) := by sorry

theorem set_print (hf : A2TM.Small F) (hw : ∀ z, 0<F z) :
    Fast (fun z => setWidth (F z)) ∧
      Uniform parameters (fun z => setWidth (F z)) (fun z => setGate (hw z)) := by sorry

end FourierSchur.ExteriorJoin

end
end

-- Exterior Dual Dispatch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual reversible sparse sweep. Every row has one copy of the
short word. The opposite polarity uses a one-qubit Hodge operation. -/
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

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeWidth field_read fields)
open ExteriorJoin (timeBits headBits title wide board embed SwapAction repeatGate tariff)
open ExteriorMask (ctrl mask double)
open ElementaryFixed (quant)
open Toffoli (flipAt)
variable {b q t : ℕ}

def panel (i : Fin n) : Circuit n := [mark i] ++ [bitNot i]

def opening (dual : Bool) (i : Fin n) : Circuit n := if dual then panel i else []

def routine (p K b : ℕ) (dual : Bool) (U : Circuit (w+1))
    (i : Fin (headBits p K+w+1)) :=
  opening dual i ++ repeatGate p K b dual U ++ dagger (opening dual i)

theorem routine_trace (p K b : ℕ) (dual : Bool) (U : Circuit (w+1))
    (i : Fin (headBits p K+w+1)) : Trace U (routine p K b dual U i) b := by sorry

theorem routine_charge (p K b : ℕ) (dual : Bool) (U : Circuit (w+1))
    (i : Fin (headBits p K+w+1)) :
    (routine p K b dual U i).length ≤ (2*b+K*(p+3)+4) + b*U.length := by sorry

theorem square_pos (hb : 1+1 ≤ b) : 0 < b*b := by sorry

def dispatch (t K q p b : ℕ) (dual : Bool) (U : Circuit (w+1))
    (hN : nativeWidth p (b*b) b ≤ w+1) (hb : 1+1 ≤ b) : Circuit (span (t*K) K q (headBits p (b*b)+w)) :=
  let i := wire hN (square_pos hb) hb
  stage (t*K) K q i (routine p (b*b) b dual U i)

theorem dispatch_trace (t K q p b : ℕ) (dual : Bool) (U : Circuit (w+1))
    (hN : nativeWidth p (b*b) b ≤ w+1) (hb : 1+1 ≤ b) :
    Trace U (dispatch t K q p b dual U hN hb) (t*K*b) := by sorry

theorem dispatch_invoice (dual : Bool) (U : Circuit (w+1))
    (hN : nativeWidth p (b*b) b ≤ w+1) (hb : 1+1 ≤ b)
    (h : 0<K) (hw : PulseRoute.widthN (t*K+K) ≤ R) (hp : q+1 ≤ R) :
    (dispatch t K q p b dual U hN hb).length ≤
      K*fee t R (2*b + b*b*(p+3) + 4) + (t*K*b)*U.length := by sorry

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Exterior Join Vac Row
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical preparation of one occupied row of width 2^w. -/
set_option autoImplicit false
set_option maxHeartbeats 115000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 1000
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
open NandCompiler (ket join zeros)
open SchurControl (carry)
open SmallCycleControl (tagged)
open BitCircuit (code)
open ExteriorDual (rowScale rowSign)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {w r q n m k t N : ℕ} {F G H : ℕ → ℕ}
open Fisher (permute)
open Coset (amp)
open TMAdjoint (uniform_append uniform_dagger)
open SmallValid (bits)
open ExteriorDual (filled filled_middle filledRows)
open EffectiveLibraryBinary (nat_lt nat_eq nat_add nat_sub nat_mul)
open ExteriorDual (rowSign_norm orderAmplitude Orders)

def singleList (w : ℕ) : Fisher.Labels w :=
  ⟨fun _ => 0,fun _ => Fin.zero_le _,fun _ _ _ _ => rfl⟩

def permList (w : ℕ) : PermRow (2^w) ≃ Fisher.Orders (singleList w).val where
  toFun σ := ⟨σ,fun _ => rfl⟩
  invFun σ := σ.val
  left_inv _ := rfl
  right_inv _ := rfl

def rowVac (r : ℕ) : Space (nrow r) :=
  ∑ σ : PermRow r, (rowScale r * rowSign σ) • ket (rowPacked σ)

theorem rowPair_target (w n : ℕ) :
    signedTarget n (singleList w) = ∑ σ : PermRow (2^w),
      (rowScale (2^w)*rowSign σ) • basisPad n (rowPair σ) := by sorry

abbrev rowWork (w q : ℕ) := signedWidth w q + setWidth w
abbrev rowRoom (w q : ℕ) := nrow (2^w) + rowWork w q
theorem rowFit (w q : ℕ) : nrow (2^w) ≤ rowRoom w q := by sorry

theorem rowA (w q : ℕ) : signedWidth w q ≤ rowRoom w q := by sorry

theorem rowB (w q : ℕ) : setWidth w ≤ rowRoom w q := by sorry

def makeRow (hw : 0<w) (q : ℕ) : Circuit (rowRoom w q) :=
  widen (rowA w q) (signedChoices hw q) ++ widen (rowB w q) (setGate hw)

theorem makeRow_ideal (hw : 0<w) (q : ℕ) :
    run (widen (rowB w q) (setGate hw))
      (ReachPad (rowA w q) (signedTarget (signedWidth w q) (singleList w))) =
      ReachPad (rowFit w q) (rowVac (2^w)) := by sorry

theorem basis_zero (i n : ℕ) : basisPad n (zeros i) = ket (zeros n) := by sorry

theorem makeRow_error (hw : 0<w) (hq : 0<q) :
    ‖run (makeRow hw q) (ket (zeros (rowRoom w q))) -
      clean _ (rowWork w q) (rowVac (2^w))‖ ≤ 1/(q:ℝ) := by sorry

theorem rowPacked_inj (r : ℕ) : Function.Injective (rowPacked (r:=r)) := by sorry

theorem rowVac_norm (r : ℕ) : ‖rowVac r‖ = 1 := by sorry

theorem row_print (hf : A2TM.Small F) (hg : Fast G) (hp : ∀ i, 0<F i) :
    Fast (fun z => rowWork (F z) (G z)) ∧
      Uniform parameters (fun z => rowRoom (F z) (G z)) (fun z => makeRow (hp z) (G z)) := by sorry

theorem row_bound (hw : 0<w) (q : ℕ) :
    rowRoom w q + ((makeRow hw q).length + 2) ≤ 40500100*2^w*profile w q := by sorry

end FourierSchur.ExteriorJoin

end
end

-- Exterior Dual Dispatch TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One uniform binary program for all rows, with its exact adjoint. -/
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

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeWidth field_read fields)
open ExteriorJoin (timeBits headBits title wide board embed SwapAction repeatGate tariff)
open ExteriorMask (ctrl mask double)
open ElementaryFixed (quant)
open Toffoli (flipAt)
variable {b q t : ℕ}

variable {P H B T D Q : ℕ → ℕ}

theorem opening_print (dual : Bool) (hw : Fast W) {A : ∀ z, Fin (W z)}
    (ha : Fast (fun z => (A z).val)) :
    Uniform parameters _ (fun z => opening dual (A z)) := by sorry

theorem routine_print {V : ∀ z, Circuit (W z+1)}
    (hp : Fast P) (hk : Fast H) (hb : Fast B) (hw : Fast W) (hk₁ : ∀ z, 0<H z)
    (hu : Uniform parameters _ V) (dual : Bool)
    {A : ∀ z, Fin (headBits (P z) (H z)+W z+1)} (ha : Fast (fun z => (A z).val)) :
    Uniform parameters _ (fun z => routine (P z) (H z) (B z) dual (V z) (A z)) := by sorry

theorem wire_fast (hp : Fast P) (hk : Fast H) (hb : Fast B)
    (hN : ∀ z, nativeWidth (P z) (H z) (B z) ≤ W z+1)
    (hK : ∀ z, 0 < H z) (hB : ∀ z, 1+1 ≤ B z) :
    Fast (fun z => (wire (hN z) (hK z) (hB z)).val) := by sorry

theorem dispatch_print {V : ∀ z, Circuit (W z+1)}
    (ht : Fast T) (hk : Fast D) (hq : Fast Q) (hp : Fast P) (hb : Fast B) (hw : Fast W)
    (ht₁ : ∀ z, 0<T z) (hk₁ : ∀ z, 0<D z)
    (hu : Uniform parameters _ V) (dual : Bool)
    (hN : ∀ z, nativeWidth (P z) (B z*B z) (B z) ≤ W z+1)
    (hB : ∀ z, 1+1 ≤ B z) :
    let S := fun z => span (T z*D z) (D z) (Q z) (headBits (P z) (B z*B z)+W z)
    let F := fun z => dispatch (T z) (D z) (Q z) (P z) (B z) dual (V z) (hN z) (hB z)
    Fast S ∧ Uniform parameters S F ∧ Uniform parameters S (fun z => dagger (F z)) := by sorry

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Exterior Join Vac Batch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Parallel preparation returns a packed product and a clean work register. -/
set_option autoImplicit false
set_option maxHeartbeats 92000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 1000
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
open NandCompiler (ket join zeros)
open SchurControl (carry)
open SmallCycleControl (tagged)
open BitCircuit (code)
open ExteriorDual (rowScale rowSign)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {w r q n m k t N : ℕ} {F G H : ℕ → ℕ}
open Fisher (permute)
open Coset (amp)
open TMAdjoint (uniform_append uniform_dagger)
open SmallValid (bits)
open ExteriorDual (filled filled_middle filledRows)
open EffectiveLibraryBinary (nat_lt nat_eq nat_add nat_sub nat_mul)
open ExteriorDual (rowSign_norm orderAmplitude Orders)
open PulseSlot.Variable.Physical.Vacua (merged repeat_bound bank_input)
open PulseSlot.Variable.Physical.Vacua.Print (assemble action generated count)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.ClockLift.Stripe (merge)
open PulseRoutePlace (transport)
open GridTensorCore (state state_at)

theorem assemble_error {δ : ℝ} (n : ℕ) (C : Circuit (k+m)) (x : Space k) (hx : ‖x‖ = 1)
    (he : ‖run C (ket (zeros (k+m))) - clean k m x‖ ≤ δ) :
    ‖run (assemble n k m C) (ket (zeros (n*k+n*m))) -
      clean (n*k) (n*m) (state (rows n k) (fun _ => x))‖ ≤ n*δ := by sorry

abbrev rowBatch (s r : ℕ) := state (rows s (nrow r)) (fun _ => rowVac r)
def batchRows (s : ℕ) (hw : 0<w) (q : ℕ) :=
  assemble s (nrow (2^w)) (rowWork w q) (makeRow hw q)

theorem rowPos (w : ℕ) : 0<nrow (2^w) := by sorry

theorem batch_bound (s : ℕ) (hw : 0<w) (q : ℕ) :
    s*nrow (2^w)+s*rowWork w q+(batchRows s hw q).length ≤
      s*(40500100*2^w*profile w q) := by sorry

theorem batch_print (hf : A2TM.Small F) (hg : Fast G) (hh : Fast H)
    (hp : ∀ i, 0<F i) (hs : ∀ i, 0<H i) :
    let W := fun i => H i * nrow (2^F i) + H i * rowWork (F i) (G i)
    let C := fun i => batchRows (H i) (hp i) (G i)
    Fast W ∧ Uniform parameters W C ∧ Uniform parameters W (fun i => dagger (C i)) := by sorry

def rowCells (σ : Orders r) :=
  (GridTensorCore.read (rows r (nrow r))).symm (fun i => rowPacked (σ i))

theorem cells_words (σ : Orders r) :
    rowCells σ = ExteriorCompress.words (filledRows σ) := by sorry

theorem batch_expansion (r : ℕ) :
    rowBatch r r = ∑ σ : Orders r, orderAmplitude σ •
      ket (rowCells σ) := by sorry

def vacuumLong (r : ℕ) : Space (ExteriorCompress.longWidth r) :=
  ∑ σ : Orders r, orderAmplitude σ •
    ket (ExteriorCompress.longCode (ExteriorDual.flatten (filledRows σ)))

theorem vacuum_overlay (h : ExteriorCompress.longWidth r ≤ N) (u : r*nrow r ≤ N) :
    ReachPad h (vacuumLong r) = ReachPad u (rowBatch r r) := by sorry

theorem vacuum_alternating (r : ℕ) :
    ReachPad (ExteriorCompress.long_le r) (vacuumLong r) =
      ExteriorCompress.alternating (filled r) (filled_middle r) := by sorry

end FourierSchur.ExteriorJoin

end
end

-- Exterior Dual Dense Pins
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An exact placement of the common time register, one auxiliary group
and the corresponding addressed word. The high half of the enlarged
group alphabet contains the occupied data. -/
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

namespace Dense
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorJoin (timeBits headBits title wide board embed SwapAction repeatGate tariff)
open GroupRows (field)
open SignalCopy (loc loc_fast)
open EffectiveLibraryBinary (nat_sub)
variable {s g e q b : ℕ} {G E N S M : ℕ → ℕ}

abbrev active (s g e n : ℕ) := s+g*e+(g+g)*n

def address (s g e n i j : ℕ) :=
  if j < s then j else if j < s+e then s+i*e+(j-s)
  else s+g*e+(g+i)*n+(j-(s+e))

theorem fits_row (s e n : ℕ) (i : Fin g) (j : Fin (s+(e+n))) :
    address s g e n i.val j.val < active s g e n := by sorry

def pins (s e n : ℕ) (i : Fin g) : Fin (s+(e+n)) ↪ Fin (active s g e n) where
  toFun j := ⟨_,fits_row s e n i j⟩
  inj' := by
    intro j k h
    have hi := Nat.mul_le_mul_right e (show i.val+1 ≤ g from i.isLt)
    rw [Nat.succ_mul] at hi
    have he := congrArg Fin.val h
    change address s g e n i.val j.val = address s g e n i.val k.val at he
    apply Fin.ext
    unfold address at he
    split_ifs at he <;> omega

theorem time_at (s e n : ℕ) (i : Fin g) (j : Fin s) :
    pins s e n i (left _ _ j) = left _ _ (left _ _ j) := by sorry

theorem aux_at (s e n : ℕ) (i : Fin g) (j : Fin e) :
    pins s e n i (right _ _ (left _ _ j)) = left _ _ (right _ _ (finProdFinEquiv (i,j))) := by sorry

theorem row_at (s e n : ℕ) (i : Fin g) (j : Fin n) :
    pins s e n i (right _ _ (right _ _ j)) =
      right _ _ (finProdFinEquiv (Fin.natAdd g i,j)) := by sorry

def line (s e n : ℕ) (i : Fin g) := localLayout (pins s e n i)

def action (s e n : ℕ) (i : Fin g) (V : Circuit (s+(e+n))) :=
  place (line s e n i) V

def bankRun (s g e n : ℕ) (V : Circuit (s+(e+n))) :=
  (List.finRange g).flatMap (fun i => action s e n i V)

theorem bank_length (s g e n : ℕ) (V : Circuit (s+(e+n))) :
    (bankRun s g e n V).length = g*V.length := by sorry

theorem bank_trace {T : Circuit m} {V : Circuit (s+(e+n))}
    (g : ℕ) (h : Trace T V b) :
    Trace T (bankRun s g e n V) (g*b) := by sorry

end Dense
end FourierSchur.ExteriorDual

end
end

-- Exterior Join Vac Any
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single uniform printer including the one-slot boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 98000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 1000
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
open NandCompiler (ket join zeros)
open SchurControl (carry)
open SmallCycleControl (tagged)
open BitCircuit (code)
open ExteriorDual (rowScale rowSign)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {w r q n m k t N : ℕ} {F G H : ℕ → ℕ}
open Fisher (permute)
open Coset (amp)
open TMAdjoint (uniform_append uniform_dagger)
open SmallValid (bits)
open ExteriorDual (filled filled_middle filledRows)
open EffectiveLibraryBinary (nat_lt nat_eq nat_add nat_sub nat_mul)
open ExteriorDual (rowSign_norm orderAmplitude Orders)
open PulseSlot.Variable.Physical.Vacua (merged repeat_bound bank_input)
open PulseSlot.Variable.Physical.Vacua.Print (assemble action generated count)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.ClockLift.Stripe (merge)
open PulseRoutePlace (transport)
open GridTensorCore (state state_at)
open PulseSlot.Variable.Physical.Digit.Unified (select select_uniform select_fast)

abbrev tiny := nrow (2^0)
def tinyIndex : Fin tiny := ⟨0,rowPos 0⟩
def tinyRow : Circuit tiny := [bitNot tinyIndex]

theorem tiny_run : run tinyRow (ket (zeros tiny)) = rowVac (2^0) := by sorry

def spare : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w+1, q => rowWork (w+1) q

def rowAny : ∀ w q : ℕ, Circuit (nrow (2^w)+spare w q)
  | 0, _ => tinyRow
  | w+1,q => makeRow (Nat.succ_pos w) q

def MakesRow (r q a : ℕ) (V : Circuit (nrow r+a)) :=
  ‖run V (ket (zeros (nrow r+a))) - clean (nrow r) a (rowVac r)‖ ≤ 1/(q:ℝ)

theorem makes_row (hw : 0<w) (hq : 0<q) :
    MakesRow (2^w) q (rowWork w q) (makeRow hw q) := by sorry

theorem any_error (w : ℕ) (hq : 0<q) :
    MakesRow (2^w) q (spare w q) (rowAny w q) := by sorry

theorem any_fee (w q : ℕ) :
    nrow (2^w)+spare w q+((rowAny w q).length + 2) ≤ 40500100*2^w*profile w q := by sorry

theorem some_width (hw : A2TM.Small F) : A2TM.Small (fun z => max (F z) 1) := by sorry

theorem spare_fast (hw : A2TM.Small F) (hq : Fast G) :
    Fast (fun z => spare (F z) (G z)) := by sorry

theorem any_print (hw : A2TM.Small F) (hq : Fast G) :
    Uniform parameters (fun z => nrow (2^F z)+spare (F z) (G z))
      (fun z => rowAny (F z) (G z)) := by sorry

end FourierSchur.ExteriorJoin

end
end

-- Exterior Dual Dense TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary addressing of every occupied group. The same row circuit is
placed at a different pair of data and auxiliary offsets in each call. -/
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

namespace Dense
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorJoin (timeBits headBits title wide board embed SwapAction repeatGate tariff)
open GroupRows (field)
open SignalCopy (loc loc_fast)
open EffectiveLibraryBinary (nat_sub)
variable {s g e q b : ℕ} {G E N S M : ℕ → ℕ}

theorem address_fast {I : ℕ → ℕ} (hs : Fast S) (hg : Fast G) (he : Fast E) (hn : Fast N)
    (hi : Fast I) :
    Fast (fun x : ℕ × ℕ => address (S x.1) (G x.1) (E x.1) (N x.1) (I x.1) x.2) := by sorry

theorem active_fast (hs : Fast S) (hg : Fast G) (he : Fast E) (hn : Fast N) :
    Fast (fun z => active (S z) (G z) (E z) (N z)) := by sorry

theorem line_val (s e n : ℕ) (i : Fin g) (j : Fin (s+(e+n))) :
    address s g e n i.val j.val = (line s e n i (.inl j)).val := by sorry

theorem action_print (hs : Fast S) (hg : Fast G) (he : Fast E) (hn : Fast N)
    {I : ∀ z, Fin (G z)} (hi : Fast (fun z => (I z).val))
    {V : ∀ z, Circuit (S z+(E z+N z))}
    (hv : Uniform parameters _ V) :
    Uniform parameters _ (fun z => action (S z) (E z) (N z) (I z) (V z)) := by sorry

theorem bank_steps (s g e n : ℕ) (hg : 1 ≤ g) (V : Circuit (s+(e+n))) :
    (List.range g).flatMap (fun i => action s e n (loc hg i) V) = bankRun s g e n V := by sorry

theorem bank_print (hs : Fast S) (hg : Fast G) (he : Fast E) (hn : Fast N)
    (h₁ : ∀ z, 1 ≤ G z) {V : ∀ z, Circuit (S z+(E z+N z))}
    (hv : Uniform parameters _ V) (hl : ∀ z, 0 < (V z).length) :
    Uniform parameters _ (fun z => bankRun (S z) (G z) (E z) (N z) (V z)) := by sorry

end Dense
end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Dense Dispatch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Generate the requests, gather by stable sorting, apply a single
bank of row operations and invert both routing passes. -/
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

namespace Dense
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorJoin (timeBits headBits title wide board embed SwapAction repeatGate tariff)
open GroupRows (field)
open SignalCopy (loc loc_fast)
open EffectiveLibraryBinary (nat_sub)
variable {s g e q b : ℕ} {G E N S M : ℕ → ℕ}

abbrev space (K g q w b p e n : ℕ) :=
  timeBits p + g*e + Unpack.bank K (g+g) (q+1) w (b^2) ((g+g)*n)

def dispatch (K g q w b p e n : ℕ) (h : field K (g+g) w b ≤ n)
    (V : Circuit (timeBits p+(e+n))) : Circuit (space K g q w b p e n) :=
  Unpack.shell (timeBits p+g*e) K (g+g) (q+1) w (b^2) ((g+g)*n)
    (Window.execute K (g+g) (q+1) w b (timeBits p+g*e) n h (bankRun (timeBits p) g e n V))

theorem dispatch_trace {F : Circuit m} {V : Circuit (timeBits p+(e+n))}
    (q : ℕ) (h : field K (g+g) w b ≤ n) (ht : Trace F V r) :
    Trace F (dispatch K g q w b p e n h V) (g*r) := by sorry

def overhead (K g q w b : ℕ) :=
  4*Unpack.used K (g+g) (q+1) w +
  4*(12*GroupFlat.scratch K (g+g) (q+1) w (b^2)+(GroupFlat.half K (g+g) w (b^2)+1))

theorem dispatch_length (p q e : ℕ) (h : field K (g+g) w b ≤ n)
    (V : Circuit (timeBits p+(e+n))) :
    (dispatch K g q w b p e n h V).length ≤ overhead K g q w b + g*V.length := by sorry

theorem dispatch_invoice (p q e : ℕ) (h : field K (g+g) w b ≤ n)
    (V : Circuit (timeBits p+(e+n))) (F : Circuit m) (hv : V.length ≤ o+r*F.length) :
    (dispatch K g q w b p e n h V).length ≤ overhead K g q w b + g*o + (g*r)*F.length := by sorry

variable {P B D Q : ℕ → ℕ}

theorem dispatch_print (hk : Fast D) (hg : Fast G) (hq : Fast Q) (hw : Fast W) (hb : Fast B)
    (hp : Fast P) (he : Fast E) (hn : Fast N) (h₁ : ∀ z, 1 ≤ G z)
    (h : ∀ z, field (D z) (G z+G z) (W z) (B z) ≤ N z)
    {V : ∀ z, Circuit (timeBits (P z)+(E z+N z))}
    (hv : Uniform parameters _ V) (hl : ∀ z, 0 < (V z).length) :
    let L := fun z => space (D z) (G z) (Q z) (W z) (B z) (P z) (E z) (N z)
    let A := fun z => dispatch (D z) (G z) (Q z) (W z) (B z) (P z) (E z) (N z) (h z) (V z)
    Fast L ∧ Uniform parameters L A ∧ Uniform parameters L (fun z => dagger (A z)) := by sorry

end Dense
end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Dense Mask
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Convert the runtime count of a sorted group to the two copies of
the active prefix mask. An overfull group has a zero active prefix. -/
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

namespace Dense
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorJoin (timeBits headBits title wide board embed SwapAction repeatGate tariff)
open GroupRows (field)
open SignalCopy (loc loc_fast)
open EffectiveLibraryBinary (nat_sub)
variable {s g e q b : ℕ} {G E N S M : ℕ → ℕ}

open SmallUniform
variable {u v j i a d : ℕ} {x : ℕ → Bool}

def digits (d K : ℕ) := d + SmallValid.bits (K+1)
def stride (d K : ℕ) := 1 + 7*digits d K
def checks (d K : ℕ) := stride d K * (K+1)
def rate (d K : ℕ) := 2 + (checks d K + 4*K)
def narrowed (K k : ℕ) := if k ≤ K then k else 0

def bus (z a d : ℕ) := joinAt d (fun i => a+i) (fixedWord z 0)

def compareAt (z a d K i : ℕ) :=
  compareRows (z+2+stride d K*i) (fixedWord z i) (bus z a d)

def flagAt (z d K i : ℕ) := z+2+stride d K*i + 7*digits d K

def selectAt (z d K i : ℕ) :=
  selectBody (z+2+checks d K+4*i) z (flagAt z d K i) (flagAt z d K K)

def maskTable (z a d K : ℕ) :=
  concatAt 2 firstPair
    (concatAt (checks d K) (tile (stride d K) (compareAt z a d K))
      (tile 4 (selectAt z d K)))

def value (z d K i : ℕ) := z+2+checks d K+4*i + 3

theorem flag_before (z d : ℕ) (hi : i ≤ K) : flagAt z d K i < z+2+checks d K := by sorry

theorem prefix_safe (h : a+d ≤ n) :
    Live n (rate d K) (maskTable n a d K) := by sorry

theorem prefix_before (z d K : ℕ) : Accepts (z+rate d K) K (value z d K) := by sorry

theorem count_digit (h : k < 2^d) : k < 2^digits d K := by sorry

theorem lane_digit (d : ℕ) (hi : i ≤ K) : i < 2^digits d K := by sorry

theorem bus_read (hk : k<2^d) (hz : FixedPair x n)
    (h : Encodes x d (fun i => a+i) k) (K : ℕ) : Encodes x (digits d K) (bus n a d) k := by sorry

theorem prefix_run (hk : k<2^d) (h : Encodes x d (fun i => a+i) k)
    (he : Runs n (rate d K) (maskTable n a d K) x) :
    FixedPair x n ∧ Reads x (value n d K) (ExteriorMask.mask K (narrowed K k)) := by sorry

end Dense
end FourierSchur.ExteriorDual

end
end
