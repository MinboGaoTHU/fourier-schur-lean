import Reference.AlphabetCircuits.ActiveKeysAmplitude
import Reference.PulseCircuits.RestrictRounding
import Reference.AlphabetCircuits.ActiveKeysJoint
import Reference.PulseCircuits.WireSides
import Reference.PulseCircuits.WireRows
import Reference.PulseGeneration.PathLabel

-- Pulse Slot Port Intro
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Restore the control wires of the occupied words, without changing the physical letter order. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

theorem restore (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Restrict.Fits p w K j D)
    (v : Restrict.Raw p w K j D) :
    Model.clean (dataWidth K p w) ((K+K)*1) (packet h hw hc v) =
      ∑ i, Masked.loaded K p w (wordPart i (wordsAt (Restrict.embed h hw hc v) i)) := by sorry

def point (t : Clocks A C z) (v : SourceSpace z j) : Family A C z j :=
  fun y => if y = t then v else 0

theorem collapse (t : Clocks A C z) (v : SourceSpace z j) :
    Real.sqrt (∑ y, ‖point (A:=A) (C:=C) (z:=z) t v y‖^2) = ‖v‖ := by sorry

theorem advances (dual : Bool) (t : Clocks A C z) (v : SourceSpace z j) :
    evolveAll A C dual z (point t v) =
      point t (Restrict.act dual (PulseSlot.Signed.duration (Retained.Timed.precision A C (Fan.Request.input z)) t) v) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Masks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sum the original-alphabet frame embeddings over all occupation patterns before attaching the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

abbrev base (z : ℕ) := dataWidth (Fan.Request.limit z) (groupBits z) (localBits z)
abbrev flags (z : ℕ) := (Fan.Request.limit z + Fan.Request.limit z)*1
abbrev panel (z : ℕ) := Masked.total (Fan.Request.limit z) (groupBits z) (localBits z)
abbrev span (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :=
  widthPlus A C a dual M z w + annotations A C z
abbrev matchesDim (z j : ℕ) :=
  Restrict.Fits (groupBits z) (localBits z) (Fan.Request.limit z) j (Fan.Request.dim z)

def surface (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) (t : Clocks A C z) :
    Space (panel z) →ₗᵢ[ℂ] Space (widthPlus A C a dual M z w) :=
  (ReachPad (ActiveKeys.extra A C a dual M z w)).comp
    ((ReachPad (ActiveKeys.blank_room A C a dual M z)).comp
      (slot (flat (panel z) (ActiveKeys.spectator A C a dual M z))
        (join (zeros (M z)) (clockReady A C a dual (Fan.Request.input z) t))))

theorem masks (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) (t : Clocks A C z)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (hc : matchesDim z j) (x : Family A C z j) :
    (∑ i : Branches z, branchInput A C a dual M z w hj hw x (t,i)) =
    surface A C a dual M z w t (Model.clean (base z) (flags z) (packet hj hw hc (x t))) := by sorry

theorem isolate (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) (t : Clocks A C z)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (hc : matchesDim z j) (v : SourceSpace z j) :
    ActiveKeys.bundle A C a dual M z w hj hw (point t v) =
    Model.clean _ (annotations A C z)
      (surface A C a dual M z w t (Model.clean (base z) (flags z) (packet hj hw hc v))) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Lift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Insert a printed digital clock directly into its idle wires. The auxiliary register for the coherent mask labels stays empty. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua.Print (clockSpectator clockSpectator_action clockSpectator_length)
open Retained (Timed.clock)

theorem fitClock (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :
    panel z + ActiveKeys.spectator A C a dual M z ≤ span A C a dual M z w := by sorry

theorem fitPanel (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :
    panel z ≤ span A C a dual M z w := by sorry

theorem fitBase (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :
    base z ≤ span A C a dual M z w := by sorry

def load (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (V : Circuit (Retained.Timed.clock A C (Fan.Request.input z))) :
    Circuit (span A C a dual M z w) :=
  Vacua.fill (panel z) (fitClock A C a dual M z w) (clockSpectator A C a dual M z V)

theorem load_length (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (V : Circuit (Retained.Timed.clock A C (Fan.Request.input z))) :
    (load A C a dual M z w V).length = V.length := by sorry

theorem padded {l m n N b : ℕ} (h : m ≤ n) (g : n ≤ N)
    (lead : Space l →ₗᵢ[ℂ] Space m) (v : Space l) (u : m ≤ N+b) :
    ReachPad u (lead v) =
      Model.clean N b (((ReachPad g).comp ((ReachPad h).comp lead)) v) := by sorry

theorem rise (a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    {t : Clocks A C z} {V : Circuit (Retained.Timed.clock A C (Fan.Request.input z))}
    (hv : run V (ket (zeros _)) = ket t) (v : Space (panel z)) :
    run (load A C a dual M z w V) (ReachPad (fitPanel A C a dual M z w) v) =
      Model.clean _ (annotations A C z) (surface A C a dual M z w t v) := by sorry

theorem attach (a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    {t : Clocks A C z} {V : Circuit (Retained.Timed.clock A C (Fan.Request.input z))}
    (hv : run V (ket (zeros _)) = ket t)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (hc : matchesDim z j) (v : SourceSpace z j) :
    run (load A C a dual M z w V)
      (ReachPad (fitBase A C a dual M z w) (packet hj hw hc v)) =
    ActiveKeys.bundle A C a dual M z w hj hw (point t v) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Defect
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uncompute the time bits after a signed digit on the entire occupied-word space. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open PulseCompact (defect)
open Retained (Timed.precision)
open PulseSlot.Signed (duration)

theorem pair_norm {m n : ℕ} (h : m ≤ n) (V U : Circuit n) (x y : Space m)
    (i o : Space n) (hi : run V (ReachPad h x) = i) (ho : run V (ReachPad h y) = o) :
    ‖defect (Interlock.close V U) h x y‖ = ‖run U i - o‖ ∧
    ‖defect (dagger (Interlock.close V U)) h y x‖ = ‖run (dagger U) o - i‖ := by sorry

theorem row_norm (a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    {t : Clocks A C z} {V : Circuit (Retained.Timed.clock A C (Fan.Request.input z))}
    (hv : run V (ket (zeros _)) = ket t)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (hc : matchesDim z j) (v : SourceSpace z j) (U : Circuit (span A C a dual M z w)) :
    let F := Interlock.close (load A C a dual M z w V) U
    let x := packet hj hw hc v
    let y := packet hj hw hc
      (Restrict.act dual (PulseSlot.Signed.duration (Retained.Timed.precision A C (Fan.Request.input z)) t) v)
    let h := fitBase A C a dual M z w
    let L := ActiveKeys.bundle A C a dual M z w hj hw
    let r := point t v
    let s := evolveAll A C dual z r
    ‖defect F h x y‖ = ‖run U (L r) - L s‖ ∧
    ‖defect (dagger F) h y x‖ = ‖run (dagger U) (L s) - L r‖ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Generator
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One binary generator for every retained-time row, including preparation and erasure. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open SmallUniform (indexed uniform_reindex)
open Query.Wire (timeLoad timeWord)
open Retained (weight weight_bound)
open EffectiveLibraryBits EffectiveLibraryTime
variable {W B : ℕ → ℕ}
variable {U : ∀ z, Circuit (span A C a dual M z (W z))}

abbrev precision (A C : ℝ) (z : ℕ) :=
  Retained.Timed.precision A C (Fan.Request.input z)

theorem panel_fast : Fast panel := by sorry

theorem span_fast (A C a : ℝ) (dual : Bool) (hm : Fast M) (hw : Fast W) :
    Fast (fun z => span A C a dual M z (W z)) := by sorry

def write (A C a : ℝ) (dual : Bool) (M W B : ℕ → ℕ) (z i : ℕ) :=
  load A C a dual M z (W z) (timeLoad (precision A C z) (B z) i)

theorem write_uniform (A C a : ℝ) (dual : Bool) (hm : Fast M) (hw : Fast W) (hb : Fast B) :
    Uniform parameters _ (indexed (write A C a dual M W B)) := by sorry

def row (A C a : ℝ) (dual : Bool) (M W B : ℕ → ℕ)
    (U : ∀ z, Circuit (span A C a dual M z (W z))) (z i : ℕ) :=
  Interlock.close (write A C a dual M W B z i) (U z)

theorem row_uniform (hm : Fast M) (hw : Fast W) (hb : Fast B) (hu : Uniform parameters _ U) :
    let R := row A C a dual M W B U
    Uniform parameters _ (indexed R) ∧
      Uniform parameters _ (indexed (fun z i => dagger (R z i))) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Transport
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Relative error on a physical raw word for each binary weight, with the reverse gate list acting on the same evolved state. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open SmallUniform (indexed uniform_reindex)
open Query.Wire (timeLoad timeWord)
open Retained (weight weight_bound)
open EffectiveLibraryBits EffectiveLibraryTime
variable {W B : ℕ → ℕ}
variable {U : ∀ z, Circuit (span A C a dual M z (W z))}

open PulseCompact (defect)

theorem support (t : Clocks A C z) (v : SourceSpace z j)
    (h : |Signed.duration (precision A C z) t| ≤ 1) :
    ∀ y, point (A:=A) (C:=C) (z:=z) t v y ≠ 0 → |Signed.duration (precision A C z) y| ≤ 1 := by sorry

theorem translate (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (hc : matchesDim z j) (hb : B z ≤ precision A C z) (i : Fin (B z+2)) (v : SourceSpace z j)
    (δ : ℝ)
    (hg : ∀ x : Family A C z j,
      (∀ y, x y ≠ 0 → |Signed.duration (precision A C z) y| ≤ 1) →
      let L := ActiveKeys.bundle A C a dual M z (W z) hj hw
      let y := evolveAll A C dual z x
      let ε := Real.sqrt (∑ t, ‖x t‖^2) * δ
      ‖run (U z) (L x) - L y‖ ≤ ε ∧ ‖run (dagger (U z)) (L y) - L x‖ ≤ ε) :
    let F := row A C a dual M W B U z i.val
    let x := packet hj hw hc v
    let y := packet hj hw hc (Restrict.act dual (weight (B z) i) v)
    let h := fitBase A C a dual M z (W z)
    ‖defect F h x y‖ ≤ ‖v‖*δ ∧ ‖defect (dagger F) h y x‖ ≤ ‖v‖*δ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Realize the two polarities on the original compact data wires, including the clean-up of every digit. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open SmallUniform (indexed uniform_reindex)
open Query.Wire (timeLoad timeWord)
open Retained (weight weight_bound)
open EffectiveLibraryBits EffectiveLibraryTime
variable {W B : ℕ → ℕ}
variable {U : ∀ z, Circuit (span A C a dual M z (W z))}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

def physical (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (T : ℕ → ℕ) (Z : ∀ c, Circuit (2*c+T c))
    (Q : Tape.Loader A (precisionFactor a) a dual) (J B : ℕ → ℕ) :=
  row A (precisionFactor a) a dual (memory a) (Vacua.Print.extra A a T) B
    (ActiveKeys.machine A (precisionFactor a) a dual ha₀ T Z Q J)

abbrev fits (A a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) :=
  fitBase A (precisionFactor a) a dual (memory a) z (Vacua.Print.extra A a T z)

theorem legal (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Fan.Request.level z)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hj : j ≤ Fan.Request.dim z) : matchesDim z j := by sorry

theorem physical_uniform (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader A (precisionFactor a) a dual)
    (ht : Fast T) (hz : Uniform parameters _ Z)
    (hq : Uniform GridPrinter.Request.parameters _ Q) (hj : Fast J) (hb : Fast B) :
    let V := physical A a dual ha₀ T Z Q J B
    Fast (ActiveKeys.machineWidth A (precisionFactor a) a dual T) ∧
      Uniform parameters _ (indexed V) ∧
      Uniform parameters _ (indexed (fun z i => dagger (V z i))) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Wire Reframe
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Transport a concrete budget and defect statement to the exact width of an indexed row. Every change of index is an equality and the underlying list is unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open GridPrinter.Request (key parse_key Input)
open OriginalAlphabet.PulseAddress.Bank
open Hot.Actual (pair_nat)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
variable {u : ℝ} {dual : Bool} {z : ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level Fan.Request.limit

open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate relocate_uniform)
open Restrict (Fits Raw act)
open Retained (weight)
open Rack (groupBits localBits)
attribute [local irreducible] Rack.groupBits Rack.localBits Fan.Request.exponent

theorem reframe {K₀ p₀ w₀ D₀ j₀ b₀ t : ℕ}
    (ek : K₀ = K) (ep : p₀ = p) (ew : w₀ = w) (eD : D₀ = D) (ej : j₀ = j) (eb : b₀ = b)
    (e : dataWidth K p w + t = N)
    (hj : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (h : dataWidth K₀ p₀ w₀ ≤ N)
    (hj₀ : j₀ ≤ 2^p₀*2^w₀) (hw₀ : D₀ ≤ 2^p₀*2^w₀) (hc₀ : Fits p₀ w₀ K₀ j₀ D₀)
    (V : ℕ → Circuit N)
    (hp : ∀ i : Fin (b₀+2), Visit.budget Z d (V i.val) q B)
    (hv : ∀ (i : Fin (b₀+2)) (v : Restrict.Raw p₀ w₀ K₀ j₀ D₀),
      ‖defect (V i.val) h (packet hj₀ hw₀ hc₀ v)
        (packet hj₀ hw₀ hc₀ (act dual (weight b₀ i) v))‖ ≤ ‖v‖*δ) :
    valid (u:=t) (b:=b) Z d q B hj hw hc dual δ (fun i => relocate e.symm (V i.val)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Machine Params
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single level threshold controls both the retained query driver and the embedded signed clock. Geometry is independent of occupied lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open GridPrinter.Request (key parse_key Input)
open OriginalAlphabet.PulseAddress.Bank
open Hot.Actual (pair_nat)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
variable {u : ℝ} {dual : Bool} {z : ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level Fan.Request.limit

open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate relocate_uniform)
open PulseGrid
open OriginalAlphabet.PulseAddress
open Visit.Printer
open WithBank (aim_le)
open HaarFinalParam (power)
variable {R₀ : Polynomial ℕ} {V₀ : ∀ c, Circuit (2*c+T c)}

def fanThreshold (A : ℝ) (r : ℕ) (u : ℝ) :=
  max (allSizes (budget A r) 1) (Vacua.threshold (fanAccuracy A r) u)

theorem fanAccuracy_pos (hA : 0 ≤ A) (r : ℕ) :
    0 < fanAccuracy A r := by sorry

theorem fan_lower (hl : fanThreshold A r u ≤ height z) :
    240 ≤ height z := by sorry

theorem fan_clock (hl : fanThreshold A r u ≤ height z) :
    fanBits A r u z + 3 ≤ (height z)^2 := by sorry

theorem fanData_bounds (z : ℕ) :
    (Fan.Request.input (fan z)).1 ≤ Fan.Request.limit (fan z) ∧
    (Fan.Request.input (fan z)).2.1 ≤ Fan.Request.limit (fan z) := by sorry

theorem fan_params (hl : fanThreshold A r u ≤ height z)
    (hd : 1 ≤ ambient z) (hD : (ambient z:ℝ) ≤ Real.exp (u*height z))
    (hk : 2^field z.unpair.1 ≤ sites z) :
    240 ≤ (Fan.Request.input (fan z)).2.2.1 ∧
    Vacua.threshold (fanAccuracy A r) u ≤ Fan.Request.level (fan z) ∧
    (Fan.Request.dim (fan z):ℝ) ≤ Real.exp (u*Fan.Request.level (fan z)) ∧
    1 ≤ Fan.Request.dim (fan z) ∧ 2^Fan.Request.exponent (fan z) ≤ Fan.Request.limit (fan z) ∧
    cutoff z ≤ Fan.Request.dim (fan z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Instantiate physical-order generation on exactly the two-polarity driver and any binary request, before the size threshold is checked. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

variable {lib : Library} {l : List ℕ} {ε H₀ : ℝ}
open OriginalAlphabet.Empty (Same)

variable {u : ℝ}
attribute [local irreducible] machineWork dataWidth live Query.spanSize

theorem machine_live (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (z : ℕ) :
    size (precision A r z) (sites z) (Nat.clog 2 (cutoff z)) ≤ machineSize A r u T z := by sorry

def orderedMachine (hA : 0 ≤ A) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (V : machineRows A r u T)
    (z : ℕ) : Circuit (machineSize A r u T z) :=
  nativeOrder (j:=cutoff z) (machine_live A r u T z) (machineCircuit hA r u T V z)

theorem orderedMachine_uniform (hA : 0 ≤ A) {V : machineRows A r u T} (ht : Fast T)
    (hv : ∀ dual, Generation.Uniform parameters _ (SmallUniform.indexed (V dual))) :
    Generation.Uniform parameters (machineSize A r u T) (orderedMachine hA r u T V) ∧
    Generation.Uniform parameters (machineSize A r u T)
      (fun z => dagger (orderedMachine hA r u T V z)) := by sorry

theorem orderedMachine_paid (hA : 0 ≤ A) {V : machineRows A r u T} {z : ℕ}
    (h : arrived (machineCircuit hA r u T V z) (precision A r z) (sites z) (ambient z) (cutoff z) ε)
    (hf : Billed lib (machineCircuit hA r u T V z) g l)
    (hr : Billed lib (dagger (machineCircuit hA r u T V z)) g l) (hc : closesUnderWires lib) :
    let G := orderedMachine hA r u T V z
    G.length = (machineCircuit hA r u T V z).length ∧ Billed lib G g l ∧
      Billed lib (dagger G) g l ∧ nativeWorks G (precision A r z) (sites z) (cutoff z) (ambient z) ε := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Port Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both directions of the stored digit act on the same physical packet, uniformly over masks and inactive letters. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open SmallUniform (indexed uniform_reindex)
open Query.Wire (timeLoad timeWord)
open Retained (weight weight_bound)
open EffectiveLibraryBits EffectiveLibraryTime
variable {W B : ℕ → ℕ}
variable {U : ∀ z, Circuit (span A C a dual M z (W z))}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

theorem physical_bound (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader A (precisionFactor a) a dual) (J B : ℕ → ℕ) (z : ℕ)
    (hQ : Tape.Runs A (precisionFactor a) a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c)))
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : Vacua.threshold A a ≤ Fan.Request.level z)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd₁ : 1 ≤ Fan.Request.dim z)
    (hdense : 2^Fan.Request.exponent z ≤ Fan.Request.limit z)
    (hj : J z ≤ Fan.Request.dim z)
    (hb : B z ≤ precision A (precisionFactor a) z)
    (hc : matchesDim z (J z)) (i : Fin (B z+2)) (v : SourceSpace z (J z)) :
    let F := physical A a dual ha₀ T Z Q J B z i.val
    let E := packet (hj.trans (has_room z)) (has_room z) hc
    let y := Restrict.act dual (weight (B z) i) v
    let ε := ‖v‖ * Real.exp (-A*Fan.Request.level z)
    ‖defect F (fits A a dual T z) (E v) (E y)‖ ≤ ε ∧
    ‖defect (dagger F) (fits A a dual T z) (E y) (E v)‖ ≤ ε := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Wire Machine Valid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Transport at the public fan key. Width annotations stay in the machine workspace. The dimension proof and sector reindexing use only the parameter identities. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open GridPrinter.Request (key parse_key Input)
open OriginalAlphabet.PulseAddress.Bank
open Hot.Actual (pair_nat)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
variable {u : ℝ} {dual : Bool} {z : ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level Fan.Request.limit

open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate relocate_uniform)
open Restrict (Fits Raw act)
open Retained (weight)
open Rack (groupBits localBits)
attribute [local irreducible] Rack.groupBits Rack.localBits Fan.Request.exponent

theorem machineRow_valid (V : machineRows A r u T) (z : ℕ) (dual : Bool)
    (ej : j = cutoff z) (eb : b = supplyBits A r z)
    (hj : j ≤ Fan.Request.dim (fan z))
    (hc₀ : Fits (groupBits (fan z)) (localBits (fan z)) (Fan.Request.limit (fan z)) j
      (Fan.Request.dim (fan z)))
    (hc : Fits (high z) (low z) (sites z) (cutoff z) (ambient z))
    (h : dataWidth (Fan.Request.limit (fan z)) (groupBits (fan z)) (localBits (fan z)) ≤
      machineWidth A r u T dual z)
    (hp : ∀ i : Fin (b+2), Visit.budget Z d (V dual (fan z) i.val) q B)
    (hv : ∀ (i : Fin (b+2)) (v : ActiveKeys.SourceSpace (fan z) j),
      let E := packet (hj.trans (Vacua.has_room _)) (Vacua.has_room _) hc₀
      ‖defect (V dual (fan z) i.val) h (E v) (E (act dual (weight b i) v))‖ ≤ ‖v‖*δ) :
    valid (u:=machineWork A r u T dual z) (b:=supplyBits A r z) Z d q B
      (cutoff_fits z) (ambient_fits z) hc dual δ (fun i => machineRow A r u T V dual z i.val) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Machine Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The complete two-way driver, including both copies of the live payload and both annotation areas, fits a constant multiple of the two underlying allocations. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open GridPrinter.Request (key parse_key Input)
open OriginalAlphabet.PulseAddress.Bank
open Hot.Actual (pair_nat)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
variable {u : ℝ} {dual : Bool} {z : ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level Fan.Request.limit

open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate relocate_uniform)
open PulseGrid
open OriginalAlphabet.PulseAddress
open Visit.Printer
open WithBank (aim_le)
open HaarFinalParam (power)
variable {R₀ : Polynomial ℕ} {V₀ : ∀ c, Circuit (2*c+T c)}

theorem machineSize_eq (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (z : ℕ) :
    machineSize A r u T z =
      1+4*(fanData z+(2*precision A r z+4)) +
        machineWidth A r u T true z + machineWidth A r u T false z := by sorry

theorem annotation_fit (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (dual : Bool) (z : ℕ) :
    fanData z + (2*fanBits A r u z+4) ≤ fanWidth A r u T dual z := by sorry

theorem machineSize_le (hA : 0 ≤ A) (hu : 0 ≤ u) (r : ℕ) (T : ℕ → ℕ) (z : ℕ) :
    machineSize A r u T z ≤ 7*fanWidth A r u T true z + 2*fanWidth A r u T false z := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Dictionary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! This certificate uses the generated list itself with one mathematical renaming of its external labels. The renaming adds no gates and does not alter their matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

variable {lib : Library} {l : List ℕ} {ε H₀ : ℝ}
open OriginalAlphabet.Empty (Same)

theorem native_width (b K j : ℕ) : nativeWidth b K j = wiresCount b K j := by sorry

def reindexLabels (h : nativeWidth b K j ≤ N) : Equiv.Perm (Fin N) :=
  PulseRoutePlace.padWires (dictionary b K j) (N-nativeWidth b K j) (Nat.add_sub_of_le h)
    ((congrArg (· + (N-nativeWidth b K j)) (native_width b K j).symm).trans
      (Nat.add_sub_of_le h))

theorem nativeWorks.pad {F : Circuit N} (h : nativeWorks F b K j D ε) :
    nativeWidth b K j ≤ N := by sorry

theorem nativeWorks.as_logical {F : Circuit N} (h : nativeWorks F b K j D ε) :
    implements (relabel (reindexLabels h.pad) F) b K j D ε := by sorry

theorem nativeWorks.compiles {F : Circuit N} (h : nativeWorks F b K j D ε)
    (hf : Billed lib F g l) (hc : closesUnderWires lib)
    (hw : N-wiresCount b K j ≤ B) (hg : g ≤ B)
    (hq : squares l ≤ B) (hl : ∀ t ∈ l, (t:ℝ) ≤ H₀) (he : ε ≤ δ) :
    Compiles lib (digitalStep b K j D) B H₀ δ := by sorry

theorem arrived.compiles_from_order {F : Circuit N} (h : arrived F b K D j ε)
    (hf : Billed lib F g l) (hr : Billed lib (dagger F) g l) (hc : closesUnderWires lib)
    (hw : N-wiresCount b K j ≤ B) (hg : g ≤ B)
    (hq : squares l ≤ B) (hl : ∀ t ∈ l, (t:ℝ) ≤ H₀) (he : ε ≤ δ) :
    Compiles lib (digitalStep b K j D) B H₀ δ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Port Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Two ordinary preparations per digit. Marked tensor calls are inherited exactly, including for an externally controlled use. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open SmallUniform (indexed uniform_reindex)
open Query.Wire (timeLoad timeWord)
open Retained (weight weight_bound)
open EffectiveLibraryBits EffectiveLibraryTime
variable {W B : ℕ → ℕ}
variable {U : ∀ z, Circuit (span A C a dual M z (W z))}

open DigitalPulse.Edge.Guard (Trace primitive)
open DigitalPulse.Edge.Echo (twin)
open DigitalPulse.Edge.Echo.Local (trigger)

theorem write_cost (A C a : ℝ) (dual : Bool) (M W B : ℕ → ℕ) (z i : ℕ) :
    (write A C a dual M W B z i).length ≤ span A C a dual M z (W z) := by sorry

theorem closed_trace {m n k : ℕ} {D : Circuit n} {V : Circuit m}
    (h : Trace D V k) (F : Circuit m) : Trace D (Interlock.close F V) k := by sorry

theorem closed_cost {m n k K L : ℕ} {D : Circuit n} {V : Circuit m}
    (X F : Polynomial ℕ) (hm : m ≤ K*X.eval L)
    (h : V.length ≤ K*F.eval L + k*D.length)
    (R : Circuit m) (hr : R.length ≤ m) :
    (Interlock.close R V).length ≤ K*(X+F+X).eval L + k*D.length := by sorry

theorem charged {n k K L : ℕ} {D : Circuit n} (X F : Polynomial ℕ)
    (hm : span A C a dual M z (W z) ≤ K*X.eval L)
    (ht : Trace (trigger D) (U z) k)
    (hf : (U z).length ≤ K*F.eval L+k*(trigger D).length) (B : ℕ → ℕ) (i : ℕ) :
    let V := row A C a dual M W B U z i
    let b := K*(X+F+X).eval L
    Visit.budget (trigger D) 0 V k b ∧
    Visit.budget (dagger (trigger D)) 0 (dagger V) k b ∧
    Visit.Paid (twin D) V k b := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Wire Machine Terminal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The annotated driver at a binary request. Both branches receive independent device and price data and yield a common reversible error estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open GridPrinter.Request (key parse_key Input)
open OriginalAlphabet.PulseAddress.Bank
open Hot.Actual (pair_nat)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
variable {u : ℝ} {dual : Bool} {z : ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level Fan.Request.limit

open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate relocate_uniform)
open Restrict (Fits Raw act)
open Retained (weight)
open Rack (groupBits localBits)
attribute [local irreducible] Rack.groupBits Rack.localBits Fan.Request.exponent
variable {o dep calls cost cols : Bool → ℕ} {device : ∀ i, Circuit (o i)}
variable {U : Bool → ℕ}

attribute [local irreducible] dataWidth spanSize live Query.combine encoded
attribute [local irreducible] machineWork fanAccuracy height sites high low
theorem machineTerminal (hA : 0 ≤ A)
    {V : machineRows A r u T} (hL : allSizes (budget A r) 1 ≤ height z)
    (hc : Restrict.Fits (high z) (low z) (sites z) (cutoff z) (ambient z))
    (hv : ∀ i, valid (u:=machineWork A r u T i z) (b:=supplyBits A r z)
      (device i) (dep i) (calls i) (cost i) (cutoff_fits z) (ambient_fits z) hc i
      (Real.exp (-(fanAccuracy A r)*height z)) (fun j => machineRow A r u T V i z j.val)) :
    let F := machineCircuit hA r u T V z
    sides device dep (sideCalls (precision A r z) calls)
      (sideFee (precision A r z) (fanData z) cost) F ∧
    arrived F (precision A r z) (sites z) (ambient z) (cutoff z)
      (Real.exp (-(budget A r)*height z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Machine Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The workspace bound only needs a polynomial for the auxiliary one-coordinate widths. The bound is independent of the choice of row gates. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open GridPrinter.Request (key parse_key Input)
open OriginalAlphabet.PulseAddress.Bank
open Hot.Actual (pair_nat)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
variable {u : ℝ} {dual : Bool} {z : ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level Fan.Request.limit

open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate relocate_uniform)
open PulseGrid
open OriginalAlphabet.PulseAddress
open Visit.Printer
open WithBank (aim_le)
open HaarFinalParam (power)
variable {R₀ : Polynomial ℕ} {V₀ : ∀ c, Circuit (2*c+T c)}

open Vacua.Print (topRule volumeRule spaceFee registerRule)
attribute [local irreducible] topRule Vacua.Print.overhead

theorem trimSum {a b c t : ℕ} (h : a+b+c ≤ t) : a ≤ t := by sorry

theorem fanWidth_le (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ u)
    (hl : fanThreshold A r u ≤ height z)
    (hd : 1 ≤ ambient z) (hD : (ambient z:ℝ) ≤ Real.exp (u * height z))
    (hK : (sites z:ℝ) ≤ Real.exp (u * height z))
    (hb : ∀ c, 2 ≤ c → T c ≤ R₀.eval c) (dual : Bool) :
    fanWidth A r u T dual z ≤ sites z * ((topRule (fanAccuracy A r) (Vacua.precisionFactor u) u dual +
      volumeRule * spaceFee (registerRule (fanAccuracy A r) u) +
      Vacua.Print.overhead (fanAccuracy A r) u R₀)).eval (height z) := by sorry

theorem stackJoin {a b c : ℕ} {U V : Polynomial ℕ}
    (h : c ≤ 7*a+2*b) (hp : a ≤ K * U.eval L) (hn : b ≤ K * V.eval L) :
    c ≤ K * (7*U+2*V).eval L := by sorry

theorem machineSize_bound (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ u)
    (hl : fanThreshold A r u ≤ height z)
    (hd : 1 ≤ ambient z) (hD : (ambient z:ℝ) ≤ Real.exp (u * height z))
    (hK : (sites z:ℝ) ≤ Real.exp (u * height z))
    (hb : ∀ c, 2 ≤ c → T c ≤ R₀.eval c) :
    machineSize A r u T z ≤ sites z * (7*(topRule (fanAccuracy A r) (Vacua.precisionFactor u) u true +
      volumeRule * spaceFee (registerRule (fanAccuracy A r) u) +
      Vacua.Print.overhead (fanAccuracy A r) u R₀) + 2*(topRule (fanAccuracy A r) (Vacua.precisionFactor u) u false +
      volumeRule * spaceFee (registerRule (fanAccuracy A r) u) +
      Vacua.Print.overhead (fanAccuracy A r) u R₀)).eval (height z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Port Rates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit ordinary-gate polynomial and width for a fully packed digit. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open DigitalPulse.Edge.Guard (Trace)
open DigitalPulse.Edge.Echo (twin)
open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations machine machineWidth)
open Vacua.Print (volumeRule gateFee registerRule)
open ClockLift.Device (gates)
variable {P : Polynomial ℕ}

theorem payment (A C a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader A C a dual) (J B : ℕ → ℕ) (z : ℕ)
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hk : (Fan.Request.input z).1 ≤ Fan.Request.limit z)
    (hl : (Fan.Request.input z).2.1 ≤ Fan.Request.limit z)
    (hR : RationalPair.library.constant ≤ Fan.Request.level z)
    (ht : 80*(a+1)+1 ≤ Fan.Request.level z)
    (hq : Tape.Runs A C a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    let K := Fan.Request.limit z
    let L := Fan.Request.level z
    let n := invocations A C a dual z
    let D := ClockLift.Device.gates A a z
    let Y := Vacua.Print.topRule A C a dual + volumeRule * Vacua.Print.spaceFee (registerRule A a) +
        Vacua.Print.overhead A a P
    let F := 12*Y + Series.tariff A C a dual*(2*ActiveKeys.parityRule + Y +
        (2:Polynomial ℕ)*Commands.polynomial A C a dual + volumeRule * gateFee (registerRule A a))
    let b := K * (2*Y+F+2*Y).eval L
    let V := row A C a dual (memory a) (Vacua.Print.extra A a T) B (machine A C a dual ha₀ T Z Q J) z
    machineWidth A C a dual T z ≤ K*((2:Polynomial ℕ)*Y).eval L ∧
      ∀ i, Visit.budget (trigger D) 0 (V i) n b ∧
        Visit.budget (dagger (trigger D)) 0 (dagger (V i)) n b ∧
        Visit.Paid (twin D) (V i) n b := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Wire Machine Receipt
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Ordinary lengths, squared block charges and exact gate transcripts for the generated driver. If both signs share a device, both lists use its original library. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

variable {o dep calls cost cols : Bool → ℕ} {device : ∀ i, Circuit (o i)}
variable {U : Bool → ℕ}

theorem same_sides {F : Circuit N}
    (h : sides (o:=fun _ => s) (fun _ => Z) (fun _ => d) calls cost F) :
    Visit.budget Z d F (calls true+calls false) (cost true+cost false) := by sorry

theorem same_bill {F : Circuit N}
    (h : sides (o:=fun _ => s) (fun _ => Z) (fun _ => d)
      (sideCalls b calls) (sideFee b n cost) F) (a : ℕ) :
    ∃ g ≤ sideFee b n cost true + sideFee b n cost false,
      Billed (Visit.parts Z a d) F g (List.replicate (encounters b calls) a) ∧
      Billed (Visit.parts Z a d) (dagger F) g (List.replicate (encounters b calls) a) := by sorry

theorem sides_length {F : Circuit N}
    (h : sides device dep calls cost F)
    (hp : ∀ i, 22^(dep i)*(device i).length ≤ (cols i)^2*R) :
    F.length ≤ cost true+cost false+(calls true*(cols true)^2+calls false*(cols false)^2)*R := by sorry

theorem fee_sum (b n : ℕ) (cost : Bool → ℕ) :
    sideFee b n cost true + sideFee b n cost false =
      2*(14*live b n+1)+(b+3)*(28*n+cost true+cost false) := by sorry

theorem square_sum (b : ℕ) (calls cols : Bool → ℕ) :
    squares (transcript (sideCalls b calls) cols) =
      (b+3)*(calls true*(cols true)^2+calls false*(cols false)^2) := by sorry

theorem sides_rate {F : Circuit N}
    (h : sides device dep (sideCalls b calls) (sideFee b n cost) F)
    (hp : ∀ i, 22^(dep i)*(device i).length ≤ (cols i)^2*R) :
    F.length ≤ 2*(14*live b n+1)+(b+3)*(28*n+cost true+cost false)+
      (b+3)*(calls true*(cols true)^2+calls false*(cols false)^2)*R := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Port Fan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Generate both signs of the full retained-time request by recovering the alphabet and precision from the binary input. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

abbrev Loaders (A : ℝ) (r : ℕ) (a : ℝ) :=
  ∀ dual, Tape.Loader (fanAccuracy A r) (precisionFactor a) a dual

def alphabet (z : ℕ) := (Fan.Request.input z).2.2.2.2
def fraction (A : ℝ) (r z : ℕ) :=
  timePrecision (Fan.Request.level z) (Query.Wire.budget A r) 1

theorem alphabet_fast : Fast alphabet := by sorry

theorem fraction_fast (A : ℝ) (r : ℕ) : Fast (fraction A r) := by sorry

theorem fan_fraction (A : ℝ) (r z : ℕ) : fraction A r (fan z) = supplyBits A r z := by sorry

theorem fraction_room (ha : 0 ≤ a) (A : ℝ) (r z : ℕ) :
    fraction A r (fan z) ≤ precision (fanAccuracy A r) (precisionFactor a) (fan z) := by sorry

def devices (A : ℝ) (r : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (T : ℕ → ℕ) (Z : ∀ c, Circuit (2*c+T c)) (Q : Loaders A r a) : machineRows A r a T :=
  fun dual => physical (fanAccuracy A r) a dual ha T Z (Q dual) alphabet (fraction A r)

theorem devices_uniform (A : ℝ) (r : ℕ) (a : ℝ) (ha : 0 ≤ a)
    {Q : Loaders A r a} (ht : Fast T) (hz : Uniform parameters _ Z)
    (hq : ∀ d, Uniform GridPrinter.Request.parameters _ (Q d)) (d : Bool) :
    Uniform parameters _ (indexed (devices A r a ha T Z Q d)) := by sorry

theorem printed (hA : 0 ≤ A) (ha : 0 ≤ a)
    {Q : Loaders A r a} (ht : Fast T) (hz : Uniform parameters _ Z)
    (hq : ∀ d, Uniform GridPrinter.Request.parameters _ (Q d)) :
    let V := machineCircuit hA r a T (devices A r a ha T Z Q)
    Fast (machineSize A r a T) ∧ Uniform parameters _ V ∧
    Uniform parameters _ (fun z => dagger (V z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Wire Machine Fee
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Polynomial gate fees for loading both polarities. The word and clock bounds are stated separately so the two sides may have different prices. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open GridPrinter.Request (key parse_key Input)
open OriginalAlphabet.PulseAddress.Bank
open Hot.Actual (pair_nat)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
variable {u : ℝ} {dual : Bool} {z : ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level Fan.Request.limit

open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate relocate_uniform)
open PulseGrid
open OriginalAlphabet.PulseAddress
open Visit.Printer
open WithBank (aim_le)
open HaarFinalParam (power)
variable {R₀ : Polynomial ℕ} {V₀ : ∀ c, Circuit (2*c+T c)}
variable {o dep calls cost cols : Bool → ℕ} {device : ∀ i, Circuit (o i)}
variable {U : Bool → ℕ}

open Polynomial (X eval_X eval_add eval_mul eval_pow eval_ofNat eval_one)
variable {P₀ P₁ : Bool → Polynomial ℕ}

def tableRule : Polynomial ℕ := 2*X^2
def payloadRule : Polynomial ℕ := 2*(X^2+2)
def halfRule (P₀ : Polynomial ℕ) : Polynomial ℕ :=
  14*(tableRule+payloadRule)+tableRule*(14*payloadRule+P₀)+1

theorem sideFee_limit (hk : 0 < K) (hb : 2*b+4 ≤ tableRule.eval L)
    (hn : n ≤ K*payloadRule.eval L) (P₀ : Bool → Polynomial ℕ) (i : Bool) :
    sideFee b n (fun i => K*(P₀ i).eval L) i ≤ K*(halfRule (P₀ i)).eval L := by sorry

theorem bothFees (hk : 0 < K) (hb : 2*b+4 ≤ tableRule.eval L)
    (hn : n ≤ K*payloadRule.eval L) (P₀ : Bool → Polynomial ℕ) :
    let cost := fun i => K*(P₀ i).eval L
    sideFee b n cost true + sideFee b n cost false ≤
      K*(halfRule (P₀ true) + halfRule (P₀ false)).eval L := by sorry

theorem encounter_bound (hb : 2*b+4 ≤ tableRule.eval L)
    (hc : ∀ i, calls i * t^2 ≤ K*(P₁ i).eval L) :
    encounters b calls * t^2 ≤ K*(tableRule*(P₁ true+P₁ false)).eval L := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Port Threshold
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One pair of clock loaders valid at every large enough request. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

def floorLevel (A : ℝ) (r : ℕ) (a : ℝ) :=
  max (Query.Wire.fanThreshold A r a) (machineThreshold (fanAccuracy A r) a)

theorem threshold_fan (hl : floorLevel A r a ≤ height z) :
    machineThreshold (fanAccuracy A r) a ≤ Fan.Request.level (fan z) := by sorry

theorem loaders (A : ℝ) (r : ℕ) (a : ℝ) :
    ∃ Q : Loaders A r a, (∀ d, Uniform GridPrinter.Request.parameters _ (Q d)) ∧
      ∀ z, floorLevel A r a ≤ height z → 1 ≤ ambient z → ∀ d,
      Tape.Runs (fanAccuracy A r) (precisionFactor a) a d (Fan.Request.input (fan z))
        (Q d (Fan.Request.input (fan z))) := by sorry

theorem alphabet_le (z : ℕ) : alphabet (fan z) ≤ Fan.Request.dim (fan z) := by sorry

theorem source_fits (ha : (power countPower:ℝ) ≤ a) (hl : floorLevel A r a ≤ height z)
    (hd : (ambient z:ℝ) ≤ Real.exp (a*height z)) :
    matchesDim (fan z) (alphabet (fan z)) := by sorry

theorem actual_fits (ha : (power countPower:ℝ) ≤ a) (hl : floorLevel A r a ≤ height z)
    (hd : (ambient z:ℝ) ≤ Real.exp (a*height z)) :
    Restrict.Fits (Query.Wire.high z) (Query.Wire.low z) (sites z) (cutoff z) (ambient z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Wire Machine Cells
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual tensor invocations on the public input. The square charge uses the local group size and the signed-time repetition count. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open GridPrinter.Request (key parse_key Input)
open OriginalAlphabet.PulseAddress.Bank
open Hot.Actual (pair_nat)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
variable {u : ℝ} {dual : Bool} {z : ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level Fan.Request.limit

open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate relocate_uniform)
open PulseGrid
open OriginalAlphabet.PulseAddress
open Visit.Printer
open WithBank (aim_le)
open HaarFinalParam (power)
variable {R₀ : Polynomial ℕ} {V₀ : ∀ c, Circuit (2*c+T c)}
variable {o dep calls cost cols : Bool → ℕ} {device : ∀ i, Circuit (o i)}
variable {U : Bool → ℕ}

open Polynomial (X eval_X eval_add eval_mul eval_pow eval_ofNat eval_one)
variable {P₀ P₁ : Bool → Polynomial ℕ}

theorem clock_limit (hA : 0 ≤ A) (hl : fanThreshold A r u ≤ height z) :
    2*precision A r z+4 ≤ tableRule.eval (height z) := by sorry

theorem payload_limit (ha : (power countPower:ℝ) ≤ u)
    (hl : 240 ≤ height z) (ht : 80*(u+1)+1 ≤ height z)
    (hD : (ambient z:ℝ) ≤ Real.exp (u * height z)) :
    fanData z ≤ sites z * payloadRule.eval (height z) := by sorry

def atFan (A : ℝ) (r : ℕ) (u : ℝ) (z : ℕ) (i : Bool) :=
  ActiveKeys.invocations (fanAccuracy A r) (Vacua.precisionFactor u) u i (fan z)

theorem fan_tensors (A : ℝ) (r : ℕ) (u : ℝ) (z : ℕ)
    (hl : 240 ≤ height z) (hd : 1 ≤ ambient z) (i : Bool) :
    atFan A r u z i * (2^low z)^2 ≤ sites z *
      (Series.totalPoly (fanAccuracy A r) (Vacua.precisionFactor u) u i).eval (height z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Port Marked
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The number of calls and the cost outside those calls are independent of the time digit. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}

def calls (A : ℝ) (r : ℕ) (a : ℝ) (z : ℕ) (d : Bool) :=
  invocations (fanAccuracy A r) (precisionFactor a) a d (fan z)
def target (A : ℝ) (r : ℕ) (a : ℝ) (z : ℕ) :=
  trigger (ClockLift.Device.gates (fanAccuracy A r) a (fan z))

open Vacua.Print (volumeRule gateFee registerRule)
theorem marked (A : ℝ) (r : ℕ) (a : ℝ) (ha₀ : 0 ≤ a) (hA : 0 ≤ A)
    (ha : (power countPower:ℝ) ≤ a) (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    ∃ R : Bool → Polynomial ℕ, ∀ {Q : Loaders A r a} (z : ℕ),
    floorLevel A r a ≤ height z → 1 ≤ ambient z →
    (ambient z:ℝ) ≤ Real.exp (a*height z) → (sites z:ℝ) ≤ Real.exp (a*height z) →
    ∀ d, Tape.Runs (fanAccuracy A r) (precisionFactor a) a d (Fan.Request.input (fan z))
      (Q d (Fan.Request.input (fan z))) → ∀ i,
    Visit.budget (target A r a z) 0 (devices A r a ha₀ T Z Q d (fan z) i)
      (calls A r a z d) (sites z * (R d).eval (height z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Valid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Specialize to the requested register permutation and the digit family used by the Hecke driver. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}

theorem physical_valid (hA : 0 ≤ A) (ha₀ : 0 ≤ a) (ha : (power countPower:ℝ) ≤ a)
    (hl : floorLevel A r a ≤ height z) (hd : 1 ≤ ambient z)
    (hD : (ambient z:ℝ) ≤ Real.exp (a*height z))
    (hk : 2^Physical.field z.unpair.1 ≤ sites z) (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c)))
    (d : Bool) (hq : Tape.Runs (fanAccuracy A r) (precisionFactor a) a d (Fan.Request.input (fan z))
      (Q d (Fan.Request.input (fan z))))
    {b : ℕ} (hp : ∀ i, Visit.budget (target A r a z) 0 (devices A r a ha₀ T Z Q d (fan z) i)
      (calls A r a z d) b) :
    valid (u:=machineWork A r a T d z) (b:=supplyBits A r z)
      (target A r a z) 0 (calls A r a z d) b
      (Query.Wire.cutoff_fits z) (Query.Wire.ambient_fits z) (actual_fits ha hl hD) d
      (Real.exp (-(fanAccuracy A r)*height z))
      (fun i => machineRow A r a T (devices A r a ha₀ T Z Q) d z i.val) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Combined
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Retained signed time and both mask polarities use the same physical device parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

def inUse (A : ℝ) (r : ℕ) (a : ℝ) (z : ℕ) :=
  sideCalls (Query.Wire.precision A r z) (calls A r a z)
def spent (A : ℝ) (r : ℕ) (z : ℕ) (R : Bool → Polynomial ℕ) :=
  sideFee (Query.Wire.precision A r z) (fanData z) (fun d => sites z*(R d).eval (height z))

theorem combined (hA : 0 ≤ A) (ha₀ : 0 ≤ a) (ha : (power countPower:ℝ) ≤ a)
    (hl : floorLevel A r a ≤ height z) (hd : 1 ≤ ambient z)
    (hD : (ambient z:ℝ) ≤ Real.exp (a*height z))
    (hk : 2^Physical.field z.unpair.1 ≤ sites z)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c)))
    (hq : ∀ d, Tape.Runs (fanAccuracy A r) (precisionFactor a) a d (Fan.Request.input (fan z))
      (Q d (Fan.Request.input (fan z))))
    {R : Bool → Polynomial ℕ}
    (hp : ∀ d i, Visit.budget (target A r a z) 0 (devices A r a ha₀ T Z Q d (fan z) i)
      (calls A r a z d) (sites z * (R d).eval (height z))) :
    let F := machineCircuit hA r a T (devices A r a ha₀ T Z Q) z
    Query.Wire.sides (fun _ => target A r a z) (fun _ => 0)
      (inUse A r a z) (spent A r z R) F ∧
    arrived F (Query.Wire.precision A r z) (sites z) (ambient z) (cutoff z)
      (Real.exp (-(Query.Wire.budget A r)*height z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Square
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Price every call at its full device dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

def sizeCall (z : ℕ) := ClockLift.Request.capacity (fan z)
def uses (A : ℝ) (r : ℕ) (a : ℝ) (z : ℕ) :=
  Query.encounters (Query.Wire.precision A r z) (calls A r a z)
theorem singles (hl : floorLevel A r a ≤ height z) (hd : 1 ≤ ambient z) (d : Bool) :
    calls A r a z d * (sizeCall z)^2 ≤ sites z * (Series.totalPoly (fanAccuracy A r) (precisionFactor a) a d * ActiveKeys.countRule countPower).eval (height z) := by sorry

theorem all_calls (hA : 0 ≤ A) (r : ℕ) (a : ℝ) :
    ∃ S : Polynomial ℕ, ∀ z, floorLevel A r a ≤ height z → 1 ≤ ambient z →
      uses A r a z * (sizeCall z)^2 ≤ sites z * S.eval (height z) := by sorry

theorem max_call (hk : 2^Physical.field z.unpair.1 ≤ sites z) :
    ambient z * sizeCall z ≤ sites z * (ActiveKeys.radiusRule countPower).eval (height z) := by sorry

theorem both_fees (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hl : floorLevel A r a ≤ height z)
    (hD : (ambient z:ℝ) ≤ Real.exp (a*height z)) (R : Bool → Polynomial ℕ) :
    spent A r z R true + spent A r z R false ≤
      sites z * (Query.Wire.halfRule (R true) + Query.Wire.halfRule (R false)).eval (height z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single polynomial for all physical registers, including the retained clock, both polarities and the coherent mask labels. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (topRule spaceFee volumeRule registerRule)

theorem width (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    ∃ X : Polynomial ℕ, ∀ z, floorLevel A r a ≤ height z → 1 ≤ ambient z →
      (ambient z:ℝ) ≤ Real.exp (a*height z) → (sites z:ℝ) ≤ Real.exp (a*height z) →
      machineSize A r a T z ≤ sites z * X.eval (height z) := by sorry

theorem billed (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hl : floorLevel A r a ≤ height z)
    (hD : (ambient z:ℝ) ≤ Real.exp (a*height z))
    (R : Bool → Polynomial ℕ) {n : ℕ} {F : Circuit n}
    (hs : Query.Wire.sides (fun _ => target A r a z) (fun _ => 0)
      (inUse A r a z) (spent A r z R) F) :
    let l := List.replicate (uses A r a z) (sizeCall z)
    let lib := Visit.parts (target A r a z) (sizeCall z) 0
    ∃ g ≤ sites z * (Query.Wire.halfRule (R true)+Query.Wire.halfRule (R false)).eval (height z),
      QueryPhysical.Billed lib F g l ∧ QueryPhysical.Billed lib (dagger F) g l := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Dense
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform signed collective requests with physical binary input, complete uncomputation and call transcript in the dense regime. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

theorem dense (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (ht : Fast T) (hu : Uniform parameters _ Z)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ∃ V : ∀ z, Circuit (machineSize A r a T z), ∃ X F S : Polynomial ℕ,
      Fast (machineSize A r a T) ∧ Uniform parameters _ V ∧
      Uniform parameters _ (fun z => dagger (V z)) ∧
      ∀ z, floorLevel A r a ≤ height z → 1 ≤ ambient z →
        (ambient z:ℝ) ≤ Real.exp (a*height z) → (sites z:ℝ) ≤ Real.exp (a*height z) →
        2^Physical.field z.unpair.1 ≤ sites z →
        let L := height z
        let K := sites z
        let b := sizeCall z
        let lib := Visit.parts (target A r a z) b 0
        let l := List.replicate (uses A r a z) b
        machineSize A r a T z ≤ K*X.eval L ∧
        ambient z * b ≤ K*(ActiveKeys.radiusRule countPower).eval L ∧
        QueryPhysical.squares l ≤ K*S.eval L ∧
        (∃ g ≤ K * F.eval L, QueryPhysical.Billed lib (V z) g l ∧
          QueryPhysical.Billed lib (dagger (V z)) g l) ∧
        arrived (V z) (Query.Wire.precision A r z) K (ambient z) (cutoff z)
          (Real.exp (-(Query.Wire.budget A r)*L)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual tensor device price at the precision of the binary request. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

theorem digits_le (A a : ℝ) (z : ℕ) :
    depth A a z ≤ (registerRule A a).eval (Fan.Request.level z) := by sorry

theorem target_bound (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hl : floorLevel A r a ≤ height z)
    (hD : (ambient z:ℝ) ≤ Real.exp (a*height z))
    (hK : (sites z:ℝ) ≤ Real.exp (a*height z)) :
    (target A r a z).length ≤
      30*(64000000000000*(sizeCall z)^5*((registerRule (fanAccuracy A r) a).eval (height z))^3) := by sorry

theorem short (hd : 1 ≤ ambient z) (hk : 2^Physical.field z.unpair.1 ≤ sites z)
    (h : sites z ≤ ambient z * u) :
    sizeCall z ≤ u * (ActiveKeys.radiusRule countPower).eval (height z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A uniform library price for every request satisfying K ≤ D·u. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

theorem factor_price {s b d n m : ℕ} (ht : s ≤ 30*(64000000000000*b^5*d^3))
    (hb : b ≤ u*n) (hd : d ≤ m) :
    s ≤ b^2 * (u^3 * (30*(64000000000000*n^3*m^3))) := by sorry

theorem factor_bill {s b L : ℕ} (R M : Polynomial ℕ) (G : Circuit s)
    (hG : G.length ≤ 30*(64000000000000*b^5*(M.eval L)^3))
    (hb : b ≤ u * R.eval L) :
    Priced (Visit.parts G b 0) (u^3 * (30*(64000000000000*R^3*M^3)).eval L) := by sorry

theorem uniform_price (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    ∃ R : Polynomial ℕ, ∀ z, floorLevel A r a ≤ height z → 1 ≤ ambient z →
      (ambient z:ℝ) ≤ Real.exp (a*height z) → (sites z:ℝ) ≤ Real.exp (a*height z) →
      2^Physical.field z.unpair.1 ≤ sites z → ∀ u, sites z ≤ ambient z * u →
      Priced (Visit.parts (target A r a z) (sizeCall z) 0) (u^3 * R.eval (height z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Total
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Total gate and workspace cost, including every occurrence of the installed device and its inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

open QueryPhysical (Library squares)

theorem price_sum {n k g L : ℕ} {lib : Library} {V : Circuit n} {l : List ℕ}
    (X F S R : Polynomial ℕ) (hu : 1 ≤ u)
    (hx : n ≤ k*X.eval L) (hg : g ≤ k*F.eval L) (hs : squares l ≤ k*S.eval L)
    (hr : Priced lib (u^3 * R.eval L)) (hv : Billed lib V g l) :
    n + V.length + (dagger V).length ≤ k * (u^3 * (X+2*(F+S*R)).eval L) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Finished
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One circuit generator for all dense binary requests, with the compiled gate count in both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

theorem installed (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (ht : Fast T) (hu : Uniform parameters _ Z)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ∃ V : ∀ z, Circuit (machineSize A r a T z), ∃ F R : Polynomial ℕ,
      Fast (machineSize A r a T) ∧ Uniform parameters _ V ∧
      Uniform parameters _ (fun z => dagger (V z)) ∧
      ∀ z, floorLevel A r a ≤ height z → 1 ≤ ambient z →
        (ambient z:ℝ) ≤ Real.exp (a*height z) → (sites z:ℝ) ≤ Real.exp (a*height z) →
        2^Physical.field z.unpair.1 ≤ sites z →
        let L := height z
        let K := sites z
        let lib := Visit.parts (target A r a z) (sizeCall z) 0
        arrived (V z) (Query.Wire.precision A r z) K (ambient z) (cutoff z)
          (Real.exp (-(Query.Wire.budget A r)*L)) ∧
        ∀ u : ℕ, 1 ≤ u → K ≤ ambient z * u →
          Priced lib (u^3 * R.eval L) ∧
          machineSize A r a T z + (V z).length + (dagger (V z)).length ≤
            K * (u^3 * F.eval L) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Common polynomial in the three budgets and the largest-call condition in (7.1). -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

open QueryPhysical (squares)

theorem radius {K D b R G : ℕ} (hD : 1 ≤ D) (hb : D*b ≤ K*R) (hr : R ≤ G) :
    (b:ℝ) ≤ max 1 ((K:ℝ)/D)*G := by sorry

theorem enough {n g K L : ℕ} {l : List ℕ} (X F S R : Polynomial ℕ)
    (hx : n ≤ K*X.eval L) (hf : g ≤ K*F.eval L) (hs : squares l ≤ K*S.eval L) :
    let G := (X+F+S+R).eval L
    n ≤ K*G ∧ g ≤ K*G ∧ squares l ≤ K*G ∧ R.eval L ≤ G := by sorry

theorem letters (hd : 1 ≤ ambient z) (hk : 2^Physical.field z.unpair.1 ≤ sites z)
    {G : ℕ} (h : (ActiveKeys.radiusRule countPower).eval (height z) ≤ G)
    (q : ℕ) :
    ∀ b ∈ List.replicate q (sizeCall z), (b:ℝ) ≤ max 1 ((sites z:ℝ)/ambient z)*G := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Menu
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One library for every admissible dense size and alphabet on a fixed request level. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

open QueryPhysical (Library squares)
variable {D L M₀ : ℕ}

def active (A : ℝ) (r : ℕ) (a : ℝ) (M₀ D L z : ℕ) : Prop :=
  height z = L ∧ ambient z = D ∧ sites z ≤ M₀ ∧ floorLevel A r a ≤ L ∧ 1 ≤ D ∧
  (D:ℝ) ≤ Real.exp (a*L) ∧ (M₀:ℝ) ≤ Real.exp (a*L) ∧
  2^Physical.field z.unpair.1 ≤ sites z

theorem inputs (h : active A r a M₀ D L z) :
    floorLevel A r a ≤ height z ∧ 1 ≤ ambient z ∧
    (ambient z:ℝ) ≤ Real.exp (a*height z) ∧ (sites z:ℝ) ≤ Real.exp (a*height z) ∧
    2^Physical.field z.unpair.1 ≤ sites z := by sorry

def menu (A : ℝ) (r : ℕ) (a : ℝ) (M₀ D L : ℕ) : Library :=
  fun n b U => ∃ z, active A r a M₀ D L z ∧ Visit.parts (target A r a z) (sizeCall z) 0 n b U

theorem transfer {n g : ℕ} {V : Circuit n} {l : List ℕ}
    (h : active A r a M₀ D L z)
    (hb : Billed (Visit.parts (target A r a z) (sizeCall z) 0) V g l) :
    Billed (menu A r a M₀ D L) V g l := by sorry

theorem price_menu (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    ∃ R : Polynomial ℕ, ∀ M₀ D L u, M₀ ≤ D*u →
      Priced (menu A r a M₀ D L) (u^3 * R.eval L) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Key
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Specialization of the binary physical input to all dense Hecke query sizes. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

open QueryPhysical (Library squares)
open GridPrinter.Request (key)
open QueryPulseThreshold (callBits)
variable {D L M₀ : ℕ}

def request (L K D j : ℕ) := Nat.pair (key (0,0,K,D,L-1)) j

attribute [local irreducible] HaarFinalParam.bits Physical.field

theorem encode (h₁ : 1 ≤ L) (hd : 1 ≤ D) (hk : 0 < K)
    (hk₀ : K ≤ M₀) (hj : j ≤ D)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hM : (M₀:ℝ) ≤ Real.exp (a*L))
    (hs : 2^HaarFinalParam.bits L countPower D ≤ K) (ht : floorLevel A r a ≤ L) :
    active A r a M₀ D L (request L K D j) := by sorry

theorem raw_width {z : ℕ} (h : active A r a M₀ D L z) :
    Query.Wire.precision A r z = callBits L (A+4+6) 1 r := by sorry

theorem decode {z N : ℕ} {V : Circuit N} (h : active A r a M₀ D L z)
    (e : arrived V (Query.Wire.precision A r z) (sites z) (ambient z) (cutoff z)
      (Real.exp (-(Query.Wire.budget A r)*height z))) :
    arrived V (callBits L (A+4+6) 1 r) (sites z) D (cutoff z)
      (Real.exp (-(Query.Wire.budget A r)*L)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Section
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Pass from the physical compact-order gate list to the digitalStep specification used by the Hecke basis change. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

open QueryPhysical (Library squares)
open GridPrinter.Request (key)
open QueryPulseThreshold (callBits)
variable {D L M₀ : ℕ}
open QueryPhysical (Compiles digitalStep)
variable {δ : ℝ}

theorem enroll {N B : ℕ} {H : ℝ} {spec : Space N → Space N → Prop}
    (h : active A r a M₀ D L z)
    (hc : Compiles (Visit.parts (target A r a z) (sizeCall z) 0) spec B H δ) :
    Compiles (menu A r a M₀ D L) spec B H δ := by sorry

theorem section_step {N g : ℕ} {U : Circuit N} (X F S : Polynomial ℕ)
    (h : active A r a M₀ D L z)
    (hx : N ≤ sites z * X.eval (height z)) (hg : g ≤ sites z * F.eval (height z))
    (hs : squares (List.replicate (uses A r a z) (sizeCall z)) ≤ sites z * S.eval (height z))
    (hf : Billed (Visit.parts (target A r a z) (sizeCall z) 0) U g
      (List.replicate (uses A r a z) (sizeCall z)))
    (hi : Billed (Visit.parts (target A r a z) (sizeCall z) 0) (dagger U) g
      (List.replicate (uses A r a z) (sizeCall z)))
    (he : arrived U (Query.Wire.precision A r z) (sites z) (ambient z) (cutoff z)
      (Real.exp (-(Query.Wire.budget A r)*height z))) :
    let G := (X+F+S+ActiveKeys.radiusRule countPower).eval L
    Compiles (menu A r a M₀ D L) (digitalStep (callBits L (A+4+6) 1 r) (sites z) (cutoff z) D)
      (sites z*G) (max 1 ((sites z:ℝ)/D)*G) (Real.exp (-(Query.Wire.budget A r)*L)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Slots
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One generated list per binary key and a common installed library for all dense keys at a level. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

open QueryPhysical (Library squares)
open GridPrinter.Request (key)
open QueryPulseThreshold (callBits)
variable {D L M₀ : ℕ}
open QueryPhysical (Compiles digitalStep)
attribute [local irreducible] HaarFinalParam.bits Physical.field

theorem slots (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (ht : Fast T) (hu : Uniform parameters _ Z)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ∃ V : ∀ z, Circuit (machineSize A r a T z), ∃ G R : Polynomial ℕ,
      Fast (machineSize A r a T) ∧ Uniform parameters _ V ∧
      Uniform parameters _ (fun z => dagger (V z)) ∧
      ∀ M₀ D L : ℕ, floorLevel A r a ≤ L → 1 ≤ D →
        (D:ℝ) ≤ Real.exp (a*L) → (M₀:ℝ) ≤ Real.exp (a*L) →
        let lib := menu A r a M₀ D L
        let b := callBits L (A+4+6) 1 r
        let ε := Real.exp (-(Query.Wire.budget A r)*L)
        (∀ u : ℕ, M₀ ≤ D*u → Priced lib (u^3*R.eval L)) ∧
        ∀ K j : ℕ, 0 < K → K ≤ M₀ → j ≤ D → 2^HaarFinalParam.bits L countPower D ≤ K →
        arrived (V (request L K D j)) b K D j ε ∧
        Compiles lib (digitalStep b K j D) (K*G.eval L) (max 1 ((K:ℝ)/D)*G.eval L) ε := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Ordered
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Generate the native header layout on the very same machine used to prove the digital step. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

open QueryPhysical (Library squares)
open GridPrinter.Request (key)
open QueryPulseThreshold (callBits)
variable {D L M₀ : ℕ}
open QueryPhysical (Compiles digitalStep)
open Query.Wire (nativeOrder nativeWorks generated_order machine_live parts_close closesUnderWires)
attribute [local irreducible] HaarFinalParam.bits Physical.field machineSize

theorem menu_closed (A : ℝ) (r : ℕ) (a : ℝ) (M₀ D L : ℕ) :
    closesUnderWires (menu A r a M₀ D L) := by sorry

theorem ordered (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (ht : Fast T) (hu : Uniform parameters _ Z)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ∃ V : ∀ z, Circuit (machineSize A r a T z), ∃ X F S : Polynomial ℕ,
      Fast (machineSize A r a T) ∧ Uniform parameters _ V ∧
      Uniform parameters _ (fun z => dagger (V z)) ∧
      ∀ z, floorLevel A r a ≤ height z → 1 ≤ ambient z →
        (ambient z:ℝ) ≤ Real.exp (a*height z) → (sites z:ℝ) ≤ Real.exp (a*height z) →
        2^Physical.field z.unpair.1 ≤ sites z →
        let L := height z
        let K := sites z
        let b := sizeCall z
        let lib := Visit.parts (target A r a z) b 0
        let l := List.replicate (uses A r a z) b
        machineSize A r a T z ≤ K*X.eval L ∧
        ambient z * b ≤ K*(ActiveKeys.radiusRule countPower).eval L ∧
        QueryPhysical.squares l ≤ K*S.eval L ∧
        (∃ g ≤ K * F.eval L, Billed lib (V z) g l ∧
          Billed lib (dagger (V z)) g l) ∧
        nativeWorks (V z) (Query.Wire.precision A r z) K (cutoff z) (ambient z)
          (Real.exp (-(Query.Wire.budget A r)*L)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Transcript
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! For each native binary request, expose the ordinary gates, both chronological bills, the actual
external relation and its interpretation in the logical labels of Section 6. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

open QueryPhysical (Library squares)
open GridPrinter.Request (key)
open QueryPulseThreshold (callBits)
variable {D L M₀ : ℕ}
open QueryPhysical (Compiles digitalStep)
open Query.Wire (nativeOrder nativeWorks generated_order machine_live parts_close closesUnderWires)
attribute [local irreducible] HaarFinalParam.bits Physical.field machineSize

def recorded (lib : Library) {n : ℕ} (V : Circuit n) (b K j D G : ℕ) (ε : ℝ) (l : List ℕ) : Prop :=
  nativeWorks V b K j D ε ∧ n ≤ K*G ∧
  (∃ g ≤ K*G, Billed lib V g l ∧ Billed lib (dagger V) g l) ∧
  squares l ≤ K*G ∧ ∀ t ∈ l, (t:ℝ) ≤ max 1 ((K:ℝ)/D)*G

theorem recorded.compiles {n b G : ℕ} {lib : Library} {V : Circuit n} {ε : ℝ} {l : List ℕ}
    (h : recorded lib V b K j D G ε l) (hc : closesUnderWires lib) :
    Compiles lib (digitalStep b K j D) (K*G) (max 1 ((K:ℝ)/D)*G) ε := by sorry

theorem recorded.total {n b : ℕ} {lib : Library} {V : Circuit n} {ε : ℝ} {l : List ℕ}
    {G R : Polynomial ℕ} (h : recorded lib V b K j D (G.eval L) ε l)
    (hu : 1 ≤ u) (hp : Priced lib (u^3 * R.eval L)) :
    n + V.length + (dagger V).length ≤ K * (u^3 * (G+2*(G+G*R)).eval L) := by sorry

theorem record_step {n g : ℕ} {V : Circuit n} (X F S : Polynomial ℕ)
    (h : active A r a M₀ D L z)
    (hx : n ≤ sites z*X.eval (height z))
    (hg : g ≤ sites z*F.eval (height z))
    (hs : squares (List.replicate (uses A r a z) (sizeCall z)) ≤ sites z*S.eval (height z))
    (hf : Billed (Visit.parts (target A r a z) (sizeCall z) 0) V g
      (List.replicate (uses A r a z) (sizeCall z)))
    (hi : Billed (Visit.parts (target A r a z) (sizeCall z) 0) (dagger V) g
      (List.replicate (uses A r a z) (sizeCall z)))
    (he : nativeWorks V (Query.Wire.precision A r z) (sites z) (cutoff z) (ambient z)
      (Real.exp (-(Query.Wire.budget A r)*height z))) :
    recorded (menu A r a M₀ D L) V (callBits L (A+4+6) 1 r) (sites z) (cutoff z) D
      ((X+F+S+ActiveKeys.radiusRule countPower).eval L)
      (Real.exp (-(Query.Wire.budget A r)*L)) (List.replicate (uses A r a z) (sizeCall z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Native
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The shared menu, the decoded pulse call, its actual bill and the native physical list
all refer to the same binary machine. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

open QueryPhysical (Library squares)
open GridPrinter.Request (key)
open QueryPulseThreshold (callBits)
variable {D L M₀ : ℕ}
open QueryPhysical (Compiles digitalStep)
open Query.Wire (nativeOrder nativeWorks generated_order machine_live parts_close closesUnderWires)
attribute [local irreducible] HaarFinalParam.bits Physical.field machineSize

theorem native_slots (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (ht : Fast T) (hu : Uniform parameters _ Z)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ∃ V : ∀ z, Circuit (machineSize A r a T z), ∃ G R : Polynomial ℕ,
      Fast (machineSize A r a T) ∧ Uniform parameters _ V ∧
      Uniform parameters _ (fun z => dagger (V z)) ∧
      ∀ M₀ D L : ℕ, floorLevel A r a ≤ L → 1 ≤ D →
        (D:ℝ) ≤ Real.exp (a*L) → (M₀:ℝ) ≤ Real.exp (a*L) →
        let lib := menu A r a M₀ D L
        let b := callBits L (A+4+6) 1 r
        let ε := Real.exp (-(Query.Wire.budget A r)*L)
        (∀ u : ℕ, M₀ ≤ D*u → Priced lib (u^3*R.eval L)) ∧
        ∀ K j : ℕ, 0 < K → K ≤ M₀ → j ≤ D → 2^HaarFinalParam.bits L countPower D ≤ K →
        let z := request L K D j
        let G₀ := G.eval L
        recorded lib (V z) b K j D G₀ ε (List.replicate (uses A r a z) (sizeCall z)) ∧
        Compiles lib (digitalStep b K j D) (K*G₀) (max 1 ((K:ℝ)/D)*G₀) ε ∧
        ∀ u : ℕ, 1 ≤ u → M₀ ≤ D*u →
          machineSize A r a T z + (V z).length + (dagger (V z)).length ≤
            K * (u^3 * (G+2*(G+G*R)).eval L) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Binary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An arbitrary efficiently computable vector of level, size, ambient rank and alphabet
values may be supplied directly, without any gate or address tables. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

open QueryPhysical (Library squares)
open GridPrinter.Request (key)
open QueryPulseThreshold (callBits)
variable {D L M₀ : ℕ}
open QueryPhysical (Compiles digitalStep)
open Query.Wire (nativeOrder nativeWorks generated_order machine_live parts_close closesUnderWires)
attribute [local irreducible] HaarFinalParam.bits Physical.field machineSize

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
open SmallUniform (uniform_reindex)
variable {N H D₀ J₀ S : ℕ → ℕ}

theorem request_fast (hl : Fast H) (hn : Fast N) (hd : Fast D₀) (hj : Fast J₀) :
    Fast (fun i => request (H i) (N i) (D₀ i) (J₀ i)) := by sorry

theorem generated_request {V : ∀ z, Circuit (S z)}
    (hs : Fast S) (hv : Uniform parameters _ V)
    (hl : Fast H) (hn : Fast N) (hd : Fast D₀) (hj : Fast J₀) :
    let z := fun i => request (H i) (N i) (D₀ i) (J₀ i)
    Fast (fun i => S (z i)) ∧ Uniform parameters _ (fun i => V (z i)) ∧
      Uniform parameters _ (fun i => dagger (V (z i))) := by sorry

theorem charge (A : ℝ) (r L : ℕ) :
    Real.exp (-(Query.Wire.budget A r)*L) ≤
      Real.exp (-QueryPulseThreshold.callExponent (A+4+6) 1 r * L) := by sorry

theorem polynomial_rates (G R : Polynomial ℕ) :
    ∃ l t : ℕ, 2 ≤ t ∧ ∀ L ≥ l, 1 ≤ L ∧ G.eval L ≤ L^t ∧ R.eval L ≤ L^t := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Bank Join Selection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary selection between two circuits whose widths and lengths can
be unrelated. Only the chosen printer sees the actual request. The
inactive guard substitutes a fixed dummy request, so its cost is
bounded independently of the unprinted list. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 275000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open OriginalAlphabet
open QueryPhysical (Library Billed Priced Compiles digitalStep squares)
open QueryPulseThreshold (callBits)
open Query.Wire (fan sites height ambient cutoff)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
variable {W U : ℕ → ℕ} {S : ∀ z, Circuit (W z)} {F : ∀ z, Circuit (U z)}
variable {D M L r K j b n g H : ℕ} {A a ε : ℝ} {lib : Library}
attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.exponent

open SmallUniform (binary_k)
open Polynomial (X eval_X)

def select (t : Bool) {w u : ℕ} (s : Circuit w) (f : Circuit u) : Σ n, Circuit n :=
  if t then ⟨w,s⟩ else ⟨u,f⟩

theorem select_cost (t : Bool) {w u : ℕ} (s : Circuit w) (f : Circuit u) :
    (if t then s else []).length ≤ (select t s f).2.length ∧
    (if !t then f else []).length ≤ (select t s f).2.length := by sorry

theorem select_fast {t : ℕ → Bool} (h : Fast t) (hs : Fast W) (hf : Fast U)
    (S : ∀ z, Circuit (W z)) (F : ∀ z, Circuit (U z)) :
    Fast (fun z => (select (t z) (S z) (F z)).1) := by sorry

theorem select_uniform {t : ℕ → Bool} (h : Fast t) (hw : Fast W) (hu : Fast U)
    (hs : Uniform parameters _ S) (hf : Uniform parameters _ F) :
    Uniform parameters _ (fun z => (select (t z) (S z) (F z)).2) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Bank Join Request
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The branch bit is determined by the same binary request consumed by
both slot generators. Equality goes to the dense branch. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 275000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open OriginalAlphabet
open QueryPhysical (Library Billed Priced Compiles digitalStep squares)
open QueryPulseThreshold (callBits)
open Query.Wire (fan sites height ambient cutoff)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
variable {W U : ℕ → ℕ} {S : ∀ z, Circuit (W z)} {F : ∀ z, Circuit (U z)}
variable {D M L r K j b n g H : ℕ} {A a ε : ℝ} {lib : Library}
attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.exponent

open Query.Wire (sites_fast fan_fast fan_level fan_dim)
open EffectiveLibraryBinary (nat_lt)
open HaarFinalParam (bits)

def sparseKey (z : ℕ) : Bool := decide (sites z < 2^Fan.Request.exponent (fan z))

theorem sparseKey_fast : Fast sparseKey := by sorry

theorem sparse_request (hL : 1 ≤ L) (hk : 0 < K) (hj : j ≤ D) :
    sparseKey (request L K D j) = decide (K < 2^bits L countPower D) := by sorry

def chosen (S : ∀ z, Circuit (W z)) (F : ∀ z, Circuit (U z)) (z : ℕ) : Σ n, Circuit n :=
  select (sparseKey z) (S z) (F z)

theorem choose_sparse (S : ∀ z, Circuit (W z)) (F : ∀ z, Circuit (U z))
    (hL : 1 ≤ L) (hk : 0 < K) (hj : j ≤ D) (ht : K < 2^bits L countPower D) :
    chosen S F (request L K D j) = ⟨_,S (request L K D j)⟩ := by sorry

theorem choose_dense (S : ∀ z, Circuit (W z)) (F : ∀ z, Circuit (U z))
    (hL : 1 ≤ L) (hk : 0 < K) (hj : j ≤ D) (ht : 2^bits L countPower D ≤ K) :
    chosen S F (request L K D j) = ⟨_,F (request L K D j)⟩ := by sorry

def Generated (V : ℕ → Σ n, Circuit n) : Prop :=
  Fast (fun z => (V z).1) ∧ Uniform parameters _ (fun z => (V z).2) ∧
    Uniform parameters _ (fun z => dagger (V z).2)

theorem choose_generated (hw : Fast W) (hu : Fast U)
    (hs : Uniform parameters _ S) (hf : Uniform parameters _ F) : Generated (chosen S F) := by sorry

theorem pull {V : ℕ → Σ n, Circuit n} (hv : Generated V)
    {X Y D₀ J : ℕ → ℕ} (hx : Fast X) (hy : Fast Y) (hd : Fast D₀) (hj : Fast J) :
    Generated (fun z => V (request (X z) (Y z) (D₀ z) (J z))) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Bank Join Library
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both physical menus contribute to one library. Relabelling preserves
the membership witness for the actual branch. The transcript transfer
neither adds a device call nor discards an inverse call. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 275000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open OriginalAlphabet
open QueryPhysical (Library Billed Priced Compiles digitalStep squares)
open QueryPulseThreshold (callBits)
open Query.Wire (fan sites height ambient cutoff)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
variable {W U : ℕ → ℕ} {S : ∀ z, Circuit (W z)} {F : ∀ z, Circuit (U z)}
variable {D M L r K j b n g H : ℕ} {A a ε : ℝ} {lib : Library}
attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.exponent

open Query.Wire (closesUnderWires)
variable {lib' : Library} {qs : List ℕ} {V : Circuit n} {G R R' : ℕ}

def combined (X Y : Library) : Library := fun m t c => X m t c ∨ Y m t c

def Includes (X Y : Library) := ∀ m t c, X m t c → Y m t c

theorem include_first (X Y : Library) : Includes X (combined X Y) := by sorry

theorem include_last (X Y : Library) : Includes Y (combined X Y) := by sorry

theorem combined_closed (hx : closesUnderWires lib) (hy : closesUnderWires lib') :
    closesUnderWires (combined lib lib') := by sorry

theorem combined_price (hx : Priced lib R) (hy : Priced lib' R') (hr : R ≤ H) (hr' : R' ≤ H) :
    Priced (combined lib lib') H := by sorry

theorem combined_rate (X Y : Polynomial ℕ) (L u : ℕ) (hu : 1 ≤ u)
    (hx : Priced lib (X.eval L)) (hy : Priced lib' (u^3*Y.eval L)) :
    Priced (combined lib lib') (u^3*(X+Y).eval L) := by sorry

theorem transfer_bill (hi : Includes lib lib') (hb : Billed lib V g qs) :
    Billed lib' V g qs := by sorry

theorem transfer_record (hi : Includes lib lib') (hu : G ≤ H)
    (hv : recorded lib V b K j D G ε qs) : recorded lib' V b K j D H ε qs := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end
