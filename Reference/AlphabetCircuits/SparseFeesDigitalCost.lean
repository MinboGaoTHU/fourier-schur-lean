import Reference.AlphabetCircuits.ActiveKeysJoint
import Reference.PulseCircuits.VacuumCapacity
import Reference.PulseCircuits.WireRows
import Reference.PulseCircuits.VacuaStability

-- Original Alphabet Sparse Fees Digital Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact command multiplicity and polynomial fees for the full signed, digitally driven evolution. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

open Query.Wire (seedMemory seedCap seedCap_budget)
open Vacua.Print (samplerRule)

theorem digital_summary (ha₀ : 0 ≤ a₀) (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a₀)
    (hk : (Fan.Request.input z).1 ≤ Fan.Request.limit z)
    (hl : (Fan.Request.input z).2.1 ≤ Fan.Request.limit z)
    (hL : ActiveKeys.machineThreshold A a₀ ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a₀*Fan.Request.level z))
    (hs : Fan.Request.limit z < 2 ^ Fan.Request.exponent z)
    (hq : Tape.Runs A C a₀ dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hZ : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) (J : ℕ → ℕ) :
    let R := address A a₀ P
    let Y := Commands.polynomial A C a₀ dual
    let G := samplerRule a₀
    let H := tariff A C a₀ dual
    Summary (box A a₀ z)
      (circuit A C a₀ dual ha₀ T Z Q J z)
      (capacity z) (invocations A C a₀ dual z) (Fan.Request.limit z) (Fan.Request.level z)
      (widthRule volumeRule R + (G + (clockRule A C a₀ dual + Y)))
      (H*(cycles A a₀ * plain volumeRule pulses R + 2*volumeRule + 2*Y + G + 2*ActiveKeys.parityRule))
      (H*(cycles A a₀ * recur volumeRule pulses groupScale)) groupScale (priceRule groupScale R) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Switch Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Generation of the exact zero-local-width parity circuit at the selected digit and outer position. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

open Query.Wire (seedMemory seedCap seedCap_budget)
open Vacua.Print (samplerRule)

open Computability
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Fan.Request (limit_fast input_fast exponent_small)
open SmallUniform (uniform_reindex uniform_range)
variable {R₀ H O : ℕ → ℕ}
variable {V₀ : ∀ z, Circuit (sparseExtent A C a₀ dual M₀ T z)}

def fields (z j : ℕ) : Threshold.Parity.Input :=
  (Fan.Request.limit z,Fan.Request.limit z,digits (Fan.Request.exponent z) 0,
    PulseSlot.Variable.Physical.limit (Fan.Request.exponent z) 0 j)

theorem fields_fast (hr : Fast R₀) (hj : Fast J) :
    Fast (fun i => Threshold.Parity.key (fields (R₀ i) (J i))) := by sorry

theorem fields_uniform (hr : Fast R₀) (hj : Fast J) :
    Uniform parameters (fun i => wordWidth (R₀ i))
      (fun i => PulseSlot.Variable.Physical.phase (Fan.Request.exponent (R₀ i)) 0
        (Fan.Request.limit (R₀ i)) (J i)) := by sorry

theorem switch_uniform (he : Fast (sparseExtent A C a₀ dual M₀ T))
    (hr : Fast R₀) (hj : Fast J) (ho : Fast O) :
    Uniform parameters (fun i => sparseExtent A C a₀ dual M₀ T (R₀ i))
      (fun i => switch A C a₀ dual M₀ T (R₀ i) (J (R₀ i)) (ActiveKeys.flipped dual (R₀ i) (O i))) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Positive
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Output length covers both binary loop bounds, so range expansion satisfies output-sensitive generation. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

open Query.Wire (seedMemory seedCap seedCap_budget)
open Vacua.Print (samplerRule)

open Computability
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Fan.Request (limit_fast input_fast exponent_small)
open SmallUniform (uniform_reindex uniform_range)
variable {R₀ H O : ℕ → ℕ}
variable {V₀ : ∀ z, Circuit (sparseExtent A C a₀ dual M₀ T z)}

theorem closed_lower {V : Circuit M} (W : Circuit M) (h : 1 ≤ V.length) :
    1 ≤ (Interlock.close W V).length := by sorry

theorem switched_min (A C a : ℝ) (dual : Bool) (M T : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z j : ℕ) (V : Circuit (sparseExtent A C a dual M T z)) (Z : ∀ c, Circuit (2*c+T c)) (h o : ℕ) :
    1 ≤ (switched A C a dual M T Q z j V Z h o).length := by sorry

theorem digit_min (A C a : ℝ) (dual : Bool) (M T : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z j : ℕ) (V : Circuit (sparseExtent A C a dual M T z)) (Z : ∀ c, Circuit (2*c+T c)) (h : ℕ) :
    1 ≤ (digit A C a dual M T Q z j V Z h).length := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Expansion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The outer two loops print by reindexing each clock and control address inside a genuine output-sensitive range printer. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

open Query.Wire (seedMemory seedCap seedCap_budget)
open Vacua.Print (samplerRule)

open Computability
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Fan.Request (limit_fast input_fast exponent_small)
open SmallUniform (uniform_reindex uniform_range)
variable {R₀ H O : ℕ → ℕ}
variable {V₀ : ∀ z, Circuit (sparseExtent A C a₀ dual M₀ T z)}

def Stream (A C a : ℝ) (dual : Bool) (M T : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (Z : ∀ c, Circuit (2*c+T c)) : Prop :=
  ∀ (R H O : ℕ → ℕ), Fast R → Fast H → Fast O →
    Uniform parameters (fun i => sparseExtent A C a dual M T (R i))
      (fun i => sparseClocked A C a dual M T Q (R i) (H i) (O i) (equipped A a T Z (R i)))

theorem switched_uniform (he : Fast (sparseExtent A C a₀ dual M₀ T))
    (hs : Stream A C a₀ dual M₀ T Q Z) (hv : Uniform parameters _ V₀)
    (hj : Fast J) (hr : Fast R₀) (hh : Fast H) (ho : Fast O) :
    Uniform parameters (fun i => sparseExtent A C a₀ dual M₀ T (R₀ i))
      (fun i => switched A C a₀ dual M₀ T Q (R₀ i) (J (R₀ i)) (V₀ (R₀ i)) Z (H i) (O i)) := by sorry

theorem digit_uniform (he : Fast (sparseExtent A C a₀ dual M₀ T))
    (hs : Stream A C a₀ dual M₀ T Q Z) (hv : Uniform parameters _ V₀)
    (hj : Fast J) (hr : Fast R₀) (hh : Fast H) :
    Uniform parameters (fun i => sparseExtent A C a₀ dual M₀ T (R₀ i))
      (fun i => digit A C a₀ dual M₀ T Q (R₀ i) (J (R₀ i)) (V₀ (R₀ i)) Z (H i)) := by sorry

theorem digital_uniform (he : Fast (sparseExtent A C a₀ dual M₀ T))
    (hs : Stream A C a₀ dual M₀ T Q Z) (hv : Uniform parameters _ V₀) (hj : Fast J) :
    let U := fun z => digital A C a₀ dual M₀ T Q z (J z) (V₀ z) Z
    let W := sparseExtent A C a₀ dual M₀ T
    Fast W ∧ Uniform parameters W U ∧ Uniform parameters W (fun z => dagger (U z)) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Printer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform binary generation of the calibrated sparse circuit and its exact adjoint. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

open Query.Wire (seedMemory seedCap seedCap_budget)
open Vacua.Print (samplerRule)

open Computability
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Fan.Request (limit_fast input_fast exponent_small)
open SmallUniform (uniform_reindex uniform_range)
variable {R₀ H O : ℕ → ℕ}
variable {V₀ : ∀ z, Circuit (sparseExtent A C a₀ dual M₀ T z)}

theorem stream (hm : Fast M₀) (ht : Fast T) (hg : Uniform parameters _ Z)
    (hQ : Uniform GridPrinter.Request.parameters _ Q) :
    Stream A C a₀ dual M₀ T Q Z := by sorry

theorem circuit_uniform (ha : 0 ≤ a₀) (ht : Fast T) (hg : Uniform parameters _ Z)
    (hQ : Uniform GridPrinter.Request.parameters _ Q) (hj : Fast J) :
    let U := circuit A C a₀ dual ha T Z Q J
    let W := sparseExtent A C a₀ dual (seedMemory a₀) T
    Fast W ∧ Uniform parameters W U ∧ Uniform parameters W (fun z => dagger (U z)) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Stamp
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Inactive letters and the selected time are retained in separate wires across the complete sparse evolution. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

open Query.Wire (seedMemory seedCap seedCap_budget)
open Vacua.Print (samplerRule)

open Computability
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Fan.Request (limit_fast input_fast exponent_small)
open SmallUniform (uniform_reindex uniform_range)
variable {R₀ H O : ℕ → ℕ}
variable {V₀ : ∀ z, Circuit (sparseExtent A C a₀ dual M₀ T z)}

open ActiveKeys (Stamp clockReady)
open Query.Wire (sparseInlet)

def labels (A C : ℝ) (z : ℕ) := wordWidth z + Retained.Timed.clock A C (Fan.Request.input z)

def firstTick (M : ℕ → ℕ) (z : ℕ) := sparseData z + M z

theorem left_room (M : ℕ → ℕ) (z : ℕ) : wordWidth z ≤ firstTick M z := by sorry

theorem fits (A C a : ℝ) (dual : Bool) (M T : ℕ → ℕ) (z : ℕ) :
    firstTick M z + Retained.Timed.clock A C (Fan.Request.input z) ≤ sparseExtent A C a dual M T z := by sorry

theorem labels_fit (A C a : ℝ) (dual : Bool) (M T : ℕ → ℕ) (z : ℕ) :
    labels A C z ≤ sparseExtent A C a dual M T z := by sorry

def sparseStamp (A C a : ℝ) (dual : Bool) (M T : ℕ → ℕ) (z : ℕ) :
    Stamp (sparseExtent A C a dual M T z) (labels A C z) :=
  Stamp.plan (k:=Fan.Request.limit z + Fan.Request.limit z) (b:=digits (Fan.Request.exponent z) 0)
    (by unfold Fan.Request.limit;exact Nat.add_pos_left (Nat.succ_pos _) _)
    (Nat.succ_pos _) (left_room M z) (fits A C a dual M T z)

def guarded (A C a : ℝ) (dual : Bool) (M T : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z j : ℕ) (V : Circuit (sparseExtent A C a dual M T z)) (Z : ∀ c, Circuit (2*c+T c)) :=
  (sparseStamp A C a dual M T z).protect (digital A C a dual M T Q z j V Z)

abbrev machineWidth (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) :=
  sparseExtent A C a dual (seedMemory a) T z + labels A C z

def machine (A C a : ℝ) (dual : Bool) (ha : 0 ≤ a) (T : ℕ → ℕ)
    (Z : ∀ c, Circuit (2*c+T c)) (Q : Tape.Loader A C a dual) (J : ℕ → ℕ) (z : ℕ) :
    Circuit (machineWidth A C a dual T z) :=
  (sparseStamp A C a dual (seedMemory a) T z).protect (circuit A C a dual ha T Z Q J z)

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One uniform generator for the complete stamped schedule in either direction. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.SparseFees
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime
open DigitalPulse.Edge
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis
open DigitalPulse.Edge.Series.Tests.Factors
open Guard (Trace)
open QueryPhysical (Billed Priced squares)
open PulseSlot.Variable.Physical
open HaarDynamics (PulseChoice)
open PulseRoute (widthN)
open Port (span)
open scoped Classical
variable {m n k p b q c a N M R u d j : ℕ}

open Vacua.Print (spaceFee deviceFee volumeRule registerRule)
open Polynomial (eval_X eval_mul eval_add eval_pow eval_one eval_ofNat eval_comp eval_C)

open Fan.Request (level slots limit exponent depth)
open ClockLift.Request (capacity rounds)
open PaddedPhysical (countPower)
open HaarFinalParam (power degree)
open ClockLift.Rack (groupBits localBits)
variable {A a₀ : ℝ} {z L : ℕ} {T : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)} {P : Polynomial ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.exponent
  Fan.Request.dim Fan.Request.limit ClockLift.Rack.localBits ClockLift.Rack.groupBits

open PulseSlot.Variable.Physical.Query.Wire (sparseWidth sparseSeries sparse_slots sparseCount sparseChoice)
open ClockLift.Device (cap)

open PulseSlot.Variable.Physical.Query.Wire (sparseRepeats sparseSegment)
variable {F : Circuit N} {U : Circuit M} {X E S B D : Polynomial ℕ}

open Control
open PulseRoutePlace (relabel relabel_length)
variable {w s t : ℕ} {W : Polynomial ℕ}

open Query.Wire (sparsePort sparseClocked sparseArm sparseLayout sparseData sparseExtent sparseResidue)
open Vacua.Print (memory clockRule seedRule)
variable {C : ℝ} {dual : Bool} {M₀ : ℕ → ℕ} {Q : Tape.Loader A C a₀ dual}
attribute [local irreducible] Fan.Request.level Fan.Request.slots Fan.Request.depth Commands.size
  Masked.total

open Basis.SparseBoundary (wrapped wrapped_length wrapped_trace)
open OriginalAlphabet.PulseAddress.Bank

open ActiveKeys (frames invocations)
open ClockLift.Series (tariff)
variable {J : ℕ → ℕ}
open PulseGrid (extendCircuit extend_action extend_length)

open Query.Wire (seedMemory seedCap seedCap_budget)
open Vacua.Print (samplerRule)

open Computability
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Fan.Request (limit_fast input_fast exponent_small)
open SmallUniform (uniform_reindex uniform_range)
variable {R₀ H O : ℕ → ℕ}
variable {V₀ : ∀ z, Circuit (sparseExtent A C a₀ dual M₀ T z)}

open ActiveKeys (Stamp clockReady)
open Query.Wire (sparseInlet)

theorem labels_fast (A C : ℝ) : Fast (labels A C) := by sorry

theorem stamps_uniform (A C a : ℝ) (dual : Bool) (hm : Fast M₀)
    (he : Fast (sparseExtent A C a dual M₀ T)) :
    Uniform parameters (fun z => sparseExtent A C a dual M₀ T z + labels A C z)
      (fun z => (sparseStamp A C a dual M₀ T z).gates) := by sorry

theorem machineWidth_fast (A C a : ℝ) (dual : Bool) (ht : Fast T) :
    Fast (machineWidth A C a dual T) := by sorry

theorem machine_uniform (ha : 0 ≤ a₀) (ht : Fast T) (hg : Uniform parameters _ Z)
    (hQ : Uniform GridPrinter.Request.parameters _ Q) (hj : Fast J) :
    let U := machine A C a₀ dual ha T Z Q J
    let W := machineWidth A C a₀ dual T
    Fast W ∧ Uniform parameters W U ∧ Uniform parameters W (fun z => dagger (U z)) := by sorry

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Pulse Slot Wire Sparse Load
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact insertion of the signed clock into its wires before the protected sparse machine. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation SmallUniform EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open HaarDynamics (PulseChoice)
open scoped Classical Real
variable {n m k p b c q a j : ℕ} {d w s t r l g e : ℕ}

open OriginalAlphabet.ClockLift
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet.Port (span)
open NandCompiler (ket zeros join)
open Control (flat place pack)
open ShuffleLift (slot slot_ket)
open PulseCompact (beside)
open OriginalAlphabet.Retained
variable {T M H O Z : ℕ → ℕ} {A C a₁ : ℝ} {dual : Bool} {z : ℕ}
variable {G : ∀ c, Circuit (2*c + T c)}

open Interlock.Packet (ClockInput)
open Vacua.Print (clockTape clockTape_length clockTape_uniform clockTape_action clock_left clock_right)
open OriginalAlphabet.SparseFees (labels)
open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate)
open Vacua (precisionFactor)
open PulseCompact (defect)
variable {J B : ℕ → ℕ} {Q : Tape.Loader A C a₁ dual}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level
  Fan.Request.limit Fan.Request.exponent Fan.Request.slots Fan.Request.depth
  Commands.size Masked.total

def sparsePortLoad (A C a : ℝ) (dual : Bool) (z : ℕ)
    (V : Circuit (Timed.clock A C (Fan.Request.input z))) :
    Circuit (sparsePort A C a dual (seedMemory a) z) :=
  beside (seedMemory a z) (place (flat _ (Port.extra A C a dual (Fan.Request.input z)))
    (clockTape A C a dual (Fan.Request.input z) V))

theorem sparseLoad_room (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) :
    sparseData z + sparsePort A C a dual (seedMemory a) z ≤
      SparseFees.machineWidth A C a dual T z := by sorry

theorem sparseData_room (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) :
    sparseData z ≤ SparseFees.machineWidth A C a dual T z := by sorry

def sparseLoad (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (V : Circuit (Timed.clock A C (Fan.Request.input z))) :=
  Vacua.fill (sparseData z) (sparseLoad_room A C a dual T z) (sparsePortLoad A C a dual z V)

theorem sparseLoad_length (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (V : Circuit (Timed.clock A C (Fan.Request.input z))) :
    (sparseLoad A C a dual T z V).length = V.length := by sorry

theorem sparsePortLoad_action (a : ℝ) (dual : Bool) (z : ℕ)
    {V : Circuit (Timed.clock A C (Fan.Request.input z))} {t : ClockInput A C (Fan.Request.input z)}
    (hv : run V (ket (zeros _)) = ket t) :
    run (sparsePortLoad A C a dual z V) (ket (zeros _)) =
      ket (join (zeros (seedMemory a z)) (join (ActiveKeys.clockReady A C a dual (Fan.Request.input z) t)
        (zeros (Port.extra A C a dual (Fan.Request.input z))))) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Sparse Rise
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! On arbitrary masked inputs the actual sparse clock loader leaves the full tape and the label register clean outside the supplied signed word. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation SmallUniform EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open DigitalPulse.Edge.Directory
open DigitalPulse.Edge.Directory.Connect.Clock
open DigitalPulse.Edge.Directory.Connect.Clock.Wave
open HaarDynamics (PulseChoice)
open scoped Classical Real
variable {n m k p b c q a j : ℕ} {d w s t r l g e : ℕ}

open OriginalAlphabet.ClockLift
open OriginalAlphabet.PulseAddress.Bank
open OriginalAlphabet.Port (span)
open NandCompiler (ket zeros join)
open Control (flat place pack)
open ShuffleLift (slot slot_ket)
open PulseCompact (beside)
open OriginalAlphabet.Retained
variable {T M H O Z : ℕ → ℕ} {A C a₁ : ℝ} {dual : Bool} {z : ℕ}
variable {G : ∀ c, Circuit (2*c + T c)}

open Interlock.Packet (ClockInput)
open Vacua.Print (clockTape clockTape_length clockTape_uniform clockTape_action clock_left clock_right)
open OriginalAlphabet.SparseFees (labels)
open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate)
open Vacua (precisionFactor)
open PulseCompact (defect)
variable {J B : ℕ → ℕ} {Q : Tape.Loader A C a₁ dual}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level
  Fan.Request.limit Fan.Request.exponent Fan.Request.slots Fan.Request.depth
  Commands.size Masked.total

theorem sparsePad_inlet {d n r l : ℕ} (h : d+n ≤ d+n+r+l) (v : Space d) (t : Bits n) :
    ReachPad h (withSeed v (ket t)) =
      Model.clean _ l (Model.clean _ r (slot (flat _ _) t v)) := by sorry

theorem sparseLoad_action (a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    {V : Circuit (Timed.clock A C (Fan.Request.input z))} {t : ClockInput A C (Fan.Request.input z)}
    (hv : run V (ket (zeros _)) = ket t) (v : Space (sparseData z)) :
    run (sparseLoad A C a dual T z V) (ReachPad (sparseData_room A C a dual T z) v) =
      Model.clean _ (labels A C z)
        (sparseInlet A C a dual (seedMemory a) T z (zeros _) t v) := by sorry

theorem sparseLoad_uniform (a : ℝ) (dual : Bool) (ht : Fast T) (hz : Fast Z)
    {V : ∀ i, Circuit (Timed.clock A C (Fan.Request.input (Z i)))} (hv : Uniform parameters _ V) :
    Uniform parameters (fun i => SparseFees.machineWidth A C a dual T (Z i))
      (fun i => sparseLoad A C a dual T (Z i) (V i)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end
