import FourierSchur.AlphabetCircuits.ActiveKeysJoint
import FourierSchur.PulseCircuits.VacuumCapacity
import FourierSchur.PulseCircuits.WireRows
import FourierSchur.PulseCircuits.VacuaStability

-- Original Alphabet Sparse Fees Digital Cost
section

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
      (H*(cycles A a₀ * recur volumeRule pulses groupScale)) groupScale (priceRule groupScale R) := by
  let V := switched A C a₀ dual (seedMemory a₀) T Q z (J z) (seedCap A C a₀ dual ha₀ T z) Z
  unfold circuit digital digit
  with_reducible exact (periods (V:=V) (ActiveKeys.machine_ready hL).2.1 hd
    (fun i o => switch_summary ha₀ hA ha hk hl hL hd hD hK hs hq hZ i o (J z)) C dual)

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Switch Uniform
section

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
    Fast (fun i => Threshold.Parity.key (fields (R₀ i) (J i))) := by
  have ht := WalkPrinter.power_fast (fast_const 2) exponent_small
  have hp : Fast (fun i => 2^Fan.Request.exponent (R₀ i) * (2:ℕ)^0) :=
    fmul (ht.comp hr) (fast_const 1)
  exact pair_nat (pair_nat (limit_fast.comp hr) (limit_fast.comp hr))
    (pair_nat ((fadd exponent_small.binary (fast_const 1)).comp hr)
      (fadd (fmul (fast_const 2) hp) hj))

theorem fields_uniform (hr : Fast R₀) (hj : Fast J) :
    Uniform parameters (fun i => wordWidth (R₀ i))
      (fun i => PulseSlot.Variable.Physical.phase (Fan.Request.exponent (R₀ i)) 0
        (Fan.Request.limit (R₀ i)) (J i)) := by
  let d := fun i => fields (R₀ i) (J i)
  let f := fun s => unsigned (Threshold.Parity.key (d (TMParse.number s))) ++ TMParse.rest s
  have hf : Poly f := cat
    (fast_unsigned.comp ((fields_fast hr hj).comp TMParse.number_fast)) TMParse.rest_fast
  refine uniform_pullback Threshold.Parity.uniform d parameters f hf ?_
  intro x r
  unfold f Threshold.Parity.parameters
  rw [SmallEraseTM.query_eq,TMParse.number_unsigned,TMParse.rest_unsigned,Retained.Printer.request]
  rfl

theorem switch_uniform (he : Fast (sparseExtent A C a₀ dual M₀ T))
    (hr : Fast R₀) (hj : Fast J) (ho : Fast O) :
    Uniform parameters (fun i => sparseExtent A C a₀ dual M₀ T (R₀ i))
      (fun i => switch A C a₀ dual M₀ T (R₀ i) (J (R₀ i)) (ActiveKeys.flipped dual (R₀ i) (O i))) := by
  have hf : Fast (fun i => ActiveKeys.flipped dual (R₀ i) (O i)) := by
    cases dual
    · exact fast_const false
    exact PulseAddress.Outer.fast_switch (Fan.Request.level_fast.comp hr) ho
  exact PulseAddress.guard_uniform hf (he.comp hr)
    (PulseSlot.Variable.Physical.extend_uniform (he.comp hr)
      (fun i => word_room A C a₀ dual M₀ T (R₀ i)) (fields_uniform hr (hj.comp hr)))

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Positive
section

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
    1 ≤ (Interlock.close W V).length := by
  rw [Interlock.close,List.length_append,List.length_append]
  exact h.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

theorem switched_min (A C a : ℝ) (dual : Bool) (M T : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z j : ℕ) (V : Circuit (sparseExtent A C a dual M T z)) (Z : ∀ c, Circuit (2*c+T c)) (h o : ℕ) :
    1 ≤ (switched A C a dual M T Q z j V Z h o).length := by
  refine closed_lower _ (closed_lower _ (closed_lower _ ?_))
  rw [place_length]
  unfold equipped
  erw [wrapped_length]
  exact (Query.Wire.sparseRepeats_pos A a z).trans
    ((Query.Wire.sparseSegment_lower A a T Z z).trans (Nat.le_add_right _ _))

theorem digit_min (A C a : ℝ) (dual : Bool) (M T : ℕ → ℕ) (Q : Tape.Loader A C a dual)
    (z j : ℕ) (V : Circuit (sparseExtent A C a dual M T z)) (Z : ∀ c, Circuit (2*c+T c)) (h : ℕ) :
    1 ≤ (digit A C a dual M T Q z j V Z h).length := by
  have ho := All.stride_pos (Tape.outer A a) a dual (Tape.request (Fan.Request.input z))
  rw [All.stride_eq] at ho
  have hh := Nat.pos_of_mul_pos_right ho
  exact Nat.le_trans hh (ClockLift.Series.expand_length _ _ (switched_min A C a dual M T Q z j V Z h))

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Expansion
section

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
      (fun i => switched A C a₀ dual M₀ T Q (R₀ i) (J (R₀ i)) (V₀ (R₀ i)) Z (H i) (O i)) :=
  ActiveKeys.uniform_close (switch_uniform he hr hj ho)
    (ActiveKeys.uniform_close (uniform_reindex hv hr) (hs _ _ _ hr hh ho))

theorem digit_uniform (he : Fast (sparseExtent A C a₀ dual M₀ T))
    (hs : Stream A C a₀ dual M₀ T Q Z) (hv : Uniform parameters _ V₀)
    (hj : Fast J) (hr : Fast R₀) (hh : Fast H) :
    Uniform parameters (fun i => sparseExtent A C a₀ dual M₀ T (R₀ i))
      (fun i => digit A C a₀ dual M₀ T Q (R₀ i) (J (R₀ i)) (V₀ (R₀ i)) Z (H i)) :=
  uniform_range
    (fun i => switched A C a₀ dual M₀ T Q (R₀ i) (J (R₀ i)) (V₀ (R₀ i)) Z (H i))
    (he.comp hr) ((ActiveKeys.outer_fast A a₀ dual).comp hr)
    (fun i => ClockLift.Series.expand_length _ _
      (switched_min A C a₀ dual M₀ T Q (R₀ i) (J (R₀ i)) (V₀ (R₀ i)) Z (H i)))
    (switched_uniform he hs hv hj (hr.comp TMPair.unpair.fst) (hh.comp TMPair.unpair.fst)
      TMPair.unpair.snd)

theorem digital_uniform (he : Fast (sparseExtent A C a₀ dual M₀ T))
    (hs : Stream A C a₀ dual M₀ T Q Z) (hv : Uniform parameters _ V₀) (hj : Fast J) :
    let U := fun z => digital A C a₀ dual M₀ T Q z (J z) (V₀ z) Z
    let W := sparseExtent A C a₀ dual M₀ T
    Fast W ∧ Uniform parameters W U ∧ Uniform parameters W (fun z => dagger (U z)) := by
  intro U W
  have hU := uniform_range (fun z => digit A C a₀ dual M₀ T Q z (J z) (V₀ z) Z) he
    ((All.digits_fast A C).comp (Tape.request_fast.comp input_fast))
    (fun z => ClockLift.Series.expand_length _ _ (digit_min A C a₀ dual M₀ T Q z (J z) (V₀ z) Z))
    (digit_uniform he hs hv hj TMPair.unpair.fst TMPair.unpair.snd)
  exact ⟨he,hU,TMAdjoint.uniform_dagger hU⟩

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Printer
section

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
    Stream A C a₀ dual M₀ T Q Z := by
  intro R H O hr hh ho
  exact Query.Wire.sparseClocked_uniform hm ht
    (Query.Wire.sparseSegment_uniform A a₀ ht hg).1 hQ hr hh ho
    (uniform_reindex (equipped_uniform A a₀ ht hg).1 hr)

theorem circuit_uniform (ha : 0 ≤ a₀) (ht : Fast T) (hg : Uniform parameters _ Z)
    (hQ : Uniform GridPrinter.Request.parameters _ Q) (hj : Fast J) :
    let U := circuit A C a₀ dual ha T Z Q J
    let W := sparseExtent A C a₀ dual (seedMemory a₀) T
    Fast W ∧ Uniform parameters W U ∧ Uniform parameters W (fun z => dagger (U z)) := by
  exact digital_uniform (Query.Wire.seedExtent_fast A C a₀ dual ht)
    (stream (Query.Wire.seedMemory_fast a₀) ht hg hQ)
    (Query.Wire.seedCap_uniform A C a₀ dual ha ht).1 hj

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Original Alphabet Sparse Fees Stamp
section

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

theorem left_room (M : ℕ → ℕ) (z : ℕ) : wordWidth z ≤ firstTick M z := by
  unfold firstTick sparseData Masked.total
  exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

theorem fits (A C a : ℝ) (dual : Bool) (M T : ℕ → ℕ) (z : ℕ) :
    firstTick M z + Retained.Timed.clock A C (Fan.Request.input z) ≤ sparseExtent A C a dual M T z := by
  unfold firstTick sparseExtent sparsePort Port.size
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left (Nat.add_le_add_left
    ((ActiveKeys.clock_under A C a dual (Fan.Request.input z)).trans (Nat.le_add_right _ _)) _) _).trans
      (Nat.le_add_right _ _)

theorem labels_fit (A C a : ℝ) (dual : Bool) (M T : ℕ → ℕ) (z : ℕ) :
    labels A C z ≤ sparseExtent A C a dual M T z :=
  (Nat.add_le_add_right (left_room M z) _).trans (fits A C a dual M T z)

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

theorem labels_fast (A C : ℝ) : Fast (labels A C) :=
  fadd (fmul (fadd limit_fast limit_fast)
    (fadd (fadd exponent_small.binary (fast_const 1)) (fast_const 1)))
      ((Retained.Timed.clock_fast A C).comp input_fast)

theorem stamps_uniform (A C a : ℝ) (dual : Bool) (hm : Fast M₀)
    (he : Fast (sparseExtent A C a dual M₀ T)) :
    Uniform parameters (fun z => sparseExtent A C a dual M₀ T z + labels A C z)
      (fun z => (sparseStamp A C a dual M₀ T z).gates) := by
  have h := Stamp.plan_uniform (K:=fun z => Fan.Request.limit z+Fan.Request.limit z)
    (B:=fun z => PulseSlot.Variable.Physical.digits (Fan.Request.exponent z) 0) (S:=firstTick M₀)
    (C:=fun z => Retained.Timed.clock A C (Fan.Request.input z)) (N:=sparseExtent A C a dual M₀ T)
    (fun _ => by unfold Fan.Request.limit;exact Nat.add_pos_left (Nat.succ_pos _) _) (fun _ => Nat.succ_pos _)
    (left_room M₀) (fits A C a dual M₀ T)
    (fadd limit_fast limit_fast) (fadd exponent_small.binary (fast_const 1))
    ((Retained.Timed.clock_fast A C).comp input_fast)
    (fadd Query.Wire.sparseData_fast hm) he
  exact h

theorem machineWidth_fast (A C a : ℝ) (dual : Bool) (ht : Fast T) :
    Fast (machineWidth A C a dual T) :=
  fadd (Query.Wire.seedExtent_fast A C a dual ht) (labels_fast A C)

theorem machine_uniform (ha : 0 ≤ a₀) (ht : Fast T) (hg : Uniform parameters _ Z)
    (hQ : Uniform GridPrinter.Request.parameters _ Q) (hj : Fast J) :
    let U := machine A C a₀ dual ha T Z Q J
    let W := machineWidth A C a₀ dual T
    Fast W ∧ Uniform parameters W U ∧ Uniform parameters W (fun z => dagger (U z)) := by
  intro U W
  obtain ⟨hs,hU,_⟩ := circuit_uniform ha ht hg hQ hj
  have hn := machineWidth_fast A C a₀ dual ht
  have hu := SmallEraseTM.uniform_flat hU (labels A C) hn
  have hf := ActiveKeys.uniform_close (stamps_uniform A C a₀ dual
    (Query.Wire.seedMemory_fast a₀) hs) hu
  exact ⟨hn,hf,TMAdjoint.uniform_dagger hf⟩

end FourierSchur.OriginalAlphabet.SparseFees

end
end

-- Pulse Slot Wire Sparse Load
section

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
      SparseFees.machineWidth A C a dual T z :=
  (Nat.le_add_right _ (sparseResidue A a T z)).trans (Nat.le_add_right _ _)

theorem sparseData_room (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) :
    sparseData z ≤ SparseFees.machineWidth A C a dual T z :=
  (Nat.le_add_right _ _).trans (sparseLoad_room A C a dual T z)

def sparseLoad (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (V : Circuit (Timed.clock A C (Fan.Request.input z))) :=
  Vacua.fill (sparseData z) (sparseLoad_room A C a dual T z) (sparsePortLoad A C a dual z V)

theorem sparseLoad_length (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (V : Circuit (Timed.clock A C (Fan.Request.input z))) :
    (sparseLoad A C a dual T z V).length = V.length := by
  erw [sparseLoad,Vacua.fill_length,sparsePortLoad,PulseCompact.beside_length,
    Control.place_length,clockTape_length]

theorem sparsePortLoad_action (a : ℝ) (dual : Bool) (z : ℕ)
    {V : Circuit (Timed.clock A C (Fan.Request.input z))} {t : ClockInput A C (Fan.Request.input z)}
    (hv : run V (ket (zeros _)) = ket t) :
    run (sparsePortLoad A C a dual z V) (ket (zeros _)) =
      ket (join (zeros (seedMemory a z)) (join (ActiveKeys.clockReady A C a dual (Fan.Request.input z) t)
        (zeros (Port.extra A C a dual (Fan.Request.input z))))) :=
  clock_left _ (clock_right _ (clockTape_action a dual (Fan.Request.input z) hv))

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Sparse Rise
section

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
      Model.clean _ l (Model.clean _ r (slot (flat _ _) t v)) := by
  rw [withSeed_ket,← ReachPad_add,← ReachPad_add,ReachPad_comp]

theorem sparseLoad_action (a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    {V : Circuit (Timed.clock A C (Fan.Request.input z))} {t : ClockInput A C (Fan.Request.input z)}
    (hv : run V (ket (zeros _)) = ket t) (v : Space (sparseData z)) :
    run (sparseLoad A C a dual T z V) (ReachPad (sparseData_room A C a dual T z) v) =
      Model.clean _ (labels A C z)
        (sparseInlet A C a dual (seedMemory a) T z (zeros _) t v) := by
  erw [sparseLoad,Vacua.fill_run,sparsePortLoad_action a dual z hv]
  have ht := sparsePad_inlet (d:=sparseData z) (n:=sparsePort A C a dual (seedMemory a) z)
    (r:=sparseResidue A a T z) (l:=labels A C z)
    (sparseLoad_room A C a dual T z) v (join (zeros (seedMemory a z))
      (join (ActiveKeys.clockReady A C a dual (Fan.Request.input z) t)
        (zeros (Port.extra A C a dual (Fan.Request.input z)))))
  dsimp only [sparseInlet,SparseFees.machineWidth,sparseExtent,sparsePort,Port.size] at ht ⊢
  exact ht

theorem sparseLoad_uniform (a : ℝ) (dual : Bool) (ht : Fast T) (hz : Fast Z)
    {V : ∀ i, Circuit (Timed.clock A C (Fan.Request.input (Z i)))} (hv : Uniform parameters _ V) :
    Uniform parameters (fun i => SparseFees.machineWidth A C a dual T (Z i))
      (fun i => sparseLoad A C a dual T (Z i) (V i)) := by
  have hX := Fan.Request.input_fast.comp hz
  have htape := clockTape_uniform (A:=A) (C:=C) a dual hX hv
  have hsize := (Port.size_fast A C a dual).comp hX
  have hp := SmallEraseTM.uniform_flat htape
    (fun i => Port.extra A C a dual (Fan.Request.input (Z i))) hsize
  have hport := RowMove.beside_uniform ((seedMemory_fast a).comp hz) hsize hp
  have hw := (SparseFees.machineWidth_fast A C a dual ht).comp hz
  unfold sparseLoad sparsePortLoad
  exact Vacua.fill_uniform (sparseData_fast.comp hz) hw
    (fun i => sparseLoad_room A C a dual T (Z i)) hport

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end
