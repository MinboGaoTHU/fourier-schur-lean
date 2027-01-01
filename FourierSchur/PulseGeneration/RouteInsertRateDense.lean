import FourierSchur.AlphabetCircuits.ActiveKeysPulse
import FourierSchur.SparsePulses.BridgeTrajectory
import FourierSchur.AlphabetCircuits.ScheduleCutoff
import FourierSchur.AlphabetCircuits.InterlockApplication
import FourierSchur.SparsePulses.Resources
import FourierSchur.AlphabetCircuits.ActiveKeysPaidLeft
import FourierSchur.PulseCircuits.FlexRequest

-- Digital Pulse Edge TM Route Insert Rate Dense
section

/-! Polynomial overhead and the sum of squared tensor dimensions in the dense branch of (7.1). -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

variable {S T J P B' Q : ℕ → ℕ} {A₀ : ℕ → Bool}

namespace Inline
open Echo.Local (trigger selected)
open Binary.Order (ordered tensor)
open Ma (front conjugate preserved)
open SmallUniform (widen_length)

variable {Y : ℕ → ℕ} {Z : ∀ z, Circuit (Y z)}

open Binary.Order (outSize ordered_length inletCount at_request cell)
open Binary.Requests (loader index)
open Echo (inverse_order physical_solves slack_two)
open Echo.Local (controls)
open Arithmetic (digits)

namespace Rates
open SmallUniform (stableCost sortSteps packedSize answerCost historyCost archiveCost
  recentCost scanCost reportWidth exactCost incrementCost)
open GroupWire (span)
open PulseGrid (loadAllowance shiftAllowance)
open Ma (routeBill rowBill budget)
open GroupFlat (scratch half)
variable {R₀ : ℕ}

open Schedule (target scale threshold limits)
open PulseGrid (clockDepth)
variable {a : ℝ} {L₀ c₀ D₀ : ℕ}

def overhead (c : ℕ) : Polynomial ℕ :=
  (1+8*(Polynomial.X^degree c)^2)*cubic.comp (Polynomial.X^2)
def weight (c : ℕ) : Polynomial ℕ := 4*(2+0)*30*(2*Polynomial.X^degree c)*(Polynomial.X^degree c)^2

theorem overhead_eval (L c : ℕ) :
    (overhead c).eval L = (1+8*(L^degree c)^2)*cubic.eval (L^2) := by
  simp [overhead,Polynomial.eval_comp]

theorem weight_eval (L c : ℕ) :
    (weight c).eval L = 4*(2+0)*30*repeats L (degree c)*(L^degree c)^2 := by
  simp [weight,PulseCompact.repeats_exact]

theorem bits_squared (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ (L₀:ℝ))
    (hl : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ (L₀:ℝ)) :
    4*(digits A C L₀+1) ≤ L₀^2 := by
  have hp := precision_upper (by linarith : 0 < A+2) (by linarith : 0 < C) hL
  rw [Nat.cast_add,Nat.cast_ofNat] at hp
  have hs : 4*((A+2+4*C+2)/Real.log 2 + 4) ≤ (L₀:ℝ) := by linarith
  have hz := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg L₀)
  unfold digits
  exact_mod_cast (show 4*((precision (A+2) C L₀:ℝ)+1) ≤ (L₀:ℝ)^2 by linarith)

theorem dense_weight (hg : g = Moments.groupCount K (bits L₀ c₀ D₀))
    (hr : r = Moments.groupSize K (bits L₀ c₀ D₀)) (hs : 2^bits L₀ c₀ D₀ ≤ K) :
    let q := repeats L₀ (degree c₀)
    let b := capacity r L₀ c₀
    30*(g*q)*b^2 ≤ K*(weight c₀).eval L₀ := by
  intro q b
  have hv := Moments.pulse_call_weight K (bits L₀ c₀ D₀) 0 (L₀^degree c₀) 30 q
  rw [Moments.slots,if_pos hs,← hg,← hr] at hv
  rw [weight_eval]
  unfold b capacity
  exact le_trans (le_of_eq (by ring : 30*(g*q)*(2*r*L₀^degree c₀)^2 =
    30*q*g*(2*r*L₀^degree c₀)^2)) hv

end Rates

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Insert Rate Bill
section

/-! Evaluation of the real circuit ledger at the clock chosen for the Appendix H trajectory. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

variable {S T J P B' Q : ℕ → ℕ} {A₀ : ℕ → Bool}

namespace Inline
open Echo.Local (trigger selected)
open Binary.Order (ordered tensor)
open Ma (front conjugate preserved)
open SmallUniform (widen_length)

variable {Y : ℕ → ℕ} {Z : ∀ z, Circuit (Y z)}

open Binary.Order (outSize ordered_length inletCount at_request cell)
open Binary.Requests (loader index)
open Echo (inverse_order physical_solves slack_two)
open Echo.Local (controls)
open Arithmetic (digits)

namespace Rates
open SmallUniform (stableCost sortSteps packedSize answerCost historyCost archiveCost
  recentCost scanCost reportWidth exactCost incrementCost)
open GroupWire (span)
open PulseGrid (loadAllowance shiftAllowance)
open Ma (routeBill rowBill budget)
open GroupFlat (scratch half)
variable {R₀ : ℕ}

open Schedule (target scale threshold limits)
open PulseGrid (clockDepth)
variable {a : ℝ} {L₀ c₀ D₀ : ℕ}

theorem dense_expense
    (hg : 2^p = Moments.groupCount K (bits L₀ c₀ D₀))
    (hr : 2^w = Moments.groupSize K (bits L₀ c₀ D₀))
    (hL : 240 ≤ L₀) (ha : (power c₀:ℝ) ≤ a) (hD : (D₀:ℝ) ≤ Real.exp (a*L₀))
    (hA : 0 < A) (hu : Schedule.threshold a A c₀ ≤ L₀) (hK : (K:ℝ) ≤ Real.exp (a*L₀))
    (hs : 2^bits L₀ c₀ D₀ ≤ K) (hk : k ≤ K) (v : Bool) :
    expense k K p w (capacity (2^w) L₀ c₀) (clockDepth a (target a A) L₀ c₀) v ≤
      K*(overhead c₀).eval L₀ := by
  let d := clockDepth a (target a A) L₀ c₀
  let b := capacity (2^w) L₀ c₀
  obtain ⟨hp,hc,hL₀,hb,_,_,_,hb',_⟩ := limits hg hr hL ha hD hA hu
  have he := (Arithmetic.bits_control (by linarith : 0 < target a A+1) hc hL₀).2.1
  have hl : Real.exp ((a+1)*L₀) ≤ Real.exp (Schedule.scale a c₀*L₀) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by unfold Schedule.scale; linarith [Nat.cast_nonneg (α:=ℝ) (degree c₀)]) (by positivity))
  have ha' : Real.exp (a*L₀) ≤ Real.exp ((a+1)*L₀) := by
    apply Real.exp_le_exp.mpr
    linarith [Nat.cast_nonneg (α:=ℝ) L₀]
  have hK' : K ≤ 2^d := by exact_mod_cast hK.trans (ha'.trans (hl.trans he))
  have hgr := (chosen_regime hL ha hD hg hr).2.1
  have hg' : 2^p ≤ 2^d := by
    have hv : (2^p)*(2^w) ≤ 2^d := by exact_mod_cast hgr.trans (hl.trans he)
    exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^w)).trans hv
  have hb₀ : 2^w ≤ b := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    (capacity_room _ hL c₀)
  have hd : 4*(d+1) ≤ L₀^2 :=
    bits_squared (by linarith : 0 < target a A+1) hc hL₀ hu
  have hz := (Nat.add_le_add_right hk _).trans (PulseSlot.dense_slots hg hr hs)
  refine (width_bound hk hK' hg' hb₀ (by omega) hb' v).trans ?_
  rw [overhead_eval,← Nat.mul_assoc K]
  exact Nat.mul_le_mul hz (SmallCost.eval_mono _ hd)

end Rates

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Insert Rate Calls
section

/-! The physical forward and adjoint lists satisfy all three per-pulse resource inequalities of (7.1) in the dense regime, with explicit polynomials. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

variable {S T J P B' Q : ℕ → ℕ} {A₀ : ℕ → Bool}

namespace Inline
open Echo.Local (trigger selected)
open Binary.Order (ordered tensor)
open Ma (front conjugate preserved)
open SmallUniform (widen_length)

variable {Y : ℕ → ℕ} {Z : ∀ z, Circuit (Y z)}

open Binary.Order (outSize ordered_length inletCount at_request cell)
open Binary.Requests (loader index)
open Echo (inverse_order physical_solves slack_two)
open Echo.Local (controls)
open Arithmetic (digits)

namespace Rates
open SmallUniform (stableCost sortSteps packedSize answerCost historyCost archiveCost
  recentCost scanCost reportWidth exactCost incrementCost)
open GroupWire (span)
open PulseGrid (loadAllowance shiftAllowance)
open Ma (routeBill rowBill budget)
open GroupFlat (scratch half)
variable {R₀ : ℕ}

open Schedule (target scale threshold limits)
open PulseGrid (clockDepth)
variable {a : ℝ} {L₀ c₀ D₀ : ℕ}

def Measured (K D L c b J : ℕ) (T : Circuit N) (V : Circuit n) : Prop :=
  Trace (trigger T) V J ∧ Trace (dagger (trigger T)) (dagger V) J ∧
  Trace (dagger T) V J ∧ Trace T (dagger V) J ∧
  Trace (selected T) V J ∧ Trace (dagger (selected T)) (dagger V) J ∧
  (∃ t ≤ K*(overhead c).eval L,
    V.length = t+J*(trigger T).length ∧ (dagger V).length = t+J*(trigger T).length) ∧
  (trigger T).length ≤ 30*T.length ∧
  V.length ≤ K*(overhead c).eval L + 30*J*T.length ∧
  30*J*b^2 ≤ K*(weight c).eval L ∧ D*b ≤ 4*max D K*L^degree c

theorem dense
    (hg : 2^p = Moments.groupCount K (bits L₀ c₀ D₀))
    (hr : 2^w = Moments.groupSize K (bits L₀ c₀ D₀))
    (hL : 240 ≤ L₀) (ha : (power c₀:ℝ) ≤ a) (hD : (D₀:ℝ) ≤ Real.exp (a*L₀))
    (hA : 0 < A) (hu : Schedule.threshold a A c₀ ≤ L₀) (hK : (K:ℝ) ≤ Real.exp (a*L₀))
    (hs : 2^bits L₀ c₀ D₀ ≤ K) (hk : k ≤ K) (l : ℕ) (T : Circuit N) (v u y : Bool) :
    let d := clockDepth a (target a A) L₀ c₀
    let b := capacity (2^w) L₀ c₀
    let q := repeats L₀ (degree c₀)
    Measured K D₀ L₀ c₀ b (2^p*q) T (circuit k l K p w b q d T v u y) := by
  intro d b q
  have h₀ := dense_expense hg hr hL ha hD hA hu hK hs hk v
  have h₁ := dense_weight hg hr hs
  have h₂ := PulseSlot.largest hr (padded_size hL ha hD).1
  obtain ⟨hp,hc,hL₀,_,hq,_,_,_,_⟩ := limits hg hr hL ha hD hA hu
  have hd : 0 < d := (Arithmetic.bits_control (by linarith : 0 < target a A+1) hc hL₀).1
  have h₃ := Inline.cost k l K p (capacity_room (2^w) hL c₀) hq hd T v u y
  have h₄ := Inline.charge k l K p w b q d T v u y
  obtain ⟨t₁,t₂,t₃,t₄,t₅,t₆⟩ := traces k l K p w b q d T v u y
  refine ⟨t₁,t₂,t₃,t₄,t₅,t₆,⟨_,h₃.1.trans h₀,h₄,(dagger_cost _).trans h₄⟩,
    (Echo.Local.trigger_bound T).2,h₃.2.1.trans ?_,h₁,h₂⟩
  exact Nat.add_le_add h₀ (Nat.le_of_eq (by ring))

end Rates

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Insert Schedule Dense Left
section

/-! The first-word implementation at the H.3 clock: physical printer, error on arbitrary retained references, and all three weighted charges. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

variable {S T J P B' Q : ℕ → ℕ} {A₀ : ℕ → Bool}

namespace Inline
open Echo.Local (trigger selected)
open Binary.Order (ordered tensor)
open Ma (front conjugate preserved)
open SmallUniform (widen_length)

variable {Y : ℕ → ℕ} {Z : ∀ z, Circuit (Y z)}

open Binary.Order (outSize ordered_length inletCount at_request cell)
open Binary.Requests (loader index)
open Echo (inverse_order physical_solves slack_two)
open Echo.Local (controls)
open Arithmetic (digits)

namespace Schedule
open PulseGrid (clockDepth basisLoss reference_error)
open Real (sqrt exp)
open PulseCoordinate (failed)
open scoped Real
universe ι
variable {I : Type ι} {L₀ c₀ D₀ : ℕ} {a α β : ℝ}

set_option maxHeartbeats 1200000 in
theorem denseLeft
    (hg : (2^p) = Moments.groupCount K (bits L₀ c₀ D₀)) (hr : (2^w) = Moments.groupSize K (bits L₀ c₀ D₀))
    (dual : Bool) (dist : Haar.Design ((2^p)*(2^w))) (x : I → States k l (2^p) (2^w))
    (seq : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hL : 240 ≤ L₀) (ha : (power c₀:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L₀)
    (hD : (D₀:ℝ) ≤ exp (a*L₀)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero ((2^p)*(2^w)) := chosen_nonzero hg hr
          dist.Good (4*HaarFinalParam.cut L₀ c₀) (exp (-(C*HaarFinalParam.cut L₀ c₀*L₀))))
    (hh : h+1 ≤ cap L₀ c₀) (hk : k ≤ (2^p)*(2^w)*(2^w)) (hk' : l ≤ (2^p)*(2^w)*(2^w))
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h+1, |time i| ≤ duration L₀ c₀)
    (u : Bool) (hA : 0 < A) (hβ : exp (target a A+4*(a+1)) ≤ L₀)
    (hu : threshold a A c₀ ≤ L₀)
    (hK : 0 < K) (hk₀ : k ≤ K) (hl₀ : l ≤ K)
    (hK' : (K:ℝ) ≤ exp (a*L₀)) (hslots : 2^bits L₀ c₀ D₀ ≤ K)
    (hy : (seq h).1 = false) :
    let op := chosen (2^w) (chosen_count hg) dual
    let P := op (seq h)
    let d := clockDepth a (target a A) L₀ c₀
    let q := repeats L₀ (degree c₀)
    let b := capacity (2^w) L₀ c₀
    let hb : 2 ≤ b := capacity_two hL c₀
    let E := PulseSlot.header dual (seq h) (clockWord (ticks d) (time h))
    let V := full k l K p w q d hb (seq h).2.1 u P.momentum
    let f := fun j i z => sampleLeft K b q d (extra hb d) E u
      (state dual dist x (op ∘ seq) time j i z)
    Rates.Measured K D₀ L₀ c₀ b (2^p*q) (Deploy.table hb d) V ∧
    Issued k l K p w q d hb (seq h).2.1 u P.momentum ∧
      Compared V (f h) (f (h+1)) (exp (-(A*L₀))) := by
  intro op P d q b hb E V f
  have he := binaryLeft hg hr dual dist x seq time hL ha hl hD hC hd hh hk hk' hx ht
    u hA hβ hu hK hk₀ hl₀ hy
  have hh₀ := Rates.dense hg hr hL ha hD hA hu hK' hslots hk₀ l
    (Deploy.table hb d) (seq h).2.1 u P.momentum
  dsimp only at hh₀
  unfold d at hh₀
  rw [direct] at hh₀
  exact ⟨hh₀,he⟩

end Schedule

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Insert Schedule Dense Right
section

/-! The second-word implementation at the H.3 clock with both signs of the physical representation, exponential trajectory error and all three weighted charges. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

variable {S T J P B' Q : ℕ → ℕ} {A₀ : ℕ → Bool}

namespace Inline
open Echo.Local (trigger selected)
open Binary.Order (ordered tensor)
open Ma (front conjugate preserved)
open SmallUniform (widen_length)

variable {Y : ℕ → ℕ} {Z : ∀ z, Circuit (Y z)}

open Binary.Order (outSize ordered_length inletCount at_request cell)
open Binary.Requests (loader index)
open Echo (inverse_order physical_solves slack_two)
open Echo.Local (controls)
open Arithmetic (digits)

namespace Schedule
open PulseGrid (clockDepth basisLoss reference_error)
open Real (sqrt exp)
open PulseCoordinate (failed)
open scoped Real
universe ι
variable {I : Type ι} {L₀ c₀ D₀ : ℕ} {a α β : ℝ}

set_option maxHeartbeats 1200000 in
theorem denseRight
    (hg : (2^p) = Moments.groupCount K (bits L₀ c₀ D₀)) (hr : (2^w) = Moments.groupSize K (bits L₀ c₀ D₀))
    (dual : Bool) (dist : Haar.Design ((2^p)*(2^w))) (x : I → States k l (2^p) (2^w))
    (seq : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hL : 240 ≤ L₀) (ha : (power c₀:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L₀)
    (hD : (D₀:ℝ) ≤ exp (a*L₀)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero ((2^p)*(2^w)) := chosen_nonzero hg hr
          dist.Good (4*HaarFinalParam.cut L₀ c₀) (exp (-(C*HaarFinalParam.cut L₀ c₀*L₀))))
    (hh : h+1 ≤ cap L₀ c₀) (hk : k ≤ (2^p)*(2^w)*(2^w)) (hk' : l ≤ (2^p)*(2^w)*(2^w))
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h+1, |time i| ≤ duration L₀ c₀)
    (u : Bool) (hA : 0 < A) (hβ : exp (target a A+4*(a+1)) ≤ L₀)
    (hu : threshold a A c₀ ≤ L₀)
    (hK : 0 < K) (hk₀ : k ≤ K) (hl₀ : l ≤ K)
    (hK' : (K:ℝ) ≤ exp (a*L₀)) (hslots : 2^bits L₀ c₀ D₀ ≤ K)
    (hy : (seq h).1 = true) :
    let op := chosen (2^w) (chosen_count hg) dual
    let P := op (seq h)
    let d := clockDepth a (target a A) L₀ c₀
    let q := repeats L₀ (degree c₀)
    let b := capacity (2^w) L₀ c₀
    let hb : 2 ≤ b := capacity_two hL c₀
    let E := PulseSlot.header dual (seq h) (clockWord (ticks d) (time h))
    let V := full l k K p w q d hb (seq h).2.1 u P.momentum
    let f := fun j i z => sampleRight K b q d (extra hb d) E u
      (state dual dist x (op ∘ seq) time j i z)
    Rates.Measured K D₀ L₀ c₀ b (2^p*q) (Deploy.table hb d) V ∧
    Issued l k K p w q d hb (seq h).2.1 u P.momentum ∧
      Compared V (f h) (f (h+1)) (exp (-(A*L₀))) := by
  intro op P d q b hb E V f
  have he := binaryRight hg hr dual dist x seq time hL ha hl hD hC hd hh hk hk' hx ht
    u hA hβ hu hK hk₀ hl₀ hy
  have hh₀ := Rates.dense hg hr hL ha hD hA hu hK' hslots hl₀ k
    (Deploy.table hb d) (seq h).2.1 u P.momentum
  dsimp only at hh₀
  unfold d at hh₀
  rw [direct] at hh₀
  exact ⟨hh₀,he⟩

end Schedule

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Book Sort
section

/-! Sparse group storage for K < s. Stable record sorting on a table of physical key and oscillator registers. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

def labels (n m p b : ℕ) (X Y : DataBank) :=
  keyBank b m (stableBank n m (p+1) b X Y)
def digits (n m p b : ℕ) (X Y : DataBank) :=
  stableBank n m (p+1) b X Y

theorem sort_ready (h : ReadyRows n (p+1) b m X Y) :
    ReadyRows (n+stableCost m (p+1) b) (p+1) b m (labels n m p b X Y) (digits n m p b X Y) := by
  have hs := stable_before h
  constructor
  · intro i hi j hj
    exact hs i hi _ (by unfold packedSize; omega : b+(SmallValid.bits (m+1)+j) < _)
  · intro i hi j hj
    exact hs i hi j (by unfold packedSize; omega)

theorem sort_run (ht : RecordInputs v t X Y)
    (h : Runs n (stableCost m (p+1) b) (stableRows n m (p+1) b X Y) v) :
    RecordInputs v (PulseSparse.sort t) (labels n m p b X Y) (digits n m p b X Y) := by
  obtain ⟨σ,hs,hv,_,_⟩ := stable_output ht h
  intro i
  have h₁ : PulseSparse.sort t i = t (σ i) := by
    rw [PulseSparse.sort,hs i,RoutingRecord.tag,dif_pos (σ i).isLt]
    rfl
  rw [h₁]
  exact ⟨(hv i).2.2,(hv i).1⟩

theorem labels_fast (hn : Fast L) (hm : Fast M) (hp : Fast P) (hb : Fast W)
    (hX : BinaryBank F) (hY : BinaryBank G) :
    BinaryBank (fun u => labels (L u) (M u) (P u) (W u) (F u) (G u)) :=
  keyBank_fast hb hm (stableBank_fast hn hm (fadd hp (fast_const 1)) hb hX hY)

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Pair
section

/-! Multiplex a complete key and its associated oscillator packet in a single ordered NAND program. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

def stride (p b : ℕ) := 4*(p+1)+4*b
def put (n p c : ℕ) (x y l r : ℕ → ℕ) :=
  concatAt (4*(p+1)) (moveRows n c x l) (moveRows (n+4*(p+1)) c y r)

theorem put_safe (hc : c < n) (hx : SmallUniform.Accepts n (p+1) x) (hy : SmallUniform.Accepts n b y)
    (hl : SmallUniform.Accepts n (p+1) l) (hr : SmallUniform.Accepts n b r) :
    Live n (stride p b) (put n p c x y l r) :=
  concat_safe (move_safe hx hl hc)
    (move_safe (hy.weaken (Nat.le_add_right _ _)) (hr.weaken (Nat.le_add_right _ _))
      (hc.trans_le (Nat.le_add_right _ _)))

theorem put_before (n p b : ℕ) :
    SmallUniform.Accepts (n+stride p b) (p+1) (moved n) ∧
    SmallUniform.Accepts (n+stride p b) b (moved (n+4*(p+1))) := by
  rw [stride,← Nat.add_assoc]
  exact ⟨(moved_before _ _).weaken (Nat.le_add_right _ _),moved_before _ _⟩

def Written (v : ℕ → Bool) (x y : ℕ → ℕ) (d : Row p b) :=
  Encodes v (p+1) x d.1.val ∧ Encodes v b y d.2.val

theorem put_run {a e : Row p b} (h : Runs n (stride p b) (put n p c x y l r) v)
    (ha : Written v x y a) (he : Written v l r e) :
    Written v (moved n) (moved (n+4*(p+1))) (if v c then a else e) := by
  obtain ⟨h₁,h₂⟩ := concat_run h
  have h₃ := move_result h₁ ha.1 he.1
  have h₄ := move_result h₂ ha.2 he.2
  cases hv : v c <;> simp only [hv,Bool.false_eq_true,if_false,if_true] at h₃ h₄ ⊢ <;>
    exact ⟨h₃,h₄⟩

theorem stride_fast (hp : Fast P) (hb : Fast W) : Fast (fun u => stride (P u) (W u)) :=
  fadd (fmul (fast_const 4) (fadd hp (fast_const 1))) (fmul (fast_const 4) hb)

theorem put_fast (hn : Fast L) (hp : Fast P) (hc : Fast C) (hx : TableBits U)
    (hy : TableBits V) (hl : TableBits S) (hr : TableBits T) :
    TableRows (fun u => put (L u) (P u) (C u) (U u) (V u) (S u) (T u)) := by
  intro i hi
  have h := fmul (fast_const 4) (fadd hp (fast_const 1))
  exact concat_fast h (fun hj => move_fast hn hc hx hl hj)
    (fun hj => move_fast (fadd hn h) hc hy hr hj) hi

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Screen
section

/-! Adjacent comparisons drop repeated addresses. The same circuit pattern with a zero comparison deletes vacuum words. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

def chunk (p b w : ℕ) := 1+7*w+stride p b
def check (n w : ℕ) (f : Bool) (z : ℕ) := if f then z+1 else n+7*w
def filterRow (n z p w : ℕ) (f : Bool) (x y l r : ℕ → ℕ) :=
  concatAt (1+7*w) (compareRows n l r)
    (put (n+(1+7*w)) p (check n w f z) x y (marker z p 0) (fixedWord z 0))

theorem safe_row {f : Bool} (hz : z+2 ≤ n) (hx : SmallUniform.Accepts n (p+1) x) (hy : SmallUniform.Accepts n b y)
    (hl : SmallUniform.Accepts n w l) (hr : SmallUniform.Accepts n w r) :
    Live n (chunk p b w) (filterRow n z p w f x y l r) := by
  have h : n ≤ n+(1+7*w) := Nat.le_add_right _ _
  exact concat_safe (compare_safe hl hr)
    (put_safe (by unfold check; split <;> omega) (hx.weaken h) (hy.weaken h)
      ((marker_ready z p 1 0 (by decide)).weaken (hz.trans h))
      ((fixedWord_safe _ _ _).weaken (hz.trans h)))

theorem filter_action {f : Bool} {α β : Word w} {e : Row p b}
    (h : Runs n (chunk p b w) (filterRow n z p w f x y l r) v)
    (hz : FixedPair v z) (he : Written v x y e)
    (hl : Encodes v w l α.val) (hr : Encodes v w r β.val) :
    let j := n+(1+7*w)
    Written v (moved j) (moved (j+4*(p+1)))
      (if (if f then true else decide (α < β)) then e else PulseSparse.blank p b) := by
  intro j
  obtain ⟨h₁,h₂⟩ := concat_run h
  have h₃ := compare_result h₁ hl hr α.isLt β.isLt
  have h₄ : v (check n w f z) = if f then true else decide (α < β) := by
    unfold check
    split
    · exact hz.2
    · simpa only [Fin.lt_def] using h₃
  have hb : Written v (marker z p 0) (fixedWord z 0) (PulseSparse.blank p b) :=
    ⟨marker_read hz 1 p ⟨0,by decide⟩,fixedWord_run hz 0 b⟩
  have ha := put_run h₂ he hb
  rw [h₄] at ha
  exact ha

def screen (n z p b w : ℕ) (f : ℕ → Bool) (X Y A B : DataBank) :=
  tile (chunk p b w) fun i =>
    filterRow (n+chunk p b w*i) z p w (f i) (X i) (Y i) (A i) (B i)
def base (n p b w i : ℕ) := n+chunk p b w*i+(1+7*w)
def outX (n p b w : ℕ) : DataBank := fun i => moved (base n p b w i)
def outY (n p b w : ℕ) : DataBank := fun i => moved (base n p b w i+4*(p+1))

theorem screen_safe (hz : z+2 ≤ n) (h : ReadyRows n (p+1) b m X Y)
    (ha : Available n m w A) (hb : Available n m w B) :
    Live n (chunk p b w*m) (screen n z p b w f X Y A B) := by
  apply tile_safe
  intro i hi
  have h₁ := Nat.le_add_right n (chunk p b w*i)
  exact safe_row (hz.trans h₁) ((h.1 i hi).weaken h₁) ((h.2 i hi).weaken h₁)
    ((ha i hi).weaken h₁) ((hb i hi).weaken h₁)

theorem screen_ready (n m p b w : ℕ) :
    ReadyRows (n+chunk p b w*m) (p+1) b m (outX n p b w) (outY n p b w) := by
  have he (i : ℕ) (hi : i < m) : base n p b w i+stride p b ≤ n+chunk p b w*m := by
    have ht := Nat.mul_le_mul_left (chunk p b w) (show i+1 ≤ m from hi)
    rw [Nat.mul_succ] at ht
    unfold base chunk
    unfold chunk at ht
    omega
  exact ⟨fun i hi => (put_before _ _ _).1.weaken (he i hi),
    fun i hi => (put_before _ _ _).2.weaken (he i hi)⟩

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Expanded Scan
section

/-! The sparse scan uses the original dyadic sample, while its physical clock has extra low-order zero bits. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

open PulseSparseSample (comparison ReferenceError atStep)
open HaarFinalParam HaarQuadrature
universe ι
variable {L c D h J u : ℕ} {A C : ℝ}

theorem expanded_reference {d : ℕ} (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L c D)) (hr : 1 = Moments.groupSize K (bits L c D))
    (hrb : 2*1 ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K 1 b κ τ ≤ J) (W₀ : Circuit J) (ha : PulseCompact.Program.Expanded.estimate.{ι} d hg hr hrb hb hw W₀ A C)
    (f : rowWidth k m b 0 κ τ ≤ M) (g : rowWidth l m b 0 κ τ ≤ N)
    (U : Circuit M) (V : Circuit N)
    (hf : faithful (k:=k) (m:=m) (w:=0) hrb hb hw W₀ f U) (hf' : noCross f U)
    (hg' : faithful (k:=l) (m:=m) (w:=0) hrb hb hw W₀ g V) (hg'' : noCross g V)
    {I : Type ι} (dual : Bool) (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1)
    (y : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hd : letI : NeZero (2^p*1) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ HaarFinalParam.cap L c) (hk' : k ≤ 2^p*1*1) (hl' : l ≤ 2^p*1*1)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |time i| ≤ duration L c)
    (sample : ℝ) (hs : PulseCompact.Program.Expanded.Represents d sample (time h)) :
    let v := atStep dual dist x y time h
    let op := chosen 1 (chosen_count hg) dual (y h)
    let T := groupedPulse k l op b (time h)
    CoherentBound (fun i z => comparison (m:=m) (B:=b^2) (κ:=κ) (τ:=τ) (k:=k) (l:=l)
      p K f g U V dual (y h) (clockWord τ sample) (v i z) (T (v i z)))
      ((2:ℝ)^p * Real.exp (-(A*L))) := by
  intro v op T
  have hhcost := fun (j : Word p) (as : List (Word p)) => ha (k:=k) (l:=l) (h:=h) dual dist x y time hd hh hk' hl' hx ht
    (y h) j sample (time h) as hk hl hs
  rw [← neg_mul,show (2:ℝ)^p = ((2^p:ℕ):ℝ) by simp]
  cases hy : (y h).1
  · obtain ⟨B,_,hb'⟩ := PulseSparsePlace.control U
    simp only [compareLeft (k:=k) (l:=l) (p:=p) (b:=b) (κ:=κ) (m:=m) (τ:=τ) K f g U V B hb' (chosen_count hg) dual (y h) hy]
    exact scanLeft (k:=k) (l:=l) (p:=p) (τ:=τ) (b:=b) (m:=m) (κ:=κ) hm hk hl hrb hb hw W₀ f U hf B hb' hf'
      (chosen_count hg) dual (y h) hy v sample (time h) _ hhcost
  · obtain ⟨B,_,hb'⟩ := PulseSparsePlace.control V
    simp only [compareRight (k:=k) (l:=l) (p:=p) (b:=b) (κ:=κ) (m:=m) (τ:=τ) K f g U V B hb' (chosen_count hg) dual (y h) hy]
    exact scanRight (k:=k) (l:=l) (p:=p) (τ:=τ) (b:=b) (m:=m) (κ:=κ) hm hk hl hrb hb hw W₀ g V hg' B hb' hg''
      (chosen_count hg) dual (y h) hy v sample (time h) _ hhcost
end FourierSchur.PulseSlot.Playback

end
end

-- Digital Pulse Edge TM Book Screen TM
section

/-! Binary generation of the local tests, output-word addresses and all elementary comparison rows. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

theorem first_fast (hn : Fast L) (hw : Fast D) :
    Fast (fun u => L u + (1+7*D u)) :=
  fadd hn (fadd (fast_const 1) (fmul (fast_const 7) hw))

theorem chunk_fast (hp : Fast P) (hb : Fast W) (hw : Fast D) :
    Fast (fun u => chunk (P u) (W u) (D u)) :=
  fadd (fadd (fast_const 1) (fmul (fast_const 7) hw)) (stride_fast hp hb)

theorem filter_fast {g : ℕ → Bool} (hn : Fast L) (hz : Fast K)
    (hp : Fast P) (hw : Fast D) (hf : Fast g)
    (hx : TableBits U) (hy : TableBits V) (ha : TableBits S) (hb : TableBits T) :
    TableRows (fun u => filterRow (L u) (K u) (P u) (D u) (g u) (U u) (V u) (S u) (T u)) := by
  have hc : Fast (fun u => check (L u) (D u) (g u) (K u)) :=
    hf.branch (fadd hz (fast_const 1)) (fadd hn (fmul (fast_const 7) hw))
  intro i hi
  exact concat_fast (fadd (fast_const 1) (fmul (fast_const 7) hw))
    (fun hj => compare_fast hn ha hb hj) (put_fast (first_fast hn hw) hp hc hx hy
      (marker_fast hz hp (fast_const 0)) (fixedWord_fast hz (fast_const 0))) hi

theorem screen_fast (hn : Fast L) (hz : Fast K) (hp : Fast P) (hb : Fast W) (hw : Fast D)
    (hf : Fast f) (hx : BinaryBank F) (hy : BinaryBank G)
    (ha : BinaryBank H) (he : BinaryBank H') :
    TableRows (fun u => screen (L u) (K u) (P u) (W u) (D u) f (F u) (G u) (H u) (H' u)) := by
  intro i hi
  have h := chunk_fast hp hb hw
  apply tile_fast (f:=fun u j => filterRow (L u+chunk (P u) (W u) (D u)*j)
    (K u) (P u) (D u) (f j) (F u j) (G u j) (H u j) (H' u j)) h hi
  intro j r hj hr
  exact filter_fast (fadd hn (fmul h hj)) hz hp hw (hf.comp hj)
    (hx hj) (hy hj) (ha hj) (he hj) hr

theorem addr_fast (hn : Fast L) (hp : Fast P) (hb : Fast W) (hw : Fast D) (hi : Fast I) :
    Fast (fun u => base (L u) (P u) (W u) (D u) (I u)) :=
  first_fast (fadd hn (fmul (chunk_fast hp hb hw) hi)) hw

theorem filtered_fast (hn : Fast L) (hp : Fast P) (hb : Fast W) (hw : Fast D) :
    BinaryBank (fun u => outX (L u) (P u) (W u) (D u)) ∧
    BinaryBank (fun u => outY (L u) (P u) (W u) (D u)) :=
  ⟨fun {_} hi {_} hj => moved_fast (addr_fast hn hp hb hw hi) hj,fun {_} hi {_} hj =>
    moved_fast (fadd (addr_fast hn hp hb hw hi) (fmul (fast_const 4)
      (fadd hp (fast_const 1)))) hj⟩

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Retain
section

/-! The comparator program implements the exact deletion and deduplication functions from the sparse representation. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

def prior (X : DataBank) : DataBank := fun i => X (i-1)
def init (i : ℕ) : Bool := decide (i = 0)
def keep (n z p b : ℕ) (X Y : DataBank) := screen n z p b (p+1) init X Y (prior X) X
def drop (n z p b : ℕ) (X Y : DataBank) :=
  screen n z p b b (fun _ => false) X Y (fun _ => fixedWord z 0) Y

theorem keep_safe (hz : z+2 ≤ n) (h : ReadyRows n (p+1) b m X Y) :
    Live n (chunk p b (p+1)*m) (keep n z p b X Y) :=
  screen_safe hz h (fun i hi => h.1 (i-1) (by omega)) h.1

theorem drop_safe (hz : z+2 ≤ n) (h : ReadyRows n (p+1) b m X Y) :
    Live n (chunk p b b*m) (drop n z p b X Y) :=
  screen_safe hz h (fun _ _ => (fixedWord_safe _ _ _).weaken hz) h.2

theorem keep_run (hz : FixedPair v z) (ht : RecordInputs v t X Y)
    (h : Runs n (chunk p b (p+1)*m) (keep n z p b X Y) v) :
    RecordInputs v (PulseSparse.clean t) (outX n p b (p+1)) (outY n p b (p+1)) := by
  intro i
  let j : Fin m := ⟨i.val-1,by omega⟩
  have hv := filter_action (α:=(t j).1) (β:=(t i).1) (e:=t i)
    (tile_run h i.val i.isLt) hz (ht i) (ht j).1 (ht i).1
  have he : (if init i.val then true else decide ((t j).1 < (t i).1)) = PulseSparse.fresh t i := by
    by_cases hi : i.val = 0 <;> simp [PulseSparse.fresh,j,init,hi]
  dsimp only at hv
  rw [he] at hv
  exact hv

theorem drop_run (hz : FixedPair v z) (ht : RecordInputs v t X Y)
    (h : Runs n (chunk p b b*m) (drop n z p b X Y) v) :
    RecordInputs v (PulseSparse.dropZero t) (outX n p b b) (outY n p b b) := by
  intro i
  exact filter_action (α:=(0 : Word b)) (β:=(t i).2) (e:=t i)
    (tile_run h i.val i.isLt) hz (ht i) (fixedWord_run hz 0 b) (ht i).2

theorem keep_fast (hn : Fast L) (hz : Fast K) (hp : Fast P) (hb : Fast W)
    (hx : BinaryBank F) (hy : BinaryBank G) :
    TableRows (fun u => keep (L u) (K u) (P u) (W u) (F u) (G u)) :=
  screen_fast hn hz hp hb (fadd hp (fast_const 1))
    (nat_eq.comp (fast_id.pair (fast_const 0))) hx hy
    (fun {_} hi => hx (nat_sub.comp (hi.pair (fast_const 1)))) hx

theorem drop_fast (hn : Fast L) (hz : Fast K) (hp : Fast P) (hb : Fast W)
    (hx : BinaryBank F) (hy : BinaryBank G) :
    TableRows (fun u => drop (L u) (K u) (P u) (W u) (F u) (G u)) := by
  unfold drop
  exact screen_fast (f:=fun _ => false) (H:=fun u _ => fixedWord (K u) 0)
    hn hz hp hb hb (fast_const false) hx hy (GroupQuery.empty_fast hz) hy

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Merge
section

/-! Routed requests supply keys of new vacuum rows after all existing records, including collisions with occupied addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

theorem merge_ready (h : ReadyRows n (p+1) b m X Y) (ha : Available n k (p+1) A) :
    ReadyRows (n+2) (p+1) b (m+k) (mixBanks m X A) (recordBits n m Y) := by
  constructor
  · exact fun i hi => (mixBanks_ready h.1 ha i hi).weaken (Nat.le_add_right _ _)
  · apply mixBanks_ready (m:=m) (k:=k)
    · exact fun i hi => (h.2 i hi).weaken (Nat.le_add_right _ _)
    · exact fun _ _ => fixedWord_safe _ _ _

theorem merge_run (hz : FixedPair v n) (ht : RecordInputs v t X Y)
    (hq : values v A (PulseSparse.codeQ q)) :
    RecordInputs v (PulseSparse.join t q) (mixBanks m X A) (recordBits n m Y) := by
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [PulseSparse.join,Fin.append_left,recordBits,mixBanks,Fin.val_castAdd,if_pos i.isLt]
    exact ht i
  | right i =>
    simp only [PulseSparse.join,Fin.append_right,recordBits,mixBanks,Fin.val_natAdd,
      if_neg (Nat.not_lt.mpr (Nat.le_add_right m i.val)),Nat.add_sub_cancel_left]
    exact ⟨hq i,fixedWord_run hz 0 b⟩

def enterCost (m k p b : ℕ) := 2+stableCost (m+k) (p+1) b
def enter (n m k p b : ℕ) (X Y A : DataBank) :=
  concatAt 2 firstPair (stableRows (n+2) (m+k) (p+1) b (mixBanks m X A) (recordBits n m Y))
def enterX (n m k p b : ℕ) (X Y A : DataBank) :=
  labels (n+2) (m+k) p b (mixBanks m X A) (recordBits n m Y)
def enterY (n m k p b : ℕ) (X Y A : DataBank) :=
  digits (n+2) (m+k) p b (mixBanks m X A) (recordBits n m Y)

theorem enter_safe (h : ReadyRows n (p+1) b m X Y) (ha : Available n k (p+1) A) :
    Live n (enterCost m k p b) (enter n m k p b X Y A) ∧
      ReadyRows (n+enterCost m k p b) (p+1) b (m+k) (enterX n m k p b X Y A)
        (enterY n m k p b X Y A) := by
  have hx := merge_ready h ha
  refine ⟨concat_safe (firstPair_safe _) (stable_safe hx),?_⟩
  rw [enterCost,← Nat.add_assoc]
  exact sort_ready hx

theorem enter_run (ht : RecordInputs v t X Y) (hq : values v A (PulseSparse.codeQ q))
    (h : Runs n (enterCost m k p b) (enter n m k p b X Y A) v) :
    FixedPair v n ∧ RecordInputs v (PulseSparse.sort (PulseSparse.join t q))
      (enterX n m k p b X Y A) (enterY n m k p b X Y A) := by
  obtain ⟨h₁,h₂⟩ := concat_run h
  have hz := firstPair_run h₁
  exact ⟨hz,sort_run (merge_run hz ht hq) h₂⟩

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Finish
section

/-! Last stable sort of the surviving words. Blanks are emitted after all real addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

def finishCost (m p b w : ℕ) := chunk p b w*m + stableCost m (p+1) b
def finish (n m p b w : ℕ) (U : ℕ → Step) :=
  concatAt (chunk p b w*m) U
    (stableRows (n+chunk p b w*m) m (p+1) b (outX n p b w) (outY n p b w))
def lastX (n m p b w : ℕ) :=
  labels (n+chunk p b w*m) m p b (outX n p b w) (outY n p b w)
def lastY (n m p b w : ℕ) :=
  digits (n+chunk p b w*m) m p b (outX n p b w) (outY n p b w)

theorem finish_safe {U : ℕ → Step} (h : Live n (chunk p b w*m) U) :
    Live n (finishCost m p b w) (finish n m p b w U) ∧
    ReadyRows (n+finishCost m p b w) (p+1) b m (lastX n m p b w) (lastY n m p b w) := by
  have hr := screen_ready n m p b w
  refine ⟨concat_safe h (stable_safe hr),?_⟩
  rw [finishCost,← Nat.add_assoc]
  exact sort_ready hr

theorem finish_run {U : ℕ → Step}
    (ht : Runs n (chunk p b w*m) U v → RecordInputs v t (outX n p b w) (outY n p b w))
    (h : Runs n (finishCost m p b w) (finish n m p b w U) v) :
    RecordInputs v (PulseSparse.sort t) (lastX n m p b w) (lastY n m p b w) :=
  sort_run (ht (concat_run h).1) (concat_run h).2

def expandCost (m k p b : ℕ) := enterCost m k p b + finishCost (m+k) p b (p+1)
def expand (n m k p b : ℕ) (X Y A : DataBank) :=
  let z := n+enterCost m k p b
  concatAt (enterCost m k p b) (enter n m k p b X Y A)
    (finish z (m+k) p b (p+1) (keep z n p b (enterX n m k p b X Y A) (enterY n m k p b X Y A)))
def grownX (n m k p b : ℕ) :=
  lastX (n+enterCost m k p b) (m+k) p b (p+1)
def grownY (n m k p b : ℕ) :=
  lastY (n+enterCost m k p b) (m+k) p b (p+1)

theorem expand_safe (ht : ReadyRows n (p+1) b m X Y) (hq : Available n k (p+1) A) :
    Live n (expandCost m k p b) (expand n m k p b X Y A) ∧
    ReadyRows (n+expandCost m k p b) (p+1) b (m+k) (grownX n m k p b) (grownY n m k p b) := by
  obtain ⟨hs,hr⟩ := enter_safe ht hq
  have hh := finish_safe (keep_safe (by unfold enterCost; omega : n+2 ≤ n+enterCost m k p b) hr)
  refine ⟨concat_safe hs hh.1,?_⟩
  rw [expandCost,← Nat.add_assoc]
  exact hh.2

theorem expand_run (ht : RecordInputs v t X Y) (hq : values v A (PulseSparse.codeQ q))
    (h : Runs n (expandCost m k p b) (expand n m k p b X Y A) v) :
    FixedPair v n ∧ RecordInputs v (PulseSparse.expand t q)
      (grownX n m k p b) (grownY n m k p b) := by
  obtain ⟨h₁,h₂⟩ := concat_run h
  obtain ⟨hz,hs⟩ := enter_run ht hq h₁
  exact ⟨hz,finish_run (keep_run hz hs) h₂⟩

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Finish TM
section

/-! Binary addressing for the two sorts and for the deduplication between them. The printer does not need the live addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

theorem finishCost_fast (hm : Fast M) (hp : Fast P) (hb : Fast W) (hw : Fast D) :
    Fast (fun u => finishCost (M u) (P u) (W u) (D u)) :=
  fadd (fmul (chunk_fast hp hb hw) hm) (stableCost_fast hm (fadd hp (fast_const 1)) hb)

theorem finish_fast {U : ℕ → ℕ → Step} (hn : Fast L) (hm : Fast M) (hp : Fast P)
    (hb : Fast W) (hw : Fast D) (hU : TableRows U) :
    TableRows (fun u => finish (L u) (M u) (P u) (W u) (D u) (U u)) := by
  have h := fmul (chunk_fast hp hb hw) hm
  have ha := filtered_fast hn hp hb hw
  intro i hi
  exact concat_fast h hU (stableRows_fast (fadd hn h) hm (fadd hp (fast_const 1))
    hb ha.1 ha.2) hi

theorem last_fast (hn : Fast L) (hm : Fast M) (hp : Fast P)
    (hb : Fast W) (hw : Fast D) :
    BinaryBank (fun u => lastX (L u) (M u) (P u) (W u) (D u)) ∧
    BinaryBank (fun u => lastY (L u) (M u) (P u) (W u) (D u)) := by
  have h := fadd hn (fmul (chunk_fast hp hb hw) hm)
  have ha := filtered_fast hn hp hb hw
  exact ⟨labels_fast h hm hp hb ha.1 ha.2,
    stableBank_fast h hm (fadd hp (fast_const 1)) hb ha.1 ha.2⟩

theorem enterCost_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun u => enterCost (M u) (K u) (P u) (W u)) :=
  fadd (fast_const 2) (stableCost_fast (fadd hm hk) (fadd hp (fast_const 1)) hb)

theorem enter_fast (hn : Fast L) (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W)
    (hx : BinaryBank F) (hy : BinaryBank G) (ha : BinaryBank H) :
    TableRows (fun u => enter (L u) (M u) (K u) (P u) (W u) (F u) (G u) (H u)) ∧
    BinaryBank (fun u => enterX (L u) (M u) (K u) (P u) (W u) (F u) (G u) (H u)) ∧
    BinaryBank (fun u => enterY (L u) (M u) (K u) (P u) (W u) (F u) (G u) (H u)) := by
  have hs := fadd hn (fast_const 2)
  have ht := fadd hm hk
  have hu := fadd hp (fast_const 1)
  refine ⟨?_,labels_fast hs ht hp hb (mixBanks_fast hm hx ha)
    (GroupQuery.data_source_fast hn hm hy),stableBank_fast hs ht hu hb
      (mixBanks_fast hm hx ha) (GroupQuery.data_source_fast hn hm hy)⟩
  intro i hi
  exact concat_fast (fast_const 2) firstPair_fast (stableRows_fast hs ht hu hb
    (mixBanks_fast hm hx ha) (GroupQuery.data_source_fast hn hm hy)) hi

theorem expandCost_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun u => expandCost (M u) (K u) (P u) (W u)) :=
  fadd (enterCost_fast hm hk hp hb)
    (finishCost_fast (fadd hm hk) hp hb (fadd hp (fast_const 1)))

theorem expand_fast (hn : Fast L) (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W)
    (hx : BinaryBank F) (hy : BinaryBank G) (ha : BinaryBank H) :
    TableRows (fun u => expand (L u) (M u) (K u) (P u) (W u) (F u) (G u) (H u)) := by
  have hs := enterCost_fast hm hk hp hb
  have ht := fadd hn hs
  have he := enter_fast hn hm hk hp hb hx hy ha
  intro i hi
  exact concat_fast hs he.1 (finish_fast ht (fadd hm hk) hp hb (fadd hp (fast_const 1))
    (keep_fast ht hn hp hb he.2.1 he.2.2)) hi

theorem grown_fast (hn : Fast L) (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    BinaryBank (fun u => grownX (L u) (M u) (K u) (P u) (W u)) ∧
    BinaryBank (fun u => grownY (L u) (M u) (K u) (P u) (W u)) :=
  last_fast (fadd hn (enterCost_fast hm hk hp hb)) (fadd hm hk) hp hb (fadd hp (fast_const 1))

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Bypass
section

/-! When the expanded directory would overflow, preserve the original words exactly. The empty request list passes through the same comparator. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

def candidate (z m k p : ℕ) (A : DataBank) :=
  if 0 < k then A m else marker z p 0
def flag (n p : ℕ) := n+7*(p+1)
def updateCost (m p b : ℕ) := 1+7*(p+1) + stride p b*m
def update (n z m k p b : ℕ) (X Y A B : DataBank) :=
  concatAt (1+7*(p+1)) (compareRows n (candidate z m k p A) (marker z p 0))
    (tile (stride p b) fun i => put (n+(1+7*(p+1))+stride p b*i)
      p (flag n p) (X i) (Y i) (A i) (B i))
def port (n p b i : ℕ) := n+(1+7*(p+1))+stride p b*i
def chosenX (n p b : ℕ) : DataBank := fun i => moved (port n p b i)
def chosenY (n p b : ℕ) : DataBank := fun i => moved (port n p b i+4*(p+1))

theorem marker_before (hz : z+2 ≤ n) (p : ℕ) : SmallUniform.Accepts n (p+1) (marker z p 0) :=
  (marker_ready z p 1 0 (by decide)).weaken hz

theorem update_safe (hz : z+2 ≤ n) (h : ReadyRows n (p+1) b m X Y)
    (ha : ReadyRows n (p+1) b (m+k) A B) :
    Live n (updateCost m p b) (update n z m k p b X Y A B) := by
  have he : SmallUniform.Accepts n (p+1) (candidate z m k p A) := by
    unfold candidate
    split
    · exact ha.1 m (by omega)
    · exact marker_before hz p
  refine concat_safe (compare_safe he (marker_before hz p)) ?_
  apply tile_safe
  intro i hi
  have hl : n ≤ port n p b i := by unfold port; omega
  have hf : flag n p < port n p b i := by unfold flag port; omega
  exact put_safe hf ((h.1 i hi).weaken hl) ((h.2 i hi).weaken hl)
    ((ha.1 i (by omega)).weaken hl) ((ha.2 i (by omega)).weaken hl)

theorem update_ready (n m p b : ℕ) :
    flag n p < n+updateCost m p b ∧
    ReadyRows (n+updateCost m p b) (p+1) b m (chosenX n p b) (chosenY n p b) := by
  have h (i : ℕ) (hi : i < m) : port n p b i+stride p b ≤ n+updateCost m p b := by
    have he := Nat.mul_le_mul_left (stride p b) (show i+1 ≤ m from hi)
    rw [Nat.mul_succ] at he
    unfold port updateCost
    omega
  exact ⟨by unfold flag updateCost; omega, fun i hi => (put_before _ _ _).1.weaken (h i hi),
    fun i hi => (put_before _ _ _).2.weaken (h i hi)⟩

theorem marker_value (hz : FixedPair v z) (p : ℕ) :
    Encodes v (p+1) (marker z p 0) (PulseSparse.stop p).val := marker_read hz 1 p ⟨0,by decide⟩

theorem signal {u : Table p b (m+k)} (hz : FixedPair v z) (ha : RecordInputs v u A B)
    (h : Runs n (1+7*(p+1)) (compareRows n (candidate z m k p A) (marker z p 0)) v) :
    v (flag n p) = PulseSparse.overflow m k u := by
  unfold candidate at h
  unfold PulseSparse.overflow
  by_cases hk : 0 < k
  · rw [if_pos hk] at h
    rw [dif_pos hk]
    let i : Fin (m+k) := ⟨m,by omega⟩
    exact compare_result h (ha i).1 (marker_value hz p) (u i).1.isLt (PulseSparse.stop p).isLt
  · rw [if_neg hk] at h
    rw [dif_neg hk]
    simpa only [flag,lt_self_iff_false,decide_false] using compare_result h (marker_value hz p)
      (marker_value hz p) (PulseSparse.stop p).isLt (PulseSparse.stop p).isLt

theorem update_run {u : Table p b (m+k)} (hz : FixedPair v z)
    (ht : RecordInputs v t X Y) (ha : RecordInputs v u A B)
    (h : Runs n (updateCost m p b) (update n z m k p b X Y A B) v) :
    v (flag n p) = PulseSparse.overflow m k u ∧
    RecordInputs v (if v (flag n p) then t else PulseSparse.clip u) (chosenX n p b) (chosenY n p b) := by
  obtain ⟨h₁,h₂⟩ := concat_run h
  refine ⟨signal hz ha h₁,?_⟩
  intro i
  have h₃ := put_run (a:=t i) (e:=u (Fin.castAdd k i)) (tile_run h₂ i.val i.isLt)
    (ht i) (ha (Fin.castAdd k i))
  cases he : v (flag n p) <;> simp only [he,Bool.false_eq_true,if_false,if_true] at h₃ ⊢ <;>
    exact h₃

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Bypass TM
section

/-! Uniform word selection and overflow comparison. No branch on a measured register is required by the printer. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

theorem candidate_fast (hz : Fast L) (hm : Fast M) (hk : Fast K) (hp : Fast P)
    (hA : BinaryBank F) :
    TableBits (fun u => candidate (L u) (M u) (K u) (P u) (F u)) := by
  intro i hi
  simp only [candidate,ite_apply]
  exact A2TM.choose (p:=fun u => 0 < K u) (nat_lt.comp ((fast_const 0).pair hk))
    (hA hm hi) (marker_fast hz hp (fast_const 0) hi)

theorem flag_fast (hn : Fast L) (hp : Fast P) : Fast (fun u => flag (L u) (P u)) :=
  fadd hn (fmul (fast_const 7) (fadd hp (fast_const 1)))

theorem updateCost_fast (hm : Fast M) (hp : Fast P) (hb : Fast W) :
    Fast (fun u => updateCost (M u) (P u) (W u)) :=
  fadd (fadd (fast_const 1) (fmul (fast_const 7) (fadd hp (fast_const 1))))
    (fmul (stride_fast hp hb) hm)

theorem port_fast (hn : Fast L) (hp : Fast P) (hb : Fast W) (hi : Fast I) :
    Fast (fun u => port (L u) (P u) (W u) (I u)) :=
  fadd (first_fast hn (fadd hp (fast_const 1))) (fmul (stride_fast hp hb) hi)

theorem chosen_fast (hn : Fast L) (hp : Fast P) (hb : Fast W) :
    BinaryBank (fun u => chosenX (L u) (P u) (W u)) ∧
    BinaryBank (fun u => chosenY (L u) (P u) (W u)) :=
  ⟨fun {_} hi {_} hj => moved_fast (port_fast hn hp hb hi) hj,
    fun {_} hi {_} hj => moved_fast (fadd (port_fast hn hp hb hi) (fmul (fast_const 4)
      (fadd hp (fast_const 1)))) hj⟩

theorem update_fast (hn : Fast L) (hz : Fast D) (hm : Fast M) (hk : Fast K) (hp : Fast P)
    (hb : Fast W) (hx : BinaryBank F) (hy : BinaryBank G)
    (ha : BinaryBank H) (he : BinaryBank H') :
    TableRows (fun u => update (L u) (D u) (M u) (K u) (P u) (W u) (F u) (G u) (H u) (H' u)) := by
  have hc := fadd (fast_const 1) (fmul (fast_const 7) (fadd hp (fast_const 1)))
  intro i hi
  apply concat_fast hc _ _ hi
  · exact fun {_} hj => compare_fast hn (candidate_fast hz hm hk hp ha)
      (marker_fast hz hp (fast_const 0)) hj
  intro j hj
  apply tile_fast (f:=fun u s => put (port (L u) (P u) (W u) s) (P u) (flag (L u) (P u))
    (F u s) (G u s) (H u s) (H' u s)) (stride_fast hp hb) hj
  intro s i hs hi
  exact put_fast (port_fast hn hp hb hs) hp (flag_fast hn hp) (hx hs) (hy hs) (ha hs) (he hs) hi

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Forward
section

/-! Complete forward sparse allocation, with the original table restored when the domain does not fit. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

def issueCost (m k p b : ℕ) := expandCost m k p b + updateCost m p b
def issue (n m k p b : ℕ) (X Y A : DataBank) :=
  concatAt (expandCost m k p b) (expand n m k p b X Y A)
    (update (n+expandCost m k p b) n m k p b X Y (grownX n m k p b) (grownY n m k p b))

theorem opened_eq (e : PulseSparse.Frame p b m k) :
    (opened e).2.1 = if blocked e then (stored e).1 else PulseSparse.clip (m:=m)
      (PulseSparse.expand (stored e).1 e.q) := by
  rw [show PulseSparse.expand (stored e).1 e.q = _ from PulseSparse.workspace_exact e,
    PulseSparse.clip_rows]
  unfold opened PulseSparse.visible stored
  split <;> rfl

theorem weaker (h : ReadyRows n (p+1) b m X Y) (hu : n ≤ z) :
    ReadyRows z (p+1) b m X Y :=
  ⟨fun i hi => (h.1 i hi).weaken hu,fun i hi => (h.2 i hi).weaken hu⟩

theorem issue_safe (ht : ReadyRows n (p+1) b m X Y) (ha : Available n k (p+1) A) :
    Live n (issueCost m k p b) (issue n m k p b X Y A) := by
  obtain ⟨h₁,h₂⟩ := expand_safe ht ha
  exact concat_safe h₁ (update_safe (by unfold expandCost enterCost; omega)
    (weaker ht (Nat.le_add_right _ _)) h₂)

theorem issue_ready (n m k p b : ℕ) :
    let z := n+expandCost m k p b
    flag z p < n+issueCost m k p b ∧
    ReadyRows (n+issueCost m k p b) (p+1) b m (chosenX z p b) (chosenY z p b) := by
  rw [issueCost,← Nat.add_assoc]
  exact update_ready _ _ _ _

theorem issue_run (ht : RecordInputs v (stored e).1 X Y) (ha : values v A (codeQ e.q))
    (h : Runs n (issueCost m k p b) (issue n m k p b X Y A) v) :
    let z := n+expandCost m k p b
    v (flag z p) = blocked e ∧
    RecordInputs v (opened e).2.1 (chosenX z p b) (chosenY z p b) := by
  intro z
  obtain ⟨h₁,h₂⟩ := concat_run h
  obtain ⟨hz,hs⟩ := expand_run ht ha h₁
  obtain ⟨hf,hr⟩ := update_run hz ht hs h₂
  have he : v (flag z p) = blocked e := hf.trans (PulseSparse.flag_exact e)
  rw [he] at hr
  rw [opened_eq]
  exact ⟨he,hr⟩

theorem issueCost_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun u => issueCost (M u) (K u) (P u) (W u)) :=
  fadd (expandCost_fast hm hk hp hb) (updateCost_fast hm hp hb)

theorem issue_fast (hn : Fast L) (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W)
    (hx : BinaryBank F) (hy : BinaryBank G) (ha : BinaryBank H) :
    TableRows (fun u => issue (L u) (M u) (K u) (P u) (W u) (F u) (G u) (H u)) := by
  have hs := expandCost_fast hm hk hp hb
  have he := grown_fast hn hm hk hp hb
  intro i hi
  exact concat_fast hs (expand_fast hn hm hk hp hb hx hy ha)
    (update_fast (fadd hn hs) hn hm hk hp hb hx hy he.1 he.2) hi

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Reverse
section

/-! Reverse sparse storage from the post-evolution packets. Recover the canonical support by dropping every zero word. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

def releaseCost (m p b : ℕ) := 2+finishCost m p b b
def release (n m p b : ℕ) (X Y : DataBank) :=
  concatAt 2 firstPair (finish (n+2) m p b b (drop (n+2) n p b X Y))

theorem release_safe (ht : ReadyRows n (p+1) b m X Y) :
    Live n (releaseCost m p b) (release n m p b X Y) ∧
    ReadyRows (n+releaseCost m p b) (p+1) b m (lastX (n+2) m p b b) (lastY (n+2) m p b b) := by
  have h := finish_safe (drop_safe (le_refl (n+2)) (weaker ht (Nat.le_add_right _ _)))
  refine ⟨concat_safe (firstPair_safe _) h.1,?_⟩
  rw [releaseCost,← Nat.add_assoc]
  exact h.2

theorem release_run (ht : RecordInputs v t X Y)
    (h : Runs n (releaseCost m p b) (release n m p b X Y) v) :
    RecordInputs v (PulseSparse.compress t) (lastX (n+2) m p b b) (lastY (n+2) m p b b) :=
  finish_run (drop_run (firstPair_run (concat_run h).1) ht) (concat_run h).2

theorem recover (ht : RecordInputs v (opened e).2.1 X Y)
    (h : Runs n (releaseCost m p b) (release n m p b X Y) v) :
    RecordInputs v (stored e).1 (lastX (n+2) m p b b) (lastY (n+2) m p b b) := by
  have he : PulseSparse.compress (opened e).2.1 = (stored e).1 :=
    congrArg Prod.fst (PulseSparse.recover e)
  rw [← he]
  exact release_run ht h

theorem releaseCost_fast (hm : Fast M) (hp : Fast P) (hb : Fast W) :
    Fast (fun u => releaseCost (M u) (P u) (W u)) :=
  fadd (fast_const 2) (finishCost_fast hm hp hb hb)

theorem release_fast (hn : Fast L) (hm : Fast M) (hp : Fast P) (hb : Fast W)
    (hx : BinaryBank F) (hy : BinaryBank G) :
    TableRows (fun u => release (L u) (M u) (P u) (W u) (F u) (G u)) := by
  have h := fadd hn (fast_const 2)
  intro i hi
  exact concat_fast (fast_const 2) firstPair_fast
    (finish_fast h hm hp hb hb (drop_fast h hn hp hb hx hy)) hi

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Format
section

/-! Physical sparse-register order. The retained requests precede the live keys, oscillator packets and the overflow bit. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

def prefixSize (k p : ℕ) := k*(p+1)
def size (m p b : ℕ) := m*(p+1)+(m*b+1)
def inputs (m k p b : ℕ) := prefixSize k p+size m p b
def address (p : ℕ) := wordAt 0 (p+1)
def names (k p : ℕ) := wordAt (prefixSize k p) (p+1)
def dataAt (m k p b : ℕ) := wordAt (prefixSize k p+m*(p+1)) b
def imageBits (t : Table p b m) (a : Bool) :=
  glue (m*(p+1)) (words (fun i => (t i).1)) (glue (m*b) (words (fun i => (t i).2)) (fun _ => a))

theorem format (m k p b : ℕ) :
    let n := inputs m k p b
    ReadyRows n (p+1) b m (names k p) (dataAt m k p b) ∧
      Available n k (p+1) (address p) := by
  dsimp only [inputs,prefixSize,size]
  refine ⟨⟨available ?_,available ?_⟩,available ?_⟩ <;> (try unfold prefixSize) <;> omega

theorem read {a : Bool} (h : ∀ i < inputs m k p b,
    v i = GroupFlat.front (prefixSize k p) (size m p b) (words (codeQ q)) (imageBits t a) i) :
    RecordInputs v t (names k p) (dataAt m k p b) ∧ values v (address p) (codeQ q) := by
  have he (i : ℕ) (hi : i < size m p b) : v (prefixSize k p+i) = imageBits t a i := by
    rw [h _ (by unfold inputs; omega),GroupFlat.front,if_neg (by omega),GroupFlat.get,Nat.add_sub_cancel_left,if_pos hi]
  have hx : values v (names k p) (fun i => (t i).1) := by
    apply values_in
    intro i hi
    rw [he i (by unfold size; omega),imageBits,glue,if_pos hi]
  have hy : values v (dataAt m k p b) (fun i => (t i).2) := by
    apply values_in
    intro i hi
    rw [Nat.add_assoc,he _ (by unfold size; omega),imageBits,glue,if_neg (by omega),
      Nat.add_sub_cancel_left,glue,if_pos hi]
  refine ⟨fun i => ⟨hx i,hy i⟩,values_in ?_⟩
  intro i hi
  have hj : i < prefixSize k p := hi
  rw [Nat.zero_add,h i (by unfold inputs; omega),GroupFlat.front,if_pos hj]

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Outputs
section

/-! Physical result addresses after allocation and deallocation. The deletion pass clears the flag bit. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

def packed (m p b z : ℕ) (X Y : DataBank) :=
  joinAt (m*(p+1)) (interleave (p+1) X) (joinAt (m*b) (interleave b Y) (fun _ => z))

theorem packed_safe (ht : ReadyRows n (p+1) b m X Y) (hz : z < n) :
    SmallUniform.Accepts n (size m p b) (packed m p b z X Y) :=
  join_safe (interleave_safe ht.1) (join_safe (interleave_safe ht.2) (fun _ _ => hz))

theorem packed_value {a : Bool} (ht : RecordInputs v t X Y) (hz : v z = a) :
    Has v (packed m p b z X Y) (size m p b) (imageBits t a) := by
  have hx : values v X (fun i => (t i).1) := fun i => (ht i).1
  have hy : values v Y (fun i => (t i).2) := fun i => (ht i).2
  exact (values_out hx).join ((values_out hy).join (fun _ _ => hz))

def opening (m k p b : ℕ) :=
  issue (inputs m k p b) m k p b (names k p) (dataAt m k p b) (address p)
def closing (m k p b : ℕ) :=
  release (inputs m k p b) m p b (names k p) (dataAt m k p b)
def openBits (m k p b : ℕ) :=
  let n := inputs m k p b
  let z := n+expandCost m k p b
  buffer n (size m p b) (packed m p b (flag z p) (chosenX z p b) (chosenY z p b))
def closeBits (m k p b : ℕ) :=
  let n := inputs m k p b
  buffer n (size m p b) (packed m p b n (lastX (n+2) m p b b) (lastY (n+2) m p b b))

theorem opening_valid (m k p b : ℕ) :
    Live (inputs m k p b) (issueCost m k p b) (opening m k p b) ∧
    Results (inputs m k p b) (size m p b) (issueCost m k p b) (openBits m k p b) := by
  obtain ⟨ht,ha⟩ := format m k p b
  obtain ⟨hf,he⟩ := issue_ready (inputs m k p b) m k p b
  exact ⟨issue_safe ht ha,GroupFlat.buffer_safe (packed_safe he hf)
    (by unfold issueCost expandCost enterCost; omega) _⟩

theorem closing_valid (m k p b : ℕ) :
    Live (inputs m k p b) (releaseCost m p b) (closing m k p b) ∧
    Results (inputs m k p b) (size m p b) (releaseCost m p b) (closeBits m k p b) := by
  obtain ⟨ht,ha⟩ := release_safe (format m k p b).1
  have hr : 0 < releaseCost m p b := by unfold releaseCost; omega
  exact ⟨ht,GroupFlat.buffer_safe (packed_safe ha (Nat.lt_add_of_pos_right hr)) hr _⟩

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Physical
section

/-! The concrete reversible directory program uses one protected request block and two clean table slots. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

open PulseRoutePlace (relabel relabel_length)
def work (m k p b : ℕ) := issueCost m k p b + releaseCost m p b
abbrev room (m k p b : ℕ) :=
  GroupFlat.width (prefixSize k p) (size m p b) (work m k p b)
def load (m k p b : ℕ) : Circuit (room m k p b) :=
  GroupFlat.device (s:=prefixSize k p) (n:=size m p b) (opening_valid m k p b).1
    (opening_valid m k p b).2 (Nat.le_add_right _ _)
def erase (m k p b : ℕ) : Circuit (room m k p b) :=
  GroupFlat.device (s:=prefixSize k p) (n:=size m p b) (closing_valid m k p b).1
    (closing_valid m k p b).2 (Nat.le_add_left _ _)
def circuit (m k p b : ℕ) :=
  load m k p b ++ relabel (GroupFlat.swap (prefixSize k p) (size m p b) (work m k p b))
    (erase m k p b)

theorem gates (m k p b : ℕ) :
    (circuit m k p b).length ≤ 2*(12*work m k p b+(size m p b+1)) := by
  rw [circuit,List.length_append,relabel_length,two_mul]
  exact Nat.add_le_add
    (GroupFlat.cost (s:=prefixSize k p) (n:=size m p b)
      (opening_valid _ _ _ _).1 (opening_valid _ _ _ _).2 _)
    (GroupFlat.cost (s:=prefixSize k p) (n:=size m p b)
      (closing_valid _ _ _ _).1 (closing_valid _ _ _ _).2 _)

def saved (e : PulseSparse.Frame p b m k) := imageBits (stored e).1 false
def exposed (e : PulseSparse.Frame p b m k) := imageBits (opened e).2.1 (blocked e)
def basis (e : PulseSparse.Frame p b m k) (x y : ℕ → Bool) : Space (room m k p b) :=
  ket (GroupFlat.state (prefixSize k p) (size m p b) (work m k p b) (words (codeQ e.q)) x y)
def start (e : PulseSparse.Frame p b m k) := basis e (saved e) (fun _ => false)
def finishState (e : PulseSparse.Frame p b m k) := basis e (fun _ => false) (exposed e)

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Act
section

/-! Exact reversible allocation on arbitrary superpositions, with every temporary comparison result uncomputed. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

theorem loaded (e : PulseSparse.Frame p b m k) :
    run (load m k p b) (start e) = basis e (saved e) (exposed e) := by
  refine GroupFlat.output (s:=prefixSize k p) (n:=size m p b) (opening_valid m k p b).1
    (opening_valid m k p b).2 (u:=work m k p b) (Nat.le_add_right _ _) _ _ _ _ ?_
  intro v hv h i _
  obtain ⟨ht,hq⟩ := read (t:=(stored e).1) (q:=e.q) (a:=false) hv
  obtain ⟨hf,hr⟩ := issue_run (e:=e) ht hq h
  have hz := (firstPair_run (concat_run (concat_run (concat_run h).1).1).1).1
  have he := GroupFlat.buffer_read (packed_value hr hf) hz i
  unfold openBits inputs
  rw [he]
  simp [GroupFlat.get,exposed]

theorem erased (e : PulseSparse.Frame p b m k) :
    run (erase m k p b) (basis e (exposed e) (saved e)) =
      basis e (exposed e) (fun _ => false) := by
  refine GroupFlat.output (s:=prefixSize k p) (n:=size m p b) (closing_valid m k p b).1
    (closing_valid m k p b).2 (u:=work m k p b) (Nat.le_add_left _ _) _ _ _ _ ?_
  intro v hv h i _
  obtain ⟨ht,_⟩ := read (t:=(opened e).2.1) (q:=e.q) (a:=blocked e) hv
  have hr := recover (e:=e) ht h
  have hz := (firstPair_run (concat_run h).1).1
  have he := GroupFlat.buffer_read (packed_value hr hz) hz i
  unfold closeBits inputs
  rw [he]
  simp [GroupFlat.get,saved]

theorem action (e : PulseSparse.Frame p b m k) :
    run (circuit m k p b) (start e) = finishState e := by
  rw [circuit,run_append,loaded]
  exact GroupFlat.swapped (e:=words (codeQ e.q)) (x:=exposed e) (y:=saved e)
    (z:=fun _ => false) (erased e)

theorem coherent {I : Type*} [Fintype I] (y : I → PulseSparse.Frame p b m k) (c : I → ℂ) :
    let U := circuit m k p b
    let x := ∑ i, c i • start (y i)
    let z := ∑ i, c i • finishState (y i)
    run U x = z ∧ run (dagger U) z = x := by
  intro U x z
  have h : run U x = z := by simp only [U,x,z,map_sum,map_smul,action]
  exact ⟨h,by rw [← h,run_dagger,LinearIsometryEquiv.symm_apply_apply]⟩

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Addressing
section

/-! Every register offset, branch of the comparison network and output address is computable from binary dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

theorem prefix_fast (hk : Fast K) (hp : Fast P) :
    Fast (fun z => prefixSize (K z) (P z)) :=
  fmul hk (fadd hp (fast_const 1))

theorem size_fast (hm : Fast M) (hp : Fast P) (hb : Fast W) :
    Fast (fun z => size (M z) (P z) (W z)) :=
  fadd (prefix_fast hm hp) (fadd (fmul hm hb) (fast_const 1))

theorem inputs_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun z => inputs (M z) (K z) (P z) (W z)) :=
  fadd (prefix_fast hk hp) (size_fast hm hp hb)

theorem work_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun z => work (M z) (K z) (P z) (W z)) :=
  fadd (issueCost_fast hm hk hp hb) (releaseCost_fast hm hp hb)

theorem room_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun z => room (M z) (K z) (P z) (W z)) :=
  flatWidth_fast (inputs_fast hm hk hp hb) (size_fast hm hp hb) (work_fast hm hk hp hb)

theorem ports (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    BinaryBank (fun z => names (K z) (P z)) ∧
    BinaryBank (fun z => dataAt (M z) (K z) (P z) (W z)) ∧
    BinaryBank (fun z => address (P z)) :=
  ⟨wordAt_fast (prefix_fast hk hp) (fadd hp (fast_const 1)),
    wordAt_fast (fadd (prefix_fast hk hp) (prefix_fast hm hp)) hb,
    wordAt_fast (fast_const 0) (fadd hp (fast_const 1))⟩

theorem opening_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    TableRows (fun z => opening (M z) (K z) (P z) (W z)) := by
  have h := ports hm hk hp hb
  intro i hi
  exact issue_fast (inputs_fast hm hk hp hb) hm hk hp hb h.1 h.2.1 h.2.2 hi

theorem closing_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    TableRows (fun z => closing (M z) (K z) (P z) (W z)) := by
  have h := ports hm hk hp hb
  intro i hi
  exact release_fast (inputs_fast hm hk hp hb) hm hp hb h.1 h.2.1 hi

theorem packed_fast (hm : Fast M) (hp : Fast P) (hb : Fast W) (hz : Fast L)
    (hx : BinaryBank F) (hy : BinaryBank G) :
    TableBits (fun z => packed (M z) (P z) (W z) (L z) (F z) (G z)) :=
  joinAt_fast (prefix_fast hm hp) (interleave_fast (fadd hp (fast_const 1)) hx)
    (joinAt_fast (fmul hm hb) (interleave_fast hb hy) (fun {_} _ => hz))

theorem opened_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    TableBits (fun z => openBits (M z) (K z) (P z) (W z)) := by
  have h := inputs_fast hm hk hp hb
  have ht := fadd h (expandCost_fast hm hk hp hb)
  have hs := chosen_fast ht hp hb
  intro i hi
  exact GroupFlat.buffer_fast h (size_fast hm hp hb)
    (packed_fast hm hp hb (flag_fast ht hp) hs.1 hs.2) hi

theorem closed_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    TableBits (fun z => closeBits (M z) (K z) (P z) (W z)) := by
  have h := inputs_fast hm hk hp hb
  have hs := last_fast (fadd h (fast_const 2)) hm hp hb hb
  intro i hi
  exact GroupFlat.buffer_fast h (size_fast hm hp hb) (packed_fast hm hp hb h hs.1 hs.2) hi

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Uniform
section

/-! One binary printer for both directions of sparse directory expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

variable (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W)
include hm hk hp hb

theorem load_uniform :
    Generation.Uniform parameters _ (fun z => load (M z) (K z) (P z) (W z)) := by
  have h := TMPair.unpair.fst
  exact GroupFlat.uniform (prefix_fast hk hp) (size_fast hm hp hb)
    (issueCost_fast hm hk hp hb) (work_fast hm hk hp hb)
    (R:=fun z => opening (M z) (K z) (P z) (W z))
    (O:=fun z => openBits (M z) (K z) (P z) (W z))
    (opening_fast (hm.comp h) (hk.comp h) (hp.comp h) (hb.comp h))
    (opened_fast (hm.comp h) (hk.comp h) (hp.comp h) (hb.comp h))
    (fun z => (opening_valid _ _ _ _).1) (fun z => (opening_valid _ _ _ _).2)
    (fun z => Nat.le_add_right _ _)

theorem erase_uniform :
    Generation.Uniform parameters _ (fun z => erase (M z) (K z) (P z) (W z)) := by
  have h := TMPair.unpair.fst
  exact GroupFlat.uniform (prefix_fast hk hp) (size_fast hm hp hb)
    (releaseCost_fast hm hp hb) (work_fast hm hk hp hb)
    (R:=fun z => closing (M z) (K z) (P z) (W z))
    (O:=fun z => closeBits (M z) (K z) (P z) (W z))
    (closing_fast (hm.comp h) (hk.comp h) (hp.comp h) (hb.comp h))
    (closed_fast (hm.comp h) (hk.comp h) (hp.comp h) (hb.comp h))
    (fun z => (closing_valid _ _ _ _).1) (fun z => (closing_valid _ _ _ _).2)
    (fun z => Nat.le_add_left _ _)

theorem generated :
    let R₀ := fun z => room (M z) (K z) (P z) (W z)
    let U₀ := fun z => circuit (M z) (K z) (P z) (W z)
    Fast R₀ ∧ Generation.Uniform parameters R₀ U₀ ∧
    Generation.Uniform parameters R₀ (fun z => dagger (U₀ z)) ∧
    ∀ z, let m := M z
    let k := K z
    let p := P z
    let b := W z
    (U₀ z).length ≤ 2*(12*work m k p b+(size m p b+1)) ∧
    ∀ (I : Type) [Fintype I] (e : I → PulseSparse.Frame p b m k) (c : I → ℂ),
      let x := ∑ i, c i • start (e i)
      let y := ∑ i, c i • finishState (e i)
      run (U₀ z) x = y ∧ run (dagger (U₀ z)) y = x := by
  have ha := load_uniform hm hk hp hb
  have ht := GroupFlat.swapped_uniform (prefix_fast hk hp) (size_fast hm hp hb)
    (work_fast hm hk hp hb) (erase_uniform hm hk hp hb)
  have hc := TMAdjoint.uniform_append ha ht
  refine ⟨room_fast hm hk hp hb,hc,TMAdjoint.uniform_dagger hc,?_⟩
  intro z m k p b
  exact ⟨gates m k p b, fun _ _ e c => coherent e c⟩

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Binary
section

/-! Binary dimensions, including zero widths and an empty sparse store. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Binary
def key (m k p b : ℕ) := Nat.pair m (Nat.pair k (Nat.pair p b))
def parse (z : ℕ) :=
  let u := z.unpair
  let t := u.2.unpair
  let v := t.2.unpair
  (u.1,t.1,v.1,v.2)
def width (z : ℕ) := room (parse z).1 (parse z).2.1 (parse z).2.2.1 (parse z).2.2.2
def program (z : ℕ) : Circuit (width z) :=
  circuit (parse z).1 (parse z).2.1 (parse z).2.2.1 (parse z).2.2.2

theorem printed :
    Fast width ∧ Generation.Uniform parameters width program ∧
      Generation.Uniform parameters width (fun z => dagger (program z)) := by
  have ht := TMPair.unpair.comp TMPair.unpair.snd
  have hv := TMPair.unpair.comp ht.snd
  have h := generated (M:=fun z => (parse z).1) (K:=fun z => (parse z).2.1)
    (P:=fun z => (parse z).2.2.1) (W:=fun z => (parse z).2.2.2)
    TMPair.unpair.fst ht.fst hv.fst hv.snd
  exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem identifies (m k p b : ℕ) : width (key m k p b) = room m k p b ∧
    HEq (program (key m k p b)) (circuit m k p b) := by
  have h : parse (key m k p b) = (m,k,p,b) := by simp only [parse,key,Nat.unpair_pair]
  suffices ∀ v : ℕ × ℕ × ℕ × ℕ, v = (m,k,p,b) →
      room v.1 v.2.1 v.2.2.1 v.2.2.2 = room m k p b ∧
      HEq (circuit v.1 v.2.1 v.2.2.1 v.2.2.2) (circuit m k p b) from this _ h
  rintro _ rfl
  exact ⟨rfl,HEq.rfl⟩

end Binary

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Charge
section

/-! Cubic logarithmic factor for stable insertion, overflow detection and reversible compaction. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

open Dispatch.Coordinate.Inline.Rates (sorter stable)
open PulseRoute (widthN)
def toll {α : Type} [CommSemiring α] (R : α) :=
  2*(12*(4+3*sorter R+3*(1+15*R))+(2*R+2))

theorem charge {R₀ : ℕ} (hn : 0 < n) (hm : m+k ≤ n) (hw : widthN (m+k) ≤ R₀)
    (hp : p+1 ≤ R₀) (hb : b ≤ R₀) :
    (circuit m k p b).length ≤ n * toll R₀ := by
  have h₁ := stable (k:=p+1) (b:=b) hn hm hw (by omega)
  have h₂ := stable (k:=p+1) (b:=b) hn (by omega : m ≤ n)
    ((Nat.clog_mono_right 2 (by omega : m+1 ≤ m+k+1)).trans hw) (by
      have ht : widthN m ≤ widthN (m+k) := Nat.clog_mono_right 2 (by omega)
      omega)
  have h₃ : ∀ u ≤ R₀, ∀ v ≤ n, chunk p b u*v ≤ n*(1+15*R₀) := by
    intro u hu v hv
    rw [mul_comm n]
    exact Nat.mul_le_mul (by unfold chunk stride; omega) hv
  have h₄ : updateCost m p b ≤ n*(1+15*R₀) := by
    have h : 1+7*(p+1) ≤ (1+7*(p+1))*m ∨ m = 0 := by
      by_cases he : m = 0
      · exact Or.inr he
      exact Or.inl (Nat.le_mul_of_pos_right _ (by omega))
    rcases h with h|h
    · have t := h₃ _ hp m (by omega)
      rw [chunk,add_mul] at t
      unfold updateCost
      omega
    · rw [updateCost,h,Nat.mul_zero]
      exact le_trans (by omega : _ ≤ 1+15*R₀) (Nat.le_mul_of_pos_left _ hn)
  have h₅ := h₃ _ hp _ hm
  have h₆ := h₃ _ hb m (by omega)
  have h₇ : size m p b + 1 ≤ n*(2*R₀+2) := by
    have hu := Nat.mul_le_mul (show m ≤ n by omega) hp
    have hv := Nat.mul_le_mul (show m ≤ n by omega) hb
    unfold size
    rw [mul_add n,← mul_assoc n,mul_comm n 2,mul_assoc]
    omega
  refine (gates _ _ _ _).trans ?_
  unfold work issueCost expandCost enterCost releaseCost finishCost
  have h₉ : n * toll R₀ = 2*(12*(4*n+3*(n*sorter R₀)+3*(n*(1+15*R₀))) + n*(2*R₀+2)) := by
    unfold toll; ring
  rw [h₉]
  omega

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Extended
section

/-! Extract the low bits of an arbitrary sparse row, then append the active occupancy bit. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Select
open PulseSparse (hits key stop selected keys updates opened_rep)
open PulseRoute (low slots)
open PulseSlot.Variable.Physical.Masked.Link (group group_value)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)

def lifted (n p : ℕ) (X : DataBank) : DataBank :=
  fun i => joinAt p (X i) (fixedWord n 1)
def high (p : ℕ) (X : DataBank) (i : ℕ) := X i p
def sentKey (e : PulseSparse.Frame p b m k) (i : Fin m) :=
  key (group true (low (keys (opened e).2.1 i)))

theorem high_ready (h : Available n m (p+1) X) : SmallUniform.Accepts n m (high p X) :=
  fun i hi => h i hi p (Nat.lt_succ_self _)

theorem lifted_ready (h : Available n m (p+1) X) :
    Available (n+2) m (p+2) (lifted n p X) := by
  intro i hi
  exact join_safe (fun j hj => (h i hi j (by omega)).trans_le (Nat.le_add_right _ _))
    (fixedWord_safe _ _ _)

theorem lifted_fast (hn : Fast L) (hp : Fast P) (hx : BinaryBank F) :
    BinaryBank (fun u => lifted (L u) (P u) (F u)) :=
  fun {_} hi {_} hj => joinAt_fast hp (hx hi) (fixedWord_fast hn (fast_const 1)) hj

theorem high_fast (hp : Fast P) (hx : BinaryBank F) :
    TableBits (fun u => high (P u) (F u)) :=
  fun {_} hi => hx hi hp

theorem lifted_value (hz : FixedPair v n) (h : values v X (keys (opened e).2.1)) :
    values v (lifted n p X) (sentKey e) := by
  intro i
  let a := keys (opened e).2.1 i
  have hl : Encodes v p (X i.val) (low a).val := by
    intro j hj
    change v (X i.val j) = (a.val % 2^p).testBit j
    rw [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and]
    exact h i j (by omega)
  have he : (sentKey e i).val = field p 1 (low a).val := by
    change (group true (low a)).val = _
    rw [group_value]
    rfl
  rw [he]
  exact join_value (low a).isLt hl (fixedWord_run hz 1 2)

theorem high_value (h : values v X (keys (opened e).2.1)) (i : Fin m) :
    v (high p X i.val) = !(decide (keys (opened e).2.1 i < stop p)) := by
  rw [high,h i p (by omega)]
  rcases (opened_rep e).sound i with hi|⟨a,_,hi⟩
  · rw [keys,hi,show (PulseSparse.blank p b).1 = stop p from rfl,decide_eq_false (lt_irrefl _)]
    exact Nat.testBit_two_pow_self
  · rw [keys,hi,decide_eq_true (PulseSparse.key_lt a)]
    exact Nat.testBit_lt_two_pow a.isLt

end Select

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Gather
section

/-! Locate precisely the occupied keys by one batched sorted join, including duplicate and empty requests. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Select
open PulseSparse (hits key stop selected keys updates opened_rep)
open PulseRoute (low slots)
open PulseSlot.Variable.Physical.Masked.Link (group group_value)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)

def charge (k m p : ℕ) := GroupQuery.fee k m (p+1) (p+1)
def scan (n k m p : ℕ) (A X : DataBank) :=
  GroupQuery.records n k m (p+1) (p+1) A A X
def hit (n k m p : ℕ) := GroupQuery.hit n k m (p+1) (p+1)

theorem scan_valid (ha : Available n k (p+1) A) (hx : Available n m (p+1) X) :
    GroupQuery.Valid n (p+1) (p+1) k m A A X := ⟨⟨ha,ha⟩,hx⟩

theorem scan_live (ha : Available n k (p+1) A) (hx : Available n m (p+1) X) :
    Live n (charge k m p) (scan n k m p A X) :=
  GroupQuery.safe (scan_valid ha hx)

theorem hit_ready (ha : Available n k (p+1) A) (hx : Available n m (p+1) X) :
    SmallUniform.Accepts (n+charge k m p) m (hit n k m p) :=
  (GroupQuery.accessible (scan_valid ha hx)).1

theorem lookup (e : PulseSparse.Frame p b m k) (i : Fin m) :
    (PulseRoute.lookup (updates e.q) (keys (opened e).2.1) i).1 = hits e i := by
  apply Bool.eq_iff_iff.mpr
  rw [PulseSparse.hits_iff]
  rcases PulseRoute.lookup_spec (updates e.q) (keys (opened e).2.1) i with ⟨h,hn⟩|⟨j,hj,h⟩
  · rw [h]
    exact iff_of_false Bool.false_ne_true (fun ⟨j,hj⟩ => hn j hj)
  · rw [h]
    exact iff_of_true rfl ⟨j,hj⟩

theorem scan_value (ha : values v A (codeQ e.q)) (hx : values v X (keys (opened e).2.1))
    (h : Runs n (charge k m p) (scan n k m p A X) v) :
    FixedPair v n ∧ ∀ i : Fin m, v (hit n k m p i.val) = hits e i := by
  have hu : GroupQuery.Read v (updates e.q) (keys (opened e).2.1) A A X :=
    ⟨fun j => ⟨ha j,ha j⟩,hx⟩
  exact ⟨firstPair_run (concat_run h).1,fun i => (GroupQuery.result hu h i).1.trans (lookup e i)⟩

theorem charge_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    Fast (fun u => charge (K u) (M u) (P u)) :=
  GroupQuery.fee_fast hk hm (fadd hp (fast_const 1)) (fadd hp (fast_const 1))

theorem scan_fast (hn : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P)
    (ha : BinaryBank F) (hx : BinaryBank G) :
    TableRows (fun u => scan (L u) (K u) (M u) (P u) (F u) (G u)) :=
  fun {_} hi => GroupQuery.records_fast hn hk hm (fadd hp (fast_const 1))
    (fadd hp (fast_const 1)) ha ha hx hi

theorem hit_fast (hn : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    TableBits (fun u => hit (L u) (K u) (M u) (P u)) :=
  fun {_} hi => GroupQuery.hit_fast hn hk hm (fadd hp (fast_const 1)) (fadd hp (fast_const 1)) hi

end Select

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Route
section

/-! Three conditional transfers discard padding keys, miss rows and overflowed frames. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Select
open PulseSparse (hits key stop selected keys updates opened_rep)
open PulseRoute (low slots)
open PulseSlot.Variable.Physical.Masked.Link (group group_value)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)

def step (m p : ℕ) := 4*(p+2)*m
def time (k m p : ℕ) := ((charge k m p+step m p)+step m p)+step m p
def stage₀ (n k m p : ℕ) := n+charge k m p
def stage₁ (n k m p : ℕ) := stage₀ n k m p + step m p
def stage₂ (n k m p : ℕ) := stage₁ n k m p + step m p
def rows (n k m p c : ℕ) (A X : DataBank) :=
  let a := stage₀ n k m p
  let b := stage₁ n k m p
  let d := stage₂ n k m p
  let z := marker n (p+1)
  concatAt ((charge k m p+step m p)+step m p)
    (concatAt (charge k m p+step m p)
      (concatAt (charge k m p) (scan n k m p A X)
        (transfer a m (p+2) (high p X) z (lifted n p X)))
      (transfer b m (p+2) (hit n k m p) (sent a (p+2)) z))
    (transfer d m (p+2) (fun _ => c) z (sent b (p+2)))

def answer (n k m p : ℕ) := sent (stage₂ n k m p) (p+2)

theorem before (n k m p : ℕ) : n+2 ≤ stage₀ n k m p := by
  unfold stage₀ charge GroupQuery.fee
  omega

theorem safe (hc : c < n) (ha : Available n k (p+1) A) (hx : Available n m (p+1) X) :
    Live n (time k m p) (rows n k m p c A X) := by
  have ht := before n k m p
  have hu : n+2 ≤ stage₁ n k m p := ht.trans (Nat.le_add_right _ _)
  have hv : n+2 ≤ stage₂ n k m p := hu.trans (Nat.le_add_right _ _)
  have hm := marker_ready n (p+1) m
  have h₁ : Live (stage₀ n k m p) (step m p)
      (transfer (stage₀ n k m p) m (p+2) (high p X) (marker n (p+1)) (lifted n p X)) :=
    transfer_live ((high_ready hx).weaken (Nat.le_add_right _ _))
      (fun i hi => (hm i hi).weaken ht) (fun i hi => (lifted_ready hx i hi).weaken ht)
  apply concat_safe
  · apply concat_safe
    · exact concat_safe (scan_live ha hx) h₁
    rw [← Nat.add_assoc]
    exact transfer_live ((hit_ready ha hx).weaken (Nat.le_add_right _ _))
      (transfer_ready (stage₀ n k m p) m (p+2)) (fun i hi => (hm i hi).weaken hu)
  rw [← Nat.add_assoc,← Nat.add_assoc]
  exact transfer_live (fun _ _ => hc.trans_le (le_trans (Nat.le_add_right _ _) hv))
    (fun i hi => (hm i hi).weaken hv) (transfer_ready (stage₁ n k m p) m (p+2))

theorem ready (n k m p : ℕ) : Available (n+time k m p) m (p+2) (answer n k m p) := by
  rw [time,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
  exact transfer_ready _ _ _

end Select

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Original Alphabet Active Keys Prepared
section

/-! Entering or leaving the shared command table on the physical prepared state with arbitrary inactive bits. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

def inlet (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (u : Bits (M z)) (L : Sector z k) (R : Sector z l) (dist : Haar.Design (dimension z))
    (v : States k l (2^groupBits z) (2^localBits z)) (j : Fin dist.n) :
    Space (extent A C a dual (spectator A C a dual M) z) :=
  prepared (c:=depth A a z) (B:=Fan.Request.count A C a dual z)
    L R (capacity z) (Request.rounds z) (Rack.workspace A a z) he
    (join u (clockReady A C a dual (Fan.Request.input z) t))
    (zeros (Port.extra A C a dual (Fan.Request.input z))) dual dist v j

def active (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (he : slots z = 2^groupBits z) (u : Bits (M z)) (L : Sector z k) (R : Sector z l)
    (dist : Haar.Design (dimension z)) :=
  packet A C a dual (spectator A C a dual M) z θ t he
    (join u (clockLoaded A C a dual (Fan.Request.input z) t θ)) L R dist

def Supplied (Q : Tape.Loader A C a dual) (z : ℕ) (θ : Times A C a dual (Fan.Request.input z)) :=
  let x := Fan.Request.input z
  let n := Tape.index A C a dual x
  let c := Tape.depth A a x
  run (Q x) (blank n c) = loaded n c θ

theorem arm_state (hQ : Supplied Q z θ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (u : Bits (M z)) (L : Sector z k) (R : Sector z l) (dist : Haar.Design (dimension z))
    (v : States k l (2^groupBits z) (2^localBits z)) (j : Fin dist.n) :
    run (arm A C a dual M Q z) (inlet A C a dual M z t he u L R dist v j) =
      active A C a dual M z θ t he u L R dist v j := by
  let x := Fan.Request.input z
  have hh := load_signal (m:=M z) (d:=Commands.size A C a dual x) (B:=Fan.Request.count A C a dual z)
    (c:=depth A a z) L R (capacity z) (Request.rounds z) (Rack.workspace A a z) he u
    (clockReady A C a dual x t) (clockLoaded A C a dual x t θ)
    (zeros (Port.extra A C a dual x)) (Port.snapshot A C a dual x t θ)
    (clockCircuit A C a dual Q x) (timer_run Q x θ hQ t) false
    ((preparation k l (2^groupBits z) (2^localBits z) dual dist v) j)
  unfold arm inlet prepared active packet enter extent spectator
  dsimp only [x] at hh
  with_reducible exact hh

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Book Answer
section

/-! The output words are exactly the occupied half of the masked input alphabet at the selected sparse rows. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Select
open PulseSparse (hits key stop selected keys updates opened_rep)
open PulseRoute (low slots)
open PulseSlot.Variable.Physical.Masked.Link (group group_value)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)

def tag (e : PulseSparse.Frame p b m k) := codeQ (ActiveKeys.list (slots e))

theorem tag_eq (e : PulseSparse.Frame p b m k) (i : Fin m) :
    tag e i =
      if blocked e then stop (p+1)
      else if hits e i then
        (if !(decide (keys (opened e).2.1 i < stop p)) then stop (p+1) else sentKey e i)
      else stop (p+1) := by
  change PulseSparse.addr ((slots e i).map (group true)) = _
  rw [slots,selected]
  cases hb : blocked e <;> cases hh : hits e i <;>
    cases ht : decide (keys (opened e).2.1 i < stop p) <;>
    unfold keys at ht <;> simp only [ht,Bool.not_true,Bool.not_false,Bool.false_and,
      Bool.true_and,Bool.false_eq_true,if_false,if_true] <;> rfl

theorem value (hc : v c = blocked e)
    (ha : values v A (codeQ e.q)) (hx : values v X (keys (opened e).2.1))
    (h : Runs n (time k m p) (rows n k m p c A X) v) :
    values v (answer n k m p) (tag e) := by
  obtain ⟨h,h₃⟩ := concat_run h
  obtain ⟨h,h₂⟩ := concat_run h
  obtain ⟨h,h₁⟩ := concat_run h
  rw [← Nat.add_assoc] at h₂
  rw [← Nat.add_assoc,← Nat.add_assoc] at h₃
  obtain ⟨hz,hh⟩ := scan_value ha hx h
  have hm := marker_read hz m (p+1)
  have hv₁ := transfer_runs hm (lifted_value hz hx) h₁
  have hv₂ := transfer_runs hv₁ hm h₂
  have hv₃ := transfer_runs hm hv₂ h₃
  intro i
  have hi := hv₃ i
  simp only [GroupQuery.select,Function.comp_apply,hc,hh i,high_value hx i] at hi
  rw [tag_eq e i]
  exact hi

end Select

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Original Alphabet Active Keys Splice
section

/-! Keep a spectator contiguous after the two words while placing the bank computation on the other wires. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open Retained (front)
open ShuffleLift (slot slot_run slot_ket)
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open EffectiveLibraryBinary (nat_lt)
open scoped Classical InnerProductSpace
variable {k m n p d s : ℕ}

def appendLayout (e : Layout n k m) (s : ℕ) : Layout (n+s) (k+s) m :=
  (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
        ((Equiv.sumAssoc _ _ _).symm.trans
          ((Equiv.sumCongr e (Equiv.refl _)).trans finSumFinEquiv))))

theorem append_in (e : Layout n k m) (s : ℕ) (i : Fin k) :
    appendLayout e s (.inl (left k s i)) = left n s (e (.inl i)) := by
  unfold appendLayout left
  simp only [Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Equiv.symm_apply_apply]
  rfl

theorem append_out (e : Layout n k m) (s : ℕ) (i : Fin s) :
    appendLayout e s (.inl (right k s i)) = right n s i := by
  unfold appendLayout right
  simp only [Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Equiv.symm_apply_apply]
  rfl

theorem append_pack (e : Layout n k m) (a : Bits m) (x : Bits k) (v : Bits s) :
    pack (appendLayout e s) a (join x v) = join (pack e a x) v := by
  funext i
  obtain ⟨i,rfl⟩ := (appendLayout e s).surjective i
  cases i with
  | inr j =>
    rw [pack_right]
    change a j = join (pack e a x) v (left n s (e (.inr j)))
    rw [join_left,pack_right]
  | inl j =>
    rw [pack_left]
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin k ⊕ Fin s ≃ Fin (k+s)).surjective j
    cases j with
    | inl j =>
      change join x v (left k s j) = join _ _ (appendLayout e s (.inl (left k s j)))
      rw [join_left,append_in,join_left,pack_left]
    | inr j =>
      change join x v (right k s j) = join _ _ (appendLayout e s (.inl (right k s j)))
      rw [join_right,append_out,join_right]

def splice (d m s : ℕ) : Layout (d+(m+s)) (d+s) m :=
  promote (flat d (m+s)) (front m s)

theorem splice_pack (x : Bits d) (a : Bits m) (y : Bits s) :
    pack (splice d m s) a (join x y) = join x (join a y) := by
  have h := pack_promote (flat d (m+s)) (front m s) a y x
  rw [front,GridFlagAux.pack_turn] at h
  exact h

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Book Route TM
section

/-! Binary random access to all instructions and all output addresses of the sparse membership circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Select
open PulseSparse (hits key stop selected keys updates opened_rep)
open PulseRoute (low slots)
open PulseSlot.Variable.Physical.Masked.Link (group group_value)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)

theorem step_fast (hm : Fast M) (hp : Fast P) :
    Fast (fun u => step (M u) (P u)) :=
  fmul (fmul (fast_const 4) (fadd hp (fast_const 2))) hm

theorem time_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    Fast (fun u => time (K u) (M u) (P u)) :=
  fadd (fadd (fadd (charge_fast hk hm hp) (step_fast hm hp)) (step_fast hm hp))
    (step_fast hm hp)

theorem stage₀_fast (hn : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    Fast (fun u => stage₀ (L u) (K u) (M u) (P u)) :=
  fadd hn (charge_fast hk hm hp)

theorem stage₁_fast (hn : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    Fast (fun u => stage₁ (L u) (K u) (M u) (P u)) :=
  fadd (stage₀_fast hn hk hm hp) (step_fast hm hp)

theorem stage₂_fast (hn : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    Fast (fun u => stage₂ (L u) (K u) (M u) (P u)) :=
  fadd (stage₁_fast hn hk hm hp) (step_fast hm hp)

theorem answer_fast (hn : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    BinaryBank (fun u => answer (L u) (K u) (M u) (P u)) :=
  fun {_} hi => sent_fast (stage₂_fast hn hk hm hp) (fadd hp (fast_const 2)) hi

theorem rows_fast (hn : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hc : Fast C)
    (ha : BinaryBank F) (hx : BinaryBank G) :
    TableRows (fun u => rows (L u) (K u) (M u) (P u) (C u) (F u) (G u)) := by
  have hq := charge_fast hk hm hp
  have hs := step_fast hm hp
  have h₀ := stage₀_fast hn hk hm hp
  have h₁ := stage₁_fast hn hk hm hp
  have h₂ := stage₂_fast hn hk hm hp
  have hw := fadd hp (fast_const 2)
  have ht : BinaryBank (fun u => marker (L u) (P u+1)) := marker_fast hn (fadd hp (fast_const 1))
  intro i hi
  exact concat_fast (fadd (fadd hq hs) hs)
    (concat_fast (fadd hq hs) (concat_fast hq (scan_fast hn hk hm hp ha hx)
      (transfer_fast (M:=M) h₀ hw (high_fast hp hx) ht (lifted_fast hn hp hx)))
      (transfer_fast (M:=M) h₁ hw (hit_fast hn hk hm hp) (sent_fast h₀ hw) ht))
    (transfer_fast (M:=M) h₂ hw (C:=fun u _ => C u) (fun {_} _ => hc) ht
      (sent_fast h₁ hw)) hi

end Select

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Original Alphabet Active Keys Splice Uniform
section

/-! Uniform wire arithmetic for insertion at a fixed offset, plus all continuations. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open Retained (front)
open ShuffleLift (slot slot_run slot_ket)
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open EffectiveLibraryBinary (nat_lt)
open scoped Classical InnerProductSpace
variable {k m n p d s : ℕ}

def Inserts (d : ℕ) (e : Layout n k m) :=
  d ≤ k ∧ n = k+m ∧ ∀ i : Fin k, (e (.inl i)).val = if i.val < d then i.val else m + i.val

theorem splice_is (d m s : ℕ) : Inserts d (splice d m s) := by
  refine ⟨Nat.le_add_right _ _,by omega,?_⟩
  intro i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin d ⊕ Fin s ≃ Fin (d+s)).surjective i
  cases j with
  | inl j =>
    have h : splice d m s (.inl (left d s j)) = left d (m+s) j := by
      simp only [splice,left,promote,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,
        Equiv.symm_apply_apply]
      rfl
    change (splice d m s (.inl (left d s j))).val = if j.val < d then j.val else m+j.val
    rw [h,if_pos j.isLt]
    rfl
  | inr j =>
    have h : splice d m s (.inl (right d s j)) = right d (m+s) (right m s j) := by
      simp only [splice,right,promote,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,
        Equiv.symm_apply_apply]
      rfl
    change (splice d m s (.inl (right d s j))).val =
      if d+j.val < d then d+j.val else m+(d+j.val)
    rw [h]
    change d+(m+j.val) = _
    rw [if_neg (by omega)]
    omega

theorem Inserts.extend {e : Layout n k m} (he : Inserts d e) (s : ℕ) :
    Inserts d (appendLayout e s) := by
  obtain ⟨h,h',h''⟩ := he
  refine ⟨by omega,by omega,?_⟩
  intro i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin k ⊕ Fin s ≃ Fin (k+s)).surjective i
  cases j with
  | inl j =>
    rw [show finSumFinEquiv (.inl j : Fin k ⊕ Fin s) = left k s j from rfl,append_in]
    exact h'' j
  | inr j =>
    rw [show finSumFinEquiv (.inr j : Fin k ⊕ Fin s) = right k s j from rfl,append_out]
    change n+j.val = if k+j.val < d then k+j.val else m+(k+j.val)
    rw [if_neg (by omega)]
    omega

theorem splice_uniform {D M N K : ℕ → ℕ} {e : ∀ z, Layout (N z) (K z) (M z)}
    {V : ∀ z, Circuit (K z)} (hd : Fast D) (hm : Fast M) (hn : Fast N)
    (he : ∀ z, Inserts (D z) (e z)) (hv : Uniform parameters _ V) :
    Uniform parameters N (fun z => place (e z) (V z)) := by
  have hi := fast_id (α:=ℕ × ℕ)
  refine Rewire.uniform hv e id (SmallUniform.binary_k _) _ hn (fun _ => rfl)
    (fun z i => if i < D z then i else M z + i) ?_ (fun z i => ((he z).2.2 i).symm)
  have h₀ := A2TM.choose (nat_lt.comp (hi.snd.pair (hd.comp hi.fst))) hi.snd
    (fadd (hm.comp hi.fst) hi.snd)
  simpa only [Bool.decide_eq_true] using h₀

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Book Masked
section

/-! Decode the occupancy flag and group address directly from the masked letters, including nonzero spare letters. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Feed
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet asks)
open PulseSlot.Variable.Physical.Masked.Link (group group_value source mask_source)
open PulseRoute (mask)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)
open Unpack (symbol raw)
variable {u : Initial p 0 k} {α : State p b m k}

def initial (u : Initial p 0 k) := symbol (source u)
def lowKey (n p : ℕ) (X : DataBank) : DataBank := fun i => joinAt p (X i) (fixedWord n 0)

theorem lowKey_ready (h : Available n k (p+2) X) :
    Available (n+2) k (p+1) (lowKey n p X) := by
  intro i hi
  exact join_safe (fun j hj => (h i hi j (by omega)).trans_le (Nat.le_add_right _ _))
    (fixedWord_safe _ _ _)

theorem lowKey_fast (hn : Fast L) (hp : Fast P) (hx : BinaryBank F) :
    BinaryBank (fun u => lowKey (L u) (P u) (F u)) :=
  fun {_} hi {_} hj => joinAt_fast hp (hx hi) (fixedWord_fast hn (fast_const 0)) hj

theorem initial_bit (u : Initial p 0 k) (i : Fin k) (hj : z < p+1) :
    (initial u i).val.testBit z =
      if z < p then (mask u.2 i).val.testBit z else u.1 i := by
  have h : (initial u i).val.testBit z = (mask (source u) i).val.testBit z := by
    have ht := Unpack.middle (source u i) hj
    rw [Nat.zero_add] at ht
    exact ht
  rw [h,mask_source,group_value,show (mask u.2 i).val + _ =
    field p (u.1 i).toNat (mask u.2 i).val from rfl,field_bits (mask u.2 i).isLt]
  split
  · rfl
  rw [show z-p = 0 from by omega]
  cases u.1 i <;> rfl

theorem lowKey_value (hz : FixedPair v n) (h : values v X (initial u)) :
    values v (lowKey n p X) (fun i => PulseSparse.key (mask u.2 i)) := by
  intro i
  have hl : Encodes v p (X i.val) (mask u.2 i).val := by
    intro j hj
    rw [h i j (by omega),initial_bit u i (by omega),if_pos hj]
  have he : (PulseSparse.key (mask u.2 i)).val = field p 0 (mask u.2 i).val := by
    unfold SmallUniform.field
    simp [PulseSparse.key]
  rw [he]
  exact join_value (mask u.2 i).isLt hl (fixedWord_run hz 0 1)

theorem site (h : values v X (initial u)) (i : Fin k) :
    v (Select.high p X i.val) = u.1 i := by
  rw [Select.high,h i p (by omega),initial_bit u i (by omega),if_neg (lt_irrefl _)]

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Original Alphabet Active Keys Spectator
section

/-! The norm over physical seed words is exactly the coherent reference norm, even if the per-seed errors are different. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open Retained (front)
open ShuffleLift (slot slot_run slot_ket)
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open EffectiveLibraryBinary (nat_lt)
open scoped Classical InnerProductSpace
variable {k m n p d s : ℕ}

open PulseGrid (CircuitBound)
open ShuffleLift (slot_block)
variable {I : Type*}

def collect (e : Layout n k m) (u : Fin d → Bits m) (x : Fin d → Space k) :=
  ∑ i, slot e (u i) (x i)

theorem split_zero (e : Layout n k m) {r t : Bits m} (h : r ≠ t) (v w : Space k) :
    ⟪slot e r v, slot e t w⟫_ℂ = 0 := by
  rw [← (split e).inner_map_map,PiLp.inner_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [slot_block, slot_block]
  by_cases hj : j = r
  · subst j
    simp [h]
  · simp [hj]

theorem collected (e : Layout n k m) (u : Fin d → Bits m) (hu : Function.Injective u)
    (x : Fin d → Space k) :
    ‖collect e u x‖^2 = ∑ i, ‖x i‖^2 := by
  apply Complex.ofReal_injective
  have h : ⟪collect e u x,collect e u x⟫_ℂ = (‖collect e u x‖:ℂ)^2 := inner_self_eq_norm_sq_to_K _
  rw [Complex.ofReal_sum,Complex.ofReal_pow,← h,collect,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum,Finset.sum_eq_single i]
  · rw [inner_self_eq_norm_sq_to_K,LinearIsometry.norm_map,Complex.ofReal_pow]
    rfl
  · exact fun j _ hj => split_zero e (hu.ne hj.symm) _ _
  · simp

theorem branch_mass (e : Layout n k m) (u : Fin d → Bits m) (hu : Function.Injective u)
    (V : Circuit k) (x y : Fin d → Space k) :
    ‖run (place e V) (collect e u x) - collect e u y‖^2 =
      ∑ i, ‖run V (x i) - y i‖^2 := by
  have h : run (place e V) (collect e u x) - collect e u y =
      collect e u (fun i => run V (x i) - y i) := by
    simp only [collect,map_sum,slot_run,map_sub,Finset.sum_sub_distrib]
  rw [h,collected e u hu]

theorem spectator_bound {x y : I → Fin d → Space k} {V : Circuit k} {ε : ℝ}
    (e : Layout n k m) (u : I → Fin d → Bits m)
    (hu : ∀ i, Function.Injective (u i)) (h : CircuitBound V x y ε) :
    let f := fun i => ‖run (place e V) (collect e (u i) (x i)) - collect e (u i) (y i)‖^2
    Summable f ∧ Real.sqrt (∑' i, f i) ≤ ε := by
  intro f
  simp only [f,branch_mass e _ (hu _)]
  exact h

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Book Ask
section

/-! Generate the request tape coherently. Repeated requested groups are retained through the first stable join. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Feed
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet asks)
open PulseSlot.Variable.Physical.Masked.Link (group group_value source mask_source)
open PulseRoute (mask)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)
open Unpack (symbol raw)
variable {u : Initial p 0 k} {α : State p b m k}

def fee (k p : ℕ) := 2+4*(p+1)*k
def collect (n k p : ℕ) (X : DataBank) :=
  concatAt 2 firstPair
    (transfer (n+2) k (p+1) (Select.high p X) (lowKey n p X) (marker n p))
def requests (n p : ℕ) := sent (n+2) (p+1)
theorem live (h : Available n k (p+2) X) :
    Live n (fee k p) (collect n k p X) := by
  apply concat_safe (firstPair_safe _)
  exact transfer_live (fun i hi => (h i hi p (by omega)).trans_le (Nat.le_add_right _ _))
    (lowKey_ready h) (marker_ready _ _ _)

theorem ready (n k p : ℕ) : Available (n+fee k p) k (p+1) (requests n p) := by
  rw [fee,← Nat.add_assoc]
  exact transfer_ready _ _ _

theorem read (hx : values v X (initial u)) (h : Runs n (fee k p) (collect n k p X) v) :
    FixedPair v n ∧ values v (requests n p) (codeQ (asks u)) := by
  obtain ⟨h₁,h₂⟩ := concat_run h
  have hz := firstPair_run h₁
  refine ⟨hz,?_⟩
  have he := transfer_runs (lowKey_value hz hx) (marker_read hz k p) h₂
  intro i
  have hi := he i
  rw [GroupQuery.select,Function.comp_apply,site hx i] at hi
  rw [codeQ,asks]
  cases h : u.1 i <;> simp only [h,Bool.false_eq_true,if_false,if_true] at hi ⊢ <;> exact hi

theorem fee_fast (hk : Fast K) (hp : Fast P) :
    Fast (fun z => fee (K z) (P z)) :=
  fadd (fast_const 2) (fmul (fmul (fast_const 4) (fadd hp (fast_const 1))) hk)

theorem collect_fast (hn : Fast L) (hk : Fast K) (hp : Fast P) (hx : BinaryBank F) :
    TableRows (fun z => collect (L z) (K z) (P z) (F z)) :=
  fun {_} hi => concat_fast (fast_const 2) firstPair_fast
    (transfer_fast (M:=K) (fadd hn (fast_const 2)) (fadd hp (fast_const 1))
      (Select.high_fast hp hx) (lowKey_fast hn hp hx) (marker_fast hn hp)) hi

theorem requests_fast (hn : Fast L) (hp : Fast P) :
    BinaryBank (fun z => requests (L z) (P z)) :=
  fun {_} hi => sent_fast (fadd hn (fast_const 2)) (fadd hp (fast_const 1)) hi

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Original Alphabet Active Keys Spectator Wire
section

/-! Factor the serialized signals through one insertion of the retained spectator. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open Retained (front)
open ShuffleLift (slot slot_run slot_ket)
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open EffectiveLibraryBinary (nat_lt)
open scoped Classical InnerProductSpace
variable {k m n p d s : ℕ}

open ClockLift
open Interlock.Packet (attachAll)
open Port (span)
open Fan (Planes bytes)
variable {r c g B : ℕ}

theorem append_slot (e : Layout n k m) (a : Bits m) (x : Space k) (v : Bits s) :
    slot (appendLayout e s) a (slot (flat k s) v x) = slot (flat n s) v (slot e a x) := by
  rw [← expand x]
  simp only [map_sum,map_smul,slot_ket]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun b => x i • ket b) (append_pack e a i v)

theorem append_clean (e : Layout n k m) (a : Bits m) (x : Space k) (s : ℕ) :
    slot (appendLayout e s) a (clean _ s x) = clean _ s (slot e a x) := by
  rw [← expand x]
  simp only [map_sum,map_smul,slot_ket,clean_ket]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun b => x i • ket b) (append_pack e a i (zeros s))

def shellLayout (e : Layout n k m) (g r c s : ℕ) :=
  let u := bytes r (2*c)
  appendLayout (appendLayout (appendLayout (appendLayout
    (appendLayout e (g*u)) (g*(span c+u))) 1) (g*Cell.head r c)) s

theorem ladder (e : Layout n k m) (a : Bits m) (x : Space k) (v : Bits s) (p r : ℕ) :
    slot (appendLayout (appendLayout (appendLayout (appendLayout e s) p) 1) r) a
      (clean _ r (clean _ 1 (clean _ p (slot (flat k s) v x)))) =
    clean _ r (clean _ 1 (clean _ p (slot (flat n s) v (slot e a x)))) := by
  rw [append_clean,append_clean,append_clean,append_slot]

theorem shell_append (e : Layout (n+B*span c) (k+B*span c) m)
    (a : Bits m) (b : Fin g → Planes r (2*c)) (s : ℕ) (x : Space (k+B*span c)) :
    slot (shellLayout e g r c s) a (attachAll k B g r c s b x) =
      attachAll n B g r c s b (slot e a x) := by
  rw [attachAll,attachAll,Select.attach_ket,Select.attach_ket]
  unfold shellLayout
  dsimp only
  erw [append_slot]
  unfold Active.input ClockLift.inlet ClockLift.start Fan.start
  have hl := ladder e a x (ClockLift.bundle (ClockLift.arrays b))
    (g*(span c+bytes r (2*c))) (g*Cell.head r c)
  exact congrArg (slot (flat _ s) (zeros s)) hl

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Book Program
section

/-! The raw active word, stored keys and oscillator payloads drive one program for expansion and row queries. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Feed
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet asks)
open PulseSlot.Variable.Physical.Masked.Link (group group_value source mask_source)
open PulseRoute (mask)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)
open Unpack (symbol raw)
variable {u : Initial p 0 k} {α : State p b m k}

def effort (m k p b : ℕ) := fee k p + issueCost m k p b + Select.time k m p
def atMark (n m k p b : ℕ) := n+fee k p+expandCost m k p b
def atSend (n m k p b : ℕ) := n+(fee k p+issueCost m k p b)
def runRows (n m k p b : ℕ) (A X Y : DataBank) :=
  let z := atMark n m k p b
  concatAt (fee k p+issueCost m k p b)
    (concatAt (fee k p) (collect n k p A)
      (issue (n+fee k p) m k p b X Y (requests n p)))
    (Select.rows (atSend n m k p b) k m p (flag z p) (requests n p) (chosenX z p b))

def half (m p b : ℕ) := size m p b + m*(p+2)
def bits (n m k p b : ℕ) :=
  let z := atMark n m k p b
  joinAt (size m p b) (packed m p b (flag z p) (chosenX z p b) (chosenY z p b))
    (interleave (p+2) (Select.answer (atSend n m k p b) k m p))
def output (e : PulseSparse.Frame p b m k) :=
  glue (size m p b) (exposed e) (words (Select.tag e))
def input (e : PulseSparse.Frame p b m k) :=
  glue (size m p b) (saved e) (fun _ => false)

theorem main (ht : ReadyRows n (p+1) b m X Y) (ha : Available n k (p+2) A) :
    Live n (effort m k p b) (runRows n m k p b A X Y) ∧
    SmallUniform.Accepts (n+effort m k p b) (half m p b) (bits n m k p b) := by
  let z := atMark n m k p b
  have hr := ready n k p
  have hi := issue_safe (weaker ht (Nat.le_add_right n _)) hr
  have hs : flag z p < atSend n m k p b ∧ ReadyRows (atSend n m k p b) (p+1) b m
      (chosenX z p b) (chosenY z p b) := by
    rw [atSend,← Nat.add_assoc]
    exact issue_ready _ _ _ _ _
  have h : n+fee k p ≤ atSend n m k p b := by unfold atSend; omega
  have hu := Select.safe hs.1 (fun i hi => (hr i hi).weaken h) hs.2.1
  refine ⟨concat_safe (concat_safe (live ha) hi) hu,?_⟩
  rw [effort,← Nat.add_assoc]
  exact join_safe ((packed_safe hs.2 hs.1).weaken (Nat.le_add_right _ _))
    (interleave_safe (Select.ready (atSend n m k p b) k m p))

set_option maxHeartbeats 800000 in
theorem run_value (ha : values v A (initial α.data.1)) (ht : RecordInputs v (stored (sheet α)).1 X Y)
    (h : Runs n (effort m k p b) (runRows n m k p b A X Y) v) :
    FixedPair v n ∧ Has v (bits n m k p b) (half m p b) (output (sheet α)) := by
  obtain ⟨h,h₃⟩ := concat_run h
  obtain ⟨h₁,h₂⟩ := concat_run h
  obtain ⟨hz,hq⟩ := read ha h₁
  have hq' : values v (requests n p) (codeQ (sheet α).q) := hq
  obtain ⟨hf,hr⟩ := issue_run (e:=sheet α) ht hq' h₂
  let z := atMark n m k p b
  have hx : values v (chosenX z p b) (PulseSparse.keys (opened (sheet α)).2.1) :=
    fun i => (hr i).1
  have hs := Select.value (n:=atSend n m k p b) (e:=sheet α) hf hq' hx h₃
  have he : Has v (packed m p b (flag z p) (chosenX z p b) (chosenY z p b))
      (size m p b) (exposed (sheet α)) := packed_value hr hf
  exact ⟨hz,he.join (values_out hs)⟩

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Program TM
section

/-! Binary addressing of the combined program, including all variable sparse row offsets. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Feed
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet asks)
open PulseSlot.Variable.Physical.Masked.Link (group group_value source mask_source)
open PulseRoute (mask)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)
open Unpack (symbol raw)
variable {u : Initial p 0 k} {α : State p b m k}

theorem effort_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun u => effort (M u) (K u) (P u) (W u)) :=
  fadd (fadd (fee_fast hk hp) (issueCost_fast hm hk hp hb)) (Select.time_fast hk hm hp)

theorem half_fast (hm : Fast M) (hp : Fast P) (hb : Fast W) :
    Fast (fun u => half (M u) (P u) (W u)) :=
  fadd (size_fast hm hp hb) (fmul hm (fadd hp (fast_const 2)))

theorem atMark_fast (hn : Fast L) (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun u => atMark (L u) (M u) (K u) (P u) (W u)) :=
  fadd (fadd hn (fee_fast hk hp)) (expandCost_fast hm hk hp hb)

theorem atSend_fast (hn : Fast L) (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun u => atSend (L u) (M u) (K u) (P u) (W u)) :=
  fadd hn (fadd (fee_fast hk hp) (issueCost_fast hm hk hp hb))

theorem runRows_fast (hn : Fast L) (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W)
    (ha : BinaryBank F) (hx : BinaryBank G) (hy : BinaryBank H) :
    TableRows (fun u => runRows (L u) (M u) (K u) (P u) (W u) (F u) (G u) (H u)) := by
  have hf := fee_fast hk hp
  have hz := atMark_fast hn hm hk hp hb
  have ht := atSend_fast hn hm hk hp hb
  intro i hi
  exact concat_fast (fadd hf (issueCost_fast hm hk hp hb))
    (concat_fast hf (collect_fast hn hk hp ha)
      (issue_fast (fadd hn hf) hm hk hp hb hx hy (requests_fast hn hp)))
    (Select.rows_fast ht hk hm hp (flag_fast hz hp) (requests_fast hn hp)
      (chosen_fast hz hp hb).1) hi

theorem bits_fast (hn : Fast L) (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    TableBits (fun u => bits (L u) (M u) (K u) (P u) (W u)) := by
  have hz := atMark_fast hn hm hk hp hb
  have ht := atSend_fast hn hm hk hp hb
  have he := chosen_fast hz hp hb
  intro i hi
  exact joinAt_fast (size_fast hm hp hb) (packed_fast hm hp hb (flag_fast hz hp) he.1 he.2)
    (interleave_fast (fadd hp (fast_const 2)) (Select.answer_fast ht hk hm hp)) hi

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Layout
section

/-! One contiguous masked word and one sparse register. The query tail starts clean. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Feed
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet asks)
open PulseSlot.Variable.Physical.Masked.Link (group group_value source mask_source)
open PulseRoute (mask)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)
open Unpack (symbol raw)
variable {u : Initial p 0 k} {α : State p b m k}

def ports (k p : ℕ) := raw k (p+1) 0
def inputs (m k p b : ℕ) := ports k p + half m p b
def entry (p : ℕ) := wordAt 0 (p+2)
def names (k p : ℕ) := wordAt (ports k p) (p+1)
def dataAt (m k p b : ℕ) := wordAt (ports k p + m*(p+1)) b

theorem format (m k p b : ℕ) :
    let n := inputs m k p b
    ReadyRows n (p+1) b m (names k p) (dataAt m k p b) ∧
      Available n k (p+2) (entry p) := by
  dsimp only [inputs,half,size]
  have he : ports k p = k*(p+2) := rfl
  refine ⟨⟨available ?_,available ?_⟩,available ?_⟩ <;> omega

theorem readTable {f : ℕ → Bool} {a : Bool} (h : ∀ i < inputs m k p b,
    v i = GroupFlat.front (ports k p) (half m p b) (words (initial u))
      (glue (size m p b) (imageBits t a) f) i) :
    RecordInputs v t (names k p) (dataAt m k p b) ∧ values v (entry p) (initial u) := by
  have he (i : ℕ) (hi : i < size m p b) : v (ports k p+i) = imageBits t a i := by
    rw [h _ (by unfold inputs half; omega),GroupFlat.front,if_neg (by omega),GroupFlat.get,
      Nat.add_sub_cancel_left,if_pos (by unfold half; omega),glue,if_pos hi]
  have hx : values v (names k p) (fun i => (t i).1) := by
    apply values_in
    intro i hi
    rw [he i (by unfold size; omega),imageBits,glue,if_pos hi]
  have hy : values v (dataAt m k p b) (fun i => (t i).2) := by
    apply values_in
    intro i hi
    rw [Nat.add_assoc,he _ (by unfold size; omega),imageBits,glue,if_neg (by omega),
      Nat.add_sub_cancel_left,glue,if_pos hi]
  refine ⟨fun i => ⟨hx i,hy i⟩,values_in ?_⟩
  intro i hi
  have hj : i < ports k p := hi
  rw [Nat.zero_add,h i (by unfold inputs; omega),GroupFlat.front,if_pos hj]

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Layout Safe
section

/-! Both passes of the reversible setup obey the exact physical address limits. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Feed
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet asks)
open PulseSlot.Variable.Physical.Masked.Link (group group_value source mask_source)
open PulseRoute (mask)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)
open Unpack (symbol raw)
variable {u : Initial p 0 k} {α : State p b m k}

def opening (m k p b : ℕ) :=
  runRows (inputs m k p b) m k p b (entry p) (names k p) (dataAt m k p b)
def closing (m k p b : ℕ) :=
  release (inputs m k p b) m p b (names k p) (dataAt m k p b)
def openBits (m k p b : ℕ) :=
  let n := inputs m k p b
  buffer n (half m p b) (bits n m k p b)
def closeBits (m k p b : ℕ) :=
  let n := inputs m k p b
  buffer n (half m p b) (joinAt (size m p b)
    (packed m p b n (lastX (n+2) m p b b) (lastY (n+2) m p b b)) (fun _ => n))

theorem opening_valid (m k p b : ℕ) :
    Live (inputs m k p b) (effort m k p b) (opening m k p b) ∧
    Results (inputs m k p b) (half m p b) (effort m k p b) (openBits m k p b) := by
  obtain ⟨ht,ha⟩ := format m k p b
  obtain ⟨hf,he⟩ := main ht ha
  exact ⟨hf,GroupFlat.buffer_safe he (by unfold effort fee; omega) _⟩

theorem closing_valid (m k p b : ℕ) :
    Live (inputs m k p b) (releaseCost m p b) (closing m k p b) ∧
    Results (inputs m k p b) (half m p b) (releaseCost m p b) (closeBits m k p b) := by
  obtain ⟨ht,ha⟩ := release_safe (format m k p b).1
  have hr : 0 < releaseCost m p b := by unfold releaseCost; omega
  have h : inputs m k p b < inputs m k p b + releaseCost m p b := Nat.lt_add_of_pos_right hr
  exact ⟨ht,GroupFlat.buffer_safe (join_safe (packed_safe ha h) (fun _ _ => h)) hr _⟩

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Gate List
section

/-! Explicit sparse setup circuit controlled directly by the retained masked alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Feed
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet asks)
open PulseSlot.Variable.Physical.Masked.Link (group group_value source mask_source)
open PulseRoute (mask)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)
open Unpack (symbol raw)
variable {u : Initial p 0 k} {α : State p b m k}
open PulseRoutePlace (relabel relabel_length)
def work (m k p b : ℕ) := effort m k p b + releaseCost m p b
abbrev room (m k p b : ℕ) :=
  GroupFlat.width (ports k p) (half m p b) (work m k p b)
def load (m k p b : ℕ) : Circuit (room m k p b) :=
  GroupFlat.device (s:=ports k p) (n:=half m p b) (opening_valid m k p b).1
    (opening_valid m k p b).2 (Nat.le_add_right _ _)
def erase (m k p b : ℕ) : Circuit (room m k p b) :=
  GroupFlat.device (s:=ports k p) (n:=half m p b) (closing_valid m k p b).1
    (closing_valid m k p b).2 (Nat.le_add_left _ _)
def circuit (m k p b : ℕ) :=
  load m k p b ++ relabel (GroupFlat.swap (ports k p) (half m p b) (work m k p b))
    (erase m k p b)

theorem gates (m k p b : ℕ) :
    (circuit m k p b).length ≤ 2*(12*work m k p b+(half m p b+1)) := by
  rw [circuit,List.length_append,relabel_length,two_mul]
  exact Nat.add_le_add
    (GroupFlat.cost (s:=ports k p) (n:=half m p b)
      (opening_valid _ _ _ _).1 (opening_valid _ _ _ _).2 _)
    (GroupFlat.cost (s:=ports k p) (n:=half m p b)
      (closing_valid _ _ _ _).1 (closing_valid _ _ _ _).2 _)

def basis (u : Initial p 0 k) (x y : ℕ → Bool) : Space (room m k p b) :=
  ket (GroupFlat.state (ports k p) (half m p b) (work m k p b) (words (initial u)) x y)
def start (α : State p b m k) := basis (m:=m) (b:=b) α.data.1 (input (sheet α)) (fun _ => false)
def finishState (α : State p b m k) := basis (m:=m) (b:=b) α.data.1 (fun _ => false) (output (sheet α))

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Gate Action
section

/-! Exact forward and inverse support on arbitrary masked words, including overflow. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Feed
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet asks)
open PulseSlot.Variable.Physical.Masked.Link (group group_value source mask_source)
open PulseRoute (mask)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)
open Unpack (symbol raw)
variable {u : Initial p 0 k} {α : State p b m k}

theorem loaded (α : State p b m k) :
    run (load m k p b) (start α) =
      basis (m:=m) (b:=b) α.data.1 (input (sheet α)) (output (sheet α)) := by
  refine GroupFlat.output (s:=ports k p) (n:=half m p b) (opening_valid m k p b).1
    (opening_valid m k p b).2 (u:=work m k p b) (Nat.le_add_right _ _) _ _ _ _ ?_
  intro v hv h i _
  obtain ⟨ht,ha⟩ := readTable (t:=(stored (sheet α)).1) (u:=α.data.1) (a:=false)
    (f:=fun _ => false) hv
  obtain ⟨hz,hr⟩ := run_value (α:=α) ha ht h
  have he := GroupFlat.buffer_read hr hz.1 i
  unfold openBits inputs
  rw [he]
  simp [GroupFlat.get]

theorem erased (α : State p b m k) :
    run (erase m k p b) (basis (m:=m) (b:=b) α.data.1 (output (sheet α)) (input (sheet α))) =
      basis (m:=m) (b:=b) α.data.1 (output (sheet α)) (fun _ => false) := by
  refine GroupFlat.output (s:=ports k p) (n:=half m p b) (closing_valid m k p b).1
    (closing_valid m k p b).2 (u:=work m k p b) (Nat.le_add_left _ _) _ _ _ _ ?_
  intro v hv h i _
  obtain ⟨ht,_⟩ := readTable (t:=(opened (sheet α)).2.1) (u:=α.data.1)
    (a:=blocked (sheet α)) (f:=words (Select.tag (sheet α))) hv
  have hr := recover (e:=sheet α) ht h
  have hz := (firstPair_run (concat_run h).1).1
  have hx : Has v (fun _ => inputs m k p b) (m*(p+2)) (fun _ => false) := fun _ _ => hz
  have he := GroupFlat.buffer_read ((packed_value hr hz).join hx) hz i
  unfold closeBits inputs
  unfold inputs at he
  unfold half at he ⊢
  rw [he]
  simp [GroupFlat.get,input,saved]

theorem action (α : State p b m k) :
    run (circuit m k p b) (start α) = finishState α := by
  rw [circuit,run_append,loaded]
  exact GroupFlat.swapped (e:=words (initial α.data.1)) (x:=output (sheet α)) (y:=input (sheet α))
    (z:=fun _ => false) (erased α)

theorem coherent {I : Type*} [Fintype I] (y : I → State p b m k) (c : I → ℂ) :
    let U := circuit m k p b
    let x := ∑ i, c i • start (y i)
    let z := ∑ i, c i • finishState (y i)
    run U x = z ∧ run (dagger U) z = x := by
  intro U x z
  have h : run U x = z := by simp only [U,x,z,map_sum,map_smul,action]
  exact ⟨h,by rw [← h,run_dagger,LinearIsometryEquiv.symm_apply_apply]⟩

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Gate Offsets
section

/-! Binary register offsets and gate indices for the complete masked sparse setup. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Feed
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet asks)
open PulseSlot.Variable.Physical.Masked.Link (group group_value source mask_source)
open PulseRoute (mask)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)
open Unpack (symbol raw)
variable {u : Initial p 0 k} {α : State p b m k}

theorem ports_fast (hk : Fast K) (hp : Fast P) :
    Fast (fun z => ports (K z) (P z)) :=
  fmul hk (fadd (fadd (fadd hp (fast_const 1)) (fast_const 0)) (fast_const 1))

theorem inputs_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun z => inputs (M z) (K z) (P z) (W z)) :=
  fadd (ports_fast hk hp) (half_fast hm hp hb)

theorem work_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun z => work (M z) (K z) (P z) (W z)) :=
  fadd (effort_fast hm hk hp hb) (releaseCost_fast hm hp hb)

theorem room_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun z => room (M z) (K z) (P z) (W z)) :=
  flatWidth_fast (inputs_fast hm hk hp hb) (half_fast hm hp hb) (work_fast hm hk hp hb)

theorem offsets (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    BinaryBank (fun z => names (K z) (P z)) ∧
    BinaryBank (fun z => dataAt (M z) (K z) (P z) (W z)) ∧
    BinaryBank (fun z => entry (P z)) :=
  ⟨wordAt_fast (ports_fast hk hp) (fadd hp (fast_const 1)),
    wordAt_fast (fadd (ports_fast hk hp) (prefix_fast hm hp)) hb,
    wordAt_fast (fast_const 0) (fadd hp (fast_const 2))⟩

theorem opening_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    TableRows (fun z => opening (M z) (K z) (P z) (W z)) := by
  have h := offsets hm hk hp hb
  intro i hi
  exact runRows_fast (inputs_fast hm hk hp hb) hm hk hp hb h.2.2 h.1 h.2.1 hi

theorem closing_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    TableRows (fun z => closing (M z) (K z) (P z) (W z)) := by
  have h := offsets hm hk hp hb
  intro i hi
  exact release_fast (inputs_fast hm hk hp hb) hm hp hb h.1 h.2.1 hi

theorem opened_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    TableBits (fun z => openBits (M z) (K z) (P z) (W z)) := by
  have h := inputs_fast hm hk hp hb
  intro i hi
  exact GroupFlat.buffer_fast h (half_fast hm hp hb) (bits_fast h hm hk hp hb) hi

set_option maxHeartbeats 800000 in
theorem closed_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    TableBits (fun z => closeBits (M z) (K z) (P z) (W z)) := by
  have h := inputs_fast hm hk hp hb
  have hs := last_fast (fadd h (fast_const 2)) hm hp hb hb
  have hu : TableBits (fun z => (fun _ => inputs (M z) (K z) (P z) (W z))) :=
    fun {_} _ => h
  intro i hi
  exact GroupFlat.buffer_fast h (half_fast hm hp hb)
    (joinAt_fast (size_fast hm hp hb) (packed_fast hm hp hb h hs.1 hs.2) hu) hi

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end
