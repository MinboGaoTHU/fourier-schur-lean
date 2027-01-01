import Reference.PulseCircuits.MaskedWires
import Reference.PulseCircuits.VariableSites

-- Pulse Slot Masked Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform generation on the physical register including the contiguous scratch suffix. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (width code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open OriginalAlphabet.ClockLift (Stripe.merge Stripe.joined)
variable {N P W S : ℕ → ℕ} {A E : ℕ → Bool}

open OriginalAlphabet (dataSize dataWires pairIndex pairIndex_left pairIndex_right letterIndex)
open OriginalAlphabet (letterIndex_val)
open OriginalAlphabet.ClockLift

variable {R : ℕ → Bool}

theorem uniform_both {C D : ∀ z, Circuit (N z)} (hN : Fast N)
    (hc : Uniform parameters N C) (hd : Uniform parameters N D) :
    Uniform parameters (fun z => N z+N z) (fun z => both (C z) (D z)) := by sorry

def total (K p w : ℕ) := (K+K)*(p+w+2)+(K+K)*1

theorem total_fast (hN : Fast N) (hp : Fast P) (hw : Fast W) :
    Fast (fun z => total (N z) (P z) (W z)) := by sorry

theorem wire_uniform {V : ∀ z, Circuit (N z*(S z+1)+N z*(S z+1))} (hN : Fast N) (hs : Fast S)
    (hv : Uniform parameters _ V) :
    Uniform parameters (fun z => (N z+N z)*S z+(N z+N z)*1)
      (fun z => relabel (wire (N z) (S z)) (V z)) := by sorry

theorem duo_uniform (hn : ∀ i, 0 < N i) (hN : Fast N) (hp : Fast P) (hw : Fast W)
    (ha : Fast A) (hr : Fast R) :
    Uniform parameters (fun z => N z*(P z+W z+3)+N z*(P z+W z+3))
      (fun z => duo (N z) (P z) (W z) (A z) (R z)) := by sorry

theorem generated (hn : ∀ i, 0 < N i) (hN : Fast N) (hp : Fast P) (hw : Fast W)
    (ha : Fast A) (hr : Fast R) :
    Uniform parameters (fun z => total (N z) (P z) (W z))
      (fun z => circuit (N z) (P z) (W z) (A z) (R z)) := by sorry

theorem inverse_generated (hn : ∀ i, 0 < N i) (hN : Fast N) (hp : Fast P) (hw : Fast W)
    (ha : Fast A) (hr : Fast R) :
    Uniform parameters (fun z => total (N z) (P z) (W z))
      (fun z => dagger (circuit (N z) (P z) (W z) (A z) (R z))) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Pulse Slot Masked Clean
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Norm preservation upgrades the compressed matrix identity to an equality including all workspace, and also gives the inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open scoped InnerProductSpace
variable {m : ℕ}

theorem full_action (J : Space n →ₗᵢ[ℂ] Space m) (U : Circuit n) (V : Circuit m)
    (h : ∀ x y : Bits n, ⟪J (ket y),run V (J (ket x))⟫_ℂ =
      ⟪ket y,run U (ket x)⟫_ℂ) (z : Space n) :
    run V (J z) = J (run U z) := by sorry

theorem reverse_action (J : Space n →ₗᵢ[ℂ] Space m) (U : Circuit n) (V : Circuit m)
    (h : ∀ z, run V (J z) = J (run U z)) (z : Space n) :
    run (dagger V) (J z) = J (run (dagger U) z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Pulse Slot Masked Install
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Full-space intertwining for every input on both words, with no workspace garbage. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (width code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open OriginalAlphabet.ClockLift (Stripe.merge Stripe.joined)
variable {N P W S : ℕ → ℕ} {A E : ℕ → Bool}

open OriginalAlphabet (dataSize dataWires pairIndex pairIndex_left pairIndex_right letterIndex)
open OriginalAlphabet (letterIndex_val)
open OriginalAlphabet.ClockLift

def loaded (K p w : ℕ) : Space (width (Pair p w K)) →ₗᵢ[ℂ]
    Space ((K+K)*(p+w+2)+(K+K)*1) :=
  (Model.clean (dataSize K K (digits p w)) ((K+K)*1)).comp
    (transport (wires K p w).symm).toLinearIsometry

theorem loaded_ket (x : Pair p w K) : loaded K p w (ket (code x)) = ket (ready x) := by sorry

theorem install (a r : Bool) {C D : Circuit (width (Initial p w K))}
    (hc : realizes K p w a (!r) C) (hd : realizes K p w a r D)
    (x : Space (width (Pair p w K))) :
    run (circuit K p w a r) (loaded K p w x) = loaded K p w (run (both C D) x) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Pulse Slot Masked Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The printed basis change on both words, including dual letters, arbitrary spare contents and all length sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (width code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open OriginalAlphabet.ClockLift (Stripe.merge Stripe.joined)
variable {N P W S : ℕ → ℕ} {A E : ℕ → Bool}

open OriginalAlphabet (dataSize dataWires pairIndex pairIndex_left pairIndex_right letterIndex)
open OriginalAlphabet (letterIndex_val)
open OriginalAlphabet.ClockLift

open HaarDynamics HaarTail HaarPulse HaarPulse.Pulse HaarLoops FockUnitary PulseGrid
open PulseRoute RoutingRecord
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner

def basis (K p w : ℕ) (y : PulseChoice) := circuit K p w y.2.1 y.1

theorem action (dual : Bool) (y : PulseChoice)
    (c : Frame p w K k) (f : Frame p w K l) (v : States k l (2^p) (2^w)) :
    run (basis K p w y) (loaded K p w (registerPair c f v)) =
      loaded K p w (registerPair c f (routeBasis k l (chosen (2^w) ⟨p,rfl⟩ dual y) v)) := by sorry

theorem uncompute (dual : Bool) (y : PulseChoice)
    (c : Frame p w K k) (f : Frame p w K l) (v : States k l (2^p) (2^w)) :
    run (dagger (basis K p w y))
      (loaded K p w (registerPair c f (routeBasis k l (chosen (2^w) ⟨p,rfl⟩ dual y) v))) =
      loaded K p w (registerPair c f v) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end
