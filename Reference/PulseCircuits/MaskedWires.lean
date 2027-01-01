import Reference.PulseCircuits.MaskedLetter

-- Pulse Slot Masked Wires
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Move the clean wire of every slot to one contiguous scratch register. All shuffles are wire relabelings. -/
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

def wire (K n : ℕ) : Fin (K*(n+1)+K*(n+1)) ≃ Fin ((K+K)*n+(K+K)*1) :=
  (cut K (n+1)).trans (Stripe.merge (K+K) n 1)

def ready (x : Pair p w K) := join (words x) (zeros ((K+K)*1))

theorem organized (x : Pair p w K) :
    ready x ∘ wire K (p+w+2) = together x := by sorry

def circuit (K p w : ℕ) (a r : Bool) :=
  relabel (wire K (p+w+2)) (duo K p w a r)

theorem price (K p w : ℕ) (a r : Bool) :
    (circuit K p w a r).length = K*cost p a := by sorry

theorem circuit_entry (a r : Bool) (x y : Pair p w K) {C D : Circuit (width (Initial p w K))}
    (hc : realizes K p w a (!r) C) (hd : realizes K p w a r D) :
    run (circuit K p w a r) (ket (ready x)) (ready y) =
    run (both C D) (ket (code x)) (code y) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end
