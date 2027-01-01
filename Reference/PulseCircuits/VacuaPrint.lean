import Reference.AlphabetCircuits.ClockFan
import Reference.SparsePulses.SampleFull
import Reference.CircuitPrimitives.CountPhase
import Reference.Gaussian.StatePreparation

-- Pulse Slot Vacua Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The per-coordinate list is permitted to be empty. A cancelling pair on its
first wire pays for iterating through the coordinates, even on such inputs. -/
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

def marker (n : ℕ) : Circuit n :=
  if h : 0 < n then [SmallUniform.bitNot ⟨0,h⟩] else []

def marked (C : Circuit n) := C ++ marker n ++ dagger (marker n)

theorem marked_run (C : Circuit n) (x : Space n) : run (marked C) x = run C x := by sorry

theorem marked_cost (C : Circuit n) (hn : 0 < n) :
    (marked C).length = C.length + 2 := by sorry

theorem marked_uniform (hw : Fast W) (hp : ∀ i, 0 < W i)
    {C : ∀ i, Circuit (W i)} (hC : Uniform parameters W C) :
    Uniform parameters W (fun i => marked (C i)) := by sorry

def assemble (s k a : ℕ) (C : Circuit (k+a)) : Circuit (s*k+s*a) :=
  relabel (merge s k a) (bank (fun _ : Fin s => marked C))

theorem count (s k a : ℕ) (C : Circuit (k+a)) (hk : 0 < k) :
    (assemble s k a C).length = s*(C.length + 2) := by sorry

theorem unmark (s : ℕ) (C : Circuit n) :
    run (bank (fun _ : Fin s => marked C)) (ket (zeros (s*n))) =
      run (bank (fun _ : Fin s => C)) (ket (zeros (s*n))) := by sorry

theorem action (s k a : ℕ) (C : Circuit (k+a)) :
    run (assemble s k a C) (ket (zeros (s*k+s*a))) =
      transport (merge s k a)
        (run (bank (fun _ : Fin s => C)) (ket (zeros (s*(k+a))))) := by sorry

theorem generated (hs : Fast S) (hk : Fast K) (ha : Fast A)
    (hp : ∀ i, 0 < S i) (hq : ∀ i, 0 < K i)
    {C : ∀ i, Circuit (K i + A i)}
    (hc : Uniform parameters _ C) :
    Uniform parameters (fun i => S i * K i + S i * A i)
      (fun i => assemble (S i) (K i) (A i) (C i)) ∧
    Uniform parameters (fun i => S i * K i + S i * A i)
      (fun i => dagger (assemble (S i) (K i) (A i) (C i))) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end
