import Reference.PulseGeneration.BookPulseStep

-- Pulse Slot Vacua Sparse Wrap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single table initialization and cleanup surround the whole execution,
including all physical repetitions. The trace count is unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary
open Model Model.Generation Control
open NandCompiler (join ket zeros)
open SmallEraseTM (parameters uniform_flat)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet
open OriginalAlphabet.Port (span)
open PulseCompact (gridBits beside)
open PulseSlot.Variable (registerPair)
open PulseSlot.Variable.Physical
open PulseSparse (Modes)
open PulseSparseSample (slice DataState)
open RoutingRecord (Word)
open Compress (weight)
open scoped Classical
variable {p k l l₁ c m n b q N a d h κ : ℕ}

open Guard (Trace inverted)
open TMAdjoint (uniform_append uniform_dagger)
variable {M K P B L C A Q J : ℕ → ℕ}

def wrapped (n m k p b q c a N : ℕ) (V : Circuit (total n m k p b q c a N)) :=
  Interlock.close (initBook n m k p b q c a N) V

theorem wrapped_length (n m k p b q c a N : ℕ) (V : Circuit (total n m k p b q c a N)) :
    (wrapped n m k p b q c a N V).length = V.length + 2*m := by sorry

theorem wrapped_repeats (n m k p b q c a N : ℕ) (V : Circuit (total n m k p b q c a N))
    (r : ℕ) :
    let W := wrapped n m k p b q c a N (List.replicate r V).flatten
    W.length = r*V.length + 2*m ∧ (dagger W).length = r*V.length + 2*m := by sorry

theorem wrapped_trace (n m k p b q c a N : ℕ) {V : Circuit (total n m k p b q c a N)}
    {T : Circuit d} {r : ℕ} (hv : Trace T V r) :
    let W := wrapped n m k p b q c a N V
    Trace T W r ∧ Trace (dagger T) (dagger W) r := by sorry

theorem wrapped_uniform (hm : Fast M) (hk : Fast K) (hp : Fast P) (hc : Fast C) (ha : Fast A)
    (ht : Fast (fun z => total (L z) (M z) (K z) (P z) (B z) (Q z) (C z) (A z) (J z)))
    {V : ∀ z, Circuit (total (L z) (M z) (K z) (P z) (B z) (Q z) (C z) (A z) (J z))}
    (hv : Uniform parameters _ V) :
    let W := fun z => wrapped (L z) (M z) (K z) (P z) (B z) (Q z) (C z) (A z) (J z) (V z)
    Uniform parameters _ W ∧ Uniform parameters _ (fun z => dagger (W z)) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary

end
end
