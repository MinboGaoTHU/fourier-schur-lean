import Reference.CircuitPrimitives.PulseCompactPhysical
import Reference.Encodings.RectCreateRoute

-- Pulse Slot Bank Join Mirror
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Conjugate the fixed-precision gate records of a uniform circuit.
The arity and addresses do not change. Negating each imaginary numerator
preserves the accuracy of the local matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
noncomputable section
namespace FourierSchur.QuerySegmentsConjugate.Print
open Computability Model Model.Generation EffectiveLibraryTime EffectiveLibraryBits
open TMList TMAdjointGate SKInput
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryOutput (heading)
open scoped ComplexConjugate
variable {n k p : ℕ} {ι : Type}

def conjugateEntry (A : Numerators k) : Numerators k := fun i j => ((A i j).1,-(A i j).2)

theorem conjugate_fast (k : ℕ) : Fast (conjugateEntry (k:=k)) := by sorry

theorem correct {U : UnitaryOn k} {A : Numerators k} (h : Accurate U A p) :
    Accurate (mirrored U) (conjugateEntry A) p := by sorry

theorem body_fast : Fast (fun e : Entry => code (conjugateEntry e.A)) := by sorry

def emit (e : Entry) := record (gate e.g) (conjugateEntry e.A)

theorem emit_eq (e : Entry) : emit e = heading e.g ++ code (conjugateEntry e.A) ++ [Γ'.ket] := by sorry

theorem emit_fast : Fast emit := by sorry

end FourierSchur.QuerySegmentsConjugate.Print

end
end

-- Pulse Slot Bank Join Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Conjugating the gate stream incurs no output expansion and no extra
precision. The original order is retained. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
noncomputable section
namespace FourierSchur.QuerySegmentsConjugate.Print
open Computability Model Model.Generation EffectiveLibraryTime EffectiveLibraryBits
open TMList TMAdjointGate SKInput
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryOutput (heading)
open scoped ComplexConjugate
variable {n k p : ℕ} {ι : Type}
open TMAdjoint (rows packet code_rows)

def stream (z : ℕ × Rows Entry) := unsigned z.1 ++ (z.2.vals.map emit).flatten

theorem stream_fast : Fast stream := by sorry

theorem stream_writes {w : ι → ℕ} {x : ι → Tape} {N : ι → ℕ}
    (L : ∀ i, List (Slot (N i))) (p : ι → ℕ)
    (h : Writes w x (fun i => description (L i) (p i))) :
    Writes w x (fun i => stream (rows (L i) (p i))) := by sorry

theorem described (L : List (Slot n)) (p : ℕ) :
    List.Forall₂ (Describes p) (L.map (fun s => gate s.g))
      (L.map (fun s => emit (packet s p))) := by sorry

theorem printed (L : List (Slot n)) (p : ℕ) :
    ∃ ts : List Tape, List.Forall₂ (Describes p) ((L.map Slot.g).map gate) ts ∧
      stream (rows L p) = unsigned n ++ ts.flatten := by sorry

variable {params : Encoding ι Bool} {width : ι → ℕ} {C : ∀ i, Circuit (width i)}

theorem uniform_bar (h : Generation.Uniform params width C) :
    Generation.Uniform params width (fun i => (C i).map gate) := by sorry

end FourierSchur.QuerySegmentsConjugate.Print

end
end
