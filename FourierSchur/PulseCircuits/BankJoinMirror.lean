import FourierSchur.CircuitPrimitives.PulseCompactPhysical
import FourierSchur.Encodings.RectCreateRoute

-- Pulse Slot Bank Join Mirror
section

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

theorem conjugate_fast (k : ℕ) : Fast (conjugateEntry (k:=k)) := by
  apply TMMatrix.assemble
  intro i j
  have h := TMMatrix.coordinate (id : Numerators k → _) fast_id i j
  exact h.fst.pair (EffectiveLibraryBinary.int_neg.comp h.snd)

theorem correct {U : UnitaryOn k} {A : Numerators k} (h : Accurate U A p) :
    Accurate (mirrored U) (conjugateEntry A) p := by
  intro i j
  have hm : entry k (mirrored U) i j = conj (entry k U i j) := by
    change conj (U (bar (NandCompiler.ket j)) i) = _
    rw [OriginalAlphabet.bar_basis]
    rfl
  rw [hm,Complex.conj_re,Complex.conj_im]
  exact ⟨(h i j).1,SmallEraseTM.accurate_neg (h i j).2⟩

theorem body_fast : Fast (fun e : Entry => code (conjugateEntry e.A)) := by
  have ht : Fast (fun e => code (conjugateEntry (two e))) := (conjugate_fast 2).comp fast_two
  have ho : Fast (fun e => code (conjugateEntry (one e))) := (conjugate_fast 1).comp fast_one
  have he : (fun e : Entry => code (conjugateEntry e.A)) = (fun e =>
      if large e then code (conjugateEntry (two e)) else code (conjugateEntry (one e))) := by
    funext e
    rcases e with ⟨n,⟨k,hk,a,w,U⟩,A⟩
    rcases hk with rfl|rfl <;> rfl
  rw [he]
  exact fast_raw.fst.branch ht ho

def emit (e : Entry) := record (gate e.g) (conjugateEntry e.A)

theorem emit_eq (e : Entry) : emit e = heading e.g ++ code (conjugateEntry e.A) ++ [Γ'.ket] :=
  TMMatrix.record_eq (gate e.g) (conjugateEntry e.A)

theorem emit_fast : Fast emit := by
  rw [show emit = _ from funext emit_eq]
  exact cat (cat fast_header body_fast) (fast_const _)

end FourierSchur.QuerySegmentsConjugate.Print

end
end

-- Pulse Slot Bank Join Print
section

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

theorem stream_fast : Fast stream := by
  have h := fast_id (α:=ℕ × Rows Entry)
  have hb := TMList.fast_concat.comp ((TMWord.fast_map_each emit_fast).comp h.snd)
  exact cat (fast_unsigned.comp h.fst) hb

theorem stream_writes {w : ι → ℕ} {x : ι → Tape} {N : ι → ℕ}
    (L : ∀ i, List (Slot (N i))) (p : ι → ℕ)
    (h : Writes w x (fun i => description (L i) (p i))) :
    Writes w x (fun i => stream (rows (L i) (p i))) := by
  have hi := TMParse.split_writes L p h
  have ht : Writes w x (fun i => code (rows (L i) (p i))) :=
    writes_congr hi (fun i => code_rows _ _)
  exact stream_fast.apply (u:=fun i => rows (L i) (p i)) ht

theorem described (L : List (Slot n)) (p : ℕ) :
    List.Forall₂ (Describes p) (L.map (fun s => gate s.g))
      (L.map (fun s => emit (packet s p))) := by
  induction L with
  | nil => exact .nil
  | cons s l ih => exact .cons ⟨conjugateEntry (s.read p),correct (s.acc p),rfl⟩ ih

theorem printed (L : List (Slot n)) (p : ℕ) :
    ∃ ts : List Tape, List.Forall₂ (Describes p) ((L.map Slot.g).map gate) ts ∧
      stream (rows L p) = unsigned n ++ ts.flatten := by
  refine ⟨L.map (fun s => emit (packet s p)),?_,?_⟩
  · rw [List.map_map]
    exact described L p
  · simp only [stream,rows,List.map_map,Function.comp_def]

variable {params : Encoding ι Bool} {width : ι → ℕ} {C : ∀ i, Circuit (width i)}

theorem uniform_bar (h : Generation.Uniform params width C) :
    Generation.Uniform params width (fun i => (C i).map gate) := by
  obtain ⟨L,hL,hw⟩ := SKInput.input C h
  apply (uniform_iff _ _).mpr
  have he : charge params (fun i => (C i).map gate) = charge params C := by
    funext t
    rw [charge,charge,List.length_map]
  refine ⟨fun t => stream (rows (L t.1) t.2),?_,?_⟩
  · rw [he]
    exact stream_writes (N:=fun t : ι × ℕ => width t.1) (fun t => L t.1) Prod.snd hw
  · intro t
    simpa only [describes,hL] using printed (L t.1) t.2

end FourierSchur.QuerySegmentsConjugate.Print

end
end
