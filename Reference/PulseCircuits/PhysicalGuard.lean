import Reference.PulseCircuits.RestrictFlip
import Reference.AlphabetCircuits.ScheduleTM
import Reference.AlphabetCircuits.GridSurround
import Reference.RowOperations.RowsRealize
import Reference.PulseGeneration.MatrixCell
import Reference.PulseCircuits.TapePrinted
import Reference.PulseCircuits.VariableVacuum
import Reference.PulseCircuits.MaskedMachine

-- Pulse Slot Physical Guard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A disabled request selects an empty bank, then allocates the full
output width. The inactive branch requires no wasted threshold gates. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open SmallEraseTM (parameters)
open OriginalAlphabet.VacuumGrid
variable {r N : ℕ → ℕ} {F : ∀ i, Circuit (N i)}

theorem size_fast : Fast size := by sorry

theorem extend_uniform {M : ℕ → ℕ} (hM : Fast M)
    (he : ∀ i, N i ≤ M i) (hF : Generation.Uniform parameters N F) :
    Generation.Uniform parameters M (fun i => extendCircuit (he i) (F i)) := by sorry

def issuedList (f : ℕ → Bool) (he : ∀ i, size (r i) ≤ N i) (i : ℕ) : Circuit (N i) :=
  extendCircuit (he i) (if f i then program (r i) else [])

theorem issued_uniform (hN : Fast N) (hr : Fast r) {f : ℕ → Bool} (hf : Fast f)
    (he : ∀ i, size (r i) ≤ N i) :
    Generation.Uniform parameters N (issuedList f he) := by sorry

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Row
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both orientations of the exact conjugation use the same requested
cutoff. The identity branch never pays for a tensor on a dummy word. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

def row (j : ℕ) (e : dataSize K K (digits p w) ≤ M) (f : Bool) (U : Circuit M) :=
  surround e (if f then phase p w K j else []) U

theorem row_bound (j : ℕ) (e : dataSize K K (digits p w) ≤ M) (f : Bool)
    {U : Circuit M} (hp : 1 ≤ p+w) (hb : budget Z d U q B) :
    budget Z d (row j e f U) q (2*Restrict.fee K p w+B) := by sorry

theorem row_action (h : j ≤ 2^p*2^w) (e : dataSize K K (digits p w) ≤ M)
    (f : Bool) {U : Circuit M}
    (hu : ∀ x : inputs p w K, ‖x‖ = 1 →
      ‖defect U e (state x) (state (evolveAt true t x))‖ ≤ δ)
    (x : inputs p w K) (hx : ‖x‖ = 1) :
    ‖defect (row j e f U) e (state x) (state (step h (PulseAddress.Outer.label f) t x))‖ ≤ δ := by sorry

theorem joined (e : n ≤ M) (U V : Circuit M) (x y z : Space n) :
    ‖defect (U ++ V) e x z‖ ≤ ‖defect U e x y‖ + ‖defect V e y z‖ := by sorry

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Restrict Linear
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Linearity and norm preservation of the actual two-mask data map.
Scale a digit estimate before using it on a coherent time register. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

variable {C : ℝ} {dual : Bool} {t : ℝ}
open OriginalAlphabet.Retained (value coherent_reference input)

def rawMap (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D) :
    Raw p w K j D →ₗᵢ[ℂ] Space (width (Pair p w K)) where
  toFun := data h hw hc
  map_add' x y := by
    unfold data encodeWords collect
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_add]
    exact congrArg (wordPart i) (map_add (pad _ _ (inside h) hw) (x i) (y i))
  map_smul' c x := by
    unfold data encodeWords collect
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_smul]
    exact congrArg (wordPart i) (map_smul (pad _ _ (inside h) hw) c (x i))
  norm_map' := data_norm h hw hc

theorem act_smul (dual : Bool) (t : ℝ) (c : ℂ) (x : Raw p w K j D) :
    act dual t (c • x) = c • act dual t x := by sorry

theorem act_null (dual : Bool) (t : ℝ) : act dual t (0 : Raw p w K j D) = 0 := by sorry

theorem relative {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hf : single Z d q B h hw hc dual t δ) :
    let f := rawMap h hw hc
    ∃ M, ∃ e : width (Pair p w K) ≤ M, ∃ V : Circuit M, budget Z d V q B ∧
      ∀ x, ‖defect V e (f x) (f (act dual t x))‖ ≤ ‖x‖*δ := by sorry

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Physical Scheduled
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform composition at all the actual chronological indices of
the outer linear contraction word. The threshold is computed from
the request, and the pulse label from the index, in both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open SmallEraseTM (parameters)
open OriginalAlphabet.VacuumGrid
variable {r N : ℕ → ℕ} {F : ∀ i, Circuit (N i)}

open SmallUniform (indexed rows uniform_range)
variable {A a δ : ℝ} {E : ∀ x, ℕ → Circuit (N x)}

def level (z : ℕ) := All.L z.unpair.1

def test (z : ℕ) := PulseAddress.Outer.switch (level z.unpair.1) z.unpair.2

theorem level_fast : Fast level := by sorry

theorem test_fast : Fast test := by sorry

def protect (he : ∀ z, size z ≤ N z) (E : ∀ x, ℕ → Circuit (N x)) (z i : ℕ) :=
  VacuumGrid.surround (he z) (if PulseAddress.Outer.switch (level z) i then program z else []) (E z i)

theorem protect_uniform (hn : Fast N) (he : ∀ z, size z ≤ N z)
    (hE : Generation.Uniform parameters _ (indexed E)) :
    Generation.Uniform parameters _ (indexed (protect he E)) := by sorry

def count (A a : ℝ) (z : ℕ) := PulseAddress.Outer.length (level z) A a

def allRows (A a : ℝ) (he : ∀ z, size z ≤ N z) (E : ∀ x, ℕ → Circuit (N x)) :=
  rows (protect he E) (count A a)

theorem generator (A a : ℝ) (hn : Fast N) (he : ∀ z, size z ≤ N z)
    (hE : Generation.Uniform parameters _ (indexed E)) (hl : ∀ z i, 0 < (E z i).length) :
    Generation.Uniform parameters N (allRows A a he E) ∧
    Generation.Uniform parameters N (fun z => dagger (allRows A a he E z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The error and marked-call count refer to the very same flatMap of
individual rows. Times may vary arbitrarily along the word. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

def transcript (f : ℕ → Bool) (t : ℕ → ℝ) (u : List ℕ) : Restrict.Program :=
  u.map fun i => (PulseAddress.Outer.label (f i), t i)

def runRows (j : ℕ) (e : dataSize K K (digits p w) ≤ M)
    (f : ℕ → Bool) (U : ℕ → Circuit M) (u : List ℕ) :=
  u.flatMap (fun i => row j e (f i) (U i))

theorem run_rows (h : j ≤ 2^p*2^w) (e : dataSize K K (digits p w) ≤ M)
    (f : ℕ → Bool) (t : ℕ → ℝ) (U : ℕ → Circuit M) (u : List ℕ)
    (hp : 1 ≤ p+w)
    (hb : ∀ i ∈ u, budget Z d (U i) q B)
    (hu : ∀ i ∈ u, ∀ x : inputs p w K, ‖x‖ = 1 →
      ‖defect (U i) e (state x) (state (evolveAt true (t i) x))‖ ≤ δ) :
    budget Z d (runRows j e f U u) (u.length*q) (u.length*(2*Restrict.fee K p w+B)) ∧
    ∀ x : inputs p w K, ‖x‖ = 1 → ‖defect (runRows j e f U u) e
      (state x) (state (Restrict.execute (K:=K) h (transcript f t u) x))‖ ≤ u.length*δ := by sorry

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The outer sequence is exactly the word of decoded labels and times. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open PulseAddress.Outer (time length_eq sequence_at)
variable {L : ℕ} {A a y : ℝ}

theorem transcript_eq (L : ℕ) (A a y : ℝ) :
    transcript (PulseAddress.Outer.switch L) (time L A a y)
      (List.range (PulseAddress.Outer.length L A a)) = sequence L A a y := by sorry

def gates (j : ℕ) (e : dataSize K K (digits p w) ≤ M)
    (L : ℕ) (A a : ℝ) (U : ℕ → Circuit M) :=
  runRows j e (PulseAddress.Outer.switch L) U (List.range (PulseAddress.Outer.length L A a))

theorem exact_rows (h : j ≤ 2^p*2^w) (e : dataSize K K (digits p w) ≤ M)
    (hp : 1 ≤ p+w) (U : ℕ → Circuit M)
    (hb : ∀ i < PulseAddress.Outer.length L A a, budget Z d (U i) q B)
    (hu : ∀ i < PulseAddress.Outer.length L A a, ∀ x : inputs p w K, ‖x‖ = 1 →
      ‖defect (U i) e (state x) (state (evolveAt true (time L A a y i) x))‖ ≤ δ) :
    let n := PulseAddress.Outer.length L A a
    budget Z d (gates j e L A a U) (n*q) (n*(2*Restrict.fee K p w+B)) ∧
    ∀ x : inputs p w K, ‖x‖ = 1 → ‖defect (gates j e L A a U) e
      (state x) (state (Restrict.execute (K:=K) h (sequence L A a y) x))‖ ≤ n*δ := by sorry

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Exact
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The printer emits the exact concatenated lists for which the
evolution and marked costs were proved, including inactive rows. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open SmallEraseTM (parameters)
open OriginalAlphabet.VacuumGrid
variable {r N : ℕ → ℕ} {F : ∀ i, Circuit (N i)}

variable {M : ℕ} {A a : ℝ} {E : ∀ x, ℕ → Circuit (N x)}

theorem guard_eq (h : m = n) (u : Circuit m) (v : Circuit n) (hu : HEq u v)
    (i : m ≤ M) (l : n ≤ M) (f : Bool) (V : Circuit M) :
    VacuumGrid.surround i (if f then u else []) V =
      VacuumGrid.surround l (if f then v else []) V := by sorry

theorem size_eq (x j : ℕ) (hp : p+w = field x) :
    size (Nat.pair x j) = dataSize (upper x) (upper x) (digits p w) := by sorry

theorem emitted (A a : ℝ) (he : ∀ z, size z ≤ N z) (E : ∀ x, ℕ → Circuit (N x))
    (x j : ℕ) (hp : p+w = field x)
    (e : dataSize (upper x) (upper x) (digits p w) ≤ N (Nat.pair x j)) :
    allRows A a he E (Nat.pair x j) =
      gates j e (All.L x) A a (E (Nat.pair x j)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Empty
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The empty pair is a physical, normalized input of the original
alphabet problem. Each Hamiltonian vanishes on the entire empty sector. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

namespace Blank
open Tableaux WordCasimir Collective PaddedPhysical

variable [IsEmpty (Fin k)] [IsEmpty (Fin l)]

theorem fits (D : ℕ) (v : V k j) : SiteWidth.Width D v := by sorry

def origin (k l j D : ℕ) [IsEmpty (Fin k)] [IsEmpty (Fin l)] : Retained.State k l j D :=
  ⟨WithLp.toLp 2 (fun _ => 1),fun _ => fits _ _,fun _ => fits _ _⟩

omit [IsEmpty (Fin l)] in
theorem left (i b : Fin j) : fullEntries k l j false i b = 0 := by sorry

theorem hamiltonian (dual : Bool) : fullHamiltonian k l j dual = 0 := by sorry

theorem unchanged (dual : Bool) (t : ℝ) (x : Retained.State k l j D) :
    Retained.evolution k l j D dual t x = x := by sorry

theorem read (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (u : Words k l p w) :
    (pad k l (inside h) hw (origin k l j D)).val u = 1 := by sorry

end Blank

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Idle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The off branch uses an actual level of the two words. Its all-zero
bits encode an empty pair, with both masks inactive at every site. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

namespace Blank
def length (K : ℕ) := (occupied (zeros K)).card
theorem len (K : ℕ) : length K = 0 := by sorry

local instance empty (K : ℕ) : IsEmpty (Fin (length K)) := by rw [len]; infer_instance

def source (p w K : ℕ) : Source p w K := fun _ => 0

def pair (p w K : ℕ) : Pair p w K :=
  ((zeros K,source p w K),(zeros K,source p w K))

def side (p w K : ℕ) : Sector p w K :=
  ⟨zeros K,(SiteWidth.wordEquiv (occupied (zeros K)) (source p w K)).1⟩

def address (p w K : ℕ) : Sectors p w K := (side p w K,side p w K)

def frame (p w K : ℕ) : Frame p w K (length K) :=
  .sites (zeros K) (side p w K).2

theorem unpack (u : Source p w (length K)) :
    (frame p w K).fill u = (zeros K,source p w K) := by sorry

theorem read_bits (p w K : ℕ) :
    words (pair p w K) = zeros (dataSize K K (digits p w)) := by sorry

end Blank

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Origin
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Construct a vector of the raw direct sum at the vacant address. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

namespace Blank
attribute [local instance] empty

def vacuum (p w K j D : ℕ) : Restrict.Raw p w K j D :=
  PiLp.single 2 (β:=Restrict.Block (p:=p) (w:=w) (K:=K) j D) (address p w K)
    (origin (length K) (length K) j D)

theorem here (p w K j D : ℕ) :
    vacuum p w K j D (address p w K) = origin (length K) (length K) j D := by sorry

theorem away {i : Sectors p w K} (hi : i ≠ address p w K) (j D : ℕ) :
    vacuum p w K j D i = 0 := by sorry

theorem fixed (p w K j D : ℕ) (dual : Bool) (t : ℝ) :
    act dual t (vacuum p w K j D) = vacuum p w K j D := by sorry

theorem center_bit (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (K : ℕ) :
    registerPair (frame p w K) (frame p w K)
      (pad _ _ (inside h) hw (origin (length K) (length K) j D)) =
      ket (code (pair p w K)) := by sorry

end Blank

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Blank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same isometry is used for the raw output and a freshly
allocated data register. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

namespace Blank
attribute [local instance] empty

theorem encode (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D) :
    Restrict.data h hw hc (vacuum p w K j D) = ket (code (pair p w K)) := by sorry

theorem all_zero (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D) :
    state (embed h hw hc (vacuum p w K j D)) = ket (zeros _) := by sorry

theorem unit (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D) :
    ‖vacuum p w K j D‖ = 1 := by sorry

end Blank

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Flip
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A switch moves only the two equally sized data registers.
In particular its cost is independent of the workspace of the call. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Select
open Model Control GridFlagAux
open DigitalPulse.Edge
open NandCompiler (ket zeros)
open PulseCompact (beside)
open OriginalAlphabet.Retained (front)
open Visit (budget)
open scoped Classical Real
variable {n a b j k l m p s d q B : ℕ} {Z : Circuit s} {δ : ℝ}

def flip (n : ℕ) : UnitaryOn (n+n) :=
  (split (turn (flat n n))).trans (split (flat n n)).symm

theorem flip_block (x : Space (n+n)) (i : Bits n) :
    split (flat n n) (flip n x) i = split (turn (flat n n)) x i := by sorry

theorem flip_at (v : Space (n+n)) (x y : Bits n) :
    flip n v (pack (flat n n) y x) = v (pack (flat n n) x y) := by sorry

theorem flip_twice (v : Space (n+n)) : flip n (flip n v) = v := by sorry

theorem controls (h : 0 < n) (ψ : Space (n+n+1)) (v : Bits 1) :
    split (flat (n+n) 1) (run (Echo.exchange h) ψ) v =
      if v 0 then flip n (split (flat (n+n) 1) ψ v) else split (flat (n+n) 1) ψ v := by sorry

def firstTwo (n a : ℕ) := promote (flat n (n+a)) (flat n a)
def shift (n a : ℕ) : UnitaryOn (n+(n+a)) := Model.extend (firstTwo n a) (flip n)

theorem shift_at (ψ : Space (n+(n+a))) (x y : Bits n) (u : Bits a) :
    shift n a ψ (pack (flat n (n+a)) (pack (flat n a) u y) x) =
      ψ (pack (flat n (n+a)) (pack (flat n a) u x) y) := by sorry

theorem shift_twice (v : Space (n+(n+a))) : shift n a (shift n a v) = v := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Select

end
end

-- Pulse Slot Physical Spare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An arbitrary superposition is interchanged with a fresh register,
leaving every workspace wire untouched. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Select
open Model Control GridFlagAux
open DigitalPulse.Edge
open NandCompiler (ket zeros)
open PulseCompact (beside)
open OriginalAlphabet.Retained (front)
open Visit (budget)
open scoped Classical Real
variable {n a b j k l m p s d q B : ℕ} {Z : Circuit s} {δ : ℝ}

theorem vacuum_at (x : Space n) (y : Bits m) (z : Bits n) :
    Model.clean n m x (pack (flat n m) y z) = if y = zeros m then x z else 0 := by sorry

theorem shift_clean (x : Space n) (a : ℕ) :
    shift n a (Model.clean n (n+a) x) =
      CountLayout.embed (turn (flat n (n+a))) (Model.clean n a x) := by sorry

theorem active_error (x y : Space n) (U : Circuit (n+a)) :
    ‖run (beside n U) (shift n a (Model.clean n (n+a) x)) -
      shift n a (Model.clean n (n+a) y)‖ =
      ‖run U (Model.clean n a x) - Model.clean n a y‖ := by sorry

theorem silent_error (x : Space n) (U : Circuit m) :
    ‖run (beside n U) (Model.clean n m x) - Model.clean n m x‖ =
      ‖x‖*‖run U (ket (zeros m)) - ket (zeros m)‖ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Select

end
end

-- Pulse Slot Physical Tap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Select the data swap at a particular bit of the retained time word.
The inactive work wires are entirely outside the controlling permutation. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Select
open Model Control GridFlagAux
open DigitalPulse.Edge
open NandCompiler (ket zeros)
open PulseCompact (beside)
open OriginalAlphabet.Retained (front)
open Visit (budget)
open scoped Classical Real
variable {n a b j k l m p s d q B : ℕ} {Z : Circuit s} {δ : ℝ}

def layout (n a : ℕ) (i : Fin p) :=
  promote (nest (front p (n+(n+a))) (firstTwo n a))
    (bitLayout (flat a p (.inr i)))

def tap (hn : 0 < n) (a : ℕ) (i : Fin p) :=
  place (layout n a i) (Echo.exchange hn)

def flipIf (n a : ℕ) (b : Bool) : UnitaryOn (n+(n+a)) :=
  if b then shift n a else LinearIsometryEquiv.refl ℂ _

theorem cancel (b : Bool) (v : Space (n+(n+a))) :
    flipIf n a b (flipIf n a b v) = v := by sorry

theorem tap_at (hn : 0 < n) (a : ℕ) (i : Fin p) (ψ : Space (p+(n+(n+a)))) (t : Bits p) :
    split (front p (n+(n+a))) (run (tap hn a i) ψ) t =
      flipIf n a (t i) (split (front p (n+(n+a))) ψ t) := by sorry

theorem untap_at (hn : 0 < n) (a : ℕ) (i : Fin p) (ψ : Space (p+(n+(n+a)))) (t : Bits p) :
    split (front p (n+(n+a))) (run (dagger (tap hn a i)) ψ) t =
      flipIf n a (t i) (split (front p (n+(n+a))) ψ t) := by sorry

theorem tap_price (hn : 0 < n) (a : ℕ) (i : Fin p) : (tap hn a i).length = 7*n := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Select

end
end

-- Pulse Slot Physical Play
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A controlled digit uses exactly the original tensor leaves. Both
controlled swaps touch data wires only, and cost fourteen gates per bit. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Select
open Model Control GridFlagAux
open DigitalPulse.Edge
open NandCompiler (ket zeros)
open PulseCompact (beside)
open OriginalAlphabet.Retained (front)
open Visit (budget)
open scoped Classical Real
variable {n a b j k l m p s d q B : ℕ} {Z : Circuit s} {δ : ℝ}

def play (hn : 0 < n) (a : ℕ) (i : Fin p) (U : Circuit (n+a)) :=
  tap hn a i ++ place (front p (n+(n+a))) (beside n U) ++ dagger (tap hn a i)

def branch (n a : ℕ) (U : Circuit (n+a)) (b : Bool) : UnitaryOn (n+(n+a)) :=
  ((flipIf n a b).trans (run (beside n U))).trans (flipIf n a b)

theorem played (hn : 0 < n) (i : Fin p) (U : Circuit (n+a))
    (v : Space (p+(n+(n+a)))) (t : Bits p) :
    split (front p (n+(n+a))) (run (play hn a i U) v) t =
      branch n a U (t i) (split (front p (n+(n+a))) v t) := by sorry

theorem play_price (hn : 0 < n) (i : Fin p) (U : Circuit (n+a)) :
    (play hn a i U).length = 14*n+U.length := by sorry

theorem play_budget (hn : 0 < n) (i : Fin p) {U : Circuit (n+a)}
    (hb : budget Z d U q B) : budget Z d (play hn a i U) q (14*n+B) := by sorry

theorem on (x y : Space n) (U : Circuit (n+a)) :
    ‖branch n a U true (Model.clean n (n+a) x) - Model.clean n (n+a) y‖ =
      ‖run U (Model.clean n a x) - Model.clean n a y‖ := by sorry

theorem off (x : Space n) (U : Circuit (n+a)) :
    ‖branch n a U false (Model.clean n (n+a) x) - Model.clean n (n+a) x‖ =
      ‖x‖*‖run U (Model.clean n a (ket (zeros n))) - Model.clean n a (ket (zeros n))‖ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Select

end
end

-- Pulse Slot Physical Digits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common input encoding has a fixed, normalized vacuum word.
Both branches of each digit inherit exactly the same error coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Select
open Model Control GridFlagAux
open DigitalPulse.Edge
open NandCompiler (ket zeros)
open PulseCompact (beside)
open OriginalAlphabet.Retained (front)
open Visit (budget)
open scoped Classical Real
variable {n a b j k l m p s d q B : ℕ} {Z : Circuit s} {δ : ℝ}

open PulseCompact (defect)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def stage (hn : 0 < n) (a : ℕ) (U : Fin p → Circuit (n+a)) (is : List (Fin p)) :=
  is.flatMap fun i => play hn a i (U i)

noncomputable def serial (n a : ℕ) (U : Fin p → Circuit (n+a)) (t : Bits p) :
    List (Fin p) → UnitaryOn (n+(n+a))
  | [] => LinearIsometryEquiv.refl ℂ _
  | i::is => (branch n a (U i) (t i)).trans (serial n a U t is)

theorem stage_at (hn : 0 < n) (a : ℕ) (U : Fin p → Circuit (n+a)) (is : List (Fin p))
    (v : Space (p+(n+(n+a)))) (t : Bits p) :
    split (front p (n+(n+a))) (run (stage hn a U is) v) t =
      serial n a U t is (split (front p (n+(n+a))) v t) := by sorry

theorem stage_budget (hn : 0 < n) {U : Fin p → Circuit (n+a)}
    (hb : ∀ i, budget Z d (U i) q B) (is : List (Fin p)) :
    budget Z d (stage hn a U is) (is.length*q) (is.length*(14*n+B)) := by sorry

theorem stage_length (hn : 0 < n) (U : Fin p → Circuit (n+a)) (is : List (Fin p)) :
    (stage hn a U is).length = is.length*(14*n)+(is.map (fun i => (U i).length)).sum := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Select

end
end

-- Pulse Slot Physical Routing
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The retained time index and the two word lengths suffice to print
all addresses. No information about matrix entries is inspected. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Select
open Model Control GridFlagAux
open DigitalPulse.Edge
open NandCompiler (ket zeros)
open PulseCompact (beside)
open OriginalAlphabet.Retained (front)
open Visit (budget)
open scoped Classical Real
variable {n a b j k l m p s d q B : ℕ} {Z : Circuit s} {δ : ℝ}

open Model.Generation EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_eq)
open OriginalAlphabet.GridPrinter (fadd)
open SmallEraseTM (parameters)
open SmallUniform (indexed binary_k uniform_range)
open OriginalAlphabet
variable {N P W : ℕ → ℕ} {F : ∀ x, Circuit (N x + W x)}

def route (n p i j : ℕ) : ℕ := if j = n+n then i else p+j

theorem correct (i : Fin p) (j : Fin (n+n+1)) (a : ℕ) :
    route n p i.val j.val = (layout n a i (.inl j)).val := by sorry

theorem fast_route (hn : Fast N) (hp : Fast P) {I : ℕ → ℕ} (hi : Fast I) :
    Fast (fun z : ℕ × ℕ => route (N z.1) (P z.1) (I z.1) z.2) := by sorry

theorem tap_uniform (hn : Fast N) (hp : Fast P) (hw : Fast W) {I : ∀ z, Fin (P z)}
    (hi : Fast (fun z => (I z).val)) (h : ∀ z, 0 < N z) :
    Uniform parameters (fun z => P z+(N z+(N z+W z))) (fun z => tap (h z) (W z) (I z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Select

end
end

-- Pulse Slot Prepare Silent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A zeroed copy of the design register disables every edge of the walk. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}

theorem silent_list {J : Type} (L : List J) (C : J → Circuit (b+a))
    (h : ∀ j ψ, split (flat b a) (run (C j) ψ) (zeros a) = split (flat b a) ψ (zeros a))
    (ψ : Space (b+a)) :
    split (flat b a) (run (L.flatMap C) ψ) (zeros a) = split (flat b a) ψ (zeros a) := by sorry

theorem silent (b n : ℕ) :
    Branches (fun _ : Unit => zeros (n*library.choices b)) (Hot.walk b n)
      (fun _ => run ([] : Circuit b)) := by sorry

theorem disabled (b n : ℕ) (dual : Bool) (ψ : Space (b+1+n*library.choices b)) :
    split (flat (b+1) _) (run (codedLetter (b:=b) (a:=n*library.choices b)
      (oriented dual (Hot.walk b n))) ψ) (zeros _) =
      split (flat (b+1) _) ψ (zeros _) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Swap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The high bit of each masked letter exchanges the design seed with a blank bank. The switch never touches the payload. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}

def routing (b a : ℕ) := promote (turn (flat (b+1) (a+a)))
  (bitLayout (flat b 1 (.inr 0)))

def swapper (b : ℕ) (ha : 0 < a) :=
  place (routing b a) (DigitalPulse.Edge.Echo.exchange ha)

def part (ψ : Space (b+1+(a+a))) (v : Bits 1) (x y : Bits a) :=
  split (flat b 1) (split (flat (b+1) (a+a)) ψ (pack (flat a a) y x)) v

theorem part_at (ψ : Space (b+1+(a+a))) (v : Bits 1) (x y : Bits a) (u : Bits b) :
    part ψ v x y u = split (turn (flat (b+1) (a+a))) ψ (pack (flat b 1) v u)
      (pack (flat a a) y x) := by sorry

theorem swapper_part (ha : 0 < a) (ψ : Space (b+1+(a+a))) (v : Bits 1) (x y : Bits a) :
    part (run (swapper b ha) ψ) v x y = if v 0 then part ψ v y x else part ψ v x y := by sorry

theorem unswapper_part (ha : 0 < a) (ψ : Space (b+1+(a+a))) (v : Bits 1) (x y : Bits a) :
    part (run (dagger (swapper b ha)) ψ) v x y =
      if v 0 then part ψ v y x else part ψ v x y := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Switch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One coherent local switch. Only a zero seed can reach an unoccupied letter. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}

def active (b a : ℕ) := promote (flat b (a+a)) (flat a a)

def central (b a : ℕ) (C : Circuit (b+a)) :=
  place (QueryPhysical.wires (flat b 1) (a+a)) (place (active b a) C)

theorem central_part (C : Circuit (b+a)) (ψ : Space (b+1+(a+a)))
    (v : Bits 1) (x y : Bits a) :
    part (run (central b a C) ψ) v x y =
      split (flat b a) (run C (split (active b a)
        (split (QueryPhysical.wires (flat b 1) (a+a)) ψ v) y)) x := by sorry

theorem part_plain (ψ : Space (b+1+(a+a))) (v : Bits 1) (x y : Bits a) :
    part ψ v x y =
      split (flat b a) (split (active b a)
        (split (QueryPhysical.wires (flat b 1) (a+a)) ψ v) y) x := by sorry

def branchKey (key : I → Bits a) (z : I) := pack (flat a a) (key z) (zeros a)

def toggle (b : ℕ) (ha : 0 < a) (C : Circuit (b+a)) :=
  swapper b ha ++ central b a C ++ dagger (swapper b ha)

theorem toggle_length (ha : 0 < a) (C : Circuit (b+a)) :
    (toggle b ha C).length = 14*a+C.length := by sorry

theorem toggle_action (ha : 0 < a) {key : I → Bits a} {C : Circuit (b+a)}
    {D : I → Circuit b} {E : I → Circuit (b+1)}
    (hc : Branches key C (fun z => run (D z)))
    (hi : ∀ ψ, split (flat b a) (run C ψ) (zeros a) = split (flat b a) ψ (zeros a))
    (hd : ∀ z, PulseSparsePlace.Controls (D z) (E z)) :
    Branches (branchKey key) (toggle b ha C) (fun z => run (E z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A shared seed acts on an ordered array of sites in one pass. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}

open GridTensorCore (Wires state)
open Hot (bankLayout batch)

def sweep {J : Type} (L : Wires (fun _ : J => b) n) (a : ℕ)
    (C : J → Circuit (b+a)) (r : List J) : Circuit (n+a) :=
  r.flatMap (fun j => place (QueryPhysical.wires (bankLayout L j) a) (C j))

theorem sweep_length {J : Type} (L : Wires (fun _ : J => b) n)
    (C : J → Circuit (b+a)) (r : List J) (d : ℕ) (hc : ∀ j, (C j).length = d) :
    (sweep L a C r).length = r.length*d := by sorry

theorem sweep_action {J : Type} (L : Wires (fun _ : J => b) n)
    {key : I → Bits a} {C : J → Circuit (b+a)} {D : I → J → Circuit b}
    (hc : ∀ j, Branches key (C j) (fun z => run (D z j))) (r : List J) :
    Branches key (sweep L a C r) (fun z => run (Hot.batch L (D z) r)) := by sorry

theorem sweep_tensor {J : Type} [Fintype J] (L : Wires (fun _ : J => b) n)
    (C : J → Circuit b) (r : List J) (hr : r.Nodup) (h : ∀ j, j ∈ r)
    (x y : Bits n) :
    run (Hot.batch L C r) (ket x) y = ∏ j, run (C j) (ket (GridTensorCore.read L x j))
      (GridTensorCore.read L y j) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Withdraw
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Transport a gate printer back across a layout with the same physical addresses. Only the data used in the emitted records is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open TMPlaceCore (fast_unsigned cat)
open SmallUniform (binary_k)
variable {B A N P W : ℕ → ℕ} {D : ℕ → Bool}

theorem withdraw_gate {t : (List Computability.Γ')} (e : Layout m n a) (he : ∀ i, i.val = (e (.inl i)).val)
    (g : Gate n) (h : Describes p (placeGate e g) t) : Describes p g t := by sorry

theorem withdraw_list {ts : List ((List Computability.Γ'))} (e : Layout m n a) (he : ∀ i, i.val = (e (.inl i)).val)
    (C : Circuit n) (h : List.Forall₂ (Describes p) (place e C) ts) :
    List.Forall₂ (Describes p) C ts := by sorry

theorem withdraw (C : ∀ i, Circuit (N i)) (e : ∀ i, Layout (B i) (N i) (A i))
    (hn : ∀ i, B i = N i) (he : ∀ i j, j.val = (e i (.inl j)).val)
    (hu : Uniform parameters B (fun i => place (e i) (C i))) :
    Uniform parameters N C := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Single
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single genuine design walk, by specializing the uniform two-word printer to one site. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open TMPlaceCore (fast_unsigned cat)
open SmallUniform (binary_k)
variable {B A N P W : ℕ → ℕ} {D : ℕ → Bool}

def request (b n : ℕ) (d : Bool) : Hot.Basis.Input := (0,1,b,n,d)

theorem request_fast (hb : Fast B) (hn : Fast N) (hd : Fast D) :
    Fast (fun i => request (B i) (N i) (D i)) := by sorry

theorem pull {V : Hot.Basis.Input → ℕ} {C : ∀ i, Circuit (V i)}
    (hu : Uniform Hot.Basis.parameters V C) {F : ℕ → Hot.Basis.Input} (hf : Fast F) :
    Uniform parameters (fun i => V (F i)) (fun i => C (F i)) := by sorry

abbrev seed (b n : ℕ) := n*library.choices b

def one (b n : ℕ) (d : Bool) : Circuit (b+1+seed b n) :=
  codedLetter (b:=b) (a:=seed b n) (oriented d (Hot.walk b n))

def isolate (b n : ℕ) :=
  QueryPhysical.wires (Hot.bankLayout (dataWires 0 1 b) (.inr 0)) (seed b n)

theorem single (b n : ℕ) (d : Bool) :
    Hot.Basis.program (request b n d) = place (isolate b n) (one b n d) := by sorry

theorem isolated (j : Fin (b+1+seed b n)) : j.val = (isolate b n (.inl j)).val := by sorry

theorem one_uniform (hb : Fast B) (hn : Fast N) (hd : Fast D) :
    Uniform parameters (fun i => B i+1+seed (B i) (N i))
      (fun i => one (B i) (N i) (D i)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end
