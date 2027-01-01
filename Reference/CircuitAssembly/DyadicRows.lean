import Reference.CircuitPrimitives.DyadicFlag
import Reference.Gaussian.CutoffCircuit
import Reference.Uniformity.Program
import Reference.AlphabetCircuits.GridRequestTM
import Reference.CircuitPrimitives.CountPhase
import Reference.PulseGeneration.MatrixOutside
import Reference.CircuitPrimitives.FockUnitaryPulseFull
import Reference.RowOperations.RowRecursionPathRead
import Reference.AlphabetCircuits.ClockStamped
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.Interactions.LedgerChosen

-- Main Dyadic Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform exact dyadic amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits A2TM
open NandCompiler (ket zeros join left right join_left join_right)
open SmallEraseTM (parameters)
open ElementaryFixed (C W cv val)
open BitCircuit (code width)
open DyadicFlag (ndata ndigit total encode digit marks marked)
open FlagFourier (state)
open DiscreteGaussianPrint (cutRows cutCount cutFlag cut_before cut_safe cut_run cutRows_fast cutFlag_fast cutCount_fast cutWidth_fast)

namespace Dyad

def bits (d : ℕ) := 2*d+4
def inp (d : ℕ) := ndata d + ndigit d
def sel (d : ℕ) := ndata d + (d+1)
def base (d : ℕ) := inp d + 2
def offset (d : ℕ) := base d + 4*bits d
def count (d : ℕ) := 2+(4*bits d + cutCount d)
def result (d : ℕ) := cutFlag (offset d) d

def rows (d : ℕ) :=
  concatAt 2 firstPair
    (concatAt (4*bits d) (moveRows (base d) (sel d) (fun j => bits d+j) id)
      (cutRows (offset d) (inp d) d d (fun j => ndata d+j) (moved (base d))))

theorem ready (d : ℕ) : result d < inp d + count d := by sorry

theorem safe (d : ℕ) : Live (inp d) (count d) (rows d) := by sorry

theorem cut_eq {d : ℕ} (x : W d) (hx : |val x| ≤ 1) (y : BitVec (d+1)) :
    decide (y.toNat < DiscreteGaussianArithmetic.cut d (val x)) = DyadicSign.pass x y := by sorry

theorem select_bound {d : ℕ} (z : C d) (hz : ‖cv z‖ ≤ 1) (b : Bool) :
    |val (DyadicSign.choose z b)| ≤ 1 := by sorry

theorem read (d : ℕ) (z : C d) (hz : ‖cv z‖ ≤ 1) (r : DyadicSign.R d)
    (v : ℕ → Bool)
    (hv : ∀ i : Fin (inp d), v i.val = join (encode z) (digit r) i)
    (hr : Runs (inp d) (count d) (rows d) v) :
    v (result d) = DyadicSign.predicate (z,r) := by sorry

end Dyad
end FourierSchur.SmallUniform

end
end

-- Main Dyadic Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform exact dyadic amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits A2TM
open NandCompiler (ket zeros join left right join_left join_right)
open SmallEraseTM (parameters)
open ElementaryFixed (C W cv val)
open BitCircuit (code width)
open DyadicFlag (ndata ndigit total encode digit marks marked)
open FlagFourier (state)
open DiscreteGaussianPrint (cutRows cutCount cutFlag cut_before cut_safe cut_run cutRows_fast cutFlag_fast cutCount_fast cutWidth_fast)

namespace Dyad

def mem (d : ℕ) := count d + 1

theorem windows (d : ℕ) :
    Windows (total d (mem d)) 0 (inp d) (inp d) 1 (inp d+1) (count d) := by sorry

theorem output (d : ℕ) : Accepts (inp d+count d) 1 (fun _ => result d) := by sorry

def prog (d : ℕ) : Circuit (total d (mem d)) :=
  windowEmit (windows d) (safe d) (output d)

theorem prog_bound (d : ℕ) : (prog d).length ≤ 12*count d+1 := by sorry

theorem prog_run (d : ℕ) (z : C d) (hz : ‖cv z‖ ≤ 1) (r : DyadicSign.R d) :
    run (prog d) (ket (state (encode z) (digit r) (zeros 1) (zeros (mem d)))) =
      ket (marked z r (mem d)) := by sorry

variable {f : ℕ → ℕ}

theorem data_fast (h : Small f) : Fast (fun q => ndata (f q)) := by sorry

theorem digit_fast (h : Small f) : Fast (fun q => ndigit (f q)) := by sorry

theorem inp_fast (h : Small f) : Fast (fun q => inp (f q)) := by sorry

theorem sel_fast (h : Small f) : Fast (fun q => sel (f q)) := by sorry

theorem base_fast (h : Small f) : Fast (fun q => base (f q)) := by sorry

theorem offset_fast (h : Small f) : Fast (fun q => offset (f q)) := by sorry

theorem count_fast (h : Small f) : Fast (fun q => count (f q)) := by sorry

theorem mem_fast (h : Small f) : Fast (fun q => mem (f q)) := by sorry

theorem rows_fast (h : Small f) : TableRows (fun q => rows (f q)) := by sorry

theorem total_fast (h : Small f) : Fast (fun q => total (f q) (mem (f q))) := by sorry

theorem prog_print (h : Small f) :
    Uniform parameters (fun q => total (f q) (mem (f q))) (fun q => prog (f q)) := by sorry

end Dyad
end FourierSchur.SmallUniform

end
end

-- Main Dag Flip
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform shared sign conversion for both sampled grid coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Control
open SmallEraseTM (parameters)
open MPSCoordinates MPSControl
open Grid GridWindow GridGaussian OccupationPreparation OccupationSigned
open GridFlagAux (turn pack_turn pack_surj)
open Toffoli (flipAt)
open ExactThree (ket ket_inner)

def mgLast {p : ℕ} (hp : 0 < p) : Fin p := ⟨p-1,by omega⟩

def mgFlip (p : ℕ) : Circuit (p+p) :=
  if hp : 0<p then
    place (turn (flat p p)) [bitNot (mgLast hp)] ++ place (flat p p) [bitNot (mgLast hp)]
  else []

theorem mgFlip_length (p : ℕ) : (mgFlip p).length ≤ 2 := by sorry

theorem mgNot_apply {p : ℕ} (i : Fin p) (ψ : Space p) (x : Bits p) :
    run [bitNot i] ψ x = ψ (flipAt i x) := by sorry

theorem mgFlip_run (p : ℕ) (hp : 0<p) (u : ℕ) :
    run (mgFlip p) (plane p (planeSample u (2^p/2) (spacing (2^p)))) = signedState p u := by sorry

theorem mgFlip_print {P : ℕ → ℕ} (hp : Fast P) (h : ∀ i, 0 < P i) :
    Uniform parameters (fun i => P i+P i) (fun i => mgFlip (P i)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Dyadic Oracle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform exact dyadic amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits A2TM
open NandCompiler (ket zeros join left right join_left join_right)
open SmallEraseTM (parameters)
open ElementaryFixed (C W cv val)
open BitCircuit (code width)
open DyadicFlag (ndata ndigit total encode digit marks marked)
open FlagFourier (state)
open DiscreteGaussianPrint (cutRows cutCount cutFlag cut_before cut_safe cut_run cutRows_fast cutFlag_fast cutCount_fast cutWidth_fast)

namespace Dyad
open SmallEraseTM
open SmallReflectionTM (localSign marker_numerators)
open DyadicFlag (signGate flagWire selector)
open DigitalPulse.Edge.Series.Tests (uniformI)
variable {n p : ℕ} {f : ℕ → ℕ}

def flipGate (i : Fin n) := signGate i false (-1) (by simp)

theorem flip_record (i : Fin n) (A : Numerators 1) (h : Accurate (localSign false) A p) :
    Describes p (flipGate i) (recordOne i.val A) := by sorry

theorem flip_uniform {N : ℕ → ℕ} {i : ∀ q, Fin (N q)} (hn : Fast N)
    (hi : Fast (fun q => (i q).val)) :
    Uniform parameters N (fun q => [flipGate (i q)]) := by sorry

theorem marks_print (h : Small f) :
    Uniform parameters (fun q => total (f q) (mem (f q))) (fun q => marks (f q) (mem (f q))) := by sorry

def oracle (d : ℕ) := prog d ++ marks d (mem d) ++ dagger (prog d)

theorem oracle_print (h : Small f) :
    Uniform parameters (fun q => total (f q) (mem (f q))) (fun q => oracle (f q)) := by sorry

theorem oracle_bound (d : ℕ) : (oracle d).length ≤ 24*count d+4 := by sorry

theorem oracle_run (d : ℕ) (z : C d) (hz : ‖cv z‖ ≤ 1) (j : Bits (ndigit d)) :
    let s := state (encode z) j (zeros 1) (zeros (mem d))
    run (oracle d) (ket s) = DyadicFlag.scalePhase z j • ket s := by sorry

theorem lift_print {B : ∀ q, Circuit (ndigit (f q))} (h : Small f)
    (hb : Uniform parameters (fun q => ndigit (f q)) B) :
    Uniform parameters (fun q => total (f q) (mem (f q)))
      (fun q => FlagFourier.lift (ndata (f q)) (mem (f q)) (B q)) := by sorry

def machine (d : ℕ) :=
  FlagFourier.sandwich (n:=ndata d) (k:=ndigit d) (u:=mem d) (oracle d)

theorem machine_print (h : Small f) :
    Uniform parameters (fun q => total (f q) (mem (f q))) (fun q => machine (f q)) := by sorry

end Dyad
end FourierSchur.SmallUniform

end
end
