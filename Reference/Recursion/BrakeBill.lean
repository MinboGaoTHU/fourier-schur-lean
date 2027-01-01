import Reference.Recursion.BrakeList

-- Recursive Compiler Brake Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Count all three complete scans and both multiplexers. The work also bounds the workspace of the generated reversible circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop
open Model QueryPhysical
open SmallUniform hiding frameSize
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed Installed chain)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base calls)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered hardware access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance)
open Direct.Explicit.Lane (rectangle)
variable {L M r v t K e A i N n d j : ℕ} {V T U E F : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library}
open PermutationPreparation
open SmallEraseTM
open EffectiveLibraryBinary (nat_sub)
open BitCircuit (code)
open Tableaux (Word)
open SmallValid (bits)
open NandCompiler (join)
open SchurCode (pack)
open VariableBack (bound bound_eq bound_fast smallPos)
open PermutationPreparation.Order (line)
variable {w : ℕ} {f g h : ℕ → ℕ}
open VariableBack (bit)
open InitLayout (Index)
open RowHalvingPrint (pairBits pairBits_fast)
open PermutationPreparation.Order (joint padded cap side_pos send undo)
open NandCompiler (ket zeros)
open Model.Generation
variable {m b : ℕ}
open RowHalvingPrint (packed read_pair pairTaps pair_safe pairTaps_fast)
open HalfRoute (bad Layout narrow)

abbrev scanFee (n d : ℕ) :=
  (0+(2+(1+7*bits d)))*n+(2+(1+7*(n*1)))

theorem scans (hn : 2≤n) (hd : 2≤d) (j : ℕ) :
    (testPair hn hd j).count = 3*scanFee n d + 4 := by sorry

theorem widths (hn : 2≤n) (hd : 2≤d) (h : j≤d) (hb : d+n≤2^b) :
    pairBits n d ≤ 4*n*(b+1) ∧ pairBits n j ≤ 4*n*(b+1) ∧
    scanFee n d ≤ 14*n*(b+1) := by sorry

theorem cut_count (hn : 2≤n) (hd : 2≤d) (j : ℕ) :
    (halve hn hd j).count + (restore hn d j).count =
      3*(testPair hn hd j).count + 8 + 8*pairBits n d + 4*pairBits n j := by sorry

theorem cut_budget (hn : 2≤n) (hd : 2≤d) (h : j≤d) (hb : d+n≤2^b) :
    (cut hn hd j).2.length + 6*(cut hn hd j).1 ≤ 4000*n*(b+1) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Fee
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Widened strings pass exactly. All-zero data is a fixed point, including every flag wire. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop
open Model QueryPhysical
open SmallUniform hiding frameSize
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed Installed chain)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base calls)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered hardware access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance)
open Direct.Explicit.Lane (rectangle)
variable {L M r v t K e A i N n d j : ℕ} {V T U E F : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library}
open PermutationPreparation
open SmallEraseTM
open EffectiveLibraryBinary (nat_sub)
open BitCircuit (code)
open Tableaux (Word)
open SmallValid (bits)
open NandCompiler (join)
open SchurCode (pack)
open VariableBack (bound bound_eq bound_fast smallPos)
open PermutationPreparation.Order (line)
variable {w : ℕ} {f g h : ℕ → ℕ}
open VariableBack (bit)
open InitLayout (Index)
open RowHalvingPrint (pairBits pairBits_fast)
open PermutationPreparation.Order (joint padded cap side_pos send undo)
open NandCompiler (ket zeros)
open Model.Generation
variable {m b : ℕ}
open RowHalvingPrint (packed read_pair pairTaps pair_safe pairTaps_fast)
open HalfRoute (bad Layout narrow)

theorem cut_pair (hn : 2≤n) (hd : 2≤d) (j : ℕ) : pairBits n j ≤ (cut hn hd j).1 := by sorry

theorem cut_success (hn : 2≤n) (hj : 2≤j) (h : j≤d) (x : Layout n j) :
    run (cut hn (hj.trans h) j).2 (ReachPad (cut_in hn (hj.trans h) j)
      (ket (code (packed (HalfRoute.widen h x))))) =
      ReachPad (cut_pair hn (hj.trans h) j) (ket (code (packed x))) := by sorry

theorem cut_failed (hn : 2≤n) (hj : 2≤j) (h : j≤d) (x : Layout n d) (hx : bad j x = true) :
    run (cut hn (hj.trans h) j).2 (ReachPad (cut_in hn (hj.trans h) j) (ket (code (packed x)))) =
      ReachPad (cut_out hn (hj.trans h) j)
        (ket (join (zeros (pairBits n j)) (join (bit true) (code (packed x))))) := by sorry

theorem cut_zero (hn : 2≤n) (hj : 2≤j) (h : j≤d) :
    let u := cut hn (hj.trans h) j
    run u.2 (ket (zeros u.1)) = ket (zeros u.1) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The tagged physical operation is exact on the widened image. The only approximation here is the pre-existing amplitude outside that image. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop
open Model
open QueryPhysical hiding state
open SmallUniform hiding frameSize
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed Installed chain)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base calls)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered hardware access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance)
open Direct.Explicit.Lane (rectangle)
variable {L M r v t K e A i N n d j : ℕ} {V T U E F : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library}
open PermutationPreparation
open SmallEraseTM
open EffectiveLibraryBinary (nat_sub)
open BitCircuit (code)
open Tableaux (Word)
open SmallValid (bits)
open NandCompiler (join)
open SchurCode (pack)
open VariableBack (bound bound_eq bound_fast smallPos)
open PermutationPreparation.Order (line)
variable {w : ℕ} {f g h : ℕ → ℕ}
open VariableBack (bit)
open InitLayout (Index)
open RowHalvingPrint (pairBits pairBits_fast)
open PermutationPreparation.Order (joint padded cap side_pos send undo)
open NandCompiler (ket zeros)
open Model.Generation
variable {m b : ℕ}
open RowHalvingPrint (packed read_pair pairTaps pair_safe pairTaps_fast)
open HalfRoute (bad Layout narrow)

open scoped Matrix
open HalfRoute (data extend)
open HalfOverlap (image expanded_sum)
open InitLaunch (Domain)
open InitPromise (coeff)
open InitDecay (parameter)
open RowHalvingPrint (enc state wide)

theorem exact_image (hm : 2≤M) (hj : 2≤j) (hr : r≤j) (h : j≤d)
    (t : ℝ) (x : Domain M r v) :
    run (cut hm (hj.trans h) j).2 (ReachPad (cut_in hm (hj.trans h) j) (wide hj hr h t x)) =
      ReachPad (cut_pair hm (hj.trans h) j) (state hj hr t x) := by sorry

theorem cut_error {a C ℓ : ℝ} {H : ℕ} (hm : 2≤M) (hj : 2≤j) (hb : 1≤H)
    (hr : r + Encoding.up r H ≤ j) (ha : 0≤a) (hc : 0≤C) (hl : a+C+2 ≤ ℓ)
    (hM : (M:ℝ) ≤ Real.exp (C*ℓ)) (x : Domain M r v) :
    Maps (cut hm (by omega : 2≤2*j) j)
      (state (by omega : 2≤2*j) (by omega : r≤2*j) (parameter H j ℓ) x)
      (state hj (by omega : r≤j) (parameter H j ℓ) x) (Real.exp (-a*ℓ)) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary selection of the tagged transition using the actual round index and common precision. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop
open Model
open QueryPhysical hiding state
open SmallUniform hiding frameSize
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed Installed chain)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base calls)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered hardware access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance)
open Direct.Explicit.Lane (rectangle)
variable {L M r v t K e A i N n d j : ℕ} {V T U E F : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library}
open PermutationPreparation
open SmallEraseTM
open EffectiveLibraryBinary (nat_sub)
open BitCircuit (code)
open Tableaux (Word)
open SmallValid (bits)
open NandCompiler (join)
open SchurCode (pack)
open VariableBack (bound bound_eq bound_fast smallPos)
open PermutationPreparation.Order (line)
variable {w : ℕ} {f g h : ℕ → ℕ}
open VariableBack (bit)
open InitLayout (Index)
open RowHalvingPrint (pairBits pairBits_fast)
open PermutationPreparation.Order (joint padded cap side_pos send undo)
open NandCompiler (ket zeros)
open Model.Generation
variable {m b : ℕ}
open RowHalvingPrint (packed read_pair pairTaps pair_safe pairTaps_fast)
open HalfRoute (bad Layout narrow)
open PermutationCalls (axis)
open RowHalvingPrint (state)
open InitLaunch (Domain)

def check (M j : ℕ) : Cell := cut (le_max_left 2 M) (le_max_left 2 (2*j)) j

theorem check_eq (hm : 2≤M) (hj : 2≤j) :
    check M j = cut hm (by omega : 2≤2*j) j := by sorry

theorem check_print (hf : Fast f) (hg : Fast g) : Printed (fun q => check (f q) (g q)) := by sorry

theorem check_budget (x : Input L M r v) (hi : i < explicitJ L M r A) :
    let c := check M (axis L M r A i)
    c.2.length + 6*c.1 ≤ 4000*M*(initialWidth L M r A+1) := by sorry

theorem check_action (x : Input L M r v) (hi : i < explicitJ L M r A)
    (hu : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0≤B) (hl : (A:ℝ)+1+B+2 ≤ (L:ℝ)) :
    let j := axis L M r A i
    let θ := InitDecay.parameter (L^5) j L
    ∃ hj : 2≤j, ∃ hr : r≤j, ∀ y : Domain M r v,
      Maps (check M j) (state (by omega : 2≤2*j) (by omega) θ y)
        (state hj hr θ y) (tolerance A L) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end
