import FourierSchur.Recursion.BrakeList

-- Recursive Compiler Brake Bill
section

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
    (testPair hn hd j).count = 3*scanFee n d + 4 := by
  let z := 0+(0+scanFee n d)
  change (z+(z+z))+4*1 = _
  unfold z
  omega

theorem widths (hn : 2≤n) (hd : 2≤d) (h : j≤d) (hb : d+n≤2^b) :
    pairBits n d ≤ 4*n*(b+1) ∧ pairBits n j ≤ 4*n*(b+1) ∧
    scanFee n d ≤ 14*n*(b+1) := by
  obtain ⟨ht,hw,_⟩ := sizes hn hd hb
  have hz : bits j ≤ b := Nat.clog_le_of_le_pow (by omega)
  have sz (a : ℕ) (ha : bits a ≤ b) : pairBits n a ≤ 4*n*(b+1) := by
    change Order.head n+n*bits a+(Order.head n+n*bits a) ≤ _
    nlinarith only [ht,Nat.le_mul_of_pos_left b (by omega : 0<n),Nat.mul_le_mul_left n ha]
  refine ⟨sz d hw,sz j hz,?_⟩
  unfold scanFee
  nlinarith only [hn,Nat.mul_le_mul_right n hw]

theorem cut_count (hn : 2≤n) (hd : 2≤d) (j : ℕ) :
    (halve hn hd j).count + (restore hn d j).count =
      3*(testPair hn hd j).count + 8 + 8*pairBits n d + 4*pairBits n j := by
  let u := (testPair hn hd j).count
  let p := pairBits n d
  let s := pairBits n j
  change ((u+(2+2)+4*s)+(u+(u+(0+2)+4*p))) +
    ((0+0)+((0+0)+(0+2))+4*p) = _
  unfold u p s
  omega

theorem cut_budget (hn : 2≤n) (hd : 2≤d) (h : j≤d) (hb : d+n≤2^b) :
    (cut hn hd j).2.length + 6*(cut hn hd j).1 ≤ 4000*n*(b+1) := by
  obtain ⟨ha,hc,he⟩ := widths hn hd h hb
  have hu := cut_count hn hd j
  rw [scans] at hu
  have hx : 2 ≤ n*(b+1) := hn.trans (Nat.le_mul_of_pos_right _ (by omega))
  rw [Nat.mul_assoc] at ha hc he ⊢
  exact (Nat.add_le_add_right (codec_fee (halve hn hd j) (restore hn d j))
    (6*bridgeRoom (halve hn hd j) (restore hn d j))).trans (by unfold bridgeRoom span;omega)

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Fee
section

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

theorem cut_pair (hn : 2≤n) (hd : 2≤d) (j : ℕ) : pairBits n j ≤ (cut hn hd j).1 :=
  (Nat.le_add_right ..).trans (cut_out hn hd j)

theorem cut_success (hn : 2≤n) (hj : 2≤j) (h : j≤d) (x : Layout n j) :
    run (cut hn (hj.trans h) j).2 (ReachPad (cut_in hn (hj.trans h) j)
      (ket (code (packed (HalfRoute.widen h x))))) =
      ReachPad (cut_pair hn (hj.trans h) j) (ket (code (packed x))) := by
  rw [(cut_run hn hj h _).1,HalfRoute.mark_widen]
  simp only [recordBits,emptyBits]
  have hz : join (bit false) (zeros (BitCircuit.width (RowHalvingPrint.PairBlock n d))) =
      zeros (1+pairBits n d) := RowExtensionPrinter.join_zero 1 (pairBits n d)
  rw [hz,← NandCompiler.clean_ket,← ReachPad_add,ReachPad_comp]

theorem cut_failed (hn : 2≤n) (hj : 2≤j) (h : j≤d) (x : Layout n d) (hx : bad j x = true) :
    run (cut hn (hj.trans h) j).2 (ReachPad (cut_in hn (hj.trans h) j) (ket (code (packed x)))) =
      ReachPad (cut_out hn (hj.trans h) j)
        (ket (join (zeros (pairBits n j)) (join (bit true) (code (packed x))))) := by
  rw [(cut_run hn hj h x).1]
  simp only [HalfRoute.mark,hx,if_true,recordBits,emptyBits]
  rfl

theorem cut_zero (hn : 2≤n) (hj : 2≤j) (h : j≤d) :
    let u := cut hn (hj.trans h) j
    run u.2 (ket (zeros u.1)) = ket (zeros u.1) := by
  have he := cut_success hn hj h (HalfRoute.empty n hj)
  have h0 : HalfRoute.widen h (HalfRoute.empty n hj) = HalfRoute.empty n (hj.trans h) := rfl
  rw [h0,emptyBits,emptyBits] at he
  change run (cut hn (hj.trans h) j).2 (ReachPad (cut_in hn (hj.trans h) j)
    (ket (zeros (pairBits n d)))) = ReachPad (cut_pair hn (hj.trans h) j) (ket (zeros (pairBits n j))) at he
  rw [DigitalPulse.Edge.Echo.pad_zero,DigitalPulse.Edge.Echo.pad_zero] at he
  exact he

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Width
section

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
      ReachPad (cut_pair hm (hj.trans h) j) (state hj hr t x) := by
  simp only [wide,state,SignPost.load_eq,expanded_sum,map_sum,map_smul]
  refine Finset.sum_congr rfl fun z _ => ?_
  have he : enc M (hj.trans h) (extend h z) =
      code (packed (HalfRoute.widen h (data hj z))) :=
    congrArg (fun y => code (packed y)) (HalfRoute.widened hj h z)
  rw [he]
  exact congrArg (fun y => (image M hr t *ᵥ coeff r x.val) z • y)
    (cut_success hm hj h (data hj z))

theorem cut_error {a C ℓ : ℝ} {H : ℕ} (hm : 2≤M) (hj : 2≤j) (hb : 1≤H)
    (hr : r + Encoding.up r H ≤ j) (ha : 0≤a) (hc : 0≤C) (hl : a+C+2 ≤ ℓ)
    (hM : (M:ℝ) ≤ Real.exp (C*ℓ)) (x : Domain M r v) :
    Maps (cut hm (by omega : 2≤2*j) j)
      (state (by omega : 2≤2*j) (by omega : r≤2*j) (parameter H j ℓ) x)
      (state hj (by omega : r≤j) (parameter H j ℓ) x) (Real.exp (-a*ℓ)) := by
  refine ⟨cut_in hm _ _,cut_pair hm _ _,?_⟩
  rw [← exact_image hm hj (by omega : r≤j) (by omega : j≤2*j) (parameter H j ℓ) x,
    ← map_sub,← map_sub,LinearIsometryEquiv.norm_map,LinearIsometry.norm_map]
  have h := (HalfPhysical.loss_norm hj hb hr (show 0<ℓ by linarith) x).trans
    (HalfParams.loss ha hc hl hM)
  rw [state,wide,HalfPhysical.difference,Coherent.load_norm]
  rwa [HalfPhysical.state,HalfPhysical.wide,HalfPhysical.difference,Coherent.load_norm] at h

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Sort
section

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
    check M j = cut hm (by omega : 2≤2*j) j := by
  unfold check
  simp only [max_eq_right hm,max_eq_right (show 2≤2*j by omega)]

theorem check_print (hf : Fast f) (hg : Fast g) : Printed (fun q => check (f q) (g q)) :=
  cut_print (max_fast (fast_const 2) hf)
    (max_fast (fast_const 2) (nprod (fast_const 2) hg)) hg
    (fun _ => le_max_left _ _) (fun _ => le_max_left _ _)

theorem check_budget (x : Input L M r v) (hi : i < explicitJ L M r A) :
    let c := check M (axis L M r A i)
    c.2.length + 6*c.1 ≤ 4000*M*(initialWidth L M r A+1) := by
  have hm : 2≤M := (RowHalvingScale.data x).2.2.2.1
  obtain ⟨hj,_,hw⟩ := RowHalvingPrint.level_bounds x hi
  dsimp only [axis]
  rw [check_eq hm hj]
  exact cut_budget hm _ (by omega) hw

theorem check_action (x : Input L M r v) (hi : i < explicitJ L M r A)
    (hu : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0≤B) (hl : (A:ℝ)+1+B+2 ≤ (L:ℝ)) :
    let j := axis L M r A i
    let θ := InitDecay.parameter (L^5) j L
    ∃ hj : 2≤j, ∃ hr : r≤j, ∀ y : Domain M r v,
      Maps (check M j) (state (by omega : 2≤2*j) (by omega) θ y)
        (state hj hr θ y) (tolerance A L) := by
  intro j θ
  have hm : 2≤M := (RowHalvingScale.data x).2.2.2.1
  have hb : 1≤L^5 := le_trans (by decide) (RowHalvingScale.data x).1
  obtain ⟨hj,hr,_⟩ := RowHalvingPrint.level_bounds x hi
  refine ⟨hj,(Nat.le_add_right ..).trans hr,fun y => ?_⟩
  rw [check_eq hm (show 2≤j from hj)]
  have hv := cut_error hm hj hb hr (by positivity : 0≤(A:ℝ)+1) hB hl
    (RowHalvingScale.terminal_scale x hu).1 y
  rw [neg_mul] at hv
  exact hv

end FourierSchur.RecursiveCompiler.StopLoop

end
end
