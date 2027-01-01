import FourierSchur.Recursion.TreeLeaf

-- Recursive Compiler Tree Split
section

/-! Put the two child encoders into their exact parent layouts, with all capacities clipped at the original m. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Tree
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Type} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup debit unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}

variable (env : Setup V T table t K e L m d α) (pr : Rate C c e L D)
include env pr

theorem split_ok (x : RowRecursionPrice.Input L (min m (s*w)) u s w) (hw : w≤d)
    (a : Sound (joinBank table (L^2)) L m D (peak L m d e) α xs E u w)
    (b : Sound (joinBank table (L^2)) L m D (peak L m d e) α ys F
      (RowRecursionPrice.rows L u s) (width (min m (s*w)) u w)) :
    Sound (joinBank table (L^2)) L m D (peak L m d e) α
      (xs++[.extend u s w]++ys) (split T L m s w u E F) s w := by
  obtain ⟨p₁,hu,δ,hδ,he,hE⟩ := a
  obtain ⟨p₂,hv,η,hη,hf,hF⟩ := b
  have hs := x.extend
  have r : RowRecursionPrice.rows L u s ≤ s := Nat.sub_le _ _
  have v : width (min m (s*w)) u w ≤ w := min_le_left ..
  have z := Branch.internal env (E:=E) (F:=F) x (min_le_left ..) hδ hη
  have l : 0≤tolerance α L := (Real.exp_pos _).le
  refine ⟨split_paid env pr x hw p₁ p₂,by omega,δ+(6*tolerance α L+tolerance α L+η),
    by positivity,?_,z ?_ ?_⟩
  · have n : 1≤(Site.extend u s w).cap m := (RowRecursionPrice.scale x).2.2.2
    have g := allowance_one n α L
    have h := Branch.local_error α L
    rw [fee_append,fee_append]
    linarith
  · rw [Branch.clip hs.le le_rfl]
    exact hE
  · rw [Branch.clip r v]
    exact hF

end FourierSchur.RecursiveCompiler.Tree

end
end

-- Recursive Compiler Tree Turn
section

/-! Run the optional signed transposition and account for both physical calls in order. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Tree
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Type} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup debit unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}

variable (env : Setup V T table t K e L m d α) (pr : Rate C c e L D)
include env pr

theorem turn_ok (hv : ∀ q ∈ convertPair s w, Site.Valid L m d q)
    (ha : Sound (joinBank table (L^2)) L m D (peak L m d e) α xs E (max s w) (min s w)) :
    Sound (joinBank table (L^2)) L m D (peak L m d e) α (xs++convertPair s w)
      (turn T L m ⌈α⌉₊ s w E) s w := by
  by_cases h : s<w
  · have hl := env.large
    obtain ⟨x,y⟩ := Splice.pair_inputs (by omega : 2≤L) h hv
    have u := hv (.perm s w false) (by simp [convertPair,h])
    have hw : w≤d := u.2.1
    have g := (RecursionNode.geometry _ u).2.2.2.2
    rw [max_eq_right h.le,min_eq_left h.le] at ha
    obtain ⟨hp,hr,δ,hδ,he,ha⟩ := ha
    rw [Nat.mul_comm w s] at ha
    obtain ⟨v,b⟩ := flip env (E:=E) x y hw h.le (min_le_left _ _) ha hp
    have hu := (RowHalvingScale.data x).2.2.1
    have hz : 0≤gap α L := (Real.exp_pos _).le
    rw [turn,if_pos h]
    refine ⟨?_,by omega,δ+gap α L+gap α L,by positivity,?_,v⟩
    · apply relaxation b.1
      · rw [bill_append]
        exact Nat.add_le_add_left (signed pr h (env.positive.trans env.narrow)
          env.finite hl (by omega)) _
      · rw [RecursionNode.load_append,turn_load h,Nat.add_mul,Nat.mul_assoc]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (perm_tensor pr _)) _
    · rw [fee_append,add_assoc]
      exact add_le_add he (turn_error h g _ _)
  · have z := le_of_not_gt h
    simpa only [turn,convertPair,if_neg h,List.append_nil,max_eq_left z,min_eq_right z] using ha

end FourierSchur.RecursiveCompiler.Tree

end
end

-- Recursive Compiler Tree Induct
section

/-! Induct on the oriented rectangle tree, including all signed turns before each returning parent. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Tree
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Type} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup debit unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}

variable (env : Setup V T table t K e L m d α) (pr : Rate C c e L D)
include env pr

theorem induction_tree (plan : Plan (L^5) m d j s v B)
    (mem : ∀ q ∈ sites L m j s v, q ∈ RecursionNode.program L m d) :
    Sound (joinBank table (L^2)) L m D (peak L m d e) α (sites L m j s v)
      (compile T L m ⌈α⌉₊ j s v) s v := by
  have hl := env.large
  have good := (RecursionNode.schedule (by omega : 4≤L) env.positive env.narrow env.finite).1
  induction plan with
  | @leaf j s v hv ho hm hw hs =>
    simp only [sites,compile,if_pos hs] at mem ⊢
    exact leaf_ok env pr (mem _ (by simp))
  | @node j s v u p w a b hv ho hm hw hs hu hp hw' hc upper lower iha ihb =>
    have x : RowRecursionPrice.Input L (min m (s*v)) u s v :=
      ⟨by omega,hc.transposeUpper.1,hc.rowCut.2.2.1,hc.rowCut.2.2.2.1,
        hc.transposeUpper.2,hc.rowCut.2.2.2.2,min_le_right _ _⟩
    have hy : RowRecursionPrice.rows L u s = p := (RowRecursionPrice.cut_ok x).2.2.2.2.2.1.trans hp.symm
    have hz : width (min m (s*v)) u v = w := hw'.symm
    simp only [sites,compile,if_neg (not_le.mpr hs),← hu,← hp,← hw',hz] at mem ⊢
    have f := iha (fun q hq => mem q (by simp only [List.mem_append];tauto))
    have g := ihb (fun q hq => mem q (by simp only [List.mem_append];tauto))
    have e := turn_ok env pr (s:=u) (w:=v)
      (fun q hq => good _ (mem q (by simp only [List.mem_append];tauto))) f
    have k := turn_ok env pr (s:=p) (w:=w)
      (fun q hq => good _ (mem q (by simp only [List.mem_append];tauto))) g
    refine split_ok env pr x hw e ?_
    rw [hy,hz]
    exact k

end FourierSchur.RecursiveCompiler.Tree

end
end

-- Recursive Compiler Tree Root
section

/-! Finish the root by the adjoint of the permutation encoder. The small branch is the adjoint of the direct Fourier list. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Tree
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Type} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup debit unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}

def Result (lib : Library) (L m d D : ℕ) (H α : ℝ) (E : Cell) :=
  let xs := RecursionNode.program L m d
  Issued lib L m D H xs E ∧
  ∃ ht : RectRegisters.W m ≤ E.1,
    Direct.Explicit.Restricted.Action (F:=directed E true) d ht (fee L m α xs)

theorem direct_inverse (h : RectRegisters.W m ≤ E.1)
    (he : Direct.Explicit.Restricted.Action (F:=E) d h δ) (a : δ≤ε) :
    Direct.Explicit.Restricted.Action (F:=directed (directed E true) true) d h ε := by
  intro x y g p
  change ‖run (dagger (dagger E.2)) (ReachPad h x) - ReachPad h y‖ ≤ ε
  rw [TMAdjoint.involutive]
  exact (he x y g p).trans a

theorem bill_inverse (h : E.2.length ≤ bill L m D xs) :
    Issued lib L m D H xs (directed E true) := by
  have p : Paid lib (directed E true).2 E.2.length 0 H := (Paid.gates lib E.2 H).dagger
  exact relaxation (E:=directed E true) p h (Nat.zero_le _)

variable (env : Setup V T table t K e L m d α) (pr : Rate C c e L D)
include env pr

theorem small_root (h : m ≤ (L^5)^4) :
    Result (joinBank table (L^2)) L m d D (peak L m d e) α (circuit T L m d ⌈α⌉₊) := by
  let E := Splice.small (job L m m d ⌈α⌉₊ 0)
  have hl := env.large
  have hm := env.positive.trans env.narrow
  obtain ⟨hc,a,f⟩ := Splice.direct_case pr.cheap (by omega) h (Branch.clocks env).2.1 d ⌈α⌉₊ 0
  simp only [Result,circuit,RecursionNode.program,if_pos h]
  refine ⟨?_,a,direct_inverse (E:=E) a f ?_⟩
  · apply bill_inverse (E:=E)
    refine hc.trans ?_
    rw [bill,load_one,Site.cap,mul_comm C m,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ pr.small).trans (Nat.le_add_right ..)
  · have z := allowance_one (m:=m) (q:=.small) hm α L
    have a := Branch.local_error α L
    have b : 0≤gap α L := (Real.exp_pos _).le
    linarith

end FourierSchur.RecursiveCompiler.Tree

end
end
