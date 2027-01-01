import FourierSchur.Recursion.TreeSplit
import FourierSchur.Recursion.TreeLeaf

-- Recursive Compiler Tree Closing
section

/-! A nonterminal root has a certified encoder at depth 12 L and one last conversion. -/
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

theorem large_root (h : (L^5)^4 < m) :
    Result (joinBank table (L^2)) L m d D (peak L m d e) α (circuit T L m d ⌈α⌉₊) := by
  have hl := env.large
  have hb : 16 ≤ L^5 := (by decide : 16 ≤ 4^5).trans (Nat.pow_le_pow_left (by omega : 4≤L) _)
  obtain ⟨a,pl⟩ := Encoding.plan_exists hb env.positive env.narrow le_rfl le_rfl
    (Encoding.logarithmic_depth (by omega) env.narrow env.finite)
  have q := (RecursionNode.schedule (by omega : 4≤L) env.positive env.narrow env.finite).1
  simp only [RecursionNode.program,if_neg (not_le.mpr h)] at q
  have r := Splice.valid_perm (by omega : 2≤L) (q (.perm m d true) (by simp))
  have k : min m (m*d) = m := min_eq_left (Nat.le_mul_of_pos_right m env.positive)
  rw [k] at r
  obtain ⟨p,b,δ,hδ,g,e₁⟩ := induction_tree env pr pl (by
    intro j hj
    simp only [RecursionNode.program,if_neg (not_le.mpr h)]
    exact List.mem_append_left _ hj)
  rw [k] at e₁
  obtain ⟨⟨hw,hw'⟩,f⟩ := Splice.closing env.printed env.ordered env.loaded env.accuracy
    (B:=2) (by norm_num) (Branch.area env le_rfl env.narrow) env.clock r 0
    (E:=compile T L m ⌈α⌉₊ (12*L) m d) e₁ p
  simp only [Result,circuit,RecursionNode.program,if_neg (not_le.mpr h)]
  refine ⟨?_,hw,?_⟩
  · refine relaxation f.1 ?_ ?_
    · rw [bill_append]
      exact Nat.add_le_add_left (root_cost pr env.positive _) _
    · rw [RecursionNode.load_append,load_one,Site.cap,k,Nat.add_mul]
      exact Nat.add_le_add_left (perm_tensor pr _) _
  · intro x y z n
    apply (hw' x y z n).trans
    rw [fee_append]
    have hm : 1≤(Site.perm m d true).cap m := by
      rw [Site.cap,k]
      exact env.positive.trans env.narrow
    have a := allowance_one hm α L
    have b : 0≤gap α L := (Real.exp_pos _).le
    linarith

theorem root :
    Result (joinBank table (L^2)) L m d D (peak L m d e) α (circuit T L m d ⌈α⌉₊) := by
  rcases le_or_gt m ((L^5)^4) with h|h
  · exact small_root env pr h
  · exact large_root env pr h

end FourierSchur.RecursiveCompiler.Tree

end
end

-- Recursive Compiler Tree Output
section

/-! Both physical directions on every normalized coherent narrow Fourier input, including padding and the phase. -/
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

def Inverse (E : Cell) (m d : ℕ) (ε : ℝ) :=
  ∃ h : RectRegisters.W m ≤ E.1,
    ∀ x y, (GateBounds.narrow Main.data m d).valid x y → ‖x‖ = 1 →
      ‖run E.2 (ReachPad h y) - ReachPad h x‖ ≤ ε ∧
      ‖run (dagger E.2) (ReachPad h x) - ReachPad h y‖ ≤ ε

theorem action (h : RectRegisters.W m ≤ E.1)
    (he : Direct.Explicit.Restricted.Action (F:=directed E true) d h δ) (a : δ≤ε) :
    Inverse E m d ε := by
  refine ⟨h,?_⟩
  intro x y g n
  have r : ‖run (dagger E.2) (ReachPad h x) - ReachPad h y‖ ≤ ε := (he x y g n).trans a
  refine ⟨?_,r⟩
  rw [run_dagger,← (run E.2).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev] at r
  exact r

theorem sum_bound (h : load m xs ≤ RecursionNode.factor L*m) (e c C : ℕ) :
    load m xs * (multiplier C * L^degree e c) ≤
      (5185*multiplier C)*m*L^(degree e c+2) := by
  refine (Nat.mul_le_mul_right _ h).trans_eq ?_
  unfold RecursionNode.factor
  rw [pow_add]
  ring

def volume (L m d : ℕ) := ((RecursionNode.fourierChildren L m d).map (Permutation.lengths L)).sum

theorem volume_eq (L m d : ℕ) : volume L m d = debit L m (RecursionNode.program L m d) := by
  simp only [volume,debit,RecursionNode.fourierChildren,RecursionNode.capacities,RecursionNode.requestList,
    List.map_map,Function.comp_def]
  rfl

end FourierSchur.RecursiveCompiler.Tree

end
end

-- Recursive Compiler Tree Budget
section

/-! An explicit precision choice and an ordinary gate bound plus the lengths of exactly the requested calls. -/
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

open Strict.UniformStop (bothWays)
open RecursionNode (program factor schedule valid_children fourierChildren requestList)

def outcome (T : Machine) (table : ℕ → ℕ → ℕ → Library) (e P g L m d : ℕ) (α : ℝ) :=
  let z := circuit T L m d ⌈α+4⌉₊
  let b := P*m*L^g
  let req := fourierChildren L m d
  Inverse z m d (gap α L) ∧
    bothWays (joinBank table (L^2)) z (b+volume L m d) b (peak L m d e) ∧
    (∀ x ∈ req, 2≤x.1 ∧ x.1<m ∧ 1≤x.2 ∧ x.2=min d x.1) ∧
    req.length = (requestList L m d).length ∧ 2*(req.map Prod.fst).sum≤m

theorem invoke (env : Setup V T table t K e L m d (α+4))
    (hc : Splice.cheap C c) (h : 10≤c) :
    outcome T table e (5185*multiplier C) (degree e c+2) L m d α := by
  have hl := env.large
  have pr := rate hc h (by omega : 1≤L) e
  obtain ⟨f,hw,g⟩ := root env pr
  have z := (schedule (by omega : 4≤L) env.positive env.narrow env.finite).2
  have b := sum_bound z e c C
  obtain ⟨_,q,w,p⟩ := valid_children hl env.positive env.narrow env.finite
  refine ⟨action hw g (reserve hl env.bounded z _),?_,q,w,p⟩
  apply Permutation.price f
  · rw [volume_eq]
    exact Nat.add_le_add_right b _
  · exact b

end FourierSchur.RecursiveCompiler.Tree

end
end

-- Recursive Compiler Tree Result
section

/-! Unconditional physical correctness and resource bounds for the literal recursion, before the global binary emission proof. -/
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

def threshold (K : ℕ) (α : ℝ) := max 100 (Permutation.start K ⌈α+4⌉₊ 2)

theorem bounded (hm : (m:ℝ)≤Real.exp L) : m≤4^L := by
  have h : Real.exp L ≤ (4:ℝ)^L := by
    rw [← mul_one (L:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  exact_mod_cast hm.trans h

theorem physical :
    ∃ (V T : Machine) (table : ℕ → ℕ → ℕ → Library) (t K e P g : ℕ),
      Printed V ∧ Printed T ∧ MainPhysical.access V table t K ∧
      MainPhysical.Digital.row_program V T t K e ∧ 0<P ∧ 0<g ∧
      ∀ α : ℝ, 0<α → ∀ {L m d : ℕ}, threshold K α ≤ L → 1≤d → d≤m →
        (m:ℝ)≤Real.exp L → outcome T table e P g L m d α := by
  obtain ⟨V,T,t,K,e,hv,_,hi,hp,_⟩ := MainPhysical.Digital.row_supply
  obtain ⟨table,h⟩ := Permutation.table_of hi
  obtain ⟨C,c,hC,hc,hf⟩ := Splice.small_fee
  refine ⟨V,T,table,t,K,e,5185*multiplier C,degree e c+2,hv,hp.1,h,hp,?_,by omega,?_⟩
  · have g : 0<multiplier C := by unfold multiplier;omega
    exact Nat.mul_pos (by decide) g
  intro α ha L m d hL hd hw hm
  obtain ⟨u,v⟩ := max_le_iff.mp hL
  have env : Setup V T table t K e L m d (α+4) :=
    ⟨hp.1,hp.2.1,h,u,hd,hw,bounded hm,hm,by linarith,v⟩
  exact invoke env hf hc

end FourierSchur.RecursiveCompiler.Tree

end
end
