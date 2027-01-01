import FourierSchur.Recursion.MarketByCapRotor
import FourierSchur.ExteriorPowers.ExteriorFlowClockedError

-- Recursive Compiler Market By Cap Induct
section

/-! Recursive substitution for the two orientations and all cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Selective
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
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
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
open Branch (unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

variable (env : Context V T table t K e L m d α) (pr : Rate C c e L D)
  (hX : complete X (tolerance α L/8) ∧ complete X (tolerance ⌈α⌉₊ L/8) ∧ sameChild X d)
include env hX

theorem flip (x : RowHalvingScale.Input L M s w) (y : RowHalvingScale.Input L M w s)
    (hw : w≤d) (hs : s≤w) (hm : M≤m)
    (he : Enc E M w s (by have := (RowHalvingScale.data y).2.2.1;omega) δ)
    (hp : Paid (joinBank table (L^2)) E.2 j k (peak L m d e)) :
    let z := orient X T (job L M s w ⌈α⌉₊ 0) E
    Enc z M s w (by have := (RowHalvingScale.data x).2.2.1;omega) (δ+gap α L+gap α L) ∧
    bothWays (joinBank table (L^2)) z (j+siteFee X L M s w e)
      (k+2*(M*unitCost e L)) (peak L m d e) := by
  have a := hw.trans env.narrow
  have h₁ := (RowHalvingScale.data x).2.2.1
  have h₂ := (RowHalvingScale.data y).2.2.1
  obtain ⟨f,p⟩ := site_port env.printed env.ordered (env.loaded hm) hX.2.1 env.accuracy (B:=2) (by norm_num)
    (area env (hs.trans a) a) env.clock x hw 0
  obtain ⟨g,q⟩ := site_port env.printed env.ordered (env.loaded hm) hX.2.1 env.accuracy (B:=2) (by norm_num)
    (area env a (hs.trans a)) env.clock y (hs.trans hw) 0
  dsimp only [orient]
  rw [SignedTransposition.exchanged_job]
  refine ⟨SignedTransposition.steps_port L s w ⌈α⌉₊ 0 h₁ h₂ (e:=E)
    (a:=device X T (job L M w s ⌈α⌉₊ 0)) (b:=device X T (job L M s w ⌈α⌉₊ 0))
    he (fun z => (g z).1) (fun z => (f z).1),?_⟩
  have u := Splice.steps_paid (E:=E) (P:=device X T (job L M w s ⌈α⌉₊ 0))
    (Q:=device X T (job L M s w ⌈α⌉₊ 0)) L s w ⌈α⌉₊ 0 M hp
      (Splice.raise_peak q (peak_mono hm)) (Splice.raise_peak p (peak_mono hm))
  apply Permutation.price u
  · unfold siteFee;omega
  · unfold unitCost;omega

include pr

theorem split_ok (x : RowRecursionPrice.Input L (min m (s*w)) u s w) (hw : w≤d)
    (a : Sound X (joinBank table (L^2)) L m D (peak L m d e) α xs E u w)
    (b : Sound X (joinBank table (L^2)) L m D (peak L m d e) α ys F
      (RowRecursionPrice.rows L u s) (width (min m (s*w)) u w)) :
    Sound X (joinBank table (L^2)) L m D (peak L m d e) α
      (xs++[.extend u s w]++ys) (split X T L m s w u E F) s w := by
  obtain ⟨p₁,hu,δ,hδ,he,hE⟩ := a
  obtain ⟨p₂,hv,η,hη,hf,hF⟩ := b
  have hs := x.extend
  have r : RowRecursionPrice.rows L u s ≤ s := Nat.sub_le _ _
  have v : width (min m (s*w)) u w ≤ w := min_le_left ..
  have z := internal env hX.1 (E:=E) (F:=F) x (min_le_left ..) hδ hη
  have l : 0≤tolerance α L := (Real.exp_pos _).le
  refine ⟨split_paid (X:=X) env pr hX.2.2 x hw p₁ p₂,by omega,δ+(6*tolerance α L+tolerance α L+η),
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

theorem turn_ok (hv : ∀ q ∈ convertPair s w, Site.Valid L m d q)
    (ha : Sound X (joinBank table (L^2)) L m D (peak L m d e) α xs E (max s w) (min s w)) :
    Sound X (joinBank table (L^2)) L m D (peak L m d e) α (xs++convertPair s w)
      (turn X T L m ⌈α⌉₊ s w E) s w := by
  by_cases h : s<w
  · have hl := env.large
    obtain ⟨x,y⟩ := Splice.pair_inputs (by omega : 2≤L) h hv
    have u := hv (.perm s w false) (by simp [convertPair,h])
    have hw : w≤d := u.2.1
    have g := (RecursionNode.geometry _ u).2.2.2.2
    rw [max_eq_right h.le,min_eq_left h.le] at ha
    obtain ⟨hp,hr,δ,hδ,he,ha⟩ := ha
    rw [Nat.mul_comm w s] at ha
    obtain ⟨v,b⟩ := flip env hX (E:=E) x y hw h.le (min_le_left _ _) ha hp
    have hu := (RowHalvingScale.data x).2.2.1
    have hz : 0≤gap α L := (Real.exp_pos _).le
    rw [turn,if_pos h]
    refine ⟨?_,by omega,δ+gap α L+gap α L,by positivity,?_,v⟩
    · apply relaxation b.1
      · rw [bill_append]
        exact Nat.add_le_add_left (signed (X:=X) pr h (env.positive.trans env.narrow)
          env.finite hl (by omega)) _
      · rw [RecursionNode.load_append,turn_load h,Nat.add_mul,Nat.mul_assoc]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (perm_tensor pr _)) _
    · rw [fee_append,add_assoc]
      exact add_le_add he (turn_error h g _ _)
  · have z := le_of_not_gt h
    simpa only [turn,convertPair,if_neg h,List.append_nil,max_eq_left z,min_eq_right z] using ha

theorem induction_tree (plan : Plan (L^5) m d j s v B)
    (mem : ∀ q ∈ sites L m j s v, q ∈ RecursionNode.program L m d) :
    Sound X (joinBank table (L^2)) L m D (peak L m d e) α (sites L m j s v)
      (compile X T L m ⌈α⌉₊ j s v) s v := by
  have hl := env.large
  have good := (RecursionNode.schedule (by omega : 4≤L) env.positive env.narrow env.finite).1
  induction plan with
  | @leaf j s v hv ho hm hw hs =>
    simp only [sites,compile,if_pos hs] at mem ⊢
    exact leaf_ok (X:=X) env pr (mem _ (by simp))
  | @node j s v u p w a b hv ho hm hw hs hu hp hw' hc upper lower iha ihb =>
    have x : RowRecursionPrice.Input L (min m (s*v)) u s v :=
      ⟨by omega,hc.transposeUpper.1,hc.rowCut.2.2.1,hc.rowCut.2.2.2.1,
        hc.transposeUpper.2,hc.rowCut.2.2.2.2,min_le_right _ _⟩
    have hy : RowRecursionPrice.rows L u s = p := (RowRecursionPrice.cut_ok x).2.2.2.2.2.1.trans hp.symm
    have hz : width (min m (s*v)) u v = w := hw'.symm
    simp only [sites,compile,if_neg (not_le.mpr hs),← hu,← hp,← hw',hz] at mem ⊢
    have f := iha (fun q hq => mem q (by simp only [List.mem_append];tauto))
    have g := ihb (fun q hq => mem q (by simp only [List.mem_append];tauto))
    have e := turn_ok env pr hX (s:=u) (w:=v)
      (fun q hq => good _ (mem q (by simp only [List.mem_append];tauto))) f
    have k := turn_ok env pr hX (s:=p) (w:=w)
      (fun q hq => good _ (mem q (by simp only [List.mem_append];tauto))) g
    refine split_ok env pr hX x hw e ?_
    rw [hy,hz]
    exact k

end FourierSchur.RecursiveCompiler.Substitution.Selective

end
end

-- Recursive Compiler Market Header
section

/-! Write the actual output width and widen slot descriptions without changing their indices. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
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
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (natural valid eps padding padding_size padding_run cost)
open SmallCycleControl (registers)
open SchurSlice (W)
open Recursion (weight)
open TMList (Rows)
open SKInput (Slot description)
variable {x : Instance} {M₀ : Instance → Box} {plan : Instance → List ℕ}
open Polynomial (X eval_X)
open Roll (Feeds)
open RowCircuitGenerator (largest largest_fast)

theorem header_output (ht : Printed T)
    (hp : Writes RowCircuitGenerator.cost (query params) (fun q => code (Rows.mk (plan q.1))))
    (h : ∀ x, Feeds T (plan x) 0 (M₀ x)) :
    Writes RowCircuitGenerator.cost (query params) (fun q => unsigned (span M₀ q.1)) := by
  have hx := RowCircuitGenerator.binary (f:=fun x => W x.1)
    (recordSize_fast.comp TMPair.unpair.fst)
  have hu := TMPlaceCore.fast_unsigned.apply (u:=fun q : Instance × ℕ => W q.1.1) hx
  have e : (fun x => (M₀ x).1) = (fun x => largest ((plan x).map fun i => (T i).1)) :=
    funext (fun q => (h q).largest_eq.symm)
  have hy : Writes RowCircuitGenerator.cost (query params) (fun q => code ((M₀ q.1).1)) := by
    change Writes _ _ (fun q : Instance × ℕ => code ((fun x => (M₀ x).1) q.1))
    rw [e]
    exact (largest_fast.comp (TMWord.fast_map_each ht.1)).apply
      (u:=fun q : Instance × ℕ => Rows.mk (plan q.1)) hp
  have hv := (TMPlaceCore.fast_unsigned.comp (nplus fast_id (fast_const (registers 0)))).apply
    (u:=fun q : Instance × ℕ => (M₀ q.1).1) hy
  exact EffectiveLibraryInteger.unsigned_add hu hv

theorem widened {xs : List ℕ} (h : Feeds T xs 0 E) {k : ℕ} (hw : E.1 ≤ k)
    (p : ℕ) (S : ∀ i, List (Slot (T i).1))
    (hS : ∀ i, (S i).map Slot.g = (T i).2) :
    Stream p (widen hw E.2) (RowCircuitGenerator.body (Rows.mk (xs.map fun i => description (S i) p))) := by
  have g (i : ℕ) : Stream p (T i).2 (TMParse.rest (description (S i) p)) := by
    rw [← hS]
    exact Roll.slots _ _
  have a := Roll.first (Roll.wider hw 0 (h.2.2.2 p _ g))
  simpa only [RowCircuitGenerator.body,List.flatMap_map,Function.comp_def] using a

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Public
section

/-! The binary interface for all widths, with constants valid also at exponent zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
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
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (natural valid eps padding padding_size padding_run cost)
open SmallCycleControl (registers)
open SchurSlice (W)
open Recursion (weight)
open TMList (Rows)
open SKInput (Slot description)
variable {x : Instance} {M₀ : Instance → Box} {plan : Instance → List ℕ}
open RowCircuitGenerator (clock factor logSize)
variable {z : ℝ}

theorem release_cost (hp : 0≤z) (hx : valid x) (j U : ℕ)
    (h : ((M₀ x).2.length:ℝ) ≤ weight z x.1 x.2.1 * (clock U x:ℝ)^j) :
    ((release M₀ x).length:ℝ) ≤ weight z x.1 x.2.1 *
      ((2+factor U^j)*logSize x^(j:ℝ)) := by
  have hn := (RowCircuitGenerator.valid_iff x).mp hx
  have hr : 1≤ Recursion.radius x.1 x.2.1 ^ z :=
    Real.one_le_rpow (Recursion.radius_one (by omega) hn.2.1) hp
  have h1 : (x.1:ℝ) ≤ weight z x.1 x.2.1 :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hr
  have h0 : 0 ≤ weight z x.1 x.2.1 := (Nat.cast_nonneg x.1).trans h1
  have hm := h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (RowCircuitGenerator.clock_budget U hx) j) h0)
  rw [mul_pow] at hm
  have hu := h1.trans (le_mul_of_one_le_right h0 (one_le_pow₀ (n:=j) (RowCircuitGenerator.logSize_ge hx)))
  rw [release_length,(RowCircuitGenerator.cap hx).2.2.1,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    Real.rpow_natCast]
  linarith only [hm,hu]

theorem width_result (hp : 0≤z) (hu : Uniform params (span M₀) (release M₀))
    (j U : ℕ) (hj : 0<j)
    (h : ∀ x, valid x → accepts (M₀ x) x.1 (RowCircuitGenerator.width x) (eps x) ∧
      ((M₀ x).2.length:ℝ) ≤ weight z x.1 x.2.1 * (clock U x:ℝ)^j) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ FourierSchur.Uniform.generated (GateBounds.narrow Main.data)
      (fun n v => 2≤n ∧ 1≤v) (weight z) C c := by
  have h0 := RowCircuitGenerator.factor_pos U
  refine ⟨2+factor U^j,j,by positivity,by positivity,spare M₀,release M₀,hu,
    TMAdjoint.uniform_dagger hu,?_⟩
  intro x hx hq
  have h' := (RowCircuitGenerator.valid_iff x).mpr ⟨hx.1,hx.2,hq⟩
  exact ⟨release_cost hp h' j U (h x h').2,release_action h' (h x h').1⟩

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market By Cap Root
section

/-! Close the root and charge every requested occurrence in the complete tree. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Selective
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
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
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
open Branch (unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

variable (env : Context V T table t K e L m d α) (pr : Rate C c e L D)
include env pr

theorem small_root (h : m ≤ (L^5)^4) :
    Result X (joinBank table (L^2)) L m d D (peak L m d e) α (circuit X T L m d ⌈α⌉₊) := by
  let E := Splice.small (job L m m d ⌈α⌉₊ 0)
  have hl := env.large
  have hm := env.positive.trans env.narrow
  obtain ⟨hc,a,f⟩ := Splice.direct_case pr.cheap (by omega) h (clocks env).2.1 d ⌈α⌉₊ 0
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

variable (hX : complete X (tolerance α L/8) ∧ complete X (tolerance ⌈α⌉₊ L/8) ∧ sameChild X d)
include hX

theorem large_root (h : (L^5)^4 < m) :
    Result X (joinBank table (L^2)) L m d D (peak L m d e) α (circuit X T L m d ⌈α⌉₊) := by
  have hl := env.large
  have hb : 16 ≤ L^5 := (by decide : 16 ≤ 4^5).trans (Nat.pow_le_pow_left (by omega : 4≤L) _)
  obtain ⟨a,pl⟩ := Encoding.plan_exists hb env.positive env.narrow le_rfl le_rfl
    (Encoding.logarithmic_depth (by omega) env.narrow env.finite)
  have q := (RecursionNode.schedule (by omega : 4≤L) env.positive env.narrow env.finite).1
  simp only [RecursionNode.program,if_neg (not_le.mpr h)] at q
  have r := Splice.valid_perm (by omega : 2≤L) (q (.perm m d true) (by simp))
  have k : min m (m*d) = m := min_eq_left (Nat.le_mul_of_pos_right m env.positive)
  rw [k] at r
  obtain ⟨p,b,δ,hδ,g,e₁⟩ := induction_tree env pr hX pl (by
    intro j hj
    simp only [RecursionNode.program,if_neg (not_le.mpr h)]
    exact List.mem_append_left _ hj)
  rw [k] at e₁
  obtain ⟨⟨hw,hw'⟩,f⟩ := closing env.printed env.ordered (env.loaded le_rfl) hX.2.1 env.accuracy
    (B:=2) (by norm_num) (area env le_rfl env.narrow) env.clock r 0
    (E:=compile X T L m ⌈α⌉₊ (12*L) m d) e₁ p
  simp only [Result,circuit,RecursionNode.program,if_neg (not_le.mpr h)]
  refine ⟨?_,hw,?_⟩
  · refine relaxation f.1 ?_ ?_
    · rw [bill_append]
      exact Nat.add_le_add_left (root_cost (X:=X) pr env.positive _) _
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
    Result X (joinBank table (L^2)) L m d D (peak L m d e) α (circuit X T L m d ⌈α⌉₊) := by
  rcases le_or_gt m ((L^5)^4) with h|h
  · exact small_root (X:=X) env pr h
  · exact large_root env pr hX h

end FourierSchur.RecursiveCompiler.Substitution.Selective

end
end

-- Recursive Compiler Market Printer
section

/-! A binary uniform generator for the physical public circuit, charging the traversal once. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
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
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (natural valid eps padding padding_size padding_run cost)
open SmallCycleControl (registers)
open SchurSlice (W)
open Recursion (weight)
open TMList (Rows)
open SKInput (Slot description)
variable {x : Instance} {M₀ : Instance → Box} {plan : Instance → List ℕ}
open Polynomial (X eval_X)
open Roll (Feeds)
open RowCircuitGenerator (body body_fast)

theorem release_print (ht : Printed T)
    (hp : Writes RowCircuitGenerator.cost (query params) (fun q => code (Rows.mk (plan q.1))))
    (h : ∀ x, Feeds T (plan x) 0 (M₀ x)) :
    Uniform params (span M₀) (release M₀) := by
  let b := EffectiveLibraryTime.charge params (release M₀)
  have hi (q : Instance × ℕ) : RowCircuitGenerator.cost q ≤ X.eval (b q) := by
    simp only [eval_X,b,RowCircuitGenerator.cost,EffectiveLibraryTime.charge,release_length]
    omega
  have hu := (header_output ht hp h).reindex id X hi
  obtain ⟨y,hy,hs⟩ := RowCircuitGenerator.output_padding
  have hu' := hy.reindex id X hi
  obtain ⟨S,hS,w⟩ := RowCircuitGenerator.describe_list (p:=Prod.snd)
    (jobs:=fun q : Instance × ℕ => plan q.1) (k:=fun i => i) (inv:=fun _ => false)
    ht.2.1 fast_id (fast_const false) (RowCircuitGenerator.public_bits.reindex id X hi)
    (hp.reindex id X hi) (by
      intro q i hh
      apply (Roll.limit (h q.1) hh).trans
      simp only [b,EffectiveLibraryTime.charge,release_length]
      omega)
  let d := fun q : Instance × ℕ => Rows.mk ((plan q.1).map fun j => description (S j) q.2)
  have hb := body_fast.apply (u:=d) w
  apply (uniform_iff _ _).mpr
  refine ⟨_,hu.append (hu'.append hb),?_⟩
  intro q
  have h' : Stream q.2 (release M₀ q.1) (y q ++ RowCircuitGenerator.body (d q)) :=
    (hs q (span M₀ q.1) (pad_fit M₀ q.1)).append
      (widened (h q.1) (source_fit M₀ q.1) q.2 S hS)
  obtain ⟨ts,hg,he⟩ := h'
  exact ⟨ts,hg,congrArg (unsigned (span M₀ q.1) ++ ·) he⟩

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market By Cap Invoke
section

/-! The selected banks give the same error and resource bounds at each step. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Selective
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
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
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
open Branch (unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

open RecursionNode (fourierChildren requestList schedule valid_children)
open Direct.Explicit

theorem supply (env : Context V T table t K e L m d (α+4)) (ha : 0<α)
    (hX : supplied X m d (gap (α+9) L)) :
    complete (insert L m d X) (tolerance (α+4) L/8) ∧
      complete (insert L m d X) (tolerance ⌈α+4⌉₊ L/8) ∧ sameChild (insert L m d X) d := by
  have hl := env.large
  have a : (⌈α+4⌉₊:ℝ) ≤ α+5 := by
    linarith [Nat.ceil_lt_add_one (show (0:ℝ)≤α+4 by linarith)]
  have h {β : ℝ} (hb : β ≤ α+5) : supplied X m d (tolerance β L/8) :=
    fun n hn hm => weaken (hX n hn hm) (strengthen ha (by omega) hb)
  have p := (Permutation.stages env.clock).2.1
  exact ⟨filled (clocks env).2.1 (h (by linarith)),
    filled (Permutation.clock (by norm_num : (0:ℝ)≤2) p) (h a),common L m d X⟩

theorem invoke (env : Context V T table t K e L m d (α+4)) (ha : 0<α)
    (hc : Splice.cheap C c) (h : 10≤c) (hX : supplied X m d (gap (α+9) L)) :
    charge X T table e (5185*multiplier C) (degree e c+2) L m d α := by
  have hl := env.large
  have pr := rate hc h (by omega : 1≤L) e
  obtain ⟨f,hw,g⟩ := root env pr (supply env ha hX)
  have z := (schedule (by omega : 4≤L) env.positive env.narrow env.finite).2
  have b := sum_bound z e c C
  obtain ⟨_,q,w,p⟩ := valid_children hl env.positive env.narrow env.finite
  refine ⟨action hw g (reserve hl env.bounded z _),?_,q,w,p⟩
  apply Permutation.price f
  · rw [volume_eq hl env.positive env.narrow env.finite]
    exact Nat.add_le_add_right b _
  · exact b

end FourierSchur.RecursiveCompiler.Substitution.Selective

end
end

-- Recursive Compiler Market By Cap Device
section

/-! A uniform row printer and square constrained tickets suffice for full recursive substitution. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Selective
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
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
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
open Branch (unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

variable {P g : ℕ}

theorem install {K' : ℕ} (hk : K' ≤ K) (h : ∀ {L m : ℕ}, 100≤L → K≤L^2 → 1≤m → (m:ℝ)≤Real.exp L → InstalledAt V table t L m) (hp : MainPhysical.Digital.row_program V T t K' e)
    (hc : Splice.cheap C c) (hl : 10≤c) :
    Device T table K e (5185*multiplier C) (degree e c+2) := by
  intro L m d α ha hL hd hw hm X hX
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hL
  have env : Context V T table t K e L m d (α+4) :=
    ⟨hp.1,(fun N hN => hp.2.1 N (hk.trans hN)),(by
      intro M hM
      intro D hd
      exact h h₁ (Permutation.stages h₂).1 hd ((Nat.cast_le.mpr hM).trans hm) D hd),h₁,hd,hw,Tree.bounded hm,hm,by linarith,h₂⟩
  exact invoke env ha hc hl hX

end FourierSchur.RecursiveCompiler.Substitution.Selective

end
end

-- Recursive Compiler Market Broad Ports
section

/-! Extract row actions and gate fees independently of the number of unused wires. -/
set_option autoImplicit false
set_option maxRecDepth 5800
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical.Ports.Broad
open Model QueryPhysical InteractionLayerNext
open InteractionLayerNext.Rows
open RowRecursionPrice (Change Input changes deformation tolerance delta)
open RowHalvingScale (Bounded)
open TransformReduction (Machine)
open scoped Classical
variable {V T : Machine} {v : Σ n, Circuit n} {lib : Library}
    {t N₀ N e L M u s w D d B R G : ℕ} {hd : 1 ≤ d}
    {H A ε θ δ : ℝ} {l : List ℕ}

open MainSwap.Wide (Pool Raw)

theorem occurrence (hT : Raw V T t N₀ e) (hn : N₀ ≤ N)
    (h : Input L M u s w) (ha : 0 < A) (hA : (A+1)*L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp N) (hs : ((s+w:ℕ):ℝ) ≤ Real.exp N)
    (hg : G ≤ N^t) (hi : Pool V lib N M (s+w) G δ)
    (c : Change) (hc : c ∈ changes L M u s w) :
    ∃ l, MainSwap.Wide.Trace V lib (MainSwap.Wide.extra V N M (s+w)) N M c.alphabet (s+w) (M*N^e)
        (max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e) (T (key N L M u s w c)) l ∧
      ∀ hd : 1 ≤ c.alphabet, acts (T (key N L M u s w c)) M c.alphabet c.limit hd
        (Real.exp (-Real.pi * deformation L u)) (tolerance A L) := by
  have hl' : (L:ℝ) ≤ N := by
    linarith [mul_nonneg ha.le (Nat.cast_nonneg (α:=ℝ) L)]
  have hl : L ≤ N := by exact_mod_cast hl'
  obtain ⟨hv,hb,hb'⟩ := Rows.valid h hl hm hs c hc
  obtain ⟨⟨l,ht⟩,hact⟩ :=
    hT N hn M c.alphabet c.limit (s+w) (L^2) (delta L u) lib G δ hv hb hb' hg hi
  refine ⟨l,ht,fun hd => ?_⟩
  rw [Nat.cast_pow] at hact
  exact both hact (Real.exp_le_exp.mpr (neg_le_neg hA))

open RowExtension (Paid)

def Entry (lib : Library) (M B : ℕ) (H θ ε : ℝ) (c : Change) (v : Σ n, Circuit n) : Prop :=
  Paid lib v.2 B B H ∧
  ∀ hd : 1 ≤ c.alphabet, Flow v M c.alphabet c.limit hd θ ε c.inverse

theorem audit (ht : Printed T) (hT : Raw V T t N₀ e) (hn : N₀ ≤ N)
    (h : Input L M u s w) (ha : 0 < A) (hA : (A+1)*L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp N) (hs : ((s+w:ℕ):ℝ) ≤ Real.exp N)
    (hg : G ≤ N^t) (hi : Pool V lib N M (s+w) G δ) :
    let B := M*N^e
    let H := max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e
    let z := pack N L M u s w
    let cs := changes L M u s w
    let wires := [0,1,2,3].map (fun i => execute T i z)
    List.Forall₂ (Entry lib M B H (Real.exp (-Real.pi*deformation L u)) (tolerance A L)) cs wires := by
  intro B H z cs wires
  let get := fun c : Change => directed (T (key N L M u s w c)) c.inverse
  have aux (xs : List Change) (hx : ∀ c ∈ xs, c ∈ cs) :
      List.Forall₂ (Entry lib M B H (Real.exp (-Real.pi*deformation L u))
        (tolerance A L)) xs (xs.map get) := by
    induction xs with
    | nil => exact .nil
    | cons c xs ih =>
      obtain ⟨l,tr,act⟩ := occurrence hT hn h ha hA hm hs hg hi c (hx c List.mem_cons_self)
      refine .cons ⟨?_,fun hd => directed_flow (act hd) c.inverse⟩
        (ih (fun x hy => hx x (List.mem_cons_of_mem c hy)))
      obtain ⟨_,_,⟨g,hg,hf,_⟩,hs,hp⟩ := tr
      have hh : Paid lib (T (key N L M u s w c)).2 B B H := ⟨g,hg,l,⟨hs,hp⟩,hf⟩
      dsimp only [get,directed]
      split
      · exact hh.dagger
      · exact hh
  unfold wires z
  rw [execute_eq]
  exact aux cs (fun _ hc => hc)

end FourierSchur.MainPhysical.Ports.Broad

end
end

-- Recursive Compiler Market Broad Action
section

/-! Four physical actions with unrestricted workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Calls.Broad
open Model InteractionLayerNext QueryPhysical
open InteractionLayerNext.Rows (pack execute)
open RowRecursionPrice (Input delta width retained changes deformation tolerance)
open MainPhysical (Ordered)
open MainPhysical.Ports (Flow Entry)
open TransformReduction (Machine)
variable {V T : Machine} {M d u s w L K t e G R N : ℕ} {c : Σ n, Circuit n}
    {A θ ε δ : ℝ} {lib : Library}

open MainSwap.Wide (Pool Raw)

theorem installed (ht : Printed T) (hT : Raw V T t K e) (hn : K ≤ N)
    (x : Input L M u s w) (ha : 0 < A) (hA : (A+1)*L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp N) (hs : ((s+w:ℕ):ℝ) ≤ Real.exp N)
    (hg : G ≤ N^t) (hi : Pool V lib N M (s+w) G δ) :
    let z := pack N L M u s w
    Family x T N (tolerance A L) := by
  have p := MainPhysical.Ports.Broad.audit ht hT hn x ha hA hm hs hg hi
  simp only [List.map_cons,List.map_nil] at p
  unfold changes at p
  rw [RowRecursionPrice.parameter_eq] at p
  obtain ⟨a,b,c,f⟩ := four p
  obtain ⟨h0,h2,h3,_,_⟩ := RowRecursionPrice.dimensions x
  have h1 := (RowRecursionPrice.cut_ok x).2.1
  intro z
  exact ⟨positive a.2 _ h0 (by omega),negative b.2 (2*delta L u) rfl (by omega),
    positive c.2 _ h2 (by omega),negative f.2 _ h3 (by omega)⟩

end FourierSchur.RecursiveCompiler.Calls.Broad

end
end

-- Recursive Compiler Market Broad Four
section

/-! Four row transcripts without a width debit. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger.Broad
open Model QueryPhysical
open RowExtension (Paid)
open InteractionLayerNext (Installed Printed)
open InteractionLayerNext.Rows (pack execute)
open MainPhysical (Ordered)
open TransformReduction (Machine)
open RowRecursionPrice (Input changes)
variable {V T : Machine} {M N G R t K e B L u s w : ℕ} {A H δ : ℝ} {lib : Library}

open MainSwap.Wide (Pool Raw)

def line (lib : Library) (B : ℕ) (H : ℝ) (c : Cell) : Prop :=
  Paid lib c.2 B B H

def four (T : Machine) (lib : Library) (B : ℕ) (H : ℝ) (z : ℕ) :=
  line lib B H (execute T 0 z) ∧ line lib B H (execute T 1 z) ∧
  line lib B H (execute T 2 z) ∧ line lib B H (execute T 3 z)

theorem issue (ht : Printed T) (hT : Raw V T t K e) (hn : K≤N)
    (x : Input L M u s w) (ha : 0<A) (hA : (A+1)*L≤N)
    (hm : (M:ℝ)≤Real.exp N) (hs : ((s+w:ℕ):ℝ)≤Real.exp N)
    (hg : G≤N^t) (hi : Pool V lib N M (s+w) G δ) :
    four T lib (M*N^e) (max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e) (pack N L M u s w) := by
  have p := MainPhysical.Ports.Broad.audit ht hT hn x ha hA hm hs hg hi
  simp only [List.map_cons,List.map_nil] at p
  unfold changes at p
  obtain ⟨a,b,c,f⟩ := Calls.four p
  exact ⟨a.1,b.1,c.1,f.1⟩

end FourierSchur.RecursiveCompiler.Ledger.Broad

end
end

-- Recursive Compiler Market Broad Route
section

/-! Physical routing charges only data wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 7100
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger.Broad
open Model QueryPhysical RowExtensionPrinter
open RowExtension (Paid)
open InteractionLayerNext (chain chain_length)
open InteractionLayerNext.Rows (execute pack)
open RowRecursionPrice (Input width retained delta)
open TransformReduction (Machine)
variable {M r d c v B L u s w N : ℕ} {lib : Library} {H : ℝ} {T : Machine}

open MainSwap.Wide (Pool Raw)

theorem tail_pay (hm : 1≤M) (hs : r+c≤2*M) {a b : Cell}
    (ha : line lib B H a) (hb : line lib B H b) :
    Paid lib (Tail.suffix hm hs a b).2 (AppendRoute.fee M+2*B) (2*B) H := by
  let u := Tail.undo hm hs
  let v := Erase.gate (Stage.pairSize M) (RowHalvingPrint.pairBits M (r+c))
  have p := serial (x:=v) (y:=b) (Paid.gates lib v.2 H) hb
  have q := serial (x:=u) (y:=chain v b) (Paid.gates lib u.2 H) p
  have z := serial (x:=leave (Stage.header M) a) (y:=chain u (chain v b))
    (spectator (x:=a) ha _) q
  rw [zero_add,zero_add,← two_mul] at z
  have f : u.2.length + v.2.length ≤ AppendRoute.fee M := tail_routes hm hs
  exact z.relax (by omega)

theorem last_pair (x : Input L M u s w) (h : four T lib B H (pack N L M u s w)) :
    Paid lib (Tail.printer T (pack N L M u s w)).2 (AppendRoute.fee M+2*B) (2*B) H := by
  rw [Tail.exact_job x T N]
  exact tail_pay _ _ h.2.2.1 h.2.2.2

theorem pass_pay (hm : 1≤M) (hn : r+d≤2*M) (hv : v≤M) {a b : Cell}
    (ha : line lib B H a) (hb : line lib B H b) :
    Paid lib (pass hm hn v a b).2 (AppendRoute.fee M+2*B) (2*B) H := by
  let k := cutter hm d v
  let j := separator hm hn
  have p := serial (x:=leave (Stage.header M) b) (y:=k)
    (spectator (x:=b) hb _) (Paid.gates lib k.2 H)
  have q := serial (x:=j) (y:=chain (leave (Stage.header M) b) k) (Paid.gates lib j.2 H) p
  have z := serial (x:=leave (Stage.pairSize M) a) (y:=chain j (chain (leave (Stage.header M) b) k))
    (spectator (x:=a) ha _) q
  rw [add_zero,zero_add,← two_mul] at z
  have f : j.2.length+k.2.length ≤ AppendRoute.fee M := routes hm hn hv
  exact z.relax (by omega)

theorem first_pair (x : Input L M u s w) (h : four T lib B H (pack N L M u s w)) :
    Paid lib (binaryPass T (pack N L M u s w)).2 (AppendRoute.fee M+2*B) (2*B) H := by
  rw [pack_pass x T N]
  exact pass_pay _ _ (RowRecursionPrice.boundary_ok x).2.2 h.1 h.2.1

end FourierSchur.RecursiveCompiler.Ledger.Broad

end
end

-- Recursive Compiler Market Broad Linear
section

/-! Add the costs of both lower ports once. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7300
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger.Broad
open Model QueryPhysical
open RowExtension (Paid)
open InteractionLayerNext (chain chain_length)
open RowExtensionPrinter.Stage (header)
open Insertion (openFrame openChild pathBody link merge)
open RowRecursionPrice (Input width retained delta)
open InteractionLayerNext.Rows (pack)
open TransformReduction (Machine)
variable {M n r d h c v J K j k L u s w N : ℕ} {lib : Library}
  {H : ℝ} {x E F : Cell} {T : Machine}

open MainSwap.Wide (Pool Raw)

theorem linear (x : Input L M u s w) (p : four T lib J H (pack N L M u s w))
    (E F : Machine) (e : Paid lib (E (pack N L M u s w)).2 j K H)
    (f : Paid lib (F (pack N L M u s w)).2 k n H) :
    let z := pack N L M u s w
    Paid lib (Insertion.program T E F z).2 (3*AppendRoute.fee M+4*J+j+k) (4*J+n+K) H := by
  intro z
  have m : Paid lib (Insertion.work E F z).2 (AppendRoute.fee M+j+k) (n+K) H := by
    unfold z
    rw [Insertion.work_eq x]
    have hs := (RowRecursionPrice.dimensions x).2.2.1.trans_le
      (x.upper.trans (Nat.mul_le_mul_left 2 x.site))
    exact insertion _ (by omega) _ _ (RowRecursionPrice.boundary_ok x).2.2 _ e f
  have q := serial (x:=Insertion.work E F z) (y:=Tail.printer T z) m (last_pair x p)
  have a := serial (x:=binaryPass T z) (y:=chain (Insertion.work E F z) (Tail.printer T z))
    (first_pair x p) q
  rw [show 2*J+(n+K+2*J)=4*J+n+K by omega] at a
  exact a.relax (by omega)

end FourierSchur.RecursiveCompiler.Ledger.Broad

end
end

-- Recursive Compiler Market Broad Roll
section

/-! The two half-row actions for a generated bank of arbitrary width. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 6700
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Broad
open Model QueryPhysical
open InteractionLayerNext (Installed Printed chain chain_length chain_printed)
open InteractionLayerNext.Rows (pack)
open RowRecursionPrice (Input delta width retained tolerance)
open MainPhysical (Ordered)
open TransformReduction (Machine)
open RowCut (Words)
open RowHalvingScale (base)
open PermutationNetwork (job)
open InitLaunch (Domain)
variable {V T U : Machine} {M u s w L K t e G R N : ℕ} {A B η δ : ℝ} {lib : Library}

open MainSwap.Wide (Pool Raw)

theorem physical (ht : Printed T) (hT : Raw V T t K e) (hn : K ≤ N)
    (x : Input L M u s w) (ha : 0 < A) (hA : (A+1)*L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp N) (hs : ((s+w:ℕ):ℝ) ≤ Real.exp N)
    (hg : G ≤ N^t) (hi : Pool V lib N M (s+w) G δ)
    (hm' : (M:ℝ) ≤ Real.exp (B*L)) (hL : 840+5*B+(A+1) ≤ (L:ℝ))
    (ψ : Words (Labels L M u s w)) :
    let hd : 2 ≤ 2*delta L u := (by have := (RowRecursionPrice.cut_ok x).2.1; omega)
    let hc : 2 ≤ 2*delta L u+(s-u) := by omega
    let θ := AppendInsert.parameter L (delta L u)
    let z := pack N L M u s w
    let ε := 3*tolerance A L*‖ψ‖
    Printed (binaryPass T) ∧ Printed (Tail.printer T) ∧
    Maps (binaryPass T z) (entry hd 1 ψ) (narrow hd 1 θ (width M u w) ψ) ε ∧
    Maps (Tail.printer T z) (Tail.child hc 1 θ (width M u w) ψ) (Tail.enlarged hc 1 ψ) ε := by
  obtain ⟨p,q,r,f⟩ := Calls.Broad.installed ht hT hn x ha hA hm hs hg hi
  have he : 0 ≤ tolerance A L := (Real.exp_pos _).le
  obtain ⟨c₁,a₁⟩ := two_calls x T N hm' hL he ⟨p,q⟩ ψ
  obtain ⟨c₂,a₂⟩ := Tail.two_calls x T N hm' hL he ⟨r,f⟩ ψ
  have e' : 2*tolerance A L + Real.exp (-(A+1)*L) = 3*tolerance A L := by
    unfold tolerance
    ring
  rw [e'] at a₁ a₂
  exact ⟨binaryPass_printed ht,Tail.printed ht,a₁,a₂⟩

theorem roll_action (ht : Printed T) (hT : Raw V T t K e) (hn : K ≤ L^2)
    (x : RowHalvingScale.Input L M u w) (ha : 0 < A) (hA : (A+1)*L ≤ (L^2:ℕ))
    (hm : (M:ℝ) ≤ Real.exp (L^2:ℕ)) (hs : ((base L u+w:ℕ):ℝ) ≤ Real.exp (L^2:ℕ))
    (hg : G ≤ (L^2)^t) (hi : Pool V lib (L^2) M (base L u+w) G δ)
    (hm' : ((u*w:ℕ):ℝ) ≤ Real.exp (B*L)) (hL : 840+5*B+(A+1) ≤ (L:ℝ))
    (a i : ℕ) (y : Domain M (retained L u+2*delta L u) w) :
    let hd : 2 ≤ 2*delta L u := (by have := (RowHalvingScale.data x).2.2.2.2.2.1; omega)
    let hc : 2 ≤ 2*delta L u+(base L u-u) := by omega
    let θ := AppendInsert.parameter L (delta L u)
    let ψ := weak (retained L u) (2*delta L u) (base L u-u) y
    let z := job L M u w a i
    Maps (U z) (Tail.child hc 1 θ (width M u w) ψ) (narrow hd 1 θ (width M u w) ψ) η →
    Maps (roll T U z)
      (RowHalvingPrint.state
        (show 2 ≤ retained L u+(2*delta L u+(base L u-u)) by omega) (by omega) 1 y)
      (permuted (show 2 ≤ retained L u+2*delta L u by omega) y) (6*tolerance A L + η) := by
  obtain ⟨p,q,r,f⟩ := Calls.Broad.installed ht hT hn (RowHalvingScale.extension x) ha hA hm hs hg hi
  have he : 0 ≤ tolerance A L := (Real.exp_pos _).le
  have h₁ := Tail.from_loop x T hm' hL he ⟨r,f⟩ a i y
  have h₂ := (recover_permutation x T hm' hL he ⟨p,q⟩ a i y).2
  intro hd hc θ ψ z h
  exact (h₁.seq (h.seq h₂)).weaken (by simp only [tolerance,neg_mul]; exact le_of_eq (by ring))

end FourierSchur.RecursiveCompiler.Broad

end
end

-- Recursive Compiler Market Broad Execute
section

/-! Apply the two child encoders to the same middle packet. -/
set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 7100
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Broad
open Model QueryPhysical
open InteractionLayerNext (Installed Printed PortAction)
open RowRecursionPrice (delta width retained tolerance)
open MainPhysical (Ordered)
open TransformReduction (Machine)
open RowHalvingScale (base)
open PermutationNetwork (job)
open InitLaunch (Domain)
open RowRecursionBoundary (Live)
open AppendInsert (preGood postGood parameter)
open Tail (Body)
variable {V T E F : Machine} {M u s w L K t e G R N r d h v : ℕ} {A B η δ ζ θ ε : ℝ}
  {lib : Library}

open MainSwap.Wide (Pool Raw)

theorem execute (ht : Printed T) (hT : Raw V T t K e) (hn : K ≤ L^2)
    (x : RowHalvingScale.Input L M u w) (ha : 0 < A) (hA : (A+1)*L ≤ (L^2:ℕ))
    (hm : (M:ℝ) ≤ Real.exp (L^2:ℕ)) (hs : ((base L u+w:ℕ):ℝ) ≤ Real.exp (L^2:ℕ))
    (hg : G ≤ (L^2)^t) (hi : Pool V lib (L^2) M (base L u+w) G δ)
    (hm' : ((u*w:ℕ):ℝ) ≤ Real.exp (B*L)) (hL : 840+5*B+(A+1) ≤ (L:ℝ))
    (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (a i : ℕ) (y : Domain M (retained L u+2*delta L u) w) :
    let hd : 2 ≤ 2*delta L u := (by have := (RowHalvingScale.data x).2.2.2.2.2.1; omega)
    let hc : 2 ≤ 2*delta L u+(base L u-u) := by omega
    let z := job L M u w a i
    Enc (E z) (RowRecursionChild.cap M (2*delta L u+(base L u-u)) (width M u w))
      (2*delta L u+(base L u-u)) (width M u w) (by omega) η →
    Enc (F z) (RowRecursionPrice.boundary L M u w) (2*delta L u) (width M u w) (by omega) ζ →
    Maps (inverseEnd T E F z)
      (RowHalvingPrint.state
        (show 2 ≤ retained L u+(2*delta L u+(base L u-u)) by omega) (by omega) 1 y)
      (permuted (show 2 ≤ retained L u+2*delta L u by omega) y) (6*tolerance A L + (η+ζ)) := by
  intro hd hc z hE hF
  let θ := AppendInsert.parameter L (delta L u)
  let ψ := weak (retained L u) (2*delta L u) (base L u-u) y
  refine RecursiveCompiler.Broad.roll_action (U:=middle E F) ht hT hn x ha hA hm hs hg hi hm' hL a i y ?_
  let g := RowHalvingScale.extension x
  have s' := (RowRecursionPrice.dimensions g).2.2.1.trans_le
    (g.upper.trans (Nat.mul_le_mul_left 2 g.site))
  have hm₁ := (RowRecursionPrice.scale g).2.2.2
  have hw := (RowRecursionPrice.width_ok g).1
  have l : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L from le_trans (by decide) g.scale)
  have ht' := AppendInsert.parameter_gt l (RowRecursionPrice.cut_ok g).2.1
  obtain ⟨_,_,h₂,_⟩ := Calls.Broad.installed ht hT hn g ha hA hm hs hg hi
  have hp : ‖Tail.child hc 1 θ (width M u w) ψ‖ ≤ 1 :=
    preserved (ε:=tolerance A L) (p:=InteractionLayerNext.Rows.execute T 2 (request z)) hd hc s' ht' (Real.exp_pos _).le y hm₁
      (by unfold z; rw [request_eq]; exact h₂)
  rw [middle_eq x E F a i]
  exact useful hd hc ht' y (add_nonneg hη hζ) hp
    (port hm₁ s' hd hc (le_min hm₁ (Nat.mul_pos (by omega) hw)) (Nat.mul_pos (by omega) hw)
      hη hζ hE hF)

end FourierSchur.RecursiveCompiler.Direct.Broad

end
end

-- Recursive Compiler Market Broad Full
section

/-! Combine the actions of the four interfaces and the middle stage. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Insertion.Broad
open Model QueryPhysical
open InteractionLayerNext (Installed Printed chain)
open InteractionLayerNext.Rows (pack execute)
open RowRecursionPrice (Input delta width retained tolerance)
open MainPhysical (Ordered)
open TransformReduction (Machine)
open RowCut (Words)
open Tail (Body)
open Direct (Enc)
open RowRecursionChild (cap)
variable {V T : Machine} {M u s w L K t e G R N : ℕ} {A B η δ ζ : ℝ}
  {lib : Library} {E F : Body}

open MainSwap.Wide (Pool Raw)

theorem full_action (ht : Printed T) (hT : Raw V T t K e) (hn : K ≤ N)
    (x : Input L M u s w) (ha : 0 < A) (hA : (A+1)*L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp N) (hs : ((s+w:ℕ):ℝ) ≤ Real.exp N)
    (hg : G ≤ N^t) (hi : Pool V lib N M (s+w) G δ)
    (hm' : (M:ℝ) ≤ Real.exp (B*L)) (hL : 840+5*B+(A+1) ≤ (L:ℝ))
    (hη : 0≤η) (hζ : 0≤ζ)
    (ψ : Words (RecursiveCompiler.Labels L M u s w)) :
    let r := retained L u
    let d := 2*delta L u
    let h := s-u
    let v := width M u w
    let hd : 2≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega)
    let hc : 2≤d+h := by omega
    let hM := (RowRecursionPrice.scale x).2.2.2
    let hv : 1≤v := (RowRecursionPrice.width_ok x).1
    let z := pack N L M u s w
    let b := link hM r d h v (le_min hM (Nat.mul_pos (by omega) hv))
      (Nat.mul_pos (by omega) hv) E F
    let p := joinBody T z b
    let ε := (6*tolerance A L+ζ+η)*‖ψ‖
    Enc E (RowRecursionChild.cap M (d+h) v) (d+h) v (by omega) η →
    Enc F (d*v) d v (by omega) ζ →
      Maps p (entry hd 1 ψ) (Tail.enlarged hc 1 ψ) ε ∧
      Maps (undo p) (Tail.enlarged hc 1 ψ) (entry hd 1 ψ) ε := by
  intro r d h v hd hc hM hv z b p ε hE hF
  obtain ⟨_,_,first,last⟩ := RecursiveCompiler.Broad.physical ht hT hn x ha hA hm hs hg hi hm' hL ψ
  obtain ⟨_,_,h₂,_⟩ := Calls.Broad.installed ht hT hn x ha hA hm hs hg hi
  have s' : r+(d+h) ≤ 2*M := (RowRecursionPrice.dimensions x).2.2.1.trans_le
    (x.upper.trans (Nat.mul_le_mul_left 2 x.site))
  have l : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L from le_trans (by decide) x.scale)
  have ht' := AppendInsert.parameter_gt l (RowRecursionPrice.cut_ok x).2.1
  have middle := apply_link hM s' hd hc (le_min hM (Nat.mul_pos (by omega) hv))
    (Nat.mul_pos (by omega) hv) hη hζ ht' hE hF (η:=tolerance A L) (Real.exp_pos _).le
    (p:=execute T 2 z) h₂ ψ
  have out : Maps p (entry hd 1 ψ) (Tail.enlarged hc 1 ψ) ε :=
    (first.seq (middle.seq last)).weaken (by unfold ε; exact le_of_eq (by ring))
  exact ⟨out,out.reverse⟩

end FourierSchur.RecursiveCompiler.Insertion.Broad

end
end
