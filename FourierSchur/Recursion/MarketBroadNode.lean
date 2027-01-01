import FourierSchur.Recursion.MarketBroadReal

-- Recursive Compiler Market Broad Node
section

/-! Full-space swap implementation of the node step of recursive substitution. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open MainSwap.Wide (Pool Raw)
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

open RowRecursionPrint.Stage (allowance)
open RowExtension (Paid)
open Ledger (serial spectator)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}
open InteractionLayerNext (Installed)
open RowExtension.Integrated (fields_fast)
open RowRecursionChild (cap)
open Direct (guard_pos)
open Branch (branch branch_print Valid encode up_pos prepare prepare_charge ordinaryCost)
open Splice (gap peak)
open MainPhysical (joinBank)
variable {table : ℕ → ℕ → ℕ → Library}

open Branch (unitCost base ordinary_bound)
variable (env : Context V T table t K e L m d α)
include env

theorem internal (hX : complete X (tolerance α L/8)) (x : Input L M u s w) (h : M≤m) (hδ : 0≤δ) (hη : 0≤η) :
    let v := width M u w
    let p := RowRecursionPrice.rows L u s
    let hu : 1≤u := (by obtain ⟨a,b,_⟩ := RowRecursionPrice.scale x;omega)
    let hp : 1≤p := (by have g := (RowRecursionPrice.dimensions x).2.1; have := x.extend; unfold p;omega)
    Enc E (RowRecursionChild.cap M u w) u w hu δ →
    Enc F (RowRecursionChild.cap M p v) p v hp η →
    Enc (fork X T M u w (pack (L^2) L M u s w) E F) M s w (by have := x.extend;omega)
      (δ+(6*tolerance α L+tolerance α L+η)) := by
  obtain ⟨a,b,r,c⟩ := clocks env
  obtain ⟨G,θ,g,v⟩ := bank env x h
  have y : (M:ℝ)≤Real.exp (2*L) := (Nat.cast_le.mpr h).trans
    (env.bounded.trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) L])))
  exact node env.printed env.ordered a x hX env.accuracy b ((Nat.cast_le.mpr h).trans c)
    (dimension env x h) g v y r hδ hη

theorem payment (X : Family) (x : Input L M u s w) (h : M≤m) (hw : w≤d)
    (he : Paid (joinBank table (L^2)) E.2 J X₀ (peak L m d e))
    (hf : Paid (joinBank table (L^2)) F.2 j Y (peak L m d e)) :
    let z := pack (L^2) L M u s w
    Strict.UniformStop.bothWays (joinBank table (L^2)) (fork X T M u w z E F)
      (J+j+Branch.base*(M*unitCost e L)+calls X L M u w)
      (X₀+Y+4*(M*unitCost e L)) (peak L m d e) := by
  intro z
  have g := Paid.gates (joinBank table (L^2)) (X (2*delta L u*width M u w) (width M u w)).2 (peak L m d e)
  have b := fork_charge (X:=X) (E:=E) (F:=F) x ((Nat.cast_le.mpr h).trans (clocks env).2.2.2)
    (ledger env x h hw) he hf g
  have f := ordinary_bound env.large (h.trans env.finite) e
  have a := Permutation.power (M:=M) (a:=e) (e:=e)
    (show 1≤L^2 from Nat.pow_pos (by have := env.large;omega)) (by omega)
  unfold Permutation.scale at a
  rw [← pow_mul L 2 (e+8)] at a
  unfold z
  apply Permutation.price b.1
  · unfold calls unitCost
    omega
  · unfold unitCost
    omega

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end

-- Recursive Compiler Market Broad Costs
section

/-! Full-space swap implementation of the costs step of recursive substitution. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open MainSwap.Wide (Pool Raw)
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
include pr
include env

theorem leaf_ok (hq : Site.leaf s w ∈ RecursionNode.program L m d) :
    Sound X (joinBank table (L^2)) L m D (peak L m d e) α [.leaf s w]
      (Splice.leaf (job L (min m (s*w)) s w ⌈α⌉₊ 0)) s w := by
  have hu : usable L m d := (usable_iff ..).mpr
    ⟨env.large,env.positive,env.narrow,env.finite⟩
  have hl := env.large
  have v := (RecursionNode.schedule (by omega : 4≤L) env.positive env.narrow env.finite).1 _ hq
  have a := (RecursionNode.geometry _ v).2.2.2.2
  obtain ⟨hd,he,hf⟩ := Splice.leaf_case pr.cheap pr.exponent hu env.bounded
    (clocks env).2.1 hq ⌈α⌉₊ 0
  refine ⟨?_,by omega,tolerance α L,(Real.exp_pos _).le,?_,he⟩
  · apply relaxation (Paid.gates _ _ _)
    · refine hf.trans ?_
      rw [bill,load_one,Site.cap,mul_comm (Splice.baseFee C),Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ pr.leaf).trans (Nat.le_add_right _ _)
    · omega
  · have g : 0≤gap α L := (Real.exp_pos _).le
    exact (Branch.local_error α L).trans ((by linarith : gap α L ≤ 8*gap α L).trans
      (allowance_one a _ _))

theorem split_paid (hc : sameChild X d) (x : RowRecursionPrice.Input L (min m (s*w)) u s w) (hw : w≤d)
    (a : Issued X (joinBank table (L^2)) L m D (peak L m d e) xs E)
    (b : Issued X (joinBank table (L^2)) L m D (peak L m d e) ys F) :
    Issued X (joinBank table (L^2)) L m D (peak L m d e)
      (xs++[.extend u s w]++ys) (split X T L m s w u E F) := by
  have g := payment env X (E:=E) (F:=F) x (min_le_left ..) hw a b
  have h := row_bill pr (min m (s*w))
  refine relaxation g.1 ?_ ?_
  · rw [bill_append,bill_append]
    have f : bill X L m D [.extend u s w] =
        min m (s*w)*D + calls X L (min m (s*w)) u w := by
      rw [bill,row_load,debit_row hc L m u s w hw]
    rw [f]
    omega
  · rw [RecursionNode.load_append,RecursionNode.load_append,row_load,Nat.add_mul,Nat.add_mul]
    omega

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end

-- Recursive Compiler Market Broad Induct
section

/-! Full-space swap implementation of the induct step of recursive substitution. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open MainSwap.Wide (Pool Raw)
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

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end

-- Recursive Compiler Market Broad Root
section

/-! Full-space swap implementation of the root step of recursive substitution. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open MainSwap.Wide (Pool Raw)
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

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end

-- Recursive Compiler Market Broad Invoke
section

/-! Full-space swap implementation of the invoke step of recursive substitution. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open MainSwap.Wide (Pool Raw)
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

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end

-- Recursive Compiler Market Broad Device
section

/-! Full-space swap implementation of the device step of recursive substitution. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open MainSwap.Wide (Pool Raw)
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

theorem install {K' : ℕ} (hk : K' ≤ K) (h : ∀ {L m : ℕ}, 100≤L → K≤L^2 → 1≤m → (m:ℝ)≤Real.exp L → InstalledAt V table t L m) (hp : Printed T ∧ Raw V T t K' e)
    (hc : Splice.cheap C c) (hl : 10≤c) :
    Device T table K e (5185*multiplier C) (degree e c+2) := by
  intro L m d α ha hL hd hw hm X hX
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hL
  have env : Context V T table t K e L m d (α+4) :=
    ⟨hp.1,(fun N hN => hp.2 N (hk.trans hN)),(by
      intro M hM
      intro D hd
      exact h h₁ (Permutation.stages h₂).1 hd ((Nat.cast_le.mpr hM).trans hm) D hd),h₁,hd,hw,Tree.bounded hm,hm,by linarith,h₂⟩
  exact invoke env ha hc hl hX

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end
