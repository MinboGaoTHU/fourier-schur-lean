import FourierSchur.ExteriorPowers.ExteriorFlowOrbitCharge
import FourierSchur.MatrixMultiplication.Tables
import FourierSchur.Workspace.Rate

-- Main Bundle Count One
section

/-! # One plane requires no sorter

There are only two labels. The extra factor of two for a coherent
superposition is absorbed by the guard bit in the binary clock.
-/
set_option autoImplicit false
set_option maxHeartbeats 246000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainCount.Binary

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open SmallUniform (mdDriver nplus nprod)
open LinearOccupationSort (bits)
open LinearOccupationParallel (Labels valid)
open GridFlagAux (branch turn)
open ExactThree (ket zeroBits)
open ElementarySize (IsPolynomial)
open Control (flat place)
open scoped Classical LinearOccupationSort

abbrev tray (z : ℕ) := 1 * mdDriver.aux (precision z)
abbrev bin (z : ℕ) := 1 * mdDriver.spare (precision z)
abbrev singleScratch (z : ℕ) := tray z + bin z
abbrev singleWidth (z : ℕ) := 1 * planeWidth (precision z) + singleScratch z + 1 * bits 1

def single (z : ℕ) : Circuit (singleWidth z) :=
  place (CountAssembly.layout (1*planeWidth (precision z)) (1*bits 1) (flat (tray z) (bin z)))
    (mdDriver.draw (by decide : 0<1) (two_precision z)) ++
  place (CountAssembly.layout (1*planeWidth (precision z)) (1*bits 1) (turn (flat (tray z) (bin z))))
    (mdDriver.dump (by decide : 0<1) (two_precision z))

theorem single_fit (z : ℕ) : bits 1 ≤ precision z + 1 := by
  rw [show bits 1 = 1 from by decide]
  omega

theorem tray_fast : Fast tray :=
  nprod (fast_const 1) (mdDriver.aux_fast precision_small)

theorem bin_fast : Fast bin :=
  nprod (fast_const 1) (mdDriver.spare_fast precision_small)

theorem single_fast : Fast singleWidth :=
  nplus (nplus (nprod (fast_const 1) (planeWidth_fast precision_small.binary))
    (nplus tray_fast bin_fast)) (fast_const (1 * bits 1))

theorem single_generated : Uniform parameters singleWidth single := by
  have h₁ : Fast (fun _ : ℕ => (1:ℕ)) := fast_const 1
  have hp := nprod h₁ (planeWidth_fast precision_small.binary)
  have hb : Fast (fun _ : ℕ => 1 * bits 1) := fast_const _
  have hw := nplus tray_fast bin_fast
  have hg := mdDriver.draw_print h₁ precision_small (fun _ => by decide) two_precision single_fit
  have hd := mdDriver.dump_print h₁ precision_small (fun _ => by decide) two_precision single_fit
  have hl := Dock.second_print (f:=fun z => 1*planeWidth (precision z)) (g:=fun _ => 1*bits 1)
    (h:=tray) (k:=bin) (u:=singleScratch) (a:=fun _ => 0)
    (C:=fun z => mdDriver.draw (by decide : 0<1) (two_precision z))
    (s:=fun z => flat (tray z) (bin z))
    hp hb tray_fast bin_fast (fast_const 0) hw (fun _ _ => rfl) (fun _ => rfl) hg
  have hr := Dock.second_print (f:=fun z => 1*planeWidth (precision z)) (g:=fun _ => 1*bits 1)
    (h:=bin) (k:=tray) (u:=singleScratch) (a:=tray)
    (C:=fun z => mdDriver.dump (by decide : 0<1) (two_precision z))
    (s:=fun z => turn (flat (tray z) (bin z)))
    hp hb bin_fast tray_fast tray_fast hw (fun z i => by
      change tray z + i.val = i.val + tray z
      exact Nat.add_comm _ _) (fun _ => Nat.add_comm _ _) hd
  exact TMAdjoint.uniform_append hl hr

theorem single_allowance (z : ℕ) :
    OccupationPreparation.Fits (precision z) (2^bits 1) ∧
      40*OccupationPreparation.step (precision z)^2*(2:ℝ)^bits 1 ≤ 1/2 ∧
      totalErr 1 (precision z) ≤ 1 ∧
      2 * LinearOccupationParallel.error 1 (precision z) + totalErr 1 (precision z) ≤
        (denominator z:ℝ)⁻¹ := by
  obtain ⟨hL,hm,hκ,_⟩ := precision_ok z
  have hl : ((1:ℕ):ℝ) ≤ (modes z:ℝ) := Nat.cast_le.mpr ((by decide : 1≤2).trans (two_modes z))
  have he := CountRates.exponential (by decide : 0<1) hL (hl.trans hm) hκ
  have hh := he.trans (Real.exp_le_one_iff.mpr (by linarith only [hL]))
  obtain ⟨h₁,h₂⟩ := CountBudget.small_binary (two_precision z) hh
  have hp : LinearOccupationParallel.error 1 (precision z) ≤
      CountBudget.budget (precision z) (2^bits 1)/2 := CountRates.prepare 1 _
  have hd := erase_rate (two_precision z) 1
  refine ⟨h₁,h₂,by linarith only [hd,hh],le_trans ?_ (margin z)⟩
  linarith only [hp,hd,he,Real.exp_pos (-1*(clock z:ℝ))]

attribute [local irreducible] mdDriver precision denominator
set_option maxHeartbeats 78000 in
theorem single_prepare_for (D : MainCount.Driver) (κ : ℕ) (hk : 2 ≤ κ)
    (hf : OccupationPreparation.Fits κ (2^bits 1)) (S : Finset (Labels 1)) (hv : ∀ x ∈ S, valid x) (α : Labels 1 → ℂ) :
    ‖run (D.draw (by decide : 0<1) hk)
        (∑ x ∈ S, α x • branch (MainCount.label x)
          (ket (zeroBits (1*planeWidth κ+1*D.aux κ)))) -
      ∑ x ∈ S, α x • branch (MainCount.label x)
          (clean (1*planeWidth κ) (1*D.aux κ) (MainCount.output κ x))‖ ≤
      2 * LinearOccupationParallel.error 1 κ * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by
  have hd : 0 ≤ LinearOccupationParallel.error 1 κ :=
    Finset.sum_nonneg fun _ _ => LinearOccupationOracle.accuracy_nonneg _ _
  refine two_error (δ:=LinearOccupationParallel.error 1 κ) S (D.draw (by decide : 0<1) hk) (fun x => branch (MainCount.label x)
      (ket (zeroBits (1*planeWidth κ+1*D.aux κ))))
    (fun x => branch (MainCount.label x) (clean (1*planeWidth κ) (1*D.aux κ)
      (MainCount.output κ x))) hd ?_ α
  intro x hx
  have h := D.draw_run (by decide : 0<1) hk hf x (hv x hx)
  simpa only [one_sorted x] using! h

set_option maxHeartbeats 44000 in
theorem single_prepare (z : ℕ) (S : Finset (Labels 1)) (hv : ∀ x ∈ S, valid x) (α : Labels 1 → ℂ) :
    ‖run (mdDriver.draw (by decide : 0<1) (two_precision z))
        (∑ x ∈ S, α x • branch (MainCount.label x)
          (ket (zeroBits (1*planeWidth (precision z)+1*mdDriver.aux (precision z))))) -
      ∑ x ∈ S, α x • branch (MainCount.label x)
          (clean (1*planeWidth (precision z)) (1*mdDriver.aux (precision z)) (MainCount.output (precision z) x))‖ ≤
      2 * LinearOccupationParallel.error 1 (precision z) * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by
  exact single_prepare_for mdDriver (precision z) (two_precision z) (single_allowance z).1 S hv α

def singleWith (D : MainCount.Driver) (z : ℕ) : Circuit (1 * planeWidth (precision z) + (1*D.aux (precision z) + 1*D.spare (precision z)) + 1 * bits 1) :=
  place (CountAssembly.layout (1*planeWidth (precision z)) (1*bits 1) (flat (1*D.aux (precision z)) (1*D.spare (precision z))))
    (D.draw (by decide : 0<1) (two_precision z)) ++
  place (CountAssembly.layout (1*planeWidth (precision z)) (1*bits 1) (turn (flat (1*D.aux (precision z)) (1*D.spare (precision z)))))
    (D.dump (by decide : 0<1) (two_precision z))

theorem single_coherent_for (D : MainCount.Driver) (z : ℕ)
    (C : Circuit (1 * planeWidth (precision z) + (1*D.aux (precision z) + 1*D.spare (precision z)) + 1 * bits 1))
    (hc : singleWith D z = C) (S : Finset (Labels 1)) (hv : ∀ x ∈ S, valid x) (α : Labels 1 → ℂ) :
    ‖run C
      (∑ x ∈ S, α x • branch (MainCount.label x)
        (ket (zeroBits (1*planeWidth (precision z)+(1*D.aux (precision z) + 1*D.spare (precision z)))))) -
      branch (zeroBits (1*bits 1))
        (clean (1*planeWidth (precision z)) ((1*D.aux (precision z) + 1*D.spare (precision z))) (sampled (precision z) S α))‖ ≤
      (denominator z:ℝ)⁻¹ * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by
  subst C
  obtain ⟨fit,h₀,hs,ht⟩ := single_allowance z
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _))
  exact MainCount.compose (n:=1*planeWidth (precision z)) (b:=1*bits 1)
    (t:=1*D.aux (precision z)) (r:=1*D.spare (precision z)) S MainCount.label (MainCount.output (precision z))
    (D.draw (by decide : 0<1) (two_precision z))
    (D.dump (by decide : 0<1) (two_precision z))
    (2 * LinearOccupationParallel.error 1 (precision z)) (totalErr 1 (precision z))
    (single_prepare_for D _ (two_precision z) fit S hv) (D.dump_run (by decide : 0<1) (two_precision z) fit h₀ hs S) α

set_option maxHeartbeats 20000 in
theorem single_ident (z : ℕ) : singleWith mdDriver z = single z := by
  unfold single singleWith tray bin
  rfl

set_option maxHeartbeats 22000 in
theorem single_coherent (z : ℕ) (S : Finset (Labels 1)) (hv : ∀ x ∈ S, valid x) (α : Labels 1 → ℂ) :
    ‖@run (1 * planeWidth (precision z) + (1*mdDriver.aux (precision z) + 1*mdDriver.spare (precision z)) + 1 * bits 1) (single z)
      (∑ x ∈ S, α x • branch (MainCount.label x)
        (ket (zeroBits (1*planeWidth (precision z)+(1*mdDriver.aux (precision z)+1*mdDriver.spare (precision z)))))) -
      branch (zeroBits (1*bits 1))
        (clean (1*planeWidth (precision z)) (1*mdDriver.aux (precision z)+1*mdDriver.spare (precision z)) (sampled (precision z) S α))‖ ≤
      (denominator z:ℝ)⁻¹ * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by
  exact single_coherent_for mdDriver z (single z) (single_ident z) S hv α

def oneFee (k : ℕ) :=
  4*k + 2*mdDriver.fee k + 1 + 2*((k+2)*8*mdDriver.fee k+2+(mdDriver.fee k+2))

theorem oneFee_poly : IsPolynomial oneFee := by
  have hi := ElementarySize.index
  have hc := ElementarySize.const
  have hf := mdDriver.poly
  exact ((((hc 4).mul hi).add ((hc 2).mul hf)).add (hc 1)).add
    ((hc 2).mul (((((hi.add (hc 2)).mul (hc 8)).mul hf).add (hc 2)).add (hf.add (hc 2))))

theorem single_cost (z : ℕ) :
    singleWidth z + (single z).length + (dagger (single z)).length ≤ oneFee (precision z) := by
  obtain ⟨ha,hb,_⟩ := mdDriver.bound _ _ (two_precision z) (single_fit z)
  have hd := mdDriver.draw_bound (by decide : 0<1) (two_precision z) (single_fit z)
  have he := mdDriver.dump_bound (by decide : 0<1) (two_precision z) (single_fit z)
  rw [dagger_cost,single,List.length_append,Control.place_length,Control.place_length]
  unfold singleWidth singleScratch tray bin planeWidth oneFee
  have hh : bits 1 = 1 := by decide
  omega

end FourierSchur.MainCount.Binary

end
end

-- Main Bundle Count Full
section

/-! # All mode counts on one binary tape

Input z = pair m (q-1) requests m planes at error 1/q. The zero case
prints no gates. One mode needs no sorting. All other sizes use the
reversible sorter and its inverse.
-/
set_option autoImplicit false
set_option maxHeartbeats 241000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.MainCount.Binary

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_eq nat_le)
open SmallEraseTM (parameters)
open LinearOccupationSort (bits)
open LinearOccupationParallel (Labels valid)
open GridFlagAux (branch)
open ExactThree (ket zeroBits)
open ElementarySize (IsPolynomial)
open Control (place)
open Select (Program Generated)
open scoped Classical LinearOccupationSort

def large (z : ℕ) : Program := ⟨total z,circuit z⟩
def singleProgram (z : ℕ) : Program := ⟨singleWidth z,single z⟩
def zeroMode (z : ℕ) : Bool := decide (z.unpair.1 = 0)
def oneMode (z : ℕ) : Bool := decide (z.unpair.1 = 1)
def dispatch := Select.choose zeroMode (fun _ => ⟨0,[]⟩)
  (Select.choose oneMode singleProgram (fun z => large (adjust z)))

theorem zeroMode_fast : Fast zeroMode := nat_eq.comp (TMPair.unpair.fst.pair (fast_const 0))
theorem oneMode_fast : Fast oneMode := nat_eq.comp (TMPair.unpair.fst.pair (fast_const 1))

theorem dispatch_fast : Fast (fun i => (dispatch i).1) :=
  Select.width_fast (A:=fun _ => ⟨0,[]⟩)
    (B:=Select.choose oneMode singleProgram (fun z => large (adjust z))) zeroMode_fast (fast_const 0)
      (Select.width_fast (A:=singleProgram) (B:=fun z => large (adjust z)) oneMode_fast single_fast
        (width_fast.comp adjust_fast))

theorem dispatch_forward : Generated dispatch := by
  have h₁ : Generated singleProgram := single_generated
  have h₂ : Generated large := generated.1
  exact Select.generated zeroMode_fast Select.empty
    (Select.generated oneMode_fast h₁ (h₂.reindex adjust_fast))

theorem dispatch_inverse : Uniform parameters (fun z => (dispatch z).1)
    (fun z => dagger (dispatch z).2) := dispatch_forward.reverse

abbrev ports (m k t : ℕ) := m * planeWidth k + t + m * bits m

def start {m : ℕ} (k t : ℕ) (S : Finset (Labels m)) (α : Labels m → ℂ) : Space (ports m k t) :=
  ∑ x ∈ S, α x • branch (MainCount.label x) (ket (zeroBits (m*planeWidth k+t)))

def finish {m : ℕ} (k t : ℕ) (S : Finset (Labels m)) (α : Labels m → ℂ) : Space (ports m k t) :=
  branch (zeroBits (m*bits m)) (clean (m*planeWidth k) t (sampled k S α))

def Converts (m q k : ℕ) (T : Program) : Prop :=
  ∃ t, ∃ C : Circuit (ports m k t), T = ⟨ports m k t,C⟩ ∧
    ∀ S : Finset (Labels m), (∀ x ∈ S, valid x) → ∀ α : Labels m → ℂ,
      ‖run C (start k t S α) - finish k t S α‖ ≤
        (q:ℝ)⁻¹ * Real.sqrt (∑ x ∈ S, ‖α x‖^2)

theorem empty_output (k : ℕ) (x : Labels 0) :
    MainCount.output k x = ket (zeroBits (0 * planeWidth k)) := by
  apply PiLp.ext
  intro i
  obtain ⟨u,rfl⟩ := (Route.payload 0 (planeWidth k)).surjective i
  let w := SchurCode.pack (fun j => BitCircuit.code (u j))
  have e : w = zeroBits (0 * planeWidth k) := by
    funext j
    have : j.val < 0 * planeWidth k := j.isLt
    omega
  change MainCount.output k x w = ket (zeroBits (0 * planeWidth k)) w
  unfold w at *
  rw [MainCount.output_at]
  simp [ket,e]

theorem empty_converts (q k : ℕ) : Converts 0 q k ⟨0,[]⟩ := by
  refine ⟨0,[],?_,?_⟩
  · exact congrArg (fun n => (⟨n,[]⟩ : Program)) (show 0 = ports 0 k 0 by simp [ports])
  intro S _ α
  have hz (x : Labels 0) : MainCount.label x = zeroBits (0*bits 0) := by
    funext i
    have : i.val < 0*bits 0 := i.isLt
    omega
  have he : start k 0 S α = finish k 0 S α := by
    rw [start,finish,sampled,map_sum,map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul,map_smul,empty_output,GridGroverInput.padded_zero,hz]
  change ‖start k 0 S α - finish k 0 S α‖ ≤ _
  rw [he,sub_self,norm_zero]
  positivity

def chosen (z : ℕ) := if 2 ≤ z.unpair.1 then precision (adjust z) else precision z

theorem chosen_small : Small chosen := by
  have hf : Fast (fun z : ℕ => decide (2 ≤ z.unpair.1)) :=
    nat_le.comp ((fast_const 2).pair TMPair.unpair.fst)
  have ht := A2TM.choose (p:=fun z : ℕ => 2 ≤ z.unpair.1) hf adjust_fast fast_id
  have e : chosen = (fun z => precision (if 2 ≤ z.unpair.1 then adjust z else z)) := by
    funext z
    unfold chosen
    split <;> rfl
  rw [e]
  exact precision_small.comp ht

theorem chosen_bounds (z : ℕ) :
    2 ≤ chosen z ∧ chosen z ≤ 256*(2*(parameters.encode z).length+4)+2 := by
  unfold chosen
  split
  · rename_i h
    exact ⟨two_precision _,Nat.add_le_add_right (Nat.mul_le_mul_left 256
      ((clock_adjust z h).trans (clock_tape z))) 2⟩
  · exact ⟨two_precision _,Nat.add_le_add_right (Nat.mul_le_mul_left 256 (clock_tape z)) 2⟩

theorem converts_mk (m q k t : ℕ) (C : Circuit (m * planeWidth k + t + m * bits m))
    (hc : ∀ S : Finset (Labels m), (∀ x ∈ S, valid x) → ∀ α : Labels m → ℂ,
      ‖run C (∑ x ∈ S, α x • branch (MainCount.label x) (ket (zeroBits (m*planeWidth k+t)))) -
        branch (zeroBits (m*bits m)) (clean (m*planeWidth k) t (sampled k S α))‖ ≤
        (q:ℝ)⁻¹ * Real.sqrt (∑ x ∈ S, ‖α x‖^2)) : Converts m q k ⟨_,C⟩ :=
  ⟨t,C,rfl,hc⟩

attribute [local irreducible] Model.run single SmallUniform.mdDriver
theorem dispatch_run (z : ℕ) :
    Converts z.unpair.1 (denominator z) (chosen z) (dispatch z) := by
  by_cases h₀ : z.unpair.1 = 0
  · have ht : zeroMode z = true := decide_eq_true h₀
    rw [dispatch,Select.choose,if_pos ht,h₀]
    exact empty_converts _ _
  have hn : ¬ zeroMode z = true := fun h => h₀ (of_decide_eq_true h)
  rw [dispatch,Select.choose,if_neg hn,Select.choose]
  by_cases h₁ : z.unpair.1 = 1
  · have ht : oneMode z = true := decide_eq_true h₁
    rw [if_pos ht,chosen,if_neg (by omega : ¬2 ≤ z.unpair.1),h₁]
    exact converts_mk 1 (denominator z) (precision z)
      (1*SmallUniform.mdDriver.aux (precision z)+1*SmallUniform.mdDriver.spare (precision z))
      (single z) (single_coherent z)
  have hu : ¬ oneMode z = true := fun h => h₁ (of_decide_eq_true h)
  have hm : 2 ≤ z.unpair.1 := by omega
  rw [if_neg hu,chosen,if_pos hm]
  have h (i : ℕ) : Converts (modes i) (denominator i) (precision i) (large i) :=
    ⟨scratch i,circuit i,rfl,fun S hv α => (coherent i S hv α).1⟩
  have hx := h (adjust z)
  rw [(adjust_spec z hm).1,(adjust_spec z hm).2] at hx
  exact hx

theorem reference_run {m q k : ℕ} {T : Program} (h : Converts m q k T) :
    ∃ t, ∃ C : Circuit (ports m k t), T = ⟨ports m k t,C⟩ ∧
    ∀ S : Finset (Labels m), (∀ x ∈ S, valid x) →
      ∀ {n r : ℕ} (e : Model.Layout n (ports m k t) r) (v : Bits r → Labels m → ℂ),
        let x := (split e).symm (WithLp.toLp 2 (fun j => start k t S (v j)))
        let y := (split e).symm (WithLp.toLp 2 (fun j => finish k t S (v j)))
        let ε := (q:ℝ)⁻¹ * Real.sqrt (∑ j, ∑ i ∈ S, ‖v j i‖^2)
        ‖run (place e C) x - y‖ ≤ ε ∧ ‖run (dagger (place e C)) y - x‖ ≤ ε := by
  obtain ⟨t,C,hT,hC⟩ := h
  refine ⟨t,C,hT,?_⟩
  intro S hv n r e v
  have he := LinearOccupationArray.reference (δ:=(q:ℝ)⁻¹) S (start k t S) (finish k t S)
    C (by positivity) (hC S hv) e v
  exact ⟨he,(LinearOccupationArray.reverse _ _ _).trans_le he⟩

def bill (C : Program) := C.1 + C.2.length + (dagger C.2).length

theorem dispatch_cost :
    ∃ P, IsPolynomial P ∧ ∀ z, bill (dispatch z) ≤ z.unpair.1 * P (parameters.encode z).length := by
  obtain ⟨P,⟨Q,hQ⟩,h⟩ := resources
  have hc := ElementarySize.const
  have hc' := ((hc 2).mul ElementarySize.index).add (hc 4)
  have hk := ((hc 256).mul hc').add (hc 2)
  obtain ⟨R,hR⟩ := oneFee_poly
  refine ⟨_,(SmallCost.compose_poly Q hc').add (SmallCost.compose_poly R hk),?_⟩
  intro z
  by_cases h₀ : z.unpair.1 = 0
  · have ht : zeroMode z = true := decide_eq_true h₀
    rw [dispatch,Select.choose,if_pos ht,h₀]
    exact Nat.zero_le _
  have hn : ¬ zeroMode z = true := fun h => h₀ (of_decide_eq_true h)
  rw [dispatch,Select.choose,if_neg hn,Select.choose]
  by_cases h₁ : z.unpair.1 = 1
  · have ht : oneMode z = true := decide_eq_true h₁
    rw [if_pos ht,h₁,one_mul]
    have he : bill (singleProgram z) ≤ R.eval (precision z) := by rw [hR]; exact single_cost z
    exact he.trans ((SmallCost.eval_mono R (Nat.add_le_add_right
      (Nat.mul_le_mul_left 256 (clock_tape z)) 2)).trans (Nat.le_add_left _ _))
  have hu : ¬ oneMode z = true := fun h => h₁ (of_decide_eq_true h)
  rw [if_neg hu]
  have hm : 2 ≤ z.unpair.1 := by omega
  have hq : bill (large (adjust z)) ≤ modes (adjust z) * Q.eval (clock (adjust z)) := by
    rw [hQ]
    exact h _
  rw [(adjust_spec z hm).1] at hq
  exact hq.trans (Nat.mul_le_mul_left _ ((SmallCost.eval_mono Q
    ((clock_adjust z hm).trans (clock_tape z))).trans (Nat.le_add_right _ _)))

theorem all_sizes (m q : ℕ) (hq : 1 ≤ q) :
    Converts m q (chosen (Nat.pair m (q-1))) (dispatch (Nat.pair m (q-1))) := by
  have h := dispatch_run (Nat.pair m (q-1))
  simpa only [denominator,Nat.unpair_pair,Nat.sub_add_cancel hq] using h

theorem normalized_run {m q k : ℕ} {D : Program} (h : Converts m q k D) :
      ∃ t, ∃ C : Circuit (ports m k t), D = ⟨ports m k t,C⟩ ∧
      ∀ S : Finset (Labels m), (∀ x ∈ S, valid x) → ∀ α : Labels m → ℂ,
        ‖start k t S α‖ = 1 →
        ‖run C (start k t S α) - finish k t S α‖ ≤ (q:ℝ)⁻¹ ∧
        ‖run (dagger C) (finish k t S α) - start k t S α‖ ≤ (q:ℝ)⁻¹ := by
  obtain ⟨t,C,e,hC⟩ := h
  refine ⟨t,C,e,?_⟩
  intro S hv α hα
  have hn : ‖start k t S α‖ = Real.sqrt (∑ x ∈ S, ‖α x‖^2) :=
    Packed.input_norm (n:=m*planeWidth k+t) S MainCount.label MainCount.label_inj α
  have he := hC S hv α
  rw [← hn,hα,mul_one] at he
  exact ⟨he,(LinearOccupationArray.reverse _ _ _).trans_le he⟩

theorem uniform_count :
    Fast (fun z => (dispatch z).1) ∧
    Uniform parameters (fun z => (dispatch z).1) (fun z => (dispatch z).2) ∧
    Uniform parameters (fun z => (dispatch z).1) (fun z => dagger (dispatch z).2) ∧
    ∃ P, IsPolynomial P ∧
      (∀ z, bill (dispatch z) ≤ z.unpair.1 * P (parameters.encode z).length) ∧
      ∀ m q : ℕ, 1 ≤ q →
      let z := Nat.pair m (q-1)
      let k := chosen z
      ∃ t, ∃ C : Circuit (ports m k t), dispatch z = ⟨ports m k t,C⟩ ∧
      ∀ S : Finset (Labels m), (∀ x ∈ S, valid x) → ∀ α : Labels m → ℂ,
        ‖start k t S α‖ = 1 →
        ‖run C (start k t S α) - finish k t S α‖ ≤ (q:ℝ)⁻¹ ∧
        ‖run (dagger C) (finish k t S α) - start k t S α‖ ≤ (q:ℝ)⁻¹ := by
  obtain ⟨P,hP,h⟩ := dispatch_cost
  refine ⟨dispatch_fast,dispatch_forward,dispatch_inverse,P,hP,h,?_⟩
  intro m q hq z k
  exact normalized_run (all_sizes m q hq)

end FourierSchur.MainCount.Binary

end
end

-- Main Horner Packed Print
section

/-! A common binary interface to both complete count circuits. On invalid
grid requests only, the grid level is raised just enough to store the
maximum occupation number. This keeps the printer total. -/
set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 6550
noncomputable section
namespace FourierSchur.MainHorner.PackedGrid

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM SmallUniform
open SmallEraseTM (parameters)
open MainShear (Family)
open LinearOccupationSort (bits)
open MainShearEnd (modes modes_fast size_pos widthAll scratch circuit circuit_print extra)
open FiniteGrid (key order word level point order_pos word_pos level_two point_le unpack)
variable {τ : ℝ} {n p κ d : ℕ} {f e : ℕ → ℕ}

def adjust (n κ : ℕ) := κ + (bits (modes n) - 1 - κ)

theorem adjust_ge (n κ : ℕ) : κ ≤ adjust n κ := Nat.le_add_right ..
theorem adjust_fit (n κ : ℕ) : bits (modes n) ≤ adjust n κ + 1 := by unfold adjust; omega
theorem adjust_eq (h : bits (modes n) ≤ κ + 1) : adjust n κ = κ := by unfold adjust; omega
theorem usable (n : ℕ) (hk : 2 ≤ κ) : 2 ≤ adjust n κ := hk.trans (adjust_ge n κ)

theorem adjust_small (hf : Fast f) (he : Small e) :
    Small (fun i => adjust (f i) (e i)) :=
  he.add (((MainCount.bits_compute (modes_fast hf)).sub (Small.const 1)).sub he)

variable (F : Family τ)

def first (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) : Σ N, Circuit N :=
  ⟨_,circuit F mdDriver hn hp hk d⟩

def second (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) : Σ N, Circuit N :=
  ⟨_,Supplied.packed F mdDriver hn hp hk d⟩

def emit (i : ℕ) :=
  first F (order_pos i) (word_pos i) (usable (order i) (level_two i)) (point i)

def direct (i : ℕ) :=
  second F (order_pos i) (word_pos i) (usable (order i) (level_two i)) (point i)

theorem requested (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (hd : d ≤ p)
    (hv : bits (modes n) ≤ κ+1) :
    emit F (key n p κ d) = first F hn hp hk d ∧
    direct F (key n p κ d) = second F hn hp hk d := by
  have H (i : ℕ) (e₁ : order i = n) (e₂ : word i = p) (e₃ : adjust (order i) (level i) = κ)
      (e₄ : point i = d) :
      emit F i = first F hn hp hk d ∧ direct F i = second F hn hp hk d := by
    subst n p κ d
    exact ⟨rfl,rfl⟩
  obtain ⟨e₁,e₂,e₃,e₄⟩ := unpack hn hp hk hd
  exact H _ e₁ e₂ (by rw [e₁,e₃,adjust_eq hv]) e₄

theorem transfer_lower {k p n m : ℕ} {u v : Circuit n} {c d : Circuit m}
    (h : p ≤ u.length) (e : c.length = k+v.length) (hu : u=v) (hc : c=d) :
    p ≤ d.length := by
  subst d v
  exact (h.trans (Nat.le_add_left _ _)).trans_eq e.symm

attribute [local irreducible] mdDriver codec
theorem pair_capacity (k : ℕ) (v : Σ n, Circuit n) {w : ℕ} (c : Circuit w)
    (e : v = ⟨w,c⟩) (h : k ≤ c.length) : k ≤ v.2.length := by
  subst v
  exact h

set_option maxHeartbeats 22000 in
theorem first_capacity_for (D : MainCount.Driver) (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) :
    max p κ ≤ (circuit F D hn hp hk d).length := by
  have hb := reg_copies hn p κ (forward F hn hp hk d) (backward F hn hp hk d)
  have he := MainShearEnd.sweep_length F hn hp hk d (t:=scratch D n κ)
    (D.encode (size_pos hn) hk)
  exact transfer_lower hb he rfl rfl

set_option maxHeartbeats 22000 in
theorem first_capacity (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) :
    max p κ ≤ (first F hn hp hk d).2.length := by
  exact pair_capacity _ _ (circuit F mdDriver hn hp hk d) rfl
    (first_capacity_for F mdDriver hn hp hk d)

set_option maxHeartbeats 22000 in
theorem second_capacity_for (D : MainCount.Driver) (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) :
    max p κ ≤ (Supplied.packed F D hn hp hk d).length := by
  have hb := reg_copies hn p κ (Supplied.send F hn hp hk d) (Supplied.undo F hn hp hk d)
  have he := Supplied.cycle_length F hn hp hk d (t:=scratch D n κ)
    (D.encode (size_pos hn) hk)
  exact transfer_lower hb he rfl rfl

set_option maxHeartbeats 22000 in
theorem second_capacity (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ κ) (d : ℕ) :
    max p κ ≤ (second F hn hp hk d).2.length := by
  exact pair_capacity _ _ (Supplied.packed F mdDriver hn hp hk d) rfl
    (second_capacity_for F mdDriver hn hp hk d)

theorem emit_print : Uniform parameters (fun i => (emit F i).1) (fun i => (emit F i).2) := by
  obtain ⟨hf,hp,hk,hd⟩ := FiniteGrid.binary
  refine binary_grid
    (w:=fun i _ _ h k d => (first F (order_pos i) h (usable (order i) k) d).1)
    (fun i _ _ h k d => (first F (order_pos i) h (usable (order i) k) d).2)
    (fun i p κ h k d => (max_le_max le_rfl (adjust_ge (order i) κ)).trans
      (first_capacity F (order_pos i) h (usable (order i) k) d)) ?_
    hp hk hd word_pos level_two point_le
  intro g a b c hg ha hb hc h k
  exact circuit_print F mdDriver (hf.comp hg) ha (adjust_small (hf.comp hg) hb) hc
    (fun i => order_pos (g i)) h (fun i => usable (order (g i)) (k i))
    (fun i => adjust_fit (order (g i)) (b i))

theorem direct_print : Uniform parameters (fun i => (direct F i).1) (fun i => (direct F i).2) := by
  obtain ⟨hf,hp,hk,hd⟩ := FiniteGrid.binary
  refine binary_grid
    (w:=fun i _ _ h k d => (second F (order_pos i) h (usable (order i) k) d).1)
    (fun i _ _ h k d => (second F (order_pos i) h (usable (order i) k) d).2)
    (fun i p κ h k d => (max_le_max le_rfl (adjust_ge (order i) κ)).trans
      (second_capacity F (order_pos i) h (usable (order i) k) d)) ?_
    hp hk hd word_pos level_two point_le
  intro g a b c hg ha hb hc h k
  exact Supplied.packed_print F mdDriver (hf.comp hg) ha (adjust_small (hf.comp hg) hb) hc
    (fun i => order_pos (g i)) h (fun i => usable (order (g i)) (k i))
    (fun i => adjust_fit (order (g i)) (b i))

end FourierSchur.MainHorner.PackedGrid

end
end

-- Main Bundle Count Square
section

/-! # Square occupation arrays at their actual binary addresses

The coordinate order is the one in the finite occupation space. The
packed words of the generated circuit are read at the corresponding
addresses, including both endpoints of the signed representation.
-/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainCount.Binary

open Model Control
open LinearOccupationSort (bits)
open GridFlagAux (branch)
open ExactThree (ket zeroBits)
open CountEncoding (Occ Coord order register allLabels register_inj all_valid)
open ShearCells (Code boxC)
open scoped Classical LinearOccupationSort
variable {a k t : ℕ}

def squareAddress (a k : ℕ) :
    Code (2^(2*k)) (Coord a) ≃ Bits (a^2 * planeWidth k) :=
  (Equiv.arrowCongr (order a).symm (Equiv.refl _)).trans (address (a^2) k)

def squareImage (k : ℕ) (α : Occ a → ℂ) : Space (a^2 * planeWidth k) :=
  ∑ u, α u • MainCount.output k (register u)

theorem square_cell (u : Occ a) (j : Code (2^(2*k)) (Coord a)) :
    MainCount.output k (register u) (squareAddress a k j) = CountCells.many u.val j := by
  let y : Code (2^(2*k)) (Fin (a^2)) := fun i => j (order a i)
  change MainCount.output k (register u) (SchurCode.pack
    (fun i => BitCircuit.code (CountEncoding.cellWord (2*k) (y i)))) = _
  rw [MainCount.output_at,Packed.point (κ:=k) (register u) y]
  unfold CountCells.many
  refine Fintype.prod_equiv (order a) _ _ fun i => ?_
  simp only [CountEncoding.register_nat,y]

theorem square_integral (α : Occ a → ℂ) (j : Code (2^(2*k)) (Coord a)) :
    squareImage k α (squareAddress a k j) =
      CellPermutation.sample (Grid.spacing (2^(2*k)) ^ (a^2)) (boxC j) (CountFull.wave α) := by
  rw [← CountFull.image_integral (κ:=k),squareImage,CountEncoding.image]
  simp only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,square_cell,CountEncoding.output_at]

def squareInput (k t : ℕ) (α : Occ a → ℂ) : Space (ports (a^2) k t) :=
  ∑ u, α u • branch (MainCount.label (register u)) (ket (zeroBits (a^2 * planeWidth k+t)))

def squareOutput (k t : ℕ) (α : Occ a → ℂ) : Space (ports (a^2) k t) :=
  branch (zeroBits (a^2 * bits (a^2))) (clean (a^2 * planeWidth k) t (squareImage k α))

theorem square_norm (k t : ℕ) (α : Occ a → ℂ) :
    ‖squareInput k t α‖ = Real.sqrt (∑ u, ‖α u‖^2) :=
  Packed.input_norm (n:=a^2 * planeWidth k+t) Finset.univ
    (MainCount.label ∘ register) (MainCount.label_inj.comp register_inj) α

attribute [local irreducible] Model.run chosen dispatch
theorem square_request (a q : ℕ) (hq : 1 ≤ q) :
    let z := Nat.pair (a^2) (q-1)
    let d := chosen z
    ∃ t, ∃ C : Circuit (ports (a^2) d t), dispatch z = ⟨ports (a^2) d t,C⟩ ∧
    ∀ α : Occ a → ℂ, ‖run C (squareInput d t α) - squareOutput d t α‖ ≤
      (q:ℝ)⁻¹ * Real.sqrt (∑ u, ‖α u‖^2) := by
  intro z d
  obtain ⟨t,C,e,hC⟩ := all_sizes (a^2) q hq
  refine ⟨t,C,e,?_⟩
  intro α
  have h := hC (allLabels a) all_valid (Function.extend register α 0)
  simp only [start,finish,sampled,allLabels,Finset.sum_map,Function.Embedding.coeFn_mk,
    register_inj.extend_apply] at h
  exact h

theorem square_reference (a q : ℕ) (hq : 1 ≤ q) :
    let z := Nat.pair (a^2) (q-1)
    let d := chosen z
    ∃ t, ∃ C : Circuit (ports (a^2) d t), dispatch z = ⟨ports (a^2) d t,C⟩ ∧
    ∀ {n r : ℕ} (e : Model.Layout n (ports (a^2) d t) r) (v : Bits r → Occ a → ℂ),
      let x := (split e).symm (WithLp.toLp 2 (fun j => squareInput d t (v j)))
      let y := (split e).symm (WithLp.toLp 2 (fun j => squareOutput d t (v j)))
      let ε := (q:ℝ)⁻¹ * Real.sqrt (∑ j, ∑ u, ‖v j u‖^2)
      ‖run (place e C) x - y‖ ≤ ε ∧ ‖run (dagger (place e C)) y - x‖ ≤ ε := by
  intro z d
  obtain ⟨t,C,hT,hC⟩ := square_request a q hq
  refine ⟨t,C,hT,?_⟩
  intro n r e v
  have he := LinearOccupationArray.reference (δ:=(q:ℝ)⁻¹) Finset.univ
    (squareInput d t) (squareOutput d t) C (by positivity) hC e v
  exact ⟨he,(LinearOccupationArray.reverse _ _ _).trans_le he⟩

theorem square_exponential {A c : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c) :
    ∃ P, ElementarySize.IsPolynomial P ∧ ∀ (a : ℕ) (L : ℝ), 1 ≤ L → (a:ℝ) ≤ Real.exp (c*L) →
      let z := ask a A L
      let d := chosen z
      2 ≤ d ∧ d ≤ (1024 * rate A c + 1026) * ⌈L⌉₊ ∧
      bill (dispatch z) ≤ a^2 * P ⌈L⌉₊ ∧
      ∃ t, ∃ C : Circuit (ports (a^2) d t), dispatch z = ⟨ports (a^2) d t,C⟩ ∧
      ∀ {n r : ℕ} (e : Model.Layout n (ports (a^2) d t) r) (v : Bits r → Occ a → ℂ),
        let x := (split e).symm (WithLp.toLp 2 (fun j => squareInput d t (v j)))
        let y := (split e).symm (WithLp.toLp 2 (fun j => squareOutput d t (v j)))
        let ε := Real.exp (-A*L) * Real.sqrt (∑ j, ∑ u, ‖v j u‖^2)
        ‖run (place e C) x - y‖ ≤ ε ∧ ‖run (dagger (place e C)) y - x‖ ≤ ε := by
  obtain ⟨P,⟨Q,hQ⟩,h⟩ := dispatch_cost
  have hk := (ElementarySize.const 2).mul
    ((ElementarySize.const (rate A c)).mul ElementarySize.index)
  refine ⟨_,SmallCost.compose_poly Q hk,?_⟩
  intro a L hL ha z d
  have hl := tape_bound hA hc hL ha
  obtain ⟨t,C,e,hC⟩ := square_reference a (budget A L) (budget_positive A L)
  refine ⟨(chosen_bounds z).1,?_,?_,t,C,e,?_⟩
  · have ht : 1 ≤ ⌈L⌉₊ := Nat.ceil_pos.mpr (by linarith)
    have hd := (chosen_bounds (ask a A L)).2
    unfold d z
    rw [Nat.add_mul,Nat.mul_assoc 1024]
    omega
  · have hb := h (ask a A L)
    rw [request_modes,← hQ] at hb
    exact hb.trans (Nat.mul_le_mul_left _ (SmallCost.eval_mono Q hl))
  · intro n r e v x y ε
    obtain ⟨hf,hi⟩ := hC e v
    have he := mul_le_mul_of_nonneg_right (budget_bound A L)
      (Real.sqrt_nonneg (∑ j, ∑ u, ‖v j u‖^2))
    exact ⟨hf.trans he,hi.trans he⟩

end FourierSchur.MainCount.Binary

end
end

-- Main Horner Packed
section

/-! E.3 with occupation and vacuum preparation, for both input formats.
The two gate families and their inverses are generated on the same four
binary fields as the underlying finite grid permutations. -/
set_option autoImplicit false
set_option maxHeartbeats 199000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.MainHorner.PackedGrid

open Model Model.Generation SmallUniform
open SmallEraseTM (parameters)
open MainShear (Family)
open MainShearEnd (widthAll encode modes scratch extra bits_fit)
open LinearOccupationSort (bits)
open ElementarySize (IsPolynomial)
open ShearGatesWords (Block)
open ShearGatesNumbers (Mat)
open ShearGatesBudget (parameter)
open ShearGatesDecode (lift)
open ShearEndJoint (State operator)
open ShearEndEncoder (threshold)
open FiniteGrid (key)
open scoped Classical ShearGatesPhysical
variable {n p κ d : ℕ} {τ : ℝ}

def Generates (C : ℕ → Σ N, Circuit N) : Prop :=
    Uniform parameters (fun i => (C i).1) (fun i => (C i).2) ∧
    Uniform parameters (fun i => (C i).1) (fun i => dagger (C i).2)

def Bill (τ : ℝ) (n p κ : ℕ) (P : ℕ → ℕ) (C : Σ N, Circuit N) : Prop :=
  let B := (n:ℝ)^τ * (P (parameter n p κ):ℝ)
  ((C.1+C.2.length:ℕ):ℝ) ≤ B ∧ ((C.1+(dagger C.2).length:ℕ):ℝ) ≤ B

def ActionWith (D : MainCount.Driver) (κ : ℕ) (valid : Block n p → Mat n → Prop) (C : Σ N, Circuit N) : Prop :=
  ∃ a : ℕ, ∃ c : Circuit (widthAll n p κ (scratch D n κ) + a), C = ⟨_,c⟩ ∧
    ∀ (R : Type) [Fintype R] (l : ℕ), l ≤ n^2 →
    ∀ (A b L : ℝ), 0 ≤ A → 1 ≤ L → (n:ℝ) ≤ Real.exp (b*L) → threshold A b * L ≤ (κ:ℝ) →
    ∀ (U : Block n p → Mat n) (v : State R n p l), ‖v‖ = 1 →
      (∀ r j, v r j ≠ 0 → valid j (U j)) →
      let E (w : State R n p l) := encode κ (scratch D n κ) a w
      ‖E v‖ = 1 ∧ ‖E (operator U v)‖ = 1 ∧
        ‖lift c (E v) - E (operator U v)‖ ≤ Real.exp (-A*L) ∧
        ‖lift (dagger c) (E (operator U v)) - E v‖ ≤ Real.exp (-A*L)

attribute [local irreducible] MainShearEnd.circuit MainShearEnd.encode Model.dagger ShearGatesDecode.lift Control.place SmallUniform.lowerFlat MainCount.Driver.encode Supplied.packed
theorem first_action (F : Family τ) (D : MainCount.Driver) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    ActionWith (n:=n) (p:=p) D κ (ShearGates.Hamiltonian d) ⟨_,MainShearEnd.circuit F D hn hp hk d⟩ := by
  refine ⟨extra F hn hp hk d,MainShearEnd.circuit F D hn hp hk d,rfl,?_⟩
  intro R inst l hl A b L hA hL ha hκ U v hv hU
  exact MainShearEnd.coherent F D hn hp hk d hl hA hL ha hκ U v hv hU

theorem second_action (F : Family τ) (D : MainCount.Driver) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ) :
    ActionWith (n:=n) (p:=p) D κ (ShearGates.Supplied κ d) ⟨_,Supplied.packed F D hn hp hk d⟩ := by
  refine ⟨Supplied.pad F hn hp hk d,Supplied.packed F D hn hp hk d,rfl,?_⟩
  intro R inst l hl A b L hA hL ha hκ U v hv hU
  exact Supplied.coherent F D hn hp hk d hl hA hL ha hκ U v hv hU

def Action (κ : ℕ) (valid : Block n p → Mat n → Prop) (C : Σ N, Circuit N) : Prop :=
  ∃ a : ℕ, ∃ c : Circuit (widthAll n p κ (scratch mdDriver n κ) + a), C = ⟨_,c⟩ ∧
    ∀ (R : Type) [Fintype R] (l : ℕ), l ≤ n^2 →
    ∀ (A b L : ℝ), 0 ≤ A → 1 ≤ L → (n:ℝ) ≤ Real.exp (b*L) → threshold A b * L ≤ (κ:ℝ) →
    ∀ (U : Block n p → Mat n) (v : State R n p l), ‖v‖ = 1 →
      (∀ r j, v r j ≠ 0 → valid j (U j)) →
      let E (w : State R n p l) := encode κ (scratch mdDriver n κ) a w
      ‖E v‖ = 1 ∧ ‖E (operator U v)‖ = 1 ∧
        ‖lift c (E v) - E (operator U v)‖ ≤ Real.exp (-A*L) ∧
        ‖lift (dagger c) (E (operator U v)) - E v‖ ≤ Real.exp (-A*L)

def Physical (τ : ℝ) (C D : ℕ → Σ N, Circuit N) : Prop :=
  Generates C ∧ Generates D ∧
  ∃ P Q : ℕ → ℕ, IsPolynomial P ∧ IsPolynomial Q ∧
    ∀ n p κ d : ℕ, 0 < n → 0 < p → 2 ≤ κ → d ≤ p → bits (modes n) ≤ κ + 1 →
      let i := key n p κ d
      Bill τ n p κ P (C i) ∧ Bill τ n p κ Q (D i) ∧
        Action (n:=n) (p:=p) κ (ShearGates.Hamiltonian d) (C i) ∧
        Action (n:=n) (p:=p) κ (ShearGates.Supplied κ d) (D i)

theorem physical (F : Family τ) (hτ : Rank.omega < τ) : Physical τ (emit F) (direct F) := by
  obtain ⟨P,hP,hc⟩ := MainShearEnd.circuit_cost F mdDriver hτ
  obtain ⟨Q,hQ,hg⟩ := Supplied.packed_cost F mdDriver hτ
  refine ⟨⟨emit_print F,TMAdjoint.uniform_dagger (emit_print F)⟩,
    ⟨direct_print F,TMAdjoint.uniform_dagger (direct_print F)⟩,P,Q,hP,hQ,?_⟩
  intro n p κ d hn hp hk hd hv i
  obtain ⟨h₁,h₂⟩ := requested F hn hp hk hd hv
  dsimp only [i]
  rw [h₁,h₂]
  have ht := hc n p κ d hn hp hk hd hv
  have hs := hg n p κ d hn hp hk hd hv
  refine ⟨⟨ht,by rw [dagger_cost]; exact ht⟩,⟨hs,by rw [dagger_cost]; exact hs⟩,?_,?_⟩
  · exact first_action F mdDriver hn hp hk d
  · exact second_action F mdDriver hn hp hk d

theorem at_threshold {C D : ℕ → Σ N, Circuit N} (h : Physical τ C D)
    (hn : 0 < n) (hp : 0 < p) (hd : d ≤ p) {A b L : ℝ}
    (hA : 0 ≤ A) (hL : 1 ≤ L) (ha : (n:ℝ) ≤ Real.exp (b*L))
    (hκ : threshold A b * L ≤ (κ:ℝ)) :
    let i := key n p κ d
    Action (n:=n) (p:=p) κ (ShearGates.Hamiltonian d) (C i) ∧
      Action (n:=n) (p:=p) κ (ShearGates.Supplied κ d) (D i) := by
  obtain ⟨_,_,P,Q,_,_,hb⟩ := h
  exact (hb n p κ d hn hp (ShearEndEncoder.threshold_bound hL hκ).1 hd
    (bits_fit hn hA hL ha hκ)).2.2

theorem uniform_E_3 (hτ : Rank.omega < τ) :
    ∃ C D : ℕ → Σ N, Circuit N, Physical τ C D := by
  obtain ⟨p,q,hq,hp,ht⟩ := Tables.margin hτ
  let M := Tables.rational hq hp ht.le
  exact ⟨emit M,direct M,physical M hτ⟩

theorem numerical_E_3 (k : ℕ) (hk : 0 < k) :
    let F := Tables.rational (p:=9*k+1) (q:=4*k) (by positivity) (Tables.exponent_gt hk) le_rfl
    Physical (Tables.exponent k) (emit F) (direct F) :=
  physical _ (Tables.exponent_gt hk)

end FourierSchur.MainHorner.PackedGrid

end
end
