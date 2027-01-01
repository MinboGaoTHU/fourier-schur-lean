import FourierSchur.ExteriorPowers.ExteriorFlowFlags
import FourierSchur.ExteriorPowers.ExteriorFlow
import FourierSchur.PulseCircuits.VisitPayment
import FourierSchur.Encodings.RectCreateRoute
import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.CircuitPrimitives.FockUnitaryPulseFull
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.ExteriorPowers.ExteriorFlowAdjoint
import FourierSchur.PulseGeneration.RouteStandalone
import FourierSchur.AlphabetCircuits.ClockStamped

-- Exterior Field Groups Standard
section

/-! The collective local operators in the computational basis, before
the exterior complement on the dual branch. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarTrace Finset Collective
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ}

open HaarPulse (Pulse)
open ExteriorFlow (phase Choice install mix)

def standardHamilton (k l r : ℕ) (d w q : Bool) (γ : Fin g) : Op (W k l g r) :=
  continuousEnd (W k l g r) (groupTerm (standardData k l g r d w) q γ)

theorem standard_dual (k l g r : ℕ) :
    standardData k l g r true true = dual (standardData k l g r false true) := by
  funext i j
  rw [dual,standardData,standardData]
  exact map_neg _ _

theorem standard_form (k l r : ℕ) (d w q : Bool) (γ : Fin g) :
    standardHamilton k l r d w q γ = continuousEnd (W k l g r)
      (if w && d then
        -(r:ℂ)⁻¹ • contractSum (localData (standardData k l g r false w) γ)
          (localField k l r q γ)
      else (r:ℂ)⁻¹ • swapSum (localData (standardData k l g r false w) γ)
          (localField k l r q γ)) := by
  cases w <;> cases d
  · rfl
  · rfl
  · rfl
  · rw [standardHamilton,standard_dual,split_dual_group]
    rfl

theorem standard_intertwine (p : Pulse g r) (γ : Fin g) (x : W k l g r) :
    standardHamilton k l r p.dual p.which p.array γ (route k l p x) =
      route k l p (groupHamilton k l p.dual p.which p.array p.change γ x) := by
  rw [groupHamilton,groupInteraction_eq,standardHamilton]
  change groupTerm (standardData k l g r p.dual p.which) p.array γ (route k l p x) =
    route k l p (groupTerm (movedData k l p.dual p.which p.change) p.array γ x)
  simp only [groupTerm,swapSum,LinearMap.smul_apply,LinearMap.sum_apply,Module.End.mul_apply,
    map_sum,map_smul,localData]
  apply congrArg ((r:ℂ)⁻¹ • ·)
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hc := DFunLike.congr_fun (route_local_field k l p p.array γ i j).eq x
  simp only [Module.End.mul_apply] at hc
  rw [← hc,route_data]

theorem standard_phase (p : Pulse g r) (γ : Fin g) (t : ℝ) (x : W k l g r) :
    phase (standardHamilton k l r p.dual p.which p.array γ) (-t) (route k l p x) =
      route k l p (phase (groupHamilton k l p.dual p.which p.array p.change γ) (-t) x) := by
  unfold phase
  refine OriginalAlphabet.exp_intertwine (continuousEnd (W k l g r) (route k l p)) _ _ ?_ x
  intro y
  rw [_root_.smul_apply,_root_.smul_apply,map_smul]
  exact congrArg _ (standard_intertwine p γ y)

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Rotated
section

/-! All four phases and both exterior banks act through this
intertwiner. No eigenvector or extension assumptions are needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1360
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open HaarLoops ExteriorHaar HaarFinalParam FockUnitary
open HaarDynamics (PulseChoice replicateOp diag)
open PaddedPhysical (countPower smallPower repetitions backwards times)
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
variable {k l g r n L c K d h : ℕ} {a A C σ : ℝ}

open ExteriorPulse (Bank)
open PaddedPhysical (Sites DataWord joined wordsIn site_coord join_updateL join_updateR
  sitesL sitesR sites_disjoint allSites full)
open Fock (Vec act basis act_sum act_neg)
open FockWords (wordUnits)
open Tableaux WordCasimir Collective

open Fock (act_smul act_zero act_mul)
open ExteriorPulse (turn)
open FockBasis (change)
open scoped Matrix

theorem split_row (i : Alphabet g r) : split i = FockLie.row (flag i.1) i.2 := by
  rcases i with ⟨p,j⟩
  fin_cases p <;> rfl

theorem merge_field (a : Bool) (i j : Alphabet g r) (v : W k l g r) :
    merge k l g r (fieldWord k l g r a i j v) =
      act (ExteriorPulse.full (Sites k l) g r a (split i) (split j)) (merge k l g r v) := by
  rw [split_row,split_row,ExteriorPulse.full_apply,fieldWord,Matrix.of_apply]
  by_cases h : i.2.1 = j.2.1
  · rw [if_pos h,if_pos h,h]
    exact merge_C (a,j.2.1) (ExteriorSeed.row (flag i.1) i.2.2)
      (ExteriorSeed.row (flag j.1) j.2.2) v
  · rw [if_neg h,if_neg h,LinearMap.zero_apply,map_zero,act_zero]

theorem rotated_entry (a : Choice) (i j : Alphabet g r) :
    let U := letterM g r a
    change (M k l g r a) (fieldWord k l g r a.2.1) i j =
      ∑ x, ∑ y, (star (U (split x) (split i)) * U (split y) (split j)) •
        fieldWord k l g r a.2.1 x y := by
  intro U
  rw [change,Matrix.mul_assoc,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [M,Matrix.conjTranspose_apply,Matrix.of_apply,star_smul,star_one,
    smul_mul_assoc,mul_smul_comm,one_mul,mul_one,mul_smul,U]
  exact smul_comm _ _ _

theorem merge_rotated (a : Choice) (i j : FockBasis.Alphabet g r) (v : W k l g r) :
    merge k l g r (change (M k l g r a) (fieldWord k l g r a.2.1)
      (split.symm i) (split.symm j) v) =
      act (change (ExteriorPulse.M (Sites k l) g r a.2.1 (turn a.2.2))
        (ExteriorPulse.full (Sites k l) g r a.2.1) i j) (merge k l g r v) := by
  rw [rotated_entry,ExteriorPulse.change_entry]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    merge_field,act_sum,act_smul,Equiv.apply_symm_apply]
  rw [← Equiv.sum_comp (split (g:=g) (r:=r))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (split (g:=g) (r:=r))]
  rfl

theorem merge_H (d : Bool) (a : Choice) (v : W k l g r) :
    merge k l g r (H k l g r d a v) =
      act (ExteriorPulse.H (if a.1 then ExteriorPulse.representation g r (sitesR k l) d
        else ExteriorPulse.representation g r (sitesL k l) false) a.2.1 (turn a.2.2))
        (merge k l g r v) := by
  rw [H,JR,ExteriorPulse.H]
  simp only [J,LinearMap.sum_apply,Module.End.mul_apply,map_sum,act_sum,act_mul]
  rw [← Equiv.sum_comp (split (g:=g) (r:=r)).symm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (split (g:=g) (r:=r)).symm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [merge_collective,merge_rotated]

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Field Groups Physical
section

/-! A single forward word basis change, all raw group evolutions, and
its inverse. This realizes each physical prefix step at the retained t. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorHaar
open HaarLoops Haar HaarTrace Finset Collective
open scoped Matrix.Norms.L2Operator Matrix Classical ComplexConjugate InnerProductSpace
attribute [local instance 9000] space_complete
variable {g r k l : ℕ}

open HaarPulse (Pulse)
open ExteriorFlow (phase Choice install mix)

theorem route_product (p : Pulse g r) (L : List (Fin g)) (t : ℝ) (x : W k l g r) :
    ((L.map fun γ : Fin g => phase (standardHamilton (g:=g) k l r p.dual p.which p.array γ) (-t)).prod)
      (route k l p x) =
    route k l p ((L.map fun γ : Fin g =>
      phase (groupHamilton k l p.dual p.which p.array p.change γ) (-t)).prod x) := by
  induction L with
  | nil => rfl
  | cons γ L ih =>
    let U := (L.map fun a : Fin g =>
      phase (groupHamilton k l p.dual p.which p.array p.change a) (-t)).prod
    exact (congrArg (fun y => phase (standardHamilton (g:=g) k l r p.dual p.which p.array γ) (-t) y) ih).trans
      (standard_phase p γ t (U x))

def rawGroups (k l r : ℕ) (d : Bool) (v : Choice)
    (L : List (Fin g)) (t : ℝ) :=
  (L.map fun γ : Fin g => phase (standardHamilton (g:=g) k l r d v.1 v.2.1 γ) (-t)).prod

theorem concrete_phase (hg : ∃ b : ℕ, g = 2^b) (d : Bool) (v : Choice)
    (L : List (Fin g)) (hL : L.Nodup) (hfull : ∀ i, i ∈ L) (t : ℝ) (x : W k l g r) :
    let p := routing r hg d v
    unroute k l p (rawGroups k l r d v L t (route k l p x)) =
      phase (install k l r hg d v).hamilton (-t) x := by
  intro p
  rw [install_groups k l r hg d v L hL hfull t]
  let F := (L.map fun a : Fin g =>
    phase (groupHamilton k l p.dual p.which p.array p.change a) (-t)).prod
  have h := congrArg (unroute k l p) (route_product p L t x)
  exact h.trans (unroute_route p (F x))

end FourierSchur.ExteriorHaar

end
end

-- Exterior Flow Restored
section

/-! Equality of the two vacuum encodings on every legal input. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1360
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open HaarLoops ExteriorHaar HaarFinalParam FockUnitary
open HaarDynamics (PulseChoice replicateOp diag)
open PaddedPhysical (countPower smallPower repetitions backwards times)
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
variable {k l g r n L c K d h : ℕ} {a A C σ : ℝ}

open ExteriorPulse (Bank)
open PaddedPhysical (Sites DataWord joined wordsIn site_coord join_updateL join_updateR
  sitesL sitesR sites_disjoint allSites full)
open Fock (Vec act basis act_sum act_neg)
open FockWords (wordUnits)
open Tableaux WordCasimir Collective

open FockWords (embed embed_ket embed_ext)
open FockCoupling (Occupation)
open PaddedPhysical (injectData)
open scoped TensorProduct

theorem embed_coord {X I B : Type} (w : WordSpace X I)
    (x : X → I ⊕ I) (a b : B) {Y : Type} (y : Y) :
    embed a w (x,b) = (if a = b then (1:ℂ) else 0) * embed y w (x,y) := by
  let R := WordSpace X I
  let f : R →ₗ[ℂ] ℂ := (Finsupp.lapply (x,b)).comp (embed a)
  let e : R →ₗ[ℂ] ℂ := (Finsupp.lapply (x,y)).comp (embed y)
  have he : f = (if a = b then (1:ℂ) else 0) • e := by
    apply embed_ext
    intro z
    simp only [f,e,LinearMap.comp_apply,LinearMap.smul_apply,embed_ket,
      Finsupp.lapply_apply,basis,Finsupp.single_apply,smul_eq_mul]
    by_cases h : a = b <;> simp [h]
  exact LinearMap.congr_fun he w

theorem inject_eval (x : States k l g r) (a : DataWord k l g r) :
    injectData k l g r x (a,0) = x.val ((joined k l g r).symm a) := by
  change PaddedPhysical.merge k l g r (HaarLoops.initial g r x) _ = _
  rw [PaddedPhysical.merge_initial,finsuppTensorFinsupp'_apply_apply,basis,
    Finsupp.single_eq_same,mul_one]
  rfl

theorem merge_initial (x : States k l g r)
    (v : WordSpace (Sites k l) (Letters g r))
    (hv : injectData k l g r x = embed (0:Occupation g r) v) :
    merge k l g r (ExteriorHaar.initial x) = ExteriorPulse.initial g r v := by
  ext ⟨a,b⟩
  rw [merge_coord]
  change (ExteriorPulse.vacuum (Bool × Fin g) r () ((),b)) *
    x.val ((joined k l g r).symm a) = _
  rw [← inject_eval,hv,ExteriorPulse.vacuum,Finsupp.finsetSum_apply,
    Finset.sum_mul,ExteriorPulse.initial,LinearMap.sum_apply,Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [LinearMap.smul_apply,Finsupp.smul_apply,Finsupp.smul_apply,
    smul_eq_mul,smul_eq_mul,mul_assoc,embed_coord v a (ExteriorPulse.fill σ) b (0:Occupation g r)]
  simp [basis,Finsupp.single_apply]

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Quartic
section

/-! The same signed quarter-pulse Lie polynomial on the full
width-constrained state, the product vacuum and the retained seed. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1360
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open HaarLoops ExteriorHaar HaarFinalParam FockUnitary
open HaarDynamics (PulseChoice replicateOp diag)
open PaddedPhysical (countPower smallPower repetitions backwards times)
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
variable {k l g r n L c K d h : ℕ} {a A C σ : ℝ}

open ExteriorPulse (Bank)
open PaddedPhysical (Sites DataWord joined wordsIn site_coord join_updateL join_updateR
  sitesL sitesR sites_disjoint allSites full)
open Fock (Vec act basis act_sum act_neg)
open FockWords (wordUnits)
open Tableaux WordCasimir Collective

open Fock (act_smul act_neg)
open PaddedPhysical (quartic_intertwine Terms invert act_quartic skewBlock
  zero_embedding injectData inject_skew block_move SetZero)
open GridSymbol (quarticEval)

theorem merge_pulse (d : Bool) (q : PulseChoice) (v : W k l g r) :
    merge k l g r (gen k l g r d q v) =
      act (fields g r (sitesL k l) (sitesR k l) d q) (merge k l g r v) := by
  rw [gen,LinearMap.smul_apply,slope_smul,fields,labels]
  unfold signed
  split
  · rw [map_neg,act_neg,map_smul,merge_H,ExteriorPulse.pulse,act_smul]
    rfl
  · rw [map_smul,merge_H,ExteriorPulse.pulse,act_smul]
    rfl

theorem merge_quartic (d : Bool) (v : Terms) (x : W k l g r) :
    merge k l g r (quarticEval v (gen k l g r d) x) =
      act (quarticEval v (fields g r (sitesL k l) (sitesR k l) d)) (merge k l g r x) := by
  rw [act_quartic]
  exact (quartic_intertwine (E:=W k l g r) (V:=Vec (Register k l g r))
    (gen k l g r d)
    (fun i => act (fields g r (sitesL k l) (sitesR k l) d i))
    (merge k l g r) (fun i u => (merge_pulse d i u).symm) v x).symm

theorem vacuum_action (hr : r ≠ 0) (dual : Bool) (y : ℝ)
    (x : States k l g r) (hx : SetZero x) :
    quarticEval (PaddedPhysical.terms (invert dual y)) (gen k l g r dual)
      (ExteriorHaar.initial x) =
    ExteriorHaar.initial ((4:ℂ) • skewBlock k l (g*r) dual y x) := by
  obtain ⟨v,hv⟩ := zero_embedding hx
  apply merge_injective k l g r
  rw [merge_quartic,merge_initial x v hv,vacuum hr _ _ (sites_disjoint k l)]
  symm
  apply merge_initial
  rw [map_smul,inject_skew dual y x v hv]
  simp only [map_smul]

theorem quartic_eval_at (dual : Bool) (v : Terms) (x : Total k l g r n) (z : Fin n) :
    quarticEval v (multiGen k l g r n dual) x z =
      quarticEval v (gen k l g r dual) (x z) := by
  let e : Total k l g r n →ₗ[ℂ] W k l g r :=
    { toFun := fun u => u z, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (quartic_intertwine (E:=Total k l g r n) (V:=W k l g r)
    (multiGen k l g r n dual) (gen k l g r dual) e (fun _ _ => rfl) v x).symm

open HaarPair (basisChange)

theorem prepared_quartic [NeZero r] (dual : Bool) (y : ℝ)
    (D : Haar.Design (g*r)) (x : States k l g r) (hx : SetZero x) :
    quarticEval (PaddedPhysical.terms (invert dual y)) (multiGen k l g r D.n dual)
        (ready dual D x) =
      ready dual D ((4:ℂ) • skewBlock k l (g*r) dual y x) := by
  apply PiLp.ext
  intro z
  have hc : Commute (skewBlock k l (g*r) dual y) (basisChange k l dual (D.U z)) :=
    (block_move dual (D.U z)).smul_left _
  have hm (w : States k l g r) : skewBlock k l (g*r) dual y (basisChange k l dual (D.U z) w) =
      basisChange k l dual (D.U z) (skewBlock k l (g*r) dual y w) := DFunLike.congr_fun hc.eq w
  have hz : SetZero (basisChange k l dual (D.U z) (retained D x z)) := (hx.smul _).basis dual _
  rw [quartic_eval_at]
  simp only [ready,PiLp.toLp_apply,seed]
  rw [vacuum_action (NeZero.ne r) dual y _ hz,hm]
  simp only [retained,map_smul]
  rw [smul_comm (4:ℂ)]

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Continuous
section

/-! One complete continuous Lie word on the exterior space, including
G.1 applied to the real orbit of the target block Hamiltonian. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1360
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open HaarLoops ExteriorHaar HaarFinalParam FockUnitary
open HaarDynamics (PulseChoice replicateOp diag)
open PaddedPhysical (countPower smallPower repetitions backwards times)
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
variable {k l g r n L c K d h : ℕ} {a A C σ : ℝ}

open PaddedPhysical (orbit orbit_norm SetZero terms_budget schedule invert)
open GridSymbol (quarticEval theorem_G_1_quartic)

variable [NeZero g] [NeZero r]
theorem continuous_step (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (y : ℝ)
    (D : Haar.Design (g*r)) (x : States k l g r) (hx : SetZero x)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*a+1 ≤ L)
    (hs₀ : 4*cut L countPower ≤ g*r) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hC : 128*a ≤ C) (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hn : ‖x‖ = 1)
    (hσ : |σ| ≤ ((L:ℝ)^(smallPower A a))⁻¹) :
    ‖Duhamel.evolve (E:=Total k l g r D.n) (grid k l r D.n hg dual) (PaddedPhysical.schedule L dual y) σ
      (ready dual D x) -
      ready dual D (orbit dual y x (4*σ^4))‖ ≤
      Real.exp (-A*L) := by
  obtain ⟨hn',hp,ht,hb⟩ := terms_budget hL (invert dual y)
  let z := ideal dual D y x
  have hd (u : ℝ) (_hu : |u| ≤ |σ|) : HasDerivAt z
      (quarticEval (PaddedPhysical.terms (invert dual y)) (multiGen k l g r D.n dual) (z (u^4))) (u^4) := by
    have he := prepared_quartic dual y D
      (orbit dual y x (4*u^4)) (hx.orbit _ _ _)
    rw [show z (u^4) = ready dual D (orbit dual y x (4*u^4)) from rfl, he]
    exact ideal_deriv dual D y x (u^4)
  have hm := fun (u : ℝ) (_hu : |u| ≤ |σ|) =>
    conditions hg dual D (orbit dual y x (4*u^4)) u
      hL ha hl hs₀ hs hC hD hk hk' ((orbit_norm dual y x _).trans hn)
  have he := (theorem_G_1_quartic (E:=Total k l g r D.n) (p:=1) (P:=1)
    (grid k l r D.n hg dual) (by omega : 4 ≤ L) _ hn' le_rfl hp ht hb
    (degree countPower) A (4*a) σ hσ z hd hm).2.2
  dsimp only [z] at he
  rw [ideal_zero] at he
  exact he

end FourierSchur.ExteriorFlow.Program

end
end

-- Main Swap Address
section

/-! Compact arbitrary ancillary labels in polynomial time in the printed circuit.
An address is ranked with multiplicity. No enumeration of unused wires occurs. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}

def names (U : Circuit n) : List ℕ :=
  (U.map fun g => TMParse.wire g 0) ++ (U.map fun g => TMParse.wire g 1)

theorem names_length (U : Circuit n) : (names U).length = 2*U.length := by
  simp [names,two_mul]

theorem named (g : Gate n) (hg : g ∈ U) (i : Fin g.active) :
    (g.wires (.inl i)).val ∈ names U := by
  rw [← TMParse.wire_valid,names,List.mem_append]
  have hi := i.isLt
  have ha := g.arity
  rcases (by omega : i.val = 0 ∨ i.val = 1) with h|h
  · exact Or.inl (List.mem_map.mpr ⟨g,hg,by rw [h]⟩)
  · exact Or.inr (List.mem_map.mpr ⟨g,hg,by rw [h]⟩)

def rank (xs : List ℕ) (i : ℕ) := (xs.filter (fun x => decide (x < i))).length

theorem rank_mono (xs : List ℕ) (h : i ≤ j) : rank xs i ≤ rank xs j := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [rank,List.filter_cons,decide_eq_true_eq] at *
    split_ifs <;> (try simp only [List.length_cons]) <;> omega

theorem rank_strict (h : i < j) (hi : i ∈ xs) : rank xs i < rank xs j := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp hi with rfl|hi
    · have hm := rank_mono xs h.le
      simp only [rank,List.filter_cons,decide_eq_true_eq,lt_self_iff_false,
        if_false,h,if_true,List.length_cons] at hm ⊢
      omega
    · have ht := ih hi
      simp only [rank,List.filter_cons,decide_eq_true_eq] at ht ⊢
      split_ifs <;> (try simp only [List.length_cons]) <;> omega

theorem rank_lt (hi : i ∈ xs) : rank xs i < xs.length :=
  (rank_strict (Nat.lt_succ_self _) hi).trans_le (List.length_filter_le _ _)

theorem rank_injective (hi : i ∈ xs) (hj : j ∈ xs) (h : rank xs i = rank xs j) : i = j := by
  rcases lt_trichotomy i j with h'|h'|h'
  · exact ((rank_strict h' hi).ne h).elim
  · exact h'
  · exact ((rank_strict h' hj).ne h.symm).elim

def position (k : ℕ) (xs : List ℕ) (i : ℕ) :=
  if i < k then i else k + rank xs i

end FourierSchur.MainSwap

end
end

-- Main Swap Directory
section

/-! Embed the compressed wires in an extension of the original register.
The old first k wires stay fixed. Spare positions in the new register
are mapped to fresh zero wires. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}

def active (k : ℕ) (xs : List ℕ) (i : ℕ) := i < k ∨ i ∈ xs

theorem position_inj (hi : active k xs i) (hj : active k xs j)
    (h : position k xs i = position k xs j) : i = j := by
  unfold position at h
  split_ifs at h with h₁ h₂ h₃
  · exact h
  · omega
  · omega
  · exact rank_injective (hi.resolve_left h₁) (hj.resolve_left h₃) (Nat.add_left_cancel h)

def locate (n k : ℕ) (xs : List ℕ) (j : ℕ) :=
  ∃ i : Fin n, active k xs i.val ∧ position k xs i.val = j

def liftName (n k : ℕ) (xs : List ℕ) (j : Fin m) : Fin (n+m) :=
  if h : locate n k xs j.val then Fin.castAdd m h.choose else Fin.natAdd n j

theorem lift_value (i : Fin n) (j : Fin m) (hi : active k xs i.val)
    (h : position k xs i.val = j.val) :
    liftName n k xs j = Fin.castAdd m i := by
  have hx : locate n k xs j.val := ⟨i,hi,h⟩
  rw [liftName,dif_pos hx]
  exact congrArg (Fin.castAdd m) (Fin.ext
    (position_inj hx.choose_spec.1 hi (hx.choose_spec.2.trans h.symm)))

theorem lift_injective (n k : ℕ) (xs : List ℕ) :
    Function.Injective (liftName (m:=m) n k xs) := by
  intro u v h
  unfold liftName at h
  split_ifs at h with hu hv hv
  · have he := congrArg Fin.val h
    change hu.choose.val = hv.choose.val at he
    exact Fin.ext (hu.choose_spec.2.symm.trans ((congrArg (position k xs) he).trans hv.choose_spec.2))
  · have he := congrArg Fin.val h
    change hu.choose.val = n + v.val at he
    omega
  · have he := congrArg Fin.val h
    change n + u.val = hv.choose.val at he
    omega
  · exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

def embed (U : Circuit n) (k m : ℕ) := place (flat n (k+m)) U

def Indexed (k : ℕ) (U : Circuit n) (e : Layout (n+(k+m)) (k+m) a) : Prop :=
  ∀ g ∈ U, ∀ i : Fin g.active, ∃ j : Fin (k+m),
    e (.inl j) = Fin.castAdd (k+m) (g.wires (.inl i)) ∧
    j.val = position k (names U) (g.wires (.inl i)).val

theorem directory (hk : k ≤ n) (hm : 2*U.length ≤ m) :
    ∃ a, ∃ e : Layout (n+(k+m)) (k+m) a,
      keeps (hk.trans (Nat.le_add_right n (k+m))) e ∧ Indexed k U e := by
  let w : Fin (k+m) ↪ Fin (n+(k+m)) :=
    ⟨liftName n k (names U),lift_injective _ _ _⟩
  obtain ⟨a,e,he⟩ := layout_exists w
  refine ⟨a,e,?_,?_⟩
  · intro i
    rw [he]
    exact lift_value (k:=k) (xs:=names U) (Fin.castLE hk i) (Fin.castAdd m i)
      (.inl i.isLt) (if_pos i.isLt)
  intro g hg i
  let t := g.wires (.inl i)
  have ht : t.val ∈ names U := named g hg i
  have hr : rank (names U) t.val < m := (rank_lt ht).trans_le ((names_length U).trans_le hm)
  have hb : position k (names U) t.val < k+m := by unfold position; split <;> omega
  let j : Fin (k+m) := ⟨_,hb⟩
  exact ⟨j,(he j).trans (lift_value t j (.inr ht) rfl),rfl⟩

theorem covers_embed {e : Layout (n+(k+m)) (k+m) a} (hi : Indexed k U e) :
    covers e (embed U k m) := by
  intro g hg
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  intro i
  obtain ⟨j,hj,_⟩ := hi u hu i
  exact ⟨j,hj⟩

end FourierSchur.MainSwap

end
end

-- Main Swap Rename
section

/-! Read both address fields of each gate, compute ranks by filtering the
whole list, and reissue the original matrix entries on compact addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open Computability EffectiveLibraryBits EffectiveLibraryBinary EffectiveLibraryTime
open TMAdjointGate (Entry large fast_raw)
open TMList SKInput A2TM SmallUniform

theorem rowsLength : Fast (fun r : Rows ℕ => r.vals.length) := by
  have h : Small (fun r : Rows ℕ => r.vals.length) :=
    writes_length (e:=code) (xs:=fun r : Rows ℕ => r.vals) fast_id
  exact h.binary

theorem rank_fast : Fast (fun z : ℕ × Rows ℕ => rank z.2.vals z.1) := by
  let h := fast_id (α:=ℕ × ℕ)
  have hf := TMSearch.fast_filter (p:=fun t : ℕ × ℕ => decide (t.2 < t.1))
    (nat_lt.comp (h.snd.pair h.fst))
  exact rowsLength.comp hf

def addresses (r : Rows Entry) : Rows ℕ :=
  ⟨(r.vals.map fun e => TMParse.wire e.g 0) ++ (r.vals.map fun e => TMParse.wire e.g 1)⟩

theorem addresses_fast : Fast addresses := by
  have h₀ := TMWord.fast_map_each fast_raw.snd.fst
  have h₁ := TMWord.fast_map_each fast_raw.snd.snd.fst
  exact fast_append.comp (h₀.pair h₁)

theorem addresses_eq (S : List (Slot n)) (p : ℕ) :
    (addresses (TMAdjoint.rows S p).2).vals = names (S.map Slot.g) := by
  simp only [addresses,TMAdjoint.rows,names,List.map_map,Function.comp_def]
  rfl

def send (r : ℕ × Rows ℕ) (i : ℕ) := position r.1 r.2.vals i

theorem send_fast : Fast (fun z : (ℕ × Rows ℕ) × ℕ => send z.1 z.2) := by
  have h := fast_id (α:=(ℕ × Rows ℕ) × ℕ)
  have ht := nat_lt.comp (h.snd.pair h.fst.fst)
  have hr := rank_fast.comp (h.snd.pair h.fst.snd)
  have hv := nat_add.comp (h.fst.fst.pair hr)
  have hs := ht.branch h.snd hv
  simp only [decide_eq_true_eq] at hs
  exact hs

def tape (k : ℕ) (r : Rows Entry) :=
  r.vals.flatMap (reroute (send (k,addresses r)))

theorem tape_fast : Fast (fun z : ℕ × Rows Entry => tape z.1 z.2) := by
  have h := fast_id (α:=ℕ × Rows Entry)
  have he := fast_emit (reroute_fast (f:=send) send_fast)
  have ht := he.comp ((h.fst.pair (addresses_fast.comp h.snd)).pair h.snd)
  exact ht

end FourierSchur.MainSwap

end
end

-- Main Swap Compact
section

/-! Trace each ordered one- or two-wire matrix to its new addresses.
Defects with respect to any pair of logical states agree identically. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}

inductive Redirect (f : ℕ → ℕ) : Gate n → Gate m → Prop
  | gate {s d b : ℕ} (h : s = 1 ∨ s = 2) (u : Layout n s d) (v : Layout m s b)
      (A : UnitaryOn s) (hw : ∀ i, (v (.inl i)).val = f (u (.inl i)).val) :
      Redirect f ⟨s,h,d,u,A⟩ ⟨s,h,b,v,A⟩

theorem redirected {e : Layout (n+(k+m)) (k+m) a} (hi : Indexed k U e)
    {g : Gate n} (hg : g ∈ U) {p : Gate (k+m)}
    (hc : Connection e (placeGate (flat n (k+m)) g) p) :
    Redirect (position k (names U)) g p := by
  cases g with
  | mk s h d f A =>
    unfold placeGate at hc
    cases hc with
    | wire _ _ v _ hw =>
      apply Redirect.gate h f v A
      intro i
      obtain ⟨j,hj,he⟩ := hi _ hg i
      have eq : v (.inl i) = j := Sum.inl.inj (e.injective ((hw i).trans hj.symm))
      exact eq ▸ he

theorem redirect_list {e : Layout (n+(k+m)) (k+m) a} (hi : Indexed k U e)
    {P : Circuit n} (hp : ∀ g ∈ P, g ∈ U) (hw : Wiring e (embed P k m) V) :
    List.Forall₂ (Redirect (position k (names U))) P V := by
  induction P generalizing V with
  | nil =>
    cases hw
    exact .nil
  | cons g P ih =>
    cases hw with
    | cons h ht =>
      exact .cons (redirected hi (hp _ List.mem_cons_self) h)
        (ih (fun a ha => hp a (List.mem_cons_of_mem _ ha)) ht)

theorem embed_norm (U : Circuit n) (h : k ≤ n) (m : ℕ) (x y : Space k) :
    ‖defect (embed U k m) (h.trans (Nat.le_add_right n (k+m))) x y‖ =
    ‖defect U h x y‖ := by
  let e := Nat.le_add_right n (k+m)
  have act (v : Space n) : run (embed U k m) (ReachPad e v) = ReachPad e (run U v) := by
    rw [ReachPad_add]
    exact CountLayout.active (flat n (k+m)) U v
  rw [defect,← ReachPad_comp h e,← ReachPad_comp h e,act,← map_sub,LinearIsometry.norm_map]
  rfl

theorem compact (hk : k ≤ n) (hm : 2*U.length ≤ m) :
    ∃ V : Circuit (k+m),
      List.Forall₂ (Redirect (position k (names U))) U V ∧
      ∀ x y : Space k, ‖run V (clean k m x) - clean k m y‖ = ‖defect U hk x y‖ := by
  obtain ⟨a,e,he,hi⟩ := directory hk hm
  obtain ⟨V,hV⟩ := trim (covers_embed hi)
  exact ⟨V,redirect_list hi (fun _ h => h) hV,
    fun x y => (hV.defect_norm he x y).trans (embed_norm U hk m x y)⟩

end FourierSchur.MainSwap

end
end

-- Main Swap Records
section

/-! Soundness of the rank-address gate stream, for every requested precision. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open Computability EffectiveLibraryBits EffectiveLibraryBinary EffectiveLibraryTime
open TMAdjointGate (Entry large fast_raw)
open TMList SKInput A2TM SmallUniform
variable {p : ℕ} {f : ℕ → ℕ}

theorem record_redirect (s : Slot n) (u : Gate m) (h : Redirect f s.g u) :
    Describes p u (reroute f (TMAdjoint.packet s p)) := by
  rcases s with ⟨g,R,ha⟩
  change Redirect f g u at h
  cases h with
  | @gate t d b ht old new A hw =>
    let u : Gate m := ⟨t,ht,b,new,A⟩
    let g : Gate n := ⟨t,ht,d,old,A⟩
    have he (i : ℕ) (hi : i < t) : TMParse.wire u i = f (TMParse.wire g i) := by
      rw [show TMParse.wire u i = (new (.inl ⟨i,hi⟩)).val from TMParse.wire_valid u ⟨i,hi⟩,
        show TMParse.wire g i = (old (.inl ⟨i,hi⟩)).val from TMParse.wire_valid g ⟨i,hi⟩]
      exact hw _
    refine ⟨R p,ha p,?_⟩
    change (if decide (t = 2) then [Γ'.bra] ++ unsigned 2 ++
      (unsigned (f (TMParse.wire g 0)) ++ unsigned (f (TMParse.wire g 1)))
      else [Γ'.bra] ++ unsigned 1 ++ unsigned (f (TMParse.wire g 0))) ++
      code (R p) ++ [Γ'.ket] = record u (R p)
    rw [TMMatrix.record_eq]
    rcases ht with h|h
    · rw [if_neg (by simp [h]),(TMParse.one_heading u h).1,he 0 (by omega)]
    · rw [if_pos (by simp [h]),TMParse.two_heading u h,he 0 (by omega),he 1 (by omega)]

theorem records (S : List (Slot n)) (p : ℕ) {P : Circuit m}
    (h : List.Forall₂ (Redirect f) (S.map Slot.g) P) :
    List.Forall₂ (Describes p) P ((TMAdjoint.rows S p).2.vals.map (reroute f)) := by
  induction S generalizing P with
  | nil => cases h; exact .nil
  | cons s S ih =>
    cases h with
    | cons hg hr => exact .cons (record_redirect s _ hg) (ih hr)

theorem tape_sound (S : List (Slot n)) (p : ℕ) {U : Circuit m} (k : ℕ)
    (h : List.Forall₂ (Redirect (position k (names (S.map Slot.g)))) (S.map Slot.g) U) :
    ∃ ts : List Tape, List.Forall₂ (Describes p) U ts ∧
      unsigned m ++ tape k (TMAdjoint.rows S p).2 = unsigned m ++ ts.flatten := by
  refine ⟨_,records S p h,?_⟩
  unfold tape send
  simp only [List.flatMap_def,addresses_eq]

end FourierSchur.MainSwap

end
end

-- Main Swap Machine
section

/-! A family with an arbitrary auxiliary width is normalized to a chosen
binary-computable width without changing a gate or any clean-state defect. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open Computability EffectiveLibraryBits EffectiveLibraryBinary EffectiveLibraryTime
open TMAdjointGate (Entry large fast_raw)
open TMList SKInput A2TM SmallUniform
open SmallEraseTM (parameters)
open TMPlaceCore (fast_unsigned)
variable {w u v : ℕ → ℕ} {C : ∀ x, Circuit (w x)} {D : ∀ x, Circuit (u x)}

theorem translated_uniform (hC : Generation.Uniform parameters w C)
    (hu : Fast u) (hv : Fast v)
    (h : ∀ x, List.Forall₂ (Redirect (position (v x) (names (C x)))) (C x) (D x)) :
    Generation.Uniform parameters u D := by
  obtain ⟨S,hS,hx⟩ := SKInput.input C hC
  have hi := TMParse.split_writes (N:=fun q : ℕ × ℕ => w q.1)
    (fun q => S q.1) Prod.snd hx
  have ht : Writes (charge parameters C) (query parameters)
      (fun q => code (TMAdjoint.rows (S q.1) q.2)) :=
    TMList.writes_congr hi (fun _ => TMAdjoint.code_rows _ _)
  have hb := (fast_id (α:=ℕ × Rows Entry)).snd.apply
    (u:=fun q : ℕ × ℕ => TMAdjoint.rows (S q.1) q.2) ht
  have hq := binary_k C
  have h₀ := (fast_unsigned.comp hu).apply (u:=Prod.fst) hq
  have ha := EffectiveLibraryInteger.tuple (f:=fun q : ℕ × ℕ => v q.1)
    (g:=fun q => (TMAdjoint.rows (S q.1) q.2).2) (hv.apply (u:=Prod.fst) hq) hb
  have hs := tape_fast.apply
    (u:=fun q : ℕ × ℕ => (v q.1,(TMAdjoint.rows (S q.1) q.2).2)) ha
  have eq : charge parameters D = charge parameters C := by
    funext t
    rw [charge,charge,(List.Forall₂.length_eq (h t.1))]
  apply (uniform_iff _ _).mpr
  rw [eq]
  refine ⟨_,h₀.append hs,?_⟩
  intro t
  apply tape_sound (S t.1) t.2 (v t.1)
  rw [hS]
  exact h t.1

theorem compact_uniform (hC : Generation.Uniform parameters w C)
    (hv : Fast v) (hu : Fast u)
    (hw : ∀ x, v x ≤ w x) (hm : ∀ x, 2*(C x).length ≤ u x) :
    let z := fun x => v x + u x
    ∃ D : ∀ x, Circuit (z x), Fast z ∧ Generation.Uniform parameters z D ∧
      Generation.Uniform parameters z (fun x => dagger (D x)) ∧
      ∀ x, (D x).length = (C x).length ∧
        ∀ y t : Space (v x), ‖defect (D x) (Nat.le_add_right _ _) y t‖ =
          ‖defect (C x) (hw x) y t‖ := by
  intro z
  choose D hD he using fun x => compact (hw x) (hm x)
  have hz : Fast z := nat_add.comp (hv.pair hu)
  have hd := translated_uniform hC hz hv hD
  refine ⟨D,hz,hd,TMAdjoint.uniform_dagger hd,?_⟩
  intro x
  refine ⟨(List.Forall₂.length_eq (hD x)).symm,?_⟩
  intro y t
  rw [defect,ReachPad_add]
  exact he x y t

end FourierSchur.MainSwap

end
end

-- Main Swap Idle
section

/-! Pay explicitly for expanding a binary precision index into the binary
reciprocal 4^T. Two NOT gates cancel exactly, including global phase. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open Computability EffectiveLibraryBits EffectiveLibraryBinary EffectiveLibraryTime
open TMAdjointGate (Entry large fast_raw)
open TMList SKInput A2TM SmallUniform
open Toffoli SmallEraseTM NandCompiler
open TMPlaceCore (fast_unsigned)
variable {w J F : ℕ → ℕ} {C : ∀ x, Circuit (w x)}

def clockPad (h : 0 < n) (t : ℕ) : Circuit n := List.replicate (2*t) (bitNot ⟨0,h⟩)

theorem clockPad_length (h : 0 < n) (t : ℕ) : (clockPad h t).length = 2*t :=
  List.length_replicate

theorem clockPad_run (h : 0 < n) (t : ℕ) (v : Space n) : run (clockPad h t) v = v := by
  rw [← NandCompiler.expand v,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  congr 1
  induction t with
  | zero => rfl
  | succ t ih =>
    have he : clockPad h (t+1) = clockPad h t ++
        [bitNot ⟨0,h⟩] ++ [bitNot ⟨0,h⟩] := by
      rw [clockPad,clockPad,mul_add,mul_one,List.replicate_add,List.append_assoc]
      rfl
    rw [he,run_append,run_append,ih,not_run,not_run,flip_twice]

theorem clockPad_describes :
    ∃ f : Ix × Ix → Tape, Fast f ∧
      ∀ n : ℕ, ∀ h : 0 < n, ∀ t p : ℕ, Stream p (clockPad h t) (f (⟨t⟩,⟨p⟩)) := by
  obtain ⟨A,hA,he⟩ := print_perm (flipPerm (0 : Fin 1))
  have h := fast_id (α:=Ix × Ix)
  have hl := ((Small.const 2).mul (Small.of_fast h.fst)).digits
  have hr := fast_recordOne (fast_const 0) (hA.comp h.snd)
  have ht := TMPlaceCore.replicate hl hr
  simp only [List.length_replicate] at ht
  refine ⟨_,ht,?_⟩
  intro n hn t p
  let r := recordOne 0 (A ⟨p⟩)
  have hy : Describes p (bitNot ⟨0,hn⟩) r := describe_not _ _ (he ⟨p⟩)
  have hm (m : ℕ) : Stream p (List.replicate m (bitNot ⟨0,hn⟩)) (List.replicate m r).flatten := by
    induction m with
    | zero => exact Stream.empty _ _
    | succ m ih =>
      rw [List.replicate_succ,List.replicate_succ,List.flatten_cons]
      exact Stream.cons hy ih
  exact hm (2*t)

end FourierSchur.MainSwap

end
end

-- Main Swap Clock
section

/-! Binary precision requests to a printer specified at reciprocal accuracy.
Generating 4^T takes time polynomial in T. The extra 2T gates pay for this
operation even when the original printer returns very few gates. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open Computability EffectiveLibraryBits EffectiveLibraryBinary EffectiveLibraryTime
open TMAdjointGate (Entry large fast_raw)
open TMList SKInput A2TM SmallUniform
open Toffoli SmallEraseTM NandCompiler
open TMPlaceCore (fast_unsigned)
variable {w J F : ℕ → ℕ} {C : ∀ x, Circuit (w x)}

def key (a t : ℕ) := Nat.pair a (2^(2*t))

theorem key_fast : Fast (fun z : ℕ × Ix => key z.1 z.2.val) := by
  have h := fast_id (α:=ℕ × Ix)
  have ht := A2TMSqrt.power ((Small.const 2).mul (Small.of_fast h.snd))
  have hk := TMPair.pair.comp (h.fst.pair ht)
  exact hk

def paid (C : ∀ z, Circuit (w z)) (F J : ℕ → ℕ)
    (hn : ∀ z, 0 < w (key (F z) (J z))) (z : ℕ) :=
  C (key (F z) (J z)) ++ clockPad (hn z) (J z)

theorem paid_print (hC : Generation.Uniform parameters w C) (hF : Fast F) (hJ : Fast J)
    (hn : ∀ z, 0 < w (key (F z) (J z))) :
    Generation.Uniform parameters (fun z => w (key (F z) (J z))) (paid C F J hn) := by
  let D := paid C F J hn
  let K := fun z => key (F z) (J z)
  obtain ⟨L,hL,hW⟩ := SKInput.input C hC
  have hu := unary_budget D hJ (by
    intro x
    rw [show D x = C (K x) ++ clockPad (hn x) (J x) by rfl,List.length_append,clockPad_length]
    omega)
  have hp := (fast_id (α:=Ix × Ix)).snd.apply
    (u:=SmallEraseTM.input) (parse D)
  have hk := EffectiveLibraryInteger.tuple (f:=fun t : ℕ × ℕ => F t.1)
    (g:=fun t => Ix.mk (J t.1)) (hF.apply (u:=Prod.fst) (binary_k D)) hu
  have hi := key_fast.apply (u:=fun t : ℕ × ℕ => (F t.1,Ix.mk (J t.1))) hk
  have hc (t : ℕ × ℕ) : (C (K t.1)).length ≤ charge parameters D t := by
    unfold charge
    rw [show D t.1 = C (K t.1) ++ clockPad (hn t.1) (J t.1) by rfl,List.length_append]
    omega
  have hr := TMRequestTable.row (params:=parameters) (C:=C)
    (i:=fun t : ℕ × ℕ => K t.1) (p:=Prod.snd) L hW hi hp hc
  have ha := EffectiveLibraryInteger.tuple (f:=fun t : ℕ × ℕ => Ix.mk (J t.1))
    (g:=fun t => Ix.mk t.2) hu hp
  obtain ⟨f,hf,h⟩ := clockPad_describes
  have hy := hf.apply (u:=fun t : ℕ × ℕ => (Ix.mk (J t.1),Ix.mk t.2)) ha
  apply (uniform_iff parameters D).mpr
  refine ⟨_,hr.append hy,?_⟩
  intro t
  obtain ⟨ts,hs,he⟩ := (slot_stream (L (K t.1)) t.2).append (h _ (hn t.1) (J t.1) t.2)
  rw [hL] at hs
  exact ⟨ts,hs,by rw [description,List.append_assoc]; exact congrArg (unsigned _ ++ ·) he⟩

end FourierSchur.MainSwap

end
end

-- Exterior Tint
section

/-! The exact high-bit phase of the ordinary and conjugate letter
matrices is a positive sequence of at most seven fixed quarter turns. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint
open Model Model.Generation NandCompiler HaarLoops
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

def times (dual : Bool) (u : Fin 4) := if dual then 4-u.val else 4+u.val

theorem times_range (dual : Bool) (u : Fin 4) :
    1 ≤ times dual u ∧ times dual u ≤ 7 := by unfold times; split <;> omega

theorem times_factor (dual : Bool) (u : Fin 4) :
    Complex.I^times dual u = if dual then star (turn u) else turn u := by
  rw [turn_eq]
  cases dual <;> fin_cases u <;> norm_num [times,star_pow,pow_succ,Complex.I_mul_I]

def flashes (n m : ℕ) : Circuit (n+1) :=
  List.replicate m (turnI (Fin.last n))

theorem flashes_at (m : ℕ) (x : Bits (n+1)) (v : Space (n+1)) :
    run (flashes n m) v x = (if x (Fin.last n) then Complex.I^m else 1)*v x := by
  induction m generalizing v with
  | zero => simp [flashes,run]
  | succ m ih =>
    rw [flashes,List.replicate_succ,run,LinearIsometryEquiv.trans_apply]
    rw [show List.replicate m _ = flashes n m from rfl,ih]
    rw [turnI,DyadicFlag.sign_at]
    split <;> simp [*,pow_succ,mul_assoc]

theorem set_bit (x : Alphabet (2^p) (2^w)) :
    Ma.atLetter (letterIndex x) (Fin.last (p+w)) = decide (x.1 = 1) := by
  rw [Ma.atLetter,Function.comp_apply,LabelRankBits.code_fin]
  change (x.2.2.val + 2^w*x.2.1.val + (2^p*2^w)*x.1.val).testBit (p+w) = _
  have h : x.2.2.val + 2^w*x.2.1.val < 2^p*2^w := by
    exact (finProdFinEquiv x.2).isLt
  rw [Nat.testBit_eq_decide_div_mod_eq,pow_add,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt h,zero_add,Nat.mod_eq_of_lt x.1.isLt]
  exact decide_eq_decide.mpr ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩

def choice (v : Choice) : HaarDynamics.PulseChoice := (v.1,v.2.1,false,false)

theorem phase_row (hg : ∃ b : ℕ, g = 2^b) (v : Choice) (x y : Alphabet g r) :
    (mix r hg v).val (letterIndex y) (letterIndex x) =
      (if y.1 = 1 then turn v.2.2 else 1) *
      (HaarDynamics.chosen r hg false (choice v)).change.val (letterIndex y) (letterIndex x) := by
  rw [ExteriorFlow.mix_entry,ExteriorFlow.basis_entry hg]
  have h := PaddedPhysical.chosen_blocks hg false v.1 v.2.1 false false
    (ExteriorFlow.split y) (ExteriorFlow.split x)
  have he (z : Alphabet g r) : PaddedPhysical.full g r (ExteriorFlow.split z) = letterIndex z := by
    exact congrArg HaarLoops.letterIndex ((PaddedPhysical.sums g r).apply_symm_apply z)
  rw [he,he] at h
  rw [choice,h]
  rcases y with ⟨a,y⟩
  rcases x with ⟨b,x⟩
  fin_cases a <;> fin_cases b <;> cases hv : v.2.1 <;>
    simp [ExteriorFlow.letterM,ExteriorFlow.split,ExteriorPulse.D,FockBasis.M₁,FockBasis.M₂,
      Matrix.fromBlocks_multiply,hv]

end FourierSchur.ExteriorTint

end
end

-- Exterior Tint Word
section

/-! Exact tensor action at consecutive, arithmetically addressed letters. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint
open Model Model.Generation NandCompiler HaarLoops
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state_at)
open HighestWeight (powerMatrix)
open HaarPair (secondUnitary)

def letter (p w : ℕ) (rev : Bool) (v : Choice) : Circuit (p+w+1) :=
  Ma.letter p w v.2.1 ++ flashes (p+w) (times rev v.2.2)

def matrix (p w : ℕ) (rev : Bool) (v : Choice) :=
  secondUnitary (mix (2^w) (g:=2^p) ⟨p,rfl⟩ v) rev

theorem letter_entry (rev : Bool) (v : Choice) (x y : Ma.alphabet p w) :
    run (letter p w rev v) (ket (Ma.atLetter x)) (Ma.atLetter y) =
      matrix p w rev v y x := by
  obtain ⟨x,rfl⟩ := (HaarExpand.alphabet (2^p) (2^w)).surjective x
  obtain ⟨y,rfl⟩ := (HaarExpand.alphabet (2^p) (2^w)).surjective y
  rw [HaarExpand.alphabet_apply,HaarExpand.alphabet_apply,letter,run_append,flashes_at,set_bit]
  have h := Ma.matrix false (choice v) (HaarLoops.letterIndex x) (HaarLoops.letterIndex y)
  simp only [choice] at h
  rw [h,times_factor,matrix,secondUnitary]
  cases rev
  · simp only [Bool.false_eq_true,if_false,decide_eq_true_eq]
    exact (phase_row ⟨p,rfl⟩ v x y).symm
  simp only [if_true,Haar.bar_eq,phase_row,star_mul',apply_ite star,star_one,
    PulseGrid.chosen_real,decide_eq_true_eq,choice]

def colors (k p w m : ℕ) : Circuit (raw k p w) :=
  bank (fun _ : Fin k => flashes (p+w) m)

def word (k p w : ℕ) (rev : Bool) (v : Choice) : Circuit (raw k p w) :=
  Ma.gates k p w v.2.1 ++ colors k p w (times rev v.2.2)

theorem colors_length (k p w m : ℕ) : (colors k p w m).length = k*m := by
  have he : (flashes (p+w) m).length = m := List.length_replicate
  have h := length_bank (fun _ : Fin k => flashes (p+w) m) (fun _ => ⟨he.ge,he.le⟩)
  exact le_antisymm h.2 h.1

theorem word_length (k p w : ℕ) (rev : Bool) (v : Choice) :
    (word k p w rev v).length = k*((if v.2.1 then p else 1)+times rev v.2.2) := by
  rw [word,List.length_append,Ma.count,colors_length,mul_add]

theorem word_entry (rev : Bool) (v : Choice) (x y : Source p w k) :
    run (word k p w rev v) (ket (plain x)) (plain y) = powerMatrix k (matrix p w rev v) y x := by
  erw [← OriginalAlphabet.product_ket (Hot.rows k (p+w+1)) (plain x),
    word,run_append,Ma.gates,colors,run_bank,run_bank,state_at]
  have h (i : Fin k) := letter_entry rev v (x i) (y i)
  simp only [letter,run_append] at h
  simp only [Ma.atLetter_read,h,powerMatrix,Matrix.of_apply,Branching.tensorPower]

theorem word_apply (rev : Bool) (v : Choice) (x : Source p w k) :
    run (word k p w rev v) (ket (plain x)) =
      ∑ y : Source p w k, powerMatrix k (matrix p w rev v) y x • ket (plain y) := by
  apply PiLp.ext
  intro b
  obtain ⟨y,rfl⟩ : ∃ y : Source p w k, plain y = b :=
    ⟨axis k p w b,Unpack.plain_axis b⟩
  rw [word_entry,BinaryQFT.sum_at]
  simp only [PiLp.smul_apply,smul_eq_mul,ket]
  simp [Ma.plain_inj.eq_iff]

end FourierSchur.ExteriorTint

end
end

-- Exterior Tint Print
section

/-! Exact phase records printed using arithmetic wire addresses, including
the empty word. Only the set wire enters a quarter-turn record. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint
open Model Model.Generation NandCompiler HaarLoops
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open A2TM EffectiveLibraryBits EffectiveLibraryTime
open Control (placeGate place)
open Hot (rows rows_at bankLayout)
open SmallEraseTM (Stream parameters recordOne fast_recordOne fast_range)
open DigitalPulse.Edge.Series.Tests (printI localI)
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallUniform (binary_k unary_budget)
open EffectiveLibraryInteger (tuple)
open TMPlaceCore (fast_unsigned)
variable {S P W M : ℕ → ℕ}

def one (n : ℕ) (i : Fin k) :=
  placeGate (bankLayout (rows k (n+1)) i) (turnI (Fin.last n))

theorem printed_one (n : ℕ) (i : Fin k) (A : Numerators 1) {d : ℕ} (h : Accurate localI A d) :
    Describes d (one n i) (recordOne (n + (n+1)*i.val) A) := by
  have hw : TMParse.wire (one n i) 0 = n+(n+1)*i.val := by
    change (bankLayout (rows k (n+1)) i
      (.inl (BinaryQFT.localLayout (BinaryQFT.oneWire (Fin.last n)) (.inl 0)))).val = _
    rw [BinaryQFT.layout_active]
    exact rows_at i (Fin.last n)
  refine ⟨A,h,?_⟩
  rw [TMMatrix.record_eq (one n i) A,(TMParse.one_heading (one n i) rfl).1,hw]
  rfl

def row (n m i : ℕ) (A : Numerators 1) :=
  (List.range m).flatMap (fun _ => recordOne (n+(n+1)*i) A)

theorem printed_row (n m : ℕ) (i : Fin k) (A : Numerators 1) {d : ℕ} (h : Accurate localI A d) :
    Stream d (place (bankLayout (rows k (n+1)) i) (flashes n m)) (row n m i.val A) := by
  have he : place (bankLayout (rows k (n+1)) i) (flashes n m) =
      (List.range m).flatMap fun _ => [one n i] := by
    simp only [flashes,place,List.map_replicate]
    change List.replicate m (one n i) = _
    induction m with
    | zero => rfl
    | succ m ih => rw [List.range_succ,List.flatMap_append,← ih,List.replicate_succ']; rfl
  rw [he]
  exact Hot.stream_list _ _ _ (fun _ => Stream.single (printed_one _ _ _ h))

def tape (k n m : ℕ) (A : Numerators 1) :=
  (List.range k).flatMap (fun i => row n m i A)

theorem printed_tape (k p w m : ℕ) (A : Numerators 1) {d : ℕ} (h : Accurate localI A d) :
    Stream d (colors k p w m) (tape k (p+w) m A) :=
  Hot.stream_range (fun i : Fin k =>
      place (bankLayout (rows k (p+w+1)) i) (flashes (p+w) m))
    (fun i => row (p+w) m i A) (fun i => printed_row _ _ i _ h)

abbrev Query := Ix × ℕ × Ix × Ix

def text (A : Ix → Numerators 1) (q : Query) :=
  tape q.1.val q.2.1 q.2.2.1.val (A q.2.2.2)

theorem quick {A : Ix → Numerators 1} (ha : Fast A) : Fast (text A) := by
  have h := fast_id (α:=Query)
  apply fast_range (Small.of_fast h.fst) (fun x i => row x.2.1 x.2.2.1.val i (A x.2.2.2))
  have h' := fast_id (α:=Query × Ix)
  apply fast_range (Small.of_fast h'.fst.snd.snd.fst) (fun x _ =>
    recordOne (x.1.2.1+(x.1.2.1+1)*x.2.val) (A x.1.2.2.2))
  have hn := h'.fst.snd.fst
  exact (fast_recordOne (fadd hn (fmul (fadd hn (fast_const 1)) (Small.of_fast h'.snd).binary))
      (ha.comp h'.fst.snd.snd.snd)).comp (fast_id (α:=(Query × Ix) × Ix)).fst

end FourierSchur.ExteriorTint

end
end

-- Exterior Tint Machine
section

/-! The input to the phase printer is the original binary request. It
only unpacks loop lengths that are bounded by the printed transcript. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint
open Model Model.Generation NandCompiler HaarLoops
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open A2TM EffectiveLibraryBits EffectiveLibraryTime
open Control (placeGate place)
open Hot (rows rows_at bankLayout)
open SmallEraseTM (Stream parameters recordOne fast_recordOne fast_range)
open DigitalPulse.Edge.Series.Tests (printI localI)
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallUniform (binary_k unary_budget)
open EffectiveLibraryInteger (tuple)
open TMPlaceCore (fast_unsigned)
variable {S P W M : ℕ → ℕ}

def item (S P W M : ℕ → ℕ) (q : ℕ × ℕ) : Query :=
  (⟨S q.1⟩,P q.1+W q.1,⟨M q.1⟩,⟨q.2⟩)

theorem colors_uniform (hs : Fast S) (hp : Fast P) (hw : Fast W) (hm : Fast M)
    (hm₁ : ∀ z, 1 ≤ M z) (hm₂ : ∀ z, M z ≤ 7) :
    Uniform parameters (fun z => raw (S z) (P z) (W z))
      (fun z => colors (S z) (P z) (W z) (M z)) := by
  obtain ⟨A,ha,he⟩ := printI
  let U := fun z => colors (S z) (P z) (W z) (M z)
  have ht := binary_k U
  have h₁ := unary_budget U hs (fun z => by
    rw [show (U z).length = S z * M z from colors_length _ _ _ _]
    exact Nat.le_mul_of_pos_right _ (hm₁ z))
  have h₂ : Fast (fun z => Ix.mk (M z)) := SmallUniform.small_of_cap hm (Small.const 7) hm₂
  have h₃ := (fast_id (α:=Ix × Ix)).snd.apply (u:=SmallEraseTM.input) (SmallEraseTM.parse U)
  have hi : Writes (EffectiveLibraryTime.charge parameters U) (query parameters)
      (fun q => EffectiveLibraryBits.code (item S P W M q)) :=
    tuple h₁ (tuple ((fadd hp hw).apply (u:=Prod.fst) ht)
      (tuple (h₂.apply (u:=Prod.fst) ht) h₃))
  have hsize := (fast_unsigned.comp (fmul hs (fadd (fadd hp hw) (fast_const 1)))).apply
    (u:=Prod.fst) ht
  apply (uniform_iff parameters U).mpr
  refine ⟨_,hsize.append ((quick ha).apply (u:=item S P W M) hi),?_⟩
  intro q
  obtain ⟨s,hs,hs'⟩ := printed_tape (S q.1) (P q.1) (W q.1) (M q.1)
    (A ⟨q.2⟩) (he ⟨q.2⟩)
  exact ⟨s,hs,congrArg (fun t => unsigned (raw (S q.1) (P q.1) (W q.1)) ++ t) hs'⟩

variable {rev : ℕ → Bool} {v : ℕ → Choice}

theorem word_uniform (hs : Fast S) (hp : Fast P) (hw : Fast W) (hr : Fast rev)
    (ha : Fast (fun z => (v z).2.1)) (hu : Fast (fun z => (v z).2.2.val)) :
    Uniform parameters (fun z => raw (S z) (P z) (W z))
      (fun z => word (S z) (P z) (W z) (rev z) (v z)) := by
  refine TMAdjoint.uniform_append (Ma.Print.uniform hs hp hw ha) (colors_uniform hs hp hw
    (M:=fun z => times (rev z) (v z).2.2) ?_ (fun z => (times_range _ _).1)
    (fun z => (times_range _ _).2))
  exact hr.branch (EffectiveLibraryBinary.nat_sub.comp ((fast_const 4).pair hu))
    (fadd (fast_const 4) hu)

end FourierSchur.ExteriorTint

end
end

-- Exterior Tint Data
section

/-! Applying the printed change on the chosen word. Input amplitudes
need not be separable across the two words. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint
open Model Model.Generation NandCompiler HaarLoops
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open Control (place flat)
open GridFlagAux (turn pack_turn)
open ShuffleLift (slot slot_ket slot_run)
open HaarTail (PairWords routeBasis)
open ExteriorHaar (routing)
open HighestWeight (powerMatrix powerMatrix_one)
open Finset (sum_congr sum_comm)

abbrev width (k l p w : ℕ) := raw k p w + raw l p w

def data (k l p w : ℕ) (dual : Bool) (v : Choice) : Circuit (width k l p w) :=
  let e := flat (raw k p w) (raw l p w)
  if v.1 then place (GridFlagAux.turn e) (word l p w dual v)
  else place e (word k p w false v)

theorem data_length (k l p w : ℕ) (dual : Bool) (v : Choice) :
    (data k l p w dual v).length =
      (if v.1 then l else k)*((if v.2.1 then p else 1) + times (v.1 && dual) v.2.2) := by
  cases h : v.1 <;> simp only [data,h,if_true,if_false,Bool.false_eq_true,Control.place_length,
    word_length,Bool.false_and,Bool.true_and]

def encode (x : PairWords k l (2^p) (2^w)) : Bits (width k l p w) :=
  join (plain x.1) (plain x.2)

theorem encode_inj : Function.Injective (@encode k l p w) := by
  intro x y h
  have e := congrArg (Model.splitBits (flat (raw k p w) (raw l p w))) h
  simp only [encode,join,Control.flat,Equiv.apply_symm_apply] at e
  exact Prod.ext (Ma.plain_inj (congrArg (fun z => z.2) e)) (Ma.plain_inj (congrArg Sigma.fst e))

theorem left_entry (v : Choice) (hv : v.1 = false) (dual : Bool)
    (x : Source p w k) (y : Source p w l) :
    run (data k l p w dual v) (ket (encode (x,y))) =
      ∑ z : Source p w k, powerMatrix k (matrix p w false v) z x • ket (encode (z,y)) := by
  let e := flat (raw k p w) (raw l p w)
  have he (u : Source p w k) : ket (encode (u,y)) = slot e (plain y) (ket (plain u)) :=
    (slot_ket _ _ _).symm
  simp only [data,hv,Bool.false_eq_true,if_false,he]
  rw [slot_run,word_apply,map_sum]
  simp only [map_smul,e]

theorem right_entry (v : Choice) (hv : v.1 = true) (dual : Bool)
    (x : Source p w k) (y : Source p w l) :
    run (data k l p w dual v) (ket (encode (x,y))) =
      ∑ z : Source p w l, powerMatrix l (matrix p w dual v) z y • ket (encode (x,z)) := by
  let e := flat (raw k p w) (raw l p w)
  have he (u : Source p w l) :
      ket (encode (x,u)) = slot (GridFlagAux.turn e) (plain x) (ket (plain u)) := by
    rw [slot_ket,pack_turn]
    rfl
  simp only [data,hv,if_true,he]
  rw [slot_run,word_apply,map_sum]
  simp only [map_smul,e]

def amplitudes (x : States k l (2^p) (2^w)) : Space (width k l p w) :=
  ∑ z, x.val z • ket (encode z)

theorem amplitudes_norm (x : States k l (2^p) (2^w)) :
    ‖amplitudes x‖ = ‖x‖ := ShuffleLift.norm_basis _ encode_inj _

end FourierSchur.ExteriorTint

end
end

-- Exterior Tint Action
section

/-! Exact conjugation on the two-word physical register. The inactive
word is retained and the second word uses the conjugate when dual. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint
open Model Model.Generation NandCompiler HaarLoops
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open Control (place flat)
open GridFlagAux (turn pack_turn)
open ShuffleLift (slot slot_ket slot_run)
open HaarTail (PairWords routeBasis)
open ExteriorHaar (routing)
open HighestWeight (powerMatrix powerMatrix_one)
open Finset (sum_congr sum_comm)

def basis (p w : ℕ) (dual : Bool) (v : Choice) :=
  routing (2^w) (g:=2^p) ⟨p,rfl⟩ dual v

def left (p w : ℕ) (v : Choice) : Haar.Mat (2*((2^p)*(2^w))) :=
  if v.1 then 1 else matrix p w false v

def right (p w : ℕ) (dual : Bool) (v : Choice) : Haar.Mat (2*((2^p)*(2^w))) :=
  if v.1 then matrix p w dual v else 1

theorem pair_entry (dual : Bool) (v : Choice) (x : PairWords k l (2^p) (2^w)) :
    run (data k l p w dual v) (ket (encode x)) =
      ∑ y : PairWords k l (2^p) (2^w), (powerMatrix k (left p w v) y.1 x.1 *
        powerMatrix l (right p w dual v) y.2 x.2) • ket (encode y) := by
  obtain ⟨x,y⟩ := x
  cases h : v.1
  · rw [left_entry v h,Fintype.sum_prod_type]
    simp only [left,right,h,Bool.false_eq_true,if_false,powerMatrix_one,Matrix.one_apply,
      mul_ite,mul_zero,mul_one,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  · rw [right_entry v h,Fintype.sum_prod_type_right]
    simp only [left,right,h,if_true,powerMatrix_one,Matrix.one_apply,ite_mul,one_mul,
      zero_mul,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ]

theorem data_run (dual : Bool) (v : Choice) (x : States k l (2^p) (2^w)) :
    run (data k l p w dual v) (amplitudes x) =
    amplitudes (routeBasis k l (basis p w dual v) x) := by
  unfold amplitudes
  rw [map_sum]
  simp only [map_smul,pair_entry,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  change _ = HaarPair.changeLeft (left p w v) (HaarPair.changeRight (right p w dual v) x.val)
    y • ket (encode y)
  rw [PulseGrid.paired_amplitude,Finset.sum_smul]
  exact sum_congr rfl fun z _ => congrArg (· • ket (encode y)) (mul_comm _ _)

theorem data_inverse (dual : Bool) (v : Choice) (x : States k l (2^p) (2^w)) :
    run (dagger (data k l p w dual v)) (amplitudes x) =
    amplitudes (PulseGrid.backBasis k l (basis p w dual v) x) := by
  have h := data_run dual v (PulseGrid.backBasis k l (basis p w dual v) x)
  rw [PulseGrid.route_back] at h
  rw [← h,run_dagger]
  exact LinearIsometryEquiv.symm_apply_apply _ _

end FourierSchur.ExteriorTint

end
end
