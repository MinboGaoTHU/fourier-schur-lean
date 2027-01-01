import FourierSchur.CircuitAssembly.Horner
import FourierSchur.Workspace.Rate

-- Main Horner Compact
section

/-! # Uniform physical implementation with quadratic workspace of the middle shear of Algorithm 8.1 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner.Compact
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM SmallUniform MainShear
open MainShearEnd (modes widthAll)
open TensorCall (Header state Sample controlled)
open ShearEndJoint (State operator)
open ShearGatesWords (Block)
open ShearGatesBudget (parameter)
open BitCircuit (width)
open TensorPad (T)
open scoped Classical ShearGatesPhysical
variable {a p κ t b L d : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}

open MainCount (Driver)
open LinearOccupationSort (bits)

open MainShearEnd.Compact (circuit)
open ElementarySize (IsPolynomial)
open ShearEndEncoder (threshold)
variable {A c R : ℝ}

def shearWidth (F : MainSpace.Family τ) (D : Driver) (ha : 2≤a) (hp : 0<p) (hk : 2≤κ) (L d : ℕ) :=
  frameWidth L a p κ (MainShearEnd.scratch D a κ) (MainShearEnd.Compact.extra F (dim_pos ha) hp hk d)

def shear (F : MainSpace.Family τ) (D : Driver) (ha : 2≤a) (hp : 0<p) (hk : 2≤κ) (L d : ℕ) :
    Circuit (shearWidth F D ha hp hk L d) :=
  framed ha L (circuit F D (dim_pos ha) hp hk d)

attribute [local irreducible] MainShearEnd.encode MainShearEnd.scratch MainTensor.shearAction framed TensorCall.state MainShearEnd.Compact.extra MainShearEnd.Compact.circuit
theorem shear_ok [NeZero L] (F : MainSpace.Family τ) (D : Driver) (ha : 2≤a) (hp : 0<p) (hk : 2≤κ)
    (d : ℕ) (hl : L≤a^2) (hA : 0≤A) (hL : 1≤R) (hn : (a:ℝ)≤Real.exp (c*R))
    (he : threshold A c * R ≤ (κ:ℝ)) :
    MainTensor.shearAction L p d ha (shear F D ha hp hk L d) (Real.exp (-A*R)) := by
  letI : NeZero a := ⟨(dim_pos ha).ne'⟩
  delta shear shearWidth
  refine framed_ok (L:=L) (d:=d) (ε:=Real.exp (-A*R)) (p:=p) (κ:=κ) (t:=MainShearEnd.scratch D a κ)
    (b:=MainShearEnd.Compact.extra F (dim_pos ha) hp hk d) ha hl (circuit F D (dim_pos ha) hp hk d) ?_
  intro w
  have h := MainShearEnd.Compact.lemma_E_3 F D (dim_pos ha) hp hk d hl hA hL hn he w.U
    (state ha w.weight w.src) (TensorCall.state_norm ha w.weight w.src w.norm)
    (TensorCall.state_promise ha w)
  rw [TensorCall.state_operator ha w] at h
  exact h

theorem shear_cost (F : MainSpace.Family τ) (D : Driver) (hτ : Rank.omega < τ) :
    ∃ P, IsPolynomial P ∧ ∀ a p κ L d (ha : 2≤a) (hp : 0<p) (hk : 2≤κ),
      L≤a^2 → d≤p → bits (modes a) ≤ κ+1 →
      ((shearWidth F D ha hp hk L d + (shear F D ha hp hk L d).length : ℕ):ℝ) ≤
        (a:ℝ)^τ * (P (parameter a p κ):ℝ) := by
  obtain ⟨P,hP,h⟩ := MainShearEnd.Compact.circuit_cost F D hτ
  refine ⟨wrapperFee P,wrapperFee_poly hP,?_⟩
  intro a p κ L d ha hp hk hl hd hv
  exact framed_cost (p:=p) (κ:=κ) (t:=MainShearEnd.scratch D a κ)
    (b:=MainShearEnd.Compact.extra F (dim_pos ha) hp hk d) ha hl hτ (circuit F D (dim_pos ha) hp hk d) P
    (h a p κ d (dim_pos ha) hp hk hd hv)

theorem shearWidth_fast (F : MainSpace.Family τ) (D : Driver) (hL : Fast l) (hf : Fast f)
    (hp : Small u) (hκ : Small e) (hd : Small r)
    (ha : ∀ i, 2≤f i) (h₁ : ∀ i, 0<u i) (hk : ∀ i, 2≤e i) :
    Fast (fun i => shearWidth F D (ha i) (h₁ i) (hk i) (l i) (r i)) :=
  frameWidth_fast hL hf hp.binary hκ.binary (MainShearEnd.scratch_fast D hf hκ)
    (MainShearEnd.Compact.extra_fast F hf hp hκ hd (fun i => dim_pos (ha i)) h₁ hk)

theorem shear_print (F : MainSpace.Family τ) (D : Driver) (hL : Fast l) (hf : Fast f)
    (hp : Small u) (hκ : Small e) (hd : Small r)
    (ha : ∀ i, 2≤f i) (h₁ : ∀ i, 0<u i) (hk : ∀ i, 2≤e i)
    (hv : ∀ i, bits (modes (f i)) ≤ e i+1) :
    Uniform parameters (fun i => shearWidth F D (ha i) (h₁ i) (hk i) (l i) (r i))
      (fun i => shear F D (ha i) (h₁ i) (hk i) (l i) (r i)) :=
  framed_print (C:=fun i => circuit F D (dim_pos (ha i)) (h₁ i) (hk i) (r i))
    hL hf hp.binary hκ.binary (MainShearEnd.scratch_fast D hf hκ)
    (MainShearEnd.Compact.extra_fast F hf hp hκ hd (fun i => dim_pos (ha i)) h₁ hk) ha
    (MainShearEnd.Compact.circuit_print F D hf hp hκ hd (fun i => dim_pos (ha i)) h₁ hk hv)

theorem shear_width_cost (F : MainSpace.Family τ) (D : Driver) :
    ∃ P, IsPolynomial P ∧ ∀ a p κ L d (ha : 2≤a) (hp : 0<p) (hk : 2≤κ),
      L≤a^2 → d≤p → bits (modes a) ≤ κ+1 →
      shearWidth F D ha hp hk L d ≤ a^2 * P (parameter a p κ) := by
  obtain ⟨P,hP,h⟩ := MainShearEnd.Compact.circuit_width F D
  refine ⟨wrapperFee P,wrapperFee_poly hP,?_⟩
  intro a p κ L d ha hp hk hl hd hv
  have hs := h a p κ d (dim_pos ha) hp hk hd hv
  have hu := framed_charge (p:=p) (κ:=κ) (t:=MainShearEnd.scratch D a κ)
    (b:=MainShearEnd.Compact.extra F (dim_pos ha) hp hk d) ha hl []
  rw [List.length_nil,Nat.add_zero] at hu
  apply ((Nat.le_add_right ..).trans hu).trans
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left 11 hs) _).trans
  exact le_of_eq (by unfold wrapperFee; ring)

end FourierSchur.MainHorner.Compact

end
end
