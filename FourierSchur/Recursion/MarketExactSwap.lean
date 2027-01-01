import FourierSchur.CollectiveSwaps.Reduction
import FourierSchur.Recursion.MarketDescent
import FourierSchur.Recursion.MarketBroadNode

-- Recursive Compiler Market Exact Swap
section

/-! Swap branch of Proposition 3.2 with the actual clock for every normalized swap occurrence. -/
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

open RecursionNode (fourierChildren requestList)
open PulseSlot.Variable.Physical.Digit.Unified (TensorOccurrence)
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open Reduction (tensor genuine clock envelope radius)
variable {P g : ℕ}

open CompactSwap.Specific (catalog swaps)
open CompactSwap (legal)
variable {W : ℕ → ℕ} {Y : ∀ z, Circuit (W z)}

open MainSwap.Wide.Specific (factor)
open PulseSlot.Variable.Physical.Digit.Unified (Generated)

def tick (L : ℕ) := factor*(2000*L)^2

theorem growth (ha : 0<α) (hl : ⌈α⌉₊≤L) :
    Real.exp (-(tick L:ℝ)) ≤ gap α L := by
  have hf : 1≤factor := by
    unfold factor ExteriorFlow.Program.Machine.precisionFactor
    omega
  have hk : L^2 ≤ tick L :=
    (Nat.pow_le_pow_left (by omega : L≤2000*L) 2).trans
      (Nat.le_mul_of_pos_left _ hf)
  have ht := (Nat.le_ceil α).trans (Nat.cast_le.mpr hl)
  have hj : ((L^2:ℕ):ℝ) ≤ tick L := Nat.cast_le.mpr hk
  rw [Nat.cast_pow,sq] at hj
  unfold gap
  rw [neg_mul]
  exact Real.exp_le_exp.mpr (neg_le_neg ((mul_le_mul_of_nonneg_right ht
    (Nat.cast_nonneg L)).trans hj))

def swap_node (Y : ∀ z, Circuit (W z)) (T : Machine) (c L m d : ℕ) (α β : ℝ) :=
  let N := 2000*L
  let a := α/2000
  let X := forward T N (2*L) (a+9)
  let E := body T N a X m d
  let req := fourierChildren N m d
  let b := m*L^c
  forward T N (2*L+1) a m d = directed E true ∧
    Inverse E m d (gap α L) ∧
    (requestList N m d).map (fun p => insert N m d X p.1 p.2) =
      req.map (fun p => X p.1 p.2) ∧
    (∀ p ∈ req, 2≤p.1 ∧ p.1<m ∧ 1≤p.2 ∧ p.2=min d p.1 ∧
      accepts (X p.1 p.2) p.1 p.2 (gap β L)) ∧
    2*(req.map Prod.fst).sum≤m ∧
    Real.exp (-(tick L:ℝ)) ≤ gap β L ∧
    bothWays (swaps Y N) E (b+volume X N m d) b (radius L m d c)

theorem proposition_3_2_swap :
    ∃ (Y T : Machine) (c : ℕ) (P : Polynomial ℕ), 0<c ∧ Generated Y ∧
    (∀ b t : ℕ, 1≤b → 1≤t → (Y (Nat.pair b t)).1 ≤ b^2*P.eval t) ∧
    legal (fun z => (Y z).2) ∧ Printed T ∧
    ∀ α : ℝ, 0<α → ∃ (H : ℕ) (β : ℝ), α<β ∧ ∀ {L n m d : ℕ},
      H≤L → (n:ℝ)≤Real.exp L → m≤n → 1≤d → d≤m →
      swap_node (fun z => (Y z).2) T c L m d α β := by
  obtain ⟨Y,Q,T,K,e,P,g,hY,hQ,hD,ht,h⟩ := CompactSwap.Specific.furnish
  refine ⟨Y,T,2*envelope e g,Q,by unfold envelope;omega,hY,hQ,hD,ht,?_⟩
  intro α ha
  have ha' : 0<α/2000 := by positivity
  refine ⟨max (max K P) (max 2000 (max ⌈α/2000⌉₊ ⌈α+18000⌉₊)),α+18000,by linarith,?_⟩
  intro L n m d hL hn hm hd hw
  obtain ⟨hl,hk,he⟩ := room ha' (by omega : ⌈α/2000⌉₊≤L) (by omega)
    ((Nat.cast_le.mpr hm).trans hn)
  have f := trace_swap h ha' ⟨by omega,hl⟩ hk hd hw he hD (by omega)
  obtain ⟨g₁,g₂,_⟩ := rescale α L
  unfold traced at f
  dsimp only at f
  rw [g₁,g₂] at f
  obtain ⟨heq,hi,hx,hy,hz,hf,hr⟩ := f
  exact ⟨heq,hi,hx,hy,hz,growth (by linarith) (by omega),invoice (by omega) hf,invoice (by omega) hr⟩

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Final
section

/-! Both oracle implementations at a shared input precision and uniform subsidiary tolerance. -/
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

open PulseSlot.Variable.Physical.Digit.Unified (Generated)
open Reduction (tensor)

theorem proposition_3_2 :
    ∃ (V T Y U : Machine) (s K t e c r : ℕ) (P : Polynomial ℕ),
    0<c ∧ 0<r ∧ Printed V ∧ Printed T ∧
    MainPhysical.access V tensor t K ∧ MainPhysical.Digital.row_program V T t K e ∧
    Generated Y ∧ (∀ b t : ℕ, 1≤b → 1≤t → (Y (Nat.pair b t)).1 ≤ b^2*P.eval t) ∧
    CompactSwap.legal (fun z => (Y z).2) ∧ Printed U ∧
    ∀ α : ℝ, 0<α → ∃ (H : ℕ) (β γ δ A' : ℝ), α<β ∧ α<γ ∧ α<δ ∧
    ∀ {ε : ℝ} {n m d : ℕ}, 0<ε → ε≤1/10 → m≤n → 1≤d → d≤m →
      let L := paper H n ε
      gap A' L ≤ gap β L ∧ gap A' L ≤ gap γ L ∧ gap A' L ≤ gap δ L ∧
      tensor_node T s c L m d α β γ ∧ swap_node (fun z => (Y z).2) U r L m d α δ := by
  obtain ⟨V,T,s,K,t,e,c,hc,hv,ht,ha,hp,h⟩ := proposition_3_2_tensor
  obtain ⟨Y,U,r,P,hr,hy,hw,hd,hu,f⟩ := proposition_3_2_swap
  refine ⟨V,T,Y,U,s,K,t,e,c,r,P,hc,hr,hv,ht,ha,hp,hy,hw,hd,hu,?_⟩
  intro α hα
  obtain ⟨H,β,γ,hb,hg,mk⟩ := h α hα
  obtain ⟨J,δ,hδ,sw⟩ := f α hα
  refine ⟨max H J,β,γ,δ,max β (max γ δ),hb,hg,hδ,?_⟩
  intro ε n m d he he' hm hd hw L
  have lower {x y : ℝ} (h : x≤y) : gap y L ≤ gap x L :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _))
  have mL : max H J ≤ L := le_max_left ..
  have hn := paper_large ((hd.trans hw).trans hm) he he' (max H J)
  exact ⟨lower (le_max_left ..),lower ((le_max_left ..).trans (le_max_right ..)),
    lower ((le_max_right ..).trans (le_max_right ..)),mk ((le_max_left ..).trans mL) hn hm hd hw,
    sw ((le_max_right ..).trans mL) hn hm hd hw⟩

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Broad Supply
section

/-! Only the retained-time hypothesis is used to obtain the generated recursive bank and its price. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7600
noncomputable section
namespace FourierSchur.MainSwap
open Model EffectiveLibraryBits
open SmallEraseTM (parameters)
open Recursion (weight)
open ExteriorFlow.Program.Machine (oracle_of_whole)
open FourierSchur.Uniform (Instance)
open TransformReduction (Machine)
open RowCircuitGenerator (valid)
open InteractionLayerNext (Printed)
open MainPhysical (interpret)
open RegisterLoading.Device (loader normal printed)

variable {p : ℝ}

open RecursiveCompiler.Substitution (Device)
open RecursiveCompiler
open MainPhysical (joinBank)
open QueryPhysical (Library)
open RecursionNode (Weighted charges)
variable {t K e L : ℕ} {V T : Machine} {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)}

open RecursiveCompiler.CompactSwap (catalog bank)

def Costed (p : ℝ) (T : Machine) (K e P g d : ℕ) (table : ℕ → ℕ → ℕ → Library) :=
  Printed T ∧ Device T table K e P g ∧
    ∀ L : ℕ, 100≤L → K≤L^2 →
      Weighted (joinBank table (L^2)) (charges (p-2) ((L:ℝ)^d))

theorem costed_clock_bound (h : (max 1000 K)^2 ≤ L^2) : 1000 ≤ L ∧ K≤L := by
  have h₁ : max 1000 K ≤ L := by nlinarith
  exact max_le_iff.mp h₁

theorem supply (hp : 2≤p) (hyp : Hypothesis p) :
    ∃ (T : Machine) (K e P g d : ℕ) (table : ℕ → ℕ → ℕ → Library), Costed p T K e P g d table := by
  obtain ⟨Y,T,V,t,K,e,d,C,hY,ht,hv,hC,whole,hr,hs⟩ := raw_source hp hyp
  obtain ⟨B,f,_,hf,hb⟩ := Splice.small_fee
  let H := max K ((max 1000 K)^2)
  refine ⟨T,H,e,_,_,3*d+1,catalog (fun z => (Y z).2),ht,
    RecursiveCompiler.Substitution.Broad.install (le_max_left K _) ?_ ⟨ht,hr⟩ hb hf,?_⟩
  · intro L M _ hL hm he D _ _ ha hu
    obtain ⟨hl,hk⟩ := costed_clock_bound ((le_max_right _ _).trans hL)
    rw [bank]
    exact (hs L hl hk).1 M D hm he ha hu
  intro L _ hL
  obtain ⟨hl,hk⟩ := costed_clock_bound ((le_max_right _ _).trans hL)
  rw [bank]
  exact (hs L hl hk).2

end FourierSchur.MainSwap

end
end
