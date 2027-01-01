import FourierSchur.Recursion.MarketNode
import FourierSchur.ExteriorPowers.ExteriorTintOperationPrint

-- Recursive Compiler Market Descent
section

/-! Live recursion to depth j+1. The inverse root on a joint input and the forward list installed at the next level have the same ancilla allocation. -/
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

variable {P g : ℕ}

def Device (T : Machine) (table : ℕ → ℕ → ℕ → Library) (K e P g : ℕ) :=
  ∀ {L m d : ℕ} {α : ℝ}, 0<α → Tree.threshold K α ≤ L → 1≤d → d≤m →
    (m:ℝ)≤Real.exp L → ∀ X : Family, supplied X m d (gap (α+9) L) →
      charge X T table e P g L m d α

theorem install (h : MainPhysical.access V table t K) (hp : MainPhysical.Digital.row_program V T t K e)
    (hc : Splice.cheap C c) (hl : 10≤c) :
    Device T table K e (5185*multiplier C) (degree e c+2) := by
  intro L m d α ha hL hd hw hm X hX
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hL
  have env : Setup V T table t K e L m d (α+4) :=
    ⟨hp.1,hp.2.1,h,h₁,hd,hw,Tree.bounded hm,hm,by linarith,h₂⟩
  exact invoke env ha hc hl hX

theorem reversed (h : Inverse E m d δ) : accepts (directed E true) m d δ := by
  obtain ⟨hw,f⟩ := h
  exact ⟨hw,fun x y g n => (f x y g n).2⟩

theorem iterate (h : Device T table K e P g) (ha : 0<α) (hl : enough K L j α)
    (hm : m≤2^j) (hd : 1≤d) (hw : d≤m) (he : (m:ℝ)≤Real.exp L) :
    accepts (forward T L j α m d) m d (gap α L) := by
  induction j generalizing α m d with
  | zero => exact base hl ha _ _
  | succ j ih =>
    have hh : supplied (forward T L j (α+9)) m d (gap (α+9) L) := by
      intro n hn hv
      have hs : n≤2^j := by rw [pow_succ] at hm;omega
      have hn' : n≤m := by omega
      exact ih (by linarith : 0<α+9) (descend hl) hs (le_min hd (by omega)) (min_le_right ..)
        ((Nat.cast_le.mpr hn').trans he)
    exact reversed (E:=body T L α (forward T L j (α+9)) m d)
      (h ha (here hl ha) hd hw he _ hh).1

theorem unfolded (h : Device T table K e P g) (ha : 0<α) (hl : enough K L (j+1) α)
    (hm : m≤2^(j+1)) (hd : 1≤d) (hw : d≤m) (he : (m:ℝ)≤Real.exp L) :
    charge (forward T L j (α+9)) T table e P g L m d α := by
  apply h ha (here hl ha) hd hw he
  intro n hn hv
  have hs : n≤2^j := by rw [pow_succ] at hm;omega
  have hn' : n≤m := by omega
  exact iterate h (by linarith) (descend hl) hs (le_min hd (by omega)) (min_le_right ..)
    ((Nat.cast_le.mpr hn').trans he)

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Realized
section

/-! A circuit family with direct children physically replaced down the entire contracting tree. The error is simultaneous in both directions and the same precision covers every tensor occurrence at a node. -/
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

def observed (T : Machine) (s c L j m d : ℕ) (α : ℝ) :=
  let X := forward T L j (α+9)
  let E := body T L α X m d
  let req := fourierChildren L m d
  let b := m*L^c
  forward T L (j+1) α m d = directed E true ∧
    Inverse E m d (gap α L) ∧
    (requestList L m d).map (fun p => insert L m d X p.1 p.2) =
      req.map (fun p => X p.1 p.2) ∧
    (∀ p ∈ req, 2≤p.1 ∧ p.1<m ∧ 1≤p.2 ∧ p.2=min d p.1 ∧
      accepts (X p.1 p.2) p.1 p.2 (gap (α+9) L)) ∧
    2*(req.map Prod.fst).sum≤m ∧
    ∃ u, Deploy.fractionAt u + 3 ≤ s*L^2 ∧
      bothWays (Reduction.calls u (tolerance ⌈α+4⌉₊ L)) E (b+volume X L m d) b (radius L m d c)

theorem observe (h : Device T tensor K e P g) (ha : 0<α) (hl : enough K L (j+1) α)
    (hm : m≤2^(j+1)) (hd : 1≤d) (hw : d≤m) (he : (m:ℝ)≤Real.exp L)
    {a : ℝ} (hb : genuine s K a) (ha' : 0<a) (hu : Reduction.clock a α≤L) (hp : P≤L) :
    observed T s (envelope e g) L j m d α := by
  obtain ⟨f,⟨q,r⟩,c,_,b⟩ := unfolded h ha hl hm hd hw he
  obtain ⟨hl₀,hs⟩ := max_le_iff.mp (here hl ha)
  obtain ⟨u,hs',hf⟩ := Reduction.at_scale hb ha' hu (Permutation.stages hs).1
  refine ⟨rfl,f,occurrences hl₀ hd hw (Tree.bounded he) _,?_,b,u,hs',
    Reduction.retag hf (by omega) hp q,Reduction.retag hf (by omega) hp r⟩
  intro p hx
  obtain ⟨h₂,hs₁,h₁,hd'⟩ := c p hx
  have hn := RecursionNode.member_le p.1 _ (List.mem_map.mpr ⟨p,hx,rfl⟩ :
    p.1 ∈ (fourierChildren L m d).map Prod.fst)
  have h' : p.1≤2^j := by rw [pow_succ] at hm;omega
  exact ⟨h₂,hs₁,h₁,hd',iterate h (by linarith : 0<α+9) (descend hl) h' h₁
    (hd'.le.trans (min_le_right ..)) ((Nat.cast_le.mpr hs₁.le).trans he)⟩

theorem realized :
    ∃ (V T : Machine) (s K t e c : ℕ), 0<c ∧ Printed V ∧ Printed T ∧
    MainPhysical.access V tensor t K ∧ MainPhysical.Digital.row_program V T t K e ∧
    ∀ α : ℝ, 0<α → ∃ H : ℕ, ∀ {L j m d : ℕ},
      H≤L → 2000+64*(α+9*((j+1:ℕ):ℝ))≤(L:ℝ) → m≤2^(j+1) → 1≤d → d≤m →
      (m:ℝ)≤Real.exp L → observed T s c L j m d α := by
  obtain ⟨V,T,s,K,t,e,a,ha,hv,hi,hr,hb⟩ := Reduction.bank
  obtain ⟨C,c,_,hc,hf⟩ := Splice.small_fee
  let P := 5185*multiplier C
  let g := degree e c+2
  have h : Device T tensor K e P g := install hi hr hf hc
  refine ⟨V,T,s,K,t,e,envelope e g,by unfold envelope;omega,hv,hr.1,hi,hr,?_⟩
  intro α hα
  refine ⟨max K (max (Reduction.clock a α) P),?_⟩
  intro L j m d hL hq hm hd hw he
  obtain ⟨hk,h₀⟩ := max_le_iff.mp hL
  obtain ⟨hu,hp⟩ := max_le_iff.mp h₀
  exact observe h hα ⟨hk,hq⟩ hm hd hw he hb ha hu hp

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Scale
section

/-! The internal integer clock is a fixed multiple of the paper scale. All recursive descendants use this same clock. -/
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

open Reduction (radius)
open RecursionNode (fourierChildren requestList)

theorem room (ha : 0<α) (hα : ⌈α⌉₊≤L) (hL : 4≤L) (hm : (m:ℝ)≤Real.exp L) :
    2000+64*(α+9*((2*L+1:ℕ):ℝ)) ≤ ((2000*L:ℕ):ℝ) ∧
    m ≤ 2^(2*L+1) ∧ (m:ℝ) ≤ Real.exp ((2000*L:ℕ):ℝ) := by
  have ht : (4:ℝ)≤L := by exact_mod_cast hL
  have hu := (Nat.le_ceil α).trans (Nat.cast_le.mpr hα)
  refine ⟨by push_cast;linarith,?_,hm.trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr (by omega)))⟩
  have he : (m:ℝ) ≤ (4:ℝ)^L := by
    apply hm.trans
    simpa only [mul_one,Real.exp_nat_mul] using
      (show Real.exp ((L:ℝ)*1) ≤ (4:ℝ)^L from by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _)
  have h : m ≤ 4^L := by exact_mod_cast he
  rw [pow_succ,pow_mul]
  norm_num
  omega

theorem inflate (hL : 2000≤L) (c : ℕ) : (2000*L)^c ≤ L^(2*c) := by
  rw [pow_mul,pow_two]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hL) _

theorem invoice {u v : ℕ} {z : Circuit v} (hL : 2000≤L)
    (h : Paid lib z (m*(2000*L)^c+u) (m*(2000*L)^c) (radius (2000*L) m d c)) :
    Paid lib z (m*L^(2*c)+u) (m*L^(2*c)) (radius L m d (2*c)) := by
  have h₁ := Nat.mul_le_mul_left m (inflate hL c)
  have h₂ : ((2000*L:ℕ):ℝ)^c ≤ (L:ℝ)^(2*c) := by exact_mod_cast inflate hL c
  obtain ⟨b,hb,l,⟨hz,ht⟩,hu⟩ := h
  exact ⟨b,hb.trans (Nat.add_le_add_right h₁ _),l,⟨hz.trans h₁,fun i hi =>
    (ht i hi).trans (mul_le_mul_of_nonneg_left h₂ (le_min (by positivity) (by positivity)))⟩,hu⟩

theorem rescale (α : ℝ) (L : ℕ) :
    gap (α/2000) (2000*L) = gap α L ∧
    gap (α/2000+9) (2000*L) = gap (α+18000) L ∧
    tolerance ⌈α/2000+4⌉₊ (2000*L) =
      gap (2000*((⌈α/2000+4⌉₊:ℝ)+1)) L := by
  unfold gap tolerance
  push_cast
  constructor
  · congr 1;ring
  constructor <;> congr 1 <;> ring

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Tensor
section

/-! Tensor version of Proposition 3.2 at the common paper scale, for all capacities and widths at once. The gate ledger counts every occurrence in both directions. -/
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

open Reduction (tensor radius)
open RecursionNode (fourierChildren requestList)
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors

def tensor_node (T : Machine) (s c L m d : ℕ) (α β γ : ℝ) :=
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
    ∃ u, Deploy.fractionAt u + 3 ≤ s*L^2 ∧
      bothWays (Reduction.calls u (gap γ L)) E (b+volume X N m d) b (radius L m d c)

theorem proposition_3_2_tensor :
    ∃ (V T : Machine) (s K t e c : ℕ), 0<c ∧ Printed V ∧ Printed T ∧
    MainPhysical.access V tensor t K ∧ MainPhysical.Digital.row_program V T t K e ∧
    ∀ α : ℝ, 0<α → ∃ (H : ℕ) (β γ : ℝ), α<β ∧ α<γ ∧ ∀ {L n m d : ℕ},
      H≤L → (n:ℝ)≤Real.exp L → m≤n → 1≤d → d≤m → tensor_node T s c L m d α β γ := by
  obtain ⟨V,T,s,K,t,e,c,hc,hv,ht,ha,hp,h⟩ := realized
  refine ⟨V,T,s*2000^2,K,t,e,2*c,by omega,hv,ht,ha,hp,?_⟩
  intro α hα
  have ha' : 0<α/2000 := by positivity
  obtain ⟨H,h'⟩ := h _ ha'
  refine ⟨max H (max 2000 ⌈α/2000⌉₊), α+18000, 2000*((⌈α/2000+4⌉₊:ℝ)+1),
    by linarith,by linarith [Nat.le_ceil (α/2000+4)],?_⟩
  intro L n m d hL hn hm hd hw
  obtain ⟨hl,hk,he⟩ := room ha' (by omega : ⌈α/2000⌉₊≤L) (by omega)
    ((Nat.cast_le.mpr hm).trans hn)
  have f := h' (by omega) hl hk hd hw he
  obtain ⟨g₁,g₂,g₃⟩ := rescale α L
  unfold observed at f
  dsimp only at f
  rw [g₁,g₂,g₃] at f
  obtain ⟨heq,hi,hx,hy,hz,u,hu,hf,hr⟩ := f
  refine ⟨heq,hi,hx,hy,hz,u,?_,invoice (by omega) hf,invoice (by omega) hr⟩
  rwa [mul_pow,← mul_assoc] at hu

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Paper
section

/-! One integer logarithmic scale for every capacity and all widths. The same fixed precision exponent suffices for both kinds of call. -/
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

def paper (H n : ℕ) (ε : ℝ) := max H ⌈Real.log (2*n/ε)⌉₊

theorem paper_large (hn : 1≤n) (he : 0<ε) (he' : ε≤1/10) (h : ℕ) :
    (n:ℝ) ≤ Real.exp (paper h n ε) := by
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have h₁ : (n:ℝ)≤2*n/ε := (le_div_iff₀ he).mpr
    ((mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _)).trans (by linarith))
  have h₂ := (Nat.le_ceil (Real.log (2*n/ε))).trans
    (Nat.cast_le.mpr (le_max_right h _))
  exact h₁.trans ((Real.log_le_iff_le_exp (by positivity : 0<2*(n:ℝ)/ε)).mp h₂)

theorem common_precision :
    ∃ (T : Machine) (s c : ℕ), 0<c ∧ Printed T ∧ ∀ α : ℝ, 0<α →
    ∃ (H : ℕ) (β γ A' : ℝ), α<β ∧ α<γ ∧ ∀ {ε : ℝ} {n m d : ℕ},
      0<ε → ε≤1/10 → m≤n → 1≤d → d≤m →
      let L := paper H n ε
      gap A' L ≤ gap β L ∧ gap A' L ≤ gap γ L ∧ tensor_node T s c L m d α β γ := by
  obtain ⟨V,T,s,K,t,e,c,hc,hv,ht,_,_,h⟩ := proposition_3_2_tensor
  refine ⟨T,s,c,hc,ht,?_⟩
  intro α ha
  obtain ⟨H,β,γ,hb,hg,h'⟩ := h α ha
  refine ⟨H,β,γ,max β γ,hb,hg,?_⟩
  intro ε n m d he he' hm hd hw L
  have lower {x y : ℝ} (h : x≤y) : gap y L ≤ gap x L :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _))
  exact ⟨lower (le_max_left ..),lower (le_max_right ..),
    h' (le_max_left ..) (paper_large ((hd.trans hw).trans hm) he he' H) hm hd hw⟩

end FourierSchur.RecursiveCompiler.Substitution

end
end
