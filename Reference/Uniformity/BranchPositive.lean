import Reference.Uniformity.GridOffset

-- Small Uniform Chronology Branch Positive
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Sorted-input amplitudes in terms of the horizontal-strip mass without uncomputed stabilizer sums -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

theorem growth_stabilizer (G : SSYT μ d) :
    (Fintype.card (stabilizer (letters G)):ℝ) = StripLaw.denominator G := by sorry

def growthScale (μ : Shape k) := Real.sqrt (Fintype.card (SYT μ) / (Nat.factorial k : ℝ))

theorem growth_sorted (G : SSYT μ d) (P : SYT μ) :
    amplitude G P (letters G) = growthScale μ * (Canonical.vectors _ G).coeff P *
      Real.sqrt (Fintype.card (stabilizer (letters G))) := by sorry

theorem growth_sorted_sq (G : SSYT μ d) (P : SYT μ) (hp : Refines G P) :
    amplitude G P (letters G)^2 = growthScale μ^2 * Strip.mass G P := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Support
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Alphabet-level locality and exact support for insertion of the current maximal letter -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

def letterExtends (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d) :=
  (∀ c, H.val (old h c) = G.val c) ∧ H.val (extra h) = a

theorem growth_top_mono (a : Fin d) (G : SSYT μ d) {q : Fin d → Fin m} (hq : Monotone q)
    (ht : ∀ i, q (letters G i) ≤ q a) :
    Monotone (q ∘ withLetter a (letters G)) := by sorry

theorem growth_support (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d)
    {q : Fin d → Fin m} (hq : Monotone q) (ht : ∀ i, q (letters G i) ≤ q a)
    (hp : growthRatio h a G H ≠ 0) :
    (∀ c, q (H.val (old h c)) = q (G.val c)) ∧ q (H.val (extra h)) = q a := by sorry

theorem ordered_refinement (H : SSYT s d) (Q : SYT s) (x : Word (k+1) d) (hm : Monotone x)
    (hx : ∀ c, x (Q.val c) = H.val c) :
    x = letters H ∧ Refines H Q := by sorry

theorem growth_refinement (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d)
    (ht : ∀ i, letters G i ≤ a) (he : letterExtends h a G H) :
    withLetter a (letters G) = letters H ∧ Refines H (grow h (standardize G)) := by sorry

theorem growth_top_iff (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d)
    (ht : ∀ i, letters G i ≤ a) :
    growthRatio h a G H ≠ 0 ↔ letterExtends h a G H := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Top
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Positive maximal-letter coefficient from the full strip product and one Plancherel transition -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

def topGrowthProduct (h : Covers μ s) (G : SSYT μ d) (a : Fin d) : ℝ :=
  ∏ i : Fin k, if letters G i = a then
    1 + (Tableaux.axial (grow h (standardize G)) i.castSucc (Fin.last k) : ℝ)⁻¹ else 1

theorem growth_mass (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d)
    (he : withLetter a (letters G) = letters H) :
    Strip.mass H (grow h (standardize G)) =
      Strip.mass G (standardize G) * topGrowthProduct h G a := by sorry

theorem growth_square_top (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d)
    (ht : ∀ i, letters G i ≤ a) (he : letterExtends h a G H) :
    growthRatio h a G H ^ 2 = SmallFourier.probability μ s * topGrowthProduct h G a := by sorry

theorem growth_top_formula (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d)
    (ht : ∀ i, letters G i ≤ a) :
    growthRatio h a G H = if letterExtends h a G H then
        Real.sqrt (SmallFourier.probability μ s * topGrowthProduct h G a) else 0 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Swap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Adjacent word swaps in the canonical real Schur matrix -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

theorem delta_swapped (x : Word k d) (i j : Fin k) :
    slots (Equiv.swap i j) (delta x) = delta (x ∘ Equiv.swap i j) := by sorry

theorem amplitude_swap (G : SSYT μ d) (P : SYT μ) (hij : i.val+1=j.val) (x : Word k d) :
    amplitude G P (x ∘ Equiv.swap i j) = ∑ T, amplitude G T x * generator μ i j T P := by sorry

theorem growth_swap_diag (P : SYT μ) (hij : i.val+1=j.val) :
    generator μ i j P P = (axial P i j : ℝ)⁻¹ := by sorry

theorem growth_swap_off (hne : Q ≠ P) (h : Q.val ≠ P.val.trans (Equiv.swap i j)) :
    generator μ i j Q P = 0 := by sorry

theorem growth_swap_zero (hij : i.val+1=j.val)
    (ho : ∀ Q : SYT μ, Q.val = P.val.trans (Equiv.swap i j) → amplitude G Q x = 0) :
    (axial P i j : ℝ) * amplitude G P (x ∘ Equiv.swap i j) = amplitude G P x := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Exchange
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Cancellation of the two Young paths inside an equal-letter block -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

theorem branch_exchange {R S c u : ℝ} (hij : i.val+1=j.val)
    (he : u-c = (axial P i j : ℝ)) (hy : y ∘ Equiv.swap i j = y)
    (hp : R*c*amplitude G P x = S*amplitude G P y)
    (hq : ∀ Q : SYT μ, Q.val = P.val.trans (Equiv.swap i j) →
      R*u*amplitude G Q x = S*amplitude G Q y) :
    R*c*u*amplitude G P (x ∘ Equiv.swap i j) = S*(c+1)*amplitude G P y := by sorry

def atCell (G : SSYT μ d) (P : SYT μ) (r : Fin k) := G.val (P.val.symm r)
def atContent (P : SYT μ) (r : Fin k) : ℝ := (content (P.val.symm r):ℝ)
def contentGap (P : SYT μ) (r t : Fin k) := atContent P t - atContent P r

theorem contentGap_axial (P : SYT μ) (i j : Fin k) :
    contentGap P i j = (axial P i j : ℝ) := by sorry

theorem contentGap_diff (P : SYT μ) (r i j : Fin k) :
    contentGap P r j - contentGap P r i = (axial P i j : ℝ) := by sorry

theorem atCell_swap (h : Q.val = P.val.trans (Equiv.swap i j)) (G : SSYT μ d) (r : Fin k) :
    atCell G Q r = atCell G P (Equiv.swap i j r) := by sorry

theorem contentGap_swap (h : Q.val = P.val.trans (Equiv.swap i j)) (r t : Fin k) :
    contentGap Q r t = contentGap P (Equiv.swap i j r) (Equiv.swap i j t) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Block
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Moving one letter through a constant block while preserving the other alphabet levels -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

def blockShift (y : Word k d) (i j : Fin k) (b : Fin d) : Word k d :=
  fun t => if t=j then y i else if i≤t ∧ t<j then b else y t

def beforeCut (y : Word k d) (i : Fin k) (b : Fin d) :=
  ∀ t, y t < b ↔ t ≤ i

def constantBlock (y : Word k d) (i j : Fin k) (b : Fin d) :=
  ∀ t, i<t → t≤j → y t=b

theorem blockShift_single (y : Word k d) (i : Fin k) (b : Fin d) : blockShift y i i b = y := by sorry

theorem blockShift_next (y : Word k d) (hip : i≤p) (hpj : p.val+1=j.val) (hy : y j=b) :
    blockShift y i j b = blockShift y i p b ∘ Equiv.swap p j := by sorry

theorem equal_letter_swap (y : Word k d) (h : y i=y j) :
    y ∘ Equiv.swap i j = y := by sorry

def markCut (b a : Fin d) : Fin 2 := if a<b then 0 else 1

theorem beforeCut_support (hb : beforeCut y i b) (ha : amplitude G P y ≠ 0) (r : Fin k) :
    atCell G P r < b ↔ r ≤ i := by sorry

theorem blockShift_one (hij : i.val+1=j.val) (hb : beforeCut y i b)
    (hy : y j=b) (hg : atCell G P j=b) :
    contentGap P i j * amplitude G P (blockShift y i j b) = amplitude G P y := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Transfer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Closed rational change of row when a letter crosses a horizontal strip -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

def crossingWeight (P : SYT μ) (i j : Fin k) (z : ℝ) :=
  ∏ r ∈ Finset.Ioo i j, (contentGap P i r + z)

theorem crossingWeight_one (hij : i.val+1=j.val) (P : SYT μ) (z : ℝ) :
    crossingWeight P i j z = 1 := by sorry

theorem crossingWeight_succ (hip : i<p) (hpj : p.val+1=j.val) (P : SYT μ) (z : ℝ) :
    crossingWeight P i j z = crossingWeight P i p z * (contentGap P i p + z) := by sorry

theorem crossingWeight_local (hip : i<p) (hpj : p.val+1=j.val)
    (ht : Q.val = P.val.trans (Equiv.swap p j)) (z : ℝ) :
    crossingWeight Q i p z = crossingWeight P i p z := by sorry

theorem constantBlock_swap (hip : i<p) (hpj : p.val+1=j.val)
    (ht : Q.val = P.val.trans (Equiv.swap p j)) (hg : constantBlock (atCell G P) i j b) :
    constantBlock (atCell G Q) i p b := by sorry

theorem crossing_product {j : Fin k} {P : SYT μ} (hij : i<j) (hb : beforeCut y i b) (hy : constantBlock y i j b)
    (hg : constantBlock (atCell G P) i j b) :
    crossingWeight P i j 0 * contentGap P i j * amplitude G P (blockShift y i j b) =
      crossingWeight P i j 1 * amplitude G P y := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Outside
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Projecting out forbidden rows and isolating the off-diagonal Young rotation -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

theorem amplitude_swap_zero (hij : i.val+1=j.val) (hd : amplitude G P x=0)
    (ho : ∀ Q : SYT μ, Q.val=P.val.trans (Equiv.swap i j) → amplitude G Q x=0) :
    amplitude G P (x ∘ Equiv.swap i j)=0 := by sorry

theorem crossing_outside {j : Fin k} {P : SYT μ} {r : Fin k}
    (hij : i≤j) (hb : beforeCut y i b) (hy : constantBlock y i j b)
    (hr : j<r) (hg : atCell G P r<b) :
    amplitude G P (blockShift y i j b) = 0 := by sorry

theorem lower_can_swap (hij : p.val+1=j.val) (hg : atCell G P j<b) (hp : atCell G P p=b) :
    CanSwap P p j := by sorry

def gapCosine (r : ℝ) := Real.sqrt (1 - (r⁻¹)^2)

theorem crossing_off (hip : i≤p) (hpj : p.val+1=j.val)
    (hb : beforeCut y i b) (hy : constantBlock y i j b)
    (hg : atCell G P j<b) (hQ : Q.val=P.val.trans (Equiv.swap p j)) :
    amplitude G P (blockShift y i j b) =
      amplitude G Q (blockShift y i p b) * gapCosine (contentGap P p j) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Slide
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The unique legal tableau when the arriving lower letter passes an unchanged strip -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

def slides (P Q : SYT μ) (i j : Fin k) : Prop :=
  Q.val.symm i=P.val.symm j ∧
    (∀ t, t < i ∨ j<t → Q.val.symm t=P.val.symm t) ∧
    ∀ r t : Fin k, i≤r → t≤j → r.val+1=t.val → Q.val.symm t=P.val.symm r

theorem slides_refl (P : SYT μ) (i : Fin k) : slides P P i i := by sorry

theorem slides_extend {T : SYT μ} (hip : i≤p) (hpj : p.val+1=j.val)
    (hQ : Q.val=P.val.trans (Equiv.swap p j)) (hT : slides Q T i p) :
    slides P T i j := by sorry

def slideFactor (P : SYT μ) (i j : Fin k) :=
  ∏ r ∈ Finset.Ico i j, gapCosine (contentGap P r j)

theorem slideFactor_step (hip : i≤p) (hpj : p.val+1=j.val)
    (hQ : Q.val=P.val.trans (Equiv.swap p j)) :
    slideFactor P i j = slideFactor Q i p * gapCosine (contentGap P p j) := by sorry

theorem crossing_slide {j : Fin k} {P : SYT μ}
    (hij : i≤j) (hb : beforeCut y i b) (hy : constantBlock y i j b)
    (hg : atCell G P j<b) (ha : ∀ r, i≤r → r<j → atCell G P r=b) :
    ∃ T : SYT μ, slides P T i j ∧
      amplitude G P (blockShift y i j b) = amplitude G T y * slideFactor P i j := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Gap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Separation of an addable cell from every cell in a maximal-letter strip -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

theorem top_gap_geometry (h : Covers μ s) (G : SSYT μ d) (c : Cell μ)
    (ht : ∀ v, G.val v ≤ G.val c) :
    content (extra h) ≠ content c := by sorry

theorem top_gap (h : Covers μ s) (G : SSYT μ d) (P : SYT μ) (hp : Refines G P)
    (i : Fin k) (ht : ∀ v, letters G v ≤ letters G i) :
    contentGap (grow h P) i.castSucc (Fin.last k) ≠ 0 := by sorry

theorem crossing_nonzero (h : Covers μ s) (G : SSYT μ d) (P : SYT μ) (hp : Refines G P)
    (i : Fin k) (ht : ∀ v, letters G v ≤ letters G i) :
    crossingWeight (grow h P) i.castSucc (Fin.last k) 0 ≠ 0 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Insertion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Restricting a sorted reference word at its first maximal letter -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

theorem ratio_on_refinement (h : Covers μ s) (G : SSYT μ d) (P : SYT μ) (hp : Refines G P)
    (H : SSYT s d) (a : Fin d) :
    amplitude H (grow h P) (withLetter a (letters G)) =
      growthRatio h a G H * amplitude G P (letters G) := by sorry

def startsTop (G : SSYT μ d) (i : Fin k) :=
  (∀ t, letters G t ≤ letters G i) ∧ (∀ t, t < i → letters G t < letters G i)

def entering (G : SSYT μ d) (a : Fin d) (i : Fin k) : Word (k+1) d :=
  fun t => if t=i.castSucc then a else if t < i.castSucc then withLetter a (letters G) t else letters G i

theorem entering_cut (ht : startsTop G i) (ha : b<letters G i) :
    beforeCut (entering G b i) i.castSucc (letters G i) := by sorry

theorem entering_const (G : SSYT μ d) (a : Fin d) (i : Fin k) :
    constantBlock (entering G a i) i.castSucc (Fin.last k) (letters G i) := by sorry

theorem entering_shift (ht : startsTop G i) (a : Fin d) :
    blockShift (entering G a i) i.castSucc (Fin.last k) (letters G i) = withLetter a (letters G) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Highest
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Two reduced branch amplitudes across the highest occupied alphabet level -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

def crossingRatio (P : SYT μ) (i j : Fin k) :=
  crossingWeight P i j 1 / (crossingWeight P i j 0 * contentGap P i j)

theorem top_replaced (h : Covers μ s) (hp : Refines G P) (H : SSYT s d)
    (ht : startsTop G i) (ha : b<letters G i)
    (hh : constantBlock (atCell H (grow h P)) i.castSucc (Fin.last k) (letters G i)) :
    growthRatio h b G H = crossingRatio (grow h P) i.castSucc (Fin.last k) *
      (amplitude H (grow h P) (entering G b i) / amplitude G P (letters G)) := by sorry

theorem top_retained (h : Covers μ s) (hp : Refines G P) (H : SSYT s d)
    (ht : startsTop G i) (ha : b<letters G i) (hex : H.val (extra h) < letters G i)
    (hh : ∀ t, i≤t → H.val (old h (P.val.symm t))=letters G i) :
    ∃ T : SYT s, slides (grow h P) T i.castSucc (Fin.last k) ∧
      growthRatio h b G H = slideFactor (grow h P) i.castSucc (Fin.last k) *
        (amplitude H T (entering G b i) / amplitude G P (letters G)) := by sorry

theorem crossingRatio_product (P : SYT μ) (i j : Fin k) :
    crossingRatio P i j =
      (∏ t ∈ Finset.Ioo i j, (contentGap P i t+1)/contentGap P i t) / contentGap P i j := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Location
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Locating the unique lower-level cell in the shifted block from amplitude support alone -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

theorem crossing_location {j : Fin k} {P : SYT μ}
    (hij : i≤j) (hb : beforeCut y i b) (hy : constantBlock y i j b)
    (ha : amplitude G P (blockShift y i j b) ≠ 0) :
    ∃ v : Fin k, i≤v ∧ v≤j ∧ ∀ r : Fin k, atCell G P r < b ↔ r < i ∨ r=v := by sorry

def overCut (b a : Fin d) : Fin 2 := if a≤b then 0 else 1

theorem amplitude_bounded (hb : ∀ i, x i≤b) (ha : amplitude G P x ≠ 0) (r : Fin k) :
    atCell G P r ≤ b := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # An admissible joint refinement placing the replaced cell first within its old strip -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

def growthKey (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d) (c : Cell μ) :
    Fin d ×ₗ (Fin d ×ₗ (Fin k ×ₗ Fin k)) :=
  toLex (G.val c,toLex (H.val (old h c),toLex c.val))

theorem growthKey_strict (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d) :
    StrictMono (growthKey h G H) := by sorry

def growthOrder (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d) : Cell μ ≃ Fin k :=
  (Tableaux.enumerate μ).trans (Tuple.sort (growthKey h G H ∘ (Tableaux.enumerate μ).symm)).symm

theorem growthOrder_mono (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d) :
    Monotone (growthKey h G H ∘ (growthOrder h G H).symm) := by sorry

def growthPath (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d) : SYT μ :=
  ⟨growthOrder h G H,by
    intro a b hab
    by_contra! h'
    have hn := growthOrder_mono h G H h'
    simp only [Function.comp_apply,Equiv.symm_apply_apply] at hn
    exact (growthKey_strict h G H hab).not_ge hn⟩

theorem growthPath_refines (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d) :
    Refines G (growthPath h G H) := by sorry

theorem growthPath_second (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d)
    (hij : i≤j) (he : letters G i = letters G j) :
    atCell H (grow h (growthPath h G H)) i.castSucc ≤
      atCell H (grow h (growthPath h G H)) j.castSucc := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Dichotomy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exhaustive support dichotomy at the highest level of a one-letter insertion -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

theorem top_active (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d) (hp : Refines G P)
    (hr : growthRatio h b G H ≠ 0) :
    amplitude H (grow h P) (withLetter b (letters G)) ≠ 0 := by sorry

theorem top_choice (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d)
    (ht : startsTop G i) (ha : b<letters G i) (hr : growthRatio h b G H ≠ 0) :
    let P := growthPath h G H
    (H.val (extra h) < letters G i ∧ ∀ t, i≤t → H.val (old h (P.val.symm t))=letters G i) ∨
      (H.val (extra h) = letters G i ∧
        H.val (old h (P.val.symm i)) < letters G i ∧
        constantBlock (atCell H (grow h P)) i.castSucc (Fin.last k) (letters G i)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Formula
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One level of the real reduced Clebsch–Gordan recursion, with explicit cyclic path transport -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

def rolledPath (P : SYT s) (i : Fin k) : SYT s :=
  let u := P.val.trans (SmallFourier.cycle i.castSucc)
  if h : StrictMono u then ⟨u,h⟩ else P

theorem rolls_eq {P Q : SYT s} (hs : slides P Q i.castSucc (Fin.last k)) :
    rolledPath P i = Q := by sorry

def topKept (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d) (i : Fin k) :=
  H.val (extra h) < letters G i ∧
    ∀ t, i≤t → H.val (old h ((growthPath h G H).val.symm t)) = letters G i

def topMoved (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d) (i : Fin k) :=
  constantBlock (atCell H (grow h (growthPath h G H))) i.castSucc (Fin.last k) (letters G i)

def lowerBranch (h : Covers μ s) (b : Fin d) (G : SSYT μ d) (H : SSYT s d) (i : Fin k) :=
  let P := growthPath h G H
  let T := grow h P
  let y := entering G b i
  let z := amplitude G P (letters G)
  if topKept h G H i then
    slideFactor T i.castSucc (Fin.last k) * (amplitude H (rolledPath T i) y / z)
  else if topMoved h G H i then
    crossingRatio T i.castSucc (Fin.last k) * (amplitude H T y / z)
  else 0

theorem growth_lower_formula (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d)
    (ht : startsTop G i) (ha : b<letters G i) :
    growthRatio h b G H = lowerBranch h b G H i := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Terminal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Sorted leaves and the threshold test immediately above an active strip -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

def ratioTerminal (G : SSYT μ d) (P : SYT μ) (x : Word k d) : ℝ :=
  if atCell G P = x then growthScale μ * Real.sqrt (Strip.mass G P) else 0

theorem amplitude_terminal (G : SSYT μ d) (P : SYT μ) (x : Word k d) (hx : Monotone x) :
    amplitude G P x = ratioTerminal G P x := by sorry

theorem amplitude_before (hb : ∀ t, x t≤b ↔ t≤j) (ha : amplitude G P x ≠ 0) (r : Fin k) :
    atCell G P r ≤ b ↔ r≤j := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Pivot
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Selecting the next lower strip by its first equal-letter position -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

variable {t : Fin k}

def insertionWord (x : Word k d) (j : Fin k) : Prop :=
  (∀ r t, r≤t → t≠j → x r ≤ x t) ∧ (∀ r t, r<j → j<t → x r < x t)

def beforePeak (x : Word k d) (i j : Fin k) : Prop :=
  i<j ∧ x j < x i ∧ (∀ t, t < i → x t < x i) ∧ (∀ t, i≤t → t<j → x t=x i)

theorem peak_exists (hx : insertionWord x j) (hm : ¬ Monotone x) : ∃ i, beforePeak x i j := by sorry

theorem single_peak (hx : beforePeak x i j) (hy : beforePeak x t j) : i=t := by sorry

def insertShift (x : Word k d) (i j : Fin k) : Word k d :=
  fun t => if t=i then x j else if t=j then x i else x t

theorem insertShift_restore (hp : beforePeak x i j) :
    blockShift (insertShift x i j) i j (x i) = x := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Shift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Invariants for descending through successively lower alphabet levels -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

variable {t : Fin k}

theorem peak_top (hx : insertionWord x j) (hp : beforePeak x i j) (t : Fin k) :
    x t ≤ x i ↔ t≤j := by sorry

theorem insertShift_left (hp : beforePeak x i j) (ht : t < i) :
    insertShift x i j t = x t := by sorry

theorem insertShift_above (hp : beforePeak x i j) (ht : j<t) :
    insertShift x i j t = x t := by sorry

theorem insertShift_const (hp : beforePeak x i j) :
    constantBlock (insertShift x i j) i j (x i) := by sorry

theorem insertShift_cut (hx : insertionWord x j) (hp : beforePeak x i j) :
    beforeCut (insertShift x i j) i (x i) := by sorry

theorem insertShift_word (hx : insertionWord x j) (hp : beforePeak x i j) :
    insertionWord (insertShift x i j) i := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Invariant
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The old path is column-strict and resolves equal letters by the destination tableau -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

variable {t : Fin k}

def insertionPath (x : Word k d) (G : SSYT μ d) (P : SYT μ) (j : Fin k) :=
  (∀ r t : Fin k, r<t → t<j → x r = x t →
    col (P.val.symm r) ≠ col (P.val.symm t)) ∧
  ∀ r t : Fin k, r<t → t<j → x r = x t → atCell G P r ≤ atCell G P t

theorem insertionPath_move (hp : beforePeak x i j) (hu : insertionPath x G P j)
    (he : ∀ t, t < i → Q.val.symm t = P.val.symm t) :
    insertionPath (insertShift x i j) G Q i := by sorry

theorem insertionPath_initial (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d) (a : Fin d) :
    insertionPath (withLetter a (letters G)) H (grow h (growthPath h G H)) (Fin.last k) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Strip Gap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # No zero denominators on any recursively encountered strip -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

variable {t : Fin k}

theorem active_gap (hp : beforePeak x i j) (hu : insertionPath x G P j)
    (hit : i<t) (htj : t≤j) : contentGap P i t ≠ 0 := by sorry

theorem active_crossing (hp : beforePeak x i j) (hu : insertionPath x G P j) :
    crossingWeight P i j 0 * contentGap P i j ≠ 0 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Rotate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit interior cycle used by the insertion recurrence -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

variable {t : Fin k}

def turnIndex (i j t : Fin k) : Fin k :=
  if t=j then i else if h : i≤t ∧ t<j then ⟨t.val+1,Nat.lt_of_le_of_lt (show t.val+1≤j.val from h.2) j.isLt⟩ else t

theorem turnIndex_injective (hij : i≤j) : Function.Injective (turnIndex i j) := by sorry

def turnSegment (i j : Fin k) : Perm k :=
  if h : i≤j then Equiv.ofBijective (turnIndex i j)
    (Finite.injective_iff_bijective.mp (turnIndex_injective h)) else 1

def rotated (P : SYT μ) (i j : Fin k) : SYT μ :=
  let Q := P.val.trans (turnSegment i j)
  if h : StrictMono Q then ⟨Q,h⟩ else P

theorem slide_rotate (hij : i≤j) (hs : slides P Q i j) : rotated P i j = Q := by sorry

theorem rotated_before (hij : i≤j) (P : SYT μ) (ht : t < i) :
    (rotated P i j).val.symm t = P.val.symm t := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Kernel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single arithmetic transition applies at every letter level -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

variable {t : Fin k}

def keepStrip (x : Word k d) (G : SSYT μ d) (P : SYT μ) (i j : Fin k) :=
  atCell G P j < x i ∧ ∀ t, i≤t → t<j → atCell G P t = x i

def stripMultiplier (x : Word k d) (G : SSYT μ d) (P : SYT μ) (i j : Fin k) : ℝ :=
  if keepStrip x G P i j then slideFactor P i j
  else if constantBlock (atCell G P) i j (x i) then crossingRatio P i j else 0

def stripPath (x : Word k d) (G : SSYT μ d) (P : SYT μ) (i j : Fin k) :=
  if keepStrip x G P i j then rotated P i j else P

theorem active_choice (hx : insertionWord x j) (hp : beforePeak x i j)
    (hu : insertionPath x G P j) (ha : amplitude G P x ≠ 0) :
    keepStrip x G P i j ∨ constantBlock (atCell G P) i j (x i) := by sorry

theorem stripPath_valid (hp : beforePeak x i j) (hu : insertionPath x G P j) :
    insertionPath (insertShift x i j) G (stripPath x G P i j) i := by sorry

theorem strip_transition (hx : insertionWord x j) (hp : beforePeak x i j)
    (hu : insertionPath x G P j) :
    amplitude G P x =
      stripMultiplier x G P i j * amplitude G (stripPath x G P i j) (insertShift x i j) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Arithmetic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Eliminating the word amplitudes by a finite strip descent of depth at most the alphabet size -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

variable {t : Fin k}

def peakSet (x : Word k d) (j : Fin k) := Finset.univ.filter (fun i => beforePeak x i j)

theorem peakSet_mem (h : (peakSet x j).Nonempty) :
    beforePeak x ((peakSet x j).min' h) j := by sorry

theorem peakSet_empty (hx : insertionWord x j) (h : ¬ (peakSet x j).Nonempty) :
    Monotone x := by sorry

def stripBase (G : SSYT μ d) (P : SYT μ) (x : Word k d) : ℝ :=
  if atCell G P = x then Real.sqrt (Strip.mass G P) else 0

noncomputable def stripDescent (G : SSYT μ d) : ℕ → SYT μ → Word k d → Fin k → ℝ
  | 0, P, x, _ => stripBase G P x
  | m+1, P, x, j =>
    if h : (peakSet x j).Nonempty then
      let i := (peakSet x j).min' h
      stripMultiplier x G P i j * stripDescent G m (stripPath x G P i j) (insertShift x i j) i
    else stripBase G P x

theorem strip_terminal (G : SSYT μ d) (P : SYT μ) (x : Word k d) (hx : Monotone x) :
    amplitude G P x = growthScale μ * stripBase G P x := by sorry

theorem strip_descent_exact (m : ℕ) (hx : insertionWord x j) (hu : insertionPath x G P j)
    (hm : ∀ t, t<j → (x t).val<m) :
    amplitude G P x = growthScale μ * stripDescent G m P x j := by sorry

theorem insertionWord_last (G : SSYT μ d) (a : Fin d) :
    insertionWord (withLetter a (letters G)) (Fin.last k) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Evaluation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A canonical real orthogonal CG matrix evaluated without symmetric-group Fourier sums -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

variable {t : Fin k}

def evaluatedGrowth (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d) : ℝ :=
  let P := growthPath h G H
  SmallFourier.coefficient μ s *
    stripDescent H d (grow h P) (withLetter a (letters G)) (Fin.last k) / Real.sqrt (Strip.mass G P)

theorem growth_evaluated (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d) :
    growthRatio h a G H = evaluatedGrowth h a G H := by sorry

def evaluatedCG (μ : Shape k) (d : ℕ) : Matrix (LetterResults μ d) (LetterChoices μ d) ℝ :=
  Matrix.of fun r j => evaluatedGrowth r.1.property j.2 j.1 r.2

theorem evaluatedCG_apply (r : LetterResults μ d) (j : LetterChoices μ d) :
    evaluatedCG μ d r j = letterBranch r j := by sorry

theorem evaluatedCG_orthogonal (μ : Shape k) (d : ℕ) :
    (evaluatedCG μ d).transpose * evaluatedCG μ d = 1 ∧
      evaluatedCG μ d * (evaluatedCG μ d).transpose = 1 := by sorry

theorem evaluatedCG_step (h : Covers μ s) (a : Fin d) (H : SSYT s d)
    (P : SYT μ) (x : Word k d) :
    amplitude H (grow h P) (withLetter a x) =
      ∑ G : SSYT μ d, evaluatedCG μ d ⟨⟨s,h⟩,H⟩ (G,a) * amplitude G P x := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Corners
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The Plancherel factor as a product of adjacent row-length ratios -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

def safeGap (z : ℝ) : ℝ := if z=0 then 1 else z

theorem safeGap_ne (z : ℝ) : safeGap z ≠ 0 := by sorry

def rowDelta (L : ℕ → ℕ) (z : ℝ) (r : ℕ) :=
  safeGap (z + r + 1 - L r) / safeGap (z + r + 1 - L (r+1))

def rowPlancherel (L : ℕ → ℕ) (z : ℝ) (m : ℕ) :=
  (safeGap (z - L 0))⁻¹ * ∏ r ∈ Finset.range m, rowDelta L z r

theorem chain_content (μ : Shape k) (j : Option (Down μ)) :
    SmallCorner.x (chain μ j) = fresh (nextRow j) := by sorry

theorem rowPlancherel_corners (μ : Shape k) (z : ℝ) :
    rowPlancherel (lengths μ) z k =
      (∏ j : Down μ, safeGap (z-SmallCorner.y j)) / ∏ t : Up μ, safeGap (z-SmallCorner.x t) := by sorry

theorem rowPlancherel_shape (u : Up μ) :
    SmallFourier.probability μ u.val = rowPlancherel (lengths μ) (SmallCorner.x u) k := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Rows Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Telescoping the Plancherel charge over every occupied row -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

theorem rowPlancherel_stable (μ : Shape k) (z : ℝ) (hm : Tableaux.height μ ≤ m)
    (hn : m≤n) :
    rowPlancherel (lengths μ) z m = rowPlancherel (lengths μ) z n := by sorry

theorem rowPlancherel_eval (h : Covers μ s) (hd : Tableaux.height μ ≤ d) :
    SmallFourier.probability μ s = rowPlancherel (lengths μ) (content (extra h)) d := by sorry

def gapStep (z : ℝ) := safeGap z / safeGap (z+1)
def cornerCell (z : ℝ) := safeGap z ^ 2 / (safeGap (z+1) * safeGap (z-1))

theorem gapStep_ne (z : ℝ) : gapStep z ≠ 0 := by sorry

theorem cornerCell_step (z : ℝ) : cornerCell z = gapStep z / gapStep (z-1) := by sorry

theorem corner_row (z : ℝ) (m : ℕ) :
    ∏ c ∈ Finset.range m, cornerCell (z-c) = gapStep z / gapStep (z-m) := by sorry

theorem rowPlancherel_delta (L : ℕ → ℕ) (z : ℝ) (m : ℕ) :
    rowPlancherel L z m =
    (safeGap z)⁻¹ * (∏ r ∈ Finset.range m, gapStep (z+r) / gapStep (z+r-L r)) *
      (safeGap (z+m)/safeGap (z+m-L m)) := by sorry

theorem rowPlancherel_product (L : ℕ → ℕ) (z : ℝ) (hm : L m=0) :
    rowPlancherel L z m =
      (safeGap z)⁻¹ * ∏ r ∈ Finset.range m, ∏ c ∈ Finset.range (L r), cornerCell (z+r-c) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Window
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Products over cells of nested lower ideals -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

def rowExtent (D : Finset (Cell μ)) (r : ℕ) :=
  D.sup (fun c => if (row c).val = r then (col c).val + 1 else 0)

theorem rowExtent_mem {D : Finset (Cell μ)} (hd : IsLowerSet (D:Set (Cell μ))) (r c : ℕ) :
    c < rowExtent D r ↔ ∃ a ∈ D, (row a).val = r ∧ (col a).val = c := by sorry

theorem rowExtent_le {D : Finset (Cell μ)} (hd : IsLowerSet (D:Set (Cell μ)))
    (r : ℕ) : rowExtent D r ≤ lengths μ r := by sorry

theorem rowExtent_univ (μ : Shape k) :
    rowExtent (Finset.univ : Finset (Cell μ)) = lengths μ := by sorry

theorem window_prod {A B : Finset (Cell μ)} (ha : IsLowerSet (A:Set (Cell μ)))
    (hb : IsLowerSet (B:Set (Cell μ))) (hd : ∀ a ∈ B, (row a).val < d) (f : ℝ → ℝ) :
    ∏ a ∈ B \ A, f (content a) =
      ∏ r ∈ Finset.range d, ∏ c ∈ Finset.Ico (rowExtent A r) (rowExtent B r), f (c-r) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Front
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The Plancherel charge at a moving tableau boundary -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

def beforeCells (P : SYT μ) (j : Fin k) := (Finset.Iio j).image P.val.symm

theorem beforeCells_mem (P : SYT μ) (j : Fin k) (a : Cell μ) :
    a∈beforeCells P j ↔ P.val a < j := by sorry

theorem beforeCells_lower (P : SYT μ) (j : Fin k) :
    IsLowerSet ((beforeCells P j):Set (Cell μ)) := by sorry

def frontCharge (P : SYT μ) (j : Fin k) :=
  (safeGap (atContent P j))⁻¹ * ∏ r ∈ Finset.Iio j, cornerCell (contentGap P r j)

theorem frontCharge_ne (P : SYT μ) (j : Fin k) : frontCharge P j ≠ 0 := by sorry

theorem frontCharge_rows (P : SYT μ) (j : Fin k)
    (hd : ∀ a ∈ beforeCells P j, (row a).val < d) :
    frontCharge P j = rowPlancherel (rowExtent (beforeCells P j)) (atContent P j) d := by sorry

theorem frontCharge_last (h : Covers μ s) (P : SYT μ) :
    frontCharge (grow h P) (Fin.last k) = SmallFourier.probability μ s := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Free
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Normalizing the moving one-letter intertwiner -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

def freePairs (x : Word k d) (j : Fin k) :=
  Finset.univ.filter (fun p : Fin k × Fin k =>
    p.1< p.2 ∧ x p.1 = x p.2 ∧ p.1≠j ∧ p.2≠j)

def freeMass (x : Word k d) (P : SYT μ) (j : Fin k) :=
  ∏ q ∈ freePairs x j, factor P q

theorem freePairs_mem (x : Word k d) (j : Fin k) (q : Fin k × Fin k) :
    q ∈ freePairs x j ↔ q.1< q.2 ∧ x q.1 = x q.2 ∧ q.1≠j ∧ q.2≠j := by sorry

theorem factor_gap (P : SYT μ) (r t : Fin k) :
    factor P (r,t) = 1 + (contentGap P r t)⁻¹ := by sorry

theorem freeMass_last (h : Covers μ s) (G : SSYT μ d) (P : SYT μ) (a : Fin d) :
    freeMass (withLetter a (letters G)) (grow h P) (Fin.last k) = mass G P := by sorry

def normalizedBranch (x : Word k d) (G : SSYT μ d) (P : SYT μ) (j : Fin k) :=
  (amplitude G P x / growthScale μ) *
    Real.sqrt |frontCharge P j| / Real.sqrt |freeMass x P j|

theorem growth_normalized (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d) :
    growthRatio h a G H = normalizedBranch (withLetter a (letters G))
      H (grow h (growthPath h G H)) (Fin.last k) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Turn
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Free-pair invariance through a retained strip -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

theorem turnSegment_apply (hij : i≤j) (t : Fin k) :
    turnSegment i j t = turnIndex i j t := by sorry

theorem turnSegment_top (hij : i≤j) : turnSegment i j j = i := by sorry

theorem turnSegment_lt (hij : i≤j) {r t : Fin k} (hr : r≠j) (ht : t≠j) :
    turnSegment i j r < turnSegment i j t ↔ r<t := by sorry

theorem turnSegment_letter (hp : beforePeak x i j) (t : Fin k) :
    insertShift x i j (turnSegment i j t) = x t := by sorry

theorem turnSegment_cell (hij : i≤j) (hs : slides P Q i j) (t : Fin k) :
    Q.val.symm (turnSegment i j t) = P.val.symm t := by sorry

theorem turnSegment_pairs (hp : beforePeak x i j) (r t : Fin k) :
    (turnSegment i j r,turnSegment i j t) ∈ freePairs (insertShift x i j) i ↔
      (r,t) ∈ freePairs x j := by sorry

theorem freeMass_retained (hp : beforePeak x i j) (hs : slides P Q i j) :
    freeMass x P j = freeMass (insertShift x i j) Q i := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Retain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A retained strip gives exactly the identity coefficient -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

theorem retained_gap (hr : p<j) (hh : atCell G P j < atCell G P p) :
    contentGap P p j ≤ -2 ∨ 2 ≤ contentGap P p j := by sorry

theorem charge_cosine (h : z ≤ -2 ∨ 2 ≤ z) :
    gapCosine z * Real.sqrt |cornerCell z| = 1 := by sorry

theorem frontCharge_slide (hij : i≤j) (hs : slides P Q i j) :
    frontCharge P j = frontCharge Q i * ∏ r ∈ Finset.Ico i j, cornerCell (contentGap P r j) := by sorry

theorem normalized_retained (hx : insertionWord x j) (hp : beforePeak x i j)
    (hu : insertionPath x G P j) (ht : keepStrip x G P i j) :
    normalizedBranch x G P j = normalizedBranch (insertShift x i j) G (rotated P i j) i := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Replace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Cancellation of spectator pairs at a changed strip -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

def innerFree (x : Word k d) (P : SYT μ) (i j : Fin k) :=
  ∏ q ∈ freePairs x j with ¬ (q.1=i ∨ q.2=i), factor P q

def leaving (P : SYT μ) (i j : Fin k) := ∏ r ∈ Finset.Ioo i j, factor P (i,r)
def arriving (P : SYT μ) (i j : Fin k) := ∏ r ∈ Finset.Ioo i j, factor P (r,j)

theorem freeMass_leaving (hx : insertionWord x j) (hp : beforePeak x i j) (P : SYT μ) :
    freeMass x P j = leaving P i j * innerFree x P i j := by sorry

theorem freeMass_arriving (hx : insertionWord x j) (hp : beforePeak x i j) (P : SYT μ) :
    freeMass (insertShift x i j) P i = arriving P i j * innerFree x P i j := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Entry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Strict positivity of the leaving and arriving strip factors -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

variable {t : Fin k}

theorem separated_factor (h : i<t) (hn : col (P.val.symm i) ≠ col (P.val.symm t))
    (hs : ¬(row (P.val.symm i) < row (P.val.symm t) ∧
      col (P.val.symm i) < col (P.val.symm t))) :
    0 < factor P (i,t) ∧ contentGap P i t ≠ 0 := by sorry

theorem peak_factor (hp : beforePeak x i j) (hu : insertionPath x G P j)
    (hit : i<t) (htj : t<j) : 0 < factor P (i,t) ∧ contentGap P i t ≠ 0 := by sorry

theorem equalCell_factor (htj : t<j) (he : atCell G P t = atCell G P j) :
    0 < factor P (t,j) ∧ contentGap P t j ≠ 0 := by sorry

theorem leaving_positive (hp : beforePeak x i j) (hu : insertionPath x G P j) :
    0 < leaving P i j := by sorry

theorem arriving_positive (hij : i<j) (hc : constantBlock (atCell G P) i j b) :
    0 < arriving P i j := by sorry

theorem leaving_ratio (hp : beforePeak x i j) (hu : insertionPath x G P j) :
    crossingRatio P i j = leaving P i j / contentGap P i j := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Reduced
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit signed reduced coefficient at an exchanged strip -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

variable {t : Fin k}

def exchangeEntry (P : SYT μ) (i j : Fin k) :=
  Real.sqrt |frontCharge P j / frontCharge P i * leaving P i j * arriving P i j| /
    contentGap P i j

theorem exchange_algebra (A B L R M W U V : ℝ) (hL : 0<L) (hR : 0<R) (hV : V ≠ 0) :
    L / W * A / B * Real.sqrt |U| / Real.sqrt |L*M| =
      Real.sqrt |U/V*L*R| / W * (A / B * Real.sqrt |V| / Real.sqrt |R*M|) := by sorry

theorem normalized_exchanged (hx : insertionWord x j) (hp : beforePeak x i j)
    (hu : insertionPath x G P j) (hc : constantBlock (atCell G P) i j (x i)) :
    normalizedBranch x G P j = exchangeEntry P i j *
      normalizedBranch (insertShift x i j) G P i := by sorry

theorem normalized_inactive (hx : insertionWord x j) (hp : beforePeak x i j)
    (hu : insertionPath x G P j) (hk : ¬ keepStrip x G P i j)
    (hc : ¬ constantBlock (atCell G P) i j (x i)) :
    normalizedBranch x G P j = 0 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Seed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The initial column of the reduced matrix -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

variable {t : Fin k}

def seedProduct (x : Word k d) (P : SYT μ) (j : Fin k) :=
  ∏ t ∈ Finset.Iio j with x t=x j, factor P (t,j)

def seedEntry (x : Word k d) (P : SYT μ) (j : Fin k) :=
  Real.sqrt |frontCharge P j * seedProduct x P j|

theorem sorted_refinement (hx : Monotone x) (he : atCell G P = x) :
    x = letters G ∧ Refines G P := by sorry

theorem seed_mass (hx : Monotone x) (he : atCell G P = x) (hs : ∀ r, j<r → x j<x r) :
    mass G P = seedProduct x P j * freeMass x P j := by sorry

theorem normalized_terminal (hx : Monotone x) (hs : ∀ r, j<r → x j<x r)
    (P : SYT μ) (G : SSYT μ d) :
    normalizedBranch x G P j = if atCell G P = x then seedEntry x P j else 0 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Telescope
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Telescoping the leaving and arriving products on each row -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

variable {t : Fin k}

def stripQuotient (z : ℝ) := safeGap (z+1) / safeGap z

theorem factor_quotient (hp : 0 < factor P (i,t)) (hg : contentGap P i t ≠ 0) :
    factor P (i,t) = stripQuotient (contentGap P i t) := by sorry

def rowLeave (A B : ℕ → ℕ) (z : ℝ) (d : ℕ) :=
  ∏ r ∈ Finset.range d, safeGap (B r-r-z) / safeGap (A r-r-z)

def rowArrive (A B : ℕ → ℕ) (z : ℝ) (d : ℕ) :=
  ∏ r ∈ Finset.range d, safeGap (z+r+1-A r) / safeGap (z+r+1-B r)

theorem leave_Ico (z : ℝ) (r : ℕ) (hm : m≤n) :
    ∏ c ∈ Finset.Ico m n, stripQuotient (c-r-z) =
      safeGap (n-r-z) / safeGap (m-r-z) := by sorry

theorem arrive_Ico (z : ℝ) (r : ℕ) (hm : m≤n) :
    ∏ c ∈ Finset.Ico m n, stripQuotient (z-(c-r)) =
      safeGap (z+r+1-m) / safeGap (z+r+1-n) := by sorry

theorem leave_window {A B : Finset (Cell μ)} (ha : IsLowerSet (A:Set (Cell μ)))
    (hb : IsLowerSet (B:Set (Cell μ))) (hab : A ⊆ B)
    (hd : ∀ a ∈ B, (row a).val < d) (z : ℝ) :
    ∏ a ∈ B \ A, stripQuotient (content a-z) = rowLeave (rowExtent A) (rowExtent B) z d := by sorry

theorem arrive_window {A B : Finset (Cell μ)} (ha : IsLowerSet (A:Set (Cell μ)))
    (hb : IsLowerSet (B:Set (Cell μ))) (hab : A ⊆ B)
    (hd : ∀ a ∈ B, (row a).val < d) (z : ℝ) :
    ∏ a ∈ B \ A, stripQuotient (z-content a) = rowArrive (rowExtent A) (rowExtent B) z d := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Row Exchange
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Row-only evaluation of the signed reduced coefficient -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

variable {t : Fin k}

def throughCells (P : SYT μ) (i : Fin k) := Finset.univ.filter (fun a => P.val a ≤ i)

theorem throughCells_mem (P : SYT μ) (i : Fin k) (a : Cell μ) :
    a∈throughCells P i ↔ P.val a ≤ i := by sorry

theorem throughCells_lower (P : SYT μ) (i : Fin k) :
    IsLowerSet ((throughCells P i):Set (Cell μ)) := by sorry

theorem throughCells_sub (P : SYT μ) (h : i<j) : throughCells P i ⊆ beforeCells P j := by sorry

theorem throughCells_gap (P : SYT μ) (i j : Fin k) :
    beforeCells P j \ throughCells P i = (Finset.Ioo i j).image P.val.symm := by sorry

theorem beforeCells_bound (G : SSYT μ d) (P : SYT μ) (j : Fin k) :
    ∀ a ∈ beforeCells P j, (row a).val < d := by sorry

def exchangeRows (A C B : ℕ → ℕ) (v u : ℝ) (d : ℕ) :=
  Real.sqrt |rowPlancherel B u d / rowPlancherel A v d *
    rowLeave C B v d * rowArrive C B u d| / (u-v)

theorem exchangeEntry_rows (hp : beforePeak x i j) (hu : insertionPath x G P j)
    (hc : constantBlock (atCell G P) i j (x i)) :
    exchangeEntry P i j = exchangeRows (rowExtent (beforeCells P i))
      (rowExtent (throughCells P i)) (rowExtent (beforeCells P j))
      (atContent P i) (atContent P j) d := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Row Seed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Row-only evaluation of the insertion column -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

variable {t : Fin k}

def levelsBelow (G : SSYT μ d) (b : Fin d) :=
  Finset.univ.filter (fun a => G.val a < b)

theorem levelsBelow_mem (G : SSYT μ d) (b : Fin d) (a : Cell μ) :
    a∈levelsBelow G b ↔ G.val a < b := by sorry

theorem levelsBelow_lower (G : SSYT μ d) (b : Fin d) :
    IsLowerSet ((levelsBelow G b):Set (Cell μ)) := by sorry

def seedRows (C B : ℕ → ℕ) (u : ℝ) (d : ℕ) :=
  Real.sqrt |rowPlancherel B u d * rowArrive C B u d|

theorem seedEntry_rows (hx : Monotone x) (he : atCell G P = x) (j : Fin k) :
    seedEntry x P j = seedRows (rowExtent (levelsBelow G (x j)))
      (rowExtent (beforeCells P j)) (atContent P j) d := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Mark
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Detecting one-box extensions by the difference of row arrays -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

variable {t : Fin k}

open Tableaux (gt gt_lower gt_mem)
variable {A B C D : Finset (Cell μ)} {a : Cell μ}

def moreAt (L U : ℕ → ℕ) (r : ℕ) := ∀ n, U n = L n + if n=r then 1 else 0
def moreRows (L U : ℕ → ℕ) := ∃ r, moreAt L U r
def newRow (L U : ℕ → ℕ) := if h : moreRows L U then Classical.choose h else 0
def newSite (L U : ℕ → ℕ) := (newRow L U,L (newRow L U))
def newContent (L U : ℕ → ℕ) : ℝ := (newSite L U).2 - ((newSite L U).1:ℝ)

theorem moreAt_unique {L U : ℕ → ℕ} {r s : ℕ} (h : moreAt L U r) (h' : moreAt L U s) :
    r=s := by sorry

theorem newRow_eq {L U : ℕ → ℕ} {r : ℕ} (h : moreAt L U r) : newRow L U = r := by sorry

theorem rowExtent_at (ha : IsLowerSet (A:Set (Cell μ))) (a : Cell μ) :
    (col a).val < rowExtent A (row a).val ↔ a∈A := by sorry

theorem rowExtent_eq (ha : IsLowerSet (A:Set (Cell μ)))
    (hb : IsLowerSet (B:Set (Cell μ))) :
    rowExtent A = rowExtent B ↔ A=B := by sorry

def addedCell (A B : Finset (Cell μ)) (a : Cell μ) := a∉A ∧ B=insert a A

theorem moreAt_cell (ha : IsLowerSet (A:Set (Cell μ))) (hb : IsLowerSet (B:Set (Cell μ)))
    (h : addedCell A B a) :
    moreAt (rowExtent A) (rowExtent B) (row a).val ∧ rowExtent A (row a).val = (col a).val := by sorry

theorem cell_moreAt (ha : IsLowerSet (A:Set (Cell μ))) (hb : IsLowerSet (B:Set (Cell μ)))
    (h : moreRows (rowExtent A) (rowExtent B)) : ∃ a, addedCell A B a := by sorry

theorem newSite_cell (ha : IsLowerSet (A:Set (Cell μ))) (hb : IsLowerSet (B:Set (Cell μ)))
    (h : addedCell A B a) :
    newSite (rowExtent A) (rowExtent B) = ((row a).val,(col a).val) := by sorry

theorem newContent_cell (ha : IsLowerSet (A:Set (Cell μ))) (hb : IsLowerSet (B:Set (Cell μ)))
    (h : addedCell A B a) :
    newContent (rowExtent A) (rowExtent B) = content a := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Levels
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # GT invariants at a descending alphabet threshold -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

variable {t : Fin k}

open Tableaux (gt gt_lower gt_mem)
variable {A B C D : Finset (Cell μ)} {a : Cell μ}

def priorCells (x : Word k d) (P : SYT μ) (j : Fin k) (m : ℕ) :=
  (beforeCells P j).filter (fun a => (x (P.val a)).val < m)

def priorRows (x : Word k d) (P : SYT μ) (j : Fin k) (m : ℕ) :=
  rowExtent (priorCells x P j m)
def gtRows (G : SSYT μ d) (m : ℕ) := rowExtent (gt G m)

theorem priorCells_mem (x : Word k d) (P : SYT μ) (j t : Fin k) (m : ℕ) :
    P.val.symm t∈priorCells x P j m ↔ t<j ∧ (x t).val < m := by sorry

theorem priorCells_lower (hx : insertionWord x j) (P : SYT μ) (m : ℕ) :
    IsLowerSet ((priorCells x P j m):Set (Cell μ)) := by sorry

structure AtLevel (x : Word k d) (G : SSYT μ d) (P : SYT μ) (j : Fin k) (m : ℕ) : Prop where
  word : insertionWord x j
  path : insertionPath x G P j
  line : ∀ r, (x r).val<m ↔ r≤j
  goal : ∀ r, (atCell G P r).val<m ↔ r≤j
  tail : ∀ r, j<r → atCell G P r=x r

theorem top_level (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d) :
    AtLevel (withLetter a (letters G)) H (grow h (growthPath h G H)) (Fin.last k) d := by sorry

theorem level_prior (hv : AtLevel x G P j m) : priorCells x P j m = beforeCells P j := by sorry

theorem level_goal (hv : AtLevel x G P j m) : gt G m = throughCells P j := by sorry

theorem level_cell (hv : AtLevel x G P j m) :
    addedCell (priorCells x P j m) (gt G m) (P.val.symm j) := by sorry

theorem level_content (hv : AtLevel x G P j m) :
    newContent (priorRows x P j m) (gtRows G m) = atContent P j := by sorry

theorem level_site (hv : AtLevel x G P j m) :
    newSite (priorRows x P j m) (gtRows G m) =
      ((row (P.val.symm j)).val,(col (P.val.symm j)).val) := by sorry

theorem level_top_peak (hv : AtLevel x G P j (m+1)) (ha : (x j).val < m)
    (ht : ∃ r, r<j ∧ (x r).val=m) : ∃ i, beforePeak x i j ∧ (x i).val=m := by sorry

theorem prior_peak (hp : beforePeak x i j) (he : (x i).val=m) (P : SYT μ) :
    priorCells x P j m = beforeCells P i := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Level Move
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Descent of both GT chains and their horizontal strips -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

variable {t : Fin k}

open Tableaux (gt gt_lower gt_mem)
variable {A B C D : Finset (Cell μ)} {a : Cell μ}

theorem shifted_rows (hp : beforePeak x i j) (he : (x i).val=m)
    (hQ : ∀ t, t < i → Q.val.symm t = P.val.symm t) (hn : n≤m) :
    priorRows (insertShift x i j) Q i n = priorRows x P j n := by sorry

theorem added_before (ha : addedCell (beforeCells P i) (gt G m) (P.val.symm t))
    (r : Fin k) : (atCell G P r).val < m ↔ r < i ∨ r=t := by sorry

theorem level_location (hv : AtLevel x G P j (m+1)) (hp : beforePeak x i j)
    (_he : (x i).val=m) (ha : addedCell (beforeCells P i) (gt G m) (P.val.symm t)) :
    t=j ∨ t=i := by sorry

theorem level_shifted (hv : AtLevel x G P j (m+1)) (hp : beforePeak x i j)
    (he : (x i).val=m)
    (hQ : ∀ t, t < i → Q.val.symm t = P.val.symm t)
    (hg : ∀ r, (atCell G Q r).val<m ↔ r≤ i)
    (hh : constantBlock (atCell G Q) i j (x i))
    (hu : ∀ t, j<t → Q.val.symm t = P.val.symm t) :
    AtLevel (insertShift x i j) G Q i m := by sorry

theorem level_changed (hv : AtLevel x G P j (m+1)) (hp : beforePeak x i j)
    (he : (x i).val=m) (ha : addedCell (beforeCells P i) (gt G m) (P.val.symm i)) :
    constantBlock (atCell G P) i j (x i) ∧ AtLevel (insertShift x i j) G P i m := by sorry

theorem level_retained (hv : AtLevel x G P j (m+1)) (hp : beforePeak x i j)
    (he : (x i).val=m) (ha : addedCell (beforeCells P i) (gt G m) (P.val.symm j)) :
    keepStrip x G P i j ∧ AtLevel (insertShift x i j) G (rotated P i j) i m := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Level Support
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Excluding incompatible GT differences and skipping empty levels -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

variable {t : Fin k}

open Tableaux (gt gt_lower gt_mem)
variable {A B C D : Finset (Cell μ)} {a : Cell μ}

theorem empty_prior (hv : AtLevel x G P j (m+1)) (ht : ¬∃ r, r<j ∧ (x r).val=m) :
    priorCells x P j m = beforeCells P j := by sorry

theorem empty_bound (hv : AtLevel x G P j (m+1)) (ht : ¬∃ r, r<j ∧ (x r).val=m)
    (ha : (x j).val<m) (r : Fin k) : (x r).val<m ↔ r≤j := by sorry

theorem empty_level (hv : AtLevel x G P j (m+1)) (ht : ¬∃ r, r<j ∧ (x r).val=m)
    (ha : (x j).val<m) (hc : addedCell (priorCells x P j m) (gt G m) (P.val.symm t)) :
    t=j ∧ AtLevel x G P j m := by sorry

theorem level_incompatible (hv : AtLevel x G P j (m+1)) (hm : m<d) (ha : (x j).val<m)
    (hn : ¬moreRows (priorRows x P j m) (gtRows G m)) :
    normalizedBranch x G P j = 0 := by sorry

theorem same_site_iff (hv : AtLevel x G P j (m+1))
    (ha : addedCell (priorCells x P j m) (gt G m) (P.val.symm t)) :
    newSite (priorRows x P j m) (gtRows G m) =
      newSite (priorRows x P j (m+1)) (gtRows G (m+1)) ↔ t=j := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Product of explicitly calculated reduced GT entries -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

variable {t : Fin k}

open Tableaux (gt gt_lower gt_mem)
variable {A B C D : Finset (Cell μ)} {a : Cell μ}

def gtEntry (d a m : ℕ) (A B C D : ℕ → ℕ) : ℝ :=
  if m<a then if B=D then 1 else 0
  else if m=a then seedRows C B (newContent B D) d
  else if moreRows A C then
    if newSite A C = newSite B D then 1
    else exchangeRows A C B (newContent A C) (newContent B D) d
  else 0

def gtProduct (d a : ℕ) (X Y : ℕ → ℕ → ℕ) (m : ℕ) : ℝ :=
  ∏ r ∈ Finset.range m, gtEntry d a r (X r) (X (r+1)) (Y r) (Y (r+1))

theorem gtProduct_succ (d a : ℕ) (X Y : ℕ → ℕ → ℕ) (m : ℕ) :
    gtProduct d a X Y (m+1) =
      gtEntry d a m (X m) (X (m+1)) (Y m) (Y (m+1)) * gtProduct d a X Y m := by sorry

theorem gtProduct_congr {X Y Z : ℕ → ℕ → ℕ} (d a : ℕ)
    (h : ∀ r, r≤m → X r=Y r) : gtProduct d a X Z m = gtProduct d a Y Z m := by sorry

theorem gtProduct_below (X Y : ℕ → ℕ → ℕ) (d m : ℕ) :
    gtProduct d m X Y m = if ∀ r, r<m → X (r+1)=Y (r+1) then 1 else 0 := by sorry

theorem terminal_level (hv : AtLevel x G P j (m+1)) (he : (x j).val=m) :
    Monotone x ∧ ∀ r, j<r → x j<x r := by sorry

theorem terminal_levels_iff (hv : AtLevel x G P j (m+1)) (he : (x j).val=m) :
    (∀ r, r<m → priorRows x P j (r+1)=gtRows G (r+1)) ↔ atCell G P=x := by sorry

theorem terminal_product (hv : AtLevel x G P j (m+1)) (he : (x j).val=m) :
    normalizedBranch x G P j =
      gtProduct d (x j).val (priorRows x P j) (gtRows G) (m+1) := by sorry

end FourierSchur.SmallUniform

end
end
