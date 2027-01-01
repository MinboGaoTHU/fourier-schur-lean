import Reference.Uniformity.BranchPositive

-- Small Uniform Chronology Branch Level Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact product formula through all alphabet levels -/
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

theorem level_exchange (hv : AtLevel x G P j (m+1)) (hp : beforePeak x i j)
    (he : (x i).val=m) (hc : addedCell (priorCells x P j m) (gt G m) (P.val.symm i)) :
    exchangeEntry P i j =
      exchangeRows (priorRows x P j m) (gtRows G m) (priorRows x P j (m+1))
        (newContent (priorRows x P j m) (gtRows G m))
        (newContent (priorRows x P j (m+1)) (gtRows G (m+1))) d := by sorry

theorem normalized_product (hv : AtLevel x G P j m) (hd : m≤d) :
    normalizedBranch x G P j = gtProduct d (x j).val (priorRows x P j) (gtRows G) m := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact orthogonal one-letter transform from GT arrays only -/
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

theorem prior_initial (h : Covers μ s) (G : SSYT μ d) (P : SYT μ) (hp : Refines G P)
    (b : Fin d) :
    priorRows (withLetter b (letters G)) (grow h P) (Fin.last k) = gtRows G := by sorry

theorem growth_gtProduct (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d) :
    growthRatio h a G H = gtProduct d a.val (gtRows G) (gtRows H) d := by sorry

def gtMatrix (μ : Shape k) (d : ℕ) : Matrix (LetterResults μ d) (LetterChoices μ d) ℝ :=
  Matrix.of fun r c => gtProduct d c.2.val (gtRows c.1) (gtRows r.2) d

theorem gtMatrix_apply (r : LetterResults μ d) (c : LetterChoices μ d) :
    gtMatrix μ d r c = letterBranch r c := by sorry

theorem gtMatrix_orthogonal (μ : Shape k) (d : ℕ) :
    (gtMatrix μ d).transpose * gtMatrix μ d = 1 ∧
      gtMatrix μ d * (gtMatrix μ d).transpose = 1 := by sorry

theorem gtMatrix_step (h : Covers μ s) (a : Fin d) (H : SSYT s d)
    (P : SYT μ) (x : Word k d) :
    amplitude H (grow h P) (withLetter a x) =
      ∑ G : SSYT μ d, gtMatrix μ d ⟨⟨s,h⟩,H⟩ (G,a) * amplitude G P x := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Chain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Admissibility and reconstruction data for classical GT chains -/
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

variable {L U V W : ℕ → ℕ} {X Y Z : ℕ → ℕ → ℕ}

def rowStrip (L U : ℕ → ℕ) := ∀ r, U (r+1) ≤ L r ∧ L r ≤ U r
def rowShape (L : ℕ → ℕ) (d : ℕ) := Antitone L ∧ ∀ r, d≤r → L r=0

structure RowChain (X : ℕ → ℕ → ℕ) (d : ℕ) : Prop where
  base : X 0=0
  step : ∀ m, m<d → rowStrip (X m) (X (m+1))
  full : ∀ m, d≤m → X m=X d

theorem strip_antitone (hs : rowStrip L U) : Antitone U := by sorry

theorem strip_lower_antitone (hs : rowStrip L U) : Antitone L := by sorry

theorem chain_mono (hc : RowChain X d) : Monotone X := by sorry

theorem chain_shape (hc : RowChain X d) (m : ℕ) : rowShape (X m) m := by sorry

theorem gtRows_mem (G : SSYT μ d) (m : ℕ) (a : Cell μ) :
    (col a).val < gtRows G m (row a).val ↔ (G.val a).val<m := by sorry

theorem gtRows_full (G : SSYT μ d) (hm : d≤m) : gtRows G m = lengths μ := by sorry

theorem gtRows_chain (G : SSYT μ d) : RowChain (gtRows G) d := by sorry

theorem gtRows_injective : Function.Injective (gtRows (μ:=μ) (d:=d)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Recover
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Realizing every interlacing array and its shape -/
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

variable {L U V W : ℕ → ℕ} {X Y Z : ℕ → ℕ → ℕ}

theorem chain_threshold (hc : RowChain X d) (he : X d=lengths μ) (a : Cell μ) :
    ∃ v : Fin d, ∀ m, v.val < m ↔ (col a).val < X m (row a).val := by sorry

theorem chain_realize (hc : RowChain X d) (he : X d=lengths μ) : ∃ G : SSYT μ d, gtRows G=X := by sorry

theorem rowShape_realize (hs : rowShape L d) : ∃ k, ∃ μ : Shape k, lengths μ = L := by sorry

theorem canonical_chain (hs : rowShape L d) : ∃ X, RowChain X d ∧ X d=L := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Cover
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Equivalence between added rows and actual Young covers -/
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

variable {L U V W : ℕ → ℕ} {X Y Z : ℕ → ℕ → ℕ}

theorem length_position (μ : Shape k) (p : Fin k × Fin k) :
    p∈μ.val ↔ p.2.val < lengths μ p.1.val := by sorry

theorem lengths_injective : Function.Injective (lengths (k:=k)) := by sorry

theorem cover_rows (h : Covers μ s) : moreRows (lengths μ) (lengths s) := by sorry

theorem longer_rows {r : ℕ} (h : moreAt L U r) : L≤U := by sorry

theorem moreRows_height (h : moreRows L U) (hs : rowShape U d) :
    ∃ r, r<d ∧ moreAt L U r := by sorry

theorem length_sum (μ : Shape k) (h : Tableaux.height μ≤m) :
    ∑ i ∈ Finset.range m, lengths μ i = k := by sorry

theorem rows_cover (hs : rowShape U d) (h : moreRows (lengths μ) U) :
    ∃ u : Up μ, lengths u.val = U := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Cut
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Restriction and unique one-strip extension of GT chains -/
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

variable {L U V W : ℕ → ℕ} {X Y Z : ℕ → ℕ → ℕ}

def cutRows (X : ℕ → ℕ → ℕ) (d : ℕ) := fun m => X (min m d)
def extendRows (X : ℕ → ℕ → ℕ) (d : ℕ) (L : ℕ → ℕ) :=
  fun m => if m≤d then X m else L

theorem cut_chain (hc : RowChain X (d+1)) : RowChain (cutRows X d) d := by sorry

theorem cut_top (X : ℕ → ℕ → ℕ) (d : ℕ) : cutRows X d d = X d := by sorry

theorem extend_chain (hc : RowChain X d) (hs : rowStrip (X d) L) :
    RowChain (extendRows X d L) (d+1) := by sorry

theorem cut_extend (hc : RowChain X d) (L : ℕ → ℕ) : cutRows (extendRows X d L) d=X := by sorry

theorem extend_cut (hc : RowChain X (d+1)) :
    extendRows (cutRows X d) d (X (d+1))=X := by sorry

theorem cut_injective {G H : SSYT μ (d+1)}
    (he : cutRows (gtRows G) d = cutRows (gtRows H) d) : G=H := by sorry

theorem cut_horizontal (G : SSYT μ (d+1)) : rowStrip (gtRows G d) (lengths μ) := by sorry

theorem cut_surjective (hc : RowChain X d) (hs : rowStrip (X d) (lengths μ)) :
    ∃ G : SSYT μ (d+1), cutRows (gtRows G) d=X := by sorry

theorem cut_eq (hx : RowChain X d) (hy : RowChain Y d) :
    X=Y ↔ ∀ r, r<d → X (r+1)=Y (r+1) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Trim
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Removing the padding row in the lower CG product -/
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

variable {L U V W : ℕ → ℕ} {X Y Z : ℕ → ℕ → ℕ}

theorem charge_pad (h : L d=0) (h' : L (d+1)=0) (z : ℝ) :
    rowPlancherel L z (d+1)=rowPlancherel L z d := by sorry

theorem leave_pad (h : L d=0) (h' : U d=0) (z : ℝ) :
    rowLeave L U z (d+1)=rowLeave L U z d := by sorry

theorem arrive_pad (h : L d=0) (h' : U d=0) (z : ℝ) :
    rowArrive L U z (d+1)=rowArrive L U z d := by sorry

theorem gtEntry_pad (hx : RowChain X (d+1)) (hy : RowChain Y (d+1)) (hm : m<d) (a : ℕ) :
    gtEntry (d+1) a m (X m) (X (m+1)) (Y m) (Y (m+1)) =
    gtEntry d a m (X m) (X (m+1)) (Y m) (Y (m+1)) := by sorry

theorem gtProduct_cut (hx : RowChain X (d+1)) (hy : RowChain Y (d+1)) (a : ℕ) :
    gtProduct (d+1) a X Y d = gtProduct d a (cutRows X d) (cutRows Y d) d := by sorry

theorem gtProduct_top (hx : RowChain X (d+1)) (hy : RowChain Y (d+1)) :
    gtProduct (d+1) d X Y d =
      if cutRows X d = cutRows Y d then 1 else 0 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Middle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Intermediate register after the lower-dimensional CG transform -/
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

variable {L U V W : ℕ → ℕ} {X Y Z : ℕ → ℕ → ℕ}

def lowerSource (d : ℕ) (B C A : ℕ → ℕ) : Prop :=
  rowShape A d ∧ rowStrip A B ∧ (A=C ∨ moreRows A C)

def upperTarget (d : ℕ) (B C D : ℕ → ℕ) : Prop :=
  rowShape D (d+1) ∧ rowStrip C D ∧ moreRows B D

structure BranchMid (μ : Shape k) (d : ℕ) where
  lower : ℕ → ℕ
  path : ℕ → ℕ → ℕ
  chain : RowChain path d
  source : lowerSource d (lengths μ) (path d) lower

theorem mid_ext {r t : BranchMid μ d} (h₁ : r.lower=t.lower) (h₂ : r.path=t.path) : r=t := by sorry

theorem mid_lower_le (p : BranchMid μ d) (r : ℕ) : p.lower r ≤ k := by sorry

theorem mid_path_le (p : BranchMid μ d) (m r : ℕ) : p.path m r ≤ k+1 := by sorry

def midIndex (p : BranchMid μ d) :
    (Fin d → Fin (k+1)) × (Fin (d+1) → Fin d → Fin (k+2)) :=
  (fun r => ⟨p.lower r.val,Nat.lt_succ_of_le (mid_lower_le p _)⟩,
    fun m r => ⟨p.path m.val r.val,Nat.lt_succ_of_le (mid_path_le p _ _)⟩)

theorem midIndex_injective : Function.Injective (midIndex (μ:=μ) (d:=d)) := by sorry

instance mid_fintype (μ : Shape k) (d : ℕ) : Fintype (BranchMid μ d) :=
  Fintype.ofInjective midIndex midIndex_injective

def branchPrior (p : BranchMid μ d) (c : LetterChoices μ (d+1)) : ℝ :=
  if gtRows c.1 d = p.lower then
    if c.2.val=d then
      if cutRows (gtRows c.1) d = p.path then 1 else 0
    else if moreRows p.lower (p.path d) then
      gtProduct d c.2.val (cutRows (gtRows c.1) d) p.path d
    else 0
  else 0

def reducedScalar (d : ℕ) (B C D A : ℕ → ℕ) : ℝ :=
  if A=C then seedRows C B (newContent B D) (d+1)
  else if newSite A C=newSite B D then 1
  else exchangeRows A C B (newContent A C) (newContent B D) (d+1)

def branchAfter (r : LetterResults μ (d+1)) (p : BranchMid μ d) : ℝ :=
  if cutRows (gtRows r.2) d = p.path then
    reducedScalar d (lengths μ) (p.path d) (lengths r.1.val) p.lower
  else 0

def priorMatrix (μ : Shape k) (d : ℕ) : Matrix (BranchMid μ d) (LetterChoices μ (d+1)) ℝ :=
  Matrix.of branchPrior
def afterMatrix (μ : Shape k) (d : ℕ) : Matrix (LetterResults μ (d+1)) (BranchMid μ d) ℝ :=
  Matrix.of branchAfter

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Factor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Factorization of one-letter CG into its lower and reduced matrices -/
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

variable {L U V W : ℕ → ℕ} {X Y Z : ℕ → ℕ → ℕ}

theorem moreRows_ne (h : moreRows L U) : L≠U := by sorry

theorem branchPrior_support {p : BranchMid μ d} {c : LetterChoices μ (d+1)}
    (h : branchPrior p c ≠ 0) : gtRows c.1 d=p.lower := by sorry

theorem branchAfter_support {p : BranchMid μ d} {r : LetterResults μ (d+1)}
    (h : branchAfter r p ≠ 0) : cutRows (gtRows r.2) d=p.path := by sorry

theorem gtMatrix_content (r : LetterResults μ (d+1)) (c : LetterChoices μ (d+1)) :
    gtMatrix μ (d+1) r c =
      gtEntry (d+1) c.2.val d (gtRows c.1 d) (lengths μ) (gtRows r.2 d) (lengths r.1.val) *
      gtProduct (d+1) c.2.val (gtRows c.1) (gtRows r.2) d := by sorry

theorem gtMatrix_compatible {r : LetterResults μ (d+1)} {c : LetterChoices μ (d+1)}
    (h : gtMatrix μ (d+1) r c ≠ 0) :
    ∃ p : BranchMid μ d, gtRows c.1 d=p.lower ∧ cutRows (gtRows r.2) d=p.path := by sorry

theorem gtMatrix_factor {p : BranchMid μ d} {r : LetterResults μ (d+1)}
    {c : LetterChoices μ (d+1)} (hc : gtRows c.1 d=p.lower)
    (hr : cutRows (gtRows r.2) d=p.path) :
    gtMatrix μ (d+1) r c = branchAfter r p * branchPrior p c := by sorry

theorem gtMatrix_split (μ : Shape k) (d : ℕ) :
    gtMatrix μ (d+1) = afterMatrix μ d * priorMatrix μ d := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Prior Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Embedding the lower-alphabet input basis into the larger one -/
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

variable {L U V W : ℕ → ℕ} {X Y Z : ℕ → ℕ → ℕ}

variable {θ : Shape n} {R T : BranchMid μ d}

theorem prior_seed_support (hs : R.lower=R.path d) {c : LetterChoices μ (d+1)}
    (h : branchPrior R c ≠ 0) :
    c.2.val=d ∧ cutRows (gtRows c.1) d=R.path := by sorry

theorem prior_move_support (hs : moreRows R.lower (R.path d)) {c : LetterChoices μ (d+1)}
    (h : branchPrior R c ≠ 0) : c.2.val<d := by sorry

theorem prior_seed (hs : R.lower=R.path d) (T : BranchMid μ d) :
    ∑ c, branchPrior R c * branchPrior T c = if R=T then 1 else 0 := by sorry

theorem lower_inputs (hs : rowStrip (lengths θ) (lengths μ)) (d : ℕ) :
    ∃ f : LetterChoices θ d → LetterChoices μ (d+1),
      Function.Injective f ∧
      (∀ c, cutRows (gtRows (f c).1) d=gtRows c.1 ∧ (f c).2.val=c.2.val) ∧
      ∀ e, gtRows e.1 d=lengths θ → e.2.val<d → e∈Set.range f := by sorry

theorem move_output (hl : lengths θ=R.lower) (hs : moreRows R.lower (R.path d)) :
    ∃ r : LetterResults θ d, gtRows r.2=R.path := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Prior Orthogonal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Orthogonality on the intermediate register -/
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

variable {L U V W : ℕ → ℕ} {X Y Z : ℕ → ℕ → ℕ}

variable {θ : Shape n} {R T : BranchMid μ d}

theorem result_injective {r t : LetterResults θ d} (h : gtRows r.2=gtRows t.2) : r=t := by sorry

theorem prior_move_entry (hl : lengths θ=R.lower) (hs : moreRows R.lower (R.path d))
    {r : LetterResults θ d} (hr : gtRows r.2=R.path)
    {c : LetterChoices θ d} {e : LetterChoices μ (d+1)}
    (he : cutRows (gtRows e.1) d=gtRows c.1 ∧ e.2.val=c.2.val) :
    branchPrior R e = gtMatrix θ d r c := by sorry

theorem prior_move (hs : moreRows R.lower (R.path d)) (ht : moreRows T.lower (T.path d))
    (he : R.lower=T.lower) :
    ∑ c, branchPrior R c * branchPrior T c = if R=T then 1 else 0 := by sorry

theorem prior_orthogonal (μ : Shape k) (d : ℕ) :
    priorMatrix μ d * (priorMatrix μ d).transpose = 1 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Post
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Unitarity of both factors and explicit reduction to the adjacent rows -/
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

variable {L U V W : ℕ → ℕ} {X Y Z : ℕ → ℕ → ℕ}

variable {θ : Shape n} {R T : BranchMid μ d}

theorem after_expansion (μ : Shape k) (d : ℕ) :
    afterMatrix μ d = gtMatrix μ (d+1) * (priorMatrix μ d).transpose := by sorry

theorem prior_complete (μ : Shape k) (d : ℕ) :
    (priorMatrix μ d).transpose * priorMatrix μ d = 1 := by sorry

theorem after_orthogonal (μ : Shape k) (d : ℕ) :
    (afterMatrix μ d).transpose * afterMatrix μ d = 1 ∧
      afterMatrix μ d * (afterMatrix μ d).transpose = 1 := by sorry

def incRow (B : ℕ → ℕ) (r : ℕ) := fun n => B n + if n=r then 1 else 0
def decRow (C : ℕ → ℕ) (r : ℕ) := fun n => C n - if n=r then 1 else 0
def sourceOf (C : ℕ → ℕ) : Option (Fin d) → ℕ → ℕ
  | none => C
  | some r => decRow C r.val

def sourceValid (B C : ℕ → ℕ) (r : Option (Fin d)) :=
  lowerSource d B C (sourceOf C r) ∧ (r≠none → sourceOf C r≠C)

def targetValid (B C : ℕ → ℕ) (r : Fin (d+1)) :=
  upperTarget d B C (incRow B r.val)

abbrev ValidIn (d : ℕ) (B C : ℕ → ℕ) := {r : Option (Fin d) // sourceValid B C r}
abbrev ValidOut (d : ℕ) (B C : ℕ → ℕ) := {r : Fin (d+1) // targetValid B C r}

theorem decRow_more {r : ℕ} (h : moreAt L U r) : decRow U r=L := by sorry

theorem valid_moreAt {r : Fin d} (h : sourceValid L U (some r)) :
    moreAt (sourceOf U (some r)) U r.val := by sorry

theorem validIn_unique {r t : ValidIn d L U}
    (he : sourceOf U r.val=sourceOf U t.val) : r=t := by sorry

theorem validOut_unique {r t : ValidOut d L U}
    (he : incRow L r.val.val=incRow L t.val.val) : r=t := by sorry

theorem validIn_exists (hs : rowShape U d) (h : lowerSource d L U V) :
    ∃ r : ValidIn d L U, sourceOf U r.val=V := by sorry

theorem validOut_exists (h : upperTarget d L U V) :
    ∃ r : ValidOut d L U, incRow L r.val.val=V := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Extract
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Extracting the reduced block at a fixed lower GT path -/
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

variable {L U V W : ℕ → ℕ} {X Y Z : ℕ → ℕ → ℕ}

variable {θ : Shape n} {R T : BranchMid μ d}

def reduceBlock (d : ℕ) (B C : ℕ → ℕ) : Matrix (ValidOut d B C) (ValidIn d B C) ℝ :=
  Matrix.of fun i j => reducedScalar d B C (incRow B i.val.val) (sourceOf C j.val)

def midPath (μ : Shape k) (hc : RowChain X d) (i : ValidIn d (lengths μ) (X d)) :
    BranchMid μ d :=
  ⟨sourceOf (X d) i.val,X,hc,i.property.1⟩

theorem midPath_injective (μ : Shape k) (hc : RowChain X d) :
    Function.Injective (midPath μ hc) := by sorry

theorem midPath_mem (hc : RowChain X d) (p : BranchMid μ d) :
    p∈Set.range (midPath μ hc) ↔ p.path=X := by sorry

theorem pathOutput_exists (μ : Shape k) (hc : RowChain X d) (i : ValidOut d (lengths μ) (X d)) :
    ∃ r : LetterResults μ (d+1), lengths r.1.val=incRow (lengths μ) i.val.val ∧
      cutRows (gtRows r.2) d=X := by sorry

def outPath (μ : Shape k) (hc : RowChain X d) (i : ValidOut d (lengths μ) (X d)) :=
  Classical.choose (pathOutput_exists μ hc i)

theorem outPath_row (μ : Shape k) (hc : RowChain X d) (i : ValidOut d (lengths μ) (X d)) :
    lengths (outPath μ hc i).1.val=incRow (lengths μ) i.val.val := by sorry

theorem outPath_cut (μ : Shape k) (hc : RowChain X d) (i : ValidOut d (lengths μ) (X d)) :
    cutRows (gtRows (outPath μ hc i).2) d=X := by sorry

theorem outPath_injective (μ : Shape k) (hc : RowChain X d) :
    Function.Injective (outPath μ hc) := by sorry

theorem outPath_mem (hc : RowChain X d) (r : LetterResults μ (d+1)) :
    r∈Set.range (outPath μ hc) ↔ cutRows (gtRows r.2) d=X := by sorry

theorem branchAfter_path (μ : Shape k) (hc : RowChain X d)
    (i : ValidOut d (lengths μ) (X d)) (j : ValidIn d (lengths μ) (X d)) :
    branchAfter (outPath μ hc i) (midPath μ hc j) = reduceBlock d (lengths μ) (X d) i j := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Block Unitary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Both orthogonality laws for the actual reduced CG matrix -/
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

variable {L U V W : ℕ → ℕ} {X Y Z : ℕ → ℕ → ℕ}

variable {θ : Shape n} {R T : BranchMid μ d}

theorem reduceBlock_columns (μ : Shape k) (hc : RowChain X d)
    (i j : ValidIn d (lengths μ) (X d)) :
    ∑ r, reduceBlock d (lengths μ) (X d) r i * reduceBlock d (lengths μ) (X d) r j =
      if i=j then 1 else 0 := by sorry

theorem reduceBlock_rows (μ : Shape k) (hc : RowChain X d)
    (i j : ValidOut d (lengths μ) (X d)) :
    ∑ r, reduceBlock d (lengths μ) (X d) i r * reduceBlock d (lengths μ) (X d) j r =
      if i=j then 1 else 0 := by sorry

theorem reduceBlock_orthogonal (hb : rowShape L (d+1)) (hc : rowShape U d) :
    (reduceBlock d L U).transpose * reduceBlock d L U=1 ∧
      reduceBlock d L U * (reduceBlock d L U).transpose=1 := by sorry

theorem reduceBlock_card (hb : rowShape L (d+1)) (hc : rowShape U d) :
    Fintype.card (ValidIn d L U) = Fintype.card (ValidOut d L U) ∧
      Fintype.card (ValidOut d L U) ≤ d+1 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Digits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact nonnegative integer factors for the reduced coefficients -/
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

variable {L U V W : ℕ → ℕ} {X Y Z : ℕ → ℕ → ℕ}

variable {θ : Shape n} {R T : BranchMid μ d}

variable {r : ℕ} {w y' : ℤ}

def normSlot (z : ℤ) := max 1 z.natAbs

theorem normSlot_pos (z : ℤ) : 0 < normSlot z := by sorry

theorem slot_abs (z : ℤ) : (normSlot z : ℝ) = |safeGap z| := by sorry

def chargeDigit (L : ℕ → ℕ) (w : ℤ) (b : Bool) : ℕ → ℕ
  | 0 => if b then 1 else normSlot (w-L 0)
  | r+1 => normSlot (w+r+1-L (if b then r else r+1))

def leaveDigit (C B : ℕ → ℕ) (w : ℤ) (b : Bool) : ℕ → ℕ
  | 0 => 1
  | r+1 => normSlot ((if b then (B r:ℤ) else C r)-r-w)

def arriveDigit (C B : ℕ → ℕ) (w : ℤ) (b : Bool) : ℕ → ℕ
  | 0 => 1
  | r+1 => normSlot (w+r+1-(if b then (C r:ℤ) else B r))

def digitRatio (F : Bool → ℕ → ℕ) (m : ℕ) :=
  (∏ r ∈ Finset.range (m+1), (F true r:ℝ)) /
    ∏ r ∈ Finset.range (m+1), (F false r:ℝ)

theorem digitRatio_mul (F G : Bool → ℕ → ℕ) (m : ℕ) :
    digitRatio (fun b r => F b r * G b r) m = digitRatio F m * digitRatio G m := by sorry

theorem digitRatio_inv (F : Bool → ℕ → ℕ) (m : ℕ) :
    digitRatio (fun b r => F (!b) r) m = (digitRatio F m)⁻¹ := by sorry

theorem digitRatio_zero (F : Bool → ℕ → ℕ) (m : ℕ) :
    digitRatio F m = ((F true 0:ℝ)/F false 0) *
      ∏ r ∈ Finset.range m, (F true (r+1):ℝ) / F false (r+1) := by sorry

theorem chargeDigit_exact (L : ℕ → ℕ) (w : ℤ) (m : ℕ) :
    digitRatio (chargeDigit L w) m = |rowPlancherel L w m| := by sorry

theorem leaveDigit_exact (C B : ℕ → ℕ) (w : ℤ) (m : ℕ) :
    digitRatio (leaveDigit C B w) m = |rowLeave C B w m| := by sorry

theorem arriveDigit_exact (C B : ℕ → ℕ) (w : ℤ) (m : ℕ) :
    digitRatio (arriveDigit C B w) m = |rowArrive C B w m| := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Radicand
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A signed square root of one integer quotient for each matrix entry -/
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

variable {L U V W : ℕ → ℕ} {X Y Z : ℕ → ℕ → ℕ}

variable {θ : Shape n} {R T : BranchMid μ d}

variable {r : ℕ} {w y' : ℤ}

inductive EntryCase
  | absent
  | retained
  | seed
  | replaced
  deriving DecidableEq

def indexCase (A B C D : ℕ → ℕ) : EntryCase :=
  if A=C then .seed else if newSite A C=newSite B D then .retained else .replaced

def contentZ (L U : ℕ → ℕ) : ℤ := (newSite L U).2 - ((newSite L U).1:ℤ)

theorem contentZ_exact (L U : ℕ → ℕ) : (contentZ L U:ℝ) = newContent L U := by sorry

def gapDigit (w : ℤ) (b : Bool) (r : ℕ) :=
  if r=0 ∧ b=false then w.natAbs^2 else 1

def entryDigit (e : EntryCase) (A B C : ℕ → ℕ) (v u : ℤ) (b : Bool) (r : ℕ) : ℕ :=
  match e with
  | .absent => 0
  | .retained => 1
  | .seed => chargeDigit B u b r * arriveDigit C B u b r
  | .replaced => chargeDigit B u b r * chargeDigit A v (!b) r *
      leaveDigit C B v b r * arriveDigit C B u b r * gapDigit (u-v) b r

def entrySign (e : EntryCase) (v u : ℤ) : ℝ :=
  if e=.replaced ∧ u<v then -1 else 1

def radicalValue (e : EntryCase) (A B C : ℕ → ℕ) (v u : ℤ) (m : ℕ) :=
  entrySign e v u * Real.sqrt (digitRatio (entryDigit e A B C v u) m)

theorem gapDigit_ratio (w : ℤ) (m : ℕ) :
    digitRatio (gapDigit w) m = ((w:ℝ)^2)⁻¹ := by sorry

theorem radical_absent (A B C : ℕ → ℕ) (v u : ℤ) (m : ℕ) :
    radicalValue .absent A B C v u m = 0 := by sorry

theorem radical_retained (A B C : ℕ → ℕ) (v u : ℤ) (m : ℕ) :
    radicalValue .retained A B C v u m = 1 := by sorry

theorem radical_seed (A B C : ℕ → ℕ) (v u : ℤ) (m : ℕ) :
    radicalValue .seed A B C v u m = seedRows C B u m := by sorry

theorem replace_signed (v u : ℤ) :
    entrySign .replaced v u * Real.sqrt (((u:ℝ)-v)^2)⁻¹ = ((u:ℝ)-v)⁻¹ := by sorry

theorem radical_replaced (A B C : ℕ → ℕ) (v u : ℤ) (m : ℕ) :
    radicalValue .replaced A B C v u m = exchangeRows A C B v u m := by sorry

theorem radical_reduced (A B C D : ℕ → ℕ) (d : ℕ) :
    radicalValue (indexCase A B C D) A B C (contentZ A C) (contentZ B D) (d+1) =
      reducedScalar d B C D A := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Threshold
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Approximating matrix entries with a uniform integer threshold register -/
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

variable {L U V W : ℕ → ℕ} {X Y Z : ℕ → ℕ → ℕ}

variable {θ : Shape n} {R T : BranchMid μ d}

variable {r : ℕ} {w y' : ℤ}

def radicalTest (N D q t : ℕ) : Prop := D≠0 ∧ t^2 * D < q^2*N

theorem radicalTest_iff (N D t : ℕ) {q : ℕ} (hq : 0<q) :
    radicalTest N D q t ↔ t < ⌈(q:ℝ)*Real.sqrt ((N:ℝ)/D)⌉₊ := by sorry

def radicalAverage (N D q : ℕ) : ℝ :=
  (∑ t ∈ Finset.range q, if radicalTest N D q t then (1:ℝ) else 0) / q

theorem radicalAverage_error (N D : ℕ) {q : ℕ} (hq : 0<q)
    (h : Real.sqrt ((N:ℝ)/D) ≤ 1) :
    |radicalAverage N D q - Real.sqrt ((N:ℝ)/D)| ≤ (q:ℝ)⁻¹ := by sorry

theorem reduced_bound (hb : rowShape L (d+1)) (hc : rowShape U d)
    (i : ValidOut d L U) (j : ValidIn d L U) :
    |reduceBlock d L U i j| ≤ 1 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Kernel Data
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Integer comparison formulas for the full zero-padded reduced matrix -/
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

variable {L U V W : ℕ → ℕ} {X Y Z : ℕ → ℕ → ℕ}

variable {θ : Shape n} {R T : BranchMid μ d}

variable {r : ℕ} {w y' : ℤ}

def coefficientCase (L U : ℕ → ℕ) (i : Fin (d+1)) (j : Option (Fin d)) :=
  if targetValid L U i ∧ sourceValid L U j then
    indexCase (sourceOf U j) L U (incRow L i.val)
  else EntryCase.absent

def rowRadical (L U : ℕ → ℕ) (i : Fin (d+1)) (j : Option (Fin d)) :=
  entryDigit (coefficientCase L U i j) (sourceOf U j) L U
    (contentZ (sourceOf U j) U) (contentZ L (incRow L i.val))

def rowPolarity (L U : ℕ → ℕ) (i : Fin (d+1)) (j : Option (Fin d)) :=
  entrySign (coefficientCase L U i j) (contentZ (sourceOf U j) U) (contentZ L (incRow L i.val))

def rowInteger (L U : ℕ → ℕ) (i : Fin (d+1)) (j : Option (Fin d)) (b : Bool) :=
  ∏ r ∈ Finset.range (d+2), rowRadical L U i j b r

def paddedBlock (L U : ℕ → ℕ) (i : Fin (d+1)) (j : Option (Fin d)) : ℝ :=
  if h : targetValid L U i ∧ sourceValid L U j then
    reduceBlock d L U ⟨i,h.1⟩ ⟨j,h.2⟩
  else 0

theorem padded_exact (L U : ℕ → ℕ) (i : Fin (d+1)) (j : Option (Fin d)) :
    paddedBlock L U i j = rowPolarity L U i j *
      Real.sqrt ((rowInteger L U i j true:ℝ)/rowInteger L U i j false) := by sorry

theorem polarity_abs (L U : ℕ → ℕ) (i : Fin (d+1)) (j : Option (Fin d)) :
    |rowPolarity L U i j| = 1 := by sorry

def signedThreshold (L U : ℕ → ℕ) (i : Fin (d+1)) (j : Option (Fin d)) (q t : ℕ) :=
  if radicalTest (rowInteger L U i j true) (rowInteger L U i j false) q t
  then rowPolarity L U i j else 0

theorem threshold_error (hb : rowShape L (d+1)) (hc : rowShape U d)
    (i : Fin (d+1)) (j : Option (Fin d)) {q : ℕ} (hq : 0<q) :
    |(∑ t ∈ Finset.range q, signedThreshold L U i j q t) / q - paddedBlock L U i j| ≤
      (q:ℝ)⁻¹ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform arithmetic compilation for variable-width reduced CG data -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

inductive WordOp
  | plus | diff | times | less

def wordOpEval (op : WordOp) (x y : BitVec w) : BitVec w :=
  match op with
  | .plus => x+y
  | .diff => x-y
  | .times => x*y
  | .less => if x.toInt<y.toInt then 1 else 0

def wordOpFee (op : WordOp) (w : ℕ) : ℕ :=
  match op with
  | .plus => sumFee w
  | .diff => diffFee w
  | .times => mulFee w
  | .less => sltFee w

def wordOpRows (op : WordOp) (n z w : ℕ) (X Y : ℕ → ℕ) :=
  match op with
  | .plus => sumRows n X Y
  | .diff => diffRows n z w X Y
  | .times => mulRows n z w X Y
  | .less => sltRows n w X Y

def wordOpPort (op : WordOp) (n z w : ℕ) :=
  match op with
  | .plus => sumWord n
  | .diff => diffWord n w
  | .times => mulWord n w
  | .less => zeroHigh z 1 (fun _ => sltAddr n w)

theorem wordOp_safe (op : WordOp) (hw : 0<w) (hz : z+2≤n)
    (hx : Accepts n w X) (hy : Accepts n w Y) :
    Live n (wordOpFee op w) (wordOpRows op n z w X Y) := by sorry

theorem wordOp_before (op : WordOp) (w : ℕ) (hz : z+2≤n) :
    Accepts (n+wordOpFee op w) w (wordOpPort op n z w) := by sorry

theorem wordOp_run (op : WordOp) (hw : 0<w) (hz : FixedPair v z)
    (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (wordOpFee op w) (wordOpRows op n z w X Y) v) :
    Stores v (wordOpPort op n z w) (wordOpEval op x y) := by sorry

theorem wordOp_fee (op : WordOp) (w : ℕ) : wordOpFee op w ≤ 24*(w+1)^2 := by sorry

theorem wordOpFee_fast (op : WordOp) (he : Fast e) : Fast (fun q => wordOpFee op (e q)) := by sorry

theorem wordOpRows_fast (op : WordOp) (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => wordOpRows op (l q) (f q) (e q) (S q) (T q)) := by sorry

theorem wordOpPort_fast (op : WordOp) (hl : Fast l) (hf : Fast f) (he : Fast e) :
    TableBits (fun q => wordOpPort op (l q) (f q) (e q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Expr
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A uniform NAND compiler for fixed arithmetic expressions -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {α : Type} {E : α → ℕ → ℕ} {V : α → BitVec w}
variable {J : ℕ → α → ℕ → ℕ}

inductive WordExpr (α : Type)
  | var : α → WordExpr α
  | num : ℕ → WordExpr α
  | app : WordOp → WordExpr α → WordExpr α → WordExpr α

noncomputable def exprEval (V : α → BitVec w) : WordExpr α → BitVec w
  | .var j => V j
  | .num a => BitVec.ofNat w a
  | .app op p q => wordOpEval op (exprEval V p) (exprEval V q)

noncomputable def exprFee (w : ℕ) : WordExpr α → ℕ
  | .var _ | .num _ => 0
  | .app op p q => exprFee w p + (exprFee w q + wordOpFee op w)

noncomputable def exprCap : WordExpr α → ℕ
  | .var _ | .num _ => 0
  | .app _ p q => exprCap p + (exprCap q + 24)

def exprPort (z w : ℕ) (E : α → ℕ → ℕ) (n : ℕ) : WordExpr α → ℕ → ℕ
  | .var j => E j
  | .num a => fixedWord z a
  | .app op p q => wordOpPort op (n+exprFee w p+exprFee w q) z w

noncomputable def exprRows (z w : ℕ) (E : α → ℕ → ℕ) : ℕ → WordExpr α → ℕ → Step
  | _, .var _ | _, .num _ => fun _ => fixedStep false
  | n, .app op p q =>
    concatAt (exprFee w p) (exprRows z w E n p)
      (concatAt (exprFee w q) (exprRows z w E (n+exprFee w p) q)
        (wordOpRows op (n+exprFee w p+exprFee w q) z w (exprPort z w E n p)
          (exprPort z w E (n+exprFee w p) q)))

theorem expr_before (p : WordExpr α) (hz : z+2≤n) (he : ∀ j, Accepts n w (E j)) :
    Accepts (n+exprFee w p) w (exprPort z w E n p) := by sorry

theorem expr_safe (p : WordExpr α) (hw : 0<w) (hz : z+2≤n) (he : ∀ j, Accepts n w (E j)) :
    Live n (exprFee w p) (exprRows z w E n p) := by sorry

theorem expr_run (p : WordExpr α) (hw : 0<w) (hz : FixedPair v z)
    (he : ∀ j, Stores v (E j) (V j)) (h : Runs n (exprFee w p) (exprRows z w E n p) v) :
    Stores v (exprPort z w E n p) (exprEval V p) := by sorry

theorem expr_bound (p : WordExpr α) (w : ℕ) : exprFee w p ≤ exprCap p*(w+1)^2 := by sorry

theorem exprFee_fast (p : WordExpr α) (he : Fast e) : Fast (fun q => exprFee (e q) p) := by sorry

theorem exprPort_fast (p : WordExpr α) (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hj : ∀ j, TableBits (fun q => J q j)) :
    TableBits (fun q => exprPort (f q) (e q) (J q) (l q) p) := by sorry

theorem exprRows_fast (p : WordExpr α) (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hj : ∀ j, TableBits (fun q => J q j)) :
    TableRows (fun q => exprRows (f q) (e q) (J q) (l q) p) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Expr Value
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Signed arithmetic, tests, and selectors in the expression compiler -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {α : Type} {E : α → ℕ → ℕ} {V : α → BitVec w}
variable {J : ℕ → α → ℕ → ℕ}

variable {p q o : WordExpr α} {u' v' : ℤ} {h' : Prop} [Decidable h']

instance : Add (WordExpr α) := ⟨WordExpr.app .plus⟩
instance : Sub (WordExpr α) := ⟨WordExpr.app .diff⟩
instance : Mul (WordExpr α) := ⟨WordExpr.app .times⟩
instance (n : ℕ) : OfNat (WordExpr α) n := ⟨WordExpr.num n⟩

def eLess (p q : WordExpr α) := WordExpr.app .less p q
def ePick (f p q : WordExpr α) := q+(p-q)*f
def eAbs (p : WordExpr α) := ePick (eLess p 0) (0-p) p
def eNorm (p : WordExpr α) := ePick (eLess (eAbs p) 1) 1 (eAbs p)

def ExprVal (V : α → BitVec w) (p : WordExpr α) (x : ℤ) :=
  exprEval V p=BitVec.ofInt w x
def ExprFlag (V : α → BitVec w) (p : WordExpr α) (h : Prop) [Decidable h] :=
  ExprVal V p (if h then 1 else 0)
def SmallInt (w : ℕ) (x : ℤ) := x.natAbs < 2^(w-1)

theorem eNat (V : α → BitVec w) (n : ℕ) : ExprVal V (.num n) n := by sorry

theorem eZero (V : α → BitVec w) : ExprVal V 0 0 := by sorry

theorem eOne (V : α → BitVec w) : ExprVal V 1 1 := by sorry

theorem eAdd (hp : ExprVal V p u') (hq : ExprVal V q v') : ExprVal V (p+q) (u'+v') := by sorry

theorem eSub (hp : ExprVal V p u') (hq : ExprVal V q v') : ExprVal V (p-q) (u'-v') := by sorry

theorem eMul (hp : ExprVal V p u') (hq : ExprVal V q v') : ExprVal V (p*q) (u'*v') := by sorry

theorem eChoose (hf : ExprFlag V o h') (hp : ExprVal V p u') (hq : ExprVal V q v') :
    ExprVal V (ePick o p q) (if h' then u' else v') := by sorry

theorem eSmall (hw : 0<w) (h : SmallInt w u') :
    (BitVec.ofInt w u').toInt=u' := by sorry

theorem eLt (hw : 0<w) (hp : ExprVal V p u') (hq : ExprVal V q v')
    (hu : SmallInt w u') (hv : SmallInt w v') : ExprFlag V (eLess p q) (u'<v') := by sorry

theorem small_zero (w : ℕ) : SmallInt w 0 := by sorry

theorem small_one (hw : 1<w) : SmallInt w 1 := by sorry

theorem eAbs_val (hw : 0<w) (hp : ExprVal V p u') (hu : SmallInt w u') :
    ExprVal V (eAbs p) u'.natAbs := by sorry

theorem eNorm_val (hw : 1<w) (hp : ExprVal V p u') (hu : SmallInt w u') :
    ExprVal V (eNorm p) (normSlot u') := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Arg
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Compiled integer gap factors in terms of two consecutive GT rows -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

inductive DigitArg
  | first | previous | next
  | left | upper | lower | above | below
  | incoming | outgoing | start | change | skip

abbrev DigitExpr := WordExpr DigitArg

def dPort := WordExpr.var (α:=DigitArg)

def digitNum (o : EntryCase) (A B C : ℕ → ℕ) (v u : ℤ) (r : ℕ) : DigitArg → ℤ
  | .first => if r=0 then 1 else 0
  | .previous => (r-1:ℕ)
  | .next => r
  | .left => C (r-1)
  | .upper => B (r-1)
  | .lower => A (r-1)
  | .above => B r
  | .below => A r
  | .incoming => v
  | .outgoing => u
  | .start => if o=.seed then 1 else 0
  | .change => if o=.replaced then 1 else 0
  | .skip => if o=.retained then 1 else 0

def digitInputs (w : ℕ) (o : EntryCase) (A B C : ℕ → ℕ) (v u : ℤ) (r : ℕ) :=
  fun j => BitVec.ofInt w (digitNum o A B C v u r j)

structure DigitBounds (K : ℕ) (A B C : ℕ → ℕ) (v u : ℤ) : Prop where
  a : ∀ r, A r≤K
  b : ∀ r, B r≤K
  c : ∀ r, C r≤K
  lo : v.natAbs≤K
  hi : u.natAbs≤K

def upperExpr (b : Bool) : DigitExpr :=
  if b then ePick (dPort .first) 1 (eNorm (dPort .outgoing+dPort .next-dPort .upper))
  else eNorm (dPort .outgoing+dPort .next-dPort .above)

def lowerExpr (b : Bool) : DigitExpr :=
  if b then eNorm (dPort .incoming+dPort .next-dPort .below)
  else ePick (dPort .first) 1 (eNorm (dPort .incoming+dPort .next-dPort .lower))

def leaveExpr (b : Bool) : DigitExpr :=
  ePick (dPort .first) 1
    (eNorm ((if b then dPort .upper else dPort .left)-dPort .previous-dPort .incoming))

def arriveExpr (b : Bool) : DigitExpr :=
  ePick (dPort .first) 1
    (eNorm (dPort .outgoing+dPort .next-(if b then dPort .left else dPort .upper)))

def gapExpr (b : Bool) : DigitExpr :=
  if b then 1 else ePick (dPort .first)
    ((dPort .outgoing-dPort .incoming)*(dPort .outgoing-dPort .incoming)) 1

def digitExpr (b : Bool) : DigitExpr :=
  ePick (dPort .start) (upperExpr b * arriveExpr b)
    (ePick (dPort .change) (upperExpr b * lowerExpr b * leaveExpr b * arriveExpr b * gapExpr b)
      (dPort .skip))

theorem digitPort (w : ℕ) (o : EntryCase) (A B C : ℕ → ℕ) (v u : ℤ) (r : ℕ) (j : DigitArg) :
    ExprVal (digitInputs w o A B C v u r) (dPort j) (digitNum o A B C v u r j) := by sorry

theorem digitFirst (w : ℕ) (o : EntryCase) (A B C : ℕ → ℕ) (v u : ℤ) (r : ℕ) :
    ExprFlag (digitInputs w o A B C v u r) (dPort .first) (r=0) := by sorry

theorem upperExpr_val (h : DigitBounds K A B C v' u') (hr : r≤K) (hw : 1<w)
    (hb : 4*K+2 < 2^(w-1)) (o : EntryCase) (b : Bool) :
    ExprVal (digitInputs w o A B C v' u' r) (upperExpr b) (chargeDigit B u' b r) := by sorry

theorem lowerExpr_val (h : DigitBounds K A B C v' u') (hr : r≤K) (hw : 1<w)
    (hb : 4*K+2 < 2^(w-1)) (o : EntryCase) (b : Bool) :
    ExprVal (digitInputs w o A B C v' u' r) (lowerExpr b) (chargeDigit A v' (!b) r) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Term
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Correctness of both compiled numerator and denominator factors -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

theorem leaveExpr_val (h : DigitBounds K A B C v' u') (hr : r≤K) (hw : 1<w)
    (hb : 4*K+2 < 2^(w-1)) (o : EntryCase) (b : Bool) :
    ExprVal (digitInputs w o A B C v' u' r) (leaveExpr b) (leaveDigit C B v' b r) := by sorry

theorem arriveExpr_val (h : DigitBounds K A B C v' u') (hr : r≤K) (hw : 1<w)
    (hb : 4*K+2 < 2^(w-1)) (o : EntryCase) (b : Bool) :
    ExprVal (digitInputs w o A B C v' u' r) (arriveExpr b) (arriveDigit C B u' b r) := by sorry

theorem gapExpr_val (w : ℕ) (o : EntryCase) (A B C : ℕ → ℕ) (v u : ℤ) (r : ℕ) (b : Bool) :
    ExprVal (digitInputs w o A B C v u r) (gapExpr b) (gapDigit (u-v) b r) := by sorry

theorem digitExpr_val (h : DigitBounds K A B C v' u') (hr : r≤K) (hw : 1<w)
    (hb : 4*K+2 < 2^(w-1)) (o : EntryCase) (b : Bool) :
    ExprVal (digitInputs w o A B C v' u' r) (digitExpr b) (entryDigit o A B C v' u' b r) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Short
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Multiplying a long accumulator by one short factor in linear-times-short cost -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

def shortFee (w t : ℕ) := mulStep w*(t+1)
def shortRows (n z w t : ℕ) (X Y : ℕ → ℕ) :=
  mulRows n z w X (zeroHigh z t Y)

theorem short_before (n w t : ℕ) : Accepts (n+shortFee w t) w (mulPart n w t) := by sorry

theorem short_safe (hz : z<n) (ht : t≤w) (hx : Accepts n w X) (hy : Accepts n t Y) :
    Live n (shortFee w t) (shortRows n z w t X Y) := by sorry

theorem mulPart_short (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (shortFee w t) (mulRows n z w X Y) v) (i : ℕ) (hi : i ≤ t) :
    Stores v (mulPart n w i) (x.mulRec y i) := by sorry

theorem short_run {a : BitVec t} (hz : FixedPair v z) (ht : t≤w) (hx : Stores v X x)
    (hy : Stores v Y a) (h : Runs n (shortFee w t) (shortRows n z w t X Y) v) :
    Stores v (mulPart n w t) (x * a.setWidth w) := by sorry

theorem shortFee_fast (he : Fast e) (hf : Fast f) :
    Fast (fun q => shortFee (e q) (f q)) := by sorry

theorem shortRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => shortRows (l q) (f q) (e q) (g q) (S q) (T q)) := by sorry

theorem short_cost (w t : ℕ) : shortFee w t ≤ 13*(w+1)*(t+1) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Series
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform exact product of a sequence of compiled short factors -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {α : Type} {E : α → ℕ → ℕ} {V : α → BitVec w}
variable {J : ℕ → α → ℕ → ℕ}

variable {D : ℕ → α → ℕ → ℕ} {F : ℕ → ℕ} {H : ℕ → α → BitVec t}

def seriesUnit (w t : ℕ) (p : WordExpr α) := exprFee t p + shortFee w t
def seriesBase (n w t : ℕ) (p : WordExpr α) (j : ℕ) := n+seriesUnit w t p*j
def seriesPart (n w t : ℕ) (p : WordExpr α) (j : ℕ) :=
  mulPart (seriesBase n w t p j+exprFee t p) w t
def seriesPort (n z w t : ℕ) (p : WordExpr α) (j : ℕ) :=
  if j=0 then fixedWord z 1 else seriesPart n w t p (j-1)
def seriesLayer (n z w t : ℕ) (p : WordExpr α) (D : ℕ → α → ℕ → ℕ) (j : ℕ) :=
  let l := seriesBase n w t p j
  concatAt (exprFee t p) (exprRows z t (D j) l p)
    (shortRows (l+exprFee t p) z w t (seriesPort n z w t p j) (exprPort z t (D j) l p))
def seriesRows (n z w t : ℕ) (p : WordExpr α) (D : ℕ → α → ℕ → ℕ) :=
  tile (seriesUnit w t p) (seriesLayer n z w t p D)

theorem series_next (n w t : ℕ) (p : WordExpr α) (j : ℕ) :
    seriesBase n w t p (j+1) = seriesBase n w t p j + exprFee t p + shortFee w t := by sorry

theorem series_before (hz : z+2≤n) (w t : ℕ) (p : WordExpr α) (m : ℕ) :
    Accepts (seriesBase n w t p m) w (seriesPort n z w t p m) := by sorry

theorem series_safe (p : WordExpr α) (hz : z+2≤n) (ht : 0<t) (hw : t≤w)
    (he : ∀ j<m, ∀ i, Accepts n t (D j i)) :
    Live n (seriesUnit w t p*m) (seriesRows n z w t p D) := by sorry

theorem series_run (p : WordExpr α) (hz : FixedPair v z) (ht : 0<t) (hw : t≤w)
    (he : ∀ j<m, ∀ i, Stores v (D j i) (H j i))
    (hv : ∀ j<m, exprEval (H j) p=BitVec.ofNat t (F j)) (hf : ∀ j<m, F j<2^t)
    (hr : Runs n (seriesUnit w t p*m) (seriesRows n z w t p D) v) :
    Stores v (seriesPort n z w t p m) (BitVec.ofNat w (∏ j ∈ Finset.range m,F j)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Series TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Bit-cost bound and uniform address generation for long products -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {α : Type} {E : α → ℕ → ℕ} {V : α → BitVec w}
variable {J : ℕ → α → ℕ → ℕ}

variable {D : ℕ → ℕ → α → ℕ → ℕ} {p : WordExpr α}

theorem seriesUnit_fast (p : WordExpr α) (he : Fast e) (hg : Fast g) :
    Fast (fun q => seriesUnit (e q) (g q) p) := by sorry

theorem seriesBase_fast (p : WordExpr α) (hl : Fast l) (he : Fast e) (hg : Fast g) (hi : Fast i) :
    Fast (fun q => seriesBase (l q) (e q) (g q) p (i q)) := by sorry

theorem seriesPart_fast (p : WordExpr α) (hl : Fast l) (he : Fast e) (hg : Fast g) (hi : Fast i) :
    TableBits (fun q => seriesPart (l q) (e q) (g q) p (i q)) := by sorry

theorem seriesPort_fast (p : WordExpr α) (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hg : Fast g) (hi : Fast i) :
    TableBits (fun q => seriesPort (l q) (f q) (e q) (g q) p (i q)) := by sorry

theorem seriesRows_fast (p : WordExpr α) (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hd : ∀ {i}, Fast i → ∀ a, TableBits (fun q => D q (i q) a)) :
    TableRows (fun q => seriesRows (l q) (f q) (e q) (g q) p (D q)) := by sorry

theorem series_cost (p : WordExpr α) (hw : t≤w) (m : ℕ) :
    seriesUnit w t p*m ≤ (exprCap p+13)*(w+1)*(t+1)*m := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Digit Bounds
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Integer width bounds for every factor of every padded matrix entry -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

theorem normSlot_bound {g : ℤ} (hg : g.natAbs≤4*K+2) : normSlot g ≤ 4*K+2 := by sorry

theorem chargeDigit_le (ha : ∀ r, A r≤K) (hu : u'.natAbs≤K)
    (hr : r≤K) (b : Bool) : chargeDigit A u' b r ≤ 4*K+2 := by sorry

theorem leaveDigit_le (h : DigitBounds K A B C v' u') (hr : r≤K) (b : Bool) :
    leaveDigit C B v' b r ≤ 4*K+2 := by sorry

theorem arriveDigit_le (h : DigitBounds K A B C v' u') (hr : r≤K) (b : Bool) :
    arriveDigit C B u' b r ≤ 4*K+2 := by sorry

theorem gapDigit_le (h : DigitBounds K A B C v' u') (r : ℕ) (b : Bool) :
    gapDigit (u'-v') b r ≤ (4*K+2)^2 := by sorry

theorem entryDigit_le (h : DigitBounds K A B C v' u') (hr : r≤K) (o : EntryCase) (b : Bool) :
    entryDigit o A B C v' u' b r ≤ (4*K+2)^6 := by sorry

theorem input_bounds (h : DigitBounds K A B C v' u') (hr : r≤K) (o : EntryCase)
    (i : DigitArg) : (digitNum o A B C v' u' r i).natAbs ≤ 4*K+2 := by sorry

theorem width_digits {b : ℕ} (hb : 4*K+2 < 2^b) :
    1<6*b ∧ 4*K+2<2^(6*b-1) ∧ (4*K+2)^6 < 2^(6*b) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Judge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact signed integer test on two unreduced long products -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

inductive TestArg
  | numer | denom | threshold | size

def testInputs (w N D T Q : ℕ) : TestArg → BitVec w
  | .numer => BitVec.ofNat w N
  | .denom => BitVec.ofNat w D
  | .threshold => BitVec.ofNat w T
  | .size => BitVec.ofNat w Q

def testExpr : WordExpr TestArg :=
  eLess 0 (.var .denom) *
    eLess ((WordExpr.var .threshold * .var .threshold) * .var .denom)
      ((WordExpr.var .size * .var .size) * .var .numer)

def judgeWidth (m t p : ℕ) := t*m + 2*p + 1 + 1

theorem judge_small {N T p : ℕ} (hN : N≤2^(t*m)) (hT : T≤2^p) :
    SmallInt (judgeWidth m t p) ((T:ℤ)*T*N) := by sorry

theorem testExpr_value {D T p : ℕ} (hN : N≤2^(t*m)) (hD : D≤2^(t*m)) (hT : T≤2^p) :
    ExprFlag (testInputs (judgeWidth m t p) N D T (2^p)) testExpr (radicalTest N D (2^p) T) := by sorry

theorem flagAt {α : Type} {V : α → BitVec w} {p : WordExpr α} {h : Prop} [Decidable h]
    (hw : 0<w) (hp : ExprFlag V p h) (hs : Stores v X (exprEval V p)) :
    v (X 0)=decide h := by sorry

theorem product_width {F : ℕ → ℕ} (hf : ∀ r<m, F r<2^t) :
    ∏ r ∈ Finset.range m, F r ≤ 2^(t*m) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Test
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Straight-line circuit for the exact scaled square comparison -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {D : ℕ → DigitArg → ℕ → ℕ} {p : ℕ} {T₀ : ℕ}

def testPorts (z p : ℕ) (X Y T : ℕ → ℕ) : TestArg → ℕ → ℕ
  | .numer => X
  | .denom => Y
  | .threshold => zeroHigh z p T
  | .size => powerWord z p

theorem testPorts_safe {T : ℕ → ℕ} (hz : z+2≤n) (hx : Accepts n w X) (hy : Accepts n w Y)
    (ht : Accepts n p T) (a : TestArg) :
    Accepts n w (testPorts z p X Y T a) := by sorry

theorem testPorts_store {T : ℕ → ℕ} {D₀ : ℕ} (hz : FixedPair v z)
    (hx : Stores v X (BitVec.ofNat w N)) (hy : Stores v Y (BitVec.ofNat w D₀))
    (ht : Stores v T (BitVec.ofNat p T₀)) (hT : T₀ < 2^p) (hp : p≤w) (a : TestArg) :
    Stores v (testPorts z p X Y T a) (testInputs w N D₀ T₀ (2^p) a) := by sorry

def squareRows (n z w p : ℕ) (X Y T : ℕ → ℕ) :=
  exprRows z w (testPorts z p X Y T) n testExpr
def squareAddr (n z w p : ℕ) (X Y T : ℕ → ℕ) :=
  exprPort z w (testPorts z p X Y T) n testExpr 0

theorem square_safe {T : ℕ → ℕ} (hz : z+2≤n) (hw : 0<w) (hx : Accepts n w X) (hy : Accepts n w Y)
    (ht : Accepts n p T) :
    Live n (exprFee w testExpr) (squareRows n z w p X Y T) := by sorry

theorem square_before {T : ℕ → ℕ} (hz : z+2≤n) (hw : 0<w) (hx : Accepts n w X) (hy : Accepts n w Y)
    (ht : Accepts n p T) :
    squareAddr n z w p X Y T < n+exprFee w testExpr := by sorry

theorem square_run {T : ℕ → ℕ} {D₀ : ℕ} (hz : FixedPair v z)
    (hx : Stores v X (BitVec.ofNat (judgeWidth m t p) N))
    (hy : Stores v Y (BitVec.ofNat (judgeWidth m t p) D₀))
    (ht : Stores v T (BitVec.ofNat p T₀)) (hT : T₀ < 2^p)
    (hN : N≤2^(t*m)) (hD : D₀≤2^(t*m))
    (hr : Runs n (exprFee (judgeWidth m t p) testExpr) (squareRows n z (judgeWidth m t p) p X Y T) v) :
    v (squareAddr n z (judgeWidth m t p) p X Y T) = decide (radicalTest N D₀ (2^p) T₀) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Compare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Assembly of the two exact products and coherent threshold decision -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {D : ℕ → DigitArg → ℕ → ℕ} {p : ℕ} {T₀ : ℕ}

def judgePart (w t m : ℕ) (b : Bool) := seriesUnit w t (digitExpr b)*m

def judgeFee (m t p : ℕ) :=
  let w := judgeWidth m t p
  judgePart w t m true + (judgePart w t m false + exprFee w testExpr)

def judgeRows (n z m t p : ℕ) (D : ℕ → DigitArg → ℕ → ℕ) (T : ℕ → ℕ) :=
  let w := judgeWidth m t p
  let l := n+judgePart w t m true
  let j := l+judgePart w t m false
  concatAt (judgePart w t m true) (seriesRows n z w t (digitExpr true) D)
    (concatAt (judgePart w t m false) (seriesRows l z w t (digitExpr false) D)
      (squareRows j z w p (seriesPort n z w t (digitExpr true) m)
        (seriesPort l z w t (digitExpr false) m) T))

def judgeAddr (n z m t p : ℕ) (T : ℕ → ℕ) :=
  let w := judgeWidth m t p
  let l := n+judgePart w t m true
  let j := l+judgePart w t m false
  squareAddr j z w p (seriesPort n z w t (digitExpr true) m)
    (seriesPort l z w t (digitExpr false) m) T

theorem judge_safe {T : ℕ → ℕ} (hz : z+2≤n) (hm : 0<m) (ht : 0<t)
    (he : ∀ j<m, ∀ i, Accepts n t (D j i)) (hT : Accepts n p T) :
    Live n (judgeFee m t p) (judgeRows n z m t p D T) := by sorry

theorem judge_before {T : ℕ → ℕ} (hz : z+2≤n) (hm : 0<m) (ht : 0<t)
    (hT : Accepts n p T) : judgeAddr n z m t p T < n+judgeFee m t p := by sorry

def blockProduct (o : EntryCase) (A B C : ℕ → ℕ) (v u : ℤ) (b : Bool) (m : ℕ) :=
  ∏ j ∈ Finset.range m, entryDigit o A B C v u b j

theorem judge_run {T : ℕ → ℕ} (hz : FixedPair v z) (hm : 0<m) (hk : m≤K+1)
    (hb : 4*K+2 < 2^b) (h : DigitBounds K A B C v' u')
    (he : ∀ j<m, ∀ i, Stores v (D j i) (digitInputs (6*b) o A B C v' u' j i))
    (ht : Stores v T (BitVec.ofNat p T₀)) (hT : T₀ < 2^p)
    (hr : Runs n (judgeFee m (6*b) p) (judgeRows n z m (6*b) p D T) v) :
    v (judgeAddr n z m (6*b) p T) = decide (radicalTest (blockProduct o A B C v' u' true m)
      (blockProduct o A B C v' u' false m) (2^p) T₀) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Compare TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform address computation and quadratic-size threshold test -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {D : ℕ → DigitArg → ℕ → ℕ} {p : ℕ} {T₀ : ℕ}

variable {U : ℕ → ℕ → ℕ} {H : ℕ → ℕ → DigitArg → ℕ → ℕ} {h : ℕ → ℕ}

theorem judgeWidth_fast (he : Fast e) (hg : Fast g) (hh : Fast h) :
    Fast (fun q => judgeWidth (e q) (g q) (h q)) := by sorry

theorem judgePart_fast (b : Bool) (he : Fast e) (hg : Fast g) (hh : Fast h) :
    Fast (fun q => judgePart (e q) (g q) (h q) b) := by sorry

theorem judgeFee_fast (he : Fast e) (hg : Fast g) (hh : Fast h) :
    Fast (fun q => judgeFee (e q) (g q) (h q)) := by sorry

theorem testPorts_fast (hf : Fast f) (hh : Fast h) (hs : TableBits S) (ht : TableBits T)
    (hu : TableBits U) (i : TestArg) :
    TableBits (fun q => testPorts (f q) (h q) (S q) (T q) (U q) i) := by sorry

theorem judgeRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) (hh : Fast h)
    (hd : ∀ {i}, Fast i → ∀ a, TableBits (fun q => H q (i q) a)) (hu : TableBits U) :
    TableRows (fun q => judgeRows (l q) (f q) (e q) (g q) (h q) (H q) (U q)) := by sorry

theorem squareAddr_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hh : Fast h)
    (hs : TableBits S) (ht : TableBits T) (hu : TableBits U) :
    Fast (fun q => squareAddr (l q) (f q) (e q) (h q) (S q) (T q) (U q)) := by sorry

theorem judgeAddr_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) (hh : Fast h)
    (hu : TableBits U) :
    Fast (fun q => judgeAddr (l q) (f q) (e q) (g q) (h q) (U q)) := by sorry

def judgeConst :=
  (exprCap (digitExpr true)+13) + ((exprCap (digitExpr false)+13) + exprCap testExpr)

theorem series_bound_wide {α : Type} (q : WordExpr α) (ht : t≤w)
    (hm : (t+1)*m ≤ 2*(w+1)) :
    seriesUnit w t q*m ≤ (exprCap q+13)*(2*(w+1))^2 := by sorry

theorem triple_cost {a b c l m n t : ℕ} (h₁ : a≤l*t) (h₂ : b≤m*t) (h₃ : c≤n*t) :
    a+(b+c) ≤ (l+(m+n))*t := by sorry

theorem judge_cost (hm : 0<m) (ht : 0<t) (p : ℕ) :
    judgeFee m t p ≤ judgeConst*(2*(judgeWidth m t p+1))^2 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Slots
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit bounded tests for admissible rows of a reduced GT matrix -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

def packedChoice : Option (Fin d) → ℕ
  | none => d
  | some r => r.val

def cutRow (d : ℕ) (C : ℕ → ℕ) (j : ℕ) :=
  fun r => C r - if j<d ∧ r=j then 1 else 0

def slotLocal (d : ℕ) (B C : ℕ → ℕ) (i j r : ℕ) : Prop :=
  (B (r+1) ≤ cutRow d C j r ∧ cutRow d C j r ≤ B r) ∧
  (incRow B i (r+1) ≤ C r ∧ C r ≤ incRow B i r) ∧
  (j<d ∧ r=j → 1≤C r)

def slotsPass (d : ℕ) (B C : ℕ → ℕ) (i j : ℕ) : Prop :=
  i≤d ∧ j≤d ∧ ∀ r≤d, slotLocal d B C i j r

theorem cutRow_choice (C : ℕ → ℕ) (L : Option (Fin d)) :
    cutRow d C (packedChoice L) = sourceOf C L := by sorry

theorem cutRow_le (d : ℕ) (C : ℕ → ℕ) (J : ℕ) : cutRow d C J ≤ C := by sorry

theorem cutRow_diff (C : ℕ → ℕ) (j : Fin d) :
    sourceOf C (some j) ≠ C ↔ 1≤C j.val := by sorry

theorem slotsPass_iff (hb : rowShape B (d+1)) (hc : rowShape C d)
    (i : Fin (d+1)) (j : Option (Fin d)) :
    slotsPass d B C i.val (packedChoice j) ↔ targetValid B C i ∧ sourceValid B C j := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Slot Data
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Computing the case, sign and contents from packed row indices -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

def slotContent (d : ℕ) (L : ℕ → ℕ) (i : ℕ) : ℤ :=
  if i≤d then (L i:ℤ)-i else 0

def slotType (d i j : ℕ) (v u : ℤ) (ok : Prop) [Decidable ok] :=
  if ok then
    if j=d then EntryCase.seed else if i=j ∧ v=u then EntryCase.retained else EntryCase.replaced
  else EntryCase.absent

def slotMode (d : ℕ) (B C : ℕ → ℕ) (i j : ℕ) :=
  slotType d i j (slotContent d (cutRow d C j) j) (slotContent d B i) (slotsPass d B C i j)

def slotValue (d : ℕ) (B C : ℕ → ℕ) (i j q t : ℕ) :=
  let A := cutRow d C j
  let v := slotContent d A j
  let u := slotContent d B i
  let e := slotMode d B C i j
  if radicalTest (blockProduct e A B C v u true (d+2)) (blockProduct e A B C v u false (d+2)) q t
  then entrySign e v u else 0

theorem slotContent_bound (h : ∀ r, B r≤K) (hd : d≤K) (i : ℕ) :
    (slotContent d B i).natAbs≤K := by sorry

theorem slotBounds (hb : ∀ r, B r≤K) (hc : ∀ r, C r≤K) (hd : d≤K) (i j : ℕ) :
    DigitBounds K (cutRow d C j) B C (slotContent d (cutRow d C j) j) (slotContent d B i) := by sorry

theorem slotMode_eq (hb : rowShape B (d+1)) (hc : rowShape C d)
    (i : Fin (d+1)) (j : Option (Fin d)) :
    slotMode d B C i.val (packedChoice j) = coefficientCase B C i j := by sorry

theorem slotValue_absent (d : ℕ) (B C : ℕ → ℕ) (i j q t : ℕ) (hn : ¬slotsPass d B C i j) :
    slotValue d B C i j q t=0 := by sorry

theorem slotValue_exact (hb : rowShape B (d+1)) (hc : rowShape C d)
    (i : Fin (d+1)) (j : Option (Fin d)) (q t : ℕ) :
    slotValue d B C i.val (packedChoice j) q t = signedThreshold B C i j q t := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Sum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform expression scan with observable individual words and signed sum -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {α : Type} {E : ℕ → α → ℕ → ℕ} {H : ℕ → α → BitVec w}
variable {D : ℕ → ℕ → α → ℕ → ℕ} {Z : ℕ → ℤ}

def eUnit (w : ℕ) (p : WordExpr α) := exprFee w p + sumFee w
def eBase (n w : ℕ) (p : WordExpr α) (i : ℕ) := n+eUnit w p*i
def ePart (n w : ℕ) (p : WordExpr α) (i : ℕ) := sumWord (eBase n w p i+exprFee w p)
def ePort (n z w : ℕ) (p : WordExpr α) (i : ℕ) :=
  if i=0 then (fun _ => z) else ePart n w p (i-1)
def eItem (n z w : ℕ) (p : WordExpr α) (E : ℕ → α → ℕ → ℕ) (i : ℕ) :=
  exprPort z w (E i) (eBase n w p i) p
def eLayer (n z w : ℕ) (p : WordExpr α) (E : ℕ → α → ℕ → ℕ) (i : ℕ) :=
  let l := eBase n w p i
  concatAt (exprFee w p) (exprRows z w (E i) l p)
    (sumRows (l+exprFee w p) (ePort n z w p i) (eItem n z w p E i))
def eRows (n z w : ℕ) (p : WordExpr α) (E : ℕ → α → ℕ → ℕ) :=
  tile (eUnit w p) (eLayer n z w p E)

theorem eNext (n w : ℕ) (p : WordExpr α) (i : ℕ) :
    eBase n w p (i+1) = eBase n w p i + exprFee w p + sumFee w := by sorry

theorem ePort_before (hz : z+2≤n) (w : ℕ) (p : WordExpr α) (m : ℕ) :
    Accepts (n+eUnit w p*m) w (ePort n z w p m) := by sorry

theorem eItem_before (p : WordExpr α) (hz : z+2≤n) (he : ∀ j<m, ∀ i, Accepts n w (E j i))
    (hr : r<m) : Accepts (n+eUnit w p*m) w (eItem n z w p E r) := by sorry

theorem eRows_safe (p : WordExpr α) (hz : z+2≤n) (hw : 0<w)
    (he : ∀ j<m, ∀ i, Accepts n w (E j i)) : Live n (eUnit w p*m) (eRows n z w p E) := by sorry

theorem eRows_run (p : WordExpr α) (hz : FixedPair v z) (hw : 0<w)
    (he : ∀ j<m, ∀ i, Stores v (E j i) (H j i))
    (hv : ∀ j<m, ExprVal (H j) p (Z j))
    (hr : Runs n (eUnit w p*m) (eRows n z w p E) v) :
    (∀ j<m, Stores v (eItem n z w p E j) (BitVec.ofInt w (Z j))) ∧
    Stores v (ePort n z w p m) (BitVec.ofInt w (∑ j ∈ Finset.range m,Z j)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Sum TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform indexing of all expression-scan outputs -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {α : Type} {E : ℕ → α → ℕ → ℕ} {H : ℕ → α → BitVec w}
variable {D : ℕ → ℕ → α → ℕ → ℕ} {Z : ℕ → ℤ}

theorem eUnit_fast (p : WordExpr α) (he : Fast e) : Fast (fun q => eUnit (e q) p) := by sorry

theorem eBase_fast (p : WordExpr α) (hl : Fast l) (he : Fast e) (hi : Fast i) :
    Fast (fun q => eBase (l q) (e q) p (i q)) := by sorry

theorem ePort_fast (p : WordExpr α) (hl : Fast l) (hf : Fast f) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => ePort (l q) (f q) (e q) p (i q)) := by sorry

theorem eItem_fast (p : WordExpr α) (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hd : ∀ {i}, Fast i → ∀ a, TableBits (fun q => D q (i q) a)) (hi : Fast i) :
    TableBits (fun q => eItem (l q) (f q) (e q) p (D q) (i q)) := by sorry

theorem eRows_fast (p : WordExpr α) (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hd : ∀ {i}, Fast i → ∀ a, TableBits (fun q => D q (i q) a)) :
    TableRows (fun q => eRows (l q) (f q) (e q) p (D q)) := by sorry

theorem eUnit_bound (p : WordExpr α) (w : ℕ) : eUnit w p ≤ (exprCap p+10)*(w+1)^2 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Flags
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Compiled Boolean predicates on bounded signed words -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {α : Type} {E : ℕ → α → ℕ → ℕ} {H : ℕ → α → BitVec w}
variable {D : ℕ → ℕ → α → ℕ → ℕ} {Z : ℕ → ℤ}

variable {V : α → BitVec w} {p q : WordExpr α}
variable {h h' : Prop} [Decidable h] [Decidable h']

def eNot (p : WordExpr α) := 1-p
def eAnd (p q : WordExpr α) := p*q
def eLe (p q : WordExpr α) := eNot (eLess q p)
def eEq (p q : WordExpr α) := eAnd (eLe p q) (eLe q p)

theorem eNot_val (hp : ExprFlag V p h) : ExprFlag V (eNot p) (¬h) := by sorry

theorem eAnd_val (hp : ExprFlag V p h) (hq : ExprFlag V q h') :
    ExprFlag V (eAnd p q) (h∧h') := by sorry

theorem eLe_val (hw : 0<w) (hp : ExprVal V p u') (hq : ExprVal V q v')
    (hu : SmallInt w u') (hv : SmallInt w v') :
    ExprFlag V (eLe p q) (u'≤v') := by sorry

theorem eEq_val (hw : 0<w) (hp : ExprVal V p u') (hq : ExprVal V q v')
    (hu : SmallInt w u') (hv : SmallInt w v') :
    ExprFlag V (eEq p q) (u'=v') := by sorry

theorem eNat_lt (hw : 0<w) (hp : ExprVal V p (I:ℤ)) (hq : ExprVal V q (J:ℤ))
    (hu : I<2^(w-1)) (hv : J<2^(w-1)) :
    ExprFlag V (eLess p q) (I<J) := by sorry

theorem eNat_le (hw : 0<w) (hp : ExprVal V p (I:ℤ)) (hq : ExprVal V q (J:ℤ))
    (hu : I<2^(w-1)) (hv : J<2^(w-1)) :
    ExprFlag V (eLe p q) (I≤J) := by sorry

theorem eNat_eq (hw : 0<w) (hp : ExprVal V p (I:ℤ)) (hq : ExprVal V q (J:ℤ))
    (hu : I<2^(w-1)) (hv : J<2^(w-1)) :
    ExprFlag V (eEq p q) (I=J) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Row Expr
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Integer-word implementation of each local admissibility predicate -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {α : Type} {E : ℕ → α → ℕ → ℕ} {H : ℕ → α → BitVec w}
variable {D : ℕ → ℕ → α → ℕ → ℕ} {Z : ℕ → ℤ}

variable {V : α → BitVec w} {p q : WordExpr α}
variable {h h' : Prop} [Decidable h] [Decidable h']

inductive SpanArg
  | dim | index | row | col | top | next | mid

abbrev SpanExpr := WordExpr SpanArg
def sArg := WordExpr.var (α:=SpanArg)

def spanNum (d : ℕ) (B C : ℕ → ℕ) (i j r : ℕ) : SpanArg → ℕ
  | .dim => d
  | .index => r
  | .row => i
  | .col => j
  | .top => B r
  | .next => B (r+1)
  | .mid => C r

def spanInputs (w d : ℕ) (B C : ℕ → ℕ) (i j r : ℕ) :=
  fun a => BitVec.ofNat w (spanNum d B C i j r a)

structure SpanFit (K d : ℕ) (B C : ℕ → ℕ) (i j : ℕ) : Prop where
  dim : d+1≤K
  row : i≤K
  col : j≤K
  top : ∀ r, B r≤K
  mid : ∀ r, C r≤K

def eMark := eAnd (eLess (sArg .col) (sArg .dim)) (eEq (sArg .index) (sArg .col))
def eLive := eLess 0 (sArg .mid)
def eCut := sArg .mid - eAnd eMark eLive
def eInc := sArg .top + eEq (sArg .index) (sArg .row)
def eIncNext := sArg .next + eEq (sArg .index+1) (sArg .row)
def eSlot := eAnd
  (eAnd (eLe (sArg .next) eCut) (eLe eCut (sArg .top)))
  (eAnd (eAnd (eLe eIncNext (sArg .mid)) (eLe (sArg .mid) eInc))
    (eNot (eAnd eMark (eNot eLive))))
def eBad := eNot eSlot
def ePickTop := ePick (eEq (sArg .index) (sArg .row)) (sArg .top-sArg .index) 0
def ePickMid := ePick (eEq (sArg .index) (sArg .col)) (eCut-sArg .index) 0

theorem spanVal (w d : ℕ) (B C : ℕ → ℕ) (I J r : ℕ) (a : SpanArg) :
    ExprVal (spanInputs w d B C I J r) (sArg a) (spanNum d B C I J r a) := by sorry

theorem mark_live (hf : SpanFit K d B C I J) (hr : r≤K) (hw : 0<w) (hb : K+1<2^(w-1)) :
    ExprFlag (spanInputs w d B C I J r) eMark (J<d ∧ r=J) ∧
    ExprFlag (spanInputs w d B C I J r) eLive (1≤C r) := by sorry

theorem cutExpr_value (hf : SpanFit K d B C I J) (hr : r≤K) (hw : 0<w) (hb : K+1<2^(w-1)) :
    ExprVal (spanInputs w d B C I J r) eCut (cutRow d C J r) := by sorry

theorem incExpr_value (hf : SpanFit K d B C I J) (hr : r≤K) (hw : 0<w) (hb : K+1<2^(w-1)) :
    ExprVal (spanInputs w d B C I J r) eInc (incRow B I r) ∧
    ExprVal (spanInputs w d B C I J r) eIncNext (incRow B I (r+1)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Row Values
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Correctness of the row selection and compatibility scan -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {α : Type} {E : ℕ → α → ℕ → ℕ} {H : ℕ → α → BitVec w}
variable {D : ℕ → ℕ → α → ℕ → ℕ} {Z : ℕ → ℤ}

variable {V : α → BitVec w} {p q : WordExpr α}
variable {h h' : Prop} [Decidable h] [Decidable h']

def errorCount (d : ℕ) (B C : ℕ → ℕ) (i j : ℕ) :=
  ∑ r ∈ Finset.range (d+1), if slotLocal d B C i j r then 0 else (1:ℤ)

theorem count_fit (d : ℕ) (B C : ℕ → ℕ) (i j : ℕ) :
    0≤errorCount d B C i j ∧ errorCount d B C i j≤d+1 := by sorry

theorem errorCount_zero (d : ℕ) (B C : ℕ → ℕ) (i j : ℕ) :
    errorCount d B C i j=0 ↔ ∀ r≤d, slotLocal d B C i j r := by sorry

theorem slotExpr_value (hf : SpanFit K d B C I J) (hr : r≤K) (hw : 0<w)
    (hb : K+1<2^(w-1)) :
    ExprFlag (spanInputs w d B C I J r) eSlot (slotLocal d B C I J r) := by sorry

theorem badExpr_value (hf : SpanFit K d B C I J) (hr : r≤K) (hw : 0<w)
    (hb : K+1<2^(w-1)) :
    ExprVal (spanInputs w d B C I J r) eBad (if slotLocal d B C I J r then 0 else 1) := by sorry

theorem pickTop_value (hf : SpanFit K d B C I J) (hr : r≤K) (hw : 0<w)
    (hb : K+1<2^(w-1)) :
    ExprVal (spanInputs w d B C I J r) ePickTop (if r=I then (B r:ℤ)-r else 0) := by sorry

theorem pickMid_value (hf : SpanFit K d B C I J) (hr : r≤K) (hw : 0<w)
    (hb : K+1<2^(w-1)) :
    ExprVal (spanInputs w d B C I J r) ePickMid (if r=J then (cutRow d C J r:ℤ)-r else 0) := by sorry

theorem picked_content (d : ℕ) (B : ℕ → ℕ) (i : ℕ) :
    (∑ r ∈ Finset.range (d+1), if r=i then (B r:ℤ)-r else 0)=slotContent d B i := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Selecting the entry mode and its real phase with one compiled word -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {α : Type} {E : ℕ → α → ℕ → ℕ} {H : ℕ → α → BitVec w}
variable {D : ℕ → ℕ → α → ℕ → ℕ} {Z : ℕ → ℤ}

variable {V : α → BitVec w} {p q : WordExpr α}
variable {h h' : Prop} [Decidable h] [Decidable h']

inductive ModeArg
  | dim | row | col | errors | outgoing | incoming

def modeNum (d : ℕ) (B C : ℕ → ℕ) (i j : ℕ) : ModeArg → ℤ
  | .dim => d
  | .row => i
  | .col => j
  | .errors => errorCount d B C i j
  | .outgoing => slotContent d B i
  | .incoming => slotContent d (cutRow d C j) j

def modeInputs (w d : ℕ) (B C : ℕ → ℕ) (i j : ℕ) :=
  fun a => BitVec.ofInt w (modeNum d B C i j a)

def fArg := WordExpr.var (α:=ModeArg)
def fReady := eAnd (eLe (fArg .row) (fArg .dim))
  (eAnd (eLe (fArg .col) (fArg .dim)) (eEq (fArg .errors) 0))
def fSeed := eEq (fArg .col) (fArg .dim)
def fSame := eAnd (eEq (fArg .row) (fArg .col)) (eEq (fArg .incoming) (fArg .outgoing))
def fNew := eAnd fReady fSeed
def fSwap := eAnd fReady (eAnd (eNot fSeed) (eNot fSame))
def fKeep := eAnd fReady (eAnd (eNot fSeed) fSame)
def fSign := eAnd fSwap (eLess (fArg .outgoing) (fArg .incoming))
def modeExpr := fNew + 2*fSwap + 4*fKeep + 8*fSign

def modeCode (e : EntryCase) (v u : ℤ) : ℕ :=
  (if e=.seed then 1 else 0) + 2*(if e=.replaced then 1 else 0) +
    4*(if e=.retained then 1 else 0) + 8*(if e=.replaced ∧ u<v then 1 else 0)

def controlCode (d : ℕ) (B C : ℕ → ℕ) (i j : ℕ) :=
  modeCode (slotMode d B C i j) (slotContent d (cutRow d C j) j) (slotContent d B i)

theorem fReady_value (hf : SpanFit K d B C I J) (hw : 0<w) (hb : K+1<2^(w-1)) :
    ExprFlag (modeInputs w d B C I J) fReady (slotsPass d B C I J) := by sorry

theorem modeExpr_value (hf : SpanFit K d B C I J) (hw : 0<w) (hb : K+1<2^(w-1)) :
    ExprVal (modeInputs w d B C I J) modeExpr (controlCode d B C I J) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Scan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Computing the lower rows and the four control bits in one circuit -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

def modeScanTop (n w d : ℕ) := n+eUnit w eCut*(d+2)
def modeScanMid (n w d : ℕ) := modeScanTop n w d+eUnit w ePickTop*(d+1)
def modeScanBad (n w d : ℕ) := modeScanMid n w d+eUnit w ePickMid*(d+1)
def modeScanEnd (n w d : ℕ) := modeScanBad n w d+eUnit w eBad*(d+1)

def modeScanFee (w d : ℕ) :=
  eUnit w eCut*(d+2) + (eUnit w ePickTop*(d+1) + (eUnit w ePickMid*(d+1) +
    (eUnit w eBad*(d+1) + exprFee w modeExpr)))

def modeScanFields (n z w d : ℕ) (E : ℕ → SpanArg → ℕ → ℕ) : ModeArg → ℕ → ℕ
  | .dim => E 0 .dim
  | .row => E 0 .row
  | .col => E 0 .col
  | .errors => ePort (modeScanBad n w d) z w eBad (d+1)
  | .outgoing => ePort (modeScanTop n w d) z w ePickTop (d+1)
  | .incoming => ePort (modeScanMid n w d) z w ePickMid (d+1)

def modeScanPort (n z w d : ℕ) (E : ℕ → SpanArg → ℕ → ℕ) :=
  exprPort z w (modeScanFields n z w d E) (modeScanEnd n w d) modeExpr
def modeScanRows (n z w d : ℕ) (E : ℕ → SpanArg → ℕ → ℕ) :=
  concatAt (eUnit w eCut*(d+2)) (eRows n z w eCut E)
    (concatAt (eUnit w ePickTop*(d+1)) (eRows (modeScanTop n w d) z w ePickTop E)
      (concatAt (eUnit w ePickMid*(d+1)) (eRows (modeScanMid n w d) z w ePickMid E)
        (concatAt (eUnit w eBad*(d+1)) (eRows (modeScanBad n w d) z w eBad E)
          (exprRows z w (modeScanFields n z w d E) (modeScanEnd n w d) modeExpr))))

def SpanReady (n w d : ℕ) (E : ℕ → SpanArg → ℕ → ℕ) :=
  ∀ r<d+2, ∀ a, Accepts n w (E r a)

def SpanRead (v : ℕ → Bool) (w d : ℕ) (E : ℕ → SpanArg → ℕ → ℕ) (B C : ℕ → ℕ) (i j : ℕ) :=
  ∀ r<d+2, ∀ a, Stores v (E r a) (spanInputs w d B C i j r a)

theorem modeScan_end (n w d : ℕ) : n+modeScanFee w d = modeScanEnd n w d+exprFee w modeExpr := by sorry

theorem modeScan_bounds (n w d : ℕ) : n≤modeScanTop n w d ∧ modeScanTop n w d≤modeScanMid n w d ∧
    modeScanMid n w d≤modeScanBad n w d ∧ modeScanBad n w d≤modeScanEnd n w d := by sorry

theorem modeScanFields_before (hz : z+2≤n) (he : SpanReady n w d E) (a : ModeArg) :
    Accepts (modeScanEnd n w d) w (modeScanFields n z w d E a) := by sorry

theorem modeScan_before (hz : z+2≤n) (he : SpanReady n w d E) :
    Accepts (n+modeScanFee w d) w (modeScanPort n z w d E) := by sorry

theorem modeScan_safe (hz : z+2≤n) (hw : 0<w) (he : SpanReady n w d E) :
    Live n (modeScanFee w d) (modeScanRows n z w d E) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Scan Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Correctness of the GT compatibility circuit and its stored results -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

structure ScanRead (v : ℕ → Bool) (n z w d : ℕ) (E : ℕ → SpanArg → ℕ → ℕ)
    (B C : ℕ → ℕ) (i j : ℕ) : Prop where
  cut : ∀ r<d+2, Stores v (eItem n z w eCut E r) (BitVec.ofNat w (cutRow d C j r))
  fields : ∀ a, Stores v (modeScanFields n z w d E a) (modeInputs w d B C i j a)
  port : Stores v (modeScanPort n z w d E) (BitVec.ofNat w (controlCode d B C i j))

theorem modeScan_run (hz : FixedPair v z) (hw : 0<w) (hb : K+1<2^(w-1))
    (hf : SpanFit K d B C I J) (he : SpanRead v w d E B C I J)
    (hr : Runs n (modeScanFee w d) (modeScanRows n z w d E) v) :
    ScanRead v n z w d E B C I J := by sorry

theorem modeCode_bits (o : EntryCase) (v u : ℤ) :
    (modeCode o v u).testBit 0=decide (o=.seed) ∧
    (modeCode o v u).testBit 1=decide (o=.replaced) ∧
    (modeCode o v u).testBit 2=decide (o=.retained) ∧
    (modeCode o v u).testBit 3=decide (o=.replaced ∧ u<v) := by sorry

theorem port_flag {a : ℕ} {h : Prop} [Decidable h]
    (hz : FixedPair v z) (hs : Stores v X (BitVec.ofNat w a)) (hr : r<w)
    (he : a.testBit r=decide h) :
    Stores v (zeroHigh z 1 (fun _ => X r)) (BitVec.ofInt w (if h then 1 else 0)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Bind
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Bridging the scan to the numerator and denominator factors -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

def bindArgs (n z w d : ℕ) (E : ℕ → SpanArg → ℕ → ℕ) (r : ℕ) : DigitArg → ℕ → ℕ
  | .first => fixedWord z (if r=0 then 1 else 0)
  | .previous => fixedWord z (r-1)
  | .next => fixedWord z r
  | .left => E (r-1) .mid
  | .upper => E (r-1) .top
  | .lower => eItem n z w eCut E (r-1)
  | .above => E r .top
  | .below => eItem n z w eCut E r
  | .incoming => modeScanFields n z w d E .incoming
  | .outgoing => modeScanFields n z w d E .outgoing
  | .start => zeroHigh z 1 (fun _ => modeScanPort n z w d E 0)
  | .change => zeroHigh z 1 (fun _ => modeScanPort n z w d E 1)
  | .skip => zeroHigh z 1 (fun _ => modeScanPort n z w d E 2)

theorem bind_before (hz : z+2≤n) (hw : 3<w) (he : SpanReady n w d E)
    (r : ℕ) (hr : r<d+2) (a : DigitArg) :
    Accepts (n+modeScanFee w d) w (bindArgs n z w d E r a) := by sorry

theorem bind_store (hz : FixedPair v z) (hw : 3<w) (he : SpanRead v w d E B C I J)
    (hs : ScanRead v n z w d E B C I J)
    (r : ℕ) (hr : r<d+2) (a : DigitArg) :
    Stores v (bindArgs n z w d E r a)
      (digitInputs w (slotMode d B C I J) (cutRow d C J) B C
        (slotContent d (cutRow d C J) J) (slotContent d B I) r a) := by sorry

theorem bind_sign (hw : 3<w) (hs : ScanRead v n z w d E B C I J) :
    (if v (modeScanPort n z w d E 3) then (-1:ℝ) else 1) =
      entrySign (slotMode d B C I J) (slotContent d (cutRow d C J) J) (slotContent d B I) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Scan TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniformity of the scan and subsequent digit wiring -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

def SpanTable (D : ℕ → ℕ → SpanArg → ℕ → ℕ) : Prop :=
  ∀ {i}, Fast i → ∀ a, TableBits (fun q => D q (i q) a)

theorem modeScanTop_fast (hl : Fast l) (he : Fast e) (hg : Fast g) :
    Fast (fun q => modeScanTop (l q) (e q) (g q)) := by sorry

theorem modeScanMid_fast (hl : Fast l) (he : Fast e) (hg : Fast g) :
    Fast (fun q => modeScanMid (l q) (e q) (g q)) := by sorry

theorem modeScanBad_fast (hl : Fast l) (he : Fast e) (hg : Fast g) :
    Fast (fun q => modeScanBad (l q) (e q) (g q)) := by sorry

theorem modeScanEnd_fast (hl : Fast l) (he : Fast e) (hg : Fast g) :
    Fast (fun q => modeScanEnd (l q) (e q) (g q)) := by sorry

theorem modeScanFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => modeScanFee (e q) (g q)) := by sorry

theorem modeScanFields_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hd : SpanTable D) (i : ModeArg) :
    TableBits (fun q => modeScanFields (l q) (f q) (e q) (g q) (D q) i) := by sorry

theorem modeScanPort_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hd : SpanTable D) :
    TableBits (fun q => modeScanPort (l q) (f q) (e q) (g q) (D q)) := by sorry

theorem modeScanRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hd : SpanTable D) :
    TableRows (fun q => modeScanRows (l q) (f q) (e q) (g q) (D q)) := by sorry

theorem bindArgs_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hd : SpanTable D) (hi : Fast i) (a : DigitArg) :
    TableBits (fun q => bindArgs (l q) (f q) (e q) (g q) (D q) (i q) a) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Sign
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single binary phase for the signed reduced matrix entry -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {x y : BitVec w}

variable {A B C : ℕ → ℕ} {u' v' : ℤ} {r K : ℕ} {b' : Bool} {o : EntryCase}

variable {I J : ℕ} {R : Fin (d+1)} {L : Option (Fin d)}

variable {E : ℕ → SpanArg → ℕ → ℕ}
variable {D : ℕ → ℕ → SpanArg → ℕ → ℕ} {h : ℕ → ℕ}

variable {p F t₀ : ℕ} {T₀ : ℕ → ℕ}

def slotBit (d : ℕ) (B C : ℕ → ℕ) (i j q t : ℕ) (f : Bool) : Bool :=
  let A := cutRow d C j
  let v := slotContent d A j
  let u := slotContent d B i
  let e := slotMode d B C i j
  if radicalTest (blockProduct e A B C v u true (d+2)) (blockProduct e A B C v u false (d+2)) q t
  then decide (e=.replaced ∧ u<v) else f

def boolPhase (b : Bool) : ℝ := if b then -1 else 1

theorem slotBit_mean (d : ℕ) (B C : ℕ → ℕ) (i j q t : ℕ) :
    (boolPhase (slotBit d B C i j q t false) + boolPhase (slotBit d B C i j q t true))/2 =
      slotValue d B C i j q t := by sorry

def entryCount (w d p : ℕ) := modeScanFee w d + (judgeFee (d+2) w p + 4)

def coherentRows (n z w d p F : ℕ) (E : ℕ → SpanArg → ℕ → ℕ) (T : ℕ → ℕ) :=
  let j := n+modeScanFee w d
  let k := j+judgeFee (d+2) w p
  concatAt (modeScanFee w d) (modeScanRows n z w d E)
    (concatAt (judgeFee (d+2) w p) (judgeRows j z (d+2) w p (bindArgs n z w d E) T)
      (selectBody k (modeScanPort n z w d E 3) F (judgeAddr j z (d+2) w p T)))

def entryFlag (n w d p : ℕ) := n+modeScanFee w d+judgeFee (d+2) w p+3

theorem entry_before (n w d p : ℕ) : entryFlag n w d p < n+entryCount w d p := by sorry

theorem entry_safe (hz : z+2≤n) (hw : 3<w) (he : SpanReady n w d E)
    (ht : Accepts n p T₀) (hf : F<n) :
    Live n (entryCount w d p) (coherentRows n z w d p F E T₀) := by sorry

theorem entry_run (hz : FixedPair v z) (hb : 4*K+2<2^b)
    (hf : SpanFit K d B C I J) (he : SpanRead v (6*b) d E B C I J)
    (ht : Stores v T₀ (BitVec.ofNat p t₀)) (hT : t₀<2^p)
    (hr : Runs n (entryCount (6*b) d p) (coherentRows n z (6*b) d p F E T₀) v) :
    v (entryFlag n (6*b) d p)=slotBit d B C I J (2^p) t₀ (v F) := by sorry

end FourierSchur.SmallUniform

end
end
