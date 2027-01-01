import FourierSchur.Uniformity.BranchPositive

-- Small Uniform Chronology Branch Level Product
section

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
        (newContent (priorRows x P j (m+1)) (gtRows G (m+1))) d := by
  have hh : newContent (priorRows x P j m) (gtRows G m) = atContent P i :=
    newContent_cell (priorCells_lower hv.word _ _) (gt_lower _ _) hc
  rw [prior_peak hp he] at hc
  obtain ⟨h₁,h₂⟩ := level_changed hv hp he hc
  rw [hh,level_content hv,exchangeEntry_rows hp hv.path h₁,priorRows,priorRows,gtRows,
    prior_peak hp he,level_goal h₂,level_prior hv]

theorem normalized_product (hv : AtLevel x G P j m) (hd : m≤d) :
    normalizedBranch x G P j = gtProduct d (x j).val (priorRows x P j) (gtRows G) m := by
  induction m generalizing x P j with
  | zero => exact (Nat.not_lt_zero _ ((hv.line j).mpr le_rfl)).elim
  | succ m ih =>
    have hm : m<d := hd
    have he := Nat.le_of_lt_succ ((hv.line j).mpr le_rfl)
    rcases he.eq_or_lt with ha|ha
    · exact terminal_product hv ha
    rw [gtProduct_succ,gtEntry,if_neg ha.not_gt,if_neg ha.ne']
    split
    next hr =>
      obtain ⟨a,hc⟩ := cell_moreAt (priorCells_lower hv.word _ _) (gt_lower _ _) hr
      obtain ⟨t,rfl⟩ := P.val.symm.surjective a
      by_cases ht : ∃ r, r<j ∧ (x r).val=m
      · obtain ⟨i,hp,he⟩ := level_top_peak hv ha ht
        have hc' := hc
        rw [prior_peak hp he] at hc'
        have ha' : insertShift x i j i = x j := by rw [insertShift,if_pos rfl]
        rcases level_location hv hp he hc' with h|h
        · subst t
          obtain ⟨hk,hh⟩ := level_retained hv hp he hc'
          rw [if_pos ((same_site_iff hv hc).mpr rfl),one_mul,
            normalized_retained hv.word hp hv.path hk,ih hh hm.le,ha']
          exact gtProduct_congr _ _ (fun _ hn => shifted_rows hp he
            (fun _ h => rotated_before hp.1.le P h) hn)
        · subst t
          obtain ⟨hk,hh⟩ := level_changed hv hp he hc'
          rw [if_neg ((same_site_iff hv hc).not.mpr hp.1.ne),← level_exchange hv hp he hc,
            normalized_exchanged hv.word hp hv.path hk,ih hh hm.le,ha']
          exact congrArg (exchangeEntry P i j * ·)
            (gtProduct_congr _ _ (fun _ hn => shifted_rows hp he (fun _ _ => rfl) hn))
      · obtain ⟨he,hh⟩ := empty_level hv ht ha hc
        rw [if_pos ((same_site_iff hv hc).mpr he),one_mul,ih hh hm.le]
    next hr => rw [zero_mul,level_incompatible hv hm ha hr]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Table
section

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
    priorRows (withLetter b (letters G)) (grow h P) (Fin.last k) = gtRows G := by
  funext m
  have he : priorCells (withLetter b (letters G)) (grow h P) (Fin.last k) m =
      (gt G m).image (old h) := by
    ext a
    rw [priorCells,Finset.mem_filter,beforeCells_mem,Finset.mem_image]
    rcases cell_cases h a with ⟨c,rfl⟩|hh
    · rw [grow_old,withLetter,Fin.snoc_castSucc,hp]
      constructor
      · exact fun h => ⟨c,(gt_mem _ _ _).mpr h.2,rfl⟩
      · rintro ⟨a,ha,he⟩
        have ht := SmallFourier.old_injective h he
        subst a
        exact ⟨Fin.castSucc_lt_last _,(gt_mem _ _ _).mp ha⟩
    · rw [hh,grow_extra]
      exact iff_of_false (fun h => (lt_irrefl _ h.1)) (by
        rintro ⟨a,_,he⟩
        exact SmallFourier.old_ne_extra h a he)
  rw [priorRows,gtRows,he]
  funext r
  rw [rowExtent,Finset.sup_image]
  rfl

theorem growth_gtProduct (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d) :
    growthRatio h a G H = gtProduct d a.val (gtRows G) (gtRows H) d := by
  rw [growth_normalized,normalized_product (top_level h a G H) le_rfl,
    prior_initial h G _ (growthPath_refines h G H) a,withLetter,Fin.snoc_last]

def gtMatrix (μ : Shape k) (d : ℕ) : Matrix (LetterResults μ d) (LetterChoices μ d) ℝ :=
  Matrix.of fun r c => gtProduct d c.2.val (gtRows c.1) (gtRows r.2) d

theorem gtMatrix_apply (r : LetterResults μ d) (c : LetterChoices μ d) :
    gtMatrix μ d r c = letterBranch r c :=
  (growth_gtProduct r.1.property c.2 c.1 r.2).symm

theorem gtMatrix_orthogonal (μ : Shape k) (d : ℕ) :
    (gtMatrix μ d).transpose * gtMatrix μ d = 1 ∧
      gtMatrix μ d * (gtMatrix μ d).transpose = 1 := by
  have he : gtMatrix μ d = evaluatedCG μ d :=
    Matrix.ext (fun _ _ => (gtMatrix_apply _ _).trans (evaluatedCG_apply _ _).symm)
  rw [he]
  exact evaluatedCG_orthogonal μ d

theorem gtMatrix_step (h : Covers μ s) (a : Fin d) (H : SSYT s d)
    (P : SYT μ) (x : Word k d) :
    amplitude H (grow h P) (withLetter a x) =
      ∑ G : SSYT μ d, gtMatrix μ d ⟨⟨s,h⟩,H⟩ (G,a) * amplitude G P x := by
  rw [growth_matrix_real]
  exact Finset.sum_congr rfl (fun G _ => congrArg (· * amplitude G P x)
    (gtMatrix_apply ⟨⟨s,h⟩,H⟩ (G,a)).symm)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Chain
section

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

theorem strip_antitone (hs : rowStrip L U) : Antitone U :=
  antitone_nat_of_succ_le (fun r => (hs r).1.trans (hs r).2)

theorem strip_lower_antitone (hs : rowStrip L U) : Antitone L :=
  antitone_nat_of_succ_le (fun r => (hs (r+1)).2.trans (hs r).1)

theorem chain_mono (hc : RowChain X d) : Monotone X := by
  apply monotone_nat_of_le_succ
  intro m
  rcases lt_or_ge m d with h|h
  · exact fun r => (hc.step m h r).2
  · rw [hc.full m h,hc.full (m+1) (by omega)]

theorem chain_shape (hc : RowChain X d) (m : ℕ) : rowShape (X m) m := by
  induction m with
  | zero =>
    rw [hc.base]
    exact ⟨fun _ _ _ => le_rfl,fun _ _ => rfl⟩
  | succ m ih =>
    rcases lt_or_ge m d with h|h
    · refine ⟨strip_antitone (hc.step m h),?_⟩
      intro r hr
      cases r with
      | zero => omega
      | succ r => exact Nat.eq_zero_of_le_zero ((hc.step m h r).1.trans_eq (ih.2 r (by omega)))
    · rw [hc.full (m+1) (by omega),← hc.full m h]
      exact ⟨ih.1,fun r hr => ih.2 r (by omega)⟩

theorem gtRows_mem (G : SSYT μ d) (m : ℕ) (a : Cell μ) :
    (col a).val < gtRows G m (row a).val ↔ (G.val a).val<m :=
  (rowExtent_at (gt_lower G m) a).trans (gt_mem G m a)

theorem gtRows_full (G : SSYT μ d) (hm : d≤m) : gtRows G m = lengths μ := by
  have he : gt G m=Finset.univ := by
    ext a
    rw [gt_mem]
    exact iff_of_true ((G.val a).isLt.trans_le hm) (Finset.mem_univ _)
  rw [gtRows,he,rowExtent_univ]

theorem gtRows_chain (G : SSYT μ d) : RowChain (gtRows G) d := by
  refine ⟨?_,?_,fun _ h => (gtRows_full G h).trans (gtRows_full G le_rfl).symm⟩
  · have he : gt G 0=∅ := by ext; simp [gt_mem]
    funext r
    simp [gtRows,he,rowExtent]
  · intro m _ r
    refine ⟨?_,Finset.sup_mono (Tableaux.gt_nested G (Nat.le_succ _))⟩
    by_contra! he
    obtain ⟨a,ha,hr,hc⟩ := (rowExtent_mem (gt_lower G (m+1)) (r+1) _).mp he
    have hr' : r<k := by have := (row a).isLt;omega
    let b : Cell μ := ⟨(⟨r,hr'⟩,col a),μ.property.2
      (show ((⟨r,hr'⟩:Fin k),col a) ≤ a.val from
        ⟨show r≤(row a).val by omega,le_rfl⟩) a.property⟩
    have hl := G.property.2 b a rfl (show r < (row a).val by omega)
    have hb : (G.val b).val<m :=
      lt_of_lt_of_le hl (Nat.le_of_lt_succ ((gt_mem G _ _).mp ha))
    exact lt_irrefl _ ((rowExtent_mem (gt_lower G m) r _).mpr
      ⟨b,(gt_mem G _ _).mpr hb,rfl,hc⟩)

theorem gtRows_injective : Function.Injective (gtRows (μ:=μ) (d:=d)) := by
  intro G H he
  apply Tableaux.gt_injective
  funext m
  exact (rowExtent_eq (gt_lower G _) (gt_lower H _)).mp (congrFun he m)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Recover
section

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
    ∃ v : Fin d, ∀ m, v.val < m ↔ (col a).val < X m (row a).val := by
  have hh : ∃ m, (col a).val < X m (row a).val :=
    ⟨d,by rw [he]; exact SmallCorner.at_cell a⟩
  let q := Nat.find hh
  have hq : (col a).val < X q (row a).val := Nat.find_spec hh
  have hn : 0<q := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,hc.base] at hq
    exact Nat.not_lt_zero _ hq
  have hb : q≤d := Nat.find_min' hh (by rw [he];exact SmallCorner.at_cell a)
  refine ⟨⟨q-1,by omega⟩,?_⟩
  intro m
  change q-1<m ↔ _
  exact ⟨fun h => hq.trans_le (chain_mono hc (show q≤m by omega) _),
    fun h => by have hl : q≤m := Nat.find_min' hh h;omega⟩

theorem chain_realize (hc : RowChain X d) (he : X d=lengths μ) : ∃ G : SSYT μ d, gtRows G=X := by
  choose f hf using chain_threshold hc he
  have hm : Monotone f := by
    intro a b h
    apply Nat.le_of_lt_succ
    rw [hf]
    exact lt_of_le_of_lt (show (col a).val ≤ (col b).val from h.2)
      (((hf b _).mp (Nat.lt_succ_self _)).trans_le
        ((chain_shape hc _).1 (show (row a).val ≤ (row b).val from h.1)))
  have hs : ∀ a b, col a=col b → row a<row b → f a < f b := by
    intro a b h₁ h₂
    rw [Fin.lt_def,hf]
    have hb := (hf b _).mp (Nat.lt_succ_self _)
    have hx := (hc.step (f b).val (f b).isLt (row a).val).1
    rw [h₁]
    exact (hb.trans_le ((chain_shape hc _).1
      (show (row a).val+1 ≤ (row b).val from h₂))).trans_le hx
  let G : SSYT μ d := ⟨f,hm,hs⟩
  refine ⟨G,?_⟩
  funext m r
  apply le_antisymm
  · by_contra! h
    obtain ⟨a,ha,hr,hc'⟩ := (rowExtent_mem (gt_lower G m) r _).mp h
    have h₁ := (hf a m).mp ((gt_mem G m a).mp ha)
    rw [hr,hc'] at h₁
    exact lt_irrefl _ h₁
  · by_contra! h
    have ht : X m ≤ lengths μ := by
      rw [← he]
      rcases le_total m d with h|h
      · exact chain_mono hc h
      · exact le_of_eq (hc.full _ h)
    obtain ⟨a,hr,hc'⟩ := (SmallCorner.at_position μ r _).mp (h.trans_le (ht r))
    have ha := (hf a m).mpr (by rw [hr,hc'];exact h)
    exact lt_irrefl _ ((rowExtent_mem (gt_lower G m) r _).mpr
      ⟨a,(gt_mem G m a).mpr ha,hr,hc'⟩)

theorem rowShape_realize (hs : rowShape L d) : ∃ k, ∃ μ : Shape k, lengths μ = L := by
  let l := fun i : Fin d => L i.val
  have hl : Antitone l := fun _ _ h => hs.1 h
  obtain ⟨μ,hμ,he⟩ := Partition.shape_of_partition l hl
  refine ⟨_,μ,?_⟩
  funext r
  rcases lt_or_ge r d with h|h
  · exact congrFun he ⟨r,h⟩
  · rw [lengths_zero μ _ (hμ.trans h),hs.2 r h]

theorem canonical_chain (hs : rowShape L d) : ∃ X, RowChain X d ∧ X d=L := by
  let X := fun m r : ℕ => if r<m then L r else 0
  have he (m : ℕ) (hm : d≤m) : X m=L := by
    funext r
    unfold X
    split
    · rfl
    next h => exact (hs.2 r (by omega)).symm
  refine ⟨X,⟨by funext r;simp [X],?_,fun _ h => (he _ h).trans (he _ le_rfl).symm⟩,he _ le_rfl⟩
  intro m _ r
  have he : L (r+1) ≤ L r := hs.1 (Nat.le_succ r)
  unfold X
  split_ifs <;> omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Cover
section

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
    p∈μ.val ↔ p.2.val < lengths μ p.1.val := by
  rw [SmallCorner.at_position]
  refine ⟨fun h => ⟨⟨p,h⟩,rfl,rfl⟩,?_⟩
  rintro ⟨a,ha,hb⟩
  have he : a.val=p := Prod.ext (Fin.ext ha) (Fin.ext hb)
  exact he ▸ a.property

theorem lengths_injective : Function.Injective (lengths (k:=k)) := by
  intro μ ν h
  apply Subtype.ext
  ext p
  rw [length_position,length_position,h]

theorem cover_rows (h : Covers μ s) : moreRows (lengths μ) (lengths s) := by
  let A := Finset.univ.image (old h)
  have ha : IsLowerSet (A:Set (Cell s)) := by
    intro b a hab hb
    obtain ⟨c,_,hc⟩ := Finset.mem_image.mp hb
    subst b
    rcases cell_cases h a with ⟨b,rfl⟩|he
    · exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩
    · subst a
      exact (extra_not_le h c hab).elim
  have hb : IsLowerSet ((Finset.univ:Finset (Cell s)):Set (Cell s)) :=
    fun _ _ _ _ => Finset.mem_univ _
  have he : addedCell A Finset.univ (extra h) := by
    constructor
    · intro hc
      obtain ⟨c,_,he⟩ := Finset.mem_image.mp hc
      exact SmallFourier.old_ne_extra h _ he
    · ext a
      refine iff_of_true (Finset.mem_univ _) ?_
      rw [Finset.mem_insert]
      rcases cell_cases h a with ⟨c,rfl⟩|hn
      · exact .inr (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩)
      · exact .inl hn
  have ht : rowExtent A = lengths μ := by
    rw [← rowExtent_univ]
    funext r
    rw [rowExtent,Finset.sup_image]
    rfl
  have ht' := (moreAt_cell ha hb he).1
  rw [rowExtent_univ,ht] at ht'
  exact ⟨_,ht'⟩

theorem longer_rows {r : ℕ} (h : moreAt L U r) : L≤U := by
  intro t
  rw [h t]
  exact Nat.le_add_right _ _

theorem moreRows_height (h : moreRows L U) (hs : rowShape U d) :
    ∃ r, r<d ∧ moreAt L U r := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r,?_,hr⟩
  by_contra! he
  have hh := hr r
  rw [if_pos rfl,hs.2 r he] at hh
  omega

theorem length_sum (μ : Shape k) (h : Tableaux.height μ≤m) :
    ∑ i ∈ Finset.range m, lengths μ i = k := by
  refine Eq.trans ?_ (AlphabetRestriction.lengths_sum μ)
  symm
  exact Finset.sum_subset (Finset.range_mono h)
    (fun r _ hr => lengths_zero μ _ (le_of_not_gt (fun h => hr (Finset.mem_range.mpr h))))

theorem rows_cover (hs : rowShape U d) (h : moreRows (lengths μ) U) :
    ∃ u : Up μ, lengths u.val = U := by
  obtain ⟨n,s,rfl⟩ := rowShape_realize hs
  obtain ⟨r,hr⟩ := h
  let m := Tableaux.height μ + Tableaux.height s + r + 1
  have ha : Tableaux.height μ ≤ m := by unfold m;omega
  have hb : Tableaux.height s ≤ m := by unfold m;omega
  have he : n=k+1 := by
    have hm : r∈Finset.range m := Finset.mem_range.mpr (by unfold m;omega)
    rw [← length_sum s hb]
    unfold moreAt at hr
    simp_rw [hr]
    rw [Finset.sum_add_distrib,length_sum μ ha,Finset.sum_ite_eq',if_pos hm]
  subst n
  refine ⟨⟨s,?_⟩,rfl⟩
  intro p hp
  exact (length_position s _).mpr (((length_position μ _).mp hp).trans_le (longer_rows hr _))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Cut
section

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

theorem cut_chain (hc : RowChain X (d+1)) : RowChain (cutRows X d) d := by
  unfold cutRows
  refine ⟨by simpa using hc.base,?_,fun r h => by rw [min_eq_right h,min_self]⟩
  intro r h
  rw [min_eq_left h.le,min_eq_left h]
  exact hc.step r (by omega)

theorem cut_top (X : ℕ → ℕ → ℕ) (d : ℕ) : cutRows X d d = X d := by simp [cutRows]

theorem extend_chain (hc : RowChain X d) (hs : rowStrip (X d) L) :
    RowChain (extendRows X d L) (d+1) := by
  unfold extendRows
  refine ⟨by simp [hc.base],?_,fun r h => by rw [if_neg (by omega),if_neg (by omega)]⟩
  intro r h
  rw [if_pos (by omega)]
  rcases (Nat.le_of_lt_succ h).eq_or_lt with he|he
  · rw [if_neg (by omega),he]
    exact hs
  · rw [if_pos (show r+1≤d from he)]
    exact hc.step r he

theorem cut_extend (hc : RowChain X d) (L : ℕ → ℕ) : cutRows (extendRows X d L) d=X := by
  funext r
  rw [cutRows,extendRows,if_pos (min_le_right r d)]
  rcases le_total r d with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,hc.full r h]

theorem extend_cut (hc : RowChain X (d+1)) :
    extendRows (cutRows X d) d (X (d+1))=X := by
  funext r
  rw [extendRows,cutRows]
  split
  next h => rw [min_eq_left h]
  next h => exact (hc.full r (by omega)).symm

theorem cut_injective {G H : SSYT μ (d+1)}
    (he : cutRows (gtRows G) d = cutRows (gtRows H) d) : G=H := by
  apply gtRows_injective
  have hg := extend_cut (gtRows_chain G)
  have hh := extend_cut (gtRows_chain H)
  rw [gtRows_full _ le_rfl,he] at hg
  rw [gtRows_full _ le_rfl] at hh
  exact hg.symm.trans hh

theorem cut_horizontal (G : SSYT μ (d+1)) : rowStrip (gtRows G d) (lengths μ) := by
  have ht := (gtRows_chain G).step d (by omega)
  rw [gtRows_full G le_rfl] at ht
  exact ht

theorem cut_surjective (hc : RowChain X d) (hs : rowStrip (X d) (lengths μ)) :
    ∃ G : SSYT μ (d+1), cutRows (gtRows G) d=X := by
  obtain ⟨G,hg⟩ := chain_realize (extend_chain hc hs)
    (show extendRows X d (lengths μ) (d+1)=lengths μ by simp [extendRows])
  exact ⟨G,by rw [hg,cut_extend hc]⟩

theorem cut_eq (hx : RowChain X d) (hy : RowChain Y d) :
    X=Y ↔ ∀ r, r<d → X (r+1)=Y (r+1) := by
  refine ⟨fun h _ _ => by rw [h],?_⟩
  intro h
  have hh (m : ℕ) (hm : m≤d) : X m=Y m := by
    cases m
    · rw [hx.base,hy.base]
    · exact h _ hm
  funext m
  rcases le_total m d with ht|ht
  · exact hh m ht
  · rw [hx.full _ ht,hy.full _ ht,hh _ le_rfl]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Trim
section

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
    rowPlancherel L z (d+1)=rowPlancherel L z d := by
  rw [rowPlancherel,rowPlancherel,Finset.prod_range_succ,rowDelta,h,h',
    div_self (safeGap_ne _),mul_one]

theorem leave_pad (h : L d=0) (h' : U d=0) (z : ℝ) :
    rowLeave L U z (d+1)=rowLeave L U z d := by
  rw [rowLeave,rowLeave,Finset.prod_range_succ,h,h',div_self (safeGap_ne _),mul_one]

theorem arrive_pad (h : L d=0) (h' : U d=0) (z : ℝ) :
    rowArrive L U z (d+1)=rowArrive L U z d := by
  rw [rowArrive,rowArrive,Finset.prod_range_succ,h,h',div_self (safeGap_ne _),mul_one]

theorem gtEntry_pad (hx : RowChain X (d+1)) (hy : RowChain Y (d+1)) (hm : m<d) (a : ℕ) :
    gtEntry (d+1) a m (X m) (X (m+1)) (Y m) (Y (m+1)) =
    gtEntry d a m (X m) (X (m+1)) (Y m) (Y (m+1)) := by
  have h₁ := (chain_shape hx m).2 d hm.le
  have h₂ := (chain_shape hx (m+1)).2 d hm
  have h₃ := (chain_shape hy m).2 d hm.le
  have h₄ := (chain_shape hx m).2 (d+1) (by omega)
  have h₅ := (chain_shape hx (m+1)).2 (d+1) (by omega)
  simp only [gtEntry,seedRows,exchangeRows,charge_pad h₁ h₄,charge_pad h₂ h₅,
    leave_pad h₃ h₂,arrive_pad h₃ h₂]

theorem gtProduct_cut (hx : RowChain X (d+1)) (hy : RowChain Y (d+1)) (a : ℕ) :
    gtProduct (d+1) a X Y d = gtProduct d a (cutRows X d) (cutRows Y d) d := by
  apply Finset.prod_congr rfl
  intro r hr
  have hm := Finset.mem_range.mp hr
  rw [gtEntry_pad hx hy hm]
  simp only [cutRows,min_eq_left hm.le,min_eq_left (show r+1≤d from hm)]

theorem gtProduct_top (hx : RowChain X (d+1)) (hy : RowChain Y (d+1)) :
    gtProduct (d+1) d X Y d =
      if cutRows X d = cutRows Y d then 1 else 0 := by
  rw [gtProduct_cut hx hy,gtProduct_below]
  simp only [← cut_eq (cut_chain hx) (cut_chain hy)]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Middle
section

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

theorem mid_ext {r t : BranchMid μ d} (h₁ : r.lower=t.lower) (h₂ : r.path=t.path) : r=t := by
  cases r
  cases t
  congr

theorem mid_lower_le (p : BranchMid μ d) (r : ℕ) : p.lower r ≤ k :=
  (p.source.2.1 r).2.trans (SmallCorner.length_le μ _)

theorem mid_path_le (p : BranchMid μ d) (m r : ℕ) : p.path m r ≤ k+1 := by
  have ht : p.path m ≤ p.path d := by
    rcases le_total m d with h|h
    · exact chain_mono p.chain h
    · exact le_of_eq (p.chain.full _ h)
  apply (ht r).trans
  rcases p.source.2.2 with h|⟨q,hq⟩
  · rw [← h]
    exact (mid_lower_le p r).trans (Nat.le_succ _)
  · rw [hq]
    exact Nat.add_le_add (mid_lower_le p r) (by split <;> omega)

def midIndex (p : BranchMid μ d) :
    (Fin d → Fin (k+1)) × (Fin (d+1) → Fin d → Fin (k+2)) :=
  (fun r => ⟨p.lower r.val,Nat.lt_succ_of_le (mid_lower_le p _)⟩,
    fun m r => ⟨p.path m.val r.val,Nat.lt_succ_of_le (mid_path_le p _ _)⟩)

theorem midIndex_injective : Function.Injective (midIndex (μ:=μ) (d:=d)) := by
  intro r t h
  apply mid_ext
  · funext q
    rcases lt_or_ge q d with hq|hq
    · exact congrArg Fin.val (congrFun (congrArg Prod.fst h) ⟨q,hq⟩)
    · rw [r.source.1.2 q hq,t.source.1.2 q hq]
  · have he (m : ℕ) (hm : m≤d) : r.path m=t.path m := by
      funext q
      rcases lt_or_ge q d with hq|hq
      · exact congrArg Fin.val (congrFun (congrFun (congrArg Prod.snd h)
          ⟨m,Nat.lt_succ_of_le hm⟩) ⟨q,hq⟩)
      · rw [(chain_shape r.chain m).2 q (hm.trans hq),(chain_shape t.chain m).2 q (hm.trans hq)]
    funext m
    rcases le_total m d with hm|hm
    · exact he _ hm
    · rw [r.chain.full m hm,t.chain.full m hm,he _ le_rfl]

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

theorem moreRows_ne (h : moreRows L U) : L≠U := by
  obtain ⟨r,hr⟩ := h
  intro he
  have hh := hr r
  rw [he,if_pos rfl] at hh
  omega

theorem branchPrior_support {p : BranchMid μ d} {c : LetterChoices μ (d+1)}
    (h : branchPrior p c ≠ 0) : gtRows c.1 d=p.lower := by
  by_contra hn
  exact h (by rw [branchPrior,if_neg hn])

theorem branchAfter_support {p : BranchMid μ d} {r : LetterResults μ (d+1)}
    (h : branchAfter r p ≠ 0) : cutRows (gtRows r.2) d=p.path := by
  by_contra hn
  exact h (by rw [branchAfter,if_neg hn])

theorem gtMatrix_content (r : LetterResults μ (d+1)) (c : LetterChoices μ (d+1)) :
    gtMatrix μ (d+1) r c =
      gtEntry (d+1) c.2.val d (gtRows c.1 d) (lengths μ) (gtRows r.2 d) (lengths r.1.val) *
      gtProduct (d+1) c.2.val (gtRows c.1) (gtRows r.2) d := by
  rw [gtMatrix,Matrix.of_apply,gtProduct_succ,gtRows_full _ le_rfl,gtRows_full _ le_rfl]

theorem gtMatrix_compatible {r : LetterResults μ (d+1)} {c : LetterChoices μ (d+1)}
    (h : gtMatrix μ (d+1) r c ≠ 0) :
    ∃ p : BranchMid μ d, gtRows c.1 d=p.lower ∧ cutRows (gtRows r.2) d=p.path := by
  refine ⟨⟨gtRows c.1 d,cutRows (gtRows r.2) d,cut_chain (gtRows_chain _),
    chain_shape (gtRows_chain _) d,cut_horizontal _,?_⟩,rfl,rfl⟩
  rw [cut_top]
  rw [gtMatrix_content] at h
  have hl : c.2.val≤d := Nat.le_of_lt_succ c.2.isLt
  rcases hl.eq_or_lt with he|he
  · left
    rw [he,gtProduct_top (gtRows_chain _) (gtRows_chain _)] at h
    split at h
    next he' => exact (cut_top _ _).symm.trans ((congrFun he' d).trans (cut_top _ _))
    next => exact (h (mul_zero _)).elim
  · right
    by_contra hn
    rw [gtEntry,if_neg he.not_gt,if_neg he.ne',if_neg hn,zero_mul] at h
    exact h rfl

theorem gtMatrix_factor {p : BranchMid μ d} {r : LetterResults μ (d+1)}
    {c : LetterChoices μ (d+1)} (hc : gtRows c.1 d=p.lower)
    (hr : cutRows (gtRows r.2) d=p.path) :
    gtMatrix μ (d+1) r c = branchAfter r p * branchPrior p c := by
  have he : gtRows r.2 d=p.path d := (cut_top _ _).symm.trans (congrFun hr d)
  rw [gtMatrix_content,branchAfter,if_pos hr,branchPrior,if_pos hc,he,hc]
  have hl : c.2.val≤d := Nat.le_of_lt_succ c.2.isLt
  rcases hl.eq_or_lt with ha|ha
  · rw [ha,if_pos rfl,gtProduct_top (gtRows_chain _) (gtRows_chain _),hr]
    split
    next h =>
      have ht : p.lower=p.path d :=
        hc.symm.trans ((cut_top _ _).symm.trans (congrFun h d))
      rw [reducedScalar,if_pos ht,gtEntry,if_neg (lt_irrefl _),if_pos rfl]
    next => simp
  · rw [if_neg ha.ne,gtEntry,if_neg ha.not_gt,if_neg ha.ne',
      gtProduct_cut (gtRows_chain _) (gtRows_chain _),hr]
    split
    next h => rw [reducedScalar,if_neg (moreRows_ne h)]
    next => simp

theorem gtMatrix_split (μ : Shape k) (d : ℕ) :
    gtMatrix μ (d+1) = afterMatrix μ d * priorMatrix μ d := by
  ext r c
  rw [Matrix.mul_apply,afterMatrix,priorMatrix]
  simp only [Matrix.of_apply]
  by_cases he : ∃ p : BranchMid μ d, gtRows c.1 d=p.lower ∧ cutRows (gtRows r.2) d=p.path
  · obtain ⟨p,hc,hr⟩ := he
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
    · exact gtMatrix_factor hc hr
    · intro q _ hq
      by_contra hh
      apply hq
      exact mid_ext ((branchPrior_support (right_ne_zero_of_mul hh)).symm.trans hc)
        ((branchAfter_support (left_ne_zero_of_mul hh)).symm.trans hr)
  · rw [not_ne_iff.mp (fun h => he (gtMatrix_compatible h))]
    symm
    apply Finset.sum_eq_zero
    intro p _
    by_contra hh
    exact he ⟨p,branchPrior_support (right_ne_zero_of_mul hh),
      branchAfter_support (left_ne_zero_of_mul hh)⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Prior Basis
section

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
    c.2.val=d ∧ cutRows (gtRows c.1) d=R.path := by
  have hn : ¬moreRows R.lower (R.path d) := fun hh => moreRows_ne hh hs
  rw [branchPrior,if_pos (branchPrior_support h),if_neg hn] at h
  split_ifs at h <;> simp_all

theorem prior_move_support (hs : moreRows R.lower (R.path d)) {c : LetterChoices μ (d+1)}
    (h : branchPrior R c ≠ 0) : c.2.val<d := by
  have hc := branchPrior_support h
  refine lt_of_le_of_ne (Nat.le_of_lt_succ c.2.isLt) ?_
  intro he
  have ht : cutRows (gtRows c.1) d≠R.path := fun hh =>
    moreRows_ne hs (hc.symm.trans ((cut_top _ _).symm.trans (congrFun hh d)))
  exact h (by rw [branchPrior,if_pos hc,if_pos he,if_neg ht])

theorem prior_seed (hs : R.lower=R.path d) (T : BranchMid μ d) :
    ∑ c, branchPrior R c * branchPrior T c = if R=T then 1 else 0 := by
  obtain ⟨G,hG⟩ := cut_surjective R.chain (show rowStrip (R.path d) (lengths μ) from
    hs ▸ R.source.2.1)
  let c : LetterChoices μ (d+1) := (G,Fin.last d)
  have he : gtRows c.1 d = R.lower := (cut_top _ _).symm.trans ((congrFun hG d).trans hs.symm)
  have ht : c.2.val=d := rfl
  have hr : branchPrior R c = 1 := by rw [branchPrior,if_pos he,if_pos ht,if_pos hG]
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _),hr,one_mul]
  · split
    next h => rw [← h,hr]
    next h =>
      by_contra hn
      have hv := branchPrior_support hn
      rw [branchPrior,if_pos hv,if_pos ht] at hn
      split at hn
      next hh => exact h (mid_ext (he.symm.trans hv) (hG.symm.trans hh))
      next => exact hn rfl
  · intro e _ hn
    by_contra hh
    obtain ⟨he',hg⟩ := prior_seed_support hs (left_ne_zero_of_mul hh)
    exact hn (Prod.ext (cut_injective (hg.trans hG.symm)) (Fin.ext he'))

theorem lower_inputs (hs : rowStrip (lengths θ) (lengths μ)) (d : ℕ) :
    ∃ f : LetterChoices θ d → LetterChoices μ (d+1),
      Function.Injective f ∧
      (∀ c, cutRows (gtRows (f c).1) d=gtRows c.1 ∧ (f c).2.val=c.2.val) ∧
      ∀ e, gtRows e.1 d=lengths θ → e.2.val<d → e∈Set.range f := by
  have ht (c : LetterChoices θ d) : rowStrip (gtRows c.1 d) (lengths μ) := by
    rw [gtRows_full _ le_rfl]
    exact hs
  choose g hg using fun c => cut_surjective (gtRows_chain _) (ht c)
  let f : LetterChoices θ d → LetterChoices μ (d+1) := fun c => (g c,c.2.castSucc)
  refine ⟨f,?_,fun c => ⟨hg c,rfl⟩,?_⟩
  · intro a b he
    have he₁ : g a=g b := congrArg Prod.fst he
    have he₂ : a.2.castSucc=b.2.castSucc := congrArg Prod.snd he
    exact Prod.ext (gtRows_injective ((hg a).symm.trans (he₁ ▸ hg b)))
      (Fin.castSucc_injective _ he₂)
  · intro e he hh
    obtain ⟨G,hG⟩ := chain_realize (cut_chain (gtRows_chain e.1)) ((cut_top _ _).trans he)
    let c : LetterChoices θ d := (G,⟨e.2.val,hh⟩)
    exact ⟨c,Prod.ext (cut_injective ((hg c).trans hG)) (Fin.ext rfl)⟩

theorem move_output (hl : lengths θ=R.lower) (hs : moreRows R.lower (R.path d)) :
    ∃ r : LetterResults θ d, gtRows r.2=R.path := by
  have he : moreRows (lengths θ) (R.path d) := by rw [hl];exact hs
  obtain ⟨u,hu⟩ := rows_cover (chain_shape R.chain d) he
  obtain ⟨G,hG⟩ := chain_realize R.chain hu.symm
  exact ⟨⟨u,G⟩,hG⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Prior Orthogonal
section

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

theorem result_injective {r t : LetterResults θ d} (h : gtRows r.2=gtRows t.2) : r=t := by
  rcases r with ⟨r,G⟩
  rcases t with ⟨t,H⟩
  change gtRows G=gtRows H at h
  have h₁ : lengths r.val=lengths t.val :=
    (gtRows_full G le_rfl).symm.trans ((congrFun h d).trans (gtRows_full H le_rfl))
  have ht : r=t := Subtype.ext (lengths_injective h₁)
  subst t
  exact congrArg (Sigma.mk r) (gtRows_injective h)

theorem prior_move_entry (hl : lengths θ=R.lower) (hs : moreRows R.lower (R.path d))
    {r : LetterResults θ d} (hr : gtRows r.2=R.path)
    {c : LetterChoices θ d} {e : LetterChoices μ (d+1)}
    (he : cutRows (gtRows e.1) d=gtRows c.1 ∧ e.2.val=c.2.val) :
    branchPrior R e = gtMatrix θ d r c := by
  have h₁ : gtRows e.1 d=R.lower :=
    (cut_top _ _).symm.trans ((congrFun he.1 d).trans ((gtRows_full _ le_rfl).trans hl))
  have h₂ : e.2.val≠d := (lt_of_eq_of_lt he.2 c.2.isLt).ne
  rw [branchPrior,if_pos h₁,if_neg h₂,if_pos hs,gtMatrix,Matrix.of_apply,he.1,he.2,hr]

theorem prior_move (hs : moreRows R.lower (R.path d)) (ht : moreRows T.lower (T.path d))
    (he : R.lower=T.lower) :
    ∑ c, branchPrior R c * branchPrior T c = if R=T then 1 else 0 := by
  obtain ⟨n,θ,hθ⟩ := rowShape_realize R.source.1
  obtain ⟨r,hr⟩ := move_output hθ hs
  obtain ⟨t,ht'⟩ := move_output (hθ.trans he) ht
  obtain ⟨f,hf,hh,hg⟩ := lower_inputs (show rowStrip (lengths θ) (lengths μ) by
    rw [hθ];exact R.source.2.1) d
  have heq : r=t ↔ R=T := by
    constructor
    · intro h
      subst t
      exact mid_ext he (hr.symm.trans ht')
    · intro h
      subst T
      exact result_injective (hr.trans ht'.symm)
  have ho := congrFun (congrFun (gtMatrix_orthogonal θ d).2 r) t
  rw [Matrix.mul_apply,Matrix.one_apply] at ho
  simp only [Matrix.transpose_apply,heq] at ho
  refine Eq.trans ?_ ho
  symm
  apply Fintype.sum_of_injective f hf
  · intro e hn
    by_contra ha
    have h := left_ne_zero_of_mul ha
    exact hn (hg _ ((branchPrior_support h).trans hθ.symm) (prior_move_support hs h))
  · intro c
    rw [prior_move_entry hθ hs hr (hh c),prior_move_entry (hθ.trans he) ht ht' (hh c)]

theorem prior_orthogonal (μ : Shape k) (d : ℕ) :
    priorMatrix μ d * (priorMatrix μ d).transpose = 1 := by
  ext R T
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [priorMatrix,Matrix.of_apply,Matrix.transpose_apply]
  rcases R.source.2.2 with hs|hs
  · exact prior_seed hs T
  rcases T.source.2.2 with ht|ht
  · simpa only [mul_comm,eq_comm] using prior_seed ht R
  by_cases he : R.lower=T.lower
  · exact prior_move hs ht he
  rw [if_neg (show R≠T from fun h => he (h ▸ rfl))]
  apply Finset.sum_eq_zero
  intro c _
  by_contra h
  exact he ((branchPrior_support (left_ne_zero_of_mul h)).symm.trans
    (branchPrior_support (right_ne_zero_of_mul h)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Post
section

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
    afterMatrix μ d = gtMatrix μ (d+1) * (priorMatrix μ d).transpose := by
  rw [gtMatrix_split,Matrix.mul_assoc,prior_orthogonal,Matrix.mul_one]

theorem prior_complete (μ : Shape k) (d : ℕ) :
    (priorMatrix μ d).transpose * priorMatrix μ d = 1 := by
  calc
    _ = ((gtMatrix μ (d+1)).transpose * gtMatrix μ (d+1)) *
        ((priorMatrix μ d).transpose * priorMatrix μ d) := by
      rw [(gtMatrix_orthogonal μ (d+1)).1,Matrix.one_mul]
    _ = 1 := by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc (gtMatrix μ (d+1)),← after_expansion,
        ← gtMatrix_split,(gtMatrix_orthogonal μ (d+1)).1]

theorem after_orthogonal (μ : Shape k) (d : ℕ) :
    (afterMatrix μ d).transpose * afterMatrix μ d = 1 ∧
      afterMatrix μ d * (afterMatrix μ d).transpose = 1 := by
  rw [after_expansion,Matrix.transpose_mul,Matrix.transpose_transpose]
  constructor
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc (priorMatrix μ d),(gtMatrix_orthogonal _ _).1,
      Matrix.mul_one,prior_orthogonal]
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc (gtMatrix μ _),prior_complete,
      Matrix.mul_one,(gtMatrix_orthogonal _ _).2]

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

theorem decRow_more {r : ℕ} (h : moreAt L U r) : decRow U r=L := by
  funext n
  rw [decRow,h,Nat.add_sub_cancel]

theorem valid_moreAt {r : Fin d} (h : sourceValid L U (some r)) :
    moreAt (sourceOf U (some r)) U r.val := by
  have hn : decRow U r.val≠U := h.2 (by simp)
  have hp : 0<U r.val := by
    by_contra! he
    apply hn
    funext n
    unfold decRow
    split
    next h => rw [h];omega
    next => simp
  intro n
  rw [sourceOf,decRow]
  split
  next h => rw [h];omega
  next => simp

theorem validIn_unique {r t : ValidIn d L U}
    (he : sourceOf U r.val=sourceOf U t.val) : r=t := by
  apply Subtype.ext
  rcases r with ⟨_|r,hr⟩ <;> rcases t with ⟨_|t,ht⟩
  · rfl
  · exact (ht.2 (by simp) he.symm).elim
  · exact (hr.2 (by simp) he).elim
  · have ha := valid_moreAt hr
    change sourceOf U (some r)=sourceOf U (some t) at he
    rw [he] at ha
    exact congrArg some (Fin.ext (moreAt_unique ha (valid_moreAt ht)))

theorem validOut_unique {r t : ValidOut d L U}
    (he : incRow L r.val.val=incRow L t.val.val) : r=t := by
  have ha : moreAt L (incRow L r.val.val) r.val.val := fun _ => rfl
  rw [he] at ha
  exact Subtype.ext (Fin.ext (moreAt_unique ha (show moreAt L (incRow L t.val.val) t.val.val
    from fun _ => rfl)))

theorem validIn_exists (hs : rowShape U d) (h : lowerSource d L U V) :
    ∃ r : ValidIn d L U, sourceOf U r.val=V := by
  rcases h.2.2 with he|hm
  · subst V
    exact ⟨⟨none,h,fun h => (h rfl).elim⟩,rfl⟩
  obtain ⟨r,hr,h₁⟩ := moreRows_height hm hs
  have he : sourceOf U (some (⟨r,hr⟩:Fin d))=V := decRow_more h₁
  refine ⟨⟨some ⟨r,hr⟩,?_,?_⟩,he⟩
  · rw [he];exact h
  · rw [he];exact fun _ => moreRows_ne hm

theorem validOut_exists (h : upperTarget d L U V) :
    ∃ r : ValidOut d L U, incRow L r.val.val=V := by
  obtain ⟨r,hr,h₁⟩ := moreRows_height h.2.2 h.1
  have he : incRow L r=V := funext (fun n => (h₁ n).symm)
  exact ⟨⟨⟨r,hr⟩,show upperTarget d L U (incRow L r) by rw [he];exact h⟩,he⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Extract
section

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
    Function.Injective (midPath μ hc) :=
  fun _ _ h => validIn_unique (congrArg BranchMid.lower h)

theorem midPath_mem (hc : RowChain X d) (p : BranchMid μ d) :
    p∈Set.range (midPath μ hc) ↔ p.path=X := by
  constructor
  · rintro ⟨i,rfl⟩
    rfl
  · intro he
    have hs := p.source
    rw [he] at hs
    obtain ⟨i,hi⟩ := validIn_exists (chain_shape hc d) hs
    exact ⟨i,mid_ext hi he.symm⟩

theorem pathOutput_exists (μ : Shape k) (hc : RowChain X d) (i : ValidOut d (lengths μ) (X d)) :
    ∃ r : LetterResults μ (d+1), lengths r.1.val=incRow (lengths μ) i.val.val ∧
      cutRows (gtRows r.2) d=X := by
  obtain ⟨hs,ht,he⟩ := i.property
  obtain ⟨u,hu⟩ := rows_cover hs he
  obtain ⟨G,hG⟩ := cut_surjective hc (show rowStrip (X d) (lengths u.val) by rw [hu];exact ht)
  exact ⟨⟨u,G⟩,hu,hG⟩

def outPath (μ : Shape k) (hc : RowChain X d) (i : ValidOut d (lengths μ) (X d)) :=
  Classical.choose (pathOutput_exists μ hc i)

theorem outPath_row (μ : Shape k) (hc : RowChain X d) (i : ValidOut d (lengths μ) (X d)) :
    lengths (outPath μ hc i).1.val=incRow (lengths μ) i.val.val :=
  (Classical.choose_spec (pathOutput_exists μ hc i)).1

theorem outPath_cut (μ : Shape k) (hc : RowChain X d) (i : ValidOut d (lengths μ) (X d)) :
    cutRows (gtRows (outPath μ hc i).2) d=X :=
  (Classical.choose_spec (pathOutput_exists μ hc i)).2

theorem outPath_injective (μ : Shape k) (hc : RowChain X d) :
    Function.Injective (outPath μ hc) := by
  intro i j h
  apply validOut_unique
  rw [← outPath_row μ hc,← outPath_row μ hc,h]

theorem outPath_mem (hc : RowChain X d) (r : LetterResults μ (d+1)) :
    r∈Set.range (outPath μ hc) ↔ cutRows (gtRows r.2) d=X := by
  constructor
  · rintro ⟨i,rfl⟩
    exact outPath_cut μ hc _
  · intro he
    have hs : upperTarget d (lengths μ) (X d) (lengths r.1.val) := by
      have hv := chain_shape (gtRows_chain r.2) (d+1)
      rw [gtRows_full _ le_rfl] at hv
      exact ⟨hv,by rw [← he,cut_top];exact cut_horizontal r.2,cover_rows r.1.property⟩
    obtain ⟨i,hi⟩ := validOut_exists hs
    refine ⟨i,result_injective ?_⟩
    have h₁ := extend_cut (gtRows_chain (outPath μ hc i).2)
    have h₂ := extend_cut (gtRows_chain r.2)
    rw [outPath_cut,gtRows_full _ le_rfl,outPath_row,hi] at h₁
    rw [he,gtRows_full _ le_rfl] at h₂
    exact h₁.symm.trans h₂

theorem branchAfter_path (μ : Shape k) (hc : RowChain X d)
    (i : ValidOut d (lengths μ) (X d)) (j : ValidIn d (lengths μ) (X d)) :
    branchAfter (outPath μ hc i) (midPath μ hc j) = reduceBlock d (lengths μ) (X d) i j := by
  rw [branchAfter,outPath_cut,outPath_row,midPath,if_pos rfl]
  rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Block Unitary
section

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
      if i=j then 1 else 0 := by
  have ho := congrFun (congrFun (after_orthogonal μ d).1 (midPath μ hc i)) (midPath μ hc j)
  rw [Matrix.mul_apply,Matrix.one_apply] at ho
  simp only [afterMatrix,Matrix.transpose_apply,Matrix.of_apply,(midPath_injective μ hc).eq_iff] at ho
  refine Eq.trans ?_ ho
  apply Fintype.sum_of_injective _ (outPath_injective μ hc)
  · intro r hn
    by_contra he
    exact hn ((outPath_mem hc r).mpr (branchAfter_support (left_ne_zero_of_mul he)))
  · intro r
    rw [branchAfter_path,branchAfter_path]

theorem reduceBlock_rows (μ : Shape k) (hc : RowChain X d)
    (i j : ValidOut d (lengths μ) (X d)) :
    ∑ r, reduceBlock d (lengths μ) (X d) i r * reduceBlock d (lengths μ) (X d) j r =
      if i=j then 1 else 0 := by
  have ho := congrFun (congrFun (after_orthogonal μ d).2 (outPath μ hc i)) (outPath μ hc j)
  rw [Matrix.mul_apply,Matrix.one_apply] at ho
  simp only [afterMatrix,Matrix.transpose_apply,Matrix.of_apply,(outPath_injective μ hc).eq_iff] at ho
  refine Eq.trans ?_ ho
  apply Fintype.sum_of_injective _ (midPath_injective μ hc)
  · intro p hn
    by_contra he
    exact hn ((midPath_mem hc p).mpr ((branchAfter_support (left_ne_zero_of_mul he)).symm.trans
      (outPath_cut μ hc i)))
  · intro p
    rw [branchAfter_path,branchAfter_path]

theorem reduceBlock_orthogonal (hb : rowShape L (d+1)) (hc : rowShape U d) :
    (reduceBlock d L U).transpose * reduceBlock d L U=1 ∧
      reduceBlock d L U * (reduceBlock d L U).transpose=1 := by
  obtain ⟨k,μ,rfl⟩ := rowShape_realize hb
  obtain ⟨X,hX,rfl⟩ := canonical_chain hc
  constructor
  · ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact reduceBlock_columns μ hX i j
  · ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact reduceBlock_rows μ hX i j

theorem reduceBlock_card (hb : rowShape L (d+1)) (hc : rowShape U d) :
    Fintype.card (ValidIn d L U) = Fintype.card (ValidOut d L U) ∧
      Fintype.card (ValidOut d L U) ≤ d+1 := by
  obtain ⟨h₁,h₂⟩ := reduceBlock_orthogonal hb hc
  have ht := Matrix.trace_mul_comm (reduceBlock d L U).transpose (reduceBlock d L U)
  rw [h₁,h₂,Matrix.trace_one,Matrix.trace_one] at ht
  exact ⟨by exact_mod_cast ht, (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Digits
section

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

theorem normSlot_pos (z : ℤ) : 0 < normSlot z := by unfold normSlot;omega

theorem slot_abs (z : ℤ) : (normSlot z : ℝ) = |safeGap z| := by
  by_cases h : z=0
  · subst z
    simp [normSlot,safeGap]
  have hz : (z:ℝ)≠0 := by exact_mod_cast h
  rw [safeGap,if_neg hz,normSlot,max_eq_right (by omega)]
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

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
    digitRatio (fun b r => F b r * G b r) m = digitRatio F m * digitRatio G m := by
  simp only [digitRatio,Nat.cast_mul,Finset.prod_mul_distrib,div_mul_div_comm]

theorem digitRatio_inv (F : Bool → ℕ → ℕ) (m : ℕ) :
    digitRatio (fun b r => F (!b) r) m = (digitRatio F m)⁻¹ := by
  simp [digitRatio,inv_div]

theorem digitRatio_zero (F : Bool → ℕ → ℕ) (m : ℕ) :
    digitRatio F m = ((F true 0:ℝ)/F false 0) *
      ∏ r ∈ Finset.range m, (F true (r+1):ℝ) / F false (r+1) := by
  rw [digitRatio,Finset.prod_range_succ',Finset.prod_range_succ',Finset.prod_div_distrib,
    div_mul_div_comm,mul_comm ((F true 0):ℝ),mul_comm ((F false 0):ℝ)]

theorem chargeDigit_exact (L : ℕ → ℕ) (w : ℤ) (m : ℕ) :
    digitRatio (chargeDigit L w) m = |rowPlancherel L w m| := by
  rw [digitRatio_zero,rowPlancherel,abs_mul,Finset.abs_prod]
  simp only [chargeDigit,slot_abs,Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_one,
    Bool.false_eq_true,if_false,if_true,Nat.cast_one,rowDelta,abs_div,abs_inv,one_div]

theorem leaveDigit_exact (C B : ℕ → ℕ) (w : ℤ) (m : ℕ) :
    digitRatio (leaveDigit C B w) m = |rowLeave C B w m| := by
  rw [digitRatio_zero,rowLeave,Finset.abs_prod]
  simp only [leaveDigit,slot_abs,Int.cast_sub,Int.cast_natCast,Bool.false_eq_true,
    if_false,if_true,Nat.cast_one,abs_div,div_one,one_mul]

theorem arriveDigit_exact (C B : ℕ → ℕ) (w : ℤ) (m : ℕ) :
    digitRatio (arriveDigit C B w) m = |rowArrive C B w m| := by
  rw [digitRatio_zero,rowArrive,Finset.abs_prod]
  simp only [arriveDigit,slot_abs,Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_one,
    Bool.false_eq_true,if_false,if_true,Nat.cast_one,abs_div,div_one,one_mul]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Radicand
section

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

theorem contentZ_exact (L U : ℕ → ℕ) : (contentZ L U:ℝ) = newContent L U := by
  simp [contentZ,newContent]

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
    digitRatio (gapDigit w) m = ((w:ℝ)^2)⁻¹ := by
  have he : (w.natAbs:ℝ) = |(w:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [digitRatio_zero]
  simp [gapDigit,he,sq_abs]

theorem radical_absent (A B C : ℕ → ℕ) (v u : ℤ) (m : ℕ) :
    radicalValue .absent A B C v u m = 0 := by
  rw [radicalValue,digitRatio_zero]
  simp [entryDigit]

theorem radical_retained (A B C : ℕ → ℕ) (v u : ℤ) (m : ℕ) :
    radicalValue .retained A B C v u m = 1 := by
  simp [radicalValue,digitRatio,entryDigit,entrySign]

theorem radical_seed (A B C : ℕ → ℕ) (v u : ℤ) (m : ℕ) :
    radicalValue .seed A B C v u m = seedRows C B u m := by
  rw [radicalValue,seedRows,abs_mul,
    show entrySign .seed v u=1 by simp [entrySign],one_mul]
  congr 1
  exact (digitRatio_mul (chargeDigit B u) (arriveDigit C B u) _).trans
    (by rw [chargeDigit_exact,arriveDigit_exact])

theorem replace_signed (v u : ℤ) :
    entrySign .replaced v u * Real.sqrt (((u:ℝ)-v)^2)⁻¹ = ((u:ℝ)-v)⁻¹ := by
  rw [Real.sqrt_inv,Real.sqrt_sq_eq_abs,entrySign]
  rcases lt_or_ge u v with h|h
  · have he : (u:ℝ)-v<0 := sub_neg.mpr (by exact_mod_cast h)
    rw [if_pos ⟨rfl,h⟩,abs_of_neg he,inv_neg]
    ring
  · have he : 0≤(u:ℝ)-v := sub_nonneg.mpr (by exact_mod_cast h)
    rw [if_neg (fun hn => h.not_gt hn.2),one_mul,abs_of_nonneg he]

theorem radical_replaced (A B C : ℕ → ℕ) (v u : ℤ) (m : ℕ) :
    radicalValue .replaced A B C v u m = exchangeRows A C B v u m := by
  have he : entryDigit .replaced A B C v u = fun b r =>
      chargeDigit B u b r * chargeDigit A v (!b) r *
      leaveDigit C B v b r * arriveDigit C B u b r * gapDigit (u-v) b r := rfl
  rw [radicalValue,he,digitRatio_mul,digitRatio_mul,digitRatio_mul,digitRatio_mul,
    digitRatio_inv,chargeDigit_exact,chargeDigit_exact,leaveDigit_exact,arriveDigit_exact,
    gapDigit_ratio,Int.cast_sub,exchangeRows,abs_mul,abs_mul,abs_div,div_eq_mul_inv,
    Real.sqrt_mul' _ (by positivity),mul_left_comm,replace_signed,div_eq_mul_inv]

theorem radical_reduced (A B C D : ℕ → ℕ) (d : ℕ) :
    radicalValue (indexCase A B C D) A B C (contentZ A C) (contentZ B D) (d+1) =
      reducedScalar d B C D A := by
  unfold indexCase reducedScalar
  split_ifs
  · rw [radical_seed,contentZ_exact]
  · rw [radical_retained]
  · rw [radical_replaced,contentZ_exact,contentZ_exact]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Threshold
section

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
    radicalTest N D q t ↔ t < ⌈(q:ℝ)*Real.sqrt ((N:ℝ)/D)⌉₊ := by
  rw [Nat.lt_ceil,radicalTest]
  by_cases hD : D=0
  · simp [hD]
  have h₁ : (0:ℝ)<q := by exact_mod_cast hq
  have h₂ : (0:ℝ)<D := by exact_mod_cast Nat.pos_of_ne_zero hD
  rw [and_iff_right hD,← div_lt_iff₀' h₁,Real.lt_sqrt (by positivity),div_pow,
    div_lt_div_iff₀ (by positivity) h₂,mul_comm (N:ℝ)]
  norm_cast

def radicalAverage (N D q : ℕ) : ℝ :=
  (∑ t ∈ Finset.range q, if radicalTest N D q t then (1:ℝ) else 0) / q

theorem radicalAverage_error (N D : ℕ) {q : ℕ} (hq : 0<q)
    (h : Real.sqrt ((N:ℝ)/D) ≤ 1) :
    |radicalAverage N D q - Real.sqrt ((N:ℝ)/D)| ≤ (q:ℝ)⁻¹ := by
  let x := Real.sqrt ((N:ℝ)/D)
  have hx : 0≤x := Real.sqrt_nonneg _
  have h₁ : (0:ℝ)<q := by exact_mod_cast hq
  have ht : ⌈(q:ℝ)*x⌉₊ ≤ q := Nat.ceil_le.mpr ((mul_le_mul_of_nonneg_left h h₁.le).trans_eq
    (mul_one _))
  have he : (∑ t ∈ Finset.range q, if radicalTest N D q t then (1:ℝ) else 0) =
      (⌈(q:ℝ)*x⌉₊:ℝ) := by
    have hu : (Finset.range q).filter (radicalTest N D q) = Finset.range ⌈(q:ℝ)*x⌉₊ := by
      ext t
      rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range,radicalTest_iff N D t hq]
      exact and_iff_right_of_imp (fun h => h.trans_le ht)
    rw [← Finset.sum_filter,hu,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  rw [radicalAverage,he]
  change |(⌈(q:ℝ)*x⌉₊:ℝ) / q - x| ≤ _
  have hl : x ≤ (⌈(q:ℝ)*x⌉₊:ℝ)/q := (le_div_iff₀ h₁).mpr
    (by rw [mul_comm];exact Nat.le_ceil _)
  rw [abs_of_nonneg (sub_nonneg.mpr hl),sub_le_iff_le_add,div_le_iff₀ h₁,add_mul,
    inv_mul_cancel₀ h₁.ne',add_comm,mul_comm x]
  exact (Nat.ceil_lt_add_one (mul_nonneg h₁.le hx)).le

theorem reduced_bound (hb : rowShape L (d+1)) (hc : rowShape U d)
    (i : ValidOut d L U) (j : ValidIn d L U) :
    |reduceBlock d L U i j| ≤ 1 := by
  have he := congrFun (congrFun (reduceBlock_orthogonal hb hc).1 j) j
  rw [Matrix.mul_apply,Matrix.one_apply,if_pos rfl] at he
  simp only [Matrix.transpose_apply,← sq] at he
  have hm := Finset.single_le_sum (f:=fun i => (reduceBlock d L U i j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [he] at hm
  nlinarith [sq_abs (reduceBlock d L U i j),abs_nonneg (reduceBlock d L U i j)]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Kernel Data
section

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
      Real.sqrt ((rowInteger L U i j true:ℝ)/rowInteger L U i j false) := by
  have he : ((rowInteger L U i j true:ℝ)/rowInteger L U i j false) =
      digitRatio (rowRadical L U i j) (d+1) := by
    rw [digitRatio,rowInteger,rowInteger,Nat.cast_prod,Nat.cast_prod]
  rw [he,rowPolarity,rowRadical,← radicalValue,coefficientCase,paddedBlock]
  split
  next => rw [radical_reduced];rfl
  next => rw [radical_absent]

theorem polarity_abs (L U : ℕ → ℕ) (i : Fin (d+1)) (j : Option (Fin d)) :
    |rowPolarity L U i j| = 1 := by
  unfold rowPolarity entrySign
  split <;> norm_num

def signedThreshold (L U : ℕ → ℕ) (i : Fin (d+1)) (j : Option (Fin d)) (q t : ℕ) :=
  if radicalTest (rowInteger L U i j true) (rowInteger L U i j false) q t
  then rowPolarity L U i j else 0

theorem threshold_error (hb : rowShape L (d+1)) (hc : rowShape U d)
    (i : Fin (d+1)) (j : Option (Fin d)) {q : ℕ} (hq : 0<q) :
    |(∑ t ∈ Finset.range q, signedThreshold L U i j q t) / q - paddedBlock L U i j| ≤
      (q:ℝ)⁻¹ := by
  have h₁ : |paddedBlock L U i j| ≤ 1 := by
    rw [paddedBlock]
    split
    · exact reduced_bound hb hc _ _
    · norm_num
  rw [padded_exact,abs_mul,polarity_abs,one_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at h₁
  have he : (∑ t ∈ Finset.range q, signedThreshold L U i j q t) / q =
      rowPolarity L U i j * radicalAverage (rowInteger L U i j true) (rowInteger L U i j false) q := by
    rw [radicalAverage,← mul_div_assoc,Finset.mul_sum]
    simp only [signedThreshold,mul_ite,mul_one,mul_zero]
  rw [he,padded_exact,← mul_sub,abs_mul,polarity_abs,one_mul]
  exact radicalAverage_error _ _ hq h₁

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Word
section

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
    Live n (wordOpFee op w) (wordOpRows op n z w X Y) := by
  cases op with
  | plus => exact sum_safe hx hy
  | diff => exact diff_safe hz hx hy
  | times => exact mul_safe (by omega) hx hy
  | less => exact slt_safe hw hx hy

theorem wordOp_before (op : WordOp) (w : ℕ) (hz : z+2≤n) :
    Accepts (n+wordOpFee op w) w (wordOpPort op n z w) := by
  cases op with
  | plus => exact sum_before n w
  | diff => exact diff_before n w
  | times => exact mul_before n w
  | less => exact zeroHigh_safe (by omega) (fun _ _ => slt_before _ _) _

theorem wordOp_run (op : WordOp) (hw : 0<w) (hz : FixedPair v z)
    (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (wordOpFee op w) (wordOpRows op n z w X Y) v) :
    Stores v (wordOpPort op n z w) (wordOpEval op x y) := by
  cases op with
  | plus => exact sum_run hx hy h
  | diff => exact diff_run hz hx hy h
  | times => exact mul_run hz hx hy h
  | less =>
    have hh := slt_run hw hx hy h
    intro j hj
    rw [wordOpPort,zeroHigh,wordOpEval]
    cases j <;> split_ifs <;> simp_all [hz.1]

theorem wordOp_fee (op : WordOp) (w : ℕ) : wordOpFee op w ≤ 24*(w+1)^2 := by
  cases op <;> simp only [wordOpFee,mulFee,mulStep,diffFee,sltFee,sumFee] <;> nlinarith

theorem wordOpFee_fast (op : WordOp) (he : Fast e) : Fast (fun q => wordOpFee op (e q)) := by
  cases op with
  | plus => exact sumFee_fast he
  | diff => exact diffFee_fast he
  | times => exact mulFee_fast he
  | less => exact sltFee_fast he

theorem wordOpRows_fast (op : WordOp) (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => wordOpRows op (l q) (f q) (e q) (S q) (T q)) := by
  cases op with
  | plus => exact sumRows_fast hl hs ht
  | diff => exact diffRows_fast hl hf he hs ht
  | times => exact mulRows_fast hl hf he hs ht
  | less => exact sltRows_fast hl he hs ht

theorem wordOpPort_fast (op : WordOp) (hl : Fast l) (hf : Fast f) (he : Fast e) :
    TableBits (fun q => wordOpPort op (l q) (f q) (e q)) := by
  cases op with
  | plus => exact sumWord_fast hl
  | diff => exact diffWord_fast hl he
  | times => exact mulWord_fast hl he
  | less =>
    exact zeroHigh_fast (S:=fun q _ => sltAddr (l q) (e q)) hf
      (fast_const 1) (fun {_} _ => sltAddr_fast hl he)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Expr
section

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
    Accepts (n+exprFee w p) w (exprPort z w E n p) := by
  cases p with
  | var j => exact he j
  | num a => exact (fixedWord_safe _ _ _).weaken hz
  | app op p q =>
    rw [exprFee,exprPort,← Nat.add_assoc,← Nat.add_assoc]
    exact wordOp_before op _ (by omega)

theorem expr_safe (p : WordExpr α) (hw : 0<w) (hz : z+2≤n) (he : ∀ j, Accepts n w (E j)) :
    Live n (exprFee w p) (exprRows z w E n p) := by
  induction p generalizing n with
  | var | num => intro i hi;exact (Nat.not_lt_zero i hi).elim
  | app op p q hp hq =>
    have ht (j : α) := (he j).weaken (Nat.le_add_right n (exprFee w p))
    rw [exprFee,exprRows]
    exact concat_safe (hp hz he) (concat_safe (hq (by omega) ht)
      (wordOp_safe op hw (by omega) ((expr_before p hz he).weaken (Nat.le_add_right _ _))
        (expr_before q (by omega) ht)))

theorem expr_run (p : WordExpr α) (hw : 0<w) (hz : FixedPair v z)
    (he : ∀ j, Stores v (E j) (V j)) (h : Runs n (exprFee w p) (exprRows z w E n p) v) :
    Stores v (exprPort z w E n p) (exprEval V p) := by
  induction p generalizing n with
  | var j => exact he j
  | num a => exact const_stores hz a w
  | app op p q hp hq =>
    rw [exprFee,exprRows] at h
    obtain ⟨h₁,h₂⟩ := concat_run h
    obtain ⟨h₃,h₄⟩ := concat_run h₂
    exact wordOp_run op hw hz (hp h₁) (hq h₃) h₄

theorem expr_bound (p : WordExpr α) (w : ℕ) : exprFee w p ≤ exprCap p*(w+1)^2 := by
  induction p with
  | var | num => simp [exprFee,exprCap]
  | app op p q hp hq =>
    rw [exprFee,exprCap,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add hp (Nat.add_le_add hq (wordOp_fee op w))

theorem exprFee_fast (p : WordExpr α) (he : Fast e) : Fast (fun q => exprFee (e q) p) := by
  induction p with
  | var | num => exact fast_const 0
  | app op p q hp hq => exact nplus hp (nplus hq (wordOpFee_fast op he))

theorem exprPort_fast (p : WordExpr α) (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hj : ∀ j, TableBits (fun q => J q j)) :
    TableBits (fun q => exprPort (f q) (e q) (J q) (l q) p) := by
  cases p with
  | var i => exact hj i
  | num a => exact fixedWord_fast hf (fast_const a)
  | app op p q =>
    exact wordOpPort_fast op (nplus (nplus hl (exprFee_fast p he)) (exprFee_fast q he)) hf he

theorem exprRows_fast (p : WordExpr α) (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hj : ∀ j, TableBits (fun q => J q j)) :
    TableRows (fun q => exprRows (f q) (e q) (J q) (l q) p) := by
  induction p generalizing l with
  | var | num => exact fun {_} _ => fast_const _
  | app op p q hp hq =>
    have h₁ := nplus hl (exprFee_fast p he)
    have h₂ := nplus h₁ (exprFee_fast q he)
    intro i hi
    simp only [exprRows]
    refine concat_fast (exprFee_fast p he) (hp hl) ?_ hi
    intro j ht
    exact concat_fast (exprFee_fast q he) (hq h₁) (wordOpRows_fast op h₂ hf he
      (exprPort_fast p hl hf he hj) (exprPort_fast q h₁ hf he hj)) ht

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Expr Value
section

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

theorem eNat (V : α → BitVec w) (n : ℕ) : ExprVal V (.num n) n :=
  (BitVec.ofInt_natCast w n).symm
theorem eZero (V : α → BitVec w) : ExprVal V 0 0 := eNat V 0
theorem eOne (V : α → BitVec w) : ExprVal V 1 1 := eNat V 1

theorem eAdd (hp : ExprVal V p u') (hq : ExprVal V q v') : ExprVal V (p+q) (u'+v') := by
  change exprEval V p + exprEval V q = _
  rw [hp,hq,BitVec.ofInt_add]

theorem eSub (hp : ExprVal V p u') (hq : ExprVal V q v') : ExprVal V (p-q) (u'-v') := by
  change exprEval V p - exprEval V q = _
  rw [hp,hq,sub_eq_add_neg u',BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.sub_eq_add_neg]

theorem eMul (hp : ExprVal V p u') (hq : ExprVal V q v') : ExprVal V (p*q) (u'*v') := by
  change exprEval V p * exprEval V q = _
  rw [hp,hq,BitVec.ofInt_mul]

theorem eChoose (hf : ExprFlag V o h') (hp : ExprVal V p u') (hq : ExprVal V q v') :
    ExprVal V (ePick o p q) (if h' then u' else v') := by
  have hh := eAdd hq (eMul (eSub hp hq) hf)
  unfold ePick
  convert hh using 1
  split <;> ring

theorem eSmall (hw : 0<w) (h : SmallInt w u') :
    (BitVec.ofInt w u').toInt=u' := by
  have ht : |u'| < (2:ℤ)^(w-1) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (show u'.natAbs<2^(w-1) from h)
  exact BitVec.toInt_ofInt_eq_self hw (abs_lt.mp ht).1.le (abs_lt.mp ht).2

theorem eLt (hw : 0<w) (hp : ExprVal V p u') (hq : ExprVal V q v')
    (hu : SmallInt w u') (hv : SmallInt w v') : ExprFlag V (eLess p q) (u'<v') := by
  unfold ExprFlag ExprVal
  rw [eLess,exprEval,wordOpEval,hp,hq,eSmall hw hu,eSmall hw hv]
  split
  · exact eOne V
  · exact eZero V

theorem small_zero (w : ℕ) : SmallInt w 0 := by simp [SmallInt]

theorem small_one (hw : 1<w) : SmallInt w 1 := by
  exact one_lt_pow₀ (show 1< (2:ℕ) by decide) (by omega)

theorem eAbs_val (hw : 0<w) (hp : ExprVal V p u') (hu : SmallInt w u') :
    ExprVal V (eAbs p) u'.natAbs := by
  rw [Int.natCast_natAbs]
  have hh := eChoose (eLt hw hp (eZero V) hu (small_zero w)) (eSub (eZero V) hp) hp
  unfold eAbs
  convert hh using 1
  split
  next h => rw [abs_of_neg h,zero_sub]
  next h => rw [abs_of_nonneg (le_of_not_gt h)]

theorem eNorm_val (hw : 1<w) (hp : ExprVal V p u') (hu : SmallInt w u') :
    ExprVal V (eNorm p) (normSlot u') := by
  have hw' : 0<w := by omega
  have ha := eAbs_val hw' hp hu
  have hs : SmallInt w u'.natAbs := by simpa only [SmallInt,Int.natAbs_natCast] using hu
  have hh := eChoose (eLt hw' ha (eOne V) hs (small_one hw)) (eOne V) ha
  unfold eNorm normSlot
  convert hh using 1
  split <;> omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Arg
section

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
    ExprVal (digitInputs w o A B C v u r) (dPort j) (digitNum o A B C v u r j) := rfl

theorem digitFirst (w : ℕ) (o : EntryCase) (A B C : ℕ → ℕ) (v u : ℤ) (r : ℕ) :
    ExprFlag (digitInputs w o A B C v u r) (dPort .first) (r=0) := rfl

theorem upperExpr_val (h : DigitBounds K A B C v' u') (hr : r≤K) (hw : 1<w)
    (hb : 4*K+2 < 2^(w-1)) (o : EntryCase) (b : Bool) :
    ExprVal (digitInputs w o A B C v' u' r) (upperExpr b) (chargeDigit B u' b r) := by
  have he := digitPort w o A B C v' u' r
  have ht := eAdd (he .outgoing) (he .next)
  have hu := h.hi
  have h₁ := h.b r
  have h₂ := h.b (r-1)
  cases b with
  | false =>
    have hh := eNorm_val hw (eSub ht (he .above)) (by simp only [SmallInt,digitNum];omega)
    rw [upperExpr,if_neg (by decide)]
    convert hh using 1
    cases r <;> simp [digitNum,chargeDigit] <;> ring_nf
  | true =>
    have hh := eChoose (digitFirst w o A B C v' u' r) (eOne _)
      (eNorm_val hw (eSub ht (he .upper)) (by simp only [SmallInt,digitNum];omega))
    rw [upperExpr,if_pos rfl]
    convert hh using 1
    cases r <;> simp [digitNum,chargeDigit] <;> ring_nf

theorem lowerExpr_val (h : DigitBounds K A B C v' u') (hr : r≤K) (hw : 1<w)
    (hb : 4*K+2 < 2^(w-1)) (o : EntryCase) (b : Bool) :
    ExprVal (digitInputs w o A B C v' u' r) (lowerExpr b) (chargeDigit A v' (!b) r) := by
  have he := digitPort w o A B C v' u' r
  have ht := eAdd (he .incoming) (he .next)
  have hu := h.lo
  have h₁ := h.a r
  have h₂ := h.a (r-1)
  cases b with
  | true =>
    have hh := eNorm_val hw (eSub ht (he .below)) (by simp only [SmallInt,digitNum];omega)
    rw [lowerExpr,if_pos rfl]
    convert hh using 1
    cases r <;> simp [digitNum,chargeDigit] <;> ring_nf
  | false =>
    have hh := eChoose (digitFirst w o A B C v' u' r) (eOne _)
      (eNorm_val hw (eSub ht (he .lower)) (by simp only [SmallInt,digitNum];omega))
    rw [lowerExpr,if_neg (by decide)]
    convert hh using 1
    cases r <;> simp [digitNum,chargeDigit] <;> ring_nf

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Term
section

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
    ExprVal (digitInputs w o A B C v' u' r) (leaveExpr b) (leaveDigit C B v' b r) := by
  have he := digitPort w o A B C v' u' r
  have hu := h.lo
  have h₁ := h.b (r-1)
  have h₂ := h.c (r-1)
  have ht : ExprVal (digitInputs w o A B C v' u' r) (if b then dPort .upper else dPort .left)
      (if b then (B (r-1):ℤ) else C (r-1)) := by split <;> rfl
  have hh := eChoose (digitFirst w o A B C v' u' r) (eOne _)
    (eNorm_val hw (eSub (eSub ht (he .previous)) (he .incoming))
      (by simp only [SmallInt,digitNum];split <;> omega))
  unfold leaveExpr
  convert hh using 1
  cases r <;> simp [digitNum,leaveDigit]

theorem arriveExpr_val (h : DigitBounds K A B C v' u') (hr : r≤K) (hw : 1<w)
    (hb : 4*K+2 < 2^(w-1)) (o : EntryCase) (b : Bool) :
    ExprVal (digitInputs w o A B C v' u' r) (arriveExpr b) (arriveDigit C B u' b r) := by
  have he := digitPort w o A B C v' u' r
  have hu := h.hi
  have h₁ := h.b (r-1)
  have h₂ := h.c (r-1)
  have ht : ExprVal (digitInputs w o A B C v' u' r) (if b then dPort .left else dPort .upper)
      (if b then (C (r-1):ℤ) else B (r-1)) := by split <;> rfl
  have hh := eChoose (digitFirst w o A B C v' u' r) (eOne _)
    (eNorm_val hw (eSub (eAdd (he .outgoing) (he .next)) ht)
      (by simp only [SmallInt,digitNum];split <;> omega))
  unfold arriveExpr
  convert hh using 1
  cases r <;> simp [digitNum,arriveDigit,← add_assoc]

theorem gapExpr_val (w : ℕ) (o : EntryCase) (A B C : ℕ → ℕ) (v u : ℤ) (r : ℕ) (b : Bool) :
    ExprVal (digitInputs w o A B C v u r) (gapExpr b) (gapDigit (u-v) b r) := by
  have he := digitPort w o A B C v u r
  have ht := eSub (he .outgoing) (he .incoming)
  cases b with
  | true => simpa [gapExpr,gapDigit] using eOne (digitInputs w o A B C v u r)
  | false =>
    have hh := eChoose (digitFirst w o A B C v u r) (eMul ht ht) (eOne _)
    rw [gapExpr,if_neg (by decide)]
    convert hh using 1
    by_cases h : r=0 <;> simp [h,gapDigit,digitNum,sq_abs,sq]

theorem digitExpr_val (h : DigitBounds K A B C v' u') (hr : r≤K) (hw : 1<w)
    (hb : 4*K+2 < 2^(w-1)) (o : EntryCase) (b : Bool) :
    ExprVal (digitInputs w o A B C v' u' r) (digitExpr b) (entryDigit o A B C v' u' b r) := by
  have ht := upperExpr_val h hr hw hb o b
  have hl := lowerExpr_val h hr hw hb o b
  have hd := leaveExpr_val h hr hw hb o b
  have ha := arriveExpr_val h hr hw hb o b
  have hg := gapExpr_val w o A B C v' u' r b
  have hs : ExprFlag (digitInputs w o A B C v' u' r) (dPort .start) (o=.seed) := rfl
  have hc : ExprFlag (digitInputs w o A B C v' u' r) (dPort .change) (o=.replaced) := rfl
  have he := eChoose hs (eMul ht ha) (eChoose hc (eMul (eMul (eMul (eMul ht hl) hd) ha) hg)
    (digitPort w o A B C v' u' r .skip))
  unfold digitExpr
  convert he using 1
  cases o <;> simp [entryDigit,digitNum]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Short
section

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

theorem short_before (n w t : ℕ) : Accepts (n+shortFee w t) w (mulPart n w t) :=
  mulPart_before _ _ _

theorem short_safe (hz : z<n) (ht : t≤w) (hx : Accepts n w X) (hy : Accepts n t Y) :
    Live n (shortFee w t) (shortRows n z w t X Y) := by
  have hh : shortFee w t ≤ mulFee w := Nat.mul_le_mul_left _ (Nat.succ_le_succ ht)
  exact fun i hi => mul_safe hz hx (zeroHigh_safe hz hy w) _ (hi.trans_le hh)

theorem mulPart_short (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (shortFee w t) (mulRows n z w X Y) v) (i : ℕ) (hi : i ≤ t) :
    Stores v (mulPart n w i) (x.mulRec y i) := by
  induction i with
  | zero =>
    obtain ⟨hf,hg⟩ := concat_run (tile_run h 0 (Nat.zero_lt_succ t))
    have hm := move_stores hf (shifted_stores hz hx 0) (zero_stores hz w)
    have he := zeroHigh_stores hz hy (t+1) 0 (Nat.zero_lt_succ t)
    rw [he,BitVec.getLsbD_setWidth,decide_eq_true (Nat.zero_lt_succ t),Bool.true_and,
      BitVec.shiftLeft_zero,← BitVec.mulRec_zero_eq] at hm
    rw [mulPrior,if_pos rfl] at hg
    simpa only [zero_add,mulPart,mulBase] using sum_run (zero_stores hz w) hm hg
  | succ i ih =>
    obtain ⟨hf,hg⟩ := concat_run (tile_run h (i+1) (Nat.succ_le_succ hi))
    have hm := move_stores hf (shifted_stores hz hx (i+1)) (zero_stores hz w)
    have he := zeroHigh_stores hz hy (t+1) (i+1) (Nat.succ_le_succ hi)
    rw [he,BitVec.getLsbD_setWidth,decide_eq_true (show i+1 < t+1 by omega),Bool.true_and] at hm
    rw [mulPrior,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one] at hg
    rw [BitVec.mulRec_succ_eq]
    exact sum_run (ih (by omega)) hm hg

theorem short_run {a : BitVec t} (hz : FixedPair v z) (ht : t≤w) (hx : Stores v X x)
    (hy : Stores v Y a) (h : Runs n (shortFee w t) (shortRows n z w t X Y) v) :
    Stores v (mulPart n w t) (x * a.setWidth w) := by
  have he (r : ℕ) (hr : t≤r) :
      x.mulRec (a.setWidth w) r=x.mulRec (a.setWidth w) t := by
    induction r,hr using Nat.le_induction with
    | base => rfl
    | succ r hr ih =>
      rw [BitVec.mulRec_succ_eq,ih,BitVec.getLsbD_setWidth,
        BitVec.getLsbD_of_ge _ _ (by omega),Bool.and_false,if_neg (by decide),add_zero]
  rw [BitVec.mul_eq_mulRec,he _ ht]
  exact mulPart_short hz hx (zeroHigh_stores hz hy w) h _ le_rfl

theorem shortFee_fast (he : Fast e) (hf : Fast f) :
    Fast (fun q => shortFee (e q) (f q)) :=
  nprod (mulStep_fast he) (nplus hf (fast_const 1))

theorem shortRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => shortRows (l q) (f q) (e q) (g q) (S q) (T q)) :=
  mulRows_fast hl hf he hs (zeroHigh_fast hf hg ht)

theorem short_cost (w t : ℕ) : shortFee w t ≤ 13*(w+1)*(t+1) :=
  Nat.mul_le_mul_right _ (by unfold mulStep sumFee;omega)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Series
section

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
    seriesBase n w t p (j+1) = seriesBase n w t p j + exprFee t p + shortFee w t := by
  simp only [seriesBase,Nat.mul_succ,seriesUnit,Nat.add_assoc]

theorem series_before (hz : z+2≤n) (w t : ℕ) (p : WordExpr α) (m : ℕ) :
    Accepts (seriesBase n w t p m) w (seriesPort n z w t p m) := by
  cases m with
  | zero =>
    rw [seriesPort,if_pos rfl,seriesBase,Nat.mul_zero,Nat.add_zero]
    exact (fixedWord_safe _ _ _).weaken hz
  | succ m =>
    rw [seriesPort,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one,series_next]
    exact short_before _ _ _

theorem series_safe (p : WordExpr α) (hz : z+2≤n) (ht : 0<t) (hw : t≤w)
    (he : ∀ j<m, ∀ i, Accepts n t (D j i)) :
    Live n (seriesUnit w t p*m) (seriesRows n z w t p D) := by
  apply tile_safe
  intro j hj
  have hl : n ≤ seriesBase n w t p j := Nat.le_add_right _ _
  have he' (i : α) := (he j hj i).weaken hl
  apply concat_safe (expr_safe p ht (hz.trans hl) he')
  exact short_safe (by omega) hw ((series_before hz w t p j).weaken (Nat.le_add_right _ _))
    (expr_before p (hz.trans hl) he')

theorem series_run (p : WordExpr α) (hz : FixedPair v z) (ht : 0<t) (hw : t≤w)
    (he : ∀ j<m, ∀ i, Stores v (D j i) (H j i))
    (hv : ∀ j<m, exprEval (H j) p=BitVec.ofNat t (F j)) (hf : ∀ j<m, F j<2^t)
    (hr : Runs n (seriesUnit w t p*m) (seriesRows n z w t p D) v) :
    Stores v (seriesPort n z w t p m) (BitVec.ofNat w (∏ j ∈ Finset.range m,F j)) := by
  suffices hh : ∀ i≤m, Stores v (seriesPort n z w t p i)
      (BitVec.ofNat w (∏ j ∈ Finset.range i,F j)) from hh m le_rfl
  intro i hi
  induction i with
  | zero =>
    rw [seriesPort,if_pos rfl,Finset.range_zero,Finset.prod_empty]
    exact const_stores hz 1 w
  | succ i ih =>
    obtain ⟨hp,hq⟩ := concat_run (tile_run hr i hi)
    have hh := expr_run p ht hz (he i hi) hp
    have hu : (BitVec.ofNat t (F i)).setWidth w=BitVec.ofNat w (F i) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth_of_le hw,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (hf i hi),Nat.mod_eq_of_lt ((hf i hi).trans_le
          (Nat.pow_le_pow_right (by decide) hw))]
    rw [hv i hi] at hh
    have hg := short_run hz hw (ih (by omega)) hh hq
    rw [hu,← BitVec.ofNat_mul,← Finset.prod_range_succ] at hg
    rw [seriesPort,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
    exact hg

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Series TM
section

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
    Fast (fun q => seriesUnit (e q) (g q) p) :=
  nplus (exprFee_fast p hg) (shortFee_fast he hg)

theorem seriesBase_fast (p : WordExpr α) (hl : Fast l) (he : Fast e) (hg : Fast g) (hi : Fast i) :
    Fast (fun q => seriesBase (l q) (e q) (g q) p (i q)) :=
  nplus hl (nprod (seriesUnit_fast p he hg) hi)

theorem seriesPart_fast (p : WordExpr α) (hl : Fast l) (he : Fast e) (hg : Fast g) (hi : Fast i) :
    TableBits (fun q => seriesPart (l q) (e q) (g q) p (i q)) :=
  mulPart_fast (nplus (seriesBase_fast p hl he hg hi) (exprFee_fast p hg)) he hg

theorem seriesPort_fast (p : WordExpr α) (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hg : Fast g) (hi : Fast i) :
    TableBits (fun q => seriesPort (l q) (f q) (e q) (g q) p (i q)) := by
  intro j hj
  simp only [seriesPort,ite_apply]
  exact fast_if_eq (z:=0) hi (fixedWord_fast hf (fast_const 1) hj)
    (seriesPart_fast p hl he hg (nat_sub.comp (hi.pair (fast_const 1))) hj)

theorem seriesRows_fast (p : WordExpr α) (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hd : ∀ {i}, Fast i → ∀ a, TableBits (fun q => D q (i q) a)) :
    TableRows (fun q => seriesRows (l q) (f q) (e q) (g q) p (D q)) := by
  intro j hj
  apply tile_fast (seriesUnit_fast p he hg) hj
  intro i k hi hk
  have h₁ := seriesBase_fast p hl he hg hi
  have h₂ := exprFee_fast p hg
  exact concat_fast h₂ (exprRows_fast p h₁ hf hg (hd hi))
    (shortRows_fast (nplus h₁ h₂) hf he hg (seriesPort_fast p hl hf he hg hi)
      (exprPort_fast p h₁ hf hg (hd hi))) hk

theorem series_cost (p : WordExpr α) (hw : t≤w) (m : ℕ) :
    seriesUnit w t p*m ≤ (exprCap p+13)*(w+1)*(t+1)*m := by
  apply Nat.mul_le_mul_right
  rw [seriesUnit,Nat.add_mul,Nat.add_mul]
  apply Nat.add_le_add _ (short_cost w t)
  exact (expr_bound p t).trans (by rw [sq,← Nat.mul_assoc];gcongr)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Digit Bounds
section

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

theorem normSlot_bound {g : ℤ} (hg : g.natAbs≤4*K+2) : normSlot g ≤ 4*K+2 := by
  unfold normSlot
  omega

theorem chargeDigit_le (ha : ∀ r, A r≤K) (hu : u'.natAbs≤K)
    (hr : r≤K) (b : Bool) : chargeDigit A u' b r ≤ 4*K+2 := by
  cases r with
  | zero =>
    rw [chargeDigit]
    split
    · omega
    · exact normSlot_bound (by have := ha 0;omega)
  | succ r =>
    rw [chargeDigit]
    exact normSlot_bound (by have := ha (if b then r else r+1);omega)

theorem leaveDigit_le (h : DigitBounds K A B C v' u') (hr : r≤K) (b : Bool) :
    leaveDigit C B v' b r ≤ 4*K+2 := by
  cases r with
  | zero => rw [leaveDigit];omega
  | succ r =>
    rw [leaveDigit]
    have := h.lo
    have := h.b r
    have := h.c r
    apply normSlot_bound
    split <;> omega

theorem arriveDigit_le (h : DigitBounds K A B C v' u') (hr : r≤K) (b : Bool) :
    arriveDigit C B u' b r ≤ 4*K+2 := by
  cases r with
  | zero => rw [arriveDigit];omega
  | succ r =>
    rw [arriveDigit]
    have := h.hi
    have := h.b r
    have := h.c r
    apply normSlot_bound
    split <;> omega

theorem gapDigit_le (h : DigitBounds K A B C v' u') (r : ℕ) (b : Bool) :
    gapDigit (u'-v') b r ≤ (4*K+2)^2 := by
  rw [gapDigit]
  split
  · have := h.lo
    have := h.hi
    exact Nat.pow_le_pow_left (by omega) _
  · exact one_le_pow₀ (by omega)

theorem entryDigit_le (h : DigitBounds K A B C v' u') (hr : r≤K) (o : EntryCase) (b : Bool) :
    entryDigit o A B C v' u' b r ≤ (4*K+2)^6 := by
  have h₁ := chargeDigit_le h.b h.hi hr b
  have h₂ := chargeDigit_le h.a h.lo hr (!b)
  have h₃ := leaveDigit_le h hr b
  have h₄ := arriveDigit_le h hr b
  have h₅ := gapDigit_le h r b
  cases o <;> rw [entryDigit]
  · exact Nat.zero_le _
  · exact one_le_pow₀ (by omega)
  · exact (Nat.mul_le_mul h₁ h₄).trans (by rw [← sq];exact Nat.pow_le_pow_right (by omega) (by decide))
  · exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃) h₄) h₅).trans_eq
      (by ring)

theorem input_bounds (h : DigitBounds K A B C v' u') (hr : r≤K) (o : EntryCase)
    (i : DigitArg) : (digitNum o A B C v' u' r i).natAbs ≤ 4*K+2 := by
  have ha := h.a r
  have hb := h.b r
  have hc := h.c (r-1)
  have hf := h.a (r-1)
  have hg := h.b (r-1)
  have hv := h.lo
  have hu := h.hi
  cases i <;> simp only [digitNum] <;> (try split_ifs) <;> omega

theorem width_digits {b : ℕ} (hb : 4*K+2 < 2^b) :
    1<6*b ∧ 4*K+2<2^(6*b-1) ∧ (4*K+2)^6 < 2^(6*b) := by
  have hp : 0<b := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hb
    omega
  refine ⟨by omega,hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  rw [Nat.mul_comm 6 b,pow_mul]
  exact Nat.pow_lt_pow_left hb (by decide)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Judge
section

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
    SmallInt (judgeWidth m t p) ((T:ℤ)*T*N) := by
  have ht : T*T*N ≤ 2^(t*m+2*p) := by
    rw [pow_add,Nat.mul_comm 2 p,pow_mul 2 p 2,sq,Nat.mul_comm (2^(t*m))]
    exact Nat.mul_le_mul (Nat.mul_le_mul hT hT) hN
  unfold SmallInt judgeWidth
  rw [Nat.add_sub_cancel,← Nat.cast_mul,← Nat.cast_mul,Int.natAbs_natCast]
  exact ht.trans_lt (Nat.pow_lt_pow_of_lt (by decide) (by omega))

theorem testExpr_value {D T p : ℕ} (hN : N≤2^(t*m)) (hD : D≤2^(t*m)) (hT : T≤2^p) :
    ExprFlag (testInputs (judgeWidth m t p) N D T (2^p)) testExpr (radicalTest N D (2^p) T) := by
  let w := judgeWidth m t p
  let V := testInputs w N D T (2^p)
  have hn : ExprVal V (.var .numer) N := (BitVec.ofInt_natCast _ _).symm
  have hd : ExprVal V (.var .denom) D := (BitVec.ofInt_natCast _ _).symm
  have ht : ExprVal V (.var .threshold) T := (BitVec.ofInt_natCast _ _).symm
  have hq : ExprVal V (.var .size) ((2^p:ℕ):ℤ) := (BitVec.ofInt_natCast _ _).symm
  have hw : 0<w := by unfold w judgeWidth;omega
  have hd' : SmallInt w D := by simpa using judge_small hD (show 1≤2^p from
    one_le_pow₀ (by decide))
  have h₁ := eLt hw (eZero _) hd (small_zero _) hd'
  have h₂ := eLt hw (eMul (eMul ht ht) hd) (eMul (eMul hq hq) hn)
    (judge_small hD hT) (judge_small hN (le_refl _))
  have he := eMul h₁ h₂
  unfold ExprFlag testExpr
  convert he using 1
  have hu : (0:ℤ)<D ↔ D≠0 := by omega
  have hv : (T:ℤ)*T*D < (↑(2^p:ℕ):ℤ)*↑(2^p:ℕ)*N ↔ T^2*D < (2^p)^2*N := by
    simp only [sq]
    norm_cast
  simp only [hu,hv,radicalTest]
  by_cases h₃ : D≠0 <;> by_cases h₄ : T^2*D < (2^p)^2*N <;> simp [h₃,h₄]

theorem flagAt {α : Type} {V : α → BitVec w} {p : WordExpr α} {h : Prop} [Decidable h]
    (hw : 0<w) (hp : ExprFlag V p h) (hs : Stores v X (exprEval V p)) :
    v (X 0)=decide h := by
  rw [hs 0 hw,hp]
  split <;> simp_all

theorem product_width {F : ℕ → ℕ} (hf : ∀ r<m, F r<2^t) :
    ∏ r ∈ Finset.range m, F r ≤ 2^(t*m) := by
  have he := Finset.prod_le_prod' (s:=Finset.range m) (f:=F) (g:=fun _ => 2^t)
    (fun i hi => (hf i (Finset.mem_range.mp hi)).le)
  simpa [pow_mul] using he

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Test
section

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
    Accepts n w (testPorts z p X Y T a) := by
  cases a with
  | numer => exact hx
  | denom => exact hy
  | threshold => exact zeroHigh_safe (by omega) ht _
  | size => exact power_safe hz _ _

theorem testPorts_store {T : ℕ → ℕ} {D₀ : ℕ} (hz : FixedPair v z)
    (hx : Stores v X (BitVec.ofNat w N)) (hy : Stores v Y (BitVec.ofNat w D₀))
    (ht : Stores v T (BitVec.ofNat p T₀)) (hT : T₀ < 2^p) (hp : p≤w) (a : TestArg) :
    Stores v (testPorts z p X Y T a) (testInputs w N D₀ T₀ (2^p) a) := by
  cases a with
  | numer => exact hx
  | denom => exact hy
  | threshold =>
    have hh := zeroHigh_stores hz ht w
    have he : (BitVec.ofNat p T₀).setWidth w = BitVec.ofNat w T₀ := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth_of_le hp,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hT,Nat.mod_eq_of_lt (hT.trans_le (Nat.pow_le_pow_right (by decide) hp))]
    rw [he] at hh
    exact hh
  | size => exact power_stores hz _ _

def squareRows (n z w p : ℕ) (X Y T : ℕ → ℕ) :=
  exprRows z w (testPorts z p X Y T) n testExpr
def squareAddr (n z w p : ℕ) (X Y T : ℕ → ℕ) :=
  exprPort z w (testPorts z p X Y T) n testExpr 0

theorem square_safe {T : ℕ → ℕ} (hz : z+2≤n) (hw : 0<w) (hx : Accepts n w X) (hy : Accepts n w Y)
    (ht : Accepts n p T) :
    Live n (exprFee w testExpr) (squareRows n z w p X Y T) :=
  expr_safe _ hw hz (testPorts_safe hz hx hy ht)

theorem square_before {T : ℕ → ℕ} (hz : z+2≤n) (hw : 0<w) (hx : Accepts n w X) (hy : Accepts n w Y)
    (ht : Accepts n p T) :
    squareAddr n z w p X Y T < n+exprFee w testExpr :=
  expr_before testExpr hz (testPorts_safe hz hx hy ht) _ hw

theorem square_run {T : ℕ → ℕ} {D₀ : ℕ} (hz : FixedPair v z)
    (hx : Stores v X (BitVec.ofNat (judgeWidth m t p) N))
    (hy : Stores v Y (BitVec.ofNat (judgeWidth m t p) D₀))
    (ht : Stores v T (BitVec.ofNat p T₀)) (hT : T₀ < 2^p)
    (hN : N≤2^(t*m)) (hD : D₀≤2^(t*m))
    (hr : Runs n (exprFee (judgeWidth m t p) testExpr) (squareRows n z (judgeWidth m t p) p X Y T) v) :
    v (squareAddr n z (judgeWidth m t p) p X Y T) = decide (radicalTest N D₀ (2^p) T₀) := by
  have hw : 0<judgeWidth m t p := by unfold judgeWidth;omega
  have hp : p≤judgeWidth m t p := by unfold judgeWidth;omega
  exact flagAt hw (testExpr_value hN hD hT.le)
    (expr_run testExpr hw hz (testPorts_store hz hx hy ht hT hp) hr)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Compare
section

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
    Live n (judgeFee m t p) (judgeRows n z m t p D T) := by
  let w := judgeWidth m t p
  let l := n+judgePart w t m true
  let j := l+judgePart w t m false
  have hw : t≤w := (Nat.le_mul_of_pos_right t hm).trans (by unfold w judgeWidth;omega)
  have hl : n≤l := Nat.le_add_right _ _
  have hj : l≤j := Nat.le_add_right _ _
  apply concat_safe (series_safe (digitExpr true) hz ht hw he)
  apply concat_safe (series_safe (digitExpr false) (hz.trans hl) ht hw
    (fun j h i => (he j h i).weaken hl))
  exact square_safe (hz.trans (hl.trans hj)) (ht.trans_le hw)
    ((series_before hz w t (digitExpr true) m).weaken hj)
    (series_before (hz.trans hl) w t (digitExpr false) m)
    (hT.weaken (hl.trans hj))

theorem judge_before {T : ℕ → ℕ} (hz : z+2≤n) (hm : 0<m) (ht : 0<t)
    (hT : Accepts n p T) : judgeAddr n z m t p T < n+judgeFee m t p := by
  let w := judgeWidth m t p
  let l := n+judgePart w t m true
  let j := l+judgePart w t m false
  have hw : t≤w := (Nat.le_mul_of_pos_right t hm).trans (by unfold w judgeWidth;omega)
  have hl : n≤l := Nat.le_add_right _ _
  have hj : l≤j := Nat.le_add_right _ _
  simp only [judgeFee,← Nat.add_assoc]
  exact square_before (hz.trans (hl.trans hj)) (ht.trans_le hw)
    ((series_before hz w t (digitExpr true) m).weaken hj)
    (series_before (hz.trans hl) w t (digitExpr false) m)
    (hT.weaken (hl.trans hj))

def blockProduct (o : EntryCase) (A B C : ℕ → ℕ) (v u : ℤ) (b : Bool) (m : ℕ) :=
  ∏ j ∈ Finset.range m, entryDigit o A B C v u b j

theorem judge_run {T : ℕ → ℕ} (hz : FixedPair v z) (hm : 0<m) (hk : m≤K+1)
    (hb : 4*K+2 < 2^b) (h : DigitBounds K A B C v' u')
    (he : ∀ j<m, ∀ i, Stores v (D j i) (digitInputs (6*b) o A B C v' u' j i))
    (ht : Stores v T (BitVec.ofNat p T₀)) (hT : T₀ < 2^p)
    (hr : Runs n (judgeFee m (6*b) p) (judgeRows n z m (6*b) p D T) v) :
    v (judgeAddr n z m (6*b) p T) = decide (radicalTest (blockProduct o A B C v' u' true m)
      (blockProduct o A B C v' u' false m) (2^p) T₀) := by
  obtain ⟨h₀,h₁,h₂⟩ := width_digits hb
  have hh : 6*b ≤ judgeWidth m (6*b) p := (Nat.le_mul_of_pos_right _ hm).trans
    (by unfold judgeWidth;omega)
  have h₃ (b' : Bool) (j : ℕ) (hj : j<m) : entryDigit o A B C v' u' b' j < 2^(6*b) :=
    (entryDigit_le h (by omega) _ _).trans_lt h₂
  have h₄ (b' : Bool) (j : ℕ) (hj : j<m) :
      exprEval (digitInputs (6*b) o A B C v' u' j) (digitExpr b') =
        BitVec.ofNat (6*b) (entryDigit o A B C v' u' b' j) :=
    (digitExpr_val h (by omega) h₀ h₁ o b').trans (BitVec.ofInt_natCast _ _)
  obtain ⟨ha,hc⟩ := concat_run hr
  obtain ⟨hd,hg⟩ := concat_run hc
  exact square_run hz
    (series_run _ hz (by omega) hh he (h₄ true) (h₃ true) ha)
    (series_run _ hz (by omega) hh he (h₄ false) (h₃ false) hd) ht hT
    (product_width (h₃ true)) (product_width (h₃ false)) hg

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Compare TM
section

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
    Fast (fun q => judgeWidth (e q) (g q) (h q)) :=
  nplus (nplus (nplus (nprod hg he) (nprod (fast_const 2) hh)) (fast_const 1)) (fast_const 1)

theorem judgePart_fast (b : Bool) (he : Fast e) (hg : Fast g) (hh : Fast h) :
    Fast (fun q => judgePart (e q) (g q) (h q) b) :=
  nprod (seriesUnit_fast (digitExpr b) he hg) hh

theorem judgeFee_fast (he : Fast e) (hg : Fast g) (hh : Fast h) :
    Fast (fun q => judgeFee (e q) (g q) (h q)) := by
  have hw := judgeWidth_fast he hg hh
  exact nplus (judgePart_fast true hw hg he)
    (nplus (judgePart_fast false hw hg he) (exprFee_fast testExpr hw))

theorem testPorts_fast (hf : Fast f) (hh : Fast h) (hs : TableBits S) (ht : TableBits T)
    (hu : TableBits U) (i : TestArg) :
    TableBits (fun q => testPorts (f q) (h q) (S q) (T q) (U q) i) := by
  cases i with
  | numer => exact hs
  | denom => exact ht
  | threshold => exact zeroHigh_fast hf hh hu
  | size => exact powerWord_fast hf hh

theorem judgeRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) (hh : Fast h)
    (hd : ∀ {i}, Fast i → ∀ a, TableBits (fun q => H q (i q) a)) (hu : TableBits U) :
    TableRows (fun q => judgeRows (l q) (f q) (e q) (g q) (h q) (H q) (U q)) := by
  have hw := judgeWidth_fast he hg hh
  have hn := judgePart_fast true hw hg he
  have hm := judgePart_fast false hw hg he
  have ha := nplus hl hn
  have hb := nplus ha hm
  have hs {r} (hr : Fast r) := seriesPort_fast (digitExpr true) hl hf hw hg he hr
  have ht {r} (hr : Fast r) := seriesPort_fast (digitExpr false) ha hf hw hg he hr
  intro i hi
  refine concat_fast hn (seriesRows_fast (digitExpr true) hl hf hw hg hd) ?_ hi
  intro j hj
  exact concat_fast hm (seriesRows_fast (digitExpr false) ha hf hw hg hd)
    (exprRows_fast testExpr hb hf hw (testPorts_fast hf hh hs ht hu)) hj

theorem squareAddr_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hh : Fast h)
    (hs : TableBits S) (ht : TableBits T) (hu : TableBits U) :
    Fast (fun q => squareAddr (l q) (f q) (e q) (h q) (S q) (T q) (U q)) :=
  exprPort_fast testExpr hl hf he (testPorts_fast hf hh hs ht hu) (fast_const 0)

theorem judgeAddr_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g) (hh : Fast h)
    (hu : TableBits U) :
    Fast (fun q => judgeAddr (l q) (f q) (e q) (g q) (h q) (U q)) := by
  have hw := judgeWidth_fast he hg hh
  have ha := nplus hl (judgePart_fast true hw hg he)
  have hb := nplus ha (judgePart_fast false hw hg he)
  have hs {r} (hr : Fast r) := seriesPort_fast (digitExpr true) hl hf hw hg he hr
  have ht {r} (hr : Fast r) := seriesPort_fast (digitExpr false) ha hf hw hg he hr
  unfold judgeAddr
  exact squareAddr_fast hb hf hw hh hs ht hu

def judgeConst :=
  (exprCap (digitExpr true)+13) + ((exprCap (digitExpr false)+13) + exprCap testExpr)

theorem series_bound_wide {α : Type} (q : WordExpr α) (ht : t≤w)
    (hm : (t+1)*m ≤ 2*(w+1)) :
    seriesUnit w t q*m ≤ (exprCap q+13)*(2*(w+1))^2 := by
  apply (series_cost q ht m).trans
  rw [Nat.mul_assoc _ (t+1),Nat.mul_assoc,sq]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hm)

theorem triple_cost {a b c l m n t : ℕ} (h₁ : a≤l*t) (h₂ : b≤m*t) (h₃ : c≤n*t) :
    a+(b+c) ≤ (l+(m+n))*t := by
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add h₁ (Nat.add_le_add h₂ h₃)

theorem judge_cost (hm : 0<m) (ht : 0<t) (p : ℕ) :
    judgeFee m t p ≤ judgeConst*(2*(judgeWidth m t p+1))^2 := by
  let w := judgeWidth m t p
  have h₁ : t*m≤w := by unfold w judgeWidth; omega
  have h₂ : t≤w := (Nat.le_mul_of_pos_right _ hm).trans h₁
  have h₃ : m≤w := (Nat.le_mul_of_pos_left _ ht).trans h₁
  have h₄ : (t+1)*m ≤ 2*(w+1) := by rw [Nat.add_mul,one_mul];omega
  have hv : exprFee w testExpr ≤ exprCap testExpr*(2*(w+1))^2 :=
    (expr_bound testExpr w).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  unfold judgeConst judgeFee judgePart
  exact triple_cost (series_bound_wide (digitExpr true) h₂ h₄)
    (series_bound_wide (digitExpr false) h₂ h₄) hv

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Slots
section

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
    cutRow d C (packedChoice L) = sourceOf C L := by
  funext r
  cases L with
  | none => simp [cutRow,packedChoice,sourceOf]
  | some j => simp [cutRow,packedChoice,sourceOf,decRow,j.isLt]

theorem cutRow_le (d : ℕ) (C : ℕ → ℕ) (J : ℕ) : cutRow d C J ≤ C :=
  fun _ => Nat.sub_le _ _

theorem cutRow_diff (C : ℕ → ℕ) (j : Fin d) :
    sourceOf C (some j) ≠ C ↔ 1≤C j.val := by
  rw [sourceOf]
  constructor
  · intro h
    by_contra! hn
    apply h
    funext r
    rw [decRow]
    split
    next he => rw [he];omega
    next => simp
  · intro h he
    have ht := congrFun he j.val
    rw [decRow,if_pos rfl] at ht
    omega

theorem slotsPass_iff (hb : rowShape B (d+1)) (hc : rowShape C d)
    (i : Fin (d+1)) (j : Option (Fin d)) :
    slotsPass d B C i.val (packedChoice j) ↔ targetValid B C i ∧ sourceValid B C j := by
  have he := cutRow_choice C j
  have ht : ∀ r, d+1≤r → incRow B i.val r=0 := by
    intro r hr
    rw [incRow,hb.2 r hr,if_neg (show r≠i.val by omega),add_zero]
  have hv : ∀ r, d≤r → sourceOf C j r=0 := by
    intro r hr
    rw [← he]
    exact Nat.eq_zero_of_le_zero ((cutRow_le d C _ r).trans_eq (hc.2 r hr))
  constructor
  · rintro ⟨hi,hj,hh⟩
    have ha : rowStrip (sourceOf C j) B := by
      intro r
      rcases le_or_gt r d with h|h
      · rw [← he]
        exact (hh r h).1
      · rw [hv _ h.le,hb.2 (r+1) (by omega)]
        exact ⟨le_rfl,Nat.zero_le _⟩
    have hu : rowStrip C (incRow B i.val) := by
      intro r
      rcases le_or_gt r d with h|h
      · exact (hh r h).2.1
      · rw [hc.2 _ h.le,ht (r+1) (by omega)]
        exact ⟨le_rfl,Nat.zero_le _⟩
    refine ⟨⟨⟨strip_antitone hu,ht⟩,hu,⟨i.val,fun _ => rfl⟩⟩,?_⟩
    have hp : j≠none → sourceOf C j≠C := by
      cases j with
      | none => exact fun h => (h rfl).elim
      | some j =>
        intro _
        exact (cutRow_diff C j).mpr ((hh j.val j.isLt.le).2.2 ⟨j.isLt,rfl⟩)
    refine ⟨⟨⟨strip_lower_antitone ha,hv⟩,ha,?_⟩,hp⟩
    cases j with
    | none => exact .inl rfl
    | some j =>
      right
      refine ⟨j.val,?_⟩
      have hp' := (cutRow_diff C j).mp (hp (by simp))
      intro r
      rw [sourceOf,decRow]
      split
      next h => rw [h];omega
      next => simp
  · rintro ⟨ht',hs⟩
    have hj : packedChoice j≤d := by
      cases j with
      | none => exact le_rfl
      | some j => exact j.isLt.le
    refine ⟨Nat.le_of_lt_succ i.isLt,hj,?_⟩
    intro r _
    rw [slotLocal,he]
    refine ⟨hs.1.2.1 r,ht'.2.1 r,?_⟩
    rintro ⟨h,rfl⟩
    cases j with
    | none => exact (lt_irrefl d h).elim
    | some j => exact (cutRow_diff C j).mp (hs.2 (by simp))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Slot Data
section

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
    (slotContent d B i).natAbs≤K := by
  unfold slotContent
  have := h i
  split <;> omega

theorem slotBounds (hb : ∀ r, B r≤K) (hc : ∀ r, C r≤K) (hd : d≤K) (i j : ℕ) :
    DigitBounds K (cutRow d C j) B C (slotContent d (cutRow d C j) j) (slotContent d B i) := by
  have ha (r : ℕ) := (cutRow_le d C j r).trans (hc r)
  exact ⟨ha,hb,hc,slotContent_bound ha hd _,slotContent_bound hb hd _⟩

theorem slotMode_eq (hb : rowShape B (d+1)) (hc : rowShape C d)
    (i : Fin (d+1)) (j : Option (Fin d)) :
    slotMode d B C i.val (packedChoice j) = coefficientCase B C i j := by
  unfold slotMode slotType coefficientCase
  have he := slotsPass_iff hb hc i j
  by_cases h : targetValid B C i ∧ sourceValid B C j
  · rw [if_pos h,if_pos (he.mpr h),indexCase]
    cases j with
    | none => simp [packedChoice,sourceOf]
    | some j =>
      have hn := h.2.2 (by simp)
      rw [cutRow_choice,packedChoice,if_neg j.isLt.ne,if_neg hn]
      have hi : moreAt B (incRow B i.val) i.val := fun _ => rfl
      have hj := valid_moreAt h.2
      have ht : (i.val=j.val ∧ slotContent d (sourceOf C (some j)) j.val=slotContent d B i.val) ↔
          newSite (sourceOf C (some j)) C = newSite B (incRow B i.val) := by
        rw [slotContent,if_pos j.isLt.le,slotContent,if_pos (Nat.le_of_lt_succ i.isLt),
          newSite,newSite,newRow_eq hi,newRow_eq hj,Prod.mk.injEq]
        omega
      simp only [ht]
  · rw [if_neg h,if_neg (he.not.mpr h)]

theorem slotValue_absent (d : ℕ) (B C : ℕ → ℕ) (i j q t : ℕ) (hn : ¬slotsPass d B C i j) :
    slotValue d B C i j q t=0 := by
  have he : slotMode d B C i j=.absent := by rw [slotMode,slotType,if_neg hn]
  simp only [slotValue,he,blockProduct,entryDigit,radicalTest]
  simp

theorem slotValue_exact (hb : rowShape B (d+1)) (hc : rowShape C d)
    (i : Fin (d+1)) (j : Option (Fin d)) (q t : ℕ) :
    slotValue d B C i.val (packedChoice j) q t = signedThreshold B C i j q t := by
  have hi : moreAt B (incRow B i.val) i.val := fun _ => rfl
  have hu : slotContent d B i.val = contentZ B (incRow B i.val) := by
    rw [slotContent,if_pos (Nat.le_of_lt_succ i.isLt),contentZ,newSite,newRow_eq hi]
  have he (b : Bool) (r : ℕ) :
      entryDigit (coefficientCase B C i j) (sourceOf C j) B C
          (slotContent d (sourceOf C j) (packedChoice j)) (contentZ B (incRow B i.val)) b r =
        rowRadical B C i j b r ∧
      entrySign (coefficientCase B C i j) (slotContent d (sourceOf C j) (packedChoice j))
          (contentZ B (incRow B i.val))=rowPolarity B C i j := by
    unfold rowRadical rowPolarity coefficientCase
    split
    next h =>
      cases j with
      | none => simp [indexCase,sourceOf,entryDigit,entrySign]
      | some j =>
        have hv : slotContent d (sourceOf C (some j)) (packedChoice (some j))=
            contentZ (sourceOf C (some j)) C := by
          rw [slotContent,packedChoice,if_pos j.isLt.le,contentZ,newSite,newRow_eq (valid_moreAt h.2)]
        rw [hv]
        exact ⟨rfl,rfl⟩
    next => simp [entryDigit,entrySign]
  simp only [slotValue,cutRow_choice,hu,slotMode_eq hb hc,blockProduct,signedThreshold,rowInteger,
    (he true 0).2,show ∀ b r, entryDigit (coefficientCase B C i j) (sourceOf C j) B C
        (slotContent d (sourceOf C j) (packedChoice j)) (contentZ B (incRow B i.val)) b r =
        rowRadical B C i j b r from fun b r => (he b r).1]
  congr 1

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Sum
section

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
    eBase n w p (i+1) = eBase n w p i + exprFee w p + sumFee w := by
  simp only [eBase,Nat.mul_succ,eUnit,Nat.add_assoc]

theorem ePort_before (hz : z+2≤n) (w : ℕ) (p : WordExpr α) (m : ℕ) :
    Accepts (n+eUnit w p*m) w (ePort n z w p m) := by
  change Accepts (eBase n w p m) _ _
  cases m with
  | zero =>
    rw [ePort,if_pos rfl,eBase,Nat.mul_zero,Nat.add_zero]
    exact fun _ _ => show z<n by omega
  | succ m =>
    rw [ePort,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one,eNext]
    exact sum_before _ _

theorem eItem_before (p : WordExpr α) (hz : z+2≤n) (he : ∀ j<m, ∀ i, Accepts n w (E j i))
    (hr : r<m) : Accepts (n+eUnit w p*m) w (eItem n z w p E r) := by
  have hl : n≤eBase n w p r := Nat.le_add_right _ _
  refine (expr_before p (hz.trans hl) (fun i => (he r hr i).weaken hl)).weaken ?_
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) n)
  change eBase n w p r + exprFee w p ≤ eBase n w p (r+1)
  rw [eNext]
  exact Nat.le_add_right _ _

theorem eRows_safe (p : WordExpr α) (hz : z+2≤n) (hw : 0<w)
    (he : ∀ j<m, ∀ i, Accepts n w (E j i)) : Live n (eUnit w p*m) (eRows n z w p E) := by
  apply tile_safe
  intro j hj
  have hl : n≤eBase n w p j := Nat.le_add_right _ _
  have he' (i : α) := (he j hj i).weaken hl
  apply concat_safe (expr_safe p hw (hz.trans hl) he')
  exact sum_safe ((ePort_before hz w p j).weaken (Nat.le_add_right _ _))
    (expr_before p (hz.trans hl) he')

theorem eRows_run (p : WordExpr α) (hz : FixedPair v z) (hw : 0<w)
    (he : ∀ j<m, ∀ i, Stores v (E j i) (H j i))
    (hv : ∀ j<m, ExprVal (H j) p (Z j))
    (hr : Runs n (eUnit w p*m) (eRows n z w p E) v) :
    (∀ j<m, Stores v (eItem n z w p E j) (BitVec.ofInt w (Z j))) ∧
    Stores v (ePort n z w p m) (BitVec.ofInt w (∑ j ∈ Finset.range m,Z j)) := by
  have h₁ (j : ℕ) (hj : j<m) : Stores v (eItem n z w p E j) (BitVec.ofInt w (Z j)) := by
    rw [← hv j hj]
    exact expr_run p hw hz (he j hj) (concat_run (tile_run hr j hj)).1
  refine ⟨h₁,?_⟩
  suffices hh : ∀ i≤m, Stores v (ePort n z w p i)
      (BitVec.ofInt w (∑ j ∈ Finset.range i,Z j)) from hh m le_rfl
  intro i hi
  induction i with
  | zero =>
    rw [ePort,if_pos rfl,Finset.range_zero,Finset.sum_empty]
    exact zero_stores hz w
  | succ i ih =>
    rw [ePort,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one,Finset.sum_range_succ,BitVec.ofInt_add]
    exact sum_run (ih (by omega)) (h₁ i hi) (concat_run (tile_run hr i hi)).2

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Sum TM
section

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

theorem eUnit_fast (p : WordExpr α) (he : Fast e) : Fast (fun q => eUnit (e q) p) :=
  nplus (exprFee_fast p he) (sumFee_fast he)

theorem eBase_fast (p : WordExpr α) (hl : Fast l) (he : Fast e) (hi : Fast i) :
    Fast (fun q => eBase (l q) (e q) p (i q)) :=
  nplus hl (nprod (eUnit_fast p he) hi)

theorem ePort_fast (p : WordExpr α) (hl : Fast l) (hf : Fast f) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => ePort (l q) (f q) (e q) p (i q)) := by
  intro j hj
  simp only [ePort,ite_apply]
  exact fast_if_eq (z:=0) hi hf
    (sumWord_fast (nplus (eBase_fast p hl he (nat_sub.comp (hi.pair (fast_const 1))))
      (exprFee_fast p he)) hj)

theorem eItem_fast (p : WordExpr α) (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hd : ∀ {i}, Fast i → ∀ a, TableBits (fun q => D q (i q) a)) (hi : Fast i) :
    TableBits (fun q => eItem (l q) (f q) (e q) p (D q) (i q)) :=
  exprPort_fast p (eBase_fast p hl he hi) hf he (hd hi)

theorem eRows_fast (p : WordExpr α) (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hd : ∀ {i}, Fast i → ∀ a, TableBits (fun q => D q (i q) a)) :
    TableRows (fun q => eRows (l q) (f q) (e q) p (D q)) := by
  intro j hj
  apply tile_fast (eUnit_fast p he) hj
  intro i k hi hk
  have h₁ := eBase_fast p hl he hi
  have h₂ := exprFee_fast p he
  exact concat_fast h₂ (exprRows_fast p h₁ hf he (hd hi))
    (sumRows_fast (nplus h₁ h₂) (ePort_fast p hl hf he hi)
      (eItem_fast p hl hf he hd hi)) hk

theorem eUnit_bound (p : WordExpr α) (w : ℕ) : eUnit w p ≤ (exprCap p+10)*(w+1)^2 := by
  rw [eUnit,Nat.add_mul]
  exact Nat.add_le_add (expr_bound _ _) (by unfold sumFee;nlinarith)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Flags
section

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

theorem eNot_val (hp : ExprFlag V p h) : ExprFlag V (eNot p) (¬h) := by
  unfold ExprFlag eNot
  convert eSub (eOne V) hp using 1
  by_cases hh : h <;> simp [hh]

theorem eAnd_val (hp : ExprFlag V p h) (hq : ExprFlag V q h') :
    ExprFlag V (eAnd p q) (h∧h') := by
  unfold ExprFlag eAnd
  convert eMul hp hq using 1
  by_cases hh : h <;> by_cases ht : h' <;> simp [hh,ht]

theorem eLe_val (hw : 0<w) (hp : ExprVal V p u') (hq : ExprVal V q v')
    (hu : SmallInt w u') (hv : SmallInt w v') :
    ExprFlag V (eLe p q) (u'≤v') := by
  have hh := eNot_val (eLt hw hq hp hv hu)
  simpa only [eLe,not_lt] using hh

theorem eEq_val (hw : 0<w) (hp : ExprVal V p u') (hq : ExprVal V q v')
    (hu : SmallInt w u') (hv : SmallInt w v') :
    ExprFlag V (eEq p q) (u'=v') := by
  have hh := eAnd_val (eLe_val hw hp hq hu hv) (eLe_val hw hq hp hv hu)
  simpa only [eEq,le_antisymm_iff] using hh

theorem eNat_lt (hw : 0<w) (hp : ExprVal V p (I:ℤ)) (hq : ExprVal V q (J:ℤ))
    (hu : I<2^(w-1)) (hv : J<2^(w-1)) :
    ExprFlag V (eLess p q) (I<J) := by
  have hh := eLt hw hp hq (by simpa only [SmallInt,Int.natAbs_natCast] using hu)
    (by simpa only [SmallInt,Int.natAbs_natCast] using hv)
  simpa only [Int.ofNat_lt] using hh

theorem eNat_le (hw : 0<w) (hp : ExprVal V p (I:ℤ)) (hq : ExprVal V q (J:ℤ))
    (hu : I<2^(w-1)) (hv : J<2^(w-1)) :
    ExprFlag V (eLe p q) (I≤J) := by
  have hh := eNot_val (eNat_lt hw hq hp hv hu)
  simpa only [eLe,not_lt] using hh

theorem eNat_eq (hw : 0<w) (hp : ExprVal V p (I:ℤ)) (hq : ExprVal V q (J:ℤ))
    (hu : I<2^(w-1)) (hv : J<2^(w-1)) :
    ExprFlag V (eEq p q) (I=J) := by
  have hh := eAnd_val (eNat_le hw hp hq hu hv) (eNat_le hw hq hp hv hu)
  simpa only [eEq,le_antisymm_iff] using hh

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Row Expr
section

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
    ExprVal (spanInputs w d B C I J r) (sArg a) (spanNum d B C I J r a) :=
  (BitVec.ofInt_natCast _ _).symm

theorem mark_live (hf : SpanFit K d B C I J) (hr : r≤K) (hw : 0<w) (hb : K+1<2^(w-1)) :
    ExprFlag (spanInputs w d B C I J r) eMark (J<d ∧ r=J) ∧
    ExprFlag (spanInputs w d B C I J r) eLive (1≤C r) := by
  have hv := spanVal w d B C I J r
  have h₁ := hf.dim
  have h₂ := hf.col
  have h₃ := hf.mid r
  constructor
  · exact eAnd_val (eNat_lt hw (hv .col) (hv .dim) (by (try simp only [spanNum]);omega)
      (by (try simp only [spanNum]);omega)) (eNat_eq hw (hv .index) (hv .col)
        (by (try simp only [spanNum]);omega) (by (try simp only [spanNum]);omega))
  · exact eNat_lt (I:=0) hw (eZero _) (hv .mid) (by omega) (by (try simp only [spanNum]);omega)

theorem cutExpr_value (hf : SpanFit K d B C I J) (hr : r≤K) (hw : 0<w) (hb : K+1<2^(w-1)) :
    ExprVal (spanInputs w d B C I J r) eCut (cutRow d C J r) := by
  obtain ⟨hm,hl⟩ := mark_live hf hr hw hb
  have hh := eSub (spanVal w d B C I J r .mid) (eAnd_val hm hl)
  unfold eCut
  convert hh using 1
  simp only [cutRow,spanNum]
  split_ifs <;> omega

theorem incExpr_value (hf : SpanFit K d B C I J) (hr : r≤K) (hw : 0<w) (hb : K+1<2^(w-1)) :
    ExprVal (spanInputs w d B C I J r) eInc (incRow B I r) ∧
    ExprVal (spanInputs w d B C I J r) eIncNext (incRow B I (r+1)) := by
  have hv := spanVal w d B C I J r
  have hi := hf.row
  have hn : ExprVal (spanInputs w d B C I J r) (sArg .index+1) (↑(r+1:ℕ):ℤ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact eAdd (hv .index) (eOne _)
  constructor
  · have hh := eAdd (hv .top) (eNat_eq hw (hv .index) (hv .row)
      (by (try simp only [spanNum]);omega) (by (try simp only [spanNum]);omega))
    unfold eInc
    convert hh using 1
    simp [incRow,spanNum,apply_ite Nat.cast]
    congr 1
  · have hh := eAdd (hv .next) (eNat_eq hw hn (hv .row)
      (by omega) (by (try simp only [spanNum]);omega))
    unfold eIncNext
    convert hh using 1
    simp [incRow,spanNum,apply_ite Nat.cast]
    congr 1

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Row Values
section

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
    0≤errorCount d B C i j ∧ errorCount d B C i j≤d+1 := by
  constructor
  · exact Finset.sum_nonneg (fun _ _ => by split <;> simp)
  · have hh : errorCount d B C i j ≤ ∑ _ ∈ Finset.range (d+1), (1:ℤ) :=
      Finset.sum_le_sum (fun _ _ => by split <;> simp)
    simpa using hh

theorem errorCount_zero (d : ℕ) (B C : ℕ → ℕ) (i j : ℕ) :
    errorCount d B C i j=0 ↔ ∀ r≤d, slotLocal d B C i j r := by
  rw [errorCount,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by split <;> simp)]
  simp

theorem slotExpr_value (hf : SpanFit K d B C I J) (hr : r≤K) (hw : 0<w)
    (hb : K+1<2^(w-1)) :
    ExprFlag (spanInputs w d B C I J r) eSlot (slotLocal d B C I J r) := by
  have hv := spanVal w d B C I J r
  have ha := cutExpr_value hf hr hw hb
  obtain ⟨hd,hn⟩ := incExpr_value hf hr hw hb
  obtain ⟨hm,hl⟩ := mark_live hf hr hw hb
  have hb₁ : B r<2^(w-1) := (hf.top r).trans_lt (by omega)
  have hb₂ : B (r+1)<2^(w-1) := (hf.top _).trans_lt (by omega)
  have hc₁ : C r<2^(w-1) := (hf.mid r).trans_lt (by omega)
  have ha₁ := (cutRow_le d C J r).trans_lt hc₁
  have hd₁ (t : ℕ) : incRow B I t<2^(w-1) := by
    have := hf.top t
    unfold incRow
    split <;> omega
  have h₁ := eAnd_val (eNat_le hw (hv .next) ha hb₂ ha₁)
    (eNat_le hw ha (hv .top) ha₁ hb₁)
  have h₂ := eAnd_val (eNat_le hw hn (hv .mid) (hd₁ _) hc₁)
    (eNat_le hw (hv .mid) hd hc₁ (hd₁ _))
  have h₃ := eNot_val (eAnd_val hm (eNot_val hl))
  have h₄ := eAnd_val h₁ (eAnd_val h₂ h₃)
  have he : ExprFlag (spanInputs w d B C I J r) eSlot (slotLocal d B C I J r) := by
    unfold ExprFlag at h₄ ⊢
    simp only [eSlot,slotLocal,spanNum,not_and,not_not] at h₄ ⊢
    convert h₄ using 1
    congr 1
  exact he

theorem badExpr_value (hf : SpanFit K d B C I J) (hr : r≤K) (hw : 0<w)
    (hb : K+1<2^(w-1)) :
    ExprVal (spanInputs w d B C I J r) eBad (if slotLocal d B C I J r then 0 else 1) := by
  have h := eNot_val (slotExpr_value hf hr hw hb)
  simpa only [eBad,ExprFlag,ite_not] using h

theorem pickTop_value (hf : SpanFit K d B C I J) (hr : r≤K) (hw : 0<w)
    (hb : K+1<2^(w-1)) :
    ExprVal (spanInputs w d B C I J r) ePickTop (if r=I then (B r:ℤ)-r else 0) := by
  have hv := spanVal w d B C I J r
  have ht := hf.row
  exact eChoose (h':=r=I) (eNat_eq hw (hv .index) (hv .row) (by omega) (by omega))
    (eSub (hv .top) (hv .index)) (eZero _)

theorem pickMid_value (hf : SpanFit K d B C I J) (hr : r≤K) (hw : 0<w)
    (hb : K+1<2^(w-1)) :
    ExprVal (spanInputs w d B C I J r) ePickMid (if r=J then (cutRow d C J r:ℤ)-r else 0) := by
  have hv := spanVal w d B C I J r
  have ht := hf.col
  exact eChoose (h':=r=J) (eNat_eq hw (hv .index) (hv .col) (by omega) (by omega))
    (eSub (cutExpr_value hf hr hw hb) (hv .index)) (eZero _)

theorem picked_content (d : ℕ) (B : ℕ → ℕ) (i : ℕ) :
    (∑ r ∈ Finset.range (d+1), if r=i then (B r:ℤ)-r else 0)=slotContent d B i := by
  rw [Finset.sum_ite_eq',slotContent]
  simp [Finset.mem_range]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Control
section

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
    ExprFlag (modeInputs w d B C I J) fReady (slotsPass d B C I J) := by
  let V := modeInputs w d B C I J
  have h₁ := hf.row
  have h₂ := hf.col
  have h₃ := hf.dim
  have hi : ExprVal V (fArg .row) I := rfl
  have hj : ExprVal V (fArg .col) J := rfl
  have hd : ExprVal V (fArg .dim) d := rfl
  have he : ExprVal V (fArg .errors) (errorCount d B C I J) := rfl
  have hm := count_fit d B C I J
  have hx := eNat_le hw hi hd (by omega) (by omega)
  have hy := eNat_le hw hj hd (by omega) (by omega)
  have hz := eEq_val hw he (eZero _) (by unfold SmallInt;omega) (small_zero _)
  have hh := eAnd_val hx (eAnd_val hy hz)
  unfold ExprFlag at hh ⊢
  simp only [fReady,errorCount_zero,slotsPass] at hh ⊢
  convert hh using 1
  congr 1

theorem modeExpr_value (hf : SpanFit K d B C I J) (hw : 0<w) (hb : K+1<2^(w-1)) :
    ExprVal (modeInputs w d B C I J) modeExpr (controlCode d B C I J) := by
  let V := modeInputs w d B C I J
  have h₁ := hf.row
  have h₂ := hf.col
  have h₃ := hf.dim
  have hi : ExprVal V (fArg .row) I := rfl
  have hj : ExprVal V (fArg .col) J := rfl
  have hd : ExprVal V (fArg .dim) d := rfl
  have hu : ExprVal V (fArg .outgoing) (slotContent d B I) := rfl
  have hv : ExprVal V (fArg .incoming) (slotContent d (cutRow d C J) J) := rfl
  have h₄ := slotBounds hf.top hf.mid (Nat.le_of_succ_le hf.dim) I J
  have hs : SmallInt w (slotContent d B I) := h₄.hi.trans_lt (by omega)
  have ht : SmallInt w (slotContent d (cutRow d C J) J) := h₄.lo.trans_lt (by omega)
  have hr := fReady_value hf hw hb
  have hn := eNat_eq hw hj hd (by omega) (by omega)
  have hk := eAnd_val (eNat_eq hw hi hj (by omega) (by omega)) (eEq_val hw hv hu ht hs)
  have hnew := eAnd_val hr hn
  have hswap := eAnd_val hr (eAnd_val (eNot_val hn) (eNot_val hk))
  have hkeep := eAnd_val hr (eAnd_val (eNot_val hn) hk)
  have hsign := eAnd_val hswap (eLt hw hu hv hs ht)
  have hh := eAdd (eAdd (eAdd hnew (eMul (eNat V 2) hswap)) (eMul (eNat V 4) hkeep))
    (eMul (eNat V 8) hsign)
  convert hh using 1
  · rfl
  unfold controlCode slotMode slotType modeCode
  by_cases h₁ : slotsPass d B C I J
  · simp only [h₁,true_and,if_true]
    by_cases h₂ : J=d
    · simp [h₂]
    · by_cases h₃ : I=J ∧ slotContent d (cutRow d C J) J = slotContent d B I
      · simp [h₂,h₃]
      · simp [h₂,h₃,apply_ite Nat.cast]
  · simp [h₁]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Scan
section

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

theorem modeScan_end (n w d : ℕ) : n+modeScanFee w d = modeScanEnd n w d+exprFee w modeExpr := by
  simp only [modeScanFee,modeScanEnd,modeScanBad,modeScanMid,modeScanTop,Nat.add_assoc]

theorem modeScan_bounds (n w d : ℕ) : n≤modeScanTop n w d ∧ modeScanTop n w d≤modeScanMid n w d ∧
    modeScanMid n w d≤modeScanBad n w d ∧ modeScanBad n w d≤modeScanEnd n w d :=
  ⟨Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.le_add_right _ _⟩

theorem modeScanFields_before (hz : z+2≤n) (he : SpanReady n w d E) (a : ModeArg) :
    Accepts (modeScanEnd n w d) w (modeScanFields n z w d E a) := by
  obtain ⟨ht,hm,hb,hf⟩ := modeScan_bounds n w d
  have hp := ht.trans (hm.trans (hb.trans hf))
  have hh (a : SpanArg) := (he 0 (by omega) a).weaken hp
  cases a with
  | dim => exact hh .dim
  | row => exact hh .row
  | col => exact hh .col
  | errors => exact ePort_before (hz.trans (ht.trans (hm.trans hb))) w eBad (d+1)
  | outgoing => exact (ePort_before (hz.trans ht) w ePickTop (d+1)).weaken (hb.trans hf)
  | incoming => exact (ePort_before (hz.trans (ht.trans hm)) w ePickMid (d+1)).weaken hf

theorem modeScan_before (hz : z+2≤n) (he : SpanReady n w d E) :
    Accepts (n+modeScanFee w d) w (modeScanPort n z w d E) := by
  obtain ⟨ht,hm,hb,hf⟩ := modeScan_bounds n w d
  rw [modeScan_end]
  exact expr_before _ (hz.trans (ht.trans (hm.trans (hb.trans hf)))) (modeScanFields_before hz he)

theorem modeScan_safe (hz : z+2≤n) (hw : 0<w) (he : SpanReady n w d E) :
    Live n (modeScanFee w d) (modeScanRows n z w d E) := by
  obtain ⟨ht,hm,hb,hf⟩ := modeScan_bounds n w d
  have hh {l : ℕ} (hl : n≤l) : ∀ r<d+1, ∀ i, Accepts l w (E r i) :=
    fun r hr i => (he r (by omega) i).weaken hl
  exact concat_safe (eRows_safe eCut hz hw he)
    (concat_safe (eRows_safe ePickTop (hz.trans ht) hw (hh ht))
      (concat_safe (eRows_safe ePickMid (hz.trans (ht.trans hm)) hw (hh (ht.trans hm)))
        (concat_safe (eRows_safe eBad (hz.trans (ht.trans (hm.trans hb))) hw
          (hh (ht.trans (hm.trans hb))))
          (expr_safe modeExpr (by exact hw) (hz.trans (ht.trans (hm.trans (hb.trans hf))))
            (modeScanFields_before hz he)))))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Scan Read
section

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
    ScanRead v n z w d E B C I J := by
  obtain ⟨hu,hr⟩ := concat_run hr
  obtain ⟨hl,hr⟩ := concat_run hr
  obtain ⟨hm,hr⟩ := concat_run hr
  obtain ⟨hc,hr⟩ := concat_run hr
  have hh : ∀ r<d+1, ∀ a, Stores v (E r a) (spanInputs w d B C I J r a) :=
    fun r h => he r (by omega)
  have hd := hf.dim
  have ht := (eRows_run ePickTop hz hw hh (fun j hj => pickTop_value hf (by omega) hw hb) hl).2
  have ha := (eRows_run ePickMid hz hw hh (fun j hj => pickMid_value hf (by omega) hw hb) hm).2
  have hbad := (eRows_run eBad hz hw hh (fun j hj => badExpr_value hf (by omega) hw hb) hc).2
  rw [picked_content] at ht ha
  have hfields (a : ModeArg) : Stores v (modeScanFields n z w d E a) (modeInputs w d B C I J a) := by
    cases a with
    | dim =>
      rw [modeInputs,modeNum,BitVec.ofInt_natCast]
      exact hh 0 (Nat.zero_lt_succ _) .dim
    | row =>
      rw [modeInputs,modeNum,BitVec.ofInt_natCast]
      exact hh 0 (Nat.zero_lt_succ _) .row
    | col =>
      rw [modeInputs,modeNum,BitVec.ofInt_natCast]
      exact hh 0 (Nat.zero_lt_succ _) .col
    | errors => exact hbad
    | outgoing => exact ht
    | incoming => exact ha
  refine ⟨?_,hfields,?_⟩
  · intro r h
    have hs := (eRows_run eCut hz hw (show ∀ r<d+2, ∀ a, Stores v (E r a)
      (spanInputs w d B C I J r a) from he)
      (fun j hj => cutExpr_value hf (by omega) hw hb) hu).1 r h
    rw [BitVec.ofInt_natCast] at hs
    exact hs
  · have hs := expr_run modeExpr hw hz hfields hr
    rw [modeExpr_value hf hw hb,BitVec.ofInt_natCast] at hs
    exact hs

theorem modeCode_bits (o : EntryCase) (v u : ℤ) :
    (modeCode o v u).testBit 0=decide (o=.seed) ∧
    (modeCode o v u).testBit 1=decide (o=.replaced) ∧
    (modeCode o v u).testBit 2=decide (o=.retained) ∧
    (modeCode o v u).testBit 3=decide (o=.replaced ∧ u<v) := by
  cases o <;> by_cases h : u<v <;> simp [modeCode,h] <;> decide

theorem port_flag {a : ℕ} {h : Prop} [Decidable h]
    (hz : FixedPair v z) (hs : Stores v X (BitVec.ofNat w a)) (hr : r<w)
    (he : a.testBit r=decide h) :
    Stores v (zeroHigh z 1 (fun _ => X r)) (BitVec.ofInt w (if h then 1 else 0)) := by
  have ht := hs r hr
  rw [BitVec.getLsbD_ofNat,decide_eq_true hr,Bool.true_and,he] at ht
  intro j hj
  cases j <;> unfold zeroHigh <;> split_ifs <;> simp_all [hz.1]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Bind
section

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
    Accepts (n+modeScanFee w d) w (bindArgs n z w d E r a) := by
  obtain ⟨ht,hm,hb,hf⟩ := modeScan_bounds n w d
  have hn : n≤n+modeScanFee w d := Nat.le_add_right _ _
  have hh : modeScanEnd n w d≤n+modeScanFee w d := by rw [modeScan_end];exact Nat.le_add_right _ _
  have hl := hm.trans (hb.trans (hf.trans hh))
  have hs := modeScan_before hz he
  have hz' : z<n+modeScanFee w d := lt_of_lt_of_le (by omega) hn
  have hp (i : ℕ) (hi : i<w) : Accepts (n+modeScanFee w d) w
      (zeroHigh z 1 (fun _ => modeScanPort n z w d E i)) :=
    zeroHigh_safe hz' (fun _ _ => hs i hi) _
  cases a with
  | first | previous | next => exact (fixedWord_safe _ _ _).weaken (hz.trans hn)
  | left => exact (he (r-1) (by omega) .mid).weaken hn
  | upper => exact (he (r-1) (by omega) .top).weaken hn
  | lower => exact (eItem_before eCut hz he (show r-1<d+2 by omega)).weaken hl
  | above => exact (he r hr .top).weaken hn
  | below => exact (eItem_before eCut hz he hr).weaken hl
  | incoming => exact (modeScanFields_before hz he .incoming).weaken hh
  | outgoing => exact (modeScanFields_before hz he .outgoing).weaken hh
  | start => exact hp 0 (by omega)
  | change => exact hp 1 (by omega)
  | skip => exact hp 2 (by omega)

theorem bind_store (hz : FixedPair v z) (hw : 3<w) (he : SpanRead v w d E B C I J)
    (hs : ScanRead v n z w d E B C I J)
    (r : ℕ) (hr : r<d+2) (a : DigitArg) :
    Stores v (bindArgs n z w d E r a)
      (digitInputs w (slotMode d B C I J) (cutRow d C J) B C
        (slotContent d (cutRow d C J) J) (slotContent d B I) r a) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := modeCode_bits (slotMode d B C I J)
    (slotContent d (cutRow d C J) J) (slotContent d B I)
  cases a with
  | first =>
    rw [digitInputs,digitNum,bindArgs]
    split
    · exact const_stores hz 1 w
    · exact const_stores hz 0 w
  | previous | next =>
    rw [digitInputs,digitNum,BitVec.ofInt_natCast]
    exact const_stores hz _ w
  | left =>
    rw [digitInputs,digitNum,BitVec.ofInt_natCast]
    exact he (r-1) (by omega) .mid
  | upper =>
    rw [digitInputs,digitNum,BitVec.ofInt_natCast]
    exact he (r-1) (by omega) .top
  | lower =>
    rw [digitInputs,digitNum,BitVec.ofInt_natCast]
    exact hs.cut (r-1) (by omega)
  | above =>
    rw [digitInputs,digitNum,BitVec.ofInt_natCast]
    exact he r hr .top
  | below =>
    rw [digitInputs,digitNum,BitVec.ofInt_natCast]
    exact hs.cut r hr
  | incoming => exact hs.fields .incoming
  | outgoing => exact hs.fields .outgoing
  | start => exact port_flag hz hs.port (show 0<w by omega) h₁
  | change => exact port_flag hz hs.port (show 1<w by omega) h₂
  | skip => exact port_flag hz hs.port (show 2<w by omega) h₃

theorem bind_sign (hw : 3<w) (hs : ScanRead v n z w d E B C I J) :
    (if v (modeScanPort n z w d E 3) then (-1:ℝ) else 1) =
      entrySign (slotMode d B C I J) (slotContent d (cutRow d C J) J) (slotContent d B I) := by
  rw [hs.port _ hw,BitVec.getLsbD_ofNat,decide_eq_true hw,Bool.true_and,controlCode,
    (modeCode_bits _ _ _).2.2.2]
  simp [entrySign]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Scan TM
section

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
    Fast (fun q => modeScanTop (l q) (e q) (g q)) :=
  nplus hl (nprod (eUnit_fast eCut he) (nplus hg (fast_const 2)))

theorem modeScanMid_fast (hl : Fast l) (he : Fast e) (hg : Fast g) :
    Fast (fun q => modeScanMid (l q) (e q) (g q)) :=
  nplus (modeScanTop_fast hl he hg) (nprod (eUnit_fast ePickTop he) (nplus hg (fast_const 1)))

theorem modeScanBad_fast (hl : Fast l) (he : Fast e) (hg : Fast g) :
    Fast (fun q => modeScanBad (l q) (e q) (g q)) :=
  nplus (modeScanMid_fast hl he hg) (nprod (eUnit_fast ePickMid he) (nplus hg (fast_const 1)))

theorem modeScanEnd_fast (hl : Fast l) (he : Fast e) (hg : Fast g) :
    Fast (fun q => modeScanEnd (l q) (e q) (g q)) :=
  nplus (modeScanBad_fast hl he hg) (nprod (eUnit_fast eBad he) (nplus hg (fast_const 1)))

theorem modeScanFee_fast (he : Fast e) (hg : Fast g) :
    Fast (fun q => modeScanFee (e q) (g q)) := by
  have ht := nplus hg (fast_const 1)
  exact nplus (nprod (eUnit_fast eCut he) (nplus hg (fast_const 2)))
    (nplus (nprod (eUnit_fast ePickTop he) ht)
      (nplus (nprod (eUnit_fast ePickMid he) ht)
        (nplus (nprod (eUnit_fast eBad he) ht) (exprFee_fast modeExpr he))))

theorem modeScanFields_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hd : SpanTable D) (i : ModeArg) :
    TableBits (fun q => modeScanFields (l q) (f q) (e q) (g q) (D q) i) := by
  have ht := nplus hg (fast_const 1)
  intro k hk
  cases i with
  | dim => exact hd (fast_const 0) .dim hk
  | row => exact hd (fast_const 0) .row hk
  | col => exact hd (fast_const 0) .col hk
  | errors => exact ePort_fast eBad (modeScanBad_fast hl he hg) hf he ht hk
  | outgoing => exact ePort_fast ePickTop (modeScanTop_fast hl he hg) hf he ht hk
  | incoming => exact ePort_fast ePickMid (modeScanMid_fast hl he hg) hf he ht hk

theorem modeScanPort_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hd : SpanTable D) :
    TableBits (fun q => modeScanPort (l q) (f q) (e q) (g q) (D q)) :=
  exprPort_fast modeExpr (modeScanEnd_fast hl he hg) hf he (modeScanFields_fast hl hf he hg hd)

theorem modeScanRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hd : SpanTable D) :
    TableRows (fun q => modeScanRows (l q) (f q) (e q) (g q) (D q)) := by
  have ht := nplus hg (fast_const 1)
  intro i hi
  refine concat_fast (nprod (eUnit_fast eCut he) (nplus hg (fast_const 2)))
    (eRows_fast eCut hl hf he hd) ?_ hi
  intro j hj
  refine concat_fast (nprod (eUnit_fast ePickTop he) ht)
    (eRows_fast ePickTop (modeScanTop_fast hl he hg) hf he hd) ?_ hj
  intro k hk
  refine concat_fast (nprod (eUnit_fast ePickMid he) ht)
    (eRows_fast ePickMid (modeScanMid_fast hl he hg) hf he hd) ?_ hk
  intro r hr
  exact concat_fast (nprod (eUnit_fast eBad he) ht)
    (eRows_fast eBad (modeScanBad_fast hl he hg) hf he hd)
    (exprRows_fast modeExpr (modeScanEnd_fast hl he hg) hf he
      (modeScanFields_fast hl hf he hg hd)) hr

theorem bindArgs_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hd : SpanTable D) (hi : Fast i) (a : DigitArg) :
    TableBits (fun q => bindArgs (l q) (f q) (e q) (g q) (D q) (i q) a) := by
  have hp := nat_sub.comp (hi.pair (fast_const 1))
  have hs (n : ℕ) : TableBits (fun q => zeroHigh (f q) 1
      (fun _ => modeScanPort (l q) (f q) (e q) (g q) (D q) n)) :=
    zeroHigh_fast (S:=fun q _ => modeScanPort (l q) (f q) (e q) (g q) (D q) n)
      hf (fast_const 1) (fun {_} _ => modeScanPort_fast hl hf he hg hd (fast_const n))
  intro k hk
  cases a with
  | first => exact fixedWord_fast hf (fast_if_eq (z:=0) hi (fast_const 1) (fast_const 0)) hk
  | previous => exact fixedWord_fast hf hp hk
  | next => exact fixedWord_fast hf hi hk
  | left => exact hd hp .mid hk
  | upper => exact hd hp .top hk
  | lower => exact eItem_fast eCut hl hf he hd hp hk
  | above => exact hd hi .top hk
  | below => exact eItem_fast eCut hl hf he hd hi hk
  | incoming => exact modeScanFields_fast hl hf he hg hd .incoming hk
  | outgoing => exact modeScanFields_fast hl hf he hg hd .outgoing hk
  | start => exact hs 0 hk
  | change => exact hs 1 hk
  | skip => exact hs 2 hk

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Sign
section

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
      slotValue d B C i j q t := by
  simp only [boolPhase,slotBit,slotValue,entrySign]
  split_ifs <;> norm_num <;> simp_all

def entryCount (w d p : ℕ) := modeScanFee w d + (judgeFee (d+2) w p + 4)

def coherentRows (n z w d p F : ℕ) (E : ℕ → SpanArg → ℕ → ℕ) (T : ℕ → ℕ) :=
  let j := n+modeScanFee w d
  let k := j+judgeFee (d+2) w p
  concatAt (modeScanFee w d) (modeScanRows n z w d E)
    (concatAt (judgeFee (d+2) w p) (judgeRows j z (d+2) w p (bindArgs n z w d E) T)
      (selectBody k (modeScanPort n z w d E 3) F (judgeAddr j z (d+2) w p T)))

def entryFlag (n w d p : ℕ) := n+modeScanFee w d+judgeFee (d+2) w p+3

theorem entry_before (n w d p : ℕ) : entryFlag n w d p < n+entryCount w d p := by
  rw [entryFlag,entryCount,← Nat.add_assoc,← Nat.add_assoc]
  exact Nat.lt_succ_self _

theorem entry_safe (hz : z+2≤n) (hw : 3<w) (he : SpanReady n w d E)
    (ht : Accepts n p T₀) (hf : F<n) :
    Live n (entryCount w d p) (coherentRows n z w d p F E T₀) := by
  let l := n+modeScanFee w d
  have hl : n≤l := Nat.le_add_right _ _
  have h₁ : 0<w := by omega
  have h₂ : 0<d+2 := by omega
  have hp := judge_before (hz.trans hl) h₂ h₁ (ht.weaken hl)
  exact concat_safe (modeScan_safe hz h₁ he)
    (concat_safe (judge_safe (hz.trans hl) h₂ h₁ (bind_before hz hw he) (ht.weaken hl))
      (select_safe ((modeScan_before hz he 3 hw).trans_le (Nat.le_add_right _ _))
        ((hf.trans_le hl).trans_le (Nat.le_add_right _ _)) hp))

theorem entry_run (hz : FixedPair v z) (hb : 4*K+2<2^b)
    (hf : SpanFit K d B C I J) (he : SpanRead v (6*b) d E B C I J)
    (ht : Stores v T₀ (BitVec.ofNat p t₀)) (hT : t₀<2^p)
    (hr : Runs n (entryCount (6*b) d p) (coherentRows n z (6*b) d p F E T₀) v) :
    v (entryFlag n (6*b) d p)=slotBit d B C I J (2^p) t₀ (v F) := by
  obtain ⟨h₁,h₂,_⟩ := width_digits hb
  have hw : 3<6*b := by omega
  obtain ⟨hs,hj⟩ := concat_run hr
  obtain ⟨hu,hv⟩ := concat_run hj
  have hh := modeScan_run hz (by omega) (show K+1<2^(6*b-1) by omega) hf he hs
  have hk := hf.dim
  have ht' := judge_run hz (show 0<d+2 by omega) (by omega) hb
    (slotBounds hf.top hf.mid (Nat.le_of_succ_le hk) I J)
    (bind_store hz hw he hh) ht hT hu
  have ht₁ := hh.port 3 hw
  rw [BitVec.getLsbD_ofNat,decide_eq_true hw,Bool.true_and,controlCode,
    (modeCode_bits _ _ _).2.2.2] at ht₁
  rw [entryFlag,select_result hv,ht',ht₁]
  simp only [slotBit,decide_eq_true_eq]

end FourierSchur.SmallUniform

end
end
