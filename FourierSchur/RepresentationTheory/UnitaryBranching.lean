import FourierSchur.RepresentationTheory.CharacterIsomorphism
import FourierSchur.Foundations.RegisterBlocks
import FourierSchur.RepresentationTheory.ExteriorRepresentation
import FourierSchur.Foundations.GateBounds

-- Unitary Branching
section

/-! B.4. The upper-left unitary subgroup and its multiplicity-free decomposition.
We distinguish children even when they have different numbers of boxes. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.UnitaryBranching
open Tableaux HighestWeight LetterAction Branching UnitaryOperations

variable {d k n : ℕ}

def extend (U : Mat d) : Mat (d+1) :=
  Matrix.of (Fin.snoc (fun i => Fin.snoc (U i) 0) (Fin.snoc (fun _ => 0) 1))

theorem extend_corner (U : Mat d) (i j : Fin d) :
    extend U i.castSucc j.castSucc = U i j := by
  simp [extend]

theorem extend_diagonal (x : Fin d → ℂ) :
    extend (Matrix.diagonal x) = Matrix.diagonal (Fin.snoc x 1) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [extend, Matrix.diagonal_apply]
  exact (Fin.castSucc_ne_last _).symm

theorem extend_one (d : ℕ) : extend (1 : Mat d) = 1 := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [extend, Matrix.one_apply]
  exact (Fin.castSucc_ne_last _).symm

theorem extend_mul (U V : Mat d) : extend (U * V) = extend U * extend V := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [extend, Matrix.mul_apply]

theorem extend_adjoint (U : Mat d) : extend Uᴴ = (extend U)ᴴ := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [extend]

theorem extend_unitary (U : unitary (Mat d)) : extend U.val ∈ unitary (Mat (d+1)) := by
  have h : U.valᴴ * U.val = 1 ∧ U.val * U.valᴴ = 1 := U.property
  change (extend U.val)ᴴ * extend U.val = 1 ∧ extend U.val * (extend U.val)ᴴ = 1
  rw [← extend_adjoint, ← extend_mul, ← extend_mul, h.1, h.2, extend_one]
  exact ⟨rfl,rfl⟩

def upperLeft (d : ℕ) : unitary (Mat d) →* unitary (Mat (d+1)) where
  toFun U := ⟨extend U.val, extend_unitary U⟩
  map_one' := Subtype.ext (extend_one d)
  map_mul' U V := Subtype.ext (extend_mul U.val V.val)

theorem upperLeft_injective (d : ℕ) : Function.Injective (upperLeft d) := by
  intro U V he
  apply Subtype.ext
  ext i j
  rw [← extend_corner U.val i j, ← extend_corner V.val i j]
  exact congrArg (fun W : unitary (Mat (d+1)) => W.val i.castSucc j.castSucc) he

def restriction (s : Shape k) (d : ℕ) : Rep (unitary (Mat d)) (SSYT s (d+1)) :=
  (unitaryRep s (d+1)).comp (upperLeft d)

theorem letters_unitary (s : Shape k) (d : ℕ) : IsUnitary (unitaryRep s d) := by
  intro U
  change LinearMap.toMatrix' ((matrix s U.val).toLin') ∈ _
  rw [LinearMap.toMatrix'_toLin']
  exact matrix_unitary s U

theorem restriction_unitary (s : Shape k) (d : ℕ) : IsUnitary (restriction s d) :=
  fun U => letters_unitary s (d+1) (upperLeft d U)

abbrev Children (s : Shape k) (d : ℕ) := ↥(below (shapeWeight s (d+1)))

variable {s : Shape k} {t : Shape n}

def child (m : Children s d) : Shape (∑ i, m.val i) :=
  Partition.diagram m.val (dominant_below (shapeWeight_antitone s _) m.property)

theorem child_height (m : Children s d) : height (child m) ≤ d :=
  Partition.diagram_height _ _

theorem child_weight (m : Children s d) : shapeWeight (child m) d = m.val :=
  Partition.diagram_weight _ _

theorem child_irreducible (m : Children s d) :
    (unitaryRep (child m) d).IsIrreducible :=
  UnitaryIrrep.irreducible_height _ (child_height m)

def branches (s : Shape k) (d : ℕ) :
    Rep (unitary (Mat d)) (Σ m : Children s d, SSYT (child m) d) :=
  sumRep fun m : Children s d => unitaryRep (child m) d

theorem branches_unitary (s : Shape k) (d : ℕ) : IsUnitary (branches s d) :=
  sum_unitary fun m : Children s d => letters_unitary (child m) d

theorem restrict_character (s : Shape k) (hd : height s ≤ d+1) :
    (restriction s d).character = (branches s d).character := by
  funext U
  obtain ⟨V,x,h⟩ := UnitarySpectral.diagonalize U
  have he : (upperLeft d U).val =
      (upperLeft d V).val * Matrix.diagonal (Fin.snoc x 1) * (upperLeft d V).valᴴ := by
    change extend U.val = extend V.val * Matrix.diagonal (Fin.snoc x 1) * (extend V.val)ᴴ
    rw [h, extend_mul, extend_mul, extend_diagonal, extend_adjoint]
  change (unitaryRep s (d+1)).character (upperLeft d U) = _
  rw [Character.character_diag s hd _ _ _ he, restrict_schur, ← Finset.sum_coe_sort,
    branches, sum_character]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Character.character_diag _ (child_height m) U x V h, child_weight]

theorem transport_highest (hd : height s ≤ d)
    (f : (unitaryRep s d).Equiv (unitaryRep t d)) :
    ∃ G : SSYT t d, weight G = shapeWeight s d := by
  let v := e (highest s hd)
  have hw : HasWeight t (shapeWeight s d) (f.toLinearEquiv v) := by
    intro x hx
    rw [f.toLinearEquiv_apply, ← f.toIntertwiningMap.isIntertwining]
    change f.toIntertwiningMap (unitaryRep s d _ (e (highest s hd))) = _
    rw [hasWeight_highest s hd x hx, map_smul]
  have hn : f.toLinearEquiv v ≠ 0 := (map_ne_zero_iff _ f.toLinearEquiv.injective).mpr
    (e_ne_zero _)
  obtain ⟨G,hG⟩ := Function.ne_iff.mp hn
  exact ⟨G, weight_support hw G hG⟩

theorem weight_eq_of_equiv (hs : height s ≤ d) (ht : height t ≤ d)
    (f : (unitaryRep s d).Equiv (unitaryRep t d)) :
    shapeWeight s d = shapeWeight t d := by
  obtain ⟨G,hG⟩ := transport_highest hs f
  obtain ⟨H,hH⟩ := transport_highest ht f.symm
  by_cases h : G = highest t ht
  · rw [← hG, h, highest_weight]
  have h₁ := degree_strict G ht h
  have h₂ := degree_min H
  have h₃ := label_degree (highest s hs)
  have h₄ := label_degree (highest t ht)
  rw [label_degree G, hG] at h₁
  rw [label_degree H, hH] at h₂
  rw [highest_weight] at h₃ h₄
  change (∑ c : Cell s, (row c).val) = _ at h₃
  change (∑ c : Cell t, (row c).val) = _ at h₄
  omega

theorem multiplicity_one (m p : Children s d) (h : m ≠ p) :
    ¬ Nonempty ((unitaryRep (child m) d).Equiv (unitaryRep (child p) d)) := by
  rintro ⟨f⟩
  have he := weight_eq_of_equiv (child_height m) (child_height p) f
  rw [child_weight, child_weight] at he
  exact h (Subtype.ext he)

theorem branching (s : Shape k) (hd : height s ≤ d+1) :
    Nonempty ((restriction s d).Equiv (branches s d)) :=
  CharacterIso.equiv_of_character _ _
    (CharacterIso.semisimple_of_unitary _ (restriction_unitary s d))
    (CharacterIso.semisimple_of_unitary _ (branches_unitary s d)) (restrict_character s hd)

theorem unitary_branching (s : Shape k) (hd : height s ≤ d+1) :
    (unitaryRep s (d+1)).IsIrreducible ∧
    Nonempty ((restriction s d).Equiv (branches s d)) ∧
    (∀ m : Children s d, (unitaryRep (child m) d).IsIrreducible ∧
      shapeWeight (child m) d = m.val) ∧
    (∀ m p : Children s d, m ≠ p →
      ¬ Nonempty ((unitaryRep (child m) d).Equiv (unitaryRep (child p) d))) :=
  ⟨UnitaryIrrep.irreducible_height s hd, branching s hd,
    fun m => ⟨child_irreducible m, child_weight m⟩, multiplicity_one⟩

/- The labels at a branching step are obtained by deleting every occurrence
   of the last letter. Iteration of the isomorphism gives a basis carrying
   these labels along the entire tower of upper-left subgroups. -/
open RowTableaux

def childRows (m : Children s d) : SSYT (child m) d ≃ Rows m.val :=
  (Equiv.ofBijective _ (Character.rows_bijective _ (child_height m))).trans
    (Equiv.cast (congrArg Rows (child_weight m)))

def join (s : Shape k) (hd : height s ≤ d+1) :
    (Σ m : Children s d, SSYT (child m) d) ≃ SSYT s (d+1) :=
  (Equiv.sigmaCongrRight fun m : Children s d => childRows m).trans <|
    (Equiv.ofBijective _ (fill_bijective (shapeWeight_antitone s _))).trans
      (Equiv.ofBijective _ (Character.rows_bijective s hd)).symm

theorem join_rows (s : Shape k) (hd : height s ≤ d+1) (m : Children s d)
    (G : SSYT (child m) d) :
    Character.rows (join s hd ⟨m,G⟩) =
      fill (shapeWeight_antitone s _) m (childRows m G) :=
  (Equiv.ofBijective _ (Character.rows_bijective s hd)).apply_symm_apply _

theorem join_cut (s : Shape k) (hd : height s ≤ d+1) (m : Children s d)
    (G : SSYT (child m) d) : cut (Character.rows (join s hd ⟨m,G⟩)) = m.val := by
  rw [join_rows, cut_fill]

def firstStep (s : Shape k) (hd : height s ≤ d+1) :
    (restriction s d).Equiv (branches s d) :=
  (branching s hd).some

def component (s : Shape k) (hd : height s ≤ d+1) (m : Children s d)
    (v : SSYT s (d+1) → ℂ) : SSYT (child m) d → ℂ :=
  fun G => (firstStep s hd).toLinearEquiv v ⟨m,G⟩

theorem component_action (s : Shape k) (hd : height s ≤ d+1) (m : Children s d)
    (U : unitary (Mat d)) (v : SSYT s (d+1) → ℂ) :
    component s hd m (unitaryRep s (d+1) (upperLeft d U) v) =
      unitaryRep (child m) d U (component s hd m v) := by
  let f := (firstStep s hd).toIntertwiningMap
  funext G
  change f (restriction s d U v) ⟨m,G⟩ = _
  rw [f.isIntertwining]
  change (Matrix.blockDiagonal' (fun m : Children s d =>
    coeff (unitaryRep (child m) d) U) *ᵥ f v) ⟨m,G⟩ = _
  unfold coeff
  change _ = (matrix (child m) U.val *ᵥ component s hd m v) G
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single m]
  · simp only [Matrix.blockDiagonal'_apply_eq]
    change (LinearMap.toMatrix' (unitaryRep (child m) d U) *ᵥ component s hd m v) G = _
    change (LinearMap.toMatrix' (matrix (child m) U.val).toLin' *ᵥ component s hd m v) G = _
    rw [LinearMap.toMatrix'_toLin']
  · intro p _ hp
    exact Finset.sum_eq_zero fun H _ => by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hp), zero_mul]
  · simp

def coordinates : (d : ℕ) → {k : ℕ} → (s : Shape k) → height s ≤ d →
    (SSYT s d → ℂ) ≃ₗ[ℂ] (SSYT s d → ℂ)
  | 0, _, _, _ => LinearEquiv.refl ℂ _
  | d+1, _, s, hd =>
    let curry := LinearEquiv.piCurry ℂ (fun m : Children s d => fun _ : SSYT (child m) d => ℂ)
    (firstStep s hd).toLinearEquiv.trans <| curry.trans <|
      (LinearEquiv.piCongrRight fun m : Children s d =>
        coordinates d (child m) (child_height m)).trans <| curry.symm.trans <|
        LinearEquiv.piCongrLeft ℂ (fun _ => ℂ) (join s hd)

theorem coordinates_step (s : Shape k) (hd : height s ≤ d+1) (m : Children s d)
    (G : SSYT (child m) d) (v : SSYT s (d+1) → ℂ) :
    coordinates (d+1) s hd v (join s hd ⟨m,G⟩) =
      coordinates d (child m) (child_height m) (component s hd m v) G := by
  rw [coordinates]
  exact Equiv.piCongrLeft_apply_apply (fun _ => ℂ) (join s hd) _ ⟨m,G⟩

theorem coordinates_action (s : Shape k) (hd : height s ≤ d+1) (m : Children s d)
    (G : SSYT (child m) d) (U : unitary (Mat d)) (v : SSYT s (d+1) → ℂ) :
    coordinates (d+1) s hd (unitaryRep s (d+1) (upperLeft d U) v) (join s hd ⟨m,G⟩) =
      coordinates d (child m) (child_height m)
        (unitaryRep (child m) d U (component s hd m v)) G := by
  rw [coordinates_step, component_action]

def gtBasis (s : Shape k) (hd : height s ≤ d) :
    Module.Basis (SSYT s d) ℂ (SSYT s d → ℂ) :=
  (Pi.basisFun ℂ (SSYT s d)).map (coordinates d s hd).symm

theorem gtBasis_coordinates (s : Shape k) (hd : height s ≤ d) (G : SSYT s d) :
    coordinates d s hd (gtBasis s hd G) = e G := by
  rw [gtBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
  rfl

end FourierSchur.UnitaryBranching

end
end

-- Canonical GT
section

/-! The positive Fourier coefficients give the Gelfand–Tsetlin restriction
blocks themselves. An order-preserving coarsening of the alphabet is preserved
on tableau entries whenever it is preserved by the letter action. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.CanonicalGT
open Tableaux HighestWeight LetterAction UnitaryBranching RowTableaux Branching

variable {d k n : ℕ} {s : Shape k}

theorem stabilizer_support (R : YoungSystem k) (m : Word k n) (hm : Monotone m)
    (g : Perm k) (hg : m ∘ (g⁻¹ : Perm k) = m) (T P : SYT s)
    (he : R.rho s g T P ≠ 0) (c : Cell s) : m (T.val c) = m (P.val c) := by
  refine Stabilizer.generated m hm (fun g => ∀ T : SYT s, R.rho s g T P ≠ 0 →
    m (T.val c) = m (P.val c)) ?_ ?_ g hg T he
  · intro U hu
    by_cases h : U = P
    · rw [h]
    · simp [h] at hu
  · intro i j hij heq a ha U hu
    rw [map_mul, R.adjacent s i j hij, Matrix.mul_apply] at hu
    obtain ⟨V,_,hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    obtain ⟨huv,hvp⟩ := mul_ne_zero_iff.mp hv
    rw [← ha V hvp]
    by_cases h : U = V
    · rw [h]
    have h' : U.val = V.val.trans (Equiv.swap i j) := by
      by_contra hn
      simp [generator,h,hn] at huv
    rw [h', Equiv.trans_apply]
    exact congrFun (stabilizes_swap heq) _

def amplitude (G : SSYT s d) (P : SYT s) (x : Word k d) : ℝ :=
  GateBounds.schurEntry (YoungForm.young k) (fun {_} => Canonical.vectors _) ⟨s,G,P⟩ x

theorem amplitude_support (G : SSYT s d) (P : SYT s) (x : Word k d)
    (q : Fin d → Fin n) (hq : Monotone q) (hx : Monotone (q ∘ x))
    (ha : amplitude G P x ≠ 0) (c : Cell s) : q (G.val c) = q (x (P.val c)) := by
  unfold amplitude GateBounds.schurEntry at ha
  obtain ⟨T,_,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨hv,hm⟩ := mul_ne_zero_iff.mp ht
  have hr := (positive_coefficient_iff _ G (Canonical.vectors _ G) T).mp hv
  obtain ⟨g,_,hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨hf,hc⟩ := mul_ne_zero_iff.mp hg
  have hi : x ∘ (g⁻¹ : Perm k) = letters G := by
    by_contra hn
    simp [coset] at hc
    exact hn hc.2.1
  have hρ : (YoungForm.young k).rho s g T P ≠ 0 :=
    (mul_ne_zero_iff.mp hf).2
  have hs : (q ∘ x) ∘ (g⁻¹ : Perm k) = q ∘ x := by
    have hm : Monotone ((q ∘ x) ∘ (g⁻¹ : Perm k)) := by
      rw [Function.comp_assoc, hi]
      exact hq.comp (Tuple.monotone_sort _)
    exact Tuple.unique_monotone (f := q ∘ x) (σ := g⁻¹) (τ := Equiv.refl _) hm hx
  rw [← hr c, ← hi]
  exact (congrFun hs (T.val c)).trans (stabilizer_support _ _ hx g hs T P hρ c)

theorem amplitude_pos (G : SSYT s d) (P : SYT s) (hp : Refines G P) :
    0 < amplitude G P (letters G) := by
  let R := YoungForm.young k
  let v := Canonical.vectors _ G
  let N := Real.sqrt (Fintype.card (SYT s) / (Nat.factorial k : ℝ))
  have hn : 0 < N := by
    have : Nonempty (SYT s) := ⟨P⟩
    unfold N
    positivity
  have he (g : Perm k) (hg : letters G ∘ (g⁻¹ : Perm k) = letters G) :
      (∑ T : SYT s, v.coeff T * (fourier R ⟨s,T,P⟩ g * coset k d (letters G,g) (letters G))) =
        N * v.coeff P * (Real.sqrt (Fintype.card (stabilizer (letters G))))⁻¹ := by
    have hi : letters G ∘ ((g⁻¹ : Perm k)⁻¹ : Perm k) = letters G := by
      funext i
      rw [inv_inv]
      simpa using (congrFun hg (g i)).symm
    have hs : sorted (letters G) = letters G :=
      congrArg Subtype.val (Coset.sort_id (SchurBasis.μ G))
    rw [← v.fixed g⁻¹ hi P, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun T _ => by
      simp only [fourier, coset, Matrix.of_apply, if_pos (show sorted (letters G) = letters G ∧
        letters G ∘ (g⁻¹ : Perm k) = letters G from ⟨hs,hg⟩), R, (YoungForm.young k).inverse, N]
      ring
  change 0 < ∑ T : SYT s, v.coeff T * ∑ g : Perm k,
    fourier R ⟨s,T,P⟩ g * coset k d (letters G,g) (letters G)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : Nonempty (stabilizer (letters G)) := ⟨1,rfl⟩
  apply Finset.sum_pos'
  · intro g _
    by_cases hg : letters G ∘ (g⁻¹ : Perm k) = letters G
    · rw [he g hg]
      have := v.positive P hp
      positivity
    · have heq : coset k d (letters G,g) (letters G) = 0 := if_neg (fun h => hg h.2)
      simp [heq]
  · refine ⟨1, Finset.mem_univ _, ?_⟩
    rw [he 1 rfl]
    have := v.positive P hp
    positivity

def delta (x : Word k d) : Word k d → ℂ := Pi.single x 1

theorem delta_amplitude (G : SSYT s d) (P : SYT s) (x : Word k d) :
    Canonical.transform (delta x) ⟨s,G,P⟩ = (amplitude G P x : ℂ) := by
  rw [← Canonical.coefficients, Finset.sum_eq_single x]
  · simp [amplitude,delta]
  · intro i _ hi
    simp [delta,hi]
  · simp

theorem delta_off (G H : SSYT s d) (hne : H ≠ G) :
    Canonical.transform (delta (letters G)) ⟨s,H,standardize G⟩ = 0 := by
  rw [delta_amplitude, Complex.ofReal_eq_zero]
  by_contra ha
  apply hne
  exact Subtype.ext (funext fun c => (amplitude_support H (standardize G) (letters G) id
    monotone_id (Tuple.monotone_sort _) ha c).trans (standardize_refines G c))

theorem tensor_delta (U : Mat d) (x y : Word k d) :
    SlotBlocks.tensor k U (delta x) y = ∏ i, U (y i) (x i) := by
  rw [SlotBlocks.tensor, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
  · simp [delta,tensorPower]
  · intro z _ hz
    simp [delta,hz]
  · simp

def Preserves (q : Fin d → Fin n) (U : Mat d) : Prop :=
  ∀ i j, U i j ≠ 0 → q i = q j

theorem preserves_labels (q : Fin d → Fin n) (hq : Monotone q) (U : Mat d) (hu : Preserves q U)
    (H G : SSYT s d) (hg : matrix s U H G ≠ 0) (c : Cell s) :
    q (H.val c) = q (G.val c) := by
  have he := action U (delta (letters G)) H (standardize G)
  rw [Finset.sum_eq_single G _ (by simp),delta_amplitude] at he
  · have hn : Canonical.transform (SlotBlocks.tensor k U (delta (letters G)))
        ⟨s,H,standardize G⟩ ≠ 0 := by
      rw [he]
      exact mul_ne_zero hg (Complex.ofReal_ne_zero.mpr (amplitude_pos G _
        (standardize_refines G)).ne')
    rw [← Canonical.coefficients] at hn
    obtain ⟨x,_,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨ha,ht⟩ := mul_ne_zero_iff.mp hx
    rw [tensor_delta] at ht
    have hq' : q ∘ x = q ∘ letters G := by
      funext i
      exact hu _ _ (fun h => ht (Finset.prod_eq_zero (Finset.mem_univ i) h))
    have hm : Monotone (q ∘ x) := hq'.symm ▸ hq.comp (Tuple.monotone_sort _)
    rw [amplitude_support H _ x q hq hm (Complex.ofReal_ne_zero.mp ha) c]
    exact (congrFun hq' _).trans (congrArg q (standardize_refines G c))
  · intro K _ hk
    rw [delta_off G K hk, mul_zero]

/-- All four data are inherited by the principal blocks on removing the last letter. -/
structure System (l : Fin d → ℕ) where
  op : unitary (Mat d) → Matrix (Rows l) (Rows l) ℂ
  one : op 1 = 1
  mul : ∀ U V, op (U * V) = op U * op V
  adj : ∀ U, op U⁻¹ = (op U)ᴴ
  diag : ∀ x hx, op ⟨Matrix.diagonal x,diagonal_unitary x hx⟩ =
    Matrix.diagonal (value x)
  support : ∀ {n : ℕ} (q : Fin d → Fin n), Monotone q →
    ∀ U, Preserves q U.val → ∀ A B, op U A B ≠ 0 →
    ∀ i j, q (A.val i j) = q (B.val i j)

def rowEquiv (s : Shape k) (hd : height s ≤ d) : Rows (shapeWeight s d) ≃ SSYT s d :=
  (Equiv.ofBijective _ (Character.rows_bijective s hd)).symm

theorem rowEquiv_apply (s : Shape k) (hd : height s ≤ d) (t : Rows (shapeWeight s d)) :
    Character.rows (rowEquiv s hd t) = t :=
  (Equiv.ofBijective _ (Character.rows_bijective s hd)).apply_symm_apply _

def canonical (s : Shape k) (hd : height s ≤ d) : System (shapeWeight s d) where
  op U := (matrix s U.val).submatrix (rowEquiv s hd) (rowEquiv s hd)
  one := by
    change (matrix s (1 : Mat d)).submatrix _ _ = _
    rw [matrix_one, Matrix.submatrix_one_equiv]
  mul U V := by
    change (matrix s (U.val * V.val)).submatrix _ _ = _
    rw [matrix_mul, Matrix.submatrix_mul_equiv]
  adj U := by
    change (matrix s U.valᴴ).submatrix _ _ = _
    rw [matrix_adjoint]
    rfl
  diag x hx := by
    change (matrix s (Matrix.diagonal x)).submatrix _ _ = _
    rw [matrix_diagonal, Matrix.submatrix_diagonal_equiv]
    congr 1
    funext t
    exact (Character.rows_value (rowEquiv s hd t) hd x).symm.trans
      (congrArg (value x) (rowEquiv_apply s hd t))
  support q hq U hu A B he i j := by
    have h := preserves_labels q hq U.val hu (rowEquiv s hd A) (rowEquiv s hd B) he
      (Partition.box s d ⟨i,j⟩)
    change q ((Character.rows (rowEquiv s hd A)).val i j) =
      q ((Character.rows (rowEquiv s hd B)).val i j) at h
    rwa [rowEquiv_apply, rowEquiv_apply] at h

def prolong (q : Fin d → Fin n) : Fin (d+1) → Fin (n+1) :=
  Fin.snoc (fun i => (q i).castSucc) (Fin.last n)

theorem prolong_mono (q : Fin d → Fin n) (hq : Monotone q) : Monotone (prolong q) := by
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [prolong, Fin.le_last]
  exact fun h => hq h

theorem prolong_preserves (q : Fin d → Fin n) (U : Mat d) (hu : Preserves q U) :
    Preserves (prolong q) (extend U) := by
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [prolong,extend]
  exact hu _ _

variable {l : Fin (d+1) → ℕ}

theorem block_zero (hl : Antitone l) (R : System l) (U : unitary (Mat d))
    (m p : ↥(below l)) (hm : m ≠ p) (A : Rows m.val) (B : Rows p.val) :
    R.op (upperLeft d U) (fill hl m A) (fill hl p B) = 0 := by
  by_contra he
  let q : Fin d → Fin 1 := fun _ => 0
  have h := R.support (prolong q) (prolong_mono q monotone_const) (upperLeft d U)
    (prolong_preserves q U.val (fun _ _ _ => rfl)) _ _ he
  apply hm
  apply Subtype.ext
  rw [← cut_fill hl m A, ← cut_fill hl p B]
  funext i
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j _
  have hq (a : Fin (d+1)) : a.val < d ↔ prolong q a = 0 := by
    induction a using Fin.lastCases with
    | last => simp [prolong]
    | cast a => exact iff_of_true a.isLt (by simp [prolong,q])
  rw [hq, hq, h]

theorem fill_injective (hl : Antitone l) (m : ↥(below l)) :
    Function.Injective (fill hl m) := by
  intro A B he
  have he' : (⟨m,A⟩ : Σ p : ↥(below l), Rows p.val) = ⟨m,B⟩ :=
    (fill_bijective hl).1 he
  exact eq_of_heq (Sigma.mk.inj he').2

def block (hl : Antitone l) (R : System l) (m : ↥(below l)) : System m.val where
  op U := (R.op (upperLeft d U)).submatrix (fill hl m) (fill hl m)
  one := by
    rw [map_one,R.one, Matrix.submatrix_one _ (fill_injective hl m)]
  mul U V := by
    ext A B
    rw [map_mul,R.mul, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← Equiv.sum_comp (Equiv.ofBijective _ (fill_bijective hl)), Fintype.sum_sigma,
      Finset.sum_eq_single m]
    · rfl
    · intro p _ hp
      exact Finset.sum_eq_zero fun C _ =>
        mul_eq_zero_of_left (block_zero hl R U m p (Ne.symm hp) A C) _
    · simp
  adj U := by
    rw [map_inv,R.adj]
    rfl
  diag x hx := by
    let y : Fin (d+1) → ℂ := Fin.snoc x 1
    have hy (i : Fin (d+1)) : ‖y i‖ = 1 := by
      induction i using Fin.lastCases <;> simp [y,hx]
    have he : upperLeft d ⟨Matrix.diagonal x,diagonal_unitary x hx⟩ =
        ⟨Matrix.diagonal y,diagonal_unitary y hy⟩ := Subtype.ext (extend_diagonal x)
    rw [he,R.diag y hy, Matrix.submatrix_diagonal _ _ (fill_injective hl m)]
    apply congrArg Matrix.diagonal
    funext t
    simp [value_fill, y, stripWeight]
  support q hq U hu A B he i j := by
    let a : Fin (l i.castSucc) := ⟨j.val,j.isLt.trans_le (mem_below.mp m.property i).2⟩
    have hh := R.support (prolong q) (prolong_mono q hq) (upperLeft d U)
      (prolong_preserves q U.val hu) (fill hl m A) (fill hl m B) he i.castSucc a
    simpa [fill,put_cast,a,j.isLt,prolong] using hh

section Representation

variable {a : Fin d → ℕ}

def System.rep (R : System a) : Representation ℂ (unitary (Mat d)) (Rows a → ℂ) where
  toFun U := (R.op U).toLin'
  map_one' := by rw [R.one, Matrix.toLin'_one]; rfl
  map_mul' U V := by rw [R.mul, Matrix.toLin'_mul]; rfl

theorem System.unitary (R : System a) : UnitaryOperations.IsUnitary R.rep := by
  intro U
  change LinearMap.toMatrix' (R.op U).toLin' ∈ _root_.unitary (Matrix (Rows a) (Rows a) ℂ)
  rw [LinearMap.toMatrix'_toLin']
  change (R.op U)ᴴ * R.op U = 1 ∧ R.op U * (R.op U)ᴴ = 1
  rw [← R.adj, ← R.mul, ← R.mul, inv_mul_cancel, mul_inv_cancel, R.one]
  exact ⟨rfl,rfl⟩

theorem System.character (R : System a) (ha : Antitone a) :
    R.rep.character = (unitaryRep (Partition.diagram a ha) d).character := by
  funext U
  obtain ⟨V,x,hx,h⟩ := UnitarySpectral.diagonalize_norm U
  let X : _root_.unitary (Mat d) := ⟨Matrix.diagonal x, diagonal_unitary x hx⟩
  have he : U = V * X * V⁻¹ := Subtype.ext h
  have ht : R.rep.character U = Matrix.trace (R.op U) := Matrix.trace_toLin'_eq _
  rw [ht, Character.character_diag _ (Partition.diagram_height _ _) U x V h,
    Partition.diagram_weight, he, R.mul, R.mul, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, ← R.mul, inv_mul_cancel, R.one, Matrix.one_mul]
  change Matrix.trace (R.op ⟨Matrix.diagonal x,diagonal_unitary x hx⟩) = _
  rw [R.diag x hx, Matrix.trace_diagonal, sum_value a ha]

set_option maxHeartbeats 600000 in
theorem System.equivalent (R : System a) (ha : Antitone a) :
    Nonempty (R.rep.Equiv (unitaryRep (Partition.diagram a ha) d)) :=
  CharacterIso.equiv_of_character _ _
    (CharacterIso.semisimple_of_unitary R.rep R.unitary)
    (CharacterIso.semisimple_of_unitary _ (letters_unitary (Partition.diagram a ha) d))
    (R.character ha)

theorem System.irreducible (R : System a) (ha : Antitone a) : R.rep.IsIrreducible := by
  obtain ⟨e⟩ := R.equivalent ha
  have := UnitaryIrrep.irreducible_height _ (Partition.diagram_height a ha)
  apply R.rep.irreducible_iff_isSimpleModule_asModule.mpr
  exact IsSimpleModule.congr (LinearEquiv.ofBijective
    ((Representation.IntertwiningMap.equivLinearMapAsModule _ _) e.toIntertwiningMap)
    e.toLinearEquiv.bijective)

end Representation

theorem restriction_component (hl : Antitone l) (R : System l) (m : ↥(below l))
    (U : unitary (Mat d)) (v : Rows l → ℂ) (t : Rows m.val) :
    R.rep (upperLeft d U) v (fill hl m t) =
      (block hl R m).rep U (fun w => v (fill hl m w)) t := by
  change (R.op (upperLeft d U) *ᵥ v) (fill hl m t) = _
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (Equiv.ofBijective _ (fill_bijective hl)),
    Fintype.sum_sigma, Finset.sum_eq_single m]
  · rfl
  · intro p _ hp
    exact Finset.sum_eq_zero fun C _ =>
      mul_eq_zero_of_left (block_zero hl R U m p (Ne.symm hp) t C) _
  · simp

theorem branch_inequivalent (hl : Antitone l) (R : System l) (m p : ↥(below l))
    (h : m ≠ p) : ¬ Nonempty ((block hl R m).rep.Equiv (block hl R p).rep) := by
  rintro ⟨f⟩
  obtain ⟨e⟩ := (block hl R m).equivalent (dominant_below hl m.property)
  obtain ⟨g⟩ := (block hl R p).equivalent (dominant_below hl p.property)
  have hh := weight_eq_of_equiv (Partition.diagram_height _ _) (Partition.diagram_height _ _)
    (e.symm.trans (f.trans g))
  rw [Partition.diagram_weight, Partition.diagram_weight] at hh
  exact h (Subtype.ext hh)

theorem canonical_entry (s : Shape k) (hd : height s ≤ d) (U : unitary (Mat d))
    (G H : SSYT s d) :
    (canonical s hd).op U (Character.rows G) (Character.rows H) = matrix s U.val G H := by
  have h (T : SSYT s d) : rowEquiv s hd (Character.rows T) = T :=
    (Equiv.ofBijective _ (Character.rows_bijective s hd)).symm_apply_apply T
  simp [canonical,h]

theorem canonical_action (s : Shape k) (hd : height s ≤ d) (U : unitary (Mat d))
    (G : SSYT s d) (v : SSYT s d → ℂ) :
    (canonical s hd).rep U (v ∘ rowEquiv s hd) (Character.rows G) = unitaryRep s d U v G := by
  change ((canonical s hd).op U *ᵥ _) _ = (matrix s U.val *ᵥ v) G
  rw [Matrix.mulVec,dotProduct,
    ← Equiv.sum_comp (Equiv.ofBijective _ (Character.rows_bijective s hd))]
  exact Finset.sum_congr rfl fun H _ => by
    change (canonical s hd).op U (Character.rows G) (Character.rows H) *
      v (rowEquiv s hd (Character.rows H)) = _
    rw [canonical_entry]
    exact congrArg (fun C => matrix s U.val G H * v C)
      ((Equiv.ofBijective _ (Character.rows_bijective s hd)).symm_apply_apply H)

/-- Iterating the explicit horizontal strip bijection labels the original
orthonormal tableau coordinates, without making any choices of intertwiners. -/
def chainRows : {d : ℕ} → (a : Fin d → ℕ) → Antitone a → Chain a ≃ Rows a
  | 0, _, _ =>
    { toFun := fun _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (funext fun i => Fin.elim0 i) }
  | _d+1, a, ha =>
    (Equiv.sigmaCongrRight fun m : ↥(below a) =>
      chainRows m.val (dominant_below ha m.property)).trans
      (Equiv.ofBijective _ (fill_bijective ha))

theorem chainRows_cons (hl : Antitone l) (m : ↥(below l)) (p : Chain m.val) :
    chainRows l hl ⟨m,p⟩ =
      fill hl m (chainRows m.val (dominant_below hl m.property) p) := by
  rw [chainRows]
  rfl

theorem chain_weight {a : Fin d → ℕ} (ha : Antitone a) (x : Fin d → ℂ) (c : Chain a) :
    value x (chainRows a ha c) = chainWeight a x c := by
  induction d with
  | zero => simp [value,chainWeight]
  | succ d ih =>
    obtain ⟨m,p⟩ := c
    rw [chainRows_cons, value_fill, ih]
    rfl

def gtLabels (s : Shape k) (hd : height s ≤ d) : Chain (shapeWeight s d) ≃ SSYT s d :=
  (chainRows _ (shapeWeight_antitone s d)).trans (rowEquiv s hd)

theorem chain_monomial (s : Shape k) (hd : height s ≤ d) (x : Fin d → ℂ)
    (c : Chain (shapeWeight s d)) :
    (∏ i, x i ^ weight (gtLabels s hd c) i) = chainWeight (shapeWeight s d) x c := by
  rw [← Character.rows_value _ hd]
  change value x (Character.rows (rowEquiv s hd _)) = _
  rw [rowEquiv_apply, chain_weight]

theorem gt_step (hl : Antitone l) (R : System l) (m : ↥(below l)) :
    (block hl R m).rep.IsIrreducible ∧
    Nonempty ((block hl R m).rep.Equiv
      (unitaryRep (Partition.diagram m.val (dominant_below hl m.property)) d)) ∧
    ∀ (U : unitary (Mat d)) (v : Rows l → ℂ) (c : Chain m.val),
      R.rep (upperLeft d U) v (chainRows l hl ⟨m,c⟩) =
        (block hl R m).rep U (fun w => v (fill hl m w))
          (chainRows m.val (dominant_below hl m.property) c) := by
  refine ⟨(block hl R m).irreducible (dominant_below hl m.property),
    (block hl R m).equivalent (dominant_below hl m.property),?_⟩
  intro U v c
  rw [chainRows_cons, restriction_component]

theorem canonical_step (s : Shape k) (hd : height s ≤ d+1) (m : Children s d)
    (U : unitary (Mat d)) (v : SSYT s (d+1) → ℂ) (c : Chain m.val) :
    unitaryRep s (d+1) (upperLeft d U) v (gtLabels s hd ⟨m,c⟩) =
      (block (shapeWeight_antitone s _) (canonical s hd) m).rep U
        (fun t => v (rowEquiv s hd (fill (shapeWeight_antitone s _) m t)))
        (chainRows m.val (dominant_below (shapeWeight_antitone s _) m.property) c) := by
  rw [← canonical_action s hd]
  change (canonical s hd).rep (upperLeft d U) _
    (Character.rows (rowEquiv s hd _)) = _
  rw [rowEquiv_apply]
  exact (gt_step _ (canonical s hd) m).2.2 U _ c

end FourierSchur.CanonicalGT

end
end
