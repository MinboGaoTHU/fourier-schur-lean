import Reference.RepresentationTheory.CharacterIsomorphism
import Reference.Foundations.RegisterBlocks
import Reference.RepresentationTheory.ExteriorRepresentation
import Reference.Foundations.GateBounds

-- Unitary Branching
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    extend U i.castSucc j.castSucc = U i j := by sorry

theorem extend_diagonal (x : Fin d → ℂ) :
    extend (Matrix.diagonal x) = Matrix.diagonal (Fin.snoc x 1) := by sorry

theorem extend_one (d : ℕ) : extend (1 : Mat d) = 1 := by sorry

theorem extend_mul (U V : Mat d) : extend (U * V) = extend U * extend V := by sorry

theorem extend_adjoint (U : Mat d) : extend Uᴴ = (extend U)ᴴ := by sorry

theorem extend_unitary (U : unitary (Mat d)) : extend U.val ∈ unitary (Mat (d+1)) := by sorry

def upperLeft (d : ℕ) : unitary (Mat d) →* unitary (Mat (d+1)) where
  toFun U := ⟨extend U.val, extend_unitary U⟩
  map_one' := Subtype.ext (extend_one d)
  map_mul' U V := Subtype.ext (extend_mul U.val V.val)

theorem upperLeft_injective (d : ℕ) : Function.Injective (upperLeft d) := by sorry

def restriction (s : Shape k) (d : ℕ) : Rep (unitary (Mat d)) (SSYT s (d+1)) :=
  (unitaryRep s (d+1)).comp (upperLeft d)

theorem letters_unitary (s : Shape k) (d : ℕ) : IsUnitary (unitaryRep s d) := by sorry

theorem restriction_unitary (s : Shape k) (d : ℕ) : IsUnitary (restriction s d) := by sorry

abbrev Children (s : Shape k) (d : ℕ) := ↥(below (shapeWeight s (d+1)))

variable {s : Shape k} {t : Shape n}

def child (m : Children s d) : Shape (∑ i, m.val i) :=
  Partition.diagram m.val (dominant_below (shapeWeight_antitone s _) m.property)

theorem child_height (m : Children s d) : height (child m) ≤ d := by sorry

theorem child_weight (m : Children s d) : shapeWeight (child m) d = m.val := by sorry

theorem child_irreducible (m : Children s d) :
    (unitaryRep (child m) d).IsIrreducible := by sorry

def branches (s : Shape k) (d : ℕ) :
    Rep (unitary (Mat d)) (Σ m : Children s d, SSYT (child m) d) :=
  sumRep fun m : Children s d => unitaryRep (child m) d

theorem branches_unitary (s : Shape k) (d : ℕ) : IsUnitary (branches s d) := by sorry

theorem restrict_character (s : Shape k) (hd : height s ≤ d+1) :
    (restriction s d).character = (branches s d).character := by sorry

theorem transport_highest (hd : height s ≤ d)
    (f : (unitaryRep s d).Equiv (unitaryRep t d)) :
    ∃ G : SSYT t d, weight G = shapeWeight s d := by sorry

theorem weight_eq_of_equiv (hs : height s ≤ d) (ht : height t ≤ d)
    (f : (unitaryRep s d).Equiv (unitaryRep t d)) :
    shapeWeight s d = shapeWeight t d := by sorry

theorem multiplicity_one (m p : Children s d) (h : m ≠ p) :
    ¬ Nonempty ((unitaryRep (child m) d).Equiv (unitaryRep (child p) d)) := by sorry

theorem branching (s : Shape k) (hd : height s ≤ d+1) :
    Nonempty ((restriction s d).Equiv (branches s d)) := by sorry

theorem unitary_branching (s : Shape k) (hd : height s ≤ d+1) :
    (unitaryRep s (d+1)).IsIrreducible ∧
    Nonempty ((restriction s d).Equiv (branches s d)) ∧
    (∀ m : Children s d, (unitaryRep (child m) d).IsIrreducible ∧
      shapeWeight (child m) d = m.val) ∧
    (∀ m p : Children s d, m ≠ p →
      ¬ Nonempty ((unitaryRep (child m) d).Equiv (unitaryRep (child p) d))) := by sorry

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
      fill (shapeWeight_antitone s _) m (childRows m G) := by sorry

theorem join_cut (s : Shape k) (hd : height s ≤ d+1) (m : Children s d)
    (G : SSYT (child m) d) : cut (Character.rows (join s hd ⟨m,G⟩)) = m.val := by sorry

def firstStep (s : Shape k) (hd : height s ≤ d+1) :
    (restriction s d).Equiv (branches s d) :=
  (branching s hd).some

def component (s : Shape k) (hd : height s ≤ d+1) (m : Children s d)
    (v : SSYT s (d+1) → ℂ) : SSYT (child m) d → ℂ :=
  fun G => (firstStep s hd).toLinearEquiv v ⟨m,G⟩

theorem component_action (s : Shape k) (hd : height s ≤ d+1) (m : Children s d)
    (U : unitary (Mat d)) (v : SSYT s (d+1) → ℂ) :
    component s hd m (unitaryRep s (d+1) (upperLeft d U) v) =
      unitaryRep (child m) d U (component s hd m v) := by sorry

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
      coordinates d (child m) (child_height m) (component s hd m v) G := by sorry

theorem coordinates_action (s : Shape k) (hd : height s ≤ d+1) (m : Children s d)
    (G : SSYT (child m) d) (U : unitary (Mat d)) (v : SSYT s (d+1) → ℂ) :
    coordinates (d+1) s hd (unitaryRep s (d+1) (upperLeft d U) v) (join s hd ⟨m,G⟩) =
      coordinates d (child m) (child_height m)
        (unitaryRep (child m) d U (component s hd m v)) G := by sorry

def gtBasis (s : Shape k) (hd : height s ≤ d) :
    Module.Basis (SSYT s d) ℂ (SSYT s d → ℂ) :=
  (Pi.basisFun ℂ (SSYT s d)).map (coordinates d s hd).symm

theorem gtBasis_coordinates (s : Shape k) (hd : height s ≤ d) (G : SSYT s d) :
    coordinates d s hd (gtBasis s hd G) = e G := by sorry

end FourierSchur.UnitaryBranching

end
end

-- Canonical GT
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (he : R.rho s g T P ≠ 0) (c : Cell s) : m (T.val c) = m (P.val c) := by sorry

def amplitude (G : SSYT s d) (P : SYT s) (x : Word k d) : ℝ :=
  GateBounds.schurEntry (YoungForm.young k) (fun {_} => Canonical.vectors _) ⟨s,G,P⟩ x

theorem amplitude_support (G : SSYT s d) (P : SYT s) (x : Word k d)
    (q : Fin d → Fin n) (hq : Monotone q) (hx : Monotone (q ∘ x))
    (ha : amplitude G P x ≠ 0) (c : Cell s) : q (G.val c) = q (x (P.val c)) := by sorry

theorem amplitude_pos (G : SSYT s d) (P : SYT s) (hp : Refines G P) :
    0 < amplitude G P (letters G) := by sorry

def delta (x : Word k d) : Word k d → ℂ := Pi.single x 1

theorem delta_amplitude (G : SSYT s d) (P : SYT s) (x : Word k d) :
    Canonical.transform (delta x) ⟨s,G,P⟩ = (amplitude G P x : ℂ) := by sorry

theorem delta_off (G H : SSYT s d) (hne : H ≠ G) :
    Canonical.transform (delta (letters G)) ⟨s,H,standardize G⟩ = 0 := by sorry

theorem tensor_delta (U : Mat d) (x y : Word k d) :
    SlotBlocks.tensor k U (delta x) y = ∏ i, U (y i) (x i) := by sorry

def Preserves (q : Fin d → Fin n) (U : Mat d) : Prop :=
  ∀ i j, U i j ≠ 0 → q i = q j

theorem preserves_labels (q : Fin d → Fin n) (hq : Monotone q) (U : Mat d) (hu : Preserves q U)
    (H G : SSYT s d) (hg : matrix s U H G ≠ 0) (c : Cell s) :
    q (H.val c) = q (G.val c) := by sorry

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
    Character.rows (rowEquiv s hd t) = t := by sorry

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

theorem prolong_mono (q : Fin d → Fin n) (hq : Monotone q) : Monotone (prolong q) := by sorry

theorem prolong_preserves (q : Fin d → Fin n) (U : Mat d) (hu : Preserves q U) :
    Preserves (prolong q) (extend U) := by sorry

variable {l : Fin (d+1) → ℕ}

theorem block_zero (hl : Antitone l) (R : System l) (U : unitary (Mat d))
    (m p : ↥(below l)) (hm : m ≠ p) (A : Rows m.val) (B : Rows p.val) :
    R.op (upperLeft d U) (fill hl m A) (fill hl p B) = 0 := by sorry

theorem fill_injective (hl : Antitone l) (m : ↥(below l)) :
    Function.Injective (fill hl m) := by sorry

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

theorem System.unitary (R : System a) : UnitaryOperations.IsUnitary R.rep := by sorry

theorem System.character (R : System a) (ha : Antitone a) :
    R.rep.character = (unitaryRep (Partition.diagram a ha) d).character := by sorry

set_option maxHeartbeats 600000 in
theorem System.equivalent (R : System a) (ha : Antitone a) :
    Nonempty (R.rep.Equiv (unitaryRep (Partition.diagram a ha) d)) := by sorry

theorem System.irreducible (R : System a) (ha : Antitone a) : R.rep.IsIrreducible := by sorry

end Representation

theorem restriction_component (hl : Antitone l) (R : System l) (m : ↥(below l))
    (U : unitary (Mat d)) (v : Rows l → ℂ) (t : Rows m.val) :
    R.rep (upperLeft d U) v (fill hl m t) =
      (block hl R m).rep U (fun w => v (fill hl m w)) t := by sorry

theorem branch_inequivalent (hl : Antitone l) (R : System l) (m p : ↥(below l))
    (h : m ≠ p) : ¬ Nonempty ((block hl R m).rep.Equiv (block hl R p).rep) := by sorry

theorem canonical_entry (s : Shape k) (hd : height s ≤ d) (U : unitary (Mat d))
    (G H : SSYT s d) :
    (canonical s hd).op U (Character.rows G) (Character.rows H) = matrix s U.val G H := by sorry

theorem canonical_action (s : Shape k) (hd : height s ≤ d) (U : unitary (Mat d))
    (G : SSYT s d) (v : SSYT s d → ℂ) :
    (canonical s hd).rep U (v ∘ rowEquiv s hd) (Character.rows G) = unitaryRep s d U v G := by sorry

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
      fill hl m (chainRows m.val (dominant_below hl m.property) p) := by sorry

theorem chain_weight {a : Fin d → ℕ} (ha : Antitone a) (x : Fin d → ℂ) (c : Chain a) :
    value x (chainRows a ha c) = chainWeight a x c := by sorry

def gtLabels (s : Shape k) (hd : height s ≤ d) : Chain (shapeWeight s d) ≃ SSYT s d :=
  (chainRows _ (shapeWeight_antitone s d)).trans (rowEquiv s hd)

theorem chain_monomial (s : Shape k) (hd : height s ≤ d) (x : Fin d → ℂ)
    (c : Chain (shapeWeight s d)) :
    (∏ i, x i ^ weight (gtLabels s hd c) i) = chainWeight (shapeWeight s d) x c := by sorry

theorem gt_step (hl : Antitone l) (R : System l) (m : ↥(below l)) :
    (block hl R m).rep.IsIrreducible ∧
    Nonempty ((block hl R m).rep.Equiv
      (unitaryRep (Partition.diagram m.val (dominant_below hl m.property)) d)) ∧
    ∀ (U : unitary (Mat d)) (v : Rows l → ℂ) (c : Chain m.val),
      R.rep (upperLeft d U) v (chainRows l hl ⟨m,c⟩) =
        (block hl R m).rep U (fun w => v (fill hl m w))
          (chainRows m.val (dominant_below hl m.property) c) := by sorry

theorem canonical_step (s : Shape k) (hd : height s ≤ d+1) (m : Children s d)
    (U : unitary (Mat d)) (v : SSYT s (d+1) → ℂ) (c : Chain m.val) :
    unitaryRep s (d+1) (upperLeft d U) v (gtLabels s hd ⟨m,c⟩) =
      (block (shapeWeight_antitone s _) (canonical s hd) m).rep U
        (fun t => v (rowEquiv s hd (fill (shapeWeight_antitone s _) m t)))
        (chainRows m.val (dominant_below (shapeWeight_antitone s _) m.property) c) := by sorry

end FourierSchur.CanonicalGT

end
end
