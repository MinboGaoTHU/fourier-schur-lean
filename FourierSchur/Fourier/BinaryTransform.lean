import FourierSchur.Synthesis.DenseLibrary
import FourierSchur.Foundations.CircuitModel
import FourierSchur.Foundations.ErrorBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import FourierSchur.QueryCircuits.QueryKeyBase
import FourierSchur.RepresentationTheory.RowCut
import Mathlib.Combinatorics.SetFamily.FourFunctions
import FourierSchur.Fourier.DiscreteKernel
import FourierSchur.CircuitPrimitives.CFourBlocks
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Logic.Equiv.Fin.Basic
set_option Elab.async true

-- Binary QFT
section

/-! # A.8. Exact binary Fourier circuits

Bits are little endian. The induction works inside any larger register, with
arbitrary input and output wire orders on the same subset. Swaps used to put
the output in order are charged as ordinary two-qubit gates. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open FourierSchur.Model
open scoped Real ComplexConjugate
namespace FourierSchur.BinaryQFT

variable {p n k : ℕ}

def number : {p : ℕ} → Bits p → ℕ
  | 0, _ => 0
  | p+1, x => 2 * number (fun i : Fin p => x i.succ) + (x 0).toNat

theorem number_lt (x : Bits p) : number x < 2^p := by
  induction p with
  | zero => simp [number]
  | succ p ih =>
    specialize ih (fun i => x i.succ)
    rw [number, pow_succ]
    cases x 0 <;> simp <;> omega

theorem number_cons (x : Bits (p+1)) :
    number x = 2 * number (fun i : Fin p => x i.succ) + (x 0).toNat := by rfl

theorem number_snoc (x : Bits (p+1)) :
    number x = number (fun i : Fin p => x i.castSucc) + 2^p * (x (Fin.last p)).toNat := by
  induction p with
  | zero => simp [number]
  | succ p ih =>
    rw [number_cons, ih (fun i => x i.succ), number_cons (fun i : Fin (p+1) => x i.castSucc)]
    simp only [Fin.succ_last, Fin.castSucc_zero, Fin.castSucc_succ]
    ring

theorem number_injective (p : ℕ) : Function.Injective (number (p := p)) := by
  induction p with
  | zero => exact fun x y _ => Subsingleton.elim _ _
  | succ p ih =>
    intro x y h
    rw [number, number] at h
    have ht : number (fun i : Fin p => x i.succ) = number (fun i : Fin p => y i.succ) := by
      cases hx : x 0 <;> cases hy : y 0 <;> simp [hx, hy] at h <;> omega
    funext i
    refine Fin.cases ?_ (fun j => congrFun (ih ht) j) i
    cases hx : x 0 <;> cases hy : y 0 <;> simp [hx, hy] at h ⊢ <;> omega

def label (p : ℕ) : Bits p ≃ ZMod (2^p) :=
  Equiv.ofBijective (fun x => (number x : ZMod (2^p))) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro x y e
      have h := congrArg ZMod.val e
      simp only [ZMod.val_natCast_of_lt (number_lt _)] at h
      exact number_injective p h
    · simp [Bits, ZMod.card])

theorem label_val (x : Bits p) : (label p x).val = number x :=
  ZMod.val_natCast_of_lt (number_lt x)

section Local

/-- Ordered active wires determine the gate exactly, by Model.extend_eq_of_active. -/
def auxCount (w : Fin k ↪ Fin n) := (layout_exists w).choose

def localLayout (w : Fin k ↪ Fin n) : Layout n k (auxCount w) :=
  (layout_exists w).choose_spec.choose

theorem layout_active (w : Fin k ↪ Fin n) (i : Fin k) :
    localLayout w (.inl i) = w i := (layout_exists w).choose_spec.choose_spec i

def localGate (w : Fin k ↪ Fin n) (h : k = 1 ∨ k = 2) (u : UnitaryOn k) : Gate n :=
  ⟨k,h,auxCount w,localLayout w,u⟩

def slice (w : Fin k ↪ Fin n) (ψ : Space n) (x : Bits n) : Space k :=
  split (localLayout w) ψ (splitBits (localLayout w) x).1

theorem localGate_apply (w : Fin k ↪ Fin n) (h : k = 1 ∨ k = 2) (u : UnitaryOn k)
    (ψ : Space n) (x : Bits n) :
    (localGate w h u).act ψ x = u (slice w ψ x) (x ∘ w) := by
  have e : (splitBits (localLayout w) x).2 = x ∘ w := by
    funext i
    rw [splitBits_active, layout_active]
    rfl
  change extend (localLayout w) u ψ x = _
  rw [extend_apply, e]
  rfl

theorem slice_self (w : Fin k ↪ Fin n) (ψ : Space n) (x : Bits n) :
    slice w ψ x (x ∘ w) = ψ x := by
  have e : (splitBits (localLayout w) x).2 = x ∘ w := by
    funext i
    rw [splitBits_active, layout_active]
    rfl
  rw [← e, slice, split_apply]
  simp

def oneWire (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩

def pair (i j : Fin n) (h : i ≠ j) : Fin 2 ↪ Fin n :=
  ⟨![i,j], by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp [h, h.symm] at e ⊢⟩

def oneBit (b : Bool) : Bits 1 := fun _ => b

theorem slice_one (i : Fin n) (ψ : Space n) (x : Bits n) (b : Bool) :
    slice (oneWire i) ψ x (oneBit b) = ψ (Function.update x i b) := by
  let w := oneWire i
  let e := localLayout w
  change ψ (overwrite e x (oneBit b)) = _
  refine congrArg (fun t : Bits n => ψ t) ?_
  funext j
  obtain ⟨r, rfl⟩ := e.surjective j
  cases r with
  | inl a =>
    rw [overwrite_active, show e (.inl a) = i from layout_active w a, Function.update_self]
    rfl
  | inr a =>
    have h : e (.inr a) ≠ i := by
      intro he
      have := e.injective (he.trans (show e (.inl 0) = i from layout_active w 0).symm)
      contradiction
    rw [overwrite_inactive, Function.update_of_ne h]

/-- A diagonal gate using real radian angles, including its absolute phase. -/
def diag (θ : Bits k → ℝ) : UnitaryOn k where
  toFun ψ := WithLp.toLp 2 (fun b => Complex.exp (θ b * Complex.I) * ψ b)
  invFun ψ := WithLp.toLp 2 (fun b => Complex.exp (-(θ b * Complex.I)) * ψ b)
  left_inv ψ := by
    apply PiLp.ext; intro b
    change Complex.exp (-(θ b * Complex.I)) * (Complex.exp (θ b * Complex.I) * ψ b) = ψ b
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  right_inv ψ := by
    apply PiLp.ext; intro b
    change Complex.exp (θ b * Complex.I) * (Complex.exp (-(θ b * Complex.I)) * ψ b) = ψ b
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  map_add' a b := by
    apply PiLp.ext; intro i
    exact mul_add _ (a i) (b i)
  map_smul' c a := by
    apply PiLp.ext; intro i
    change Complex.exp (θ i * Complex.I) * (c * a i) = c * (Complex.exp (θ i * Complex.I) * a i)
    ring
  norm_map' ψ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro i _
    change ‖Complex.exp (θ i * Complex.I) * ψ i‖ ^ 2 = ‖ψ i‖ ^ 2
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem diag_apply (w : Fin k ↪ Fin n) (h : k = 1 ∨ k = 2) (θ : Bits k → ℝ)
    (ψ : Space n) (x : Bits n) :
    (localGate w h (diag θ)).act ψ x = Complex.exp (θ (x ∘ w) * Complex.I) * ψ x := by
  rw [localGate_apply]
  change Complex.exp (θ (x ∘ w) * Complex.I) * slice w ψ x (x ∘ w) = _
  rw [slice_self]

def bitEquiv : Bool ≃ Bits 1 where
  toFun := oneBit
  invFun x := x 0
  left_inv b := rfl
  right_inv x := by funext i; have e : i = 0 := Subsingleton.elim _ _; subst i; rfl

theorem one_norm (ψ : Space 1) :
    ‖ψ‖^2 = ‖ψ (oneBit false)‖^2 + ‖ψ (oneBit true)‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, ← Equiv.sum_comp bitEquiv, Fintype.sum_bool]
  exact add_comm _ _

def hAct (ψ : Space 1) : Space 1 :=
  WithLp.toLp 2 (fun b => (ψ (oneBit false) + (-1:ℂ)^(b 0).toNat * ψ (oneBit true)) /
    (Real.sqrt 2 : ℂ))

theorem hAct_at (ψ : Space 1) (b : Bits 1) :
    hAct ψ b = (ψ (oneBit false) + (-1:ℂ)^(b 0).toNat * ψ (oneBit true)) /
      (Real.sqrt 2 : ℂ) := by rfl

theorem hAct_twice (ψ : Space 1) : hAct (hAct ψ) = ψ := by
  have he : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt 2 ≠ 0 by positivity)
  apply PiLp.ext
  intro i
  obtain ⟨b,rfl⟩ := bitEquiv.surjective i
  change hAct (hAct ψ) (oneBit b) = ψ (oneBit b)
  cases b <;> simp only [hAct_at, oneBit, Bool.toNat_false, Bool.toNat_true, pow_zero,
    pow_one, one_mul, neg_one_mul] <;> field_simp <;> rw [he] <;> ring

def hadamard : UnitaryOn 1 where
  toFun := hAct
  invFun := hAct
  left_inv := hAct_twice
  right_inv := hAct_twice
  map_add' a b := by
    apply PiLp.ext; intro i
    simp only [hAct_at, PiLp.add_apply]
    ring
  map_smul' c a := by
    apply PiLp.ext; intro i
    simp only [hAct_at, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  norm_map' ψ := by
    change ‖hAct ψ‖ = ‖ψ‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [one_norm, one_norm]
    simp only [hAct_at, oneBit, Bool.toNat_false, Bool.toNat_true, pow_zero,
      pow_one, one_mul, neg_one_mul, ← sub_eq_add_neg, norm_div, div_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [← add_div, parallelogram_law_with_norm ℂ]
    ring

def hGate (i : Fin n) : Gate n := localGate (oneWire i) (.inl rfl) hadamard

theorem hadamard_sparse (i : Fin n) (ψ : Space n) (x : Bits n) (b : Bool)
    (h : ∀ z : Bits n, z i ≠ b → ψ z = 0) :
    (hGate i).act ψ x = ψ (Function.update x i b) *
      ((-1:ℂ)^(b.toNat * (x i).toNat) / Real.sqrt 2) := by
  rw [hGate, localGate_apply]
  change hAct (slice (oneWire i) ψ x) (x ∘ oneWire i) = _
  rw [hAct_at, slice_one, slice_one]
  change (ψ (Function.update x i false) + (-1:ℂ)^(x i).toNat * ψ (Function.update x i true)) /
    (Real.sqrt 2 : ℂ) = _
  cases b
  · rw [h _ (by simp : Function.update x i true i ≠ false)]
    simp [div_eq_mul_inv]
  · rw [h _ (by simp : Function.update x i false i ≠ true)]
    simp
    ring

end Local

section Wiring

def switch : UnitaryOn 2 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.arrowCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl Bool))

theorem switch_at (ψ : Space 2) (x : Bits 2) :
    switch ψ x = ψ (x ∘ Equiv.swap 0 1) := by rfl

def switchWires (i j : Fin n) : Circuit n :=
  if h : i = j then [] else [localGate (pair i j h) (.inr rfl) switch]

theorem switch_cost (i j : Fin n) : (switchWires i j).length ≤ 1 := by
  unfold switchWires
  split <;> simp

theorem switch_apply (i j : Fin n) (ψ : Space n) (x : Bits n) :
    run (switchWires i j) ψ x = ψ (x ∘ Equiv.swap i j) := by
  unfold switchWires
  split
  · subst j; rw [Equiv.swap_self]; rfl
  next h =>
    let w := pair i j h
    let e := localLayout w
    change (localGate w (.inr rfl) switch).act ψ x = _
    rw [localGate_apply, switch_at]
    change ψ (overwrite e x (x ∘ w ∘ Equiv.swap 0 1)) = _
    refine congrArg (fun t : Bits n => ψ t) ?_
    funext l
    obtain ⟨a,rfl⟩ := e.surjective l
    have h₀ : e (.inl 0) = i := layout_active w 0
    have h₁ : e (.inl 1) = j := layout_active w 1
    cases a with
    | inl a =>
      rw [overwrite_active]
      fin_cases a
      · change x (w (Equiv.swap 0 1 0)) = x (Equiv.swap i j (e (.inl 0)))
        rw [Equiv.swap_apply_left, h₀, Equiv.swap_apply_left]
        rfl
      · change x (w (Equiv.swap 0 1 1)) = x (Equiv.swap i j (e (.inl 1)))
        rw [Equiv.swap_apply_right, h₁, Equiv.swap_apply_right]
        rfl
    | inr a =>
      have hi : e (.inr a) ≠ i := by
        intro hi; cases e.injective (hi.trans h₀.symm)
      have hj : e (.inr a) ≠ j := by
        intro hj; cases e.injective (hj.trans h₁.symm)
      rw [overwrite_inactive, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hi hj]

def tail (w : Fin (p+1) ↪ Fin n) : Fin p ↪ Fin n := (Fin.succEmb p).trans w

theorem tail_at (w : Fin (p+1) ↪ Fin n) (i : Fin p) : tail w i = w i.succ := by rfl

theorem tail_ne (w : Fin (p+1) ↪ Fin n) (i : Fin p) : tail w i ≠ w 0 :=
  fun h => Fin.succ_ne_zero i (w.injective h)

def upper (w v : Fin (p+1) ↪ Fin n) : Fin p ↪ Fin n :=
  (Fin.castSuccEmb.trans v).trans (Equiv.swap (w 0) (v (Fin.last p))).toEmbedding

theorem upper_at (w v : Fin (p+1) ↪ Fin n) (i : Fin p) :
    upper w v i = Equiv.swap (w 0) (v (Fin.last p)) (v i.castSucc) := by rfl

theorem upper_ne (w v : Fin (p+1) ↪ Fin n) (i : Fin p) : upper w v i ≠ w 0 := by
  rw [upper_at]
  intro e
  have h := (Equiv.swap (w 0) (v (Fin.last p))).injective
    (e.trans (Equiv.swap_apply_right (w 0) (v (Fin.last p))).symm)
  exact (Fin.castSucc_lt_last i).ne (v.injective h)

theorem tail_range (w : Fin (p+1) ↪ Fin n) (t : Fin n) :
    t ∈ Set.range (tail w) ↔ t ∈ Set.range w ∧ t ≠ w 0 := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨i.succ,rfl⟩, tail_ne _ _⟩
  · rintro ⟨⟨i,rfl⟩,h⟩
    cases i using Fin.cases with
    | zero => exact (h rfl).elim
    | succ i => exact ⟨i,rfl⟩

theorem upper_range (w v : Fin (p+1) ↪ Fin n) (hr : Set.range w = Set.range v) :
    Set.range (tail w) = Set.range (upper w v) := by
  let s := Equiv.swap (w 0) (v (Fin.last p))
  have hs (t : Fin n) (ht : t ∈ Set.range v) : s t ∈ Set.range v := by
    by_cases h₀ : t = w 0
    · subst t; rw [show s (w 0) = v (Fin.last p) from Equiv.swap_apply_left _ _]
      exact Set.mem_range_self _
    by_cases h₁ : t = v (Fin.last p)
    · subst t; rw [show s (v (Fin.last p)) = w 0 from Equiv.swap_apply_right _ _, ← hr]
      exact Set.mem_range_self _
    exact (show s t = t from Equiv.swap_apply_of_ne_of_ne h₀ h₁).symm ▸ ht
  ext t
  rw [tail_range, hr]
  constructor
  · rintro ⟨ht,hne⟩
    obtain ⟨i,hi⟩ := hs t ht
    cases i using Fin.lastCases with
    | last =>
      have h := congrArg s hi
      change Equiv.swap (w 0) (v (Fin.last p)) (v (Fin.last p)) =
        Equiv.swap (w 0) (v (Fin.last p)) (Equiv.swap (w 0) (v (Fin.last p)) t) at h
      rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at h
      exact (hne h.symm).elim
    | cast i =>
      refine ⟨i, ?_⟩
      rw [upper_at, hi]
      exact Equiv.swap_apply_self _ _ _
  · rintro ⟨i,rfl⟩
    exact ⟨hs (v i.castSucc) (Set.mem_range_self i.castSucc), upper_ne _ _ _⟩

/-- All wires outside the active register have unchanged values. -/
def Outside (w : Fin p ↪ Fin n) (x y : Bits n) : Prop :=
  ∀ t, t ∉ Set.range w → x t = y t

def beforeH (w v : Fin (p+1) ↪ Fin n) (x y : Bits n) : Bits n :=
  Function.update (y ∘ Equiv.swap (w 0) (v (Fin.last p))) (w 0) (x (w 0))

theorem beforeH_at (w v : Fin (p+1) ↪ Fin n) (x y : Bits n) :
    beforeH w v x y ∘ upper w v = fun i => y (v i.castSucc) := by
  funext i
  rw [Function.comp_apply, beforeH, Function.update_of_ne (upper_ne w v i),
    Function.comp_apply, upper_at, Equiv.swap_apply_self]

theorem outside_iff (w v : Fin (p+1) ↪ Fin n) (hr : Set.range w = Set.range v)
    (x y : Bits n) :
    Outside (tail w) x (beforeH w v x y) ↔ Outside w x y := by
  have h (t : Fin n) (ht : t ∉ Set.range w) : beforeH w v x y t = y t := by
    have h₀ : t ≠ w 0 := fun e => ht ⟨0,e.symm⟩
    have h₁ : t ≠ v (Fin.last p) := by
      rw [hr] at ht
      exact fun e => ht ⟨_,e.symm⟩
    rw [beforeH, Function.update_of_ne h₀, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne h₀ h₁]
  constructor
  · intro e t ht
    rw [← h t ht]
    exact e t (fun hu => ht ((tail_range _ _).mp hu).1)
  · intro e t ht
    by_cases ht' : t = w 0
    · subst t; simp [beforeH]
    have ho : t ∉ Set.range w := fun hh => ht ((tail_range _ _).mpr ⟨hh,ht'⟩)
    exact (e t ho).trans (h t ho).symm

end Wiring

section Forward

theorem descend (a : Fin n) (w : Fin (p+1) ↪ Fin n) (h : ∀ i, w i ≠ a) :
    ∀ i, tail w i ≠ a := by
  exact fun i => h i.succ

/-- Stage of the Fourier transform controlled by a retained input bit.
Each iteration addresses one distinct output bit. -/
def phaseRow (a : Fin n) : {p : ℕ} → (w : Fin p ↪ Fin n) → (∀ i, w i ≠ a) → Circuit n
  | 0, _, _ => []
  | p+1, w, h =>
    localGate (pair a (w 0) (h 0).symm) (.inr rfl)
      (diag fun x => 2 * π * (x 0).toNat * (x 1).toNat / 2^(p+2)) ::
      phaseRow a (tail w) (descend a w h)

theorem phaseRow_cost (a : Fin n) (w : Fin p ↪ Fin n) (h : ∀ i, w i ≠ a) :
    (phaseRow a w h).length = p := by
  induction p with
  | zero => rfl
  | succ p ih => rw [phaseRow, List.length_cons, ih]

theorem phaseRow_apply (a : Fin n) (w : Fin p ↪ Fin n) (h : ∀ i, w i ≠ a)
    (ψ : Space n) (x : Bits n) :
    run (phaseRow a w h) ψ x =
      ψ x * Errors.twiddle p (x a).toNat (number (x ∘ w)) := by
  induction p generalizing ψ with
  | zero => simp [phaseRow, run, Errors.twiddle]
  | succ p ih =>
    rw [phaseRow, run, LinearIsometryEquiv.trans_apply, ih, diag_apply, Errors.twiddle]
    have e : number (x ∘ w) = 2 * number (x ∘ tail w) + (x (w 0)).toNat := rfl
    have he : number (x ∘ w) % 2 = (x (w 0)).toNat := by
      have hb := (x (w 0)).toNat_lt
      omega
    have hd : number (x ∘ w) / 2 = number (x ∘ tail w) := by
      have hb := (x (w 0)).toNat_lt
      omega
    rw [he,hd]
    have hphase :
        Complex.exp (↑(2 * π * (x a).toNat * (x (w 0)).toNat / 2^(p+2) : ℝ) * Complex.I) =
        Errors.phase (p+2) (x a).toNat (x (w 0)).toNat := by
      rw [Errors.phase]
      push_cast
      ring_nf
    change Complex.exp (↑(2 * π * (x a).toNat * (x (w 0)).toNat / 2^(p+2) : ℝ) * Complex.I) *
      ψ x * Errors.twiddle p (x a).toNat (number (x ∘ tail w)) = _
    rw [hphase]
    ring

/-- The inner output avoids the low input wire. This wire can therefore
be kept intact until the row of controlled phases is finished. -/
def compile : {p : ℕ} → (Fin p ↪ Fin n) → (Fin p ↪ Fin n) → Circuit n
  | 0, _, _ => []
  | p+1, w, v =>
    ((compile (tail w) (upper w v) ++ phaseRow (w 0) (upper w v) (upper_ne w v)) ++
      [hGate (w 0)]) ++ switchWires (w 0) (v (Fin.last p))

theorem compile_cost (w v : Fin p ↪ Fin n) : (compile w v).length ≤ p*(p+3)/2 := by
  induction p with
  | zero => simp [compile]
  | succ p ih =>
    rw [compile, List.length_append, List.length_append, List.length_append,
      phaseRow_cost, List.length_singleton]
    have h := ih (tail w) (upper w v)
    have hs := switch_cost (w 0) (v (Fin.last p))
    rw [show (p+1)*(p+1+3) = p*(p+3) + 2*(p+2) by ring]
    omega

open scoped Classical in
theorem compile_column (w v : Fin p ↪ Fin n) (hr : Set.range w = Set.range v)
    (x y : Bits n) :
    run (compile w v) (EuclideanSpace.single x 1) y =
      if Outside w x y then Errors.kernel p (number (x ∘ w)) (number (y ∘ v)) else 0 := by
  induction p generalizing y with
  | zero =>
    have e : Outside w x y ↔ y = x := by
      constructor
      · intro h
        funext i
        exact (h i (by simp)).symm
      · rintro rfl i _; rfl
    change EuclideanSpace.single x (1:ℂ) y = _
    simp [e, number, Errors.kernel, Errors.phase]
  | succ p ih =>
    let u := upper w v
    let t := tail w
    let ψ := run (compile t u) (EuclideanSpace.single x 1)
    let f := run (phaseRow (w 0) u (upper_ne w v)) ψ
    have ht := upper_range w v hr
    have eh (z : Bits n) :
        f z = (if Outside t x z then
          Errors.kernel p (number (x ∘ t)) (number (z ∘ u)) else 0) *
            Errors.twiddle p (z (w 0)).toNat (number (z ∘ u)) := by
      unfold f ψ
      rw [phaseRow_apply, ih t u ht]
    have hz (z : Bits n) (h : z (w 0) ≠ x (w 0)) : f z = 0 := by
      have hn : ¬ Outside t x z := by
        intro hu
        apply h
        exact (hu (w 0) (by rintro ⟨i,hi⟩; exact tail_ne w i hi)).symm
      rw [eh, if_neg hn, zero_mul]
    rw [compile, run_append, run_append, run_append, switch_apply]
    change (hGate (w 0)).act f (y ∘ Equiv.swap (w 0) (v (Fin.last p))) = _
    rw [hadamard_sparse _ _ _ (x (w 0)) hz, Function.comp_apply, Equiv.swap_apply_left]
    change f (beforeH w v x y) * _ = _
    rw [eh]
    have hb : beforeH w v x y (w 0) = x (w 0) := by simp [beforeH]
    rw [hb, show beforeH w v x y ∘ u = _ from beforeH_at w v x y,
      show Outside t x (beforeH w v x y) ↔ _ from outside_iff w v hr x y]
    split
    · rw [number_cons (x ∘ w), number_snoc (y ∘ v)]
      exact (Errors.kernel_succ p (number (x ∘ t)) (number (fun i : Fin p => y (v i.castSucc)))
        (x (w 0)).toNat (y (v (Fin.last p))).toNat (number_lt _)).symm
    · simp

def transform (p : ℕ) : Circuit p :=
  compile (Function.Embedding.refl _) (Function.Embedding.refl _)

theorem transform_cost (p : ℕ) : (transform p).length ≤ p^2 + p := by
  apply (compile_cost _ _).trans
  rw [show p*(p+3) = p^2 + 3*p by ring]
  have : p ≤ p^2 := by nlinarith
  omega

theorem transform_entry (x y : Bits p) :
    Generation.entry p (run (transform p)) y x = Errors.kernel p (number x) (number y) := by
  classical
  have h : Outside (Function.Embedding.refl (Fin p)) x y := by
    intro t ht
    exact (ht ⟨t,rfl⟩).elim
  rw [Generation.entry, transform, compile_column _ _ rfl, if_pos h]
  rfl

theorem inverse_entry (x y : Bits p) :
    Generation.entry p (run (dagger (transform p))) y x =
      Complex.exp (-(2 * (π:ℂ) * Complex.I * number x * number y / (2:ℂ)^p)) /
        (Real.sqrt 2 : ℂ)^p := by
  rw [run_dagger, Generation.entry_symm, transform_entry, Errors.kernel, Errors.phase, map_div₀,
    ← Complex.exp_conj]
  simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, map_natCast,
    map_ofNat]
  ring_nf

end Forward

section Payload

/-- Encode any complex superposition by the little-endian wire convention. -/
def encode (p : ℕ) (f : ZMod (2^p) → ℂ) : Space p :=
  WithLp.toLp 2 (fun x => f (label p x))

theorem encode_at (f : ZMod (2^p) → ℂ) (x : Bits p) :
    encode p f x = f (label p x) := by rfl

theorem sum_at {ι : Type} [Fintype ι] (v : ι → Space n) (x : Bits n) :
    (∑ i, v i) x = ∑ i, v i x :=
  map_sum (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Bits n => ℂ) x) v Finset.univ

theorem expansion (ψ : Space p) :
    ψ = ∑ x : Bits p, ψ x • EuclideanSpace.single x (1:ℂ) := by
  apply PiLp.ext
  intro y
  rw [sum_at]
  simp

theorem run_at (c : Circuit p) (ψ : Space p) (y : Bits p) :
    run c ψ y = ∑ x : Bits p, Generation.entry p (run c) y x * ψ x := by
  conv_lhs => rw [expansion ψ]
  rw [map_sum, sum_at]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
  rfl

theorem transform_apply (f : ZMod (2^p) → ℂ) :
    run (transform p) (encode p f) = encode p (Errors.positiveQFT p f) := by
  apply PiLp.ext
  intro y
  rw [run_at, encode_at, Errors.binary_kernel]
  apply Fintype.sum_equiv (label p)
  intro x
  rw [transform_entry, encode_at, label_val, label_val]

theorem inverse_apply (f : ZMod (2^p) → ℂ) :
    run (dagger (transform p)) (encode p f) = encode p (Errors.negativeQFT p f) := by
  rw [run_dagger, LinearIsometryEquiv.symm_apply_eq, transform_apply, (Errors.binary_inverse p f).2]

/-- A direct statement of A.8 for arbitrary input vectors. No ancillas. -/
theorem binary_qft (p : ℕ) :
    ∃ c : Circuit p, c.length ≤ p^2 + p ∧ (dagger c).length ≤ p^2 + p ∧
      ∀ f : ZMod (2^p) → ℂ, run c (encode p f) = encode p (Errors.positiveQFT p f) ∧
      run (dagger c) (encode p f) = encode p (Errors.negativeQFT p f) := by
  exact ⟨transform p, transform_cost p, (dagger_cost _).trans_le (transform_cost p),
    fun f => ⟨transform_apply f, inverse_apply f⟩⟩

end Payload

section Shift

def ramp : {p : ℕ} → (Fin p ↪ Fin n) → ℝ → Circuit n
  | 0, _, _ => []
  | _+1, w, a => localGate (oneWire (w 0)) (.inl rfl)
      (diag (fun b => a * (b 0).toNat)) :: ramp (tail w) (2*a)

theorem ramp_cost (w : Fin p ↪ Fin n) (a : ℝ) : (ramp w a).length = p := by
  induction p generalizing a with
  | zero => rfl
  | succ p ih => rw [ramp, List.length_cons, ih]

theorem ramp_apply (w : Fin p ↪ Fin n) (a : ℝ) (ψ : Space n) (x : Bits n) :
    run (ramp w a) ψ x = Complex.exp (↑(a * number (x ∘ w) : ℝ) * Complex.I) * ψ x := by
  induction p generalizing a ψ with
  | zero => simp [number, ramp, run]
  | succ p ih =>
    rw [ramp, run, LinearIsometryEquiv.trans_apply, ih, diag_apply]
    change Complex.exp (↑(2*a * number (x ∘ tail w) : ℝ) * Complex.I) *
      (Complex.exp (↑(a * (x (w 0)).toNat : ℝ) * Complex.I) * ψ x) = _
    rw [← mul_assoc, ← Complex.exp_add, show number (x ∘ w) =
      2 * number (x ∘ tail w) + (x (w 0)).toNat from rfl]
    push_cast
    ring_nf

/-- A phase affine in the entire integer and in its sign bit. -/
def adjustment (p : ℕ) (a b d : ℝ) : Circuit (p+1) :=
  ramp (Function.Embedding.refl _) a ++
  [localGate (oneWire (Fin.last p)) (.inl rfl) (diag (fun x => b*(x 0).toNat + d))]

theorem adjustment_cost (p : ℕ) (a b d : ℝ) : (adjustment p a b d).length = p+2 := by
  rw [adjustment, List.length_append, ramp_cost, List.length_singleton]

theorem adjustment_apply (p : ℕ) (a b d : ℝ) (ψ : Space (p+1)) (x : Bits (p+1)) :
    run (adjustment p a b d) ψ x =
      Complex.exp (↑(a * number x + b * (x (Fin.last p)).toNat + d : ℝ) * Complex.I) * ψ x := by
  rw [adjustment, run_append]
  rw [run, LinearIsometryEquiv.trans_apply]
  change (localGate (oneWire (Fin.last p)) (.inl rfl) (diag (fun z => b*(z 0).toNat + d))).act (run (ramp (Function.Embedding.refl _) a) ψ) x = _
  rw [diag_apply, ramp_apply, ← mul_assoc, ← Complex.exp_add]
  change Complex.exp (↑(b * (x (Fin.last p)).toNat + d : ℝ) * Complex.I +
    ↑(a * number x : ℝ) * Complex.I) * ψ x = _
  push_cast
  ring_nf

/-- A diagonal phase on a computational basis vector. -/
theorem diagonal_single (c : Circuit n) (a : Bits n → ℂ)
    (h : ∀ ψ x, run c ψ x = a x * ψ x) (x : Bits n) :
    run c (EuclideanSpace.single x 1) = a x • EuclideanSpace.single x 1 := by
  apply PiLp.ext
  intro y
  rw [h, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  by_cases hxy : y = x <;> simp [hxy]

theorem sandwich (l c r : Circuit n) (a b : Bits n → ℂ)
    (hl : ∀ ψ x, run l ψ x = a x * ψ x) (hr : ∀ ψ x, run r ψ x = b x * ψ x)
    (x y : Bits n) :
    Generation.entry n (run (l ++ c ++ r)) y x =
      b y * (a x * Generation.entry n (run c) y x) := by
  rw [Generation.entry, run_append, run_append, diagonal_single l a hl, hr,
    map_smul, PiLp.smul_apply, smul_eq_mul]
  rfl

end Shift

section Centering

/-- Center the axes at the integer midpoint. The gate on the sign wire
carries the global phase, which survives controlled use of this transform. -/
def centered (p : ℕ) : Circuit (p+1) :=
  adjustment p π 0 0 ++ transform (p+1) ++ adjustment p π 0 ((2:ℝ)^p * π)

theorem centered_cost (p : ℕ) : (centered p).length ≤ (p+1)^2 + 3*(p+1) + 2 := by
  rw [centered, List.length_append, List.length_append, adjustment_cost, adjustment_cost]
  have h := transform_cost (p+1)
  omega

theorem centered_entry (p : ℕ) (x y : Bits (p+1)) :
    Generation.entry (p+1) (run (centered p)) y x =
      Complex.exp (2 * (π:ℂ) * Complex.I * ((number x:ℂ) - 2^p) * ((number y:ℂ) - 2^p) /
        (2:ℂ)^(p+1)) / (Real.sqrt 2 : ℂ)^(p+1) := by
  have h (x : Bits (p+1)) (j : ℕ) :
      Complex.exp (↑(π * number x + 0 * (x (Fin.last p)).toNat + (j:ℝ) * π : ℝ) *
        Complex.I) = (-1:ℂ)^(number x) * (-1:ℂ)^j := by
    have e : ↑(π * number x + 0 * (x (Fin.last p)).toNat + (j:ℝ) * π : ℝ) * Complex.I =
        (number x:ℂ) * (π * Complex.I) + (j:ℂ) * (π * Complex.I) := by
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hl (ψ : Space (p+1)) (x : Bits (p+1)) :
      run (adjustment p π 0 0) ψ x = (-1:ℂ)^number x * ψ x := by
    rw [adjustment_apply]
    have hl := h x 0
    simp only [Nat.cast_zero, zero_mul, pow_zero, mul_one] at hl
    simpa only [zero_mul] using congrArg (fun z => z * ψ x) hl
  have hr (ψ : Space (p+1)) (x : Bits (p+1)) :
      run (adjustment p π 0 ((2:ℝ)^p * π)) ψ x =
        ((-1:ℂ)^number x * (-1:ℂ)^(2^p : ℕ)) * ψ x := by
    rw [adjustment_apply]
    have hr := h x (2^p)
    rw [Nat.cast_pow, Nat.cast_ofNat] at hr
    rw [hr]
  rw [centered, sandwich _ _ _ (fun x => (-1:ℂ)^number x)
    (fun x => (-1:ℂ)^number x * (-1:ℂ)^(2^p : ℕ)) hl hr,
    transform_entry, Errors.centered_kernel]
  ring

/-- The signed binary representatives in Appendix E differ by exactly
one period on the high half, detected by the final bit. -/
theorem signed_label (x : Bits (p+1)) :
    Grid.signed (label (p+1) x) =
      (number x : ℤ) - (2:ℤ)^(p+1) * (x (Fin.last p)).toNat := by
  rw [Grid.signed, label_val]
  have h := number_snoc x
  have ht := number_lt (fun i : Fin p => x i.castSucc)
  have hv : 2^(p+1) / 2 = (2:ℕ)^p := by rw [pow_succ]; omega
  rw [hv]
  cases e : x (Fin.last p)
  · simp only [e, Bool.toNat_false, mul_zero, add_zero] at h
    rw [if_pos (by omega)]
    simp
  · simp only [e, Bool.toNat_true, mul_one] at h
    rw [if_neg (by omega)]
    simp

/-- Physical half-cell correction for the signed grid of E.1. -/
def gridShift (p : ℕ) : Circuit (p+1) :=
  adjustment p (-π / 2^(p+1)) π (-π / (4 * 2^(p+1)))

theorem gridShift_apply (p : ℕ) (ψ : Space (p+1)) (x : Bits (p+1)) :
    run (gridShift p) ψ x = Grid.phase (label (p+1) x) * ψ x := by
  rw [gridShift, adjustment_apply, Grid.phase, signed_label]
  push_cast
  congr 4
  field_simp
  ring

theorem inverse_character (x y : Bits p) :
    Generation.entry p (run (dagger (transform p))) y x =
      (Real.sqrt (↑((2:ℕ)^p) : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-(label p y * label p x)) := by
  have he : -(label p y * label p x) =
      ((-((number y * number x : ℕ) : ℤ) : ℤ) : ZMod (2^p)) := by
    change -((↑(number y) : ZMod (2^p)) * ↑(number x)) = _
    push_cast
    rfl
  have hroot : Real.sqrt (↑((2:ℕ)^p) : ℝ) = (Real.sqrt 2)^p := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm p, pow_mul,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    push_cast
    rfl
  rw [inverse_entry, he, ZMod.stdAddChar_coe, hroot]
  push_cast
  ring_nf

def gridTransform (p : ℕ) : Circuit (p+1) :=
  gridShift p ++ dagger (transform (p+1)) ++ gridShift p

theorem grid_cost (p : ℕ) : (gridTransform p).length ≤ (p+1)^2 + 3*(p+1) + 2 := by
  rw [gridTransform, List.length_append, List.length_append, gridShift, adjustment_cost,
    dagger_cost]
  have h := transform_cost (p+1)
  omega

theorem grid_entry (p : ℕ) (x y : Bits (p+1)) :
    Generation.entry (p+1) (run (gridTransform p)) y x =
      Grid.gridDFT (label (p+1) y) (label (p+1) x) := by
  rw [gridTransform, sandwich _ _ _ (fun x => Grid.phase (label (p+1) x))
    (fun y => Grid.phase (label (p+1) y)) (gridShift_apply p) (gridShift_apply p),
    inverse_character, Grid.gridDFT_factor]
  ring

theorem grid_apply (p : ℕ) (f : ZMod (2^(p+1)) → ℂ) :
    run (gridTransform p) (encode (p+1) f) =
      encode (p+1) (fun i => ∑ j, Grid.gridDFT i j * f j) := by
  apply PiLp.ext
  intro y
  rw [run_at, encode_at]
  apply Fintype.sum_equiv (label (p+1))
  intro x
  rw [grid_entry, encode_at]

theorem grid_inverse_apply (p : ℕ) (f : ZMod (2^(p+1)) → ℂ) :
    run (dagger (gridTransform p)) (encode (p+1) f) =
      encode (p+1) (fun i => ∑ j, conj (Grid.gridDFT j i) * f j) := by
  apply PiLp.ext
  intro y
  rw [run_at, encode_at]
  apply Fintype.sum_equiv (label (p+1))
  intro x
  rw [run_dagger, Generation.entry_symm, grid_entry, encode_at]

theorem centered_qft (p : ℕ) :
    ∃ c : Circuit (p+1), c.length ≤ 6 * (p+1)^2 ∧ (dagger c).length ≤ 6 * (p+1)^2 ∧
      ∀ f : ZMod (2^(p+1)) → ℂ,
        run c (encode (p+1) f) = encode (p+1) (fun i => ∑ j, Grid.gridDFT i j * f j) ∧
        run (dagger c) (encode (p+1) f) =
          encode (p+1) (fun i => ∑ j, conj (Grid.gridDFT j i) * f j) := by
  have h := (grid_cost p).trans (show (p+1)^2 + 3*(p+1) + 2 ≤ 6 * (p+1)^2 by nlinarith)
  exact ⟨gridTransform p, h, (dagger_cost _).trans_le h,
    fun f => ⟨grid_apply p f, grid_inverse_apply p f⟩⟩

end Centering
end FourierSchur.BinaryQFT

end
end

-- SK Evaluate Core
section

/-! # A.6. Exact integer matrix products for evaluating a small circuit

Each coefficient consists of its real and imaginary integer numerators.
The scale of a product is the product of the two scales. This permits
one rounding operation per output coordinate after the last product.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKEvaluateCore
open Model Model.Generation

variable {n k a q : ℕ}

abbrev Gaussian := ℤ × ℤ

def value : Gaussian →+ ℂ where
  toFun z := ⟨z.1,z.2⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' := by intro x y; apply Complex.ext <;> simp

theorem value_re (x : Gaussian) : (value x).re = x.1 := rfl
theorem value_im (x : Gaussian) : (value x).im = x.2 := rfl

def mul (x y : Gaussian) : Gaussian :=
  (x.1*y.1 - x.2*y.2, x.1*y.2 + x.2*y.1)

theorem value_mul (x y : Gaussian) : value (mul x y) = value x * value y := by
  apply Complex.ext <;> simp [value_re,value_im,mul,Complex.mul_re,Complex.mul_im]

theorem entry_le (U : UnitaryOn n) (i j : Bits n) : ‖entry n U i j‖ ≤ 1 := by
  exact (PiLp.norm_apply_le (U (EuclideanSpace.single j 1)) i).trans_eq (by simp)

theorem entry_trans (U V : UnitaryOn n) (i j : Bits n) :
    entry n (U.trans V) i j = ∑ x, entry n V i x * entry n U x j := by
  have h (v : Space n) : v = ∑ x, v x • EuclideanSpace.single x (1 : ℂ) := by
    apply PiLp.ext
    intro a
    simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
  change V (U (EuclideanSpace.single j 1)) i = _
  rw [h (U _), map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [map_smul, PiLp.smul_apply, smul_eq_mul, entry, mul_comm]

def place (e : Layout n k a) (A : Numerators k) : Numerators n :=
  fun i j => if (splitBits e i).1 = (splitBits e j).1 then
    A (splitBits e i).2 (splitBits e j).2 else 0

theorem entry_extend (e : Layout n k a) (U : UnitaryOn k) (i j : Bits n) :
    entry n (extend e U) i j =
      if (splitBits e i).1 = (splitBits e j).1 then
        entry k U (splitBits e i).2 (splitBits e j).2 else 0 := by
  have h : split e (EuclideanSpace.single j 1) (splitBits e i).1 =
      if (splitBits e i).1 = (splitBits e j).1 then
        EuclideanSpace.single (splitBits e j).2 1 else 0 := by
    apply PiLp.ext
    intro b
    rw [split_apply]
    change (EuclideanSpace.single j (1:ℂ) : Space n) ((splitBits e).symm _) = _
    rw [show (EuclideanSpace.single j (1:ℂ) : Space n) = PiLp.single 2 j 1 from rfl,
      PiLp.single_apply]
    simp only [Equiv.symm_apply_eq]
    generalize splitBits e j = z
    rcases z with ⟨x,y⟩
    by_cases he : (splitBits e i).1 = x <;>
      simp [he, Sigma.mk.injEq, heq_eq_eq]
  rw [entry, extend_apply, h]
  split
  · rfl
  · simp

theorem accurate_place (e : Layout n k a) {U : UnitaryOn k} {A : Numerators k}
    (h : Accurate U A q) : Accurate (extend e U) (place e A) q := by
  intro i j
  rw [entry_extend, place]
  split
  · exact h _ _
  · simp [AccurateReal]

theorem accurate_bound {U : UnitaryOn n} {A : Numerators n} (h : Accurate U A q)
    (i j : Bits n) : ‖value (A i j) - entry n U i j * (2 : ℂ)^q‖ ≤ 2 := by
  rw [norm_sub_rev]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [show (2 : ℂ)^q = ((2 : ℝ)^q : ℝ) from by norm_cast]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add, value_re, value_im]
  exact (add_le_add (h i j).1 (h i j).2).trans_eq (by norm_num)

theorem small {n : ℕ} (hn : n ≤ 3) : Fintype.card (Bits n) ≤ 8 := by
  simp only [Bits, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans (by decide)

/-- Materialize the whole square table once at each recursive step. -/
def cache (A : Numerators n) : Numerators n :=
  let e := Fintype.equivFin (Bits n × Bits n)
  let t := List.ofFn fun z => A (e.symm z).1 (e.symm z).2
  fun i j => t[(e (i,j)).val]'(by simpa only [t,List.length_ofFn] using (e (i,j)).isLt)

theorem cache_eq (A : Numerators n) : cache A = A := by
  funext i j
  simp [cache]

def multiply (A B : Numerators n) : Numerators n :=
  fun i j => ∑ x, mul (A i x) (B x j)

abbrev Source (n : ℕ) := ∀ g : Gate n, ℕ → Numerators g.active

def raw (num : Source n) (q : ℕ) : Circuit n → Numerators n
  | [] => fun i j => if i = j then (2^q,0) else 0
  | g :: C => cache (multiply (raw num q C) (place g.wires (num g q)))

theorem raw_cons (num : Source n) (q : ℕ) (g : Gate n) (C : Circuit n) (i j : Bits n) :
    value (raw num q (g :: C) i j) =
      ∑ x, value (raw num q C i x) * value (place g.wires (num g q) x j) := by
  rw [raw, cache_eq, multiply, map_sum]
  simp only [value_mul]

theorem norm_pow (q : ℕ) : ‖(2:ℂ)^q‖ = (2:ℝ)^q := by simp

theorem product_error (A B a b : ℂ) (q m : ℕ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hA : ‖A - a * (2:ℂ)^(q*(m+1))‖ ≤ (2:ℝ)^((q+6)*m))
    (hB : ‖B - b * (2:ℂ)^q‖ ≤ 2) :
    ‖A*B - a*b * (2:ℂ)^(q*(m+1+1))‖ ≤ 8*((2:ℝ)^((q+6)*m+q)) := by
  have hpow : (2:ℝ)^(q*(m+1)) ≤ 2^((q+6)*m+q) :=
    pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have h₁ : ‖B‖ ≤ 3 * (2:ℝ)^q := by
    have h := norm_le_norm_sub_add B (b * (2:ℂ)^q)
    rw [norm_mul, norm_pow] at h
    nlinarith [one_le_pow₀ (n:=q) (show (1:ℝ) ≤ 2 from by norm_num)]
  have h₂ : ‖a * (2:ℂ)^(q*(m+1))‖ ≤ (2:ℝ)^((q+6)*m+q) := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) ha).trans hpow
  rw [show A*B - a*b * (2:ℂ)^(q*(m+1+1)) =
    (A - a * (2:ℂ)^(q*(m+1)))*B +
      a * (2:ℂ)^(q*(m+1)) * (B - b * (2:ℂ)^q) by
        rw [Nat.mul_add q (m+1) 1, Nat.mul_one, pow_add]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul (a * _)]
  refine (add_le_add (mul_le_mul hA h₁ (norm_nonneg _) (by positivity))
    (mul_le_mul h₂ hB (norm_nonneg _) (by positivity))).trans ?_
  rw [pow_add (2:ℝ) ((q+6)*m) q]
  nlinarith [show (0:ℝ) ≤ 2^((q+6)*m) * 2^q by positivity]

theorem raw_error (hn : n ≤ 3) (num : Source n) (C : Circuit n) (q : ℕ)
    (h : ∀ g ∈ C, Accurate g.U (num g q) q) (i j : Bits n) :
    ‖value (raw num q C i j) - entry n (run C) i j * (2:ℂ)^(q*(C.length+1))‖ ≤
      (2:ℝ)^((q+6)*C.length) := by
  induction C generalizing i j with
  | nil =>
    have hu : value ((2:ℤ)^q, 0) = (2:ℂ)^q := by
      rw [show (2:ℂ)^q = ((2:ℝ)^q : ℝ) from by norm_cast]
      apply Complex.ext <;> simp only [value_re,value_im,Complex.ofReal_re,
        Complex.ofReal_im,Int.cast_pow,Int.cast_ofNat,Int.cast_zero]
    by_cases he : i = j <;>
      simp [raw, run, entry, he, hu]
  | cons g C ih =>
    have hg : Accurate g.act (place g.wires (num g q)) q :=
      accurate_place g.wires (h g List.mem_cons_self)
    have ht := ih (fun f hf => h f (List.mem_cons_of_mem g hf))
    rw [raw_cons,run,entry_trans,List.length_cons, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun x _ => product_error _ _ _ _ q C.length
      (entry_le _ _ _) (entry_le _ _ _) (ht i x) (accurate_bound hg x j))).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Bits n) : ℝ) ≤ 8 := by exact_mod_cast small hn
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    rw [show (q+6)*(C.length+1) = (q+6)*C.length+q+6 by ring,
      pow_add (2:ℝ) ((q+6)*C.length+q) 6]
    ring

end FourierSchur.SKEvaluateCore

end
end

-- Diamond Dual
section

/-! The two formulations of Lemma A.11 agree. Discarding an output
workspace is also contractive in the trace norm on arbitrary matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.DiamondDual
open ContinuousLinearMap Errors Diamond
open scoped Classical InnerProductSpace

variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

section Norms

def stateTests (U V : E →L[ℂ] F) : Set ℝ :=
  {d : ℝ | ∃ (r : ℕ) (T : Op (Register (Fin r) E)), traceNorm T ≤ 1 ∧
    d = traceNorm (push (amplified (Fin r) U) T - push (amplified (Fin r) V) T)}

def observableTests (U V : E →L[ℂ] F) : Set ℝ :=
  {d : ℝ | ∃ (r : ℕ) (X : Op (Register (Fin r) F)), ‖X‖ ≤ 1 ∧
    d = ‖pull (amplified (Fin r) U) X - pull (amplified (Fin r) V) X‖}

theorem stateTests_bdd (u v : E →ₗᵢ[ℂ] F) :
    BddAbove (stateTests u.toContinuousLinearMap v.toContinuousLinearMap) := by
  refine ⟨2 * ‖u.toContinuousLinearMap - v.toContinuousLinearMap‖, ?_⟩
  rintro _ ⟨r,T,hT,rfl⟩
  exact (reference_error u v le_rfl T).trans
    ((mul_le_mul_of_nonneg_left hT (by positivity)).trans_eq (mul_one _))

theorem observableTests_bdd (u v : E →ₗᵢ[ℂ] F) :
    BddAbove (observableTests u.toContinuousLinearMap v.toContinuousLinearMap) := by
  refine ⟨2 * ‖u.toContinuousLinearMap - v.toContinuousLinearMap‖, ?_⟩
  rintro _ ⟨r,X,hX,rfl⟩
  have hu := (amplified_le (ι := Fin r) u.toContinuousLinearMap).trans u.norm_toContinuousLinearMap_le
  have hv := (amplified_le (ι := Fin r) v.toContinuousLinearMap).trans v.norm_toContinuousLinearMap_le
  refine (pull_error _ _ X hu hv hX).trans ?_
  rw [amplified_sub]
  exact mul_le_mul_of_nonneg_left (amplified_le _) (by norm_num)

theorem diamond_eq_dual (u v : E →ₗᵢ[ℂ] F) :
    diamond u.toContinuousLinearMap v.toContinuousLinearMap =
      diamondDistance u.toContinuousLinearMap v.toContinuousLinearMap := by
  let U := u.toContinuousLinearMap
  let V := v.toContinuousLinearMap
  change sSup (stateTests U V) = sSup (observableTests U V)
  have h0 : traceNorm (0 : Op (Register (Fin 1) E)) ≤ 1 :=
    traceNorm_zero.trans_le zero_le_one
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_,1,0,h0,rfl⟩
    · rintro _ ⟨r,T,hT,rfl⟩
      obtain ⟨X,hX,h⟩ := dual_witness (push (amplified (Fin r) U) T - push (amplified (Fin r) V) T)
      rw [← h,pair_push_sub]
      refine (pair_le _ _).trans ?_
      refine ((mul_le_mul_of_nonneg_left hT (norm_nonneg _)).trans_eq (mul_one _)).trans ?_
      exact le_csSup (observableTests_bdd u v) ⟨r,X,hX,rfl⟩
  · apply csSup_le
    · exact ⟨_,1,0,by simp,rfl⟩
    · rintro _ ⟨r,X,hX,rfl⟩
      apply opNorm_le_dual
      · exact (traceNorm_nonneg _).trans (le_csSup (stateTests_bdd u v) ⟨1,0,h0,rfl⟩)
      · intro T hT
        rw [← pair_push_sub]
        refine (pair_le _ _).trans ?_
        refine ((mul_le_mul_of_nonneg_right hX (traceNorm_nonneg _)).trans_eq
          (one_mul _)).trans ?_
        exact le_csSup (stateTests_bdd u v) ⟨r,T,hT,rfl⟩

end Norms

section Discard
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def project (i : ι) : Register ι E →L[ℂ] E := PiLp.proj 2 (fun _ => E) i

/-- Trace out the first tensor factor by summing the diagonal blocks. -/
def discard (T : Op (Register ι E)) : Op E := ∑ i : ι, push (project i) T

theorem sum_pull (X : Op E) : (∑ i : ι, pull (project i) X) = amplified ι X := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [sum_apply, inner_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pull,comp_apply,adjoint_inner_right]
  rfl

theorem discard_pair (X : Op E) (T : Op (Register ι E)) :
    pair X (discard T) = pair (amplified ι X) T := by
  rw [← sum_pull]
  have hl : pair X (discard T) = ∑ i : ι, pair X (push (project i) T) := by
    simp only [pair,discard,toLinearMap_sum]
    rw [← map_sum]
    congr 1
    ext x
    simp only [LinearMap.comp_apply,LinearMap.sum_apply,map_sum]
  rw [hl]
  simp only [pair_push]
  simp only [pair,toLinearMap_sum]
  rw [← map_sum]
  congr 1
  ext x
  simp only [LinearMap.comp_apply,LinearMap.sum_apply]

theorem discard_le (T : Op (Register ι E)) : traceNorm (discard T) ≤ traceNorm T := by
  obtain ⟨X,hX,h⟩ := dual_witness (discard T)
  rw [← h,discard_pair]
  refine (pair_le _ _).trans ?_
  exact (mul_le_mul_of_nonneg_right ((amplified_le _).trans hX) (traceNorm_nonneg T)).trans_eq
    (one_mul _)

theorem push_contractive (U : E →L[ℂ] F) (hu : ‖U‖ ≤ 1) (T : Op E) :
    traceNorm (push U T) ≤ traceNorm T := by
  obtain ⟨X,hX,h⟩ := dual_witness (push U T)
  rw [← h,pair_push]
  have h1 : ‖X.comp U‖ ≤ 1 :=
    (opNorm_comp_le X U).trans ((mul_le_mul hX hu (norm_nonneg _) zero_le_one).trans_eq (mul_one _))
  have h2 : ‖pull U X‖ ≤ 1 :=
    (opNorm_comp_le (adjoint U) (X.comp U)).trans
      ((mul_le_mul ((adjoint.norm_map U).trans_le hu) h1 (norm_nonneg _) zero_le_one).trans_eq
        (mul_one _))
  exact (pair_le _ _).trans ((mul_le_mul_of_nonneg_right h2 (traceNorm_nonneg T)).trans_eq
    (one_mul _))

/-- Swap the reference and the workspace while retaining the output system. -/
def exchange : Register ι (Register κ E) →ₗᵢ[ℂ] Register κ (Register ι E) where
  toFun x := WithLp.toLp 2 fun j => WithLp.toLp 2 fun i => x i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_comm

def discardWorkspace (T : Op (Register ι (Register κ E))) : Op (Register ι E) :=
  discard (push exchange.toContinuousLinearMap T)

theorem discardWorkspace_le (T : Op (Register ι (Register κ E))) :
    traceNorm (discardWorkspace T) ≤ traceNorm T := by
  let S := exchange (ι := ι) (κ := κ) (E := E)
  have h := push_contractive S.toContinuousLinearMap S.norm_toContinuousLinearMap_le T
  exact (discard_le (ι := κ) (E := Register ι E) (push S.toContinuousLinearMap T)).trans h

theorem push_sub (U : E →L[ℂ] F) (S T : Op E) :
    push U (S - T) = push U S - push U T := by
  simp only [push,sub_comp,comp_sub]

theorem discard_sub (S T : Op (Register ι E)) :
    discard (S - T) = discard S - discard T := by
  simp only [discard,push_sub,Finset.sum_sub_distrib]

theorem discardWorkspace_sub (S T : Op (Register ι (Register κ E))) :
    discardWorkspace (S - T) = discardWorkspace S - discardWorkspace T := by
  simp only [discardWorkspace,push_sub,discard_sub]

def reduced (ι : Type*) [Fintype ι] (U : E →L[ℂ] Register κ F)
    (T : Op (Register ι E)) : Op (Register ι F) :=
  discardWorkspace (push (amplified ι U) T)

/-- The reference is retained when the workspace is discarded. -/
theorem reduced_error (u v : E →ₗᵢ[ℂ] Register κ F) {δ : ℝ}
    (h : ‖u.toContinuousLinearMap - v.toContinuousLinearMap‖ ≤ δ)
    (T : Op (Register ι E)) :
    traceNorm (reduced ι u.toContinuousLinearMap T - reduced ι v.toContinuousLinearMap T)
      ≤ 2 * δ * traceNorm T := by
  rw [reduced,reduced,← discardWorkspace_sub]
  exact (discardWorkspace_le _).trans (reference_error u v h T)

def reducedDiamond (U V : E →L[ℂ] Register κ F) : ℝ :=
  sSup {d : ℝ | ∃ (r : ℕ) (T : Op (Register (Fin r) E)), traceNorm T ≤ 1 ∧
    d = traceNorm (reduced (Fin r) U T - reduced (Fin r) V T)}

/-- Appendix J's use of Lemma A.11 after tracing out ancillary qubits. -/
theorem reduced_diamond_bound (u v : E →ₗᵢ[ℂ] Register κ F) {ε : ℝ}
    (h : ‖u.toContinuousLinearMap - v.toContinuousLinearMap‖ ≤ ε / 2) :
    reducedDiamond u.toContinuousLinearMap v.toContinuousLinearMap ≤ ε := by
  have he : 0 ≤ ε := by linarith [norm_nonneg (u.toContinuousLinearMap - v.toContinuousLinearMap)]
  apply csSup_le
  · exact ⟨_,1,0,traceNorm_zero.trans_le zero_le_one,rfl⟩
  · rintro _ ⟨r,T,hT,rfl⟩
    refine (reduced_error u v h T).trans ?_
    rw [show 2 * (ε / 2) = ε by ring]
    exact (mul_le_mul_of_nonneg_left hT he).trans_eq (mul_one _)

end Discard
end FourierSchur.DiamondDual

end
end

-- Cut Width Order
section

/-! # Comparing one-letter residual shapes

For two diagrams a and b with a ≤ b + v compare their interlacing
transitions after shifting the second diagram by v. Pairing two children
by coordinatewise minimum and maximum preserves total size. Concavity
of the logarithm of each Weyl factor gives the four-functions inequality,
so every increasing statistic of the residual shape admits comparison. -/

set_option autoImplicit false
noncomputable section
open scoped Classical FinsetFamily
namespace FourierSchur.CutWidthOrder
open RowCut Finset
variable {q : ℝ} {n v : ℕ} {a b x y : Shape}

def shift (v : ℕ) (a : Shape) : Shape := fun i => a i + v
def drop (v : ℕ) (a : Shape) : Shape := fun i => a i - v

theorem drop_shift (v : ℕ) (a : Shape) : drop v (shift v a) = a := by
  ext i
  simp [drop,shift]

theorem shift_injective (v : ℕ) : Function.Injective (shift v) :=
  Function.LeftInverse.injective (drop_shift v)

theorem shift_sup (v : ℕ) (x y : Shape) :
    shift v (drop v (x ⊔ shift v y)) = x ⊔ shift v y := by
  ext i
  change max (x i) (y i+v) - v + v = max (x i) (y i+v)
  omega

theorem paired_support (ha : ∀ i, n+1 ≤ i → a i = 0) (hb : ∀ i, n+1 ≤ i → b i = 0)
    (hab : a ≤ shift v b) (hx : x ∈ supportSet n a) (hy : y ∈ supportSet n b) :
    (x ⊓ shift v y) ∈ supportSet n a ∧
      drop v (x ⊔ shift v y) ∈ supportSet n b := by
  obtain ⟨hx,hxz⟩ := (supportSet_iff ha x).mp hx
  obtain ⟨hy,hyz⟩ := (supportSet_iff hb y).mp hy
  rw [supportSet_iff ha, supportSet_iff hb]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro i
    change a (i+1) ≤ min (x i) (y i+v) ∧ min (x i) (y i+v) ≤ a i
    have h : a (i+1) ≤ b (i+1) + v := hab _
    have := hx i
    have := hy i
    omega
  · intro i hi
    change min (x i) (y i+v) = 0
    simp [hxz i hi]
  · intro i
    change b (i+1) ≤ max (x i) (y i+v) - v ∧ max (x i) (y i+v) - v ≤ b i
    have h : a i ≤ b i + v := hab _
    have := hx i
    have := hy i
    omega
  · intro i hi
    change max (x i) (y i+v) - v = 0
    simp [hxz i hi, hyz i hi]

theorem concave_ordered (hq : 0 ≤ q) (hq' : q ≤ 1) {a b c d : ℕ}
    (he : a+b = c+d) (hc : a ≤ c) (hd : a ≤ d) :
    (1-q^a) * (1-q^b) ≤ (1-q^c) * (1-q^d) := by
  have hb : b = a + (c-a) + (d-a) := by omega
  have hc' : q^c = q^a * q^(c-a) := by rw [← pow_add, Nat.add_sub_cancel' hc]
  have hd' : q^d = q^a * q^(d-a) := by rw [← pow_add, Nat.add_sub_cancel' hd]
  have hh := mul_nonneg (mul_nonneg (pow_nonneg hq a) (factor_nonneg hq hq' (c-a)))
    (factor_nonneg hq hq' (d-a))
  rw [hb,pow_add,pow_add,hc',hd']
  linarith only [hh]

theorem concave (hq : 0 ≤ q) (hq' : q ≤ 1) {a b c d : ℕ}
    (he : a+b = c+d) (hc : min a b ≤ c) (hd : min a b ≤ d) :
    (1-q^a) * (1-q^b) ≤ (1-q^c) * (1-q^d) := by
  rcases le_total a b with h | h
  · exact concave_ordered hq hq' he (by omega) (by omega)
  · rw [mul_comm]
    exact concave_ordered hq hq' (by omega) (by omega) (by omega)

theorem row_pair (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : Antitone x) (hy : Antitone y)
    (n i v : ℕ) :
    row n q x i * row n q y i ≤
      row n q (x ⊓ shift v y) i * row n q (drop v (x ⊔ shift v y)) i := by
  simp only [row, ← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => mul_nonneg (factor_nonneg hq hq' _) (factor_nonneg hq hq' _))
  intro j hj
  have hij : i ≤ j := by have := (mem_Ico.mp hj).1; omega
  have h₁ := hx hij
  have h₂ := hy hij
  simp only [Pi.inf_apply,Pi.sup_apply, shift, drop]
  apply concave hq hq' <;> omega

theorem weight_pair (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : Antitone x) (hy : Antitone y)
    (n v : ℕ) :
    weight n q x * weight n q y ≤
      weight n q (x ⊓ shift v y) * weight n q (drop v (x ⊔ shift v y)) := by
  have he : (∑ i ∈ range n, (i+1) * x i) + (∑ i ∈ range n, (i+1) * y i) =
      (∑ i ∈ range n, (i+1) * (x ⊓ shift v y) i) +
      (∑ i ∈ range n, (i+1) * drop v (x ⊔ shift v y) i) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← Nat.mul_add, ← Nat.mul_add]
    congr 1
    change x i + y i = min (x i) (y i+v) + (max (x i) (y i+v) - v)
    omega
  unfold weight
  rw [mul_mul_mul_comm, mul_mul_mul_comm (q ^ _) (∏ i ∈ range n, row n q (x ⊓ shift v y) i),
    ← pow_add, ← pow_add, he, ← prod_mul_distrib, ← prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq _)
  exact prod_le_prod (fun _ _ => mul_nonneg (row_nonneg hq hq' _ _ _) (row_nonneg hq hq' _ _ _))
    (fun i _ => row_pair hq hq' hx hy n i v)

theorem prob_pair (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : Antitone x) (hy : Antitone y)
    (n v : ℕ) (a b : Shape) :
    prob n q a x * prob n q b y ≤
      prob n q a (x ⊓ shift v y) * prob n q b (drop v (x ⊔ shift v y)) := by
  simp only [prob_eq,div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (Z_nonneg hq hq' _ _) (Z_nonneg hq hq' _ _))
  exact div_le_div_of_nonneg_right (weight_pair hq hq' hx hy n v)
    (mul_nonneg (den_nonneg hq hq' _) (den_nonneg hq hq' _))

/-- A supported form of the four functions theorem. -/
theorem compare_sums {α : Type} [DistribLattice α] (S T : Finset α)
    (f g F G : α → ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (h : ∀ x ∈ S, ∀ y ∈ T, x ⊓ y ∈ S ∧ x ⊔ y ∈ T ∧ f x * g y ≤ F (x ⊓ y) * G (x ⊔ y)) :
    (∑ x ∈ S, f x) * (∑ y ∈ T, g y) ≤ (∑ x ∈ S, F x) * (∑ y ∈ T, G y) := by
  let f' := fun x => if x ∈ S then f x else 0
  let g' := fun x => if x ∈ T then g x else 0
  have hf' : 0 ≤ f' := fun x => by change 0 ≤ ite _ _ _; split; exact hf x; exact le_rfl
  have hg' : 0 ≤ g' := fun x => by change 0 ≤ ite _ _ _; split; exact hg x; exact le_rfl
  have h' : ∀ x y, f' x * g' y ≤ F (x ⊓ y) * G (x ⊔ y) := by
    intro x y
    have hpos := mul_nonneg (hF (x ⊓ y)) (hG (x ⊔ y))
    unfold f' g'
    split_ifs with hx hy
    · exact (h x hx y hy).2.2
    all_goals simpa using hpos
  have hs : S ⊼ T ⊆ S := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_infs.mp hz
    exact (h x hx y hy).1
  have ht : S ⊻ T ⊆ T := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sups.mp hz
    exact (h x hx y hy).2.1
  rw [show (∑ x ∈ S, f x) = ∑ x ∈ S, f' x from sum_congr rfl fun _ hx => (if_pos hx).symm,
    show (∑ y ∈ T, g y) = ∑ y ∈ T, g' y from sum_congr rfl fun _ hy => (if_pos hy).symm]
  refine (four_functions_theorem f' g' F G hf' hg' hF hG h' S T).trans ?_
  exact mul_le_mul (sum_le_sum_of_subset_of_nonneg hs (fun a _ _ => hF a))
    (sum_le_sum_of_subset_of_nonneg ht (fun a _ _ => hG a))
    (sum_nonneg fun a _ => hG a) (sum_nonneg fun a _ => hF a)

/-- One transition preserves comparison with a shifted shape. -/
theorem compare_step (hq : 0 < q) (hq' : q < 1) (aa : Antitone a) (ab : Antitone b)
    (ha : ∀ i, n+1 ≤ i → a i = 0) (hb : ∀ i, n+1 ≤ i → b i = 0)
    (hab : a ≤ shift v b) {f g : Shape → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hfg : ∀ x y, Antitone x → Antitone y → (∀ i, n ≤ i → x i = 0) →
      (∀ i, n ≤ i → y i = 0) → x ≤ shift v y → f x ≤ g y) :
    (∑ x ∈ supportSet n a, prob n q a x * f x) ≤ ∑ y ∈ supportSet n b, prob n q b y * g y := by
  have h₀ := prob_nonneg hq.le hq'.le n
  let S := supportSet n a
  let T := (supportSet n b).image (shift v)
  have h := compare_sums S T
    (fun x => prob n q a x * f x)
    (fun z => prob n q b (drop v z))
    (prob n q a)
    (fun z => prob n q b (drop v z) * g (drop v z))
    (fun x => mul_nonneg (h₀ _ _) (hf x)) (fun _ => h₀ _ _) (fun _ => h₀ _ _)
    (fun z => mul_nonneg (h₀ _ _) (hg _))
  have e : (∑ z ∈ T, prob n q b (drop v z)) = 1 := by
    unfold T
    rw [sum_image (shift_injective v).injOn]
    simp only [drop_shift,prob_sum _ hq hq' ab]
  have h₁ : (∑ z ∈ T, prob n q b (drop v z) * g (drop v z)) =
      ∑ y ∈ supportSet n b, prob n q b y * g y := by
    unfold T
    rw [sum_image (shift_injective v).injOn]
    simp only [drop_shift]
  have h₂ : (∑ x ∈ S, prob n q a x) = 1 := prob_sum _ hq hq' aa
  rw [← h₁, ← one_mul (∑ z ∈ T, _), ← mul_one (∑ x ∈ supportSet n a, _)]
  refine Eq.trans_le (congrArg _ e.symm) (le_trans (h ?_) (le_of_eq (congrArg (· * _) h₂)))
  intro x hx z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  obtain ⟨hmin,hmax⟩ := paired_support ha hb hab hx hy
  refine ⟨hmin, mem_image.mpr ⟨_, hmax, shift_sup _ _ _⟩, ?_⟩
  obtain ⟨hx,hxz⟩ := (supportSet_iff ha x).mp hx
  obtain ⟨hy,_⟩ := (supportSet_iff hb y).mp hy
  obtain ⟨hw,hwz⟩ := (supportSet_iff hb _).mp hmax
  have hh := hfg x _ (between_antitone hx) (between_antitone hw) hxz hwz
    (by rw [shift_sup]; exact le_sup_left)
  rw [drop_shift, mul_right_comm, ← mul_assoc]
  exact mul_le_mul (prob_pair hq.le hq'.le (between_antitone hx) (between_antitone hy) n v a b)
    hh (hf x) (mul_nonneg (h₀ _ _) (h₀ _ _))

end FourierSchur.CutWidthOrder

end
end

-- Partial Block
section

/-! A partial injection into a direct sum on each side of a block
diagonal operator cannot increase its operator norm. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.PartialBlock
open Matrix Finset
variable {I X Y Z : Type} [Fintype I] [Fintype X] [Fintype Y]

def push (f : X → Z → Prop) (x : X → ℂ) (z : Z) : ℂ :=
  ∑ i, if f i z then x i else 0

theorem push_at (f : X → Z → Prop) (x : X → ℂ)
    (hf' : ∀ i j z, f i z → f j z → i = j) {i : X} {z : Z} (h : f i z) :
    push f x z = x i := by
  rw [push, Finset.sum_eq_single i]
  · exact if_pos h
  · intro j _ hj
    exact if_neg (fun e => hj (hf' _ _ _ e h))
  · simp

variable [Fintype Z]

theorem push_energy (f : X → Z → Prop) (x : X → ℂ)
    (hf : ∀ i z w, f i z → f i w → z = w)
    (hf' : ∀ i j z, f i z → f j z → i = j) :
    ∑ z, ‖push f x z‖^2 ≤ ∑ i, ‖x i‖^2 := by
  calc
    _ = ∑ z, ∑ i, if f i z then ‖x i‖^2 else 0 := by
      refine Finset.sum_congr rfl (fun z _ => ?_)
      by_cases h : ∃ i, f i z
      · obtain ⟨i,hi⟩ := h
        rw [push_at f x hf' hi, Finset.sum_eq_single i]
        · exact (if_pos hi).symm
        · intro j _ hj
          exact if_neg (fun e => hj (hf' _ _ _ e hi))
        · simp
      · push Not at h
        simp [push,h]
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum (fun i _ => ?_)
      by_cases h : ∃ z, f i z
      · obtain ⟨z,hz⟩ := h
        rw [Finset.sum_eq_single z]
        · exact (if_pos hz).le
        · intro w _ hw
          exact if_neg (fun e => hw (hf _ _ _ e hz))
        · simp
      · push Not at h
        simp [h]

theorem norm_energy [DecidableEq X] (A : Matrix Y X ℂ) {L : ℝ}
    (h : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ L) (ψ : X → ℂ) :
    ∑ y, ‖(A *ᵥ ψ) y‖^2 ≤ L^2 * ∑ x, ‖ψ x‖^2 := by
  have h' := (A.toEuclideanLin.toContinuousLinearMap.le_opNorm (WithLp.toLp 2 ψ)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have hs := pow_le_pow_left₀ (norm_nonneg _) h' 2
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hs
  exact hs

variable {C R : I → Type} [∀ i, Fintype (C i)] [∀ i, Fintype (R i)]

theorem block_energy (A : ∀ i, Matrix (R i) (C i) ℂ) {L : ℝ}
    (hA : ∀ i, ‖(Matrix.toEuclideanLin (A i)).toContinuousLinearMap‖ ≤ L)
    (x : (Σ i, C i) → ℂ) :
    ∑ z : (Σ i, R i), ‖(A z.1 *ᵥ (fun a => x ⟨z.1,a⟩)) z.2‖^2 ≤
      L^2 * ∑ i, ‖x i‖^2 := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => norm_energy (A i) (hA i) (fun a => x ⟨i,a⟩)

theorem contract (P : Matrix Y X ℂ) (A : ∀ i, Matrix (R i) (C i) ℂ)
    (f : X → (Σ i,C i) → Prop) (g : Y → (Σ i,R i) → Prop)
    (hf : ∀ x z z', f x z → f x z' → z = z')
    (hf' : ∀ x x' z, f x z → f x' z → x = x')
    (hg : ∀ y z z', g y z → g y z' → z = z')
    (hg' : ∀ y y' z, g y z → g y' z → y = y')
    (hP : ∀ y x i a b, f x ⟨i,a⟩ → g y ⟨i,b⟩ → P y x = A i b a)
    (hn : ∀ y x, P y x ≠ 0 → ∃ i a b, f x ⟨i,a⟩ ∧ g y ⟨i,b⟩)
    {L : ℝ} (hL : 0 ≤ L) (hA : ∀ i, ‖(Matrix.toEuclideanLin (A i)).toContinuousLinearMap‖ ≤ L) :
    ‖(Matrix.toEuclideanLin P).toContinuousLinearMap‖ ≤ L := by
  apply ContinuousLinearMap.opNorm_le_bound _ hL
  intro ψ
  let x := ψ.ofLp
  let u := push f x
  let v := fun z : (Σ i,R i) => (A z.1 *ᵥ fun a => u ⟨z.1,a⟩) z.2
  let G := fun (z : Σ i,R i) (y : Y) => g y z
  have hg₁ : ∀ z y y', G z y → G z y' → y = y' := fun z y y' => hg' y y' z
  have hg₂ : ∀ z z' y, G z y → G z' y → z = z' := fun z z' y => hg y z z'
  have he : P *ᵥ x = push G v := by
    funext y
    by_cases h : ∃ z, g y z
    · obtain ⟨⟨i,b⟩,hb⟩ := h
      rw [push_at G v hg₂ hb]
      change (∑ j, P y j * x j) = ∑ a : C i, A i b a *
        ∑ j, (if f j ⟨i,a⟩ then x j else 0)
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ (α:=C i))]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases e : ∃ a : C i, f j ⟨i,a⟩
      · obtain ⟨a,ha⟩ := e
        rw [Finset.sum_eq_single a]
        · rw [if_pos ha,hP y j i a b ha hb]
        · intro a' _ h'
          have hh : ¬ f j ⟨i,a'⟩ := fun e' => h' (eq_of_heq (Sigma.mk.inj (hf _ _ _ e' ha)).2)
          rw [if_neg hh,mul_zero]
        · simp
      · have hz : P y j = 0 := by
          by_contra hn'
          obtain ⟨i',a',b',ha',hb'⟩ := hn y j hn'
          have ei := congrArg Sigma.fst (hg y _ _ hb' hb)
          change i' = i at ei
          subst i'
          exact e ⟨a',ha'⟩
        push Not at e
        simp [e,hz]
    · have hz (j : X) : P y j = 0 := by
        by_contra hn'
        obtain ⟨i,a,b,_,hb⟩ := hn y j hn'
        exact h ⟨_,hb⟩
      push Not at h
      simp [Matrix.mulVec,dotProduct,hz,push,G,h]
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _)), mul_pow,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  change (∑ y, ‖(P *ᵥ x) y‖^2) ≤ L^2 * ∑ j, ‖x j‖^2
  rw [he]
  exact (push_energy G v hg₁ hg₂).trans ((block_energy A hA u).trans
    (mul_le_mul_of_nonneg_left (push_energy f x hf hf') (sq_nonneg _)))

end FourierSchur.PartialBlock

end
end

-- C Four Numeric
section

/-! C.4. Truncated interpolation on the specified integer nodes and its
absolute error budget. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourNumeric
open Interpolation CFourKernel CFourPrincipal Matrix Finset

variable {m L : ℕ}

def scale (L : ℕ) (c : Bool) := signed (shiftScale (size L)) c

def degree (L : ℕ) := 100*L

def budget (L : ℕ) := size L ^ (500*L)

variable (A : Sites m L)

def logSum (i : Fin m) (s : ℝ) :=
  ∑ j ∈ univ.erase i, (logarithm A i s j - logarithm A i 0 j)

def ideal : Output m :=
  of fun i => kernelRow i.1 (scale L i.2) (logSum A i.1 (scale L i.2))
    (reciprocal A i.1 (scale L i.2))

theorem scale_bound (h : 2 ≤ size L) (c : Bool) : |scale L c| ≤ 1/2 := by
  have ha := shiftScale_bounds h
  cases c <;> simp [scale,signed,abs_of_nonneg ha.1] <;> linarith [ha.2]

theorem log_error (i : Fin m) {s : ℝ} (hs : |s| ≤ 1/2) :
    |logSum A i s - logShift A.x i s| ≤ 2/size L ^ 99 := by
  have hn : 0 < size L := by linarith [A.large]
  have ht := logShift_error A.x i s (logarithm A i s) (logarithm A i 0)
    (by positivity : 0 ≤ 1/size L ^ 100) (by linarith [A.count] : (m : ℝ) ≤ size L)
    (fun _ hj => logarithm_error A i hs hj) (fun _ hj => by
      simpa using logarithm_error A i (by norm_num : |(0:ℝ)| ≤ 1/2) hj)
  exact ht.trans_eq (by field_simp)

theorem log_small (hN : 32 ≤ size L) : 2/size L ^ 99 ≤ 1 := by
  have hp : 0 < size L := by linarith
  rw [div_le_one (by positivity)]
  exact (show 2 ≤ size L by linarith).trans (le_self_pow₀ (by linarith) (by decide))

theorem exp_bound (i : Fin m) {s : ℝ} (hs : |s| ≤ 1/2) :
    |Real.exp (logSum A i s)| ≤ 3 * size L := by
  have h := (log_error A i hs).trans (log_small A.large)
  have ha := Real.abs_exp_sub_one_le h
  have he : |Real.exp (logSum A i s - logShift A.x i s)| ≤ 3 := by
    rw [abs_of_pos (Real.exp_pos _)]
    linarith [(abs_le.mp ha).2]
  rw [show logSum A i s = logSum A i s - logShift A.x i s + logShift A.x i s by ring,
    Real.exp_add,abs_mul,diagonal_log_shift A.geom i hs]
  exact mul_le_mul he (row_bound A.geom i i hs) (abs_nonneg _) (by norm_num)

theorem ideal_error (i : Fin m × Bool) (j : Fin m) :
    |ideal A i j - E A.x (shiftScale (size L)) i j| ≤ 1/size L^90 := by
  let N := size L
  have hN : 32 ≤ N := A.large
  have hp : 0 < N := by linarith
  have hs := scale_bound A.geom.big i.2
  have h := kernel_error A.geom i.1 (reciprocal A i.1 (scale L i.2)) hs
    (log_error A i.1 hs) (log_small hN) (by positivity : 0 ≤ 2/N^100)
    (fun _ hj => reciprocal_error A i.1 hs hj) j
  apply h.trans
  change 2 * (2/N^99)*N + 3*N*(2/N^100) ≤ 1/N^90
  calc
    _ = (4*N+6)/N^99 := by field_simp; ring
    _ ≤ N^9/N^99 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : N^2 ≤ N^9 := pow_le_pow_right₀ (by linarith) (by decide)
      nlinarith
    _ = _ := by field_simp

theorem entry_error {F : Output m} (h : ∀ i j, |F i j - ideal A i j| ≤ 1/size L^90)
    (i : Fin m × Bool) (j : Fin m) :
    |F i j - E A.x (shiftScale (size L)) i j| ≤ 1/size L^81 := by
  have hN := A.large
  have hp : 0 < size L := by linarith
  refine (abs_sub_le _ (ideal A i j) _).trans ((add_le_add (h i j) (ideal_error A i j)).trans ?_)
  rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show 90 = 9+81 by decide,pow_add]
  exact mul_le_mul_of_nonneg_right ((show 1+1 ≤ size L by linarith).trans
    (le_self_pow₀ (by linarith) (by decide))) (by positivity)

theorem assembled_error {F : Output m} (h : ∀ i j, |F i j - ideal A i j| ≤ 1/size L^90) :
    EuclideanLE (F - E A.x (shiftScale (size L))) (1/size L^80) := by
  have hp : 0 < size L := by linarith [A.large]
  rw [show 1/size L^80 = size L * (1/size L^81) by field_simp]
  refine euclidean_of_entries hp.le ?_ ?_ (by positivity) (entry_error A h)
  · simp; linarith [A.count]
  · simp; linarith [A.count]

theorem one_size (L : ℕ) : 1 ≤ size L := one_le_pow₀ (by norm_num)

theorem L_pos (hN : 32 ≤ size L) : 1 ≤ L := by
  by_contra! h
  have : L = 0 := by omega
  simp [size,this] at hN

theorem degree_le (hN : 32 ≤ size L) : ((degree L + 1 : ℕ):ℝ) ≤ size L^3 := by
  have hL : (L:ℝ)+1 ≤ size L := by
    unfold size
    exact_mod_cast (show L + 1 ≤ 2^L from Nat.lt_two_pow_self)
  have hs : 100 ≤ size L^2 := by nlinarith
  rw [pow_succ]
  unfold degree
  push_cast
  nlinarith [mul_le_mul hs hL (by positivity) (by positivity)]

theorem budget_big (hN : 32 ≤ size L) : 2*size L^28 ≤ budget L := by
  have := L_pos hN
  have h : size L^29 ≤ budget L := pow_le_pow_right₀ (one_size L) (by omega)
  rw [pow_succ'] at h
  exact (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ size L)
    (pow_nonneg (by linarith : 0 ≤ size L) 28)).trans h

theorem budget_two (hN : 32 ≤ size L) : 2 ≤ budget L := by
  have := one_le_pow₀ (one_size L) (n := 28)
  linarith [budget_big hN]

theorem budget_exp (L : ℕ) : budget L ^ 15 = (2:ℝ)^(7500*L^2) := by
  unfold budget size
  rw [← pow_mul, ← pow_mul]
  congr 1
  ring

end FourierSchur.CFourNumeric

end
end

-- C Four System
section

/-! C.4 with arbitrary auxiliary boundary data. Matrices are indexed by
the unknown type first, so the per-site blocks are interleaved. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourSystem
open Interpolation CFourBlocks CFourPrincipal Matrix Finset

variable {m : ℕ} (J : Finset (Fin m)) {Y : Type} [Fintype Y] [DecidableEq Y]

abbrev Out (J : Finset (Fin m)) := J × Bool

def rowsOn (F : Output m) : Matrix (Out J) J ℝ :=
  of fun i j => F (i.1.val,i.2) j.val

def choose (p : Bits m) (U : Finset (Fin m)) : Matrix J (Out J) ℝ :=
  of fun i j => if i = j.1 then
    if i.val ∈ U then 1/2 else if p i.val = j.2 then 1 else 0 else 0

theorem choose_mul (p : Bits m) (U : Finset (Fin m)) (F : Output m) :
    choose J p U * rowsOn J F = restricted (selected p U F) J := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single i]
  · by_cases h : i.val ∈ U
    · simp [choose,rowsOn,restricted,selected,h]; ring
    · cases e : p i.val <;> simp [choose,rowsOn,restricted,selected,h,e]
  · intro k _ hk
    simp [choose,Ne.symm hk]
  · simp

theorem choose_bound {Q : ℝ} (hq : 2 ≤ Q) (p : Bits m) (U : Finset (Fin m)) :
    Bound Q 1 (choose J p U) := by
  intro i j
  simp only [choose,of_apply,pow_one]
  split_ifs <;> norm_num <;> linarith

theorem choose_local (p q : Bits m) (U V : Finset (Fin m)) (k : Fin m)
    (h : ∀ i ≠ k, p i = q i ∧ (i ∈ U ↔ i ∈ V))
    (i : J) (j : Out J) (hij : i.val ≠ k ∨ j.1.val ≠ k) :
    choose J p U i j = choose J q V i j := by
  by_cases hi : i = j.1
  · subst i
    have h' := h j.1.val (hij.elim id id)
    simp [choose,h'.1,h'.2]
  · simp [choose,hi]

variable (C : Matrix (Out J) Y ℝ) (I : Matrix Y J ℝ) (V : Matrix (Out J) J ℝ)
  (Z P : Matrix Y Y ℝ)

def aux : Matrix (Out J ⊕ Y) (Out J ⊕ Y) ℝ := fromBlocks 1 (-C) 0 Z

def undo : Matrix (Out J ⊕ Y) (Out J ⊕ Y) ℝ := fromBlocks 1 (C*P) 0 P

def system (p : Bits m) (U : Finset (Fin m)) :=
  H (fromCols (choose J p U) (0 : Matrix J Y ℝ)) (fromRows V I) (aux J C Z)

theorem undo_aux (h : Z*P = 1) : aux J C Z * undo J C P = 1 := by
  rw [aux,undo,fromBlocks_multiply]
  simp only [Matrix.one_mul,Matrix.mul_zero,Matrix.zero_mul,Matrix.neg_mul,h,
    add_zero,zero_add,add_neg_cancel,fromBlocks_one]

theorem realizes (h : Z*P = 1) :
    aux J C Z * fromRows (V+C*P*I) (P*I) = fromRows V I := by
  rw [aux,fromBlocks_mul_fromRows]
  simp only [Matrix.one_mul,Matrix.neg_mul,Matrix.zero_mul,← Matrix.mul_assoc,h,
    zero_add,add_neg_cancel_right]

theorem inverse_bound {Q N : ℝ} {x : Nodes m} (gx : Geometry x N) (hN : 32 ≤ N)
    (hm : (m : ℝ) ≤ N) {F : Output m}
    (he : ∀ i j, |F i j - E x (shiftScale N) i j| ≤ 1/N^81)
    (p : Bits m) (U : Finset (Fin m)) (hP : Z*P = 1) (hF : V+C*P*I = rowsOn J F)
    (hq : 2 ≤ Q) (hn : 2*N^28 ≤ Q) (hcard : (Fintype.card (J ⊕ Out J ⊕ Y) : ℝ) ≤ Q)
    (hc : Bound Q 1 C) (hi : Bound Q 1 I) (hv : Bound Q 1 V)
    (hz : Bound Q 2 Z) (hp : Bound Q 1 P) :
    IsUnit (system J C I V Z p U).det ∧ EuclideanLE (system J C I V Z p U) (Q^15) ∧
      EuclideanLE (system J C I V Z p U)⁻¹ (Q^15) := by
  have hx : (Fintype.card J : ℝ) ≤ Q := by
    rw [Fintype.card_sum,Nat.cast_add] at hcard
    exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) hcard
  have hy : (Fintype.card (Out J ⊕ Y) : ℝ) ≤ Q := by
    rw [Fintype.card_sum,Nat.cast_add] at hcard
    exact le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) hcard
  have hy' : (Fintype.card Y : ℝ) ≤ Q := by
    rw [Fintype.card_sum,Nat.cast_add] at hy
    exact le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) hy
  obtain ⟨hu,hb⟩ := principal gx hN hm he p U J
  have hg : Bound Q 1 (restricted (selected p U F) J)⁻¹ :=
    fun i j => (hb i j).trans (by rw [pow_one]; exact hn)
  have hw : Bound Q 3 (undo J C P) :=
    Bound.block (Bound.one hq) (hc.mul hp hq hy') (Bound.zero hq) (hp.raise hq (by decide))
  have hd : Bound Q 2 (aux J C Z) :=
    Bound.block (Bound.one hq) (hc.neg.raise hq (by decide)) (Bound.zero hq) hz
  refine full_bound _ _ _ _ _ hq hx hy hcard
    ((choose_bound J hq p U).cols (Bound.zero hq)) (hv.rows hi) hd hw hg (undo_aux J C Z P hP) ?_
  rw [undo,fromBlocks_mul_fromRows,Matrix.one_mul,hF,fromCols_mul_fromRows,
    Matrix.zero_mul,add_zero,choose_mul,Matrix.mul_nonsing_inv _ hu]

end FourierSchur.CFourSystem

end
end

-- C One Law Distance
section

/-! # C.1. Normalization, overlap and distance of the full product law -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneLaw
open Finset Interpolation

variable {m n N : ℕ}

theorem law_eq (x : Nodes m) (a : ℝ) (z : Bits m) :
    law x a z = Refinement.prob x (2*a) z := by
  rw [law,Refinement.prob,Matrix.det_vandermonde,Matrix.det_vandermonde,div_div,
    mul_comm (delta x)]
  rfl

theorem Q_eq (L : Lists m n) (N : ℕ) (z : Bits m) :
    Q L N z = ∏ b, Refinement.prob (L.nodes b) (1-1/(N:ℝ)^12) (L.read z b) := by
  have h : 2 * shiftScale N = 1 - 1/(N:ℝ)^12 := by unfold shiftScale; ring
  simp only [Q,law_eq,h]

theorem P_sum (L : Lists m n) : ∑ z, P L z = 1 := by
  rw [show (∑ z, P L z) = ∏ b, ∑ y, Refinement.prob (L.nodes b) 1 y from by
    rw [Fintype.prod_sum]
    exact Equiv.sum_comp L.read (fun y => ∏ b, Refinement.prob (L.nodes b) 1 (y b))]
  exact prod_eq_one fun b _ => Refinement.prob_sum _ (L.separated b).strictMono.injective _

theorem Q_sum (L : Lists m n) (N : ℕ) : ∑ z, Q L N z = 1 := by
  rw [show (∑ z, Q L N z) = ∏ b, ∑ y, law (L.nodes b) (shiftScale N) y from by
    rw [Fintype.prod_sum]
    exact Equiv.sum_comp L.read (fun y => ∏ b, law (L.nodes b) (shiftScale N) (y b))]
  apply prod_eq_one
  intro b _
  simp only [law_eq]
  exact Refinement.prob_sum _ (L.separated b).strictMono.injective _

theorem P_nonneg (L : Lists m n) (z : Bits m) : 0 ≤ P L z := by
  exact prod_nonneg fun b _ => Refinement.prob_nonneg (L.separated b) zero_le_one le_rfl _

theorem epsilon_le (h : 0 < N) : 1/(N:ℝ)^12 ≤ 1 := by
  have hh : (1:ℝ) ≤ N := by exact_mod_cast h
  exact (div_le_one (by positivity)).mpr (one_le_pow₀ hh)

theorem Q_nonneg (L : Lists m n) (h : 0<N) (z : Bits m) : 0 ≤ Q L N z := by
  rw [Q_eq]
  exact prod_nonneg fun b _ => Refinement.prob_nonneg (L.separated b)
    (sub_nonneg.mpr (epsilon_le h)) (sub_le_self _ (by positivity)) _

theorem pairs_eq (k : ℕ) : Refinement.pairs k = k.choose 2 := by
  induction k with
  | zero => simp [Refinement.pairs]
  | succ k ih =>
    rw [Nat.choose_succ_succ k 1,Nat.choose_one_right,← ih,Refinement.pairs,
      Fin.sum_univ_succ,Refinement.pairs]
    congr 1
    · rw [Fin.card_Ioi]; simp
    · apply sum_congr rfl
      intro i _
      rw [Fin.card_Ioi,Fin.card_Ioi,Fin.val_succ]
      omega

theorem pairs_le (L : Lists m n) :
    ∑ b, Refinement.pairs (L.len b) ≤ n.choose 2 := by
  rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide : 0 < 2),Finset.sum_mul]
  calc
    _ ≤ ∑ b, L.len b * (n-1) := by
      apply sum_le_sum
      intro b _
      rw [pairs_eq,Nat.choose_two_right]
      exact (Nat.div_mul_le_self _ _).trans
        (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right ((L.len_le b).trans L.le) _))
    _ = m * (n-1) := by rw [← Finset.sum_mul,L.total]
    _ ≤ n * (n-1) := Nat.mul_le_mul_right _ L.le

theorem domination (L : Lists m n) (h : 0<N) (z : Bits m) :
    (1-1/(N:ℝ)^12)^n.choose 2 * P L z ≤ Q L N z := by
  have h0 := sub_nonneg.mpr (epsilon_le h)
  have h1 : 1-1/(N:ℝ)^12 ≤ 1 := sub_le_self _ (by positivity)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 h1 (pairs_le L))
    (P_nonneg L z)).trans ?_
  rw [P,Q_eq,← prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  exact prod_le_prod (fun b _ => mul_nonneg (pow_nonneg h0 _)
    (Refinement.prob_nonneg (L.separated b) zero_le_one le_rfl _))
    (fun b _ => Refinement.rounding_domination (L.separated b) (by positivity) (epsilon_le h) _)

theorem overlap (L : Lists m n) (h : 0<N) :
    (1-1/(N:ℝ)^12)^n.choose 2 ≤ ∑ z, Real.sqrt (P L z) * Real.sqrt (Q L N z) := by
  have h0 := sub_nonneg.mpr (epsilon_le h)
  have h1 : 1-1/(N:ℝ)^12 ≤ 1 := sub_le_self _ (by positivity)
  have hh := sum_le_sum (s:=univ) (fun z _ => Refinement.sqrt_overlap (P_nonneg L z)
    (pow_nonneg h0 _) (pow_le_one₀ h0 h1) (domination L h z))
  rw [← mul_sum,P_sum,mul_one] at hh
  exact hh

theorem distance_sq (L : Lists m n) (h : 0<N) :
    ∑ z, (Real.sqrt (P L z)-Real.sqrt (Q L N z))^2 ≤ ((n:ℝ)/(N:ℝ)^6)^2 := by
  have hh := overlap L h
  have hb : 1 - (n.choose 2 : ℝ) * (1/(N:ℝ)^12) ≤ (1-1/(N:ℝ)^12)^n.choose 2 := by
    rw [sub_eq_add_neg,← mul_neg,sub_eq_add_neg]
    exact one_add_mul_le_pow (a := -(1/(N:ℝ)^12)) (by linarith [epsilon_le h]) (n.choose 2)
  have hp : (n.choose 2 : ℝ) * 2 ≤ (n:ℝ)^2 := by
    rw [← pairs_eq]
    exact_mod_cast Refinement.pairs_le n
  calc
    _ = ∑ z, (P L z + Q L N z - 2*(Real.sqrt (P L z)*Real.sqrt (Q L N z))) := by
      apply sum_congr rfl
      intro z _
      rw [sub_sq,Real.sq_sqrt (P_nonneg L z),Real.sq_sqrt (Q_nonneg L h z)]
      ring
    _ ≤ _ := by
      rw [sum_sub_distrib,sum_add_distrib,← mul_sum,P_sum,Q_sum]
      rw [show ((n:ℝ)/(N:ℝ)^6)^2 = (n:ℝ)^2 * (1/(N:ℝ)^12) by ring]
      linarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ 1/(N:ℝ)^12 by positivity)]

theorem distance (L : Lists m n) (_hN : 32*n ≤ N) (h : 0<N) :
    ∑ z, (Real.sqrt (P L z)-Real.sqrt (Q L N z))^2 ≤ ((n:ℝ)/(N:ℝ)^6)^2 := by
  exact distance_sq L h

end FourierSchur.COneLaw

end
end

-- C One Law Lists
section

/-! # C.1. Constructing the layout from arbitrary lengths
The address equivalence is determined by prefix sums. It need not be
provided separately by a family of lists.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneLaw
open Finset

variable {m n k : ℕ} (w : Fin k → ℕ)

def offset (i : Fin k) := ∑ j ∈ Iio i, w j

theorem offset_add_le_sum (i : Fin k) (s : Finset (Fin k)) (hs : ∀ j, j ≤ i → j ∈ s) :
    offset w i + w i ≤ ∑ j ∈ s, w j := by
  rw [offset,add_comm,← sum_insert (show i ∉ Iio i by simp)]
  refine sum_le_sum_of_subset ?_
  intro j hj
  rcases mem_insert.mp hj with he | he
  · exact hs j he.le
  · exact hs j (mem_Iio.mp he).le

theorem offset_separate {i j : Fin k} (h : i < j) :
    offset w i + w i ≤ offset w j := by
  exact offset_add_le_sum w i (Iio j) (fun _ h' => mem_Iio.mpr (h'.trans_lt h))

def location (a : Σ b, Fin (w b)) : Fin (∑ b, w b) :=
  ⟨offset w a.1 + a.2.val, (Nat.add_lt_add_left a.2.isLt _).trans_le
    (offset_add_le_sum w a.1 univ (fun _ _ => mem_univ _))⟩

theorem location_injective : Function.Injective (location w) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  have h : offset w i + x.val = offset w j + y.val := congrArg Fin.val he
  rcases lt_trichotomy i j with hl|hl|hl
  · have := offset_separate w hl
    omega
  · subst j
    rw [show x = y by exact Fin.ext (Nat.add_left_cancel h)]
  · have := offset_separate w hl
    omega

def locations : (Σ b, Fin (w b)) ≃ Fin (∑ b, w b) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card (location w)).mpr
    ⟨location_injective w,by simp [Fintype.card_sigma]⟩)

def assemble (hw : ∀ b, 0 < w b) (a : ∀ b, Fin (w b) → ℤ)
    (ha : ∀ b, StrictMono (a b)) (hb : ∀ b j, -(n:ℤ) ≤ a b j ∧ a b j ≤ n)
    (hn : ∑ b, w b ≤ n) : Lists (∑ b, w b) n :=
  ⟨k,w,hw,locations w,fun _ _ => rfl,a,ha,hb,hn⟩

theorem assemble_coord (hw : ∀ b, 0 < w b) (a : ∀ b, Fin (w b) → ℤ)
    (ha : ∀ b, StrictMono (a b)) (hb : ∀ b j, -(n:ℤ) ≤ a b j ∧ a b j ≤ n)
    (hn : ∑ b, w b ≤ n) (b : Fin k) (j : Fin (w b)) :
    (assemble w hw a ha hb hn).coord (location w ⟨b,j⟩) = a b j := by
  exact (assemble w hw a ha hb hn).coord_ix b j

theorem Lists.before (L : Lists m n) {i j : Fin L.count} (h : i < j)
    (a : Fin (L.len i)) (b : Fin (L.len j)) : L.ix ⟨i,a⟩ < L.ix ⟨j,b⟩ := by
  rw [Fin.lt_def,L.ix_order,L.ix_order]
  exact (Nat.add_lt_add_left a.isLt _).trans_le
    ((offset_separate L.len h).trans (Nat.le_add_right _ _))

theorem Lists.block_mono (L : Lists m n) : Monotone L.block := by
  intro r s h
  obtain ⟨⟨i,a⟩,rfl⟩ := L.ix.surjective r
  obtain ⟨⟨j,b⟩,rfl⟩ := L.ix.surjective s
  rw [L.block_ix,L.block_ix]
  exact le_of_not_gt (fun h' => (L.before h' b a).not_ge h)

theorem Lists.coord_strict (L : Lists m n) {r s : Fin m} (h : r < s)
    (he : L.block r = L.block s) : L.coord r < L.coord s := by
  obtain ⟨⟨i,a⟩,rfl⟩ := L.ix.surjective r
  obtain ⟨⟨j,b⟩,rfl⟩ := L.ix.surjective s
  rw [L.block_ix,L.block_ix] at he
  subst j
  rw [L.coord_ix,L.coord_ix]
  exact L.mono i ((L.ix_mono i).lt_iff_lt.mp h)

end FourierSchur.COneLaw

end
end

-- C One Law Prefix
section

/-! # C.1 and C.2. Conditioning the full law at the next bit
The proof sums over all compatible global words and factors the marginal
by the equivalence with dependent tuples of local words. C.3 is then
applied only in the block containing the requested bit.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.COneLaw
open Finset Interpolation

variable {m n N : ℕ}

/-- Translate a global set of free sites into the indices of one block. -/
def free (L : Lists m n) (U : Finset (Fin m)) (b : Fin L.count) : Finset (Fin (L.len b)) :=
  univ.filter fun j => L.ix ⟨b,j⟩ ∈ U

theorem compatible_iff (L : Lists m n) (y z : Bits m) (U : Finset (Fin m)) :
    y ∈ compatible z U ↔
      ∀ b, L.read y b ∈ compatible (L.read z b) (free L U b) := by
  simp only [compatible,mem_filter,mem_univ,true_and,free,Lists.read_ix]
  constructor
  · exact fun h b j hj => h _ hj
  · intro h i
    obtain ⟨⟨b,j⟩,rfl⟩ := L.ix.surjective i
    exact h b j

theorem factor (L : Lists m n) (N : ℕ) (z : Bits m) (U : Finset (Fin m)) :
    (∑ y ∈ compatible z U, Q L N y) =
      ∏ b, mass (L.nodes b) (shiftScale N) (L.read z b) (free L U b) := by
  classical
  let f := fun (b : Fin L.count) (r : Bits (L.len b)) =>
    if r ∈ compatible (L.read z b) (free L U b) then law (L.nodes b) (shiftScale N) r else 0
  have hf (b : Fin L.count) :
      mass (L.nodes b) (shiftScale N) (L.read z b) (free L U b) = ∑ r, f b r := by
    unfold mass f
    rw [← sum_filter]
    simp
  simp_rw [hf]
  rw [Fintype.prod_sum,← Equiv.sum_comp L.read]
  have hs : (∑ y ∈ compatible z U, Q L N y) =
      ∑ y, if y ∈ compatible z U then Q L N y else 0 := by
    rw [← sum_filter]
    simp
  rw [hs]
  apply sum_congr rfl
  intro y _
  simp only [f,Fintype.prod_ite_zero,compatible_iff L y z U,Q]
  split_ifs <;> rfl

theorem prefix_free (z : Bits m) (i : Fin m) :
    compatible z (insert i (Ioi i)) =
      univ.filter (fun y : Bits m => ∀ j < i, y j = z j) := by
  ext y
  simp only [compatible,mem_filter,mem_univ,true_and,mem_insert,mem_Ioi]
  exact forall_congr' fun j => imp_congr_left (by omega)

theorem prefix_zero (z : Bits m) (i : Fin m) :
    compatible (Function.update z i false) (Ioi i) =
      univ.filter (fun y : Bits m => (∀ j < i, y j = z j) ∧ y i = false) := by
  rw [compatible_split z (show i ∉ Ioi i by simp),prefix_free,filter_filter]

theorem cond_factor (L : Lists m n) (N : ℕ) (z : Bits m) (i : Fin m) :
    cond L N z i =
    (∏ b, mass (L.nodes b) (shiftScale N) (L.read (Function.update z i false) b)
      (free L (Ioi i) b)) /
    (∏ b, mass (L.nodes b) (shiftScale N) (L.read z b) (free L (insert i (Ioi i)) b)) := by
  rw [cond,← prefix_zero,← prefix_free,factor,factor]

theorem free_oi (L : Lists m n) (b : Fin L.count) (j : Fin (L.len b)) :
    free L (Ioi (L.ix ⟨b,j⟩)) b = Ioi j := by
  ext k
  simp only [free,mem_filter,mem_Ioi,mem_univ,true_and]
  exact (L.ix_mono b).lt_iff_lt

theorem free_insert (L : Lists m n) (U : Finset (Fin m)) (b : Fin L.count)
    (j : Fin (L.len b)) :
    free L (insert (L.ix ⟨b,j⟩) U) b = insert j (free L U b) := by
  ext k
  simp only [free,mem_filter,mem_insert,mem_univ,true_and]
  rw [show L.ix ⟨b,k⟩ = L.ix ⟨b,j⟩ ↔ k = j from (L.ix_mono b).injective.eq_iff]

theorem free_other (L : Lists m n) (U : Finset (Fin m)) (b : Fin L.count)
    (j : Fin (L.len b)) {c : Fin L.count} (hc : c ≠ b) :
    free L (insert (L.ix ⟨b,j⟩) U) c = free L U c := by
  ext k
  have hn : L.ix ⟨c,k⟩ ≠ L.ix ⟨b,j⟩ := by
    intro e
    exact hc (congrArg Sigma.fst (L.ix.injective e))
  simp [free,hn]

theorem read_insert (L : Lists m n) (z : Bits m) (b : Fin L.count)
    (j : Fin (L.len b)) :
    L.read (Function.update z (L.ix ⟨b,j⟩) false) b = Function.update (L.read z b) j false := by
  funext k
  by_cases hk : k = j
  · subst k
    simp [Lists.read_ix]
  · have hn : L.ix ⟨b,k⟩ ≠ L.ix ⟨b,j⟩ := (L.ix_mono b).injective.ne hk
    simp only [Lists.read_ix,Function.update_of_ne hn,Function.update_of_ne hk]

theorem read_other (L : Lists m n) (z : Bits m) (b : Fin L.count)
    (j : Fin (L.len b)) {c : Fin L.count} (hc : c ≠ b) :
    L.read (Function.update z (L.ix ⟨b,j⟩) false) c = L.read z c := by
  funext k
  have hn : L.ix ⟨c,k⟩ ≠ L.ix ⟨b,j⟩ := by
    intro e
    exact hc (congrArg Sigma.fst (L.ix.injective e))
  simp only [Lists.read_ix,Function.update_of_ne hn]

theorem cancel_others {ι : Type} [Fintype ι] [DecidableEq ι] (f g : ι → ℝ) (i : ι)
    (h : ∀ j, j ≠ i → f j = g j) (hp : ∀ j, 0 < g j) :
    (∏ j, f j) / (∏ j, g j) = f i / g i := by
  have he : ∏ j ∈ univ.erase i, f j = ∏ j ∈ univ.erase i, g j :=
    prod_congr rfl (fun j hj => h j (mem_erase.mp hj).1)
  rw [← mul_prod_erase univ f (mem_univ i),← mul_prod_erase univ g (mem_univ i),he]
  exact mul_div_mul_right _ _ (prod_pos (fun j _ => hp j)).ne'

theorem conditional (L : Lists m n) (hN : 32*n ≤ N) (z : Bits m)
    (b : Fin L.count) (j : Fin (L.len b)) :
    cond L N z (L.ix ⟨b,j⟩) =
      estimate (L.nodes b) (N:ℝ) (L.read z b) (Ioi j) j := by
  rw [cond_factor, cancel_others _ _ b _ _]
  · rw [read_insert,free_insert,free_oi,estimate_eq (L.geometry hN b) _ (i:=j) (U:=Ioi j) (by simp)]
  · intro c hc
    rw [free_other L _ b j hc,read_other L z b j hc]
  · intro c
    exact mass_positive (L.geometry hN c) _ _

theorem positive (L : Lists m n) (hN : 32*n ≤ N) (z : Bits m) (U : Finset (Fin m)) :
    0 < ∑ y ∈ compatible z U, Q L N y := by
  rw [factor]
  exact prod_pos fun b _ => mass_positive (L.geometry hN b) _ _

theorem Q_pos (L : Lists m n) (hN : 32*n ≤ N) (z : Bits m) : 0 < Q L N z := by
  have he : compatible z ∅ = {z} := by
    ext y
    simp [compatible,funext_iff]
  simpa only [he,sum_singleton] using positive L hN z ∅

theorem conditional_bounds (L : Lists m n) (hN : 32*n ≤ N) (z : Bits m) (i : Fin m) :
    0 < cond L N z i ∧ cond L N z i < 1 := by
  obtain ⟨⟨b,j⟩,rfl⟩ := L.ix.surjective i
  rw [conditional L hN]
  exact estimate_probability (L.geometry hN b) _ (by simp)

theorem conditional_prefix (L : Lists m n) (N : ℕ) {z z' : Bits m} (i : Fin m)
    (hz : ∀ j < i, z j = z' j) : cond L N z i = cond L N z' i := by
  have he (y : Bits m) : (∀ j < i, y j = z j) ↔ (∀ j < i, y j = z' j) :=
    forall_congr' fun j => forall_congr' fun h => by rw [hz j h]
  simp only [cond,he]

end FourierSchur.COneLaw

end
end

-- Refinement Pad Tableau
section

/-! # Lemma 3.1. Extending tableaux to a common capacity

The old cells retain their coordinates and labels. The new first-row
labels are k through n−1 and the fresh letters are d+k through d+n−1.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RefinementPad
open Tableaux

variable {k n d : ℕ} {s : Shape k} (hn : k ≤ n)

theorem cases_cell (c : Cell (shape hn s)) :
    (∃ a : Cell s, c = old hn a) ∨ (∃ j : Fin (n-k), c = extra hn s j) := by
  obtain ⟨a|j,rfl⟩ := (cells hn s).surjective c
  · exact .inl ⟨a,rfl⟩
  · exact .inr ⟨j,rfl⟩

def slots (hn : k ≤ n) : Fin k ⊕ Fin (n-k) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))

def place (hn : k ≤ n) (T : SYT s) : Cell (shape hn s) ≃ Fin n :=
  (cells hn s).symm.trans ((Equiv.sumCongr T.val (Equiv.refl _)).trans (slots hn))

theorem place_old (T : SYT s) (c : Cell s) :
    place hn T (old hn c) = Fin.castLE hn (T.val c) := by
  rw [place,old,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem place_extra (T : SYT s) (j : Fin (n-k)) :
    (place hn T (extra hn s j)).val = k+j.val := by
  rw [place,extra,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem old_order {a b : Cell s} : old hn a ≤ old hn b ↔ a ≤ b := by
  change (row (old hn a) ≤ row (old hn b) ∧ col (old hn a) ≤ col (old hn b)) ↔
    (row a ≤ row b ∧ col a ≤ col b)
  simp only [Fin.le_def,old_row,old_col]

theorem no_before (a : Cell s) (j : Fin (n-k)) : ¬extra hn s j ≤ old hn a := by
  intro h
  have hc : (col (extra hn s j)).val ≤ (col (old hn a)).val := h.2
  rw [extra_col,old_col] at hc
  have := col_lt a
  omega

theorem extra_order {i j : Fin (n-k)} (h : extra hn s i ≤ extra hn s j) :
    i.val ≤ j.val := by
  have hc : (col (extra hn s i)).val ≤ (col (extra hn s j)).val := h.2
  rw [extra_col,extra_col] at hc
  omega

def syt (hn : k ≤ n) (T : SYT s) : SYT (shape hn s) :=
  ⟨place hn T,by
    apply Monotone.strictMono_of_injective _ (place hn T).injective
    intro a b hab
    obtain ⟨a,rfl⟩ | ⟨i,rfl⟩ := cases_cell hn a <;>
      obtain ⟨b,rfl⟩ | ⟨j,rfl⟩ := cases_cell hn b
    · rw [place_old,place_old]
      exact T.property.monotone ((old_order hn).mp hab)
    · rw [Fin.le_def,place_old,place_extra,Fin.val_castLE]
      omega
    · exact False.elim (no_before hn b i hab)
    · rw [Fin.le_def,place_extra,place_extra]
      exact Nat.add_le_add_left (extra_order hn hab) _⟩

theorem syt_old (T : SYT s) (c : Cell s) :
    (syt hn T).val (old hn c) = Fin.castLE hn (T.val c) := place_old hn T c

theorem syt_extra (T : SYT s) (j : Fin (n-k)) :
    ((syt hn T).val (extra hn s j)).val = k + j.val := place_extra hn T j

theorem syt_injective (s : Shape k) : Function.Injective (syt hn (s:=s)) := by
  intro T U h
  apply Subtype.ext
  apply Equiv.ext
  intro c
  apply Fin.castLE_injective hn
  rw [← syt_old,← syt_old,h]

theorem syt_symm_old (T : SYT s) (i : Fin k) :
    (syt hn T).val.symm (Fin.castLE hn i) = old hn (T.val.symm i) := by
  apply (syt hn T).val.injective
  rw [Equiv.apply_symm_apply,syt_old,Equiv.apply_symm_apply]

theorem syt_symm_extra (T : SYT s) (i : Fin n) (hi : k ≤ i.val) :
    (syt hn T).val.symm i = extra hn s ⟨i.val-k,by omega⟩ := by
  apply (syt hn T).val.injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (by rw [syt_extra]; simp [Nat.add_sub_of_le hi])

theorem axial_eq (T : SYT s) (i j : Fin k) :
    axial (syt hn T) (Fin.castLE hn i) (Fin.castLE hn j) = axial T i j := by
  simp only [axial,syt_symm_old,content,old_col,old_row]

def mark (G : SSYT s d) (c : Cell (shape hn s)) : Fin (d+n) :=
  Sum.elim (fun a => Fin.castAdd n (G.val a))
    (fun j : Fin (n-k) => ⟨d+(k+j.val),by omega⟩) ((cells hn s).symm c)

theorem mark_old (G : SSYT s d) (a : Cell s) :
    (mark hn G (old hn a)).val = (G.val a).val := by
  rw [mark,old,Equiv.symm_apply_apply]
  rfl

theorem mark_extra (G : SSYT s d) (j : Fin (n-k)) :
    (mark hn G (extra hn s j)).val = d + (k+j.val) := by
  rw [mark,extra,Equiv.symm_apply_apply]
  rfl

def ssyt (G : SSYT s d) : SSYT (shape hn s) (d+n) :=
  ⟨mark hn G,by
    intro a b hab
    rw [Fin.le_def]
    obtain ⟨a,rfl⟩ | ⟨i,rfl⟩ := cases_cell hn a <;>
      obtain ⟨b,rfl⟩ | ⟨j,rfl⟩ := cases_cell hn b
    · rw [mark_old,mark_old]
      exact G.property.1 ((old_order hn).mp hab)
    · rw [mark_old,mark_extra]
      omega
    · exact False.elim (no_before hn b i hab)
    · rw [mark_extra,mark_extra]
      have := extra_order hn hab
      omega,by
    intro a b hc hr
    rw [Fin.lt_def] at hr ⊢
    obtain ⟨a,rfl⟩ | ⟨i,rfl⟩ := cases_cell hn a <;>
      obtain ⟨b,rfl⟩ | ⟨j,rfl⟩ := cases_cell hn b
    · rw [mark_old,mark_old]
      have he := congrArg Fin.val hc
      rw [old_col,old_col] at he
      exact G.property.2 a b (Fin.ext he) hr
    · rw [extra_row] at hr
      omega
    · have he := congrArg Fin.val hc
      rw [extra_col,old_col] at he
      have := col_lt b
      omega
    · rw [extra_row,extra_row] at hr
      omega⟩

theorem ssyt_old (G : SSYT s d) (c : Cell s) :
    ((ssyt hn G).val (old hn c)).val = (G.val c).val := mark_old hn G c

theorem ssyt_extra (G : SSYT s d) (j : Fin (n-k)) :
    ((ssyt hn G).val (extra hn s j)).val = d + (k + j.val) := mark_extra hn G j

theorem ssyt_injective (s : Shape k) (d : ℕ) :
    Function.Injective (ssyt hn (s:=s) (d:=d)) := by
  intro G H he
  apply Subtype.ext
  funext c
  apply Fin.ext
  rw [← ssyt_old hn G,← ssyt_old hn H,he]

end FourierSchur.RefinementPad

end
end
