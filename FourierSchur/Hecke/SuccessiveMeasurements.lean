import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.Fourier.RestrictedTransform
import FourierSchur.Interactions.CommutatorIdentity
import FourierSchur.Arithmetic.ModularOperations
import FourierSchur.CircuitPrimitives.DyadicFlag
import FourierSchur.CircuitPrimitives.UniformDigitPhase
import FourierSchur.CircuitPrimitives.ElementarySeries
import FourierSchur.CircuitPrimitives.SmallAmplify
import FourierSchur.CircuitPrimitives.CountPhase
import FourierSchur.CircuitPrimitives.TwistFlatChart
import FourierSchur.Foundations.FreeWords
import FourierSchur.HarmonicAnalysis.FockExpansion
import FourierSchur.Interactions.TwistSites
import FourierSchur.ExteriorPowers.MomentEstimates
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Abel
import Mathlib.Data.Rat.Floor
import FourierSchur.MainResults.TransformDefinitions

-- Hecke Successive
section

/-! Successive cuts as an equality of matrices, including zero rows
with unmatched intermediate lengths. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckeSuccessive
open AlphabetMask AlphabetJoin HeckeEncoding HeckeSplit HeckeFactor Matrix

variable {a b c d f k m n : ℕ} {t : ℝ}

abbrev Nested (k a c n : ℕ) := Σ j : Fin (k+1), Mask k a j.val × Mask j.val c n

def flatten (x : Nested k a c n) : Mask k (a+c) n :=
  fuse x.2.1 x.2.2

theorem flatten_injective : Function.Injective (flatten (k := k) (a := a) (c := c) (n := n)) := by
  rintro ⟨m,u,v⟩ ⟨l,x,y⟩ h
  let C := low a (c+n)
  let E := low c n
  have H : Aligned C E := low_aligned a c n
  have he : Hecke.fill (combine C E H).l (combine C E H).r (fuse u v).val id =
      Hecke.fill (combine C E H).l (combine C E H).r (fuse x y).val id := by
    change fuse u v = fuse x y at h
    rw [h]
  rw [fill_fuse,fill_fuse] at he
  have e : (⟨m,u,Hecke.fill E.l E.r v.val id⟩ : Packed k a (c+n)) =
      ⟨l,x,Hecke.fill E.l E.r y.val id⟩ :=
    merge_injective C he
  have em : m = l := congrArg Sigma.fst e
  subst l
  simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at e
  obtain ⟨_,rfl,ev⟩ := e
  have hv := Hecke.fill_unique E.hl E.hr E.sep v.property y.property ev
  rw [Subtype.ext hv.1]

theorem flatten_surjective (n : Fin (k+1)) :
    Function.Surjective (flatten (k := k) (a := a) (c := c) (n := n.val)) := by
  intro u
  let C := low a (c+n.val)
  let E := low c n.val
  have H : Aligned C E := low_aligned a c n.val
  let F := combine C E H
  obtain ⟨⟨m,x,w⟩,hw⟩ := merge_surjective C (merge F (k := k) ⟨n,u,id⟩)
  obtain ⟨⟨l,y,z⟩,rfl⟩ := merge_surjective E w
  have e : (⟨⟨l.val, by have := l.isLt; have := m.isLt; omega⟩,
      fuse x y,z⟩ : Packed k (a+c) n.val) = ⟨n,u,id⟩ := by
    apply merge_injective F
    exact (fill_fuse C E H x y z).trans hw
  have el : l.val = n.val := congrArg (fun r => r.1.val) e
  obtain ⟨l,hl⟩ := l
  change l = n.val at el
  subst l
  refine ⟨⟨m,x,y⟩, ?_⟩
  simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at e
  exact e.2.1

abbrev Stages (k a c : ℕ) := Σ z : Tag k a, Tag z.1.val c

def collect (s : Stages k a c) : Tag k (a+c) := combineTag s.1 s.2

theorem collect_injective : Function.Injective (collect (k := k) (a := a) (c := c)) := by
  rintro ⟨⟨m,u,v⟩,⟨i,x,y⟩⟩ ⟨⟨l,p,q⟩,⟨j,r,s⟩⟩ h
  have e : i.val = j.val := congrArg (fun t => t.1.val) h
  obtain ⟨i,hi⟩ := i
  obtain ⟨j,hj⟩ := j
  change i = j at e
  subst j
  simp only [collect,combineTag,Sigma.mk.injEq,heq_eq_eq,Prod.mk.injEq] at h
  have h₁ : (⟨m,u,x⟩ : Nested k a c i) = ⟨l,p,r⟩ := flatten_injective h.2.1
  have h₂ : (⟨m,v,y⟩ : Nested k a c i) = ⟨l,q,s⟩ := flatten_injective h.2.2
  have em : m = l := congrArg Sigma.fst h₁
  subst l
  simp only [Sigma.mk.injEq,heq_eq_eq,Prod.mk.injEq] at h₁ h₂
  obtain ⟨_,rfl,rfl⟩ := h₁
  obtain ⟨_,rfl,rfl⟩ := h₂
  rfl

theorem unmatched (C : Cut a b d) (E : Cut c f b) (h : Aligned C E)
    (w : Tag k (a+c)) (hw : w ∉ Set.range (collect (k := k) (a := a) (c := c)))
    (r : Pair w.1.val f) :
    mergePair (combine C E h) ⟨w,r⟩ ∉ Set.range (mergePair C) := by
  obtain ⟨n,u,v⟩ := w
  obtain ⟨⟨m,x,y⟩,rfl⟩ := flatten_surjective (a := a) (c := c) n u
  obtain ⟨⟨l,p,q⟩,rfl⟩ := flatten_surjective (a := a) (c := c) n v
  rintro ⟨⟨⟨j,u',v'⟩,r',s'⟩,hr⟩
  simp only [mergePair,flatten,fill_fuse,Prod.mk.injEq] at hr
  have ex : (⟨j,u',r'⟩ : Packed k a b) = ⟨m,x,Hecke.fill E.l E.r y.val r.1⟩ :=
    merge_injective C hr.1
  have ep : (⟨j,v',s'⟩ : Packed k a b) = ⟨l,p,Hecke.fill E.l E.r q.val r.2⟩ :=
    merge_injective C hr.2
  have e : m = l := (congrArg Sigma.fst ex).symm.trans (congrArg Sigma.fst ep)
  subst l
  have hy : n.val < m.val+1 := by
    have hn := Fintype.card_le_of_injective
      (fun i : Fin n.val => (y.property.full i).choose) (by
        intro i j hij
        exact Sum.inr.inj ((y.property.full i).choose_spec.symm.trans
          ((congrArg y.val hij).trans (y.property.full j).choose_spec)))
    exact Nat.lt_succ_of_le (by simpa using hn)
  exact hw ⟨⟨⟨m,x,p⟩,⟨n.val,hy⟩,y,q⟩,rfl⟩

theorem unmatched_zero (C : Cut a b d) (E : Cut c f b) (h : Aligned C E)
    (w : Tag k (a+c)) (hw : w ∉ Set.range (collect (k := k) (a := a) (c := c)))
    (ht : 0 < t) : slice (combine C E h) w t = 0 := by
  have he : encode w.1.val f t * slice (combine C E h) w t = 0 := by
    ext x p
    rw [slice_eq _ _ ht]
    exact unsupported_zero C (HeckeCharacter.realization k d) ht (principal t d) _
      (unmatched C E h w hw x) p
  have e := congrArg ((encode w.1.val f t)ᴴ * ·) he
  simpa only [← Matrix.mul_assoc,encode_iso _ _ ht,Matrix.one_mul,Matrix.mul_zero] using e

abbrev StageOutput (k a c f : ℕ) := Σ z : Tag k a, Residual z.1.val c f

def combineRow (w : StageOutput k a c f) : Residual k (a+c) f :=
  ⟨combineTag w.1 w.2.1, w.2.2⟩

theorem successive_matrix (C : Cut a b d) (E : Cut c f b) (h : Aligned C E)
    (k : ℕ) (ht : 0 < t) :
    blockDiagonal' (fun z : Tag k a => U E z.1.val t) * U C k t =
      (U (combine C E h) k t).submatrix (combineRow (a := a) (c := c)) id := by
  ext ⟨z,y,p⟩ j
  rw [Matrix.mul_apply, ← Finset.univ_sigma_univ,Finset.sum_sigma,Finset.sum_eq_single z]
  · simp only [Matrix.blockDiagonal'_apply_eq]
    exact congrArg (fun M : Matrix (Labels y.1.val f) (Labels k d) ℂ => M p j)
      (successive C E h z y ht)
  · intro r _ hr
    apply Finset.sum_eq_zero
    intro q _
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hr),zero_mul]
  · simp

end FourierSchur.HeckeSuccessive

end
end

-- Small Fourier Step
section

/-! Lemma A.7. The induction step for arbitrary coherent input.
Products of permutations act right to left.  The freshly inserted digit acts
on the left tableau.  Projecting that digit onto its uniform superposition
therefore divides the full Fourier transform by the square root of its size. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallFourier
open Tableaux Finset YoungForm
open scoped Classical
variable {k : ℕ} {μ : Shape k} {s : Shape (k+1)}

def transform (x : Perm k → ℂ) (L : FourierLabel k) : ℂ :=
  ∑ g, (Tableaux.fourier (young k) L g : ℂ) * x g

def prepare (x : Perm (k+1) → ℂ) (i : Fin (k+1)) : FourierLabel (k+1) → ℂ :=
  action (cycle i) (branch (transform (fun g => x (cycle i * lift g))))

theorem matrix_entry (h : Covers μ s) (r : Perm (k+1)) (g : Perm k)
    (P : SYT s) (Q : SYT μ) :
    Tableaux.fourier (young (k+1)) ⟨s,P,grow h Q⟩ (r * lift g) =
      ∑ T : SYT μ, (young (k+1)).rho s r P (grow h T) *
        (coefficient μ s * Tableaux.fourier (young k) ⟨μ,T,Q⟩ g) := by
  simp only [Tableaux.fourier, Matrix.of_apply]
  rw [column h (young k), mul_sum]
  apply sum_congr rfl
  intro T _
  rw [← coefficient_scale μ s]
  ring

theorem one_digit (r : Perm (k+1)) (x : Perm k → ℂ) (L : FourierLabel (k+1)) :
    action r (branch (transform x)) L =
      ∑ g, (Tableaux.fourier (young (k+1)) L (r * lift g) : ℂ) * x g := by
  rcases L with ⟨s,P,Q⟩
  rw [← grow_preceding Q, action_branch]
  simp only [matrix_entry, Complex.ofReal_sum, Complex.ofReal_mul, transform, mul_sum, sum_mul,
    mul_assoc]
  exact sum_comm

theorem induction_step (x : Perm (k+1) → ℂ) (L : FourierLabel (k+1)) :
    (∑ i, prepare x i L) = transform x L := by
  conv => rhs; rw [transform, sum_digits]
  exact sum_congr rfl (fun i _ => one_digit (cycle i) _ L)

def uniform (k : ℕ) : ℝ := (Real.sqrt (k+1:ℝ))⁻¹

def project (z : Fin (k+1) → FourierLabel (k+1) → ℂ) (L : FourierLabel (k+1)) : ℂ :=
  ∑ i, (uniform k : ℂ) * z i L

theorem projected (x : Perm (k+1) → ℂ) (L : FourierLabel (k+1)) :
    project (prepare x) L = (uniform k : ℂ) * transform x L := by
  rw [project, ← mul_sum, induction_step]

end FourierSchur.SmallFourier

end
end

-- Grid Grover Assemble
section

/-!
# Combining a grid oracle with a clean address lookup and Grover rounds
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridGroverAssemble
open Model Control ExactThree MPSControl BitCircuit ElementaryFixed
open GridFlagAux (bitvec code_bitvec)

variable {I : Type} [Encoding I] {n b d p t B : ℕ}

def decode (x : Bits (n+n)) : BitVec n × BitVec n :=
  (bitvec n (splitBits (flat n n) x).2,bitvec n (splitBits (flat n n) x).1)

theorem code_decode (x : Bits (n+n)) : code (decode x) = x := by
  unfold decode
  rw [GridFlagAux.code_pair,code_bitvec,code_bitvec]
  exact (splitBits (flat n n)).symm_apply_apply x

def low (j : Bits (b+width I)) : Bits b := (splitBits (flat b (width I)) j).2

def key (aux : Bits b → I) (i : Bits b) : Bits (b+width I) :=
  pack (flat b (width I)) (code (aux i)) i

theorem low_key (aux : Bits b → I) (i : Bits b) : low (I:=I) (key aux i) = i := by
  unfold low key pack
  rw [Equiv.apply_symm_apply]

theorem key_code (aux : Bits b → I) (i : Bits b) :
    code (bitvec b i,aux i) = key aux i := by
  rw [GridFlagAux.code_pair,code_bitvec]
  rfl

theorem assemble (ht : 0 < t) (hp : 1 ≤ p)
    (f : (BitVec n × BitVec n) × (BitVec b × I) → C d) (aux : Bits b → I)
    (c : Circuit (n+n)) (ψ : Space (n+n)) (hc : run c (ket (zeroBits (n+n))) = ψ)
    (v z : Bits b → Space (n+n)) (δ ε : ℝ) (hε : 0 ≤ ε)
    (hflag : ∀ i : Bits b, ∀ x : BitVec n × BitVec n, ‖cv (f (x,bitvec b i,aux i))‖ ≤ 1)
    (hs : ∀ i : Bits b, ∀ x : BitVec n × BitVec n,
      ψ (code x) * (cv (f (x,bitvec b i,aux i))/2) =
        (Real.sin (GridAmplification.angle p):ℂ) * v i (code x))
    (hd : ∀ i, ‖v i-z i‖ ≤ δ) (he : ∀ i, (4*Real.pi+1)*(δ+|1-‖z i‖|)+δ ≤ ε)
    (A : Circuit (n+n+t+(b+width I))) (U : Bits (b+width I) → UnitaryOn (n+n+t))
    (hB : A.length ≤ B) (hA : run A = multiplex (flat (n+n+t) (b+width I)) U)
    (hU : ∀ x i, ‖cv (f (x,i))‖ ≤ 1 →
      split (flat (n+n) t)
        (U (code i) (ket (pack (flat (n+n) t) (zeroBits t) (code x))))
        (zeroBits t) = (cv (f (x,i))/2) • ket (code x)) :
    ∃ G : Circuit (n+n+t+(b+width I)),
      G.length ≤ (2*p+1)*(c.length+B+9*(n+n+t)^4) + 2*(2^b*(18*(b+2)^4*width I)) ∧
      ∀ α : Space b, ‖run G (start (n+n+t) (clean b (width I) α)) -
        loaded (fun j => clean (n+n) t (z ((splitBits (flat b (width I)) j).2)))
          (clean b (width I) α)‖ ≤ ε*‖α‖ := by
  let l : Bits (b+width I) → Bits b := low (I:=I) (b:=b)
  let P : Bits (b+width I) → Prop := fun j => j = key aux (l j)
  let F : Bits (b+width I) → Bits (n+n) → ℂ := fun j x =>
    cv (f (decode x,bitvec b (l j),aux (l j))) / 2
  have h₁ (j) (hj : P j) (x : Bits (n+n)) :
      split (flat (n+n) t)
        (U j (ket (pack (flat (n+n) t) (zeroBits t) x))) (zeroBits t) = F j x • ket x := by
    have h := hU (decode x) (bitvec b (l j),aux (l j)) (hflag _ _)
    rw [code_decode,key_code,← show j = key aux (l j) from hj] at h
    exact h
  have h₂ (j) (_ : P j) (x : Bits (n+n)) :
      ψ x * F j x = (Real.sin (GridAmplification.angle p):ℂ) * v (l j) x := by
    have h := hs (l j) (decode x)
    rw [code_decode] at h
    exact h
  obtain ⟨d,R,hd',hR,hproj⟩ := GridGrover.uniform A U c ψ P (fun j => v (l j)) _ F
    hA hc h₁ h₂
  obtain ⟨g,W,hg,hW,hout⟩ := GridGrover.physical ht hp d R P (fun j => v (l j))
    (fun j => z (l j)) (fun _ => δ) hR hproj (fun j _ => hd (l j))
  obtain ⟨G,hG,hout'⟩ := GridFlagAux.wrap (fun i => code (aux i)) W g hW
  refine ⟨G,hG.trans (Nat.add_le_add_right (hg.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hd'.trans (Nat.add_le_add_left hB _)) _))) _),
    ?_⟩
  intro α
  rw [hout',← (clean b (width I)).norm_map α]
  apply loaded_bound _ _ hε
  intro j
  have hgood : P (key aux (l j)) := by
    change key aux (l j) = key aux (low (I:=I) (b:=b) (key aux (l j)))
    rw [low_key]
  have h := (hout _ hgood).trans (he _)
  unfold l at h
  rw [low_key] at h
  exact h

end FourierSchur.GridGroverAssemble

end
end

-- Linear Occupation Eval
section

/-! Two fixed-point powering ladders evaluate the radial Gaussian and the
complex monomial without computing logarithms or phases. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Real ComplexConjugate
namespace FourierSchur.LinearOccupationEval
open FourierSchur.ElementaryFixed FourierSchur.LinearOccupationError
open FourierSchur.LinearOccupation
open FourierSchur.ElementaryPower (cpow one)

variable {p b : ℕ}

def rep (l : ℕ) : BitVec (l+1) := BitVec.ofNat (l+1) (2^l)

theorem rep_value (l : ℕ) : (rep l).toNat = 2^l := by
  rw [rep,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]

def factor (l : ℕ) : ℂ := ((1 / (2 * (2:ℝ)^l) : ℝ) : ℂ)

def seed (l : ℕ) (x : C p) : C p :=
  csub (one p) (cmul (cmul x (starWord x)) (LinearOccupationError.round p (factor l)))

def gaussian (l : ℕ) (x : C p) : C p := cpow (seed l x) (rep l)

def evaluate (l : ℕ) (x gamma : C p) (u : BitVec b) : C p :=
  let g := gaussian l x
  let y := cmul (cmul x (LinearOccupationError.round p unit)) g
  cmul (cmul gamma g) (cpow y u)

theorem factor_bound (l : ℕ) : ‖factor l‖ ≤ 1 := by
  rw [factor,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact (div_le_one (by positivity)).mpr (by
    linarith [show 1 ≤ (2:ℝ)^l from one_le_pow₀ (by norm_num)])

theorem exact_seed (l : ℕ) (z : ℂ) :
    1 - z * conj z * factor l = (euler (2^l) (‖z‖^2/2) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, factor,euler]
  push_cast
  ring

variable {B : ℝ} {l : ℕ} {x gamma : C p} {q c : ℂ}

theorem near_seed (s : Sized B p) (l : ℕ) (hq : ‖q‖ ≤ B) (hx : Near B 240 x q) :
    Near B 234 (seed l x) (euler (2^l) (‖q‖^2/2) : ℂ) := by
  have hs : 1 ≤ B^2 := one_le_pow₀ s.one
  have hq' : ‖q‖ ≤ B^2 := hq.trans (by nlinarith [s.one])
  have hh : ‖q * conj q‖ ≤ B^2 := by
    rw [norm_mul,Complex.norm_conj,← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hq 2
  have hf := (factor_bound l).trans hs
  have he := Near.mul (k := 237) s hx (hx.star s hq') hq'
    (by rw [Complex.norm_conj]; exact hq') (by decide)
  have hw := Near.mul (k := 234) s he ((s.round hf).weaken s (by decide)) hh hf (by decide)
  rw [← exact_seed]
  apply Near.one_sub s hw
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (factor_bound l)).trans hh

theorem near_gaussian (s : Sized B p) (hl : B^16 = 2^l)
    (hq : ‖q‖ ≤ B) (hx : Near B 240 x q) :
    Near B 11 (gaussian l x) (radial q) := by
  let r := ‖q‖^2/2
  let N := (2:ℕ)^l
  have hN : (0:ℕ) < N := by unfold N; positivity
  have hn : (N:ℝ) = B^16 := by unfold N; push_cast; exact hl.symm
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ B^2 := by unfold r; nlinarith [pow_le_pow_left₀ (norm_nonneg _) hq 2]
  have hnr := hr'.trans ((s.pow 2 16 (by decide)).trans_eq hn.symm)
  have hz : ‖(euler N r:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact euler_bound hN hr hnr
  have ht : (2:ℝ)^(4*(l+1)) ≤ B^65 := by
    rw [mul_add,mul_one,Nat.mul_comm 4 l,pow_add,pow_mul,← hl,← pow_mul]
    change B^64 * 2^4 ≤ _
    rw [show 65 = 64+1 by decide,pow_succ B 64]
    exact mul_le_mul_of_nonneg_left (by norm_num; exact s.lower) (pow_nonneg s.pos.le _)
  have ha := Near.power (k := 12) s (rep l) hz
    ((near_seed s l hq hx).weaken s (by decide)) ht (by decide)
  rw [rep_value] at ha
  have hb : ‖(euler N r:ℂ)^N - radial q‖ ≤ err B 12 := by
    rw [radial,neg_div,← Complex.ofReal_pow,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    refine (euler_exp hN hr hnr).trans ?_
    rw [hn]
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hr hr' 2)
      (pow_nonneg s.pos.le _)).trans_eq ?_
    rw [← pow_mul,div_eq_mul_inv]
    exact s.spend 12 4
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((euler N r:ℂ)^N) _).trans ?_
  refine (add_le_add ha hb).trans ?_
  rw [← two_mul,← s.spend 11 1,pow_one]
  exact mul_le_mul_of_nonneg_right (by linarith [s.lower]) ((norm_nonneg _).trans hb)

theorem evaluate_error (s : Sized B p) (hl : B^16 = 2^l) (hb : (2:ℝ)^(4*b) ≤ B)
    (hq : ‖q‖ ≤ B) (hx : Near B 240 x q) (hc : ‖c‖ ≤ 1) (hg : Near B 255 gamma c)
    (u : BitVec b) :
    Near B 3 (evaluate l x gamma u) (c * radial q * base q ^ u.toNat) := by
  have hs : 1 ≤ B^2 := one_le_pow₀ s.one
  have hd : ‖unit‖ ≤ B^2 := by nlinarith [unit_bound,s.lower]
  have hq' : ‖q‖ ≤ B^2 := hq.trans (by nlinarith [s.one])
  have hm : ‖q * unit‖ ≤ B^2 := by
    rw [norm_mul]
    exact (mul_le_mul hq unit_bound (norm_nonneg _) s.pos.le).trans (by nlinarith [s.lower])
  have h₁ := near_gaussian s hl hq hx
  have h₂ := Near.mul (k := 237) s hx ((s.round hd).weaken s (by decide)) hq' hd (by decide)
  have h₃ := Near.mul (k := 8) s (h₂.weaken s (by decide)) h₁ hm
    ((radial_bound _).trans hs) (by decide)
  have h₄ := Near.power (k := 6) (l := 1) s u (base_bound q) h₃ (by simpa using hb) (by decide)
  have h₅ := Near.mul (k := 8) s (hg.weaken s (by decide)) h₁ (hc.trans hs)
    ((radial_bound _).trans hs) (by decide)
  apply Near.mul (k := 3) s (h₅.weaken s (by decide)) h₄ _ _ (by decide)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (radial_bound _)).trans (hc.trans hs)
  · rw [norm_pow]
    exact (pow_le_one₀ (norm_nonneg _) (base_bound _)).trans hs

end FourierSchur.LinearOccupationEval

end
end

-- Linear Occupation Sampling
section

/-! # E.1. Cost and accuracy of a dyadic success amplitude -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open scoped Real
namespace FourierSchur.LinearOccupationSampling
open FourierSchur.Model FourierSchur.GridGaussian FourierSchur.GridCenters
open FourierSchur.GridWindow FourierSchur.GridSampling FourierSchur.GridAmplification
open FourierSchur.OccupationPreparation FourierSchur.GaussianPreparation
open FourierSchur.MPSCoordinates FourierSchur.LinearOccupationUniform

def count (κ b : ℕ) := 64 * κ * 2^b
def window (κ b : ℕ) := width κ (2^b) (step κ)
def midNo (κ : ℕ) := 2^(2*κ)/2
def gain (κ b : ℕ) := 4 * (window κ b:ℝ) * step κ * Real.sin (angle (count κ b))
def error (κ b : ℕ) := (80 + 16 * (κ:ℝ)*(2:ℝ)^b*2^b) * step κ
def signal (κ b : ℕ) (f : ℕ → ℕ → ℂ) (j k : ℕ) : ℂ :=
  (step κ:ℂ) / gain κ b * mask (window κ b) (midNo κ) j k * f j k

variable {κ b : ℕ}

theorem count_pos (hκ : 2 ≤ κ) (b : ℕ) : 1 ≤ count κ b := by
  unfold count
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem size_bound (hκ : 2 ≤ κ) (b : ℕ) :
    (κ:ℝ) * (2:ℝ)^b ≤ window κ b * step κ ∧
    (window κ b:ℝ) * step κ ≤ 2 * (κ:ℝ) * 2^b := by
  unfold window
  have h := radius κ (2^b) (positive_step κ)
  push_cast at h
  have h₁ : 1 ≤ (κ:ℝ) := by exact_mod_cast (by omega : 1 ≤ κ)
  have h₂ : 1 ≤ (κ:ℝ) * 2^b := one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ (by norm_num))
  exact ⟨h.1,by linarith [h.2,show step κ ≤ 1 from (GaussianDeficit.spacing_parameters κ hκ).2]⟩

theorem gain_bound (hκ : 2 ≤ κ) (b : ℕ) :
    1/64 ≤ gain κ b ∧ gain κ b ≤ 1/4 := by
  have hcount := count_pos hκ b
  let p := count κ b
  let z := (κ:ℝ) * 2^b
  have hp : (p:ℝ) = 64*z := by unfold p count z; push_cast; ring
  have hz : 1 ≤ z :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ κ by omega))
      (one_le_pow₀ (by norm_num))
  have hs := positive_step κ
  have hu := size_bound hκ b
  have ha := angle_bounds hcount
  obtain ⟨h₁,h₂⟩ := sin_bounds hcount
  change 0 ≤ Real.sin (angle p) at h₁
  change Real.sin (angle p) ≤ (p:ℝ)⁻¹ at h₂
  have hl : (1:ℝ)/(2*p+1) ≤ Real.sin (angle p) := by
    have h := Real.mul_abs_le_abs_sin (x := angle p)
      (by rw [abs_of_nonneg ha.1]; linarith [ha.2.1,Real.pi_pos])
    rw [abs_of_nonneg ha.1,abs_of_nonneg h₁] at h
    refine le_trans (le_of_eq ?_) h
    unfold angle
    have hpos := Real.pi_pos
    field_simp
    ring
  have hL : z ≤ window κ b * step κ := hu.1
  have hU : (window κ b:ℝ) * step κ ≤ 2*z := by rw [← mul_assoc]; exact hu.2
  unfold gain
  rw [mul_assoc 4]
  change _ ≤ 4*((window κ b:ℝ)*step κ) * Real.sin (angle p) ∧
    4*((window κ b:ℝ)*step κ) * Real.sin (angle p) ≤ _
  constructor
  · refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num))
      hl (by positivity) (by positivity))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left hU (by norm_num))
      h₂ h₁ (by positivity)).trans ?_
    rw [← div_eq_mul_inv,div_le_iff₀ (by rw [hp];linarith : (0:ℝ)<p)]
    linarith

theorem midpoint_error (hκ : 2 ≤ κ) {u : ℕ} (hu : u+1 ≤ 2^b) :
    ‖occupationState κ u - plane (2*κ) (fun j k =>
      (step κ:ℂ) * planeAt u (window κ b) (midNo κ) (step κ) j k)‖ ≤
      (16*(κ:ℝ)*2^b*2^b + 6) * step κ := by
  have hh := positive_step κ
  have hw := (size_bound hκ b).2
  have hu' : (u:ℝ) + 1 ≤ (2:ℝ)^b := by exact_mod_cast hu
  let w := window κ b
  let h := step κ
  have hs : 2 * (w:ℝ) * h * (4*((u:ℝ)+1)*h) ≤ 16*κ*2^b*2^b*h := by
    rw [mul_assoc 2]
    have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ 2 by norm_num))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu' (show (0:ℝ) ≤ 4 by norm_num))
        hh.le) (by positivity) (by positivity)
    exact h₁.trans_eq (by unfold h; ring)
  have htail : Real.exp (-((w:ℝ)*h)^2/2) * 2^(u+1) ≤ (6*h)^2 := by
    have he : Real.exp 3 ≤ 6^2 := by
      rw [show (3:ℝ)=↑(3:ℕ)*1 by norm_num,Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le (show Real.exp 1 ≤ 3 by
        linarith [Real.exp_one_lt_d9]) 3).trans (by norm_num)
    rw [mul_pow (6:ℝ) h]
    exact (paper_tail κ (2^b) u hκ hu hh).trans
      (mul_le_mul he (pow_le_pow_left₀ (tolerance_pos _).le
        (GaussianDeficit.spacing_parameters κ hκ).1 2) (sq_nonneg _) (by norm_num))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  unfold occupationState
  rw [plane_dist_sq]
  refine (plane_samples _ _ w (midNo κ) hh).trans ?_
  rw [← mul_pow]
  refine (add_le_add (pow_le_pow_left₀ (by unfold h; positivity) hs 2) htail).trans ?_
  unfold h
  nlinarith [show 0 ≤ (16*(κ:ℝ)*2^b*2^b*step κ)*(6*step κ) by positivity]

theorem sample_error (hκ : 2 ≤ κ) {u : ℕ} (hu : u+1 ≤ 2^b) (f : ℕ → ℕ → ℂ)
    (hf : ∀ j < 2^(2*κ), ∀ k < 2^(2*κ),
      ‖f j k - (gain κ b:ℂ) * wave u (mid (step κ) (GridWindow.index (midNo κ) j),
        mid (step κ) (GridWindow.index (midNo κ) k))‖ ≤ ((2:ℝ)^(2*κ))⁻¹) :
    ‖plane (2*κ) (signal κ b f) - occupationState κ u‖ ≤ error κ b := by
  let g := fun j k => (step κ:ℂ) * planeAt u (window κ b) (midNo κ) (step κ) j k
  let N := (2:ℝ)^(2*κ)
  have hN : 0 < N := by unfold N; positivity
  have hh := positive_step κ
  have hr := (gain_bound hκ b).1
  have hpos : 0 < gain κ b := by linarith
  have hp : (step κ) / gain κ b ≤ 64 * step κ := by
    rw [div_le_iff₀ hpos]
    linarith [mul_le_mul_of_nonneg_left hr hh.le]
  have hpt (ij : Fin (2^(2*κ)) × Fin (2^(2*κ))) :
      ‖signal κ b f ij.1 ij.2 - g ij.1 ij.2‖ ≤ 64*step κ*N⁻¹ := by
    let i := ij.1.val
    let j := ij.2.val
    unfold signal g planeAt mask
    split
    · rw [mul_one]
      have hn : (gain κ b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      rw [show ∀ a c : ℂ, (step κ:ℂ)/gain κ b*a - step κ*c =
        (step κ:ℂ)/gain κ b*(a - (gain κ b:ℂ)*c) by intros; field_simp]
      rw [norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_pos hpos,abs_of_pos hh]
      exact mul_le_mul hp (hf i ij.1.isLt j ij.2.isLt) (norm_nonneg _) (by positivity)
    · simp only [mul_zero,zero_mul,sub_zero,norm_zero]
      positivity
  have hsum : ‖plane (2*κ) (signal κ b f) - plane (2*κ) g‖ ≤ 64 * step κ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [plane_dist_sq]
    refine (Finset.sum_le_sum fun ij _ => pow_le_pow_left₀ (norm_nonneg _) (hpt ij) 2).trans ?_
    rw [Finset.sum_const, Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    change N * N * _ ≤ _
    exact le_of_eq (by field_simp)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (plane (2*κ) g) _).trans ?_
  rw [norm_sub_rev (plane (2*κ) g)]
  refine (add_le_add hsum (midpoint_error hκ hu)).trans ?_
  unfold error
  linarith
end FourierSchur.LinearOccupationSampling

end
end

-- Small Amplify Robust
section

/-! A.7. Perturbation of just the successful block of a unitary.

The actual circuit is allowed arbitrary behaviour outside the promised
subspace. Both reflection errors follow from the same compressed block
estimate. In particular there is no assumption on a unitary completion
of the ideal induction step. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.SmallAmplify
open Model Real GridAmplification
open scoped InnerProductSpace

variable {n p : ℕ} {δ : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {X Y : E →ₗᵢ[ℂ] Space n} {U S D : UnitaryOn n}

def Accuracy (U : UnitaryOn n) (X Y : E →ₗᵢ[ℂ] Space n) (p : ℕ) (δ : ℝ) : Prop :=
  ∀ v x, ‖⟪Y v,U (X x)⟫_ℂ - (sin (angle p):ℂ) * ⟪v,x⟫_ℂ‖ ≤ ‖v‖ * (δ*‖x‖)

theorem Accuracy.symm (h : Accuracy U X Y p δ) : Accuracy U.symm Y X p δ := by
  intro v x
  rw [← U.inner_map_map (X v) (U.symm _), LinearIsometryEquiv.apply_symm_apply,
    ← Complex.norm_conj, map_sub, map_mul, Complex.conj_ofReal, inner_conj_symm,
    inner_conj_symm]
  exact (h x v).trans_eq (by ring)

variable [CompleteSpace E]

theorem Accuracy.project (hd : 0 ≤ δ) (h : Accuracy U X Y p δ) (x : E) :
    ∃ z : E, (∀ v, ⟪Y v, U (X x) - Y z⟫_ℂ = 0) ∧
      ‖Y z - (sin (angle p):ℂ) • Y x‖ ≤ δ * ‖x‖ := by
  let z := ContinuousLinearMap.adjoint Y.toContinuousLinearMap (U (X x))
  have hz (v : E) : ⟪v,z⟫_ℂ = ⟪Y v,U (X x)⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_right Y.toContinuousLinearMap _ _
  refine ⟨z, fun v => ?_, ?_⟩
  · rw [inner_sub_right,Y.inner_map_map,hz,sub_self]
  rw [← map_smul, ← map_sub, LinearIsometry.norm_map]
  let u := z - (sin (angle p):ℂ) • x
  have hu : ‖⟪u,u⟫_ℂ‖ ≤ ‖u‖ * (δ*‖x‖) := by
    change ‖⟪u,z - _ • x⟫_ℂ‖ ≤ _
    rw [inner_sub_right,inner_smul_right,hz]
    exact h u x
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm,sq] at hu
  rcases (norm_nonneg u).eq_or_lt with he|he
  · change ‖u‖ ≤ _
    rw [← he]
    exact mul_nonneg hd (norm_nonneg _)
  exact le_of_mul_le_mul_left hu he

theorem Accuracy.mark (hd : 0 ≤ δ) (h : Accuracy U X Y p δ)
    (hs : Marks S Y) (x : E) :
    ‖S (U (X x)) - (U (X x) - (2*(sin (angle p):ℂ)) • Y x)‖ ≤ 2*δ*‖x‖ := by
  obtain ⟨z,hz,he⟩ := h.project hd x
  have eqn := hs.2 _ hz
  rw [map_sub,hs.1,sub_eq_iff_eq_add] at eqn
  rw [eqn,show U (X x) - Y z + -Y z - (U (X x) - (2*(sin (angle p):ℂ)) • Y x) =
    -(2:ℂ) • (Y z - (sin (angle p):ℂ) • Y x) by module]
  rw [norm_smul,norm_neg,Complex.norm_ofNat]
  linarith

theorem Accuracy.reflect (hd : 0 ≤ δ) (h : Accuracy U X Y p δ)
    (hr : Reflects D X) (x : E) :
    ‖D (U.symm (Y x)) - ((2*(sin (angle p):ℂ)) • X x - U.symm (Y x))‖ ≤
      2*δ*‖x‖ := by
  obtain ⟨z,hz,he⟩ := h.symm.project hd x
  have eqn := hr.2 _ hz
  rw [map_sub,hr.1,sub_eq_iff_eq_add] at eqn
  rw [eqn,show -(U.symm (Y x) - X z) + X z -
      ((2*(sin (angle p):ℂ)) • X x - U.symm (Y x)) =
      (2:ℂ) • (X z - (sin (angle p):ℂ) • X x) by module]
  rw [norm_smul,Complex.norm_ofNat]
  linarith

end FourierSchur.SmallAmplify

end
end

-- Count Assembly
section

/-! E.2. Preparation and erasure use disjoint scratch on the same
data and count registers. A coherent input may be supported on a
proper subset of labels. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CountAssembly
open Model Control GridFlagAux CountLayout
open ExactThree (zeroBits ket)
open scoped Classical

variable {n a t r b : ℕ} {X : Type}

def layout (n b : ℕ) (s : Layout a t r) : Layout (n+a+b) (n+t+b) r :=
  promote (nest (flat (n+a) b) (promote (flat n a) s)) (turn (flat r b))

theorem split_layout (s : Layout a t r) (v : Space (n+a+b)) (j : Bits b) (y : Bits r) :
    split (flat (n+t) b) (split (layout n b s) v y) j =
    split (promote (flat n a) s) (split (flat (n+a) b) v j) y := by
  rw [layout, split_promote, pack_turn, split_nest]

theorem embed_control (s : Layout a t r) (v : Space n) (i : Bits b) :
    embed (layout n b s) (branch i (clean n t v)) = branch i (clean n a v) := by
  apply (split (layout n b s)).injective
  apply PiLp.ext
  intro y
  apply (split (flat (n+t) b)).injective
  apply PiLp.ext
  intro j
  rw [block,split_layout,branch_at]
  have h : split (promote (flat n a) s) (clean n a v) y =
      if y = zeroBits r then clean n t v else 0 := promote_block (flat n a) s v y
  by_cases hj : j = i <;> by_cases hy : y = zeroBits r <;>
    simp only [hj,hy,ite_false,if_pos,branch_at,map_zero,PiLp.zero_apply] at h ⊢ <;>
    first | rfl | exact h.symm

theorem ket_clean (n t : ℕ) : clean n t (ket (zeroBits n)) = ket (zeroBits (n+t)) := by
  have h : pack (flat n t) (zeroBits t) (zeroBits n) = zeroBits (n+t) := pack_zero _
  rw [← h]
  exact branch_ket (zeroBits t) (zeroBits n)

theorem compose (S : Finset X) (f : X → Bits b) (v : X → Space n)
    (G : Circuit (n+t+b)) (D : Circuit (n+r+b)) (δ ε : ℝ)
    (hg : ∀ α : X → ℂ, ‖run G (∑ x ∈ S, α x • branch (f x) (ket (zeroBits (n+t)))) -
      ∑ x ∈ S, α x • branch (f x) (clean n t (v x))‖ ≤ δ * Real.sqrt (∑ x ∈ S, ‖α x‖^2))
    (hd : ∀ α : X → ℂ, ‖run D (∑ x ∈ S, α x • branch (f x) (clean n r (v x))) -
      ∑ x ∈ S, α x • branch (zeroBits b) (clean n r (v x))‖ ≤ ε * Real.sqrt (∑ x ∈ S, ‖α x‖^2)) :
    ∃ H : Circuit (n+(t+r)+b), H.length = G.length+D.length ∧ ∀ α : X → ℂ,
      ‖run H (∑ x ∈ S, α x • branch (f x) (ket (zeroBits (n+(t+r))))) -
        branch (zeroBits b) (clean n (t+r) (∑ x ∈ S, α x • v x))‖ ≤
          (δ+ε) * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by
  let e := layout n b (flat t r)
  let j := layout n b (turn (flat t r))
  refine ⟨place e G ++ place j D,by rw [List.length_append,place_length,place_length],?_⟩
  intro α
  have h₁ := hg α
  rw [← (embed e).norm_map,map_sub,← active] at h₁
  have h₀ (i : Bits b) : embed e (branch i (ket (zeroBits (n+t)))) =
      branch i (ket (zeroBits (n+(t+r)))) := by
    rw [← ket_clean n t,← ket_clean n (t+r)]
    exact embed_control _ _ _
  simp only [map_sum (embed e),map_smul (embed e),h₀] at h₁
  have h₂ := hd α
  rw [← (embed j).norm_map,map_sub,← active] at h₂
  simp only [map_sum (embed j),map_smul (embed j)] at h₂
  unfold e at h₁
  unfold j at h₂
  simp only [embed_control] at h₁ h₂
  rw [run_append,add_mul,map_sum (clean n (t+r)),map_sum (branch (zeroBits b))]
  simp only [map_smul (clean n (t+r)),map_smul (branch (zeroBits b))]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (run (place j D) (∑ x ∈ S, α x • branch (f x) (clean n (t+r) (v x)))) _).trans ?_
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact add_le_add h₁ h₂

end FourierSchur.CountAssembly

end
end

-- Reach Base
section

/-! # Promised transformations with different input and output widths -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur
open Model NandCompiler Control
variable {X : Type} {n m N : ℕ}

def widthCast (e : n = m) : Space n ≃ₗᵢ[ℂ] Space m := by
  subst m
  exact LinearIsometryEquiv.refl _ _

def ReachPad (h : n ≤ N) : Space n →ₗᵢ[ℂ] Space N :=
  (widthCast (Nat.add_sub_of_le h)).toLinearIsometry.comp (clean n (N-n))

def Reach (x : X → Space n) (y : X → Space m) (B : ℕ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, N ≤ n+B ∧ N ≤ m+B ∧
    ∃ c : Circuit N, c.length ≤ B ∧ ∀ i, run c (ReachPad hn (x i)) = ReachPad hm (y i)

def Close (x : X → Space n) (y : X → Space m) (B : ℕ) (δ : ℝ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, N ≤ n+B ∧ N ≤ m+B ∧
    ∃ c : Circuit N, c.length ≤ B ∧ ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ

theorem ReachPad_add (a : ℕ) : ReachPad (Nat.le_add_right n a) = clean n a := by
  have h (b : ℕ) (hb : n+b = n+a) :
      (widthCast hb).toLinearIsometry.comp (clean n b) = clean n a := by
    obtain rfl := Nat.add_left_cancel hb
    rfl
  exact h _ _

theorem ReachPad_ket (h : n ≤ N) (x : Bits n) :
    ReachPad h (ket x) = ket (fun i => if hi : i.val < n then x ⟨i,hi⟩ else false) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ReachPad_add,clean_ket]
  congr 1
  funext i
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Layout (n+a) n a).surjective i
  cases i with
  | inl i =>
    rw [show finSumFinEquiv (.inl i : Fin n ⊕ Fin a) = left n a i from rfl,join_left]
    rw [dif_pos (show (left n a i).val < n from i.isLt)]
    rfl
  | inr j =>
    rw [show finSumFinEquiv (.inr j : Fin n ⊕ Fin a) = right n a j from rfl,join_right]
    rw [dif_neg (show ¬(right n a j).val < n by change ¬n+j.val < n; omega)]
    rfl

end FourierSchur

end
end

-- Shear End Layout
section

/-! # E.3, insertion of the clean shear between preparation and decoding

Logical wires are relabeled statically. The occupation encoder's former
scratch and count wires are spectators, so the shear and its adjoint
incur no gates for this change of layout.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.ShearEndLayout

open Model Control CountLayout GridFlagAux NandCompiler
open ExactThree (zeroBits)

variable {n m d t b w a : ℕ}

def rearrange (e : Fin n ≃ Fin m) : Space n ≃ₗᵢ[ℂ] Space m :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr e (Equiv.refl Bool))

theorem rearrange_apply (e : Fin n ≃ Fin m) (x : Space n) (i : Bits m) :
    rearrange e x i = x (i ∘ e) := by
  rfl

def adjust (L : Layout n m b) (e : Fin d ≃ Fin m) : Layout n d b :=
  (Equiv.sumCongr e (Equiv.refl _)).trans L

theorem adjust_pack (L : Layout n m b) (e : Fin d ≃ Fin m) (y : Bits b) (i : Bits m) :
    pack L y i = pack (adjust L e) y (i ∘ e) := by
  funext k
  obtain ⟨k,rfl⟩ := (adjust L e).surjective k
  cases k with
  | inl k =>
    rw [pack_left (adjust _ _)]
    exact pack_left L y i (e k)
  | inr k =>
    rw [pack_right (adjust _ _)]
    exact pack_right L y i k

theorem adjust_embed (L : Layout n m b) (e : Fin d ≃ Fin m) (x : Space d) :
    embed (adjust L e) x = embed L (rearrange e x) := by
  apply (split L).injective
  apply PiLp.ext
  intro y
  apply PiLp.ext
  intro i
  rw [block,split_pack,adjust_pack L e,← split_pack,block]
  split
  · rfl
  · rfl

def combined (d t b w : ℕ) : Layout (d+t+b+w) (d+w) (t+b) :=
  promote (nest (flat (d+t+b) w) (nest (flat (d+t) b) (flat d t))) (turn (flat (t+b) w))

theorem split_combined (v : Space (d+t+b+w)) (i : Bits w) (y : Bits b) (z : Bits t) :
    split (flat d w) (split (combined d t b w) v (pack (flat t b) y z)) i =
      split (flat d t) (split (flat (d+t) b) (split (flat (d+t+b) w) v i) y) z := by
  rw [combined, split_promote, pack_turn, split_nest, split_nest]

theorem pack_zeros (y : Bits b) (z : Bits t) :
    pack (flat t b) y z = zeroBits (t+b) ↔ y = zeroBits b ∧ z = zeroBits t := by
  rw [← show pack (flat t b) (zeroBits b) (zeroBits t) = zeroBits _ from pack_zero _]
  exact pack_eq _ _ _ _ _

theorem extract (v : Space (d+w)) (i : Bits w) :
    split (flat (d+t+b) w) (embed (combined d t b w) v) i =
      branch (zeroBits b) (clean d t (split (flat d w) v i)) := by
  apply (split (flat (d+t) b)).injective
  apply PiLp.ext
  intro y
  apply (split (flat d t)).injective
  apply PiLp.ext
  intro z
  rw [← split_combined, block,branch_at]
  simp only [pack_zeros]
  have hz : split (flat d t) (clean d t (split (flat d w) v i)) z =
      if z = zeroBits t then split (flat d w) v i else 0 := clean_block _ _
  by_cases hy : y = zeroBits b
  · rw [if_pos hy, hz]
    by_cases h : z = zeroBits t <;> simp [hy,h]
  · simp [hy]

theorem outer (e : Layout n m b) (x : Space m) :
    embed (nest (flat n a) e) x = clean n a (embed e x) := by
  apply (split (nest (flat n a) e)).injective
  apply PiLp.ext
  intro r
  obtain ⟨u,v,rfl⟩ := pack_surj (flat b a) r
  rw [block,split_nest]
  simp only [pack_zeros]
  have hz : split (flat n a) (clean n a (embed e x)) u =
      if u = zeroBits a then embed e x else 0 := clean_block _ _
  rw [hz]
  by_cases h : u = zeroBits a <;> simp [h,block]

abbrev Sites (d t b w : ℕ) := d+t+b+w

def logical (e : Fin n ≃ Fin (d+w)) (t b a : ℕ) :
    Layout (Sites d t b w + a) n (t+b+a) :=
  nest (flat (Sites d t b w) a) (adjust (combined d t b w) e)

def insert (w a : ℕ) (J : Circuit (d+t+b)) : Circuit (Sites d t b w + a) :=
  place (flat _ a) (place (flat _ w) J)

theorem insert_length (w a : ℕ) (J : Circuit (d+t+b)) :
    (insert (d:=d) (t:=t) (b:=b) w a J).length = J.length := by
  rw [insert, place_length, place_length]

theorem insert_bound (e : Fin n ≃ Fin (d+w)) (J : Circuit (d+t+b)) (x : Space n)
    (y : Space (Sites d t b w)) :
    ‖run (insert w a J) (clean _ a y) - embed (logical e t b a) x‖ ^ 2 =
      ∑ i : Bits w, ‖run J (split (flat (d+t+b) w) y i) -
        branch (zeroBits b) (clean d t (split (flat d w) (rearrange e x) i))‖ ^ 2 := by
  rw [logical,outer,adjust_embed,insert]
  have hh (c : Circuit (Sites d t b w)) :
      run (place (flat _ a) c) (clean _ a y) = clean _ a (run c y) :=
    active (flat _ a) c y
  rw [hh,← map_sub,LinearIsometry.norm_map,← (split (flat (d+t+b) w)).norm_map,
    map_sub,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => by rw [PiLp.sub_apply,place_run,extract]

end FourierSchur.ShearEndLayout

end
end

-- Sign Room
section

/-! # Clean workspace extension on a promised subspace -/
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace FourierSchur.SignRoom
open Model GateBounds SignReduction Control Tableaux
variable {n a b : ℕ}

theorem enlarge (C : Circuit (n+a)) (hab : a ≤ b) :
    ∃ D : Circuit (n+b), D.length = C.length ∧
      ∀ x y, ‖run D (clean n b x) - clean n b y‖ =
        ‖run C (clean n a x) - clean n a y‖ := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
  let e := CountLayout.append n a d
  refine ⟨place e C,place_length e C,fun x y => ?_⟩
  rw [CountLayout.regroup,CountLayout.regroup,CountLayout.active,
    ← map_sub,LinearIsometry.norm_map]

theorem exact_on {ι : Type} {u v : ι → Space n} (C : Circuit (n+a)) (hab : a ≤ b)
    (h : ∀ i, run C (clean n a (u i)) = clean n a (v i)) :
    ∃ D : Circuit (n+b), D.length = C.length ∧
      ∀ i, run D (clean n b (u i)) = clean n b (v i) := by
  obtain ⟨D,hl,he⟩ := enlarge C hab
  refine ⟨D,hl,fun i => sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
  rw [he,h,sub_self,norm_zero]

def Pair (E : Code (Images n) (Pairs n)) (k : ℕ) : Prop :=
  ∃ a : ℕ, a ≤ k ∧ ∃ A B : Circuit (E.wires + a),
    A.length + B.length ≤ k ∧
    (∀ x, run A (clean E.wires a (load E.input x)) = clean _ a (load E.input (pre x))) ∧
    (∀ y, run B (clean E.wires a (load E.output y)) = clean _ a (load E.output (post y)))

theorem compose {E : Code (Images n) (Pairs n)} {p q : ℕ}
    (ha : ∃ a : ℕ, a ≤ p ∧ ∃ A : Circuit (E.wires + a), A.length ≤ p ∧
      ∀ x, run A (clean E.wires a (load E.input x)) = clean _ a (load E.input (pre x)))
    (hb : ∃ b : ℕ, b ≤ q ∧ ∃ B : Circuit (E.wires + b), B.length ≤ q ∧
      ∀ y, run B (clean E.wires b (load E.output y)) = clean _ b (load E.output (post y))) :
    Pair E (p+q) := by
  obtain ⟨a,hap,A,hl,hA⟩ := ha
  obtain ⟨b,hbq,B,hm,hB⟩ := hb
  obtain ⟨A',hl',hA'⟩ := exact_on (u := load E.input) (v := fun x => load E.input (pre x))
    A (show a ≤ p+q by omega) hA
  obtain ⟨B',hm',hB'⟩ := exact_on (u := load E.output) (v := fun y => load E.output (post y))
    B (show b ≤ p+q by omega) hB
  exact ⟨p+q,le_rfl,A',B',by omega,hA',hB'⟩

theorem transfer {D : Data} {w k : ℕ} {g ε : ℝ} (hs : Pair (D.F n) k)
    (h : (narrow D n w).has g ε) : (short D n w).both (g + k) ε := by
  apply GateBounds.reverse
  obtain ⟨a,C,hC,h⟩ := h
  change Circuit ((D.F n).wires + a) at C
  obtain ⟨b,_,A,B,hb,hA,hB⟩ := hs
  let m := max a b
  obtain ⟨C',hc',ec⟩ := enlarge C (show a ≤ m from le_max_left _ _)
  obtain ⟨A',ha',ea⟩ := exact_on (u := load (D.F n).input)
    (v := fun x => load (D.F n).input (pre x)) A (show b ≤ m from le_max_right _ _) hA
  obtain ⟨B',hb',eb⟩ := exact_on (u := load (D.F n).output)
    (v := fun y => load (D.F n).output (post y)) B (show b ≤ m from le_max_right _ _) hB
  refine ⟨m,A' ++ C' ++ B',?_,?_⟩
  · change ((A' ++ C' ++ B').length : ℝ) ≤ g + k
    rw [append_cost, append_cost, ha', hc', hb', Nat.cast_add, Nat.cast_add]
    rw [add_comm (A.length : ℝ), add_assoc]
    exact add_le_add hC (by exact_mod_cast hb)

  rintro _ _ ⟨x,hx,rfl,rfl⟩ hu
  have hu' : ‖load (D.F n).input (pre x)‖ = 1 := by
    rw [← (clean _ m).norm_map, ← ea, (run A').norm_map, (clean _ m).norm_map]
    exact hu
  have h' := h _ _ ⟨pre x,(cut D.R x).mp hx,rfl,rfl⟩ hu'
  change ‖run (A' ++ C' ++ B') (clean (D.F n).wires m (load (D.F n).input x)) -
    clean (D.F n).wires m (load (D.F n).output (qft D.R x))‖ ≤ ε
  rw [run_append, run_append, ea, identity D.R x, ← eb, ← map_sub, (run B').norm_map, ec]
  exact h'

end FourierSchur.SignRoom

end
end

-- Grid Expansion
section

/-!
# Lemma G.3 and formal accuracy for positive-degree seed expansions

The grid exponent H is called B in Algorithm G.1. For seed profile
bounds L^c, D ≥ 2c+12 and H ≥ max(D+5,4c+41) suffice. The choice is
uniform in ν. Every target is the solution of the given Dyson equation.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.GridSymbol

open FreeWords Pulse GridPrimitive DuhamelPower

variable {ι : Type} {A : ℕ → Field ι} {Y : ℝ → Series ι} {S : Seed ι}
  {L k c D H : ℕ} {ν : ℝ}

def ExactSeed (L k : ℕ) (ν : ℝ) (S : Seed ι) (A : ℕ → Field ι) : Prop :=
  ∀ t θ w : ℝ, (↑(run (pulseUnit L) (S t θ (a ν+w) w)) : Jet ι L) =
    1 + ((w^k*(a ν+w):ℝ):ℂ) • total L A t θ w

def Result (L k c D H : ℕ) (ν : ℝ) (Y : ℝ → Series ι) (S : Seed ι) : Prop :=
  ∃ hρ : 0 < ((L:ℝ)^D)⁻¹,
    (∃ U, Dyson L hρ Y U) ∧
    ∀ U, Dyson L hρ Y U →
      GridConclusion L k ν ((L:ℝ)^H)⁻¹ ((L:ℝ)^D)⁻¹ 2
        (2*(growth L c)^(2*L)) S (U 1) ∧
      weight L ((L:ℝ)^D)⁻¹ (series (pulseWord S L k ν ((L:ℝ)^H)⁻¹).reverse - U 1) ≤
        ((L:ℝ)^(2*L))⁻¹

theorem expansion (hL : 4 ≤ L) (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hD : 2*c+12 ≤ D) (hH : D+5 ≤ H) (hc : 4*c+41 ≤ H)
    (ha : SeedBounds L ((L:ℝ)^c) A)
    (hs : ExactSeed L k ν S A) (ho : Origin L ν A Y) :
    Result L k c D H ν Y S := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hρ : 0 < ((L:ℝ)^D)⁻¹ := by positivity
  have hz : 0 < ((L:ℝ)^H)⁻¹ := by positivity
  have hp := growth_params hL (show 0 < k by omega) hν c
  have hm := growth_dominates hL c
  have hm' := hp.base.trans hm
  have hm₀ : 0 < growth L c := zero_lt_one.trans_le hm'
  have hsmall := growth_small hL hD
  obtain ⟨E,he⟩ := construct hp ha hm (growth_bound hL c) (le_refl L)
  refine ⟨hρ, he.exists_dyson hρ ho, ?_⟩
  intro U hu
  have hd := he.dynamics ha hp hm hsmall ho hu
  have hlocal := localized hL hp.pos hν hz (growth_order hL hD hH) hp.le_one hρ hm'
    hsmall he.initial ha.constant he.estimate (ha.control hp hm) hs he.shift
  have result := assemble_threshold hL hH (show 4*c+28+13 ≤ H by omega) hρ hk hν
    (by norm_num : (0:ℝ) ≤ 2)
    (by positivity : 0 ≤ 2*((growth L c)⁻¹)⁻¹^(2*L)) (growth_grid hL c)
    hsmall hp.radius (by rw [inv_mul_cancel₀ hm₀.ne']) he.initial he.estimate hd hlocal
  simpa only [inv_inv] using result

end FourierSchur.GridSymbol

end
end

-- Grid Seed Estimate
section

/-! # G.3. The full seed coefficient estimate -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridSeed
open GridSymbol FreeWords DuhamelPower Pulse PowerSeries
variable {ι : Type*} {N n : ℕ} {B C D G a : ℝ}

theorem amplitude_price (hn : 0 < n) (hd : 0 < D) {M K : ℝ}
    (hm : M ≤ D^n) (hk : 0 ≤ K)
    (hB : ((N:ℝ)+1)*D*K ≤ B) :
    ((N:ℝ)+1)*1*(M*K^n) ≤ B^n := by
  have hN : 1 ≤ (N:ℝ)+1 := by simp
  rw [mul_one]
  calc
    _ ≤ ((N:ℝ)+1)*(D^n*K^n) := by gcongr
    _ ≤ ((N:ℝ)+1)^n*(D^n*K^n) := by
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hN hn.ne') (by positivity)
    _ = (((N:ℝ)+1)*D*K)^n := by rw [mul_pow,mul_pow,mul_assoc]
    _ ≤ B^n := pow_le_pow_left₀ (by positivity) hB _

variable (g : ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ)
    (ha : |a| ≤ 1) (hB : 0 ≤ B) (hG : 1 ≤ G) (hC : 1 ≤ C)
    (hgc : ∀ i, Bound N B 1 True (markedCost N G C)
      (fun t θ _ => factor g c t θ i • letter i))
include ha hB hG hC hgc

theorem bound_reduced (P : Poly (Tag ι)) (hp : DuhamelDynkin.Pure n P) :
    Bound N B n True (mass P*budget N G C ^ n)
      (fun t θ w => reduced (profile g c t θ) ((a:ℂ)+w) P) := by
  let F : FreeMonoid (Tag ι) → GridSymbol.Field ι := fun u t θ w =>
    P.coeff u • delta (factor g c t θ) ((a:ℂ)+w) u.toList
  have h : ∀ u ∈ P.coeff.support, Bound N B n True
      (‖P.coeff u‖ * budget N G C ^ n) (F u) := by
    intro u hu
    have hw := bound_delta g c ha hB hG hC hgc u.toList
    rw [hp u hu] at hw
    exact hw.smul (P.coeff u)
  have hs := Bound.sum P.coeff.support F (fun u => ‖P.coeff u‖ * budget N G C ^ n) h
  have he : (∑ u ∈ P.coeff.support, F u) =
      (fun t θ w => reduced (profile g c t θ) ((a:ℂ)+w) P : GridSymbol.Field ι) := by
    funext t θ w
    simp only [reduced,Finset.sum_apply,F]
    rfl
  rw [he,← Finset.sum_mul] at hs
  exact hs

theorem bound_amplitude (k : ℕ) (v : Word (Tag ι))
    (hd : 0 < D) (hv : 8*charge id v ≤ D)
    (hlim : ((N:ℝ)+1)*D*budget N G C ≤ B)
    (n : ℕ) (hn : 0 < n) :
    Bound N B n True (B^n) (coeff n (amplitude k a g c v)) := by
  rw [amplitude,coeff_mk]
  split
  · exact (Bound.zero N B n True).mono le_rfl id (by positivity)
  · let P := coeff n (series v.reverse)
    have hm : mass P ≤ D^n := word_mass v.reverse D hd (by rw [charge_flip]; exact hv) n
    have hr := bound_reduced g c ha hB hG hC hgc P (homogeneous_series _ n)
    have hs := (bound_power N hB (n-k) (1:Poly ι) mass_one.le).mul hr hB
    have he : ((fun _ _ w => w^(n-k) • (1:Poly ι)) *
        (fun t θ w => reduced (profile g c t θ) ((a:ℂ)+w) P) : GridSymbol.Field ι) =
        fun t θ w => w^(n-k) • reduced (profile g c t θ) ((a:ℂ)+w) P := by
      funext t θ w
      simp only [Pi.mul_apply,smul_mul_assoc,one_mul]
    rw [he] at hs
    exact hs.mono (by simp) (by simp) (amplitude_price hn hd hm (budget_pos N hG hC).le hlim)

end FourierSchur.GridSeed

end
end

-- Grid Graded
section

/-!
# Word-graded expansion in Lemma G.3

The projection onto words of a prescribed length is contractive and
commutes with convolution by the homogeneous seed. Therefore applying
it to the constructed family preserves all estimates, the characteristic
equation and the local translation bounds.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.GridSymbol

open FreeWords DuhamelDynkin PowerSeries Finset GridPrimitive
variable {ι : Type} {A E : ℕ → Field ι} {L n k : ℕ} {B M C ν r : ℝ}

theorem select_other {u : Poly ι} (h : Pure n u) {m : ℕ} (hm : m ≠ n) :
    coeff m (grade u) = 0 := by
  apply MonoidAlgebra.coeff_injective
  ext w
  rw [coeff_grade]
  split
  · rename_i hw
    have hzero : u.coeff w = 0 := Finsupp.notMem_support_iff.mp fun ha => hm (hw.trans (h w ha))
    simp [hzero]
  simp

theorem select_mul {u : Poly ι} (h : Pure n u) (m : ℕ) (v : Poly ι) :
    select (n+m) (u*v) = u * select m v := by
  change coeff (n+m) (grade (u*v)) = _
  rw [map_mul,coeff_mul,sum_eq_single_of_mem (n,m) (by simp)]
  · exact congrArg (fun x => x * select m v) (select_fixed h)
  intro p hp hne
  have hp' := mem_antidiagonal.mp hp
  have hne' : p.1 ≠ n := by
    intro hn
    exact hne (Prod.ext hn (by omega))
  rw [select_other h hne',zero_mul]

def projectField (n : ℕ) (F : Field ι) : Field ι := fun t θ w => select n (F t θ w)

def wordPart (E : ℕ → Field ι) (n : ℕ) := projectField n (E n)

def Graded (L : ℕ) (A : ℕ → Field ι) := ∀ n ≤ L, ∀ t θ w, Pure n (A n t θ w)

theorem graded_wordPart (L : ℕ) (E : ℕ → Field ι) : Graded L (wordPart E) :=
  fun n _ _ _ _ => select_pure n _

theorem source_wordPart (ha : Graded L A) (hn : n ≤ L) :
    source A (wordPart E) n = projectField n (source A E n) := by
  funext t θ w
  simp only [source,projectField,wordPart,Finset.sum_apply,Pi.mul_apply,map_sum]
  refine sum_congr rfl fun p hp => ?_
  have hs := mem_antidiagonal.mp hp
  rw [← hs,select_mul (ha p.1 (by omega) _ _ _)]

theorem Expansion.project {F : Field ι} (h : Expansion (4*L) B r n True C F) :
    Expansion (4*L) B r n True C (projectField n F) := by
  induction h with
  | zero =>
    rw [show projectField n (0 : Field ι) = 0 from by funext t θ w; exact map_zero _]
    exact .zero
  | @one a m j u c hu hm hf =>
    have he : projectField n (atom a m j u) = atom a m j (select n u) := by
      funext t θ w
      simp only [projectField,atom,map_smul]
    rw [he]
    exact .one ((select_mass n u).trans hu) hm hf
  | @add c d f g _ _ ih ig =>
    rw [show projectField n (f+g) = projectField n f + projectField n g
      from by funext t θ w; exact map_add _ _ _]
    exact ih.add ig
  | weaken _ h ih => exact ih.weaken h

theorem Constructed.pure_part (h : Constructed L L k ν B r M A E) (ha : Graded L A) :
    Constructed L L k ν B r M A (wordPart E) := by
  refine ⟨?_, fun i hi hi' => (h.estimate i hi hi').project, ?_, ?_⟩
  · funext t θ w
    rw [wordPart,projectField,h.initial]
    exact select_fixed (by rw [Pi.one_apply,Pi.one_apply,Pi.one_apply,MonoidAlgebra.one_def]
                           exact Pure.single _ _ rfl)
  · intro i hi V _ _ T t
    rw [source_wordPart ha hi]
    exact h.ode i hi V (T.comp (select i)) t
  intro i hi t θ w hw hw' ht
  rw [source_wordPart ha hi]
  simp only [wordPart,projectField]
  rw [← map_smul, ← map_sub, ← map_sub]
  exact (select_mass i _).trans (h.shift i hi t θ w hw hw' ht)

end FourierSchur.GridSymbol

end
end

-- Shear Gates Bound
section

/-! # Gate and ancillary-space estimates for simultaneous shears

Uniform constants depend only on the chosen matrix multiplication
exponent. All logarithms in the size estimates are binary.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.ShearGatesBound

open BitCircuit IntegerGates ShearGatesNumbers ShearGatesWords ShearGatesCost ShearGatesPhysical

variable {τ C : ℝ} {n w p q b s u T : ℕ}

def scale (τ : ℝ) (n w : ℕ) : ℝ := (n:ℝ)^τ * ((w:ℝ) + 1 + (Nat.clog 2 n:ℝ))^3

theorem charge (hn : 1 ≤ n) (hτ : Rank.omega < τ) (hC : 0 < C)
    (hs : (s:ℝ) ≤ C * (n:ℝ)^τ * ((w:ℝ) + (Nat.clog 2 n:ℝ))^3) :
    (unitCost n w s:ℝ) ≤ (C + 20) * scale τ n w := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₂ : (n:ℝ)^2 ≤ (n:ℝ)^τ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num; linarith [Rank.two_le_omega])
  have h₁ : 1 ≤ (n:ℝ)^2 := one_le_pow₀ hn'
  have hw : 1 ≤ ((w:ℝ)+1)^3 := one_le_pow₀ (by simp)
  have hc : (n:ℝ)^2 * ((w:ℝ)+1)^3 ≤ scale τ n w := by
    unfold scale
    exact mul_le_mul h₂ (pow_le_pow_left₀ (by positivity)
      (le_add_of_nonneg_right (by positivity)) 3) (by positivity) (by positivity)
  have hs' : (s:ℝ) ≤ C * scale τ n w := by
    refine hs.trans ?_
    unfold scale
    rw [← mul_assoc]
    gcongr
    linarith
  have hb := mul_le_mul_of_nonneg_left hw (sq_nonneg (n:ℝ))
  unfold unitCost wordCost
  push_cast
  linarith

theorem unit_bound (hτ : Rank.omega < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n w : ℕ, 1 ≤ n → 1 ≤ w →
      ∃ s : ℕ, HasCost (ModularProduct.product (n:=n) (p:=w)) s ∧
        (unitCost n w s:ℝ) ≤ C * scale τ n w := by
  obtain ⟨C,hC,h⟩ := boolean_bound hτ
  refine ⟨C+20,by positivity,fun n w hn hw => ?_⟩
  obtain ⟨s,hm,hs⟩ := h n w hn hw
  exact ⟨s,hm,charge hn hτ hC ((Nat.cast_le.mpr (by omega)).trans hs)⟩

theorem register_bound (hp : p ≤ w) (hq : q ≤ w) :
    width (Reg n p q) ≤ 6 * unitCost n w s := by
  have h (k : ℕ) (hk : k ≤ w) : n^2*k ≤ unitCost n w s :=
    (Nat.mul_le_mul_left (n^2) ((hk.trans (word_le w)).trans (Nat.le_add_right _ 2))).trans
      (cost_ge _ _ _).1
  change width (ModularProduct.Inputs n p) +
    (width (ModularProduct.Inputs n q) + width (ModularProduct.Inputs n q)) ≤ _
  rw [width_inputs, width_inputs]
  have := h p hp
  have := h q hq
  omega

theorem with_control (hp : p ≤ w) (hu : 1 ≤ u) (hq : 1 ≤ q) (hw : b+1+q ≤ w)
    (hm : HasCost (ModularProduct.product (n:=n) (p:=w)) s)
    {g : Block n p → Block n u} (hg : HasCost g (T * unitCost n w s))
    (hc : (unitCost n w s:ℝ) ≤ C * scale τ n w) :
    Physical q (decode b ∘ g)
      ((384*(T:ℝ)+22000)*C * scale τ n w) := by
  obtain ⟨h₁,h₂⟩ := relative_cost hu hq hw hm hg
  apply compile h₁ h₂
  have hr := register_bound (n:=n) (s:=s) hp (show q ≤ w by omega)
  have ht := mul_le_mul_of_nonneg_left hc (show 0 ≤ 384*(T:ℝ)+22000 by positivity)
  rw [← mul_assoc] at ht
  refine le_trans ?_ ht
  exact_mod_cast (show 384*(T * unitCost n w s + 57 * unitCost n w s) + 4*width (Reg n p q) ≤
    (384*T+22000)*unitCost n w s by nlinarith)

theorem dyadic (hτ : Rank.omega < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n p q b : ℕ, 1 ≤ n → 1 ≤ p → 1 ≤ q →
      Physical (n:=n) (p:=p) q (decode b) (C * scale τ n (p+b+1+q)) := by
  obtain ⟨C,hC,h⟩ := unit_bound hτ
  refine ⟨22000*C,by positivity,fun n p q b hn hp hq => ?_⟩
  obtain ⟨s,hm,hs⟩ := h n (p+b+1+q) hn (by omega)
  have h₀ : HasCost (id : Block n p → Block n p) (0 * unitCost n (p+b+1+q) s) := by
    rw [Nat.zero_mul]
    exact HasCost.id _
  simpa only [Function.comp_id, Nat.cast_zero, mul_zero, zero_add] using
    with_control (b:=b) (by omega) hp hq (by omega) hm h₀ hs

end FourierSchur.ShearGatesBound

end
end

-- Shear Gates Reference
section

/-! # Reference-stable approximation for the physical gate list

A finite reference is written in an arbitrary orthonormal basis. The
control and reference may each be entangled with the input. The weights
are the norms, with optional phases, of the conditional vectors. The
degree and control promises are needed only on their support.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.ShearGatesReference

open BitCircuit Model NandCompiler Finset Matrix
open ShearGatesWords ShearGatesNumbers ShearGatesCost ShearGatesPhysical
open ShearCells FiniteShears
open scoped Matrix.Norms.L2Operator

variable {n q p a l : ℕ}

abbrev size (n p q : ℕ) := width (Reg n p q)
abbrev Levels (n : ℕ) := Signals (Fin n) → ℕ

def index (n p q : ℕ) : Block n p × Label n q ≃ Bits (size n p q) :=
  (Equiv.prodCongr (Equiv.refl _) (identify n q).symm).trans (codes n p q)

def vector (v : Block n p → Label n q → ℂ) : Space (size n p q) :=
  WithLp.toLp 2 (fun i => v ((index n p q).symm i).1 ((index n p q).symm i).2)

theorem at_index (v : Block n p → Label n q → ℂ) (x : Block n p) (r : Label n q) :
    vector v (index n p q (x,r)) = v x r := by
  simp [vector]

theorem inverse_index (F : Block n p → Mat n) (x : Block n p) (r : Label n q) :
    (bitPerm F q).symm (index n p q (x,r)) =
      index n p q (x,(finitePermutation (2^q) (F x)).symm r) := by
  change (bitPerm F q).symm (code (x,(identify n q).symm r)) = _
  rw [bitPerm_inverse]
  simp only [relative, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
  rfl

theorem vector_error (F : Block n p → Mat n) (v w : Block n p → Label n q → ℂ)
    {c : Circuit (size n p q + a)} (hc : Bennett.BothWays c (bitPerm F q)) :
    ‖run c (clean _ a (vector v)) - clean _ a (vector w)‖ ^ 2 =
      ∑ x, ∑ r, ‖v x ((finitePermutation (2^q) (F x)).symm r) - w x r‖ ^ 2 := by
  rw [(hc _).1, ← map_sub, LinearIsometry.norm_map, EuclideanSpace.norm_sq_eq,
    ← (index n p q).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun r _ => ?_
  change ‖vector v ((bitPerm F q).symm (index n p q (x,r))) -
    vector w (index n p q (x,r))‖ ^ 2 = _
  rw [inverse_index, at_index, at_index]

variable {R : Type*} [Fintype R]

def prepared (q : ℕ) (s : Finset (Levels n)) (α : R → Block n p → ℂ)
    (x : R → Block n p → Levels n → ℂ) (r : R) : Space (size n p q) :=
  vector (q:=q) fun h j => α r h * amplitude j (input s (x r h))

def transformed (q : ℕ) (s : Finset (Levels n)) (α : R → Block n p → ℂ)
    (x : R → Block n p → Levels n → ℂ) (U : Block n p → Mat n) (r : R) :
    Space (size n p q) :=
  vector (q:=q) fun h j => α r h * amplitude j (ideal (U h) s (x r h))

theorem reference (hq : 2 ≤ q)
    (F U : Block n p → Mat n)
    {c : Circuit (size n p q + a)} (hc : Bennett.BothWays c (bitPerm F q))
    (s : Finset (Levels n)) (hl : ∀ u ∈ s, ∑ i, u i ≤ l)
    (α : R → Block n p → ℂ) (hα : ∑ r, ∑ h, ‖α r h‖ ^ 2 = 1)
    (x : R → Block n p → Levels n → ℂ)
    (hx : ∀ r h, α r h ≠ 0 → ∑ u ∈ s, ‖x r h u‖ ^ 2 = 1)
    (hu : ∀ r h, α r h ≠ 0 → U h ∈ unitaryGroup (Fin n) ℂ)
    (hf : ∀ r h, α r h ≠ 0 → ‖F h - U h‖ ≤ Grid.spacing (2^q) ^ 2) :
    ∑ r, ‖run c (clean _ a (prepared q s α x r)) -
      clean _ a (transformed q s α x U r)‖ ^ 2 ≤
        squaredBound n l (Grid.spacing (2^q)) := by
  let B := squaredBound n l (Grid.spacing (2^q))
  have he : Even (2^q:ℕ) := by
    rw [show q = (q-1)+1 by omega, pow_succ]
    exact ⟨_,mul_two _⟩
  have hn : 4 ≤ (2^q:ℕ) :=
    (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) hq)
  calc
    _ ≤ ∑ r, ∑ h, ‖α r h‖ ^ 2 * B := by
      refine sum_le_sum fun r _ => ?_
      rw [prepared, transformed, vector_error _ _ _ hc]
      refine sum_le_sum fun h _ => ?_
      simp only [← mul_sub, norm_mul, mul_pow, ← mul_sum]
      by_cases hz : α r h = 0
      · simp [hz]
      · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        simpa only [Fintype.card_fin] using
          supplied hn he (hu r h hz) (hf r h hz) s (x r h) (hx r h hz) l hl
    _ = _ := by simp only [← sum_mul, hα, one_mul, B]

end FourierSchur.ShearGatesReference

end
end

-- Holomorphic Product
section

/-!
# Lemma F.4. Products and their matrix realizations

The estimates give the explicit dimension-independent operator bound
exp(3000 K^3) for the product, and hence exp(6000 K^3) for the squared
Euclidean norm in Lemma 6.4.  The product may contain inverses.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicProduct

open Set
open FourierSchur.ModeDecomposition FourierSchur.HolomorphicConnection
open FourierSchur.HolomorphicContinuation FourierSchur.HolomorphicLimit
open FourierSchur.HilbertConnection FourierSchur.Collective FourierSchur.SiteConnection
open FourierSchur.Transport (Ω)

variable {A : Type*} [CStarAlgebra A] {K : ℝ} {F : ℝ → A}

inductive Factor (K : ℝ) : (ℝ → A) → Prop
  | phi {F : ℝ → A} {H D : A} (hH : IsSelfAdjoint H) (hD : IsSelfAdjoint D)
      (hnH : ‖H‖ ≤ K) (hnD : ‖D‖ ≤ K) (hf : Phi H D F) : Factor K F
  | twist {F : ℝ → A} {d : ℕ} {E : Fin d → A} {n : Fin d → ℤ} {H : A}
      (hE : Resolution E) (hlog : Real.log d ≤ K) (hH : IsSelfAdjoint H) (hnH : ‖H‖ ≤ K)
      (hnN : ‖number E n‖ ≤ K) (hnB : ‖mode E n H 0‖ ≤ K)
      (hf : Twist H (number E n) (mode E n H 0) F) : Factor K F
  | adjoint {F : ℝ → A} (hf : Factor K F) : Factor K (fun h => star (F h))

theorem factor_phi {I : Type*} {X Y Z : I → I → A} (hx : AdjointUnits X)
    (hy : AdjointUnits Y) (hz : AdjointUnits Z) (hxy : Independent X Y) (hyz : Independent Y Z)
    (s : Finset I) (h₁ : ‖omega X Y s‖ ≤ K) (h₂ : ‖omega Y Z s‖ ≤ K)
    (hf : Phi (omega X Y s) (omega Y Z s) F) : Factor K F :=
  .phi (omega_self hx hy hxy s) (omega_self hy hz hyz s) h₁ h₂ hf

theorem factor_twist {I V : Type*} [DecidableEq I] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V] {G : ℝ → Op V}
    {X Y : I → I → Op V} (hy : UnitsLaw Y) (hxy : Independent X Y) (ha : AdjointUnits X)
    (hb : AdjointUnits Y) (s t : Finset I) (hN : IntegerSpectrum (SiteConnection.count Y t))
    (hd : Real.log (Module.finrank ℂ V) ≤ K) (h₁ : ‖omega X Y s‖ ≤ K)
    (h₂ : ‖SiteConnection.count Y t‖ ≤ K)
    (hf : Twist (omega X Y s) (SiteConnection.count Y t)
      (omega X Y (s.filter fun u => u ∉ t) + omega X Y (s.filter fun u => u ∈ t)) G) :
    Factor K G := by
  obtain ⟨E,n,hE,he⟩ := resolution_of_integer_spectrum _ (count_self hb t) hN
  have hadj := omega_adjacent hy hxy s t hE he
  refine .twist hE hd (omega_self ha hb hxy s) h₁ (n:=n) ?_
    ((mode_bounds hE hadj).1.trans h₁) ?_
  · rwa [he]
  · rwa [he,omega_children hy hxy s t hE he]

open FourierSchur.MixedConnection in
theorem phi_words {S I : Type*} [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I]
    (d : S → Bool) {X Y Z : Finset S} (hxy : Disjoint X Y) (hyz : Disjoint Y Z)
    (s : Finset I) {G : ℝ → Op (Space S I)} (h₁ : ‖coupling d X Y s‖ ≤ K)
    (h₂ : ‖coupling d Y Z s‖ ≤ K) (hf : Phi (coupling d X Y s) (coupling d Y Z s) G) :
    Factor K G := by
  exact factor_phi (block_star d X) (block_star d Y) (block_star d Z)
    (block_commute d hxy) (block_commute d hyz) s h₁ h₂ hf

open FourierSchur.MixedConnection in
theorem twist_words {S I : Type*} [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I]
    (d : S → Bool) {X Y : Finset S} (hxy : Disjoint X Y) (s t : Finset I)
    {G : ℝ → Op (Space S I)} (hd : Real.log (Module.finrank ℂ (Space S I)) ≤ K)
    (h₁ : ‖coupling d X Y s‖ ≤ K) (h₂ : ‖numberOp d Y t‖ ≤ K)
    (hf : Twist (coupling d X Y s) (numberOp d Y t)
      (coupling d X Y (s.filter fun u => u ∉ t) + coupling d X Y (s.filter fun u => u ∈ t)) G) :
    Factor K G := by
  exact factor_twist (block_law d Y) (block_commute d hxy) (block_star d X) (block_star d Y)
    s t (integer_spectrum d Y t) hd h₁ h₂ hf

theorem dimension {d : ℕ} (h : Real.log d ≤ K) :
    (Fintype.card (Fin d):ℝ) ≤ Real.exp K := by
  rw [Fintype.card_fin]
  by_cases hd : d = 0
  · simpa [hd] using (Real.exp_pos K).le
  exact (Real.log_le_iff_le_exp (by positivity : (0:ℝ) < d)).mp h

variable [FiniteDimensional ℂ A]

theorem Factor.extend (hK : 2 ≤ K) (hf : Factor K F) : Extends K (3000*K^2) F := by
  cases subsingleton_or_nontrivial A with
  | inl ht =>
    refine ⟨⟨fun _ => 1,⟨differentiableOn_const _,fun z hz => ?_⟩,
      fun _ _ => Subsingleton.elim _ _⟩,fun h hh => ?_,Subsingleton.elim _ _⟩
    · rw [Subsingleton.elim (1:A) 0,norm_zero]
      exact (Real.exp_pos _).le
    · rw [Subsingleton.elim (F h) 1]
      exact (unitary A).one_mem
  | inr ht =>
    induction hf with
    | phi hH hD hnH hnD hf => exact extend_phi hK hH hD hnH hnD hf
    | twist hE hlog hH hnH hnN hnB hf =>
      exact extend_twist hK hE (dimension hlog) hH hnH hnN hnB hf
    | adjoint _ ih => exact ih.adjoint

def product (L : List (ℝ → A)) (h : ℝ) : A := (L.map fun F => F h).prod

theorem extend_product (hK : 2 ≤ K) (L : List (ℝ → A)) (hL : ∀ F ∈ L, Factor K F) :
    Extends K ((L.length:ℝ) * (3000*K^2)) (product L) := by
  induction L with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul]
    refine ⟨⟨fun _ => 1,⟨differentiableOn_const _,fun z hz => ?_⟩,fun _ _ => rfl⟩,
      fun _ _ => (unitary A).one_mem,rfl⟩
    rw [Real.exp_zero]
    cases subsingleton_or_nontrivial A with
    | inl ht => rw [Subsingleton.elim (1:A) 0,norm_zero]; exact zero_le_one
    | inr ht => rw [norm_one]
  | cons F L ih =>
    have h₁ := (hL F (by simp)).extend hK
    have h₂ := ih (fun G hG => hL G (List.mem_cons_of_mem _ hG))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact h₁.mul h₂

theorem lemma_F_4 (hK : 2 ≤ K) (L : List (ℝ → A)) (hl : (L.length:ℝ) ≤ K)
    (hL : ∀ F ∈ L, Factor K F) :
    ∃ S : ℂ → A, DifferentiableOn ℂ S (Ω K) ∧
      (∀ z ∈ Ω K, ‖S z‖ ≤ Real.exp (3000*K^3)) ∧
      (∀ h ∈ Ioo (-2:ℝ) 2, S h = product L h ∧ S h ∈ unitary A) ∧ S 0 = 1 := by
  have he := extend_product hK L hL
  obtain ⟨S,hs,hr⟩ := he.continuation
  have hb : (L.length:ℝ) * (3000*K^2) ≤ 3000*K^3 := by
    exact (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 3000*K^2)).trans_eq (by ring)
  refine ⟨S,hs.diff,(hs.mono hb).bound,fun h hh => ⟨hr h hh,?_⟩,?_⟩
  · rw [hr h hh]
    exact he.unit h hh
  · simpa using (hr 0 (by norm_num)).trans he.zero

theorem analytic_path {ι : Type*} [Fintype ι] [DecidableEq ι] (hK : 2 ≤ K)
    (L : List (ℝ → Op (EuclideanSpace ℂ ι))) (hl : (L.length:ℝ) ≤ K)
    (hL : ∀ F ∈ L, Factor K F) :
    ∃ S : ℂ → Matrix ι ι ℂ, PhaseLogLine.AnalyticPath K (6000*K^3) S ∧
      ∀ h ∈ Ioo (-2:ℝ) 2, S h = (Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ)).symm (product L h) := by
  obtain ⟨S,hd,hb,hr,h0⟩ := lemma_F_4 hK L hl hL
  rw [show 6000*K^3 = 2*(3000*K^3) by ring]
  refine ⟨_,HolomorphicPath.analytic S (M:=3000*K^3) ⟨hd,hb⟩ (fun h hh => (hr h ⟨by linarith [hh.1],by linarith [hh.2]⟩).2) h0,
    fun h hh => ?_⟩
  rw [(hr h hh).1]

open scoped Matrix.Norms.L2Operator
open Matrix

theorem matrix_F_4 {ι : Type*} [Fintype ι] [DecidableEq ι] (hK : 2 ≤ K)
    (L : List (ℝ → Op (EuclideanSpace ℂ ι))) (hl : (L.length:ℝ) ≤ K)
    (hL : ∀ F ∈ L, Factor K F) :
    ∃ S : ℂ → Matrix ι ι ℂ, DifferentiableOn ℂ S (Ω K) ∧
      (∀ z ∈ Ω K, ‖S z‖ ≤ Real.exp (3000*K^3)) ∧
      (∀ h ∈ Ioo (-2:ℝ) 2, S h = (Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ)).symm (product L h) ∧
        (S h)ᴴ * S h = 1) ∧ S 0 = 1 := by
  obtain ⟨S,hd,hb,hr,h0⟩ := lemma_F_4 hK L hl hL
  let e := Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ)
  have he : Differentiable ℂ e.symm :=
    e.symm.toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap.differentiable
  refine ⟨fun z => e.symm (S z),he.comp_differentiableOn hd,fun z hz => ?_,
    fun h hh => ⟨?_,?_⟩,?_⟩
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    change ‖e (e.symm (S z))‖ ≤ _
    rw [e.apply_symm_apply]
    exact hb z hz
  · exact congrArg e.symm (hr h hh).1
  · change star (e.symm (S h)) * e.symm (S h) = 1
    set_option synthInstance.maxHeartbeats 160000 in
    rw [← map_star,← map_mul,(Unitary.mem_iff.mp (hr h hh).2).1,map_one]
  · exact (congrArg e.symm h0).trans (map_one e.symm)

end FourierSchur.HolomorphicProduct

end
end

-- Twist Tree Moves
section

/-! # Appendix F. Reassociation paths between site trees

A move is witnessed by actual two-pole connections. Each rotation acts
on three consecutive subtrees, and may occur inside either child.
The right comb gives connectivity even with empty padding leaves.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open Finset HilbertConnection MixedConnection TwistSites ConnectionCommute
variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]

inductive Motion (d : S → Bool) (I : Finset α) (h : ℝ) (E : Finset S) :
    Op (Space S α) → Prop where
  | one : Motion d I h E 1
  | atom {A B D : Finset S} {F} (hab : Disjoint A B) (had : Disjoint A D)
      (hbd : Disjoint B D) (hs : A ∪ B ∪ D ⊆ E) (hf : reassociate d A B D I h F) :
      Motion d I h E F
  | rev {X} : Motion d I h E X → Motion d I h E (star X)
  | mul {X Y} : Motion d I h E X → Motion d I h E Y → Motion d I h E (X * Y)

inductive Move (d : S → Bool) (I : Finset α) (h : ℝ) :
    Site S → Site S → Op (Space S α) → Prop where
  | refl (a : Site S) : Move d I h a a 1
  | blankL (a : Site S) : Move d I h (.node .empty a) a 1
  | blankR (a : Site S) : Move d I h (.node a .empty) a 1
  | rotate {a b c : Site S} {F}
      (hf : reassociate d a.support b.support c.support I h F) :
      Move d I h ((a.node b).node c) (a.node (b.node c)) F
  | rev {a b X} : Move d I h a b X → Move d I h b a (star X)
  | trans {a b c X Y} : Move d I h a b X → Move d I h b c Y → Move d I h a c (Y*X)
  | left {a b X} (m : Move d I h a b X) (c : Site S) : Move d I h (a.node c) (b.node c) X
  | right {a b X} (m : Move d I h a b X) (c : Site S) : Move d I h (c.node a) (c.node b) X

variable {d : S → Bool} {I : Finset α} {h : ℝ}
  {E E' : Finset S} {a b c : Site S} {X Y : Op (Space S α)}

theorem Motion.unitary (hm : Motion d I h E X) : X ∈ _root_.unitary _ := by
  induction hm with
  | one => exact (_root_.unitary _).one_mem
  | atom _ _ _ _ hf => exact hf.2.2.1
  | rev _ ih => exact Unitary.star_mem ih
  | mul _ _ ih jh => exact (_root_.unitary _).mul_mem ih jh

theorem Motion.mono (hm : Motion d I h E X) (hs : E ⊆ E') : Motion d I h E' X := by
  induction hm with
  | one => exact .one
  | atom hab had hbd ht hf => exact .atom hab had hbd (ht.trans hs) hf
  | rev _ ih => exact .rev ih
  | mul _ _ ih jh => exact .mul ih jh

theorem Motion.commutes (hm : Motion d I h E X)
    (hc : ∀ {A B D : Finset S} {F}, Disjoint A B → Disjoint A D → Disjoint B D →
      A ∪ B ∪ D ⊆ E → reassociate d A B D I h F → Commute F Y) : Commute X Y := by
  induction hm with
  | one => exact Commute.one_left _
  | atom hab had hbd ht hf => exact hc hab had hbd ht hf
  | rev m ih => exact commute_inverse ih m.unitary
  | mul _ _ ih jh => exact ih.mul_left jh

theorem Move.leaves (hm : Move d I h a b X) : a.leaves = b.leaves := by
  induction hm with
  | refl => rfl
  | blankL | blankR | rotate => simp [Site.leaves]
  | rev _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | left _ _ ih | right _ _ ih => simp only [Site.leaves,ih]

theorem Move.support (hm : Move d I h a b X) : a.support = b.support :=
  congrArg List.toFinset hm.leaves

theorem Move.valid (hm : Move d I h a b X) (ha : a.Valid) : b.Valid := by
  rwa [Site.Valid,← hm.leaves]

theorem Move.motion (hm : Move d I h a b X) (ha : a.Valid) : Motion d I h a.support X := by
  induction hm with
  | refl | blankL | blankR => exact .one
  | rotate hf =>
    rw [Site.valid_node,Site.valid_node,Site.support_node,disjoint_union_left] at ha
    rw [Site.support_node,Site.support_node]
    exact .atom ha.1.2.2 ha.2.2.1 ha.2.2.2 (Subset.refl _) hf
  | rev m ih =>
    rw [← m.support]
    exact .rev (ih (m.rev.valid ha))
  | trans m _ ih jh =>
    exact .mul ((jh (m.valid ha)).mono m.support.symm.subset) (ih ha)
  | left _ _ ih =>
    rw [Site.support_node]
    exact (ih (Site.valid_node.mp ha).1).mono subset_union_left
  | right _ _ ih =>
    rw [Site.support_node]
    exact (ih (Site.valid_node.mp ha).2.1).mono subset_union_right

variable [Nonempty α] (d : S → Bool) (I : Finset α) (h : ℝ)

theorem append_comb (xs ys : List S) (hd : (xs ++ ys).Nodup) :
    ∃ X, Move d I h (.node (.comb xs) (.comb ys)) (.comb (xs ++ ys)) X := by
  induction xs with
  | nil => exact ⟨_,.blankL _⟩
  | cons x xs ih =>
    have hv : ((Site.comb (x::xs)).node (Site.comb ys)).Valid := by
      simpa only [Site.Valid,Site.leaves,Site.leaves_comb] using hd
    rw [Site.comb,Site.valid_node,Site.valid_node,Site.support_node,disjoint_union_left] at hv
    obtain ⟨F,hf⟩ := exists_reassociate d hv.1.2.2 hv.2.2.2 I h
    obtain ⟨U,hu⟩ := ih (List.nodup_cons.mp hd).2
    exact ⟨_,(Move.rotate hf).trans (hu.right (.leaf x))⟩

theorem normalize (a : Site S) (ha : a.Valid) : ∃ X, Move d I h a (.comb a.leaves) X := by
  induction a with
  | empty => exact ⟨_,.refl _⟩
  | leaf i => exact ⟨_,(Move.blankR _).rev⟩
  | node l r hl hr =>
    obtain ⟨L,hL⟩ := hl (Site.valid_node.mp ha).1
    obtain ⟨R,hR⟩ := hr (Site.valid_node.mp ha).2.1
    obtain ⟨F,hF⟩ := append_comb d I h l.leaves r.leaves ha
    exact ⟨_,((hL.left r).trans (hR.right _)).trans hF⟩

theorem connected (ha : a.Valid) (he : a.leaves = b.leaves) :
    ∃ X, Move d I h a b X := by
  have hb : b.Valid := by rwa [Site.Valid,← he]
  obtain ⟨U,hu⟩ := normalize d I h a ha
  obtain ⟨V,hv⟩ := normalize d I h b hb
  rw [he] at hu
  exact ⟨_,hu.trans hv.rev⟩

end FourierSchur.TwistTree

end
end

-- Two Groups Bounds
section

/-!
# Global bounds for the exact operators of Definition 6.2

No promise on restricted width is needed for analytic continuation.
Each individual letter operator is a partial isometry.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsBounds
open Finset TwistTree MixedConnection SiteConnection

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]

theorem letter_le (a : S) (u v : α) : ‖letter a u v‖ ≤ 1 := by
  have he : ‖letter a v v‖^2 = ‖letter a v v‖ := by
    rw [sq,← CStarRing.norm_star_mul_self,letter_star a v v,letter_product,if_pos rfl]
  have h1 : ‖letter a v v‖ ≤ 1 := by nlinarith
  have h2 : ‖letter a u v‖^2 = ‖letter a v v‖ := by
    rw [sq,← CStarRing.norm_star_mul_self,letter_star a u v,letter_product,if_pos rfl]
  nlinarith

theorem block_le (o : S → Bool) (A : Finset S) (u v : α) :
    ‖block o A u v‖ ≤ Fintype.card S := by
  have he (a : S) : ‖oriented o a u v‖ ≤ 1 := by
    rw [oriented]
    split
    · rw [Collective.dual,norm_neg]
      exact letter_le _ _ _
    · exact letter_le _ _ _
  calc
    _ ≤ ∑ a ∈ A, ‖oriented o a u v‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ A, (1:ℝ) := sum_le_sum fun a _ => he a
    _ ≤ Fintype.card S := by simpa using (Nat.cast_le (α:=ℝ)).mpr (card_le_univ A)

theorem number_le (o : S → Bool) (A : Finset S) (I : Finset α) :
    ‖numberOp o A I‖ ≤ (Fintype.card α:ℝ) * Fintype.card S := by
  calc
    _ ≤ ∑ u ∈ I, ‖block o A u u‖ := norm_sum_le _ _
    _ ≤ ∑ _u ∈ I, (Fintype.card S : ℝ) := sum_le_sum fun u _ => block_le o A u u
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ I)) (by positivity)

theorem coupling_le (o : S → Bool) (A B : Finset S) (I : Finset α) :
    ‖coupling o A B I‖ ≤ ((Fintype.card α:ℝ) * Fintype.card S)^2 := by
  calc
    _ ≤ ∑ u ∈ I, ‖∑ v ∈ I, block o A u v * block o B v u‖ := norm_sum_le _ _
    _ ≤ ∑ _u ∈ I, ∑ _v ∈ I, ((Fintype.card S:ℝ) * Fintype.card S) := by
      refine sum_le_sum fun u _ => (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
      exact (norm_mul_le _ _).trans (mul_le_mul (block_le _ _ _ _) (block_le _ _ _ _)
        (norm_nonneg _) (by positivity))
    _ = ((I.card:ℝ) * Fintype.card S)^2 := by rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ I)) (by positivity)) _

theorem log_dimension (S α : Type*) [Fintype S] [Fintype α] [DecidableEq S] :
    Real.log (Module.finrank ℂ (Space S α)) ≤ (Fintype.card α:ℝ) * Fintype.card S := by
  rw [finrank_euclideanSpace,Fintype.card_fun,Nat.cast_pow,Real.log_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.log_le_self (by positivity)) (by positivity)

end FourierSchur.TwoGroupsBounds

end
end

-- Twist Tree Commute
section

/-! # Appendix F. Locality of products and invariance of ancestor splits -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000
noncomputable section
namespace FourierSchur.TwistTree
open Finset HilbertConnection MixedConnection TwistSites SiteConnection
open Connection ConnectionCommute

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {d : S → Bool} {A B D A' B' D' : Finset S} {I I' J : Finset α} {h h' : ℝ}
  {U V : Op (Space S α)} {t : Tree I} {s : Tree I'}

theorem lift_left (hu : Product d A B h t U)
    (hl : ∀ {K J : Finset α} {X}, K ⊆ I → C d A B K J h X → Commute X V) :
    Commute U V := by
  induction t generalizing U with
  | leaf =>
    rw [Product] at hu
    rw [hu]
    exact Commute.one_left _
  | @branch K J l r il ir =>
    rw [Product] at hu
    obtain ⟨R,L,W,hR,hL,hW,rfl⟩ := hu
    have hr := ir hR fun k => hl (k.trans (filter_subset _ _))
    have hl' := il hL fun k => hl (k.trans (filter_subset _ _))
    exact (hr.mul_left hl').mul_left (hl (Subset.refl _) hW)

theorem product_disjoint (hab : Disjoint A B) (hab' : Disjoint A' B')
    (hu : Product d A B h t U) (hv : Product d A' B' h' s V)
    (hd : Disjoint I I' ∨ Disjoint (A ∪ B) (A' ∪ B')) : Commute U V := by
  refine lift_left hu fun i hi => Commute.symm (lift_left hv fun j hj => ?_)
  exact (cc hab hab' hi hj (hd.imp_left fun e => e.mono i j)).symm

theorem product_nested (hab : Disjoint A B) (hab' : Disjoint A' B')
    (hu : C d A B I J h U) (hv : Product d A' B' h' s V)
    (hs : A ∪ B ⊆ A' ∨ A ∪ B ⊆ B') (hi : I' ⊆ left I J ∨ I' ⊆ right I J) :
    Commute U V := by
  refine Commute.symm (lift_left hv fun k hV => ?_)
  exact (cc_nested hab hab' hu hV hs (hi.imp (fun e => k.trans e) (fun e => k.trans e))).symm

theorem product_phi (hab : Disjoint A B) (hu : Product d A B h t U)
    (hv : reassociate d A' B' D' I' h' V)
    (hd : Disjoint I I' ∨ Disjoint (A ∪ B) (A' ∪ B' ∪ D')) : Commute U V :=
  lift_left hu fun k hU => cp hab hU hv (hd.imp_left fun e => e.mono_left k)

theorem pole_total (d : S → Bool) (hab : Disjoint A B) (hs : A ∪ B ⊆ D)
    (h : ℝ) {i j : α} (hi : i ∈ I) (hj : j ∈ I) :
    Commute (pole d A B I h) (block d D i j) := by
  have he : block d D i j = block d A i j + block d B i j + block d (D \ (A ∪ B)) i j := by
    unfold block
    rw [← sum_union hab,← sum_union disjoint_sdiff_self_right,union_sdiff_of_subset hs]
  have hd : Disjoint (A ∪ B) (D \ (A ∪ B)) := disjoint_sdiff_self_right
  rw [disjoint_union_left] at hd
  rw [he]
  unfold pole residue coupling
  refine Commute.smul_left (Commute.smul_left (Commute.add_right ?_ ?_) _) _
  · exact matrix_invariant (block_law d A) (block_law d B) (block_commute d hab)
      I i j (iff_of_true hi hj)
  · exact omega_other (block_commute d hd.1) (block_commute d hd.2) I i j

theorem phi_inside (hab : Disjoint A B) (hbd : Disjoint B D)
    (hv : reassociate d A B D I h V) (hs : A ∪ B ∪ D ⊆ A')
    {i j : α} (hi : i ∈ I) (hj : j ∈ I) : Commute V (block d A' i j) :=
  Phi.invariant hv (pole_total d hab (subset_union_left.trans hs) h hi hj)
    (pole_total d hbd ((union_subset (subset_union_right.trans subset_union_left)
      subset_union_right).trans hs) h hi hj)

theorem phi_outside (hv : reassociate d A B D I h V)
    (hs : Disjoint (A ∪ B ∪ D) A') (i j : α) : Commute V (block d A' i j) := by
  rw [disjoint_union_left,disjoint_union_left] at hs
  have ho {E F : Finset S} (he : Disjoint E A') (hf : Disjoint F A') :
      Commute (pole d E F I h) (block d A' i j) := by
    unfold pole residue coupling
    refine Commute.smul_left (Commute.smul_left ?_ _) _
    exact omega_other (block_commute d he) (block_commute d hf) I i j
  exact Phi.invariant hv (ho hs.1.1 hs.1.2) (ho hs.1.2 hs.2)

theorem ancestor (hab : Disjoint A B) (hbd : Disjoint B D) (hab' : Disjoint A' B')
    (hv : reassociate d A B D I h V) (hu : Product d A' B' h' s U)
    (hs : A ∪ B ∪ D ⊆ A' ∨ A ∪ B ∪ D ⊆ B') (hi : I' ⊆ I) : Commute U V := by
  refine lift_left hu fun k hU => C_invariant hab' hU fun i hm j hn => Commute.symm ?_
  rcases hs with hs|hs
  · exact (phi_inside hab hbd hv hs (hi (k hm)) (hi (k hn))).mul_right
      (phi_outside hv (hab'.mono_left hs) j i)
  · exact (phi_outside hv (hab'.symm.mono_left hs) i j).mul_right
      (phi_inside hab hbd hv hs (hi (k hn)) (hi (k hm)))

end FourierSchur.TwistTree

end
end

-- Twist Tree Ordered
section

/-! # Lemma 6.3. Ordered bisection and the number of alphabet levels

The right mask is a terminal segment of the sorted current interval.
The two children receive the floor and ceiling of half its cardinality.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open Finset TwistSites TwoGroupsSibling

variable {α : Type*} [LinearOrder α] {I : Finset α}

def depth {K : Finset α} : Tree K → ℕ
  | .leaf _ => 0
  | .branch _ l r => max (depth l) (depth r) + 1

def Balanced {K : Finset α} : Tree K → Prop
  | .leaf _ => True
  | .branch J l r => 1 < K.card ∧ (left K J).card = K.card / 2 ∧
      (right K J).card = (K.card+1) / 2 ∧ Balanced l ∧ Balanced r

theorem ordered_halves (I : Finset α) : ∃ J : Finset α,
    (∀ i ∈ left I J, ∀ j ∈ right I J, i < j) ∧
    (left I J).card = I.card / 2 ∧ (right I J).card = (I.card+1) / 2 := by
  let n := I.card / 2
  let xs := I.sort
  let l := xs.take n
  let r := xs.drop n
  have hx : l ++ r = xs := List.take_append_drop _ _
  have hn : xs.Nodup := I.sort_nodup _
  have hs (i : α) (hi : i ∈ l) (j : α) (hj : j ∈ r) : i < j :=
    I.sortedLT_sort.pairwise.rel_of_mem_take_of_mem_drop hi hj
  have mem (i : α) : i ∈ I ↔ i ∈ l ∨ i ∈ r := by
    rw [← List.mem_append,hx]
    exact (I.mem_sort _).symm
  have hl : left I r.toFinset = l.toFinset := by
    ext i
    simp only [left,mem_filter,mem,List.mem_toFinset]
    exact ⟨fun h => h.1.resolve_right h.2,
      fun hi => ⟨.inl hi,fun hr => (lt_irrefl _ (hs i hi i hr))⟩⟩
  have hr : right I r.toFinset = r.toFinset := by
    ext i
    simp only [right,mem_filter,mem,List.mem_toFinset]
    tauto
  have hn' : l.Nodup ∧ r.Nodup := by
    rw [← hx,List.nodup_append] at hn
    exact ⟨hn.1,hn.2.1⟩
  refine ⟨r.toFinset,?_,?_,?_⟩
  · rw [hl,hr]
    simpa only [List.mem_toFinset] using hs
  · rw [hl,List.toFinset_card_of_nodup hn'.1]
    simp [l,xs,n,Nat.div_le_self]
  · rw [hr,List.toFinset_card_of_nodup hn'.2]
    simp only [r,xs,n,List.length_drop,length_sort]
    omega

theorem ordered_bound (n : ℕ) (I : Finset α) (hI : I.card ≤ 2^n) :
    ∃ t : Tree I, Ordered t ∧ Balanced t ∧ depth t ≤ n := by
  induction n generalizing I with
  | zero =>
    rw [pow_zero] at hI
    exact ⟨.leaf hI,by rw [Ordered]; trivial,by rw [Balanced]; trivial,by rw [depth]⟩
  | succ n ih =>
    by_cases hi : I.card ≤ 1
    · exact ⟨.leaf hi,by rw [Ordered]; trivial,by rw [Balanced]; trivial,by rw [depth]; omega⟩
    obtain ⟨J,hs,hl,hr⟩ := ordered_halves I
    rw [pow_succ] at hI
    obtain ⟨l,hol,hbl,hdl⟩ := ih (left I J) (by omega)
    obtain ⟨r,hor,hbr,hdr⟩ := ih (right I J) (by omega)
    refine ⟨.branch J l r,?_,?_,?_⟩
    · rw [Ordered]
      exact ⟨hs,hol,hor⟩
    · rw [Balanced]
      exact ⟨lt_of_not_ge hi,hl,hr,hbl,hbr⟩
    · rw [depth]
      omega

theorem ordered_tree (I : Finset α) :
    ∃ t : Tree I, Ordered t ∧ depth t ≤ Nat.clog 2 I.card := by
  obtain ⟨t,ht,_,hd⟩ := ordered_bound _ I (Nat.le_pow_clog (by decide : 1 < 2) _)
  exact ⟨t,ht,hd⟩

theorem depth_bound (t : Tree I) : I.card ≤ 2^depth t := by
  induction t with
  | leaf hi => rwa [depth,pow_zero]
  | @branch K J l r hl hr =>
    have he : left K J ∪ right K J = K := by ext; simp [left,right]; tauto
    have hc := card_union_of_disjoint (disjoint_children K J)
    rw [he] at hc
    rw [depth,pow_succ]
    have ha := hl.trans (Nat.pow_le_pow_right (by decide) (le_max_left (depth l) (depth r)))
    have hb := hr.trans (Nat.pow_le_pow_right (by decide) (le_max_right (depth l) (depth r)))
    omega

theorem balanced_tree (I : Finset α) :
    ∃ t : Tree I, Ordered t ∧ Balanced t ∧ depth t = Nat.clog 2 I.card := by
  obtain ⟨t,ht,hb,hd⟩ := ordered_bound _ I (Nat.le_pow_clog (by decide : 1 < 2) _)
  exact ⟨t,ht,hb,le_antisymm hd (Nat.clog_le_of_le_pow (depth_bound t))⟩

end FourierSchur.TwistTree

end
end

-- Two Groups Weights
section

/-!
# Telescoping down an arbitrary ordered alphabet tree

The two child sizes need not be equal. At each cut the denominator
Gamma factor cancels the numerator of the corresponding child, while
the real exponents count letters strictly below and above the output.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsWeights
open Finset TwistSites HilbertConnection MixedConnection TwistTree
open TwoGroupsFrameSites TwoGroupsCup TwoGroupsSibling TwoGroupsAsymptotic
open TwoGroupsAbel Complex

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [LinearOrder α]
  {o : S → Bool} {A D : Finset S} {X : α → α → Space S α}
  {K J : Finset α} {h : ℝ} {W : Op (Space S α)}

def score (K : Finset α) (j : α) : ℝ :=
  ∑ i ∈ K, if i < j then (1:ℝ) else if j < i then -1 else 0

def weight (K : Finset α) (h : ℝ) (j : α) := amp h K.card 1 (score K j)

def coloured (X : α → α → Space S α) (K : Finset α) (h : ℝ) : Space S α :=
  ∑ j ∈ K, weight K h j • X j j

theorem telescope (h : ℝ) (p m : ℕ) (x y : ℝ) :
    amp h p m x * amp h m 1 y = amp h p 1 (x+y) := by
  simp only [amp,ofReal_add,mul_add,Complex.exp_add]
  field_simp [gamma_ne]

omit [Fintype α] in
theorem score_sum (K J : Finset α) (j : α) :
    score K j = score (left K J) j + score (right K J) j := by
  unfold score left right
  rw [add_comm,Finset.sum_filter_add_sum_filter_not]

omit [Fintype α] in
theorem left_weight (hs : ∀ i ∈ left K J, ∀ j ∈ right K J, i < j)
    {i : α} (hi : i ∈ left K J) (h : ℝ) :
    weight K h i =
      amp h K.card (left K J).card (-(right K J).card : ℝ) * weight (left K J) h i := by
  have he : score (right K J) i = -((right K J).card:ℝ) := by
    unfold score
    rw [sum_congr rfl (g:=fun _ => (-1:ℝ)) (fun j hj =>
      by simp [hs i hi j hj,not_lt_of_gt (hs i hi j hj)])]
    simp
  rw [weight,weight,telescope,score_sum K J,he,add_comm]

omit [Fintype α] in
theorem right_weight (hs : ∀ i ∈ left K J, ∀ j ∈ right K J, i < j)
    {i : α} (hi : i ∈ right K J) (h : ℝ) :
    weight K h i =
      amp h K.card (right K J).card (left K J).card * weight (right K J) h i := by
  have he : score (left K J) i = ((left K J).card:ℝ) := by
    unfold score
    rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun j hj => by simp [hs j hj i hi])]
    simp
  rw [weight,weight,telescope,score_sum K J,he]

theorem branch (X : α → α → Space S α)
    (hs : ∀ i ∈ left K J, ∀ j ∈ right K J, i < j) (h : ℝ) :
    coloured X K h =
      amp h K.card (left K J).card (-(right K J).card : ℝ) • coloured X (left K J) h +
      amp h K.card (right K J).card (left K J).card • coloured X (right K J) h := by
  have hu : left K J ∪ right K J = K := by ext; simp [left,right]; tauto
  unfold coloured
  conv_lhs =>
    arg 1
    rw [← hu]
  rw [sum_union (disjoint_children K J),Finset.smul_sum,Finset.smul_sum]
  congr 1
  · exact sum_congr rfl fun j hj => by rw [left_weight hs hj,smul_smul]
  · exact sum_congr rfl fun j hj => by rw [right_weight hs hj,smul_smul]

theorem untouched (hx : Frame o A D false true X) (had : Disjoint A D)
    {t : TwistTree.Tree K} (hw : Product o A D h t W) {j : α} (hj : j ∉ K) :
    W (X j j) = X j j := by
  induction t generalizing W with
  | leaf =>
    rw [Product] at hw
    rw [hw]
    rfl
  | branch J l r hl hr =>
    rw [Product] at hw
    obtain ⟨R,L,Z,hR,hL,hZ,rfl⟩ := hw
    rw [mul_apply_eq_comp,mul_apply_eq_comp,TwoGroupsCup.outside hx had hZ hj,
      hl hL (fun h => hj (mem_filter.mp h).1),hr hR (fun h => hj (mem_filter.mp h).1)]

theorem descend (hx : Frame o A D false true X) (had : Disjoint A D)
    {t : TwistTree.Tree K} (hw : Product o A D h t W) (ht : Ordered t) :
    W (cup X K) = coloured X K h := by
  induction t generalizing W with
  | @leaf K hk =>
    rw [Product] at hw
    rw [hw,coloured,cup]
    change (∑ j ∈ K, X j j) = _
    refine sum_congr rfl fun j hj => ?_
    have he : K = {j} := by
      ext i
      exact ⟨fun hi => mem_singleton.mpr (card_le_one.mp hk i hi j hj),
        fun hi => (mem_singleton.mp hi).symm ▸ hj⟩
    simp [he,weight,amp,score,div_self (gamma_ne _)]
  | @branch K J l r hl hr =>
    rw [Product] at hw
    rw [Ordered] at ht
    obtain ⟨R,L,Z,hR,hL,hZ,rfl⟩ := hw
    have h₁ : L (cup X (right K J)) = cup X (right K J) := by
      rw [cup,map_sum]
      exact sum_congr rfl fun j hj => untouched hx had hL
        (fun hi => disjoint_left.mp (disjoint_children K J) hi hj)
    have h₂ : R (coloured X (left K J) h) = coloured X (left K J) h := by
      rw [coloured,map_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [map_smul,untouched hx had hR (disjoint_left.mp (disjoint_children K J) hj)]
    rw [mul_apply_eq_comp,mul_apply_eq_comp,TwoGroupsCup.act hx had hZ,
      map_add,map_smul,map_smul,h₁,hl hL ht.2.1,
      map_add,map_smul,map_smul,h₂,hr hR ht.2.2,branch X ht.1]

variable {d : ℕ}

theorem score_fin (i : Fin d) : score univ i = 1 - (d:ℝ) + 2 * i.val := by
  have he (j : Fin d) :
      (if j < i then (1:ℝ) else if i < j then -1 else 0) =
      (if j < i then 1 else 0) - (if i < j then 1 else 0) := by
    by_cases hj : j < i
    · simp [hj,not_lt_of_gt hj]
    · split_ifs <;> simp_all
  have h1 : univ.filter (fun j => j < i) = Finset.Iio i := by ext; simp
  have h2 : univ.filter (fun j => i < j) = Finset.Ioi i := by ext; simp
  simp only [score,he,Finset.sum_sub_distrib,Finset.sum_boole,h1,h2,Fin.card_Iio,Fin.card_Ioi]
  have hi : 0 < d := (Nat.zero_le _).trans_lt i.isLt
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  ring

def scalar (h : ℝ) (d : ℕ) := amp h d 1 (1-(d:ℝ))

theorem scalar_ne (h : ℝ) (d : ℕ) : scalar h d ≠ 0 :=
  mul_ne_zero (div_ne_zero (gamma_ne _) (gamma_ne _)) (Complex.exp_ne_zero _)

theorem weight_fin (h : ℝ) (j : Fin d) :
    weight univ h j = scalar h d * ((Real.exp (-Real.pi*h) : ℂ)⁻¹)^j.val := by
  rw [weight,score_fin,card_univ,Fintype.card_fin,scalar,amp,amp,ofReal_exp,← Complex.exp_neg,
    ← Complex.exp_nat_mul,mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem complete {X : Fin d → Fin d → Space S (Fin d)} {W : Op (Space S (Fin d))}
    (hx : Frame o A D false true X) (had : Disjoint A D)
    {t : TwistTree.Tree (Finset.univ : Finset (Fin d))} (hw : Product o A D h t W)
    (ht : Ordered t) : W (∑ j, X j j) =
      scalar h d • ∑ j, ((Real.exp (-Real.pi*h) : ℂ)⁻¹)^j.val • X j j := by
  change W (cup X univ) = _
  rw [descend hx had hw ht,coloured,Finset.smul_sum]
  exact sum_congr rfl fun j _ => by rw [weight_fin,smul_smul]

end FourierSchur.TwoGroupsWeights

end
end

-- C Two Sweep
section

/-! # Exact absorption of all errors into receiving diagonal blocks -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoSweep
open CTwoBase CTwoRow CTwoStability CTwoSystem
open CTwoRound (Kernel decode)
variable {m w : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem solved {X Y : Block ι} (h : X * Y = 1) :
    IsUnit X.det ∧ X⁻¹ = Y := by
  have hd : IsUnit (X.det * Y.det) := by rw [← Matrix.det_mul,h,Matrix.det_one]; exact isUnit_one
  have hx := isUnit_of_mul_isUnit_left hd
  refine ⟨hx,?_⟩
  calc
    _ = X⁻¹ * (X*Y) := by rw [h,Matrix.mul_one]
    _ = Y := by rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hx,Matrix.one_mul]

variable (K : Kernel ι w) (T : Data m ι w) (p : Fin m → Bool)

def pivot (d : Bool) (i : Fin m) : Block ι :=
  decode (diag T i (select d p i)) - decode (corr K T p d i)

def exactAt (d : Bool) (i : Fin m) : Block ι :=
  if h : 0 < (pos d i).val then
    let j := prev d i h
    decode (side T d i) * (pivot K T p d j)⁻¹ * decode (side T (!d) j)
  else 0

def debt (d : Bool) (i : Fin m) : Block ι :=
  exactAt K T p d i - decode (corr K T p d i)

theorem exact_adj (d : Bool) {i j : Fin m} (h : (pos d j).val+1 = (pos d i).val) :
    exactAt K T p d i = decode (side T d i) * (pivot K T p d j)⁻¹ * decode (side T (!d) j) := by
  have hp : 0 < (pos d i).val := by omega
  have he : prev d i hp = j := pos_inj d (Fin.ext
    (Nat.add_right_cancel ((prev_eq d i hp).trans h.symm)))
  rw [exactAt,dif_pos hp,he]

theorem unroll (d : Bool) (j : Fin m) (X : Fin m → Block ι)
    (h : link T d j X = -(exactAt K T p d j * X j)) :
    pivot K T p d j * X j =
      (decode (diag T j (select d p j)) + debt K T p d j) * X j + link T d j X := by
  rw [pivot,debt,Matrix.add_mul,Matrix.sub_mul,Matrix.sub_mul,h]
  abel

theorem propagate (d : Bool) (i : Fin m) (X : Fin m → Block ι)
    (hu : ∀ j, pos d j < pos d i → IsUnit (pivot K T p d j).det)
    (hx : ∀ j, pos d j < pos d i →
      (decode (diag T j (select d p j)) + debt K T p d j) * X j +
        link T d j X + link T (!d) j X = 0) :
    link T d i X = -(exactAt K T p d i * X i) := by
  by_cases h : 0 < (pos d i).val
  · let j := prev d i h
    have he : (pos d j).val + 1 = (pos d i).val := prev_eq d i h
    have hj : pos d j < pos d i := by omega
    have hr := propagate d j X (fun k hk => hu k (hk.trans hj))
      (fun k hk => hx k (hk.trans hj))
    have ht : pivot K T p d j * X j = -(decode (side T (!d) j) * X i) := by
      apply eq_neg_of_add_eq_zero_left
      rw [unroll K T p d j X hr,← link_adj T (!d) ((rev_rel d i j).mpr he)]
      exact hx _ hj
    have hh := congrArg (fun Y => (pivot K T p d j)⁻¹ * Y) ht
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hu j hj), Matrix.one_mul,Matrix.mul_neg] at hh
    rw [link_adj T d he,exact_adj K T p d he,hh,Matrix.mul_neg,Matrix.mul_assoc,Matrix.mul_assoc]
  · rw [link,dif_neg h,exactAt,dif_neg h,Matrix.zero_mul,neg_zero]
termination_by (pos d i).val
decreasing_by exact hj

def observed (d : Bool) : Finset (Fin m) := if d then Finset.univ else ∅

omit [Fintype ι] [DecidableEq ι] in
theorem initial_diag (d : Bool) (j : Fin m) :
    diagonal (band T) p (observed d) j = decode (diag T j (select d p j)) := by
  cases d <;> simp [diagonal,band,observed,select]

omit [DecidableEq ι] in
theorem missing_side (d : Bool) (i : Fin m) (X : Fin m → Block ι)
    (hx : ∀ j ∉ initial d i, X j = 0) : link T (!d) i X = 0 := by
  unfold link
  split
  · rename_i h
    have h' := (rev_rel d _ _).mp (prev_eq (!d) i h)
    rw [hx _ (by rw [initial_iff]; omega),Matrix.mul_zero]
  · rfl

def point (d : Bool) (i : Fin m) : ↑(initial d i) := ⟨i,(initial_iff d i i).mpr le_rfl⟩

theorem one_sided (d : Bool) (i : Fin m)
    (hu : ∀ j, pos d j < pos d i → IsUnit (pivot K T p d j).det)
    (hv : IsUnit (perturbed (band T) p (observed d) (initial d i) (debt K T p d)).det) :
    IsUnit (pivot K T p d i).det ∧
    ∀ a b, (pivot K T p d i)⁻¹ a b =
      (perturbed (band T) p (observed d) (initial d i) (debt K T p d))⁻¹
        (point d i,a) (point d i,b) := by
  let X := column T p (observed d) (initial d i) (debt K T p d) (point d i)
  have heq (j : Fin m) (hj : pos d j ≤ pos d i) :
      (decode (diag T j (select d p j)) + debt K T p d j) * X j +
        link T d j X + link T (!d) j X = if j = i then 1 else 0 := by
    rw [← initial_diag]
    have he := column_equation T p _ _ _ hv (point d i) j ((initial_iff _ _ _).mpr hj)
    cases d
    · exact he
    · rw [add_right_comm]
      exact he
  have he := propagate K T p d i X hu (by
    intro j hj
    have hji : j ≠ i := fun h => hj.ne (congrArg (pos d) h)
    exact (heq j hj.le).trans (if_neg hji))
  have hz : link T (!d) i X = 0 :=
    missing_side T d i X (column_out T p _ _ _ _)
  have hp : pivot K T p d i * X i = 1 := by
    have h := heq i le_rfl
    rw [← unroll K T p d i X he,hz,add_zero,if_pos rfl] at h
    exact h
  obtain ⟨ha,hb⟩ := solved hp
  refine ⟨ha,fun a b => ?_⟩
  rw [hb]
  exact column_mem T p _ _ _ _ (point d i) _ _

end FourierSchur.CTwoSweep

end
end

-- C Two Round
section

/-! # C.2. Matrix inverse updates and the terminal dyadic probability

The determinant circuit and adjugate share the same integer scale.
All subsequent arithmetic is exact up to a single integer division. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.CTwoRound
open BitCircuit CTwoRoundMatrix CTwoRoundScalar CTwoRoundWords
open ElementaryRatio (division div_cost)
variable {I : Type} [Fintype I] {w : ℕ}

def entry (i j : I) (z : State I w) : W w :=
  signed w (division w (ratio i j z))

def read (p : ℕ) (i j : I) (z : CTwoRoundWords.Inv I w) : BitVec (p+1) :=
  clip (size I w) p (division p (half i j z))

theorem entry_cost (w : ℕ) (i j : I) :
    HasCost (entry (w:=w) i j) (scalarCost (Fintype.card I) w 0) := by
  have hd := (div_cost (size I w) w (size_pos _ _)).comp (ratio_cost w i j)
  refine ((signed_cost _ _).comp hd).mono ?_
  simp only [scalarCost,size]
  omega

theorem read_cost (w L : ℕ) (i j : I) :
    HasCost (read (w:=w) (12*L+1) i j) (scalarCost (Fintype.card I) w L) := by
  have hd := (div_cost (size I w) (12*L+1) (size_pos _ _)).comp (half_cost w i j)
  refine ((clip_cost _ _).comp hd).mono ?_
  simp only [scalarCost,size]
  omega

variable [DecidableEq I]

def product (z : Data I w) : M I w := fun i j =>
  entry i j (z,CTwoDet.compute (pair z.1 z.2.1))

def finish (L : ℕ) (i j : I) (z : Last I w) : BitVec (12*L+2) :=
  read (12*L+1) i j (CTwoDet.compute (triple z.1 z.2.1 z.2.2))

theorem product_cost (I : Type) [Fintype I] [DecidableEq I] (w : ℕ) :
    HasCost (product (I:=I) (w:=w)) (cost (Fintype.card I) w 0) := by
  have h := (CTwoDet.cost I (w:=wide w) (by unfold wide; omega)).comp (pair_cost I w)
  have he : HasCost (fun z : State I w => fun i j => entry i j z)
      (Fintype.card I*(Fintype.card I*scalarCost (Fintype.card I) w 0)) :=
    table (entry_cost w)
  refine (h.bind he).mono ?_
  unfold cost
  rw [← Nat.mul_assoc (Fintype.card I) (Fintype.card I) (scalarCost _ _ _)]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem finish_cost (w L : ℕ) (i j : I) :
    HasCost (finish (w:=w) L i j) (cost (Fintype.card I) w L) := by
  have h := (CTwoDet.cost I (w:=wide w) (by unfold wide; omega)).comp (triple_cost I w)
  refine ((read_cost w L i j).comp h).mono ?_
  unfold cost
  exact Nat.add_le_add le_rfl (Nat.le_mul_of_pos_left _ (by omega))

theorem product_error (D F A B : M I w) (h : IsUnit (decode D - decode F).det)
    (i j : I) (ht : |(decode A * (decode D - decode F)⁻¹ * decode B) i j| ≤ (2:ℝ)^w) :
    |decode (product (D,F,A,B)) i j - (decode A * (decode D - decode F)⁻¹ * decode B) i j| ≤
      ((2:ℝ)^w)⁻¹ := by
  let z : State I w := ((D,F,A,B),CTwoDet.compute (pair D F))
  obtain ⟨hd,he⟩ := real_inverse (pair_real D F) h (CTwoDet.correct (pair D F))
  have hq : ((ratio i j z).1.toInt:ℝ)/(ratio i j z).2.toInt =
      (decode A * (decode D - decode F)⁻¹ * decode B) i j := by
    rw [he]
    exact ratio_value i j z hd
  rw [← hq] at ht ⊢
  exact signed_error w (ratio i j z) (ratio_nonzero i j z hd) ht

theorem finish_error (D F G : M I w) (h : IsUnit (decode D - decode F - decode G).det)
    (L : ℕ) (i j : I) :
    |((finish L i j (D,F,G)).toNat:ℝ)/2^(12*L+1) -
      min 1 (max 0 (((decode D - decode F - decode G)⁻¹ i j)/2))| ≤
      ((2:ℝ)^(12*L+1))⁻¹ := by
  let z : CTwoRoundWords.Inv I w := CTwoDet.compute (triple D F G)
  obtain ⟨hd,he⟩ := real_inverse (triple_real D F G) h (CTwoDet.correct (triple D F G))
  have hq : ((half i j z).1.toInt:ℝ)/(half i j z).2.toInt =
      (decode D - decode F - decode G)⁻¹ i j / 2 := by
    rw [he]
    exact half_value i j z
  rw [← hq]
  exact clip_error (12*L+1) (half i j z) (half_nonzero i j z hd)

theorem finish_bound (L : ℕ) (i j : I) (z : Last I w) :
    (finish L i j z).toNat ≤ 2^(12*L+1) := by
  unfold finish read
  exact clip_le _ _ _

def kernel (I : Type) [Fintype I] [DecidableEq I] (w : ℕ) : Kernel I w where
  product := product
  finish := finish
  product_cost := product_cost I w
  finish_cost := finish_cost w
  product_error := product_error
  finish_error := finish_error
  finish_bound := finish_bound

end FourierSchur.CTwoRound

end
end

-- A2 TM Log Coeff
section

/-! # A.2. A finite rational formula for every quantized logarithm coefficient -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.A2TMLog
open Polynomial Finset
open ElementaryFunctions (rescale)

theorem coeff_binomial (a : ℝ) (r i : ℕ) :
    ((1 - C a * X)^r).coeff i = (r.choose i:ℝ) * (-a)^i := by
  have he : (1-C a*X)^r = ((1+X)^r).comp (C (-a)*X) := by
    rw [pow_comp,add_comp,one_comp,X_comp,map_neg,neg_mul,sub_eq_add_neg]
  rw [he,comp_C_mul_X_coeff,coeff_one_add_X_pow]

/-- The expression used for a hardwired entry. All operations up to
quantization are on rational numbers, including the constant term. -/
def coefficient (p d k i : ℕ) : ℚ :=
  (if i = 0 then ((k:ℚ)+1-d) *
    ∑ j ∈ range (p+k+d+5), ((2:ℚ)⁻¹)^(j+1) / ((j:ℚ)+1) else 0) -
  ∑ j ∈ range (p+2),
    ((j+1).choose i : ℚ) * (-((2:ℚ)^(k+1))⁻¹)^i / ((j:ℚ)+1)

theorem coefficient_real (p d k i : ℕ) :
    (rescale d (logPoly p d k)).coeff i =
      (if i = 0 then ((k:ℝ)+1-d) * two (p+k+d+5) else 0) -
      ∑ j ∈ range (p+2), ((j+1).choose i:ℝ) * (-((2:ℝ)^(k+1))⁻¹)^i / ((j:ℝ)+1) := by
  rw [rescale,comp_C_mul_X_coeff,logPoly,coeff_sub,coeff_C,finsetSum_coeff,sub_mul,sum_mul]
  congr 1
  · split <;> simp_all
  · apply sum_congr rfl
    intro j _
    rw [coeff_C_mul,coeff_binomial]
    have he : -((2:ℝ)^(k+1)/2^d)⁻¹ * (2^d)⁻¹ = -((2:ℝ)^(k+1))⁻¹ := by
      field_simp
    rw [← he,mul_pow]
    ring

theorem coefficient_eq (p d k i : ℕ) :
    (rescale d (logPoly p d k)).coeff i = (coefficient p d k i : ℝ) := by
  rw [coefficient_real,coefficient]
  by_cases hi : i = 0
  · simp [hi,two]
  · simp [hi]

def rounded (p d k b i : ℕ) : ℤ :=
  ⌊coefficient p d k i * 2^b⌋

theorem rounded_eq (p d k b i : ℕ) :
    ⌊(rescale d (logPoly p d k)).coeff i * 2^b⌋ = rounded p d k b i := by
  rw [coefficient_eq,rounded,← Rat.floor_cast (α:=ℝ)]
  simp only [Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]

end FourierSchur.A2TMLog

end
end

-- C Build Base
section

/-! C.4. The finite words and the block layout of the coefficient generator. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildBase
open CFourSlots CFourCoeff ElementaryFixed

abbrev Tick (L : ℕ) := BitVec (L+2)
abbrev Time (L : ℕ) := Tick L × Tick L
abbrev Power (L : ℕ) := BitVec (500*L^2+2)
abbrev Powers (L : ℕ) := Deg L → Power L
abbrev SlotState (L : ℕ) := Code L → Bool × Tick L × Powers L
abbrev SiteInfo (L : ℕ) := Tick L × Powers L
abbrev Lane (L : ℕ) := Unit ⊕ Bool ⊕ (Bool × Code L × Deg L)
abbrev RawInput (m L : ℕ) := Fin m → (Bool → Tick L) × (Bool → Bool)
abbrev Scalar (L : ℕ) := CBuildFixed.Word L
abbrev Band (m L : ℕ) := Fin m → Fin 3 → Lane L → Lane L → Scalar L

end FourierSchur.CBuildBase

end
end

-- C Build Fixed Bound
section

/-! # C.4. Joint magnitude and absolute error bounds on fixed-point values -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.CBuildFixedBound
open CBuildFixed ElementaryFixed CFourNumeric CFourKernel
open Finset hiding val

def B (L : ℕ) := (2:ℝ)^(50*L^2)
def ulp (L : ℕ) := ((2:ℝ)^(p L))⁻¹

variable {L e f : ℕ} {x y : Word L} {a b : ℝ}

theorem B_eq (L : ℕ) : B L = size L ^ (50*L) := by
  rw [B,size,← pow_mul]
  congr 1
  ring

theorem digits (L e : ℕ) : B L ^ e = (2:ℝ)^((50*e)*L^2) := by
  rw [B, ← pow_mul]
  congr 1
  ring

theorem scale_eq (L : ℕ) : B L ^ 100 = (2:ℝ)^(p L) := digits L 100

theorem base_small (h : 32 ≤ size L) : size L ≤ B L := by
  rw [B_eq]
  exact le_self_pow₀ (one_size _) (by have := L_pos h; omega)

theorem big (h : 32 ≤ size L) : 32 ≤ B L := h.trans (base_small h)

theorem oneB (L : ℕ) : 1 ≤ B L := one_le_pow₀ (by norm_num)

theorem up (L : ℕ) (h : e ≤ f) : B L ^ e ≤ B L ^ f :=
  pow_le_pow_right₀ (oneB _) h

theorem one_power (L e : ℕ) : 1 ≤ B L ^ e := one_le_pow₀ (oneB L)

theorem ulp_pos (L : ℕ) : 0 < ulp L := by unfold ulp; positivity

theorem ulp_le (L : ℕ) : ulp L ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem ulp_power (L : ℕ) {n k : ℕ} (h : n+k = 100) :
    B L ^ n * ulp L = ((2:ℝ)^((50*k)*L^2))⁻¹ := by
  have hp : 0 < B L := lt_of_lt_of_le zero_lt_one (oneB L)
  rw [← digits,ulp,← scale_eq,← h,pow_add]
  field_simp

theorem range_bound (L : ℕ) (h : e ≤ 100) : B L ^ e ≤ 2^(p L) :=
  (up L h).trans_eq (scale_eq L)

def Good (L e : ℕ) (x : Word L) (a : ℝ) : Prop :=
  |a| ≤ B L ^ e ∧ |val x - a| ≤ B L ^ e * ulp L

theorem Good.raise (hx : Good L e x a) (h : e ≤ f) : Good L f x a :=
  ⟨hx.1.trans (up L h),hx.2.trans (mul_le_mul_of_nonneg_right (up L h) (ulp_pos _).le)⟩

theorem Good.bound (hx : Good L e x a) : |val x| ≤ 2 * B L ^ e := by
  have hu := hx.2.trans (mul_le_of_le_one_right
    (zero_le_one.trans (one_power _ _)) (ulp_le L))
  linarith [abs_sub_abs_le_abs_sub (val x) a, hx.1]

theorem Good.exact (hx : val x = a) (ha : |a| ≤ B L ^ e) : Good L e x a := by
  exact ⟨ha,by rw [hx,sub_self,abs_zero]; exact mul_nonneg (zero_le_one.trans (one_power _ _)) (ulp_pos _).le⟩

theorem Good.quantize (ha : |a| ≤ B L ^ e) (h : e ≤ 100) :
    Good L e (quant (p L) a) a := by
  exact ⟨ha,(val_quant _ (ha.trans (range_bound L h))).trans
    (le_mul_of_one_le_left (ulp_pos _).le (one_power _ _))⟩

theorem Good.mul (h : 32 ≤ size L) (hx : Good L e x a) (hy : Good L f y b)
    (he : e + f + 1 ≤ 100) : Good L (e+f+1) (ElementaryFixed.mul x y) (a*b) := by
  have hb := big h
  have hk : 0 ≤ B L ^ (e+f) := zero_le_one.trans (one_power _ _)
  have hp : |val x * val y| ≤ (2:ℝ)^(p L) := by
    rw [abs_mul]
    refine (mul_le_mul hx.bound hy.bound (abs_nonneg _) (by positivity)).trans
      (le_trans ?_ (range_bound L he))
    rw [pow_succ, pow_add]
    nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ B L by linarith)
      (show 0 ≤ B L^e * B L^f by positivity)]
  constructor
  · rw [abs_mul]
    refine (mul_le_mul hx.1 hy.1 (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]
    exact up _ (by omega)
  have hm : |val x * val y - a*b| ≤ 3*(B L^(e+f)*ulp L) := by
    rw [show val x * val y - a*b = val x*(val y-b) + (val x-a)*b by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul hx.bound hy.2 (abs_nonneg _) (by positivity))
      (mul_le_mul hx.2 hy.1 (abs_nonneg _) (by have := ulp_pos L; positivity))).trans_eq ?_
    rw [pow_add]
    ring
  refine (abs_sub_le _ (val x*val y) _).trans ((add_le_add (val_mul hp) hm).trans ?_)
  · change ulp L + _ ≤ _
    rw [pow_succ]
    have hu := le_mul_of_one_le_left (ulp_pos L).le (one_power L (e+f))
    linarith only [hu,mul_le_mul_of_nonneg_right (show 4 ≤ B L by linarith)
      (mul_nonneg hk (ulp_pos L).le)]

theorem Good.sub (h : 32 ≤ size L) (hx : Good L e x a) (hy : Good L e y b)
    (he : e+1 ≤ 100) : Good L (e+1) (x-y) (a-b) := by
  have hb := big h
  have hu : B L^e + B L^e ≤ B L^(e+1) := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ B L by linarith)
      (show 0 ≤ B L ^ e by positivity)]
  have hp : |val x - val y| ≤ 4 * 2^(p L) := by
    refine (abs_sub _ _).trans ((add_le_add hx.bound hy.bound).trans ?_)
    linarith [range_bound L (show e ≤ 100 by omega)]
  refine ⟨(abs_sub _ _).trans ((add_le_add hx.1 hy.1).trans hu),?_⟩
  rw [val_sub hp,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add hx.2 hy.2).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hu (ulp_pos _).le

theorem val_sum {ι : Type} (s : Finset ι) (z : ι → Word L)
    (h : |∑ i ∈ s, val (z i)| ≤ 4 * 2^(p L)) :
    val (∑ i ∈ s, z i) = ∑ i ∈ s, val (z i) := by
  have he : (∑ i ∈ s, val (z i)) =
      ((∑ i ∈ s, (z i).toInt : ℤ):ℝ) / 2^(p L) := by
    rw [Int.cast_sum,sum_div]
    rfl
  rw [he] at h ⊢
  rw [← val_int h]
  congr 1
  change _ = ((∑ i ∈ s, (z i).toInt : ℤ) : Word L)
  rw [Int.cast_sum]
  exact sum_congr rfl (fun _ _ => BitVec.ofInt_toInt.symm)

theorem Good.sum {ι : Type} (s : Finset ι) (z : ι → Word L) (v : ι → ℝ)
    (hc : (s.card:ℝ) ≤ B L) (he : e+1 ≤ 100)
    (hz : ∀ i ∈ s, Good L e (z i) (v i)) :
    Good L (e+1) (∑ i ∈ s, z i) (∑ i ∈ s, v i) := by
  have hb := oneB L
  have hi {u : ι → ℝ} {r : ℝ} (hr : 0 ≤ r) (hu : ∀ i ∈ s, |u i| ≤ r) :
      |∑ i ∈ s, u i| ≤ B L*r := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hu).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc hr
  have hm := hi (u := fun i => val (z i)) (r:=2*B L^e) (by positivity)
    (fun i h => (hz i h).bound)
  have hp : |∑ i ∈ s, val (z i)| ≤ 4 * 2^(p L) := by
    refine hm.trans ?_
    have hh := range_bound L he
    rw [pow_succ'] at hh
    linarith [show 0 < (2:ℝ)^(p L) by positivity]
  constructor
  · rw [pow_succ']
    exact hi (by positivity) (fun i h => (hz i h).1)
  · rw [val_sum s z hp,← sum_sub_distrib,pow_succ',mul_assoc]
    exact hi (by have := ulp_pos L; positivity) (fun i h => (hz i h).2)

end FourierSchur.CBuildFixedBound

end
end

-- C Build Fixed Operations
section

/-! # C.4. Scalar evaluation programs on the common grid -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildFixed
open ElementaryFixed CFourCoeff CFourNumeric
open Finset hiding val

def w (L : ℕ) := 2*p L+4

def radius (L : ℕ) := 2*L+4

def invWord (L : ℕ) (x : Word L) : Word L :=
  (ElementaryRatio.division (p L) (quant (p L) 1,x)).2.setWidth (w L)

def logWord (L : ℕ) (x : Word L) : Word L :=
  ElementaryArithmetic.shorten _ (p L)
    ((Elementary.logarithm (w L) (p L) (p L) (by unfold w; omega)).choose x)

def diagonal (L : ℕ) (y : Word L) : Word L :=
  ElementaryArithmetic.shorten _ (p L)
    ((Elementary.exponential (w L) (p L) (p L) (radius L) (by unfold w; omega)).choose y)

def powerWord (L : ℕ) (x : Word L) : ℕ → Word L
  | 0 => quant (p L) 1
  | k+1 => mul (powerWord L x k) x

def monomial (L : ℕ) (x d : Word L) (k a : ℕ) : Word L :=
  mul (mul (powerWord L (0-x) (k-a)) (quant (p L) (k.choose a)))
    (powerWord L (invWord L d) k)

def expansion (L : ℕ) (x d : Word L) (a : ℕ) : Word L :=
  ∑ k ∈ range (degree L+1), monomial L x d k a

def raw (L : ℕ) (a : Deg L) (x : rawInput L) : Word L :=
  mul x.1 (mul (mul x.2.1 (invWord L x.2.2.2))
    (expansion L x.2.2.1 x.2.2.2 a.val))

def index (L a : ℕ) : Deg L :=
  ⟨min a (degree L),Nat.lt_succ_of_le (min_le_right _ _)⟩

def summand (L : ℕ) (x : evalInput L) (k a : ℕ) : Word L :=
  mul (monomial L x.1 x.2.1 (k+1) a)
    (mul (x.2.2 (index L a)) (quant (p L) (1/((k:ℝ)+1))))

def evaluate (L : ℕ) (x : evalInput L) : Word L :=
  mul (logWord L x.2.1) (x.2.2 (index L 0)) -
    ∑ k ∈ range (degree L), ∑ a ∈ range (k+2), summand L x k a

theorem evaluate_zero {L : ℕ} (x : evalInput L) (hu : ∀ a, val (x.2.2 a) = 0) :
    val (evaluate L x) = 0 := by
  have h (a : Deg L) : (x.2.2 a).toInt = 0 := by
    have hv := hu a
    rw [val,div_eq_zero_iff] at hv
    exact_mod_cast hv.resolve_right (by positivity)
  simp [evaluate,summand,mul,h,val]

end FourierSchur.CBuildFixed

end
end

-- C One Rotation Arithmetic
section

/-! # Computing a binary half angle with two square roots and a ratio -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.COneRotation
open BitCircuit ElementaryArithmetic ElementaryRatio ElementarySize
open ElementaryFixed (W val)
open ElementaryFunctions (input boundedCost)
open ElementarySeries (arcLength)

variable {d p n m L : ℕ}

def unit (d w : ℕ) : BitVec w := BitVec.ofInt _ (2^d)

theorem unit_decode (d w : ℕ) (hw : d+2 ≤ w) : decode d (unit d w) = 1 := by
  have h : |(2:ℤ)^d| < 2^(w-1) := by
    rw [abs_of_pos (by positivity)]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  rw [unit,decode,ElementaryBits.exact_cast (by omega) h]
  push_cast
  exact div_self (by positivity)

theorem widen (x : BitVec n) (h : n < m) : (x.setWidth m).toInt = (x.toNat:ℤ) := by
  rw [← BitVec.setWidth'_eq h.le]
  exact BitVec.toInt_setWidth'_of_lt h

def leftRoot (p : ℕ) (x : BitVec (d+1)) :=
  sqrtWord d p (minus (x.setWidth (d+2),0))

def rightRoot (p : ℕ) (x : BitVec (d+1)) :=
  sqrtWord d p (minus (unit d (d+2),x.setWidth (d+2)))

abbrev rootWidth (d p : ℕ) := d+2+3+p+1

def pair (p : ℕ) (x : BitVec (d+1)) : Pair (rootWidth d p+1+3) :=
  (plus (0,(rightRoot p x).setWidth (rootWidth d p+1)),
   plus (unit p (rootWidth d p+1),(leftRoot p x).setWidth (rootWidth d p+1)))

def mag (p : ℕ) (x : BitVec n) : ℝ := (x.toNat : ℝ) / 2^p

theorem mag_nonneg (p : ℕ) (x : BitVec n) : 0 ≤ mag p x := by
  unfold mag
  positivity

theorem mag_le {x : BitVec (d+1)} (hx : x.toNat < 2^d) : mag d x ≤ 1 := by
  rw [mag,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast hx.le

theorem root_error (p : ℕ) (x : BitVec n) (hx : 0 ≤ decode d x) :
    |mag p (sqrtWord d p x) - Real.sqrt (decode d x)| ≤ ((2:ℝ)^p)⁻¹ := by
  rw [decode,le_div_iff₀ (by positivity),zero_mul] at hx
  exact sqrt_accuracy d p x (by exact_mod_cast hx)

theorem roots (p : ℕ) (x : BitVec (d+1)) (hx : x.toNat < 2^d) :
    |mag p (leftRoot p x) - Real.sqrt (mag d x)| ≤ ((2:ℝ)^p)⁻¹ ∧
    |mag p (rightRoot p x) - Real.sqrt (1-mag d x)| ≤ ((2:ℝ)^p)⁻¹ := by
  have he : decode d (x.setWidth (d+2)) = mag d x := by
    rw [decode,widen x (by omega)]
    simp [mag]
  have hl : decode d (minus (x.setWidth (d+2),0)) = mag d x := by
    rw [minus_exact,he]
    simp [decode]
  have hr : decode d (minus (unit d (d+2),x.setWidth (d+2))) = 1-mag d x := by
    rw [minus_exact,unit_decode d _ le_rfl,he]
  exact ⟨by rw [leftRoot,← hl]; exact root_error p _ (hl.symm ▸ mag_nonneg d x),
    by rw [rightRoot,← hr]; exact root_error p _ (hr.symm ▸ sub_nonneg.mpr (mag_le hx))⟩

abbrev pairWidth (d p : ℕ) := rootWidth d p+1+3
abbrev ratioWidth (d p : ℕ) := pairWidth d p+p+1+1

def ratio (p : ℕ) (x : BitVec (d+1)) : BitVec (ratioWidth d p) :=
  (division p (pair p x)).2.setWidth _

theorem pair_value (p : ℕ) (x : BitVec (d+1)) :
    decode p (pair p x).1 = mag p (rightRoot p x) ∧
    decode p (pair p x).2 = 1+mag p (leftRoot p x) := by
  have h (z : BitVec (rootWidth d p)) :
      decode p (z.setWidth (rootWidth d p+1)) = mag p z := by
    rw [decode,widen z (by omega)]
    simp [mag]
  simp only [pair,plus_exact,unit_decode p (rootWidth d p+1) (by unfold rootWidth; omega),
    h]
  simp [decode]

theorem ratio_accuracy (p : ℕ) (x : BitVec (d+1)) (hx : x.toNat < 2^d) :
    |input p (ratio p x) - slope (mag d x)| ≤ 3*((2:ℝ)^p)⁻¹ := by
  obtain ⟨ha,hb⟩ := roots p x hx
  refine slope_error (mag_nonneg d x) (mag_nonneg _ _) ha hb ?_
  obtain ⟨h₁,h₂⟩ := pair_value p x
  have hd : (pair p x).2.toInt ≠ 0 := by
    intro h
    rw [decode,h,Int.cast_zero,zero_div] at h₂
    linarith [mag_nonneg p (leftRoot p x)]
  have he : mag p (rightRoot p x) / (1 + mag p (leftRoot p x)) =
      |((pair p x).1.toInt:ℝ)/(pair p x).2.toInt| := by
    have eq : mag p (rightRoot p x) / (1 + mag p (leftRoot p x)) =
        ((pair p x).1.toInt:ℝ)/(pair p x).2.toInt := by
      rw [← h₁,← h₂,decode,decode,div_div_div_cancel_right₀ (by positivity)]
    rw [← eq,abs_of_nonneg (div_nonneg (mag_nonneg _ _) (add_nonneg zero_le_one (mag_nonneg _ _)))]
  rw [he,ratio,input,widen _ (by unfold ratioWidth; exact Nat.lt_succ_self _),Int.cast_natCast]
  exact quotient_magnitude p (pair p x) hd

def rootFee (d p : ℕ) := 2+(d+2)*2+(2+16*(d+2+4)^3+8*(d+2+4)^2)+sqrtCharge (d+2+3) d p

def partFee (d p : ℕ) :=
  2+(rootFee d p+(rootWidth d p+1)*2)+8*(rootWidth d p+1+4)^2

def ratioFee (d p : ℕ) :=
  partFee d p+partFee d p+divCharge (pairWidth d p) p+ratioWidth d p*2

theorem roots_cost (d p : ℕ) :
    HasCost (fun x : BitVec (d+1) => leftRoot p x) (rootFee d p) ∧
    HasCost (fun x : BitVec (d+1) => rightRoot p x) (rootFee d p) := by
  have hx := ElementaryBits.zero_extend (d+1) (d+2)
  have h := minus_cost (w:=d+2) (by omega)
  have s := sqrt_cost (d+2+3) d p (by omega)
  constructor
  · exact (s.comp (h.comp (hx.pair (HasCost.const _ 0)))).mono (by
      unfold rootFee
      rw [Nat.add_comm 2 ((d+2)*2)])
  · exact s.comp (h.comp ((HasCost.const _ (unit d (d+2))).pair hx))

theorem ratio_cost (d p : ℕ) : HasCost (fun x : BitVec (d+1) => ratio p x) (ratioFee d p) := by
  obtain ⟨a,b⟩ := roots_cost d p
  have z := ElementaryBits.zero_extend (rootWidth d p) (rootWidth d p+1)
  have h := plus_cost (w:=rootWidth d p+1) (by omega)
  have y := h.comp ((HasCost.const _ 0).pair (z.comp b))
  have x := h.comp ((HasCost.const _ (unit p (rootWidth d p+1))).pair (z.comp a))
  have r := (div_cost (pairWidth d p) p (by unfold pairWidth; omega)).comp (y.pair x)
  exact (ElementaryBits.zero_extend _ (ratioWidth d p)).comp ((HasCost.snd _ _).comp r)

theorem ratio_fee_poly {f g : ℕ → ℕ} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (fun i => ratioFee (f i) (g i)) := by
  have hv := hf.add (const 2)
  have hw := hv.add (const 3)
  have hb := (hw.add hg).add (const 1)
  have hr := (hb.add (const 1)).add (const 3)
  have hx := ((hr.add hg).add (const 1)).add (const 1)
  have hA := ((((const 2).add (hv.mul (const 2))).add (arithmetic_size hv).2.1).add
    (sqrt_size hw hf hg))
  have hB := ((const 2).add (hA.add ((hb.add (const 1)).mul (const 2)))).add
    (arithmetic_size (hb.add (const 1))).1
  exact (((hB.add hB).add (divide_size hr hg)).add (hx.mul (const 2)))

end FourierSchur.COneRotation

end
end
