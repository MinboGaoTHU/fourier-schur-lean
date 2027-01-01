import FourierSchur.ExteriorPowers.ExteriorDualRow
import FourierSchur.ExteriorPowers.ExteriorCompressOrder
import FourierSchur.Recursion.RecursionNodeTreeCost
import FourierSchur.HarmonicAnalysis.PieriSpectrum
import FourierSchur.Uniformity.GridOffset
import FourierSchur.Uniformity.BranchSignTM
import FourierSchur.Encodings.RectCorner
import FourierSchur.ExteriorPowers.ExteriorFieldGroupsStandard
import FourierSchur.PulseCircuits.BankJoinCert
import FourierSchur.PulseCircuits.MaskedMachine
import FourierSchur.PulseGeneration.RouteSwitchMass
import FourierSchur.Uniformity.AlphabetSupport
import FourierSchur.CircuitPrimitives.SmallUniformBoost

-- Exterior Dual Woven
section

/-! Put all copies on the original second word, in row-major order, and
identify the unrestricted collective matrix units of that word. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open Transfer (Test create remove unitOp signAt)
variable {m d : ℕ}

open Tableaux (Word)
open OriginalAlphabet (fullEntries fullHamiltonian)
open WordCasimir (vec E)

abbrev Long (r : ℕ) := Word (r*r) (r+r)
abbrev Physical (k r : ℕ) := HaarPair.Joint k (r*r) (r+r)
def reshape (w : Long r) : Rows r := fun i j => w (finProdFinEquiv (i,j))
def flatten (W : Rows r) : Long r :=
  fun a => let p := finProdFinEquiv.symm a; W p.1 p.2

theorem reshape_flatten (W : Rows r) : reshape (flatten W) = W := by
  funext i j
  simp [reshape,flatten]

theorem flatten_reshape (w : Long r) : flatten (reshape w) = w := by
  funext a
  exact congrArg w (finProdFinEquiv.apply_symm_apply a)

theorem reshape_replace (w : Long r) (i j : Fin r) (u : Modes r) :
    reshape (Function.update w (finProdFinEquiv (i,j)) u) = replace (reshape w) i j u := by
  funext a b
  by_cases ha : a = i
  · subst a
    by_cases hb : b = j
    · simp [hb,reshape,replace]
    · simp [hb,reshape,replace]
  · simp [ha,reshape,replace]

def woven (k r : ℕ) : Vector k r →L[ℂ] Physical k r :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun f => WithLp.toLp 2 (fun i => expandRows (read f i.1) (reshape i.2))
       map_add' := by
         intro f g
         apply PiLp.ext
         intro i
         simp [expandRows,read,mul_add]
       map_smul' := by
         intro c f
         apply PiLp.ext
         intro i
         simp [expandRows,read,mul_left_comm] } : Vector k r →ₗ[ℂ] Physical k r)

theorem woven_at (f : Vector k r) (w : Letters k r) (b : Long r) :
    woven k r f (w,b) = expandRows (read f w) (reshape b) := rfl

theorem woven_perm (f : Vector k r) (w : Letters k r) (x : Group r) (h : middle x)
    (σ : Orders r) : woven k r f (w,flatten (permRows x h σ)) = orderAmplitude σ * f (w,x) := by
  rw [woven_at,reshape_flatten,expand_perm]
  rfl

theorem left_at (f : Physical k r) (w : Letters k r) (b : Long r) (u v : Modes r) :
    fullEntries k (r*r) (r+r) false u v f (w,b) =
      ∑ j, if w j = u then f (Function.update w j v,b) else 0 := by
  change vec k (r+r) (E k u v (HaarPair.first b f)) w = _
  rw [E,Collective.units,LinearMap.sum_apply,map_sum,Finset.sum_apply]
  simp only [SiteRestriction.site_coeff,HaarPair.read_first]

theorem right_at (f : Vector k r) (w : Letters k r) (b : Long r) (u v : Modes r) :
    fullEntries k (r*r) (r+r) true u v (woven k r f) (w,b) =
      expandRows (collective v u (read f w)) (reshape b) := by
  change vec (r*r) (r+r) (E (r*r) u v (HaarPair.second w (woven k r f))) b = _
  rw [E,Collective.units,LinearMap.sum_apply,map_sum,Finset.sum_apply]
  simp only [SiteRestriction.site_coeff,HaarPair.read_second,woven_at]
  rw [← Equiv.sum_comp (finProdFinEquiv (m:=r) (n:=r)),Fintype.sum_prod_type,expand_collective]
  simp only [reshape_replace]
  rfl

end FourierSchur.ExteriorDual

end
end

-- Exterior Mask Result
section

/-! A prefix-masked H⁺ pulse on an arbitrary joint input over the promised width spaces. The spectator sites are zero letters and the output uses the original real time. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux SiteWidth PulseSlot.Masked QueryPhysical
open HaarPair (Joint)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {p k l K b n D : ℕ} {s t : Finset (Fin n)}

open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState)
open NandCompiler (ket)
open OriginalAlphabet.Retained (evolution)

theorem real_slot (hk : k ≤ K) (hl : l ≤ K) (hb : 0 < b)
    {t : ℝ} (ht : |t| ≤ 1) (q : ElementaryFixed.W p) (hq : q = ElementaryFixed.quant p t)
    (x : HaarPair.Space k l b b) :
    ∃ v : Sections p K b, Supported b v ∧ (∀ c, v c ≠ 0 → c = ctrl K k l q) ∧
      ‖nativeState v‖ = ‖x‖ ∧
      nativeState v = ∑ i : Word k b × Word l b,
        x.val i • ket (nativeCode (ctrl K k l q) (double K hb i.1 i.2)) ∧
      nativeState (pulse b (fun _ => t) v) = ∑ i : Word k b × Word l b,
        (evolution k l b b false t x).val i •
          ket (nativeCode (ctrl K k l q) (double K hb i.1 i.2)) := by
  have h : |ElementaryFixed.val q| ≤ 1 := by
    rw [hq]
    exact QueryPrecision.time_bound p ht
  exact slot (ctrl K k l q) h (left_size hk l q) (right_size k hl q) hb
    (blank _ _ hb) t (double K hb) (merge_double hk hl hb q) x

end FourierSchur.ExteriorMask

end
end

-- Exterior Dual Alternating
section

/-! Swapping two positions in one copy negates the full embedded word. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open Transfer (Test create remove unitOp signAt)
variable {m d : ℕ}

open Equiv (swap)

def exchangeAt (i j l : Fin r) :=
  swap (finProdFinEquiv (i,j)) (finProdFinEquiv (i,l))

theorem exchange_reshape (b : Long r) (i j l : Fin r) :
    reshape (b ∘ exchangeAt i j l) =
      Function.update (reshape b) i (reshape b i ∘ swap j l) := by
  funext a c
  by_cases ha : a = i
  · subst a
    rw [Function.update_self]
    by_cases h : c = j
    · simp [reshape,exchangeAt,h]
    by_cases h' : c = l
    · simp [reshape,exchangeAt,h']
    have hj : finProdFinEquiv (i,c) ≠ finProdFinEquiv (i,j) := by simp [h]
    have hl : finProdFinEquiv (i,c) ≠ finProdFinEquiv (i,l) := by simp [h']
    simp [reshape,exchangeAt,Equiv.swap_apply_of_ne_of_ne hj hl,
      Equiv.swap_apply_of_ne_of_ne h h']
  · have hj : finProdFinEquiv (a,c) ≠ finProdFinEquiv (i,j) := by simp [ha]
    have hl : finProdFinEquiv (a,c) ≠ finProdFinEquiv (i,l) := by simp [ha]
    simp [reshape,exchangeAt,Equiv.swap_apply_of_ne_of_ne hj hl,ha]

theorem expand_alternating (f : Group r → ℂ) (W : Rows r) (i j l : Fin r) (h : j ≠ l) :
    expandRows f (Function.update W i (W i ∘ swap j l)) = -expandRows f W := by
  have he := read_replace W i (W i) f
  rw [Function.update_eq_self] at he
  rw [read_replace,act_perm,he]
  simp [rowSign,Equiv.Perm.sign_swap h]

theorem woven_alternating (f : Vector k r) (w : Letters k r) (b : Long r) (i j l : Fin r)
    (h : j ≠ l) :
    woven k r f (w,b ∘ exchangeAt i j l) = -woven k r f (w,b) := by
  rw [woven_at,woven_at,exchange_reshape,expand_alternating _ _ _ _ _ h]

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Images
section

/-! Both unrestricted two-word operators of (2.9), at the actual word
lengths k and r². The sign is on the contraction, with no sign on the swap. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open Transfer (Test create remove unitOp signAt)
variable {m d : ℕ}

open OriginalAlphabet (fullEntries fullHamiltonian)
open Collective (contractSum swapSum)

theorem matrix_totals (f : Vector k r) (w : Letters k r) (b : Long r) (d : Bool) :
    fullHamiltonian k (r*r) (r+r) d (woven k r f) (w,b) =
      expandRows (lanes d (read f) w) (reshape b) := by
  cases d <;>
    simp only [fullHamiltonian,Bool.false_eq_true,if_false,if_true,swapSum,contractSum,
      _root_.sum_apply,mul_apply_eq_comp,WithLp.ofLp_sum,Finset.sum_apply,left_at,right_at] <;>
    simp_rw [Finset.sum_comm (s:=Finset.univ (α:=Modes r)) (t:=Finset.univ (α:=Fin k))] <;>
    simp only [Finset.sum_ite_eq,Finset.mem_univ,expandRows,lanes,Bool.false_eq_true,if_false,if_true,Finset.mul_sum]

def signedTime (d : Bool) (t : ℝ) := if d then -t else t

theorem matrix_scaled (f : Vector k r) (d : Bool) (t : ℝ) :
    ((((-(signedTime d t) / (r:ℝ) : ℝ) : ℂ) * Complex.I) •
      (fullHamiltonian k (r*r) (r+r) d (woven k r f))) =
      woven k r (((-Complex.I * (t:ℂ)) • H k r d) f) := by
  rw [_root_.smul_apply,map_smul]
  apply PiLp.ext
  rintro ⟨w,b⟩
  rw [PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,matrix_totals,woven_at]
  change _ = _ * (rowProduct (reshape b) * generator d (read f) w (shape (reshape b)))
  cases d <;> simp only [expandRows,generator,signedTime,Bool.false_eq_true,if_true,if_false] <;>
    push_cast <;> ring

theorem word_evolution (f : Vector k r) (d : Bool) (t : ℝ) :
    QueryPrecision.evolution (fullHamiltonian k (r*r) (r+r) d) r (signedTime d t)
      (woven k r f) = woven k r (pulse k r d t f) := by
  unfold QueryPrecision.evolution ModeDecomposition.rotation pulse
  refine OriginalAlphabet.exp_intertwine (woven k r) _ _ ?_ f
  intro g
  rw [_root_.smul_apply]
  exact matrix_scaled g d t

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Initial
section

/-! The initially occupied subset is the second summand.  With the inverse
permutation written to the order tape, its coefficients are the ordinary
normalized alternating tensor coefficients of the set-1 letters. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open Transfer (Test create remove unitOp signAt)
variable {m d : ℕ}

def filled (r : ℕ) : Group r := fun _ => entries (Fin.natAdd r : Fin r → Modes r)

theorem filled_ordered (r : ℕ) : StrictMono (Fin.natAdd r : Fin r → Modes r) :=
  fun _ _ h => Nat.add_lt_add_left h _

theorem filled_middle (r : ℕ) : middle (filled r) := by
  intro i
  rw [filled,entries,Finset.card_image_of_injective _ (filled_ordered r).injective,
    Finset.card_univ,Fintype.card_fin]

theorem filled_sorted (i : Fin r) : sortedRows (filled r) (filled_middle r) i = Fin.natAdd r := by
  symm
  exact Finset.orderEmbOfFin_unique (filled_middle r i)
    (fun j => Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩) (filled_ordered r)

def filledRows (σ : Orders r) : Rows r :=
  fun i j => finSumFinEquiv (Sum.inr (σ i j))

theorem filled_rows (σ : Orders r) :
    filledRows σ = permRows (filled r) (filled_middle r) (fun i => (σ i).symm) := by
  funext i j
  rw [permRows,filled_sorted]
  rfl

theorem filled_value (σ : Orders r) (f : Vector k r) (w : Letters k r) :
    woven k r f (w,flatten (filledRows σ)) = orderAmplitude σ * f (w,filled r) := by
  rw [filled_rows,woven_perm]
  simp only [orderAmplitude,rowSign_reverse]

theorem filled_weight (σ : Orders r) :
    orderAmplitude σ = (Real.sqrt (Fintype.card (Orders r):ℝ) : ℂ)⁻¹ * ∏ i, rowSign (σ i) := by
  have hpow : (Real.sqrt (Nat.factorial r:ℝ))^r = Real.sqrt ((Nat.factorial r:ℝ)^r) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [← pow_mul,mul_comm r,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  simp only [orderAmplitude,Finset.prod_mul_distrib,Finset.prod_const,rowScale,Finset.card_univ,
    Fintype.card_fin,Orders,Fintype.card_fun,Fintype.card_perm,Nat.cast_pow,
    ← hpow,Complex.ofReal_pow,inv_pow]

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Positions
section

/-! Every nonzero coefficient of the expanded vector has unique occupied
subsets and unique permutation labels. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open Transfer (Test create remove unitOp signAt)
variable {m d : ℕ}

abbrev Middle (r : ℕ) := {x : Group r // middle x}
abbrev Source (r : ℕ) := Middle r × Orders r

def arrange (p : Source r) : Long r := flatten (permRows p.1.val p.1.property p.2)

theorem arrange_shape (p : Source r) : shape (reshape (arrange p)) = p.1.val := by
  rw [arrange,reshape_flatten,perm_shape]

theorem arrange_injective (r : ℕ) : Function.Injective (arrange (r:=r)) := by
  rintro ⟨x,σ⟩ ⟨y,τ⟩ he
  have hx : x = y := Subtype.ext ((arrange_shape (x,σ)).symm.trans
    ((congrArg (fun b => shape (reshape b)) he).trans (arrange_shape (y,τ))))
  subst y
  have h := congrArg reshape he
  simp only [arrange,reshape_flatten] at h
  congr 1
  funext i
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro j
  exact (sorted_strict _ x.property i).injective (congrFun (congrFun h i) j)

theorem arrange_exists (W : Rows r) (hi : ∀ i, Function.Injective (W i)) :
    ∃ p : Source r, permRows p.1.val p.1.property p.2 = W := by
  have hm : middle (shape W) := by
    intro i
    rw [shape,entries,Finset.card_image_of_injective _ (hi i),Finset.card_univ,Fintype.card_fin]
  have hs (i j : Fin r) : ∃ a, sortedRows _ hm i a = W i j :=
    (sorted_onto _ hm i _).mpr (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  choose φ hφ using hs
  have hin (i : Fin r) : Function.Injective (φ i) := by
    intro j l hj
    apply hi i
    rw [← hφ i j,← hφ i l,hj]
  let σ : Orders r := fun i =>
    (Equiv.ofBijective (φ i) ⟨hin i,Finite.surjective_of_injective (hin i)⟩).symm
  exact ⟨(⟨shape W,hm⟩,σ),funext fun i => funext fun j => hφ i j⟩

theorem woven_outside (f : Vector k r) (w : Letters k r) (b : Long r)
    (hb : b ∉ Set.range (arrange (r:=r))) :
    woven k r f (w,b) = 0 := by
  have he : ¬∀ i, Function.Injective (reshape b i) := by
    intro hi
    obtain ⟨p,hp⟩ := arrange_exists _ hi
    exact hb ⟨p,by rw [arrange,hp,flatten_reshape]⟩
  push Not at he
  obtain ⟨i,hi⟩ := he
  rw [woven_at]
  exact expand_collision _ _ i hi

theorem arrange_sum {A : Type*} [AddCommMonoid A] (f : Vector k r) (w : Letters k r)
    (T : Long r → ℂ → A) (ht : ∀ b, T b 0 = 0) :
    (∑ b : Long r, T b (woven k r f (w,b))) =
      ∑ x : Middle r, ∑ σ : Orders r, T (flatten (permRows x.val x.property σ))
        (orderAmplitude σ * f (w,x.val)) := by
  let g (p : Source r) := T (arrange p) (orderAmplitude p.2 * f (w,p.1.val))
  have h : (∑ p, g p) = ∑ b : Long r, T b (woven k r f (w,b)) := by
    refine Fintype.sum_of_injective _ (arrange_injective r) _ _ ?_ ?_
    · intro b hb
      rw [woven_outside f w b hb,ht]
    · intro p
      rw [arrange,woven_perm]
      rfl
  rw [Fintype.sum_prod_type] at h
  exact h.symm

end FourierSchur.ExteriorDual

end
end

-- Exterior Mask Scale
section

/-! Rescaling physical sections preserves each promised width and commutes with the actual native encoding. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux SiteWidth PulseSlot.Masked QueryPhysical
open HaarPair (Joint)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {p k l K b n D : ℕ} {s t : Finset (Fin n)}

open PulseSlot.Variable.Physical.Query.Wire (nativeState)

theorem fits_scale (a : ℂ) (v : Register n b) (h : fits D s v) :
    fits D s (a • v) := by
  intro z
  have he : subword s (words (a • v)) z = a • subword s (words v) z := by
    apply (WordCasimir.vec _ _).injective
    funext i
    rw [map_smul,subword_apply,words_coeff,Pi.smul_apply,subword_apply,words_coeff]
    rfl
  change Width D (subword s (words (a • v)) z)
  rw [he]
  exact (TransportWords.filtration s.card b D 0).smul_mem a (h z)

theorem supported_scale (a : ℂ) (v : Sections p K b) (h : Supported D v) :
    Supported D (a • v) := by
  intro c hne
  obtain ⟨ht,hl,hr⟩ := h c (fun e => hne (by rw [Pi.smul_apply,e,smul_zero]))
  exact ⟨ht,fits_scale a _ hl,fits_scale a _ hr⟩

theorem native_scale (a : ℂ) (v : Sections p K b) :
    nativeState (a • v) = a • nativeState v := by
  simp only [nativeState,Finset.smul_sum,Pi.smul_apply,PiLp.smul_apply,smul_assoc]

theorem pulse_scale (D : ℕ) (T : Controls p K → ℝ) (a : ℂ) (v : Sections p K b) :
    pulse D T (a • v) = a • pulse D T v := by
  funext c
  rw [Pi.smul_apply,pulse,pulse,Pi.smul_apply,map_smul]

end FourierSchur.ExteriorMask

end
end

-- Exterior Dual Width
section

/-! The exterior word meets the actual Schur–Weyl width promise r. In any
letter basis, a weight larger than r repeats a letter in one alternating row.
Swapping the two equal positions then annihilates the coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open Transfer (Test create remove unitOp signAt)
variable {m d : ℕ}

open Equiv (swap)
open SlotBlocks (tensor slots)
open SiteWidth (Width width_iff count)
open WordCasimir (vec)

theorem repeat_row (b : Long r) (a : Modes r) (h : r < count b a) :
    ∃ i j l : Fin r, j ≠ l ∧ b ∘ exchangeAt i j l = b := by
  let s := Finset.univ.filter (fun j => b j = a)
  have hc : (Finset.univ (α:=Fin r)).card < s.card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact h
  obtain ⟨p,hp,q,hq,hpq,e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f:=fun j => (finProdFinEquiv.symm j).1) (fun _ _ => Finset.mem_univ _)
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨u,l⟩,rfl⟩ := finProdFinEquiv.surjective q
  simp only [Equiv.symm_apply_apply] at e
  subst u
  have he := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
  refine ⟨i,j,l,fun h => hpq (by rw [h]),?_⟩
  funext t
  by_cases h₁ : t = finProdFinEquiv (i,j)
  · simp [exchangeAt,h₁,he]
  by_cases h₂ : t = finProdFinEquiv (i,l)
  · simp [exchangeAt,h₂,he]
  simp [exchangeAt,Equiv.swap_apply_of_ne_of_ne h₁ h₂]

theorem auxiliary_width (f : Vector k r) (w : Letters k r) :
    Width r (HaarPair.second w (woven k r f)) := by
  apply (width_iff _ _).mpr
  intro U b a h
  obtain ⟨i,j,l,hjl,he⟩ := repeat_row b a h
  let y := vec (r*r) (r+r) (HaarPair.second w (woven k r f))
  have hs : slots (exchangeAt i j l) y = -y := by
    funext c
    simp only [slots,y,HaarPair.read_second,Pi.neg_apply]
    exact woven_alternating f w _ _ _ _ hjl
  have e := SlotBlocks.tensor_slots U.val (exchangeAt i j l) y
  rw [hs,map_neg] at e
  have hb := congrFun e b
  rw [slots,he,Pi.neg_apply] at hb
  change tensor (r*r) U.val y b = 0
  linear_combination -hb / 2

end FourierSchur.ExteriorDual

end
end

-- Main Grover Copy
section

/-! # Controlled copying into the temporary address field -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform.MainGrover
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt nat_eq)
open Control (flat)
open NandCompiler (join zeros ket left right join_left join_right separate bits_ext)
open BitCircuit (code width)
open GridFlagAux (branch branch_ket turn pack_turn pack_zero pack_surj)
open scoped Classical
variable {n m a b d k t p q u w N r z : ℕ} {ε δ : ℝ}
variable {f g h l e s j : ℕ → ℕ}

open GridFlagAux (copyOp addr bitXor multiplex_ket)
open NandCompiler (quantum_ket)
open NandCompiler (left_inj right_inj)

def copyBank (ha : 0<a) (w : Fin a ↪ Fin n) : Transfers (a-1) (n+a) where
  src i := right n a (Fin.cast (Nat.sub_add_cancel ha) i)
  dst i := left n a (w (Fin.cast (Nat.sub_add_cancel ha) i))
  apart _ _ := (separate _ _ _ _).symm
  distinct := (left_inj _ _).comp (w.injective.comp (Fin.cast_injective _))

def copy (ha : 0<a) (w : Fin a ↪ Fin n) := sendBits (copyBank ha w)

theorem copy_length (ha : 0<a) (w : Fin a ↪ Fin n) : (copy ha w).length = a :=
  (transferPrefix_length _ _).trans (Nat.sub_add_cancel ha)

theorem copy_run (ha : 0<a) (w : Fin a ↪ Fin n) :
    run (copy ha w) = multiplex (flat n a) (copyOp w) := by
  suffices ∀ v, run (copy ha w) (ket v) = multiplex (flat n a) (copyOp w) (ket v) by
    apply LinearIsometryEquiv.ext
    intro v
    rw [← NandCompiler.expand v]
    simp only [map_sum,map_smul,this]
  intro v
  obtain ⟨t,x,rfl⟩ := pack_surj (flat n a) v
  let z := Function.extend w t (zeros n)
  rw [multiplex_ket _ t x (bitXor z x) (copyOp w) (quantum_ket (bitXor z) x)]
  obtain ⟨y,hy,hval,hf⟩ := sendBits_run (copyBank ha w) (join x t)
  change run (sendBits (copyBank ha w)) (ket (join x t)) = ket (join _ _)
  rw [hy]
  apply congrArg ket
  apply bits_ext
  · intro i
    rw [join_left]
    change y _ = (x i ^^ z i)
    by_cases hi : ∃ j, w j = i
    · obtain ⟨j,rfl⟩ := hi
      have h : y (left n a (w j)) =
          (join x t (left n a (w j)) ^^ join x t (right n a j)) :=
        hval (Fin.cast (Nat.sub_add_cancel ha).symm j)
      simp only [h,join_left,join_right,z,w.injective.extend_apply]
    · have hz : z i = false := Function.extend_apply' t (zeros n) i hi
      rw [hz,Bool.xor_false,hf _ (fun j h => hi ⟨_,left_inj _ _ h⟩),join_left]
  · intro i
    rw [hf _ (fun j => separate _ _ _ i),join_right,join_right]

theorem copy_addr_print (hf : Fast f) (hg : Fast g) (hh : Fast h) (ha : ∀ i, 0<g i) :
    Uniform parameters (fun i => f i+(g i+h i)+g i)
      (fun i => copy (ha i) (addr (f i) (g i) (h i))) := by
  have hw := nplus hf (nplus hg hh)
  have hr := nat_sub.comp (hg.pair (fast_const 1))
  have hi := min_binary TMPair.unpair.snd (hr.comp TMPair.unpair.fst)
  exact uniform_sendBits (B:=fun i => copyBank (ha i) (addr (f i) (g i) (h i)))
    (nplus hw hg) hr
    ⟨nplus (hw.comp TMPair.unpair.fst) hi,nplus (hf.comp TMPair.unpair.fst) hi⟩

end FourierSchur.SmallUniform.MainGrover

end
end

-- Main Grover Place
section

/-! # Polynomially indexed embeddings of active registers -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform.MainGrover
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt nat_eq)
open Control (flat)
open NandCompiler (join zeros ket left right join_left join_right separate bits_ext)
open BitCircuit (code width)
open GridFlagAux (branch branch_ket turn pack_turn pack_zero pack_surj)
open scoped Classical
variable {n m a b d k t p q u w N r z : ℕ} {ε δ : ℝ}
variable {f g h l e s j : ℕ → ℕ}

open Control (place promote nest)
open TMPlaceCore (fast_unsigned)

theorem place_print {U : ∀ i, Circuit (f i)} (hu : Uniform parameters f U)
    (L : ∀ i, Model.Layout (g i) (f i) (h i)) (hg : Fast g)
    (A : ℕ → ℕ → ℕ)
    (ha : ∀ {v j : ℕ → ℕ}, Fast v → Fast j → Fast (fun i => A (v i) (j i)))
    (he : ∀ i k, (L i (.inl k)).val = A i k.val) :
    Uniform parameters g (fun i => place (L i) (U i)) := by
  have hw := hg.apply (u:=Prod.fst) (binary_k U)
  have hw' := fast_unsigned.apply (u:=fun q : ℕ × ℕ => g q.1) hw
  have hf : Fast (fun z : ℕ × ℕ => A z.1 z.2) := by
    have hp := (ha TMPair.unpair.fst TMPair.unpair.snd).comp TMPair.pair
    simpa only [Nat.unpair_pair] using hp
  exact uniform_place hu L id A hf he hw' (binary_k U)

theorem flat_print {U : ∀ i, Circuit (f i)} (hu : Uniform parameters f U) (hf : Fast f)
    (hg : Fast g) :
    Uniform parameters (fun i => f i+g i) (fun i => place (flat (f i) (g i)) (U i)) :=
  place_print hu _ (nplus hf hg) (fun _ i => i) (fun _ hi => hi) (fun _ _ => rfl)

theorem promote_left (E : Model.Layout N n a) (S : Model.Layout a m b) (i : Fin n) :
    promote E S (.inl (left n m i)) = E (.inl i) := by
  simp [promote,left,flat]

theorem promote_right (E : Model.Layout N n a) (S : Model.Layout a m b) (i : Fin m) :
    promote E S (.inl (right n m i)) = E (.inr (S (.inl i))) := by
  simp [promote,right,flat]

theorem promote_passive (E : Model.Layout N n a) (S : Model.Layout a m b) (i : Fin b) :
    promote E S (.inr i) = E (.inr (S (.inr i))) := rfl

theorem nest_active (E : Model.Layout N n a) (S : Model.Layout n m b) (i : Fin m) :
    nest E S (.inl i) = E (.inl (S (.inl i))) := rfl

end FourierSchur.SmallUniform.MainGrover

end
end

-- Exterior Tint Uniform
section

/-! Binary request uniformity for the chosen side and inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint
open Model Model.Generation NandCompiler HaarLoops
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open A2TM EffectiveLibraryBits EffectiveLibraryTime
open Control (placeGate place)
open Hot (rows rows_at bankLayout)
open SmallEraseTM (Stream parameters recordOne fast_recordOne fast_range)
open DigitalPulse.Edge.Series.Tests (printI localI)
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallUniform (binary_k unary_budget)
open EffectiveLibraryInteger (tuple)
open TMPlaceCore (fast_unsigned)
variable {S P W M : ℕ → ℕ}

open Control (flat)
variable {T : ℕ → ℕ} {dual : ℕ → Bool} {v : ℕ → Choice}

theorem raw_fast (hs : Fast S) (hp : Fast P) (hw : Fast W) :
    Fast (fun z => raw (S z) (P z) (W z)) :=
  fmul hs (fadd (fadd hp hw) (fast_const 1))

theorem width_fast (hs : Fast S) (ht : Fast T) (hp : Fast P) (hw : Fast W) :
    Fast (fun z => width (S z) (T z) (P z) (W z)) :=
  fadd (raw_fast hs hp hw) (raw_fast ht hp hw)

theorem data_uniform (hs : Fast S) (ht : Fast T) (hp : Fast P) (hw : Fast W)
    (hd : Fast dual) (hc : Fast (fun z => (v z).1))
    (ha : Fast (fun z => (v z).2.1)) (hu : Fast (fun z => (v z).2.2.val)) :
    Uniform parameters (fun z => width (S z) (T z) (P z) (W z))
      (fun z => data (S z) (T z) (P z) (W z) (dual z) (v z)) := by
  let U := fun z => raw (S z) (P z) (W z)
  let V := fun z => raw (T z) (P z) (W z)
  have hN := width_fast hs ht hp hw
  have hl := SmallEraseTM.uniform_flat (word_uniform (v:=v) hs hp hw (fast_const false) ha hu) V hN
  have hi := fast_id (α:=ℕ × ℕ)
  have hr := Rewire.uniform (M:=fun z => U z + V z) (word_uniform (v:=v) ht hp hw hd ha hu)
    (fun z => GridFlagAux.turn (flat (U z) (V z))) id (binary_k _) _ hN (fun _ => rfl)
    (fun z j => U z + j) (fadd ((raw_fast hs hp hw).comp hi.fst) hi.snd) (fun _ _ => rfl)
  exact PulseSlot.Variable.Physical.Digit.Unified.uniform_choice hN hc hr hl

theorem data_bound (k l p w : ℕ) (dual : Bool) (v : Choice) :
    (data k l p w dual v).length ≤ (k+l)*(p+8) := by
  rw [data_length]
  have h := (times_range (v.1 && dual) v.2.2).2
  apply Nat.mul_le_mul <;> split <;> omega

end FourierSchur.ExteriorTint

end
end

-- Exterior Tint Masked
section

/-! A quarter-turn conditioned on both the active and the set bit.
The spare letter may contain arbitrary data. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint.Masked
open Model Model.Generation Control GridFlagAux HaarLoops
open NandCompiler (ket join)
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open PulseSlot.Variable PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {K : ℕ} {N P W S : ℕ → ℕ} {D E : ℕ → Bool} {V : ℕ → Choice}

def kick (n m : ℕ) : Circuit (n+3) :=
  List.replicate m (turnI (topBit n))

theorem kick_at (m : ℕ) (x : Bits (n+3)) (v : Space (n+3)) :
    run (kick n m) v x = (if x (topBit n) then Complex.I^m else 1)*v x := by
  induction m generalizing v with
  | zero => simp [kick,run]
  | succ m ih =>
    rw [kick,List.replicate_succ,run,LinearIsometryEquiv.trans_apply]
    rw [show List.replicate m _ = kick n m from rfl,ih]
    rw [turnI,DyadicFlag.sign_at]
    split <;> simp [*,pow_succ,mul_assoc]

def paint (n m : ℕ) : Circuit (n+3) :=
  latch n ++ kick n m ++ dagger (latch n)

theorem paint_at (m : ℕ) (x : Bits n) (s o : Bool) (v : Space (n+3)) :
    run (paint n m) v (cell x s o false) =
      (if o && s then Complex.I^m else 1)*v (cell x s o false) := by
  rw [paint,run_append,run_append,run_dagger]
  have he (y : Space (n+3)) : (run (latch n)).symm y (cell x s o false) =
      y (cell x (o && s) o s) := by
    rw [← ExactThree.ket_inner,← (run (latch n)).inner_map_map,
      LinearIsometryEquiv.apply_symm_apply]
    change inner ℂ (run (latch n) (ket (cell x s o false))) y = _
    rw [latch_run]
    exact ExactThree.ket_inner _ _
  rw [he,kick_at,ctop,← he,LinearIsometryEquiv.symm_apply_apply]

def gateAt (p w : ℕ) (d : Bool) (v : Choice) : Circuit (p+w+3) :=
  localGate p w v.2.1 ++ paint (p+w) (times d v.2.2)

def symbol (p w : ℕ) (d : Bool) (v : Choice) : Circuit (BitCircuit.width (CharAt p w)) :=
  relabel (Ma.resize p w).symm (letter p w d v)

theorem symbol_entry (x y : CharAt p w) (d : Bool) (v : Choice) :
    run (symbol p w d v) (ket (code x)) (code y) =
      run (letter p w d v) (ket (Ma.atLetter x)) (Ma.atLetter y) := by
  have h : ket (code x) = transport (Ma.resize p w).symm (ket (Ma.atLetter x)) := by
    rw [transport_ket,Equiv.symm_symm]
    rfl
  erw [symbol,h,run_relabel,transport_apply]

theorem gate_entry (x y : CharAt p w) (d : Bool) (v : Choice) (o u : Bool) :
    run (gateAt p w d v) (ket (mark x o)) (mark y u) =
      if u = o then if o then run (symbol p w d v) (ket (code x)) (code y)
        else ket (code x) (code y) else 0 := by
  obtain ⟨s,i,j,rfl⟩ := represented y
  rw [gateAt,run_append,mark_char,paint_at,← mark_char,local_entry,
    symbol_entry,letter,run_append,flashes_at]
  have he : Ma.atLetter (char s i j) (Fin.last (p+w)) = s := by
    rw [char,set_bit]
    cases s <;> rfl
  rw [he]
  have ht := renamed x (char s i j) v.2.1
  rw [← ht]
  cases u <;> cases o <;> simp only [Bool.false_eq_true,if_true,if_false,
    Bool.true_and,Bool.false_and,Bool.true_eq_false,mul_zero,one_mul]
  rfl

end FourierSchur.ExteriorTint.Masked

end
end

-- Exterior Tint Lanes
section

/-! The noncomputable layout of abstract coded symbols is used only in
the proof. All physical wires use consecutive arithmetic addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint.Masked
open Model Model.Generation Control GridFlagAux HaarLoops
open NandCompiler (ket join)
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open PulseSlot.Variable PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {K : ℕ} {N P W S : ℕ → ℕ} {D E : ℕ → Bool} {V : ℕ → Choice}

def stripGates (K p w : ℕ) (d : Bool) (v : Choice) :=
  bank (fun _ : Fin K => gateAt p w d v)

theorem strip_entry (x y : Initial p w K) (d : Bool) (v : Choice)
    {C : Circuit (BitCircuit.width (Initial p w K))}
    (hc : gated K (2*(2^p*2^w)) (symbol p w d v) C) :
    run (stripGates K p w d v) (ket (strip x)) (strip y) =
      run C (ket (code x)) (code y) := by
  erw [← OriginalAlphabet.product_ket (OriginalAlphabet.Hot.rows K (p+w+3)) (strip x),
    stripGates,run_bank,state_at,PulseSlot.Variable.gate_entry hc x.1 y.1 x.2 y.2]
  simp only [read_strip,ExteriorTint.Masked.gate_entry]
  by_cases h : y.1 = x.1
  · simp [h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [if_neg h]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [if_neg hi]

def half (K p w : ℕ) (d : Bool) (v : Choice) (e : Bool) : Circuit (K*(p+w+3)) :=
  if e then stripGates K p w d v else []

def target (p w : ℕ) (d : Bool) (v : Choice) (e : Bool) :
    Circuit (BitCircuit.width (CharAt p w)) :=
  if e then symbol p w d v else []

def Corresponds (K p w : ℕ) (d : Bool) (v : Choice) (e : Bool)
    (C : Circuit (BitCircuit.width (Initial p w K))) : Prop :=
  gated K (2*(2^p*2^w)) (target p w d v e) C ∧
    ∀ x y : Initial p w K, run (half K p w d v e) (ket (strip x)) (strip y) =
      run C (ket (code x)) (code y)

theorem reference (K p w : ℕ) (d : Bool) (v : Choice) (e : Bool) :
    ∃ C, Corresponds K p w d v e C := by
  obtain ⟨C,hC,hc⟩ := PulseSlot.Variable.gate K (2*(2^p*2^w)) (target p w d v e)
  refine ⟨C,hc,?_⟩
  intro x y
  cases e
  · have he : C = [] := List.length_eq_zero_iff.mp (by simpa [target] using hC)
    subst C
    simp [half,run,ket,strip_inj.eq_iff,Encoding.inj.eq_iff]
  exact strip_entry x y d v hc

def lanes (K p w : ℕ) (d : Bool) (v : Choice) :=
  both (half K p w false v (!v.1)) (half K p w d v v.1)

def tint (K p w : ℕ) (d : Bool) (v : Choice) : Circuit (total K p w) :=
  relabel (wire K (p+w+2)) (lanes K p w d v)

theorem tint_entry (d : Bool) (v : Choice) (x y : Pair p w K)
    {C D : Circuit (BitCircuit.width (Initial p w K))}
    (hc : Corresponds K p w false v (!v.1) C) (hd : Corresponds K p w d v v.1 D) :
    run (tint K p w d v) (ket (ready x)) (ready y) =
      run (both C D) (ket (code x)) (code y) := by
  let e := wire K (p+w+2)
  have h : ket (ready x) = transport e (ket (together x)) := by
    erw [transport_ket,← organized]
    congr 1
    funext i
    exact congrArg (ready x) (e.apply_symm_apply i).symm
  erw [tint,h,run_relabel,transport_apply,organized]
  rw [both_entry,← hc.2 x.1 y.1,← hd.2 x.2 y.2]
  exact PulseGrid.pair_coeff _ _ _ _ _ _

end FourierSchur.ExteriorTint.Masked

end
end

-- Exterior Tint Enter
section

/-! One and the same printed circuit for every choice of active
letters and every value of the spare symbols. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint.Masked
open Model Model.Generation Control GridFlagAux HaarLoops
open NandCompiler (ket join)
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open PulseSlot.Variable PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {K : ℕ} {N P W S : ℕ → ℕ} {D E : ℕ → Bool} {V : ℕ → Choice}
open HaarTail (PairWords routeBasis)
open PulseGrid (backBasis)
open PulseSlot.Variable.Physical.Masked.Link (entered flip scratch)

theorem tint_whole (d : Bool) (v : Choice)
    {C D : Circuit (BitCircuit.width (Initial p w K))}
    (hc : Corresponds K p w false v (!v.1) C) (hd : Corresponds K p w d v v.1 D)
    (x : Space (BitCircuit.width (Pair p w K))) :
    run (tint K p w d v) (loaded K p w x) = loaded K p w (run (both C D) x) := by
  apply full_action (loaded K p w) (both C D) (tint K p w d v) _ x
  intro u y
  obtain ⟨b,rfl⟩ := pair_full p w K u
  obtain ⟨z,rfl⟩ := pair_full p w K y
  erw [loaded_ket,loaded_ket,ket,ket,ket,ket,EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left]
  simp only [map_one,one_mul]
  exact tint_entry d v b z hc hd

theorem tint_action (d : Bool) (v : Choice) (c : Frame p w K k) (f : Frame p w K l)
    (x : States k l (2^p) (2^w)) :
    run (tint K p w d v) (loaded K p w (registerPair c f x)) =
    loaded K p w (registerPair c f (routeBasis k l (ExteriorTint.basis p w d v) x)) := by
  have hl : Letter (p:=p) (w:=w) (target p w false v (!v.1)) (ExteriorTint.left p w v) := by
    intro i j
    unfold target ExteriorTint.left
    cases h : v.1
    · exact (symbol_entry i j false v).trans (letter_entry false v i j)
    exact PulseGrid.idle_entry i j
  have hr : Letter (p:=p) (w:=w) (target p w d v v.1) (ExteriorTint.right p w d v) := by
    intro i j
    unfold target ExteriorTint.right
    cases h : v.1
    · exact PulseGrid.idle_entry i j
    exact (symbol_entry i j d v).trans (letter_entry d v i j)
  obtain ⟨C,hc⟩ := reference K p w false v (!v.1)
  obtain ⟨D,hd⟩ := reference K p w d v v.1
  exact (tint_whole d v hc hd _).trans
    (congrArg (loaded K p w) (change_pair c f hl hr hc.1 hd.1 x))

def enter (K p w : ℕ) (d : Bool) (v : Choice) : Circuit (total K p w) :=
  List.append (tint K p w d v) (place (flat (Link.data K p w) (scratch K)) (flip K p w))

theorem enter_action (d : Bool) (v : Choice) (c : Frame p w K k) (f : Frame p w K l)
    (x : States k l (2^p) (2^w)) :
    run (enter K p w d v) (loaded K p w (registerPair c f x)) =
    entered c f (routeBasis k l (ExteriorTint.basis p w d v) x) := by
  erw [enter,run_append,tint_action,Link.entrance]

theorem leave_action (d : Bool) (v : Choice) (c : Frame p w K k) (f : Frame p w K l)
    (x : States k l (2^p) (2^w)) :
    run (dagger (enter K p w d v)) (entered c f x) =
    loaded K p w (registerPair c f (backBasis k l (ExteriorTint.basis p w d v) x)) := by
  have h := enter_action d v c f (backBasis k l (ExteriorTint.basis p w d v) x)
  rw [PulseGrid.route_back] at h
  rw [← h,run_dagger]
  exact LinearIsometryEquiv.symm_apply_apply _ _

end FourierSchur.ExteriorTint.Masked

end
end

-- Exterior Tint Price
section

/-! Exact physical length of the forward and inverse words. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint.Masked
open Model Model.Generation Control GridFlagAux HaarLoops
open NandCompiler (ket join)
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open PulseSlot.Variable PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {K : ℕ} {N P W S : ℕ → ℕ} {D E : ℕ → Bool} {V : ℕ → Choice}

theorem gateAt_length (p w : ℕ) (d : Bool) (v : Choice) :
    (gateAt p w d v).length = Physical.Masked.cost p v.2.1 + 14 + times d v.2.2 := by
  have hl : (latch (p+w)).length = 7 := rfl
  rw [gateAt,paint,kick,List.length_append,List.length_append,List.length_append,Physical.Masked.count,
    List.length_replicate,dagger_cost,hl]
  omega

theorem strip_length (K p w : ℕ) (d : Bool) (v : Choice) :
    (stripGates K p w d v).length = K*(Physical.Masked.cost p v.2.1 + 14 + times d v.2.2) := by
  have he := gateAt_length p w d v
  have h := length_bank (fun _ : Fin K => gateAt p w d v) (fun _ => ⟨he.ge,he.le⟩)
  exact le_antisymm h.2 h.1

theorem tint_length (K p w : ℕ) (d : Bool) (v : Choice) :
    (tint K p w d v).length = K*(Physical.Masked.cost p v.2.1 + 14 + times (v.1 && d) v.2.2) := by
  erw [tint,relabel_length,lanes,PulseSlot.Variable.both,List.length_append,place_length,place_length]
  cases h : v.1 <;> simp [half,h,strip_length]

theorem enter_length (K p w : ℕ) (d : Bool) (v : Choice) :
    (enter K p w d v).length = K*(Physical.Masked.cost p v.2.1 + 14 + times (v.1 && d) v.2.2) + (K+K)*3 := by
  erw [enter,List.length_append,tint_length,place_length,Link.flip_price]

theorem enter_bound (K p w : ℕ) (d : Bool) (v : Choice) :
    (enter K p w d v).length ≤ K*(p+41) := by
  rw [enter_length]
  have h := (times_range (v.1 && d) v.2.2).2
  have hc : Physical.Masked.cost p v.2.1 ≤ p + 14 := by unfold Physical.Masked.cost; split <;> omega
  have h' := Nat.mul_le_mul_left K (show Physical.Masked.cost p v.2.1 + 14 + times (v.1 && d) v.2.2 ≤ p+35 by omega)
  rw [Nat.mul_add K p 35] at h'
  rw [Nat.mul_add K p 41]
  omega

end FourierSchur.ExteriorTint.Masked

end
end

-- Exterior Tint Gate Print
section

/-! Every latch, masked Walsh operation and phase is printed by a
single request machine. The number of quarter-turns is binary. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint.Masked
open Model Model.Generation Control GridFlagAux HaarLoops
open NandCompiler (ket join)
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open PulseSlot.Variable PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {K : ℕ} {N P W S : ℕ → ℕ} {D E : ℕ → Bool} {V : ℕ → Choice}
open DigitalPulse.Edge.Series.Tests (uniformI)

theorem kick_uniform (hn : Fast N) (hs : Fast S) (b : ℕ) (hb : ∀ z, S z ≤ b) :
    Uniform parameters (fun z => N z + 3) (fun z => kick (N z) (S z)) := by
  have hw := fadd hn (fast_const 3)
  have hi := uniformI (i:=fun z => topBit (N z)) hw hn
  induction b generalizing S with
  | zero =>
    have ht := guard_uniform (fast_const false) hw hi
    convert ht using 1
    funext z
    have hz : S z = 0 := Nat.eq_zero_of_le_zero (hb z)
    simp [kick,hz,PulseAddress.guard]
  | succ b ih =>
    have ht := guard_uniform (EffectiveLibraryBinary.nat_lt.comp ((fast_const 0).pair hs)) hw hi
    have hr := ih (S:=fun z => S z - 1)
      (EffectiveLibraryBinary.nat_sub.comp (hs.pair (fast_const 1))) (fun z => by
        have := hb z
        omega)
    convert TMAdjoint.uniform_append ht hr using 1
    funext z
    cases h : S z <;> simp [kick,PulseAddress.guard,h,List.replicate_succ]

theorem gateAt_uniform (hp : Fast P) (hw : Fast W) (hd : Fast D)
    (ha : Fast (fun z => (V z).2.1)) (hu : Fast (fun z => (V z).2.2.val)) :
    Uniform parameters (fun z => P z + W z + 3)
      (fun z => gateAt (P z) (W z) (D z) (V z)) := by
  have hh := fadd hp hw
  have hl := latch_uniform hh
  have ht : Fast (fun z => times (D z) (V z).2.2) :=
    hd.branch (EffectiveLibraryBinary.nat_sub.comp ((fast_const 4).pair hu)) (fadd (fast_const 4) hu)
  have hk := kick_uniform hh ht 7 (fun _ => (times_range _ _).2)
  exact TMAdjoint.uniform_append (local_uniform hp hw ha)
    (TMAdjoint.uniform_append (TMAdjoint.uniform_append hl hk) (TMAdjoint.uniform_dagger hl))

theorem half_uniform (hn : ∀ z, 0 < N z) (hN : Fast N) (hp : Fast P) (hw : Fast W)
    (hd : Fast D) (ha : Fast (fun z => (V z).2.1)) (hu : Fast (fun z => (V z).2.2.val))
    (he : Fast E) :
    Uniform parameters (fun z => N z*(P z+W z+3))
      (fun z => half (N z) (P z) (W z) (D z) (V z) (E z)) := by
  have ht := fadd (fadd hp hw) (fast_const 3)
  suffices hi : Uniform parameters (fun z => N z*(P z+W z+3))
      (fun z => stripGates (N z) (P z) (W z) (D z) (V z)) from
    guard_uniform he (fmul hN ht) hi
  apply PulseAddress.Bank.uniform
    (D:=fun z _ => gateAt (P z) (W z) (D z) (V z)) hn hN ht
  · exact SmallUniform.uniform_reindex (gateAt_uniform (V:=V) hp hw hd ha hu) TMPair.unpair.fst
  intro i _
  rw [gateAt_length]
  omega

end FourierSchur.ExteriorTint.Masked

end
end

-- Exterior Tint Enter Uniform
section

/-! Definition 2.1 printers of both orientations of the physical
basis and the subsequent masked address change. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint.Masked
open Model Model.Generation Control GridFlagAux HaarLoops
open NandCompiler (ket join)
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open PulseSlot.Variable PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {K : ℕ} {N P W S : ℕ → ℕ} {D E : ℕ → Bool} {V : ℕ → Choice}

theorem tint_uniform (hn : ∀ z, 0 < N z) (hN : Fast N) (hp : Fast P) (hw : Fast W)
    (hd : Fast D) (hc : Fast (fun z => (V z).1))
    (ha : Fast (fun z => (V z).2.1)) (hu : Fast (fun z => (V z).2.2.val)) :
    Uniform parameters (fun z => total (N z) (P z) (W z))
      (fun z => tint (N z) (P z) (W z) (D z) (V z)) := by
  have hl := half_uniform (V:=V) hn hN hp hw (fast_const false) ha hu hc.not
  have hr := half_uniform (V:=V) hn hN hp hw hd ha hu hc
  have hb := uniform_both (fmul hN (fadd (fadd hp hw) (fast_const 3))) hl hr
  exact wire_uniform (V:=fun z => lanes (N z) (P z) (W z) (D z) (V z)) hN
    (fadd (fadd hp hw) (fast_const 2)) hb

theorem enter_uniform (hn : ∀ z, 0 < N z) (hN : Fast N) (hp : Fast P) (hw : Fast W)
    (hd : Fast D) (hc : Fast (fun z => (V z).1))
    (ha : Fast (fun z => (V z).2.1)) (hu : Fast (fun z => (V z).2.2.val)) :
    Uniform parameters (fun z => total (N z) (P z) (W z))
      (fun z => enter (N z) (P z) (W z) (D z) (V z)) := by
  have hf := Link.lifted_fast (fmul (fadd hN hN) (fadd (fadd hp hw) (fast_const 2)))
    (fmul (fadd hN hN) (fast_const 1)) (Link.flip_fast hn hN hp hw)
  exact TMAdjoint.uniform_append (tint_uniform (V:=V) hn hN hp hw hd hc ha hu) hf

theorem leave_uniform (hn : ∀ z, 0 < N z) (hN : Fast N) (hp : Fast P) (hw : Fast W)
    (hd : Fast D) (hc : Fast (fun z => (V z).1))
    (ha : Fast (fun z => (V z).2.1)) (hu : Fast (fun z => (V z).2.2.val)) :
    Uniform parameters (fun z => total (N z) (P z) (W z))
      (fun z => dagger (enter (N z) (P z) (W z) (D z) (V z))) :=
  TMAdjoint.uniform_dagger (enter_uniform (V:=V) hn hN hp hw hd hc ha hu)

end FourierSchur.ExteriorTint.Masked

end
end

-- Exterior Tint Banks
section

/-! Exterior arrays in bank, group, copy and site order. The
within-group letter is exactly the binary digit input used by the
local exchange. Its set bit follows the offset bits. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint.Masked
open Model Model.Generation Control GridFlagAux HaarLoops
open NandCompiler (ket join)
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open PulseSlot.Variable PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {K : ℕ} {N P W S : ℕ → ℕ} {D E : ℕ → Bool} {V : ℕ → Choice}
open ShuffleLift (slot slot_ket slot_run slot_block)
open ExteriorHaar (Register route unroute route_at unroute_at rawGroups concrete_phase)
open SmallUniform (digitInput)
open HaarTail (routeBasis)
open PulseSlot.Variable.Physical.Masked.Link (entered)
open ExteriorFlow (phase install)
open scoped InnerProductSpace
variable {a b m u : ℕ}

abbrev extent (w : ℕ) := (2^w*2^w)*(w+1)
abbrev tray (g w : ℕ) := g * extent w
abbrev extra (g w : ℕ) := tray g w + tray g w

def groupWord (x : Register g r) (q : Bool) (γ : Fin g) :
    Tableaux.Word (r*r) (r+r) := fun a =>
  let b := (finProdFinEquiv (m:=r) (n:=r)).symm a
  finSumFinEquiv (x.2 (((q,γ),b.1),b.2))

theorem group_at (x : Register g r) (q : Bool) (γ : Fin g) (i j : Fin r) :
    groupWord x q γ (finProdFinEquiv (i,j)) = finSumFinEquiv (x.2 (((q,γ),i),j)) := by
  simp only [groupWord,Equiv.symm_apply_apply]

theorem group_width (w : ℕ) :
    BitCircuit.width (LabelConversion.Packed (2^w*2^w) (Fin (2^w+2^w))) = extent w := by
  change 2^w*2^w*Nat.clog 2 (2^w+2^w) = _
  rw [← two_mul,← pow_succ',Nat.clog_pow _ _ (by decide)]

def address (w : ℕ) := finCongr (group_width w)

def localBits (x : Register g (2^w)) (q : Bool) (γ : Fin g) : Bits (extent w) :=
  code (digitInput (groupWord x q γ)) ∘ (address w).symm

def trayBits (x : Register g (2^w)) (q : Bool) : Bits (tray g w) :=
  (read (Hot.rows g (extent w))).symm (localBits x q)

theorem tray_read (x : Register g (2^w)) (q : Bool) (γ : Fin g) :
    read (Hot.rows g (extent w)) (trayBits x q) γ = localBits x q γ := by
  rw [trayBits,Equiv.apply_symm_apply]

def bothBanks (x : Register g (2^w)) : Bits (extra g w) :=
  join (trayBits x false) (trayBits x true)

theorem bothBanks_inj : Function.Injective (@bothBanks g w) := by
  intro x y h
  have hs (q : Bool) : trayBits x q = trayBits y q := by
    cases q
    · funext j
      have e := congrFun h (NandCompiler.left (tray g w) (tray g w) j)
      simpa only [bothBanks,NandCompiler.join_left] using e
    · funext j
      have e := congrFun h (NandCompiler.right (tray g w) (tray g w) j)
      simpa only [bothBanks,NandCompiler.join_right] using e
  refine Prod.ext (Subsingleton.elim _ _) ?_
  funext ⟨⟨⟨q,γ⟩,i⟩,j⟩
  have he : localBits x q γ = localBits y q γ := by rw [← tray_read,← tray_read,hs]
  have hc : digitInput (groupWord x q γ) = digitInput (groupWord y q γ) :=
    Encoding.inj ((address w).symm.surjective.injective_comp_right he)
  have ha : groupWord x q γ = groupWord y q γ := congrArg (fun z => z.1) hc
  have hb := congrFun ha (finProdFinEquiv (i,j))
  rw [group_at,group_at] at hb
  exact finSumFinEquiv.injective hb

end FourierSchur.ExteriorTint.Masked

end
end

-- Exterior Tint Shell
section

/-! Physical vector of a coherent data and two-bank state. The encoding
is isometric even when the banks are entangled with both data words. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint.Masked
open Model Model.Generation Control GridFlagAux HaarLoops
open NandCompiler (ket join)
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open PulseSlot.Variable PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {K : ℕ} {N P W S : ℕ → ℕ} {D E : ℕ → Bool} {V : ℕ → Choice}
open ShuffleLift (slot slot_ket slot_run slot_block)
open ExteriorHaar (Register route unroute route_at unroute_at rawGroups concrete_phase)
open SmallUniform (digitInput)
open HaarTail (routeBasis)
open PulseSlot.Variable.Physical.Masked.Link (entered)
open ExteriorFlow (phase install)
open scoped InnerProductSpace
variable {a b m u : ℕ}

theorem branch_norm {I : Type} [Fintype I] (e : Layout n b a) {r : I → Bits a}
    (hr : Function.Injective r) (x : I → Space b) :
    ‖∑ i, slot e (r i) (x i)‖^2 = ∑ i, ‖x i‖^2 := by
  have h (i j : I) (hj : j ≠ i) : ⟪slot e (r i) (x i),slot e (r j) (x j)⟫_ℂ = 0 := by
    rw [← (Model.split e).inner_map_map,PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro t _
    rw [slot_block,slot_block]
    by_cases ht : t = r j
    · rw [if_neg (fun he => hj (hr (ht.symm.trans he))),inner_zero_left]
    rw [if_neg ht,inner_zero_right]
  have hh : ⟪∑ i, slot e (r i) (x i),∑ i, slot e (r i) (x i)⟫_ℂ =
      ∑ i, ⟪x i,x i⟫_ℂ := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum,Finset.sum_eq_single i,LinearIsometry.inner_map_map]
    · exact fun j _ hj => h i j hj
    simp
  simp only [inner_self_eq_norm_sq_to_K] at hh
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_pow,Complex.ofReal_sum]
  exact hh

abbrev room (K p w : ℕ) := (Link.data K p w + Link.scratch K) + extra (2^p) w

def shell (c : Frame p w K k) (f : Frame p w K l) (x : ExteriorHaar.W k l (2^p) (2^w)) :
    Space (room K p w) :=
  ∑ z, slot (flat (Link.data K p w + Link.scratch K) (extra (2^p) w)) (bothBanks z)
    (loaded K p w (registerPair c f (x z)))

def staged (c : Frame p w K k) (f : Frame p w K l) (x : ExteriorHaar.W k l (2^p) (2^w)) :
    Space (room K p w) :=
  ∑ z, slot (flat (Link.data K p w + Link.scratch K) (extra (2^p) w)) (bothBanks z)
    (entered c f (x z))

theorem register_norm (c : Frame p w K k) (f : Frame p w K l) (x : States k l (2^p) (2^w)) :
    ‖registerPair c f x‖ = ‖x‖ :=
  ShuffleLift.norm_basis (fun i => code (paired c f i))
    (fun _ _ h => paired_inj c f (Encoding.inj h)) _

theorem shell_norm (c : Frame p w K k) (f : Frame p w K l) (x : ExteriorHaar.W k l (2^p) (2^w)) :
    ‖shell c f x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  erw [shell,branch_norm _ bothBanks_inj,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun z _ => by
    erw [LinearIsometry.norm_map,register_norm]

theorem shell_sub (c : Frame p w K k) (f : Frame p w K l)
    (x y : ExteriorHaar.W k l (2^p) (2^w)) :
    shell c f (x-y) = shell c f x - shell c f y := by
  simp only [shell,registerPair,PiLp.sub_apply,Submodule.coe_sub,sub_smul,
    Finset.sum_sub_distrib,map_sub]

end FourierSchur.ExteriorTint.Masked

end
end

-- Exterior Tint Site
section

/-! Isolate a single bank and group. Every other auxiliary letter is
retained independently of the projected local word. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops HaarTrace Collective
open Tableaux (Word)
open ExteriorPulse (Row Slot)
open ExteriorHaar (W Register localData localField standardData standardHamilton)
open ExteriorTint.Masked (groupWord group_at)
open OriginalAlphabet (fullEntries fullHamiltonian)
open Finset (sum_congr sum_comm)
open WordCasimir (vec E)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {k l r g n m d : ℕ}

abbrev Field (r : ℕ) := Word (r*r) (r+r)

def setWord (x : Register g r) (q : Bool) (a : Fin g) (b : Field r) : Register g r :=
  (x.1,fun s => if s.1.1 = (q,a) then finSumFinEquiv.symm (b (finProdFinEquiv (s.1.2,s.2)))
    else x.2 s)

theorem setWord_self (x : Register g r) (q : Bool) (a : Fin g) :
    setWord x q a (groupWord x q a) = x := by
  refine Prod.ext rfl ?_
  funext ⟨⟨h,i⟩,j⟩
  by_cases he : h = (q,a)
  · subst h
    simp only [setWord,if_true,group_at,Equiv.symm_apply_apply]
  simp only [setWord,he,if_false]

theorem setWord_get (x : Register g r) (q : Bool) (a : Fin g) (b : Field r) (i j : Fin r) :
    (setWord x q a b).2 (((q,a),i),j) =
      finSumFinEquiv.symm (b (finProdFinEquiv (i,j))) := if_pos rfl

theorem setWord_replace (x : Register g r) (q : Bool) (a : Fin g) (b : Field r)
    (i j : Fin r) (u : Row r) :
    setWord x q a (Function.update b (finProdFinEquiv (i,j)) (finSumFinEquiv u)) =
      ((setWord x q a b).1, Function.update (setWord x q a b).2 (((q,a),i),j) u) := by
  refine Prod.ext rfl ?_
  funext ⟨⟨h,t⟩,s⟩
  dsimp only
  by_cases he : h = (q,a)
  · subst h
    by_cases hts : (t,s) = (i,j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hts
      rw [Function.update_self,setWord_get,Function.update_self,Equiv.symm_apply_apply]
    have hh : (((q,a),t),s) ≠ (((q,a),i),j) :=
      fun e => hts (congrArg (fun x => (x.1.2,x.2)) e)
    rw [Function.update_of_ne hh,setWord_get,Function.update_of_ne
      (finProdFinEquiv.injective.ne hts),setWord_get]
  have hh : ((h,t),s) ≠ (((q,a),i),j) := fun e => he (congrArg (fun x => x.1.1) e)
  rw [Function.update_of_ne hh]
  simp only [setWord,he,if_false]

open ExteriorHaar (fibersAux fibersAux_apply pair_apply)

theorem site_amplitude (s : Slot (Bool × Fin g) r) (i j : Row r)
    (v : W k l g r) (x : Register g r) :
    fibersAux (States k l g r) (ExteriorPulse.site Unit s i j) v x =
    if i = x.2 s then v (x.1,Function.update x.2 s j) else 0 := by
  rw [fibersAux_apply,pair_apply]
  have h (z : Register g r) :
      Fock.act (ExteriorPulse.site Unit s i j) (Fock.basis z) x =
      star (Fock.act (ExteriorPulse.site Unit s j i) (Fock.basis x) z) := by
    rw [← Fock.act_star,ExteriorPulse.site_star]
  obtain ⟨x,y⟩ := x
  simp only [h,ExteriorPulse.site_basis]
  split <;> simp [Fock.basis,Finsupp.single_apply,ite_smul]

theorem field_amplitude (q : Bool) (a : Fin g) (x : Register g r)
    (i j : Row r) (v : W k l g r) (b : Field r) :
    localField k l r q a i j v (setWord x q a b) =
      ∑ s, if b s = finSumFinEquiv i then
        v (setWord x q a (Function.update b s (finSumFinEquiv j))) else 0 := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m:=r) (n:=r)),Fintype.sum_prod_type]
  simp only [localField,ExteriorHaar.sectorUnits,ExteriorPulse.unit,map_sum,
    LinearMap.sum_apply,WithLp.ofLp_sum,Finset.sum_apply,site_amplitude,
    setWord_get,setWord_replace,Equiv.eq_symm_apply,eq_comm]

open ExteriorHaar (lettersByGroup)
open PulseCompact (view view_unit OutsideOnly)
open SiteWidth (Outside)
open DigitalPulse (unitMatrix)

def letters (r : ℕ) (a : Fin g) : Fin (r+r) ↪ Fin (2*(g*r)) where
  toFun u := HaarLoops.letterIndex (lettersByGroup g r (a,finSumFinEquiv.symm u))
  inj' := by
    intro i j h
    exact finSumFinEquiv.symm.injective (Prod.mk.inj ((lettersByGroup g r).injective
      ((HaarExpand.alphabet g r).injective h))).2

theorem letters_apply (a : Fin g) (i : Row r) :
    letters r a (finSumFinEquiv i) = letterIndex (lettersByGroup g r (a,i)) := by
  exact congrArg (fun u : Row r => letterIndex (lettersByGroup g r (a,u)))
    (finSumFinEquiv.symm_apply_apply i)

theorem in_group (a : Fin g) (i : Fin (2*(g*r))) :
    i ∈ Set.range (letters r a) ↔ ((HaarExpand.alphabet g r).symm i).2.1 = a := by
  constructor
  · rintro ⟨j,rfl⟩
    change ((HaarExpand.alphabet g r).symm ((HaarExpand.alphabet g r)
      (lettersByGroup g r (a,finSumFinEquiv.symm j)))).2.1 = a
    rw [Equiv.symm_apply_apply]
    exact ExteriorHaar.group_letter _ _
  intro h
  obtain ⟨y,rfl⟩ := (HaarExpand.alphabet g r).surjective i
  obtain ⟨⟨b,u⟩,rfl⟩ := (lettersByGroup g r).surjective y
  rw [Equiv.symm_apply_apply] at h
  have e := (ExteriorHaar.group_letter b u).symm.trans h
  subst b
  exact ⟨finSumFinEquiv u,letters_apply _ _⟩

abbrev Data (k l g r m : ℕ) :=
  States k l g r →ₗ[ℂ] (Word m (r+r) → ℂ)

def takeL (a : Fin g) (s : Finset (Fin k)) (x : Outside s (2*(g*r)))
    (y : Word l (2*(g*r))) : Data k l g r s.card :=
  (view (letters r a) s x).comp ((HaarPair.first y).comp
    (HaarPair.space k l (2*(g*r)) (g*r)).subtype)

def takeR (a : Fin g) (s : Finset (Fin l)) (x : Outside s (2*(g*r)))
    (y : Word k (2*(g*r))) : Data k l g r s.card :=
  (view (letters r a) s x).comp ((HaarPair.second y).comp
    (HaarPair.space k l (2*(g*r)) (g*r)).subtype)

def Clause (a : Fin g) (w : Bool) (T : Data k l g r m) : Prop :=
  ∀ (i j : Row r) (v : States k l g r),
  T (HaarPulse.collective k l g r false w (letterIndex (lettersByGroup g r (a,i)))
    (letterIndex (lettersByGroup g r (a,j))) v) =
    unitMatrix m (finSumFinEquiv i) (finSumFinEquiv j) *ᵥ T v

theorem clauseL (a : Fin g) (s : Finset (Fin k)) (x : Outside s (2*(g*r)))
    (hx : OutsideOnly (letters r a) s x) (y : Word l (2*(g*r))) :
    Clause a false (takeL a s x y) := by
  intro i j v
  rw [← letters_apply,← letters_apply]
  change view (letters r a) s x (HaarPair.first y
    (HaarPair.left (letters r a _) (letters r a _) v.val)) = _
  rw [HaarPair.first_left]
  exact view_unit _ _ _ hx _ _ _

theorem clauseR (a : Fin g) (s : Finset (Fin l)) (x : Outside s (2*(g*r)))
    (hx : OutsideOnly (letters r a) s x) (y : Word k (2*(g*r))) :
    Clause a true (takeR a s x y) := by
  intro i j v
  rw [← letters_apply,← letters_apply]
  change view (letters r a) s x (HaarPair.second y
    (HaarPair.right (letters r a _) (letters r a _) v.val)) = _
  rw [HaarPair.second_right]
  exact view_unit _ _ _ hx _ _ _

end FourierSchur.ExteriorTint.Local

end
end
