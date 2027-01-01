import FourierSchur.ExteriorPowers.ExteriorCompressOrder
import FourierSchur.PulseCircuits.WireSides
import FourierSchur.PulseCircuits.MaskWidth
import FourierSchur.PulseGeneration.MatrixOutside

-- Exterior Dual Row
section

/-! Reverse-ordered exterior creators act on test functions. The row
identity below is valid also on repeated words and arbitrary spectators. -/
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

noncomputable def actRow : {m : ℕ} → (Fin m → Fin d) → Test d → Test d
  | 0, _, f => f
  | m+1, a, f => actRow (fun i : Fin m => a i.succ) (create (a 0) f)

theorem act_succ (a : Fin (m+1) → Fin d) (f : Test d) :
    actRow a f = actRow (fun i : Fin m => a i.succ) (create (a 0) f) := by rw [actRow]

theorem act_add (a : Fin m → Fin d) (f g : Test d) :
    actRow a (f+g) = actRow a f + actRow a g := by
  induction m generalizing f g with
  | zero => simp [actRow]
  | succ m ih => rw [act_succ,create_add,ih,← act_succ,← act_succ]

theorem act_zero (a : Fin m → Fin d) : actRow a 0 = 0 := by
  exact (add_left_cancel (show actRow a 0 + actRow a 0 = actRow a 0 + 0 by rw [← act_add,add_zero,add_zero]))

theorem act_neg (a : Fin m → Fin d) (f : Test d) : actRow a (-f) = -actRow a f := by
  apply eq_neg_of_add_eq_zero_left
  rw [← act_add,neg_add_cancel,act_zero]

theorem act_update_zero (a : Fin (m+1) → Fin d) (u : Fin d) (f : Test d) :
    actRow (Function.update a 0 u) f =
      actRow (fun i : Fin m => a i.succ) (create u f) := by
  rw [act_succ]
  simp

theorem act_update_succ (a : Fin (m+1) → Fin d) (u : Fin d) (f : Test d) (j : Fin m) :
    actRow (Function.update a j.succ u) f =
      actRow (Function.update (fun i : Fin m => a i.succ) j u) (create (a 0) f) := by
  rw [act_succ,Function.update_of_ne (Fin.succ_ne_zero _).symm]
  congr 1
  funext i
  by_cases h : i = j
  · simp [h]
  · simp [Function.update_of_ne,h]

theorem act_intertwining (a : Fin m → Fin d) (u v : Fin d) (f : Test d) :
    actRow a (unitOp u v f) = unitOp u v (actRow a f) +
      ∑ j : Fin m, if a j = v then actRow (Function.update a j u) f else 0 := by
  induction m generalizing f with
  | zero => simp [actRow]
  | succ m ih =>
    rw [act_succ,commute_create,act_add,ih,Fin.sum_univ_succ,act_update_zero,act_succ a f]
    simp_rw [act_update_succ]
    split <;> simp [act_zero,add_comm,add_left_comm]

theorem act_empty (a : Fin m → Fin d) (u v : Fin d) (f : Test d) :
    actRow a (unitOp u v f) ∅ =
      ∑ j : Fin m, if a j = v then actRow (Function.update a j u) f ∅ else 0 := by
  rw [act_intertwining,Pi.add_apply,Finset.sum_apply]
  simp [unitOp,remove,ite_apply]

end FourierSchur.ExteriorDual

end
end

-- Exterior Mask
section

/-! Active prefix masks and the physical word ordering for the swap calls of Appendix I. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux Model QueryPhysical
open scoped Classical
variable {p k l K b : ℕ}

def extend (K : ℕ) (hb : 0 < b) (w : Word k b) : Word K b :=
  fun i => if hi : i.val < k then w ⟨i.val,hi⟩ else ⟨0,hb⟩

def mask (K k : ℕ) : Bits K := fun i => decide (i.val < k)

def ctrl (K k l : ℕ) (q : ElementaryFixed.W p) : Controls p K :=
  (q,false,mask K k,mask K l)

def double (K : ℕ) (hb : 0 < b) (w : Word k b) (z : Word l b) : Word (K+K) b :=
  Fin.append (extend K hb w) (extend K hb z)

end FourierSchur.ExteriorMask

end
end

-- Exterior Dual Adjoint
section

/-! Adjoints of exterior creation and deletion, including the spectator copies.
A toggle is a bijection on the full bitmap basis, even outside middle degree. -/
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

open Transfer (signAt copyUnit)
open scoped ComplexConjugate

def toggle (t : Fin r) (u : Modes r) (x : Group r) : Group r :=
  Function.update x t (if u ∈ x t then (x t).erase u else insert u (x t))

theorem toggle_twice (t : Fin r) (u : Modes r) : Function.Involutive (toggle t u) := by
  intro x
  by_cases h : u ∈ x t
  · simp [toggle,h,Finset.insert_erase h]
  · simp [toggle,h,Finset.erase_insert h]

def createAt (t : Fin r) (u : Modes r) (f : Group r → ℂ) (x : Group r) : ℂ :=
  if u ∈ x t then 0 else signAt u (x t) * f (toggle t u x)

def removeAt (t : Fin r) (u : Modes r) (f : Group r → ℂ) (x : Group r) : ℂ :=
  if u ∈ x t then signAt u (x t) * f (toggle t u x) else 0

theorem copy_decompose (t : Fin r) (u v : Modes r) (f : Group r → ℂ) :
    copyUnit t u v f = removeAt t v (createAt t u f) := by
  funext x
  by_cases h : v ∈ x t
  · by_cases l : u ∈ (x t).erase v <;>
      simp [copyUnit,Transfer.unitOp,Transfer.create,Transfer.remove,
        removeAt,createAt,toggle,h,l]
  · simp [copyUnit,Transfer.unitOp,Transfer.remove,removeAt,h]

theorem remove_adjoint (t : Fin r) (u : Modes r) (f g : Group r → ℂ) :
    ∑ x, conj (removeAt t u f x) * g x =
      ∑ x, conj (f x) * createAt t u g x := by
  let e := (toggle_twice t u).toPerm
  refine Eq.trans ?_ (Equiv.sum_comp e (fun x => conj (f x) * createAt t u g x))
  apply Finset.sum_congr rfl
  intro x _
  change _ = conj (f (toggle t u x)) * createAt t u g (toggle t u x)
  rw [createAt,toggle_twice]
  by_cases h : u ∈ x t
  · have hc : signAt u ((x t).erase u) = signAt u (x t) := by
      rw [Transfer.signAt_erase h,if_neg (lt_irrefl _)]
    simp only [removeAt,h,if_true,toggle,Function.update_self,Finset.notMem_erase,
      if_false,hc,map_mul]
    simp only [signAt,map_pow,map_neg,map_one]
    ring
  · simp [toggle,removeAt,h]

theorem create_adjoint (t : Fin r) (u : Modes r) (f g : Group r → ℂ) :
    ∑ x, conj (createAt t u f x) * g x =
      ∑ x, conj (f x) * removeAt t u g x := by
  have h := congrArg (conj : ℂ → ℂ) (remove_adjoint t u g f).symm
  simpa only [map_sum,map_mul,starRingEnd_self_apply,mul_comm] using h

theorem copy_adjoint (t : Fin r) (u v : Modes r) (f g : Group r → ℂ) :
    ∑ x, conj (copyUnit t u v f x) * g x =
      ∑ x, conj (f x) * copyUnit t v u g x := by
  rw [copy_decompose,copy_decompose,remove_adjoint,create_adjoint]

theorem collective_adjoint (u v : Modes r) (f g : Group r → ℂ) :
    ∑ x, conj (collective u v f x) * g x =
      ∑ x, conj (f x) * collective v u g x := by
  simp only [collective,map_sum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ (α:=Group r)) (t:=Finset.univ (α:=Fin r))]
  exact Finset.sum_congr rfl fun _ _ => copy_adjoint _ _ _ _ _

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Link
section

/-! The exact bit circuit implements the adjoint of the pullback on amplitudes.
The auxiliary system may be entangled with all letters of the data. -/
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

theorem scale_sq (x : Group r) : scale x * scale x = 1 := by
  unfold scale
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  unfold Transfer.signAll
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => by rw [← mul_pow];simp

def complementOrder (r : ℕ) : Equiv.Perm (Group r) :=
  ⟨opposite,opposite,opposite_twice,opposite_twice⟩

theorem transform_value (f : Vector k r) (w : Letters k r) (x : Group r) :
    transform k r f (w,x) = scale x * f (w,opposite x) := rfl

def slice (f : Vector k r) (w : Letters k r) : Space (cells r) :=
  ∑ x, f (w,x) • ket (occupancy x)

theorem slice_scale (f : Vector k r) (w : Letters k r) (c : ℂ) :
    slice (c • f) w = c • slice f w := by
  simp only [slice,PiLp.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

theorem slice_norm (f : Vector k r) (w : Letters k r) :
    ‖slice f w‖^2 = ∑ x : Group r, ‖f (w,x)‖^2 := by
  have h := ShuffleLift.norm_basis (occupancy (r:=r)) (occupancy_injective r) (fun x => f (w,x))
  rw [slice,h,PiLp.norm_sq_eq_of_L2]

theorem slice_forward (f : Vector k r) (w : Letters k r) :
    run (complement (cells r)) (slice (transform k r f) w) = slice f w := by
  unfold slice
  rw [group_superposition (fun i => i) (fun i => transform k r f (w,i))]
  have h := Equiv.sum_comp (complementOrder r) (fun y => f (w,y) • ket (occupancy y))
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro x _
  rw [transform_value,mul_comm (scale x),mul_assoc,scale_sq,mul_one]
  rfl

theorem slice_reverse (f : Vector k r) (w : Letters k r) :
    run (dagger (complement (cells r))) (slice f w) = slice (transform k r f) w := by
  rw [← slice_forward f w,run_dagger,LinearIsometryEquiv.symm_apply_apply]

theorem transform_isometry (f : Vector k r) : ‖transform k r f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← slice_norm,← slice_norm,← slice_reverse,LinearIsometryEquiv.norm_map]

theorem pulse_group (hr : 0 < r) (t : ℝ) (f : Vector k r) (w : Letters k r) :
    slice (pulse k r true t (transform k r f)) w =
      run (dagger (complement (cells r)))
        (Complex.exp (Complex.I * (t:ℂ) * k) • slice (pulse k r false t f) w) := by
  rw [pulse_correct hr,slice_scale,map_smul,slice_reverse]

end FourierSchur.ExteriorDual

end
end

-- Exterior Compress Hodge
section

/-! The signed complement on physical alternating tensor words, with clean reverse expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.ExteriorCompress
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (ket join)
open SmallValid (bits)
open scoped Classical
variable {n d m z a b : ℕ} {v : ℕ → Bool} {X Y : DataBank}

open ExteriorDual (Rows Orders sortedRows permRows middle occupancy cells orderAmplitude)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.ClockLift
open OriginalAlphabet.RowMove (tagged_ket)
open SmallCycleControl (tagged)
open PulseRoutePlace (transport transport_ket relabel run_relabel relabel_length liftWires transport_clean)
open OriginalAlphabet.PulseAddress
open GridTensorCore (read read_at state state_at)
open NandCompiler (zeros clean_ket)
variable {r p : ℕ}

open ExteriorDual (opposite middle_opposite scale complement)
open TMAdjoint (uniform_append uniform_dagger)

def holes (r : ℕ) : Circuit (total r) :=
  widen (Nat.le_add_right (r*col r+cells r) (r*work r))
    (SchurControl.carry (r*col r) (complement (cells r)))

theorem holes_run (σ : Orders r) (x : ExteriorDual.Group r) :
    run (holes r) (packedState σ x) = scale x • packedState σ (opposite x) := by
  rw [holes,packedState,packedState,← ReachPad_add,widen_run,
    ← tagged_ket,← tagged_ket,SchurControl.carry,tagged,ShuffleLift.slot_run,
    ExteriorDual.group_run,map_smul,map_smul]
  rfl

theorem holes_group (x : ExteriorDual.Group r) :
    run (holes r) (compressed x) = scale x • compressed (opposite x) := by
  simp only [compressed,map_sum,map_smul,holes_run,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

def hodge (hr : 0<r) := bundle hr ++ holes r ++ dagger (bundle hr)

theorem hodge_run (hr : 0<r) (x : ExteriorDual.Group r) (h : middle x) :
    run (hodge hr) (alternating x h) = scale x • alternating (opposite x) (middle_opposite h) := by
  rw [hodge,run_append,run_append,compress_group,holes_group,map_smul,
    expand_group hr _ (middle_opposite h)]

theorem hodge_reverse (hr : 0<r) (x : ExteriorDual.Group r) (h : middle x) :
    run (dagger (hodge hr)) (scale x • alternating (opposite x) (middle_opposite h)) =
      alternating x h := by
  rw [← hodge_run hr x h,run_dagger,LinearIsometryEquiv.symm_apply_apply]

theorem hodge_superposition {I : Type} [Fintype I] (hr : 0<r)
    (x : I → ExteriorDual.Group r) (h : ∀ i, middle (x i)) (a : I → ℂ) :
    run (hodge hr) (∑ i, a i • alternating (x i) (h i)) =
      ∑ i, (a i * scale (x i)) • alternating (opposite (x i)) (middle_opposite (h i)) := by
  simp only [map_sum,map_smul,hodge_run,smul_smul]

theorem hodge_print {f : ℕ → ℕ} (hf : Fast f) (hr : ∀ q, 0<f q) :
    Uniform parameters (fun q => total (f q)) (fun q => hodge (hr q)) ∧
    Uniform parameters (fun q => total (f q)) (fun q => dagger (hodge (hr q))) := by
  obtain ⟨hc,hh⟩ := bundle_print hf hr
  have hb : Uniform parameters (fun q => total (f q)) (fun q => holes (f q)) :=
    widen_uniform (carry_uniform (ExteriorDual.group_uniform hf hr).2.1 (nprod hf (col_fast hf)))
      (total_fast hf) (fun _ => Nat.le_add_right ..)
  have hu := uniform_append (uniform_append hc hb) hh
  exact ⟨hu,uniform_dagger hu⟩

theorem hodge_fee (hr : 0<r) : (hodge hr).length ≤ 2 * (r * (12 * perRow r)) + 6*r^2 := by
  rw [hodge,List.length_append,List.length_append,holes,widen_length,SchurControl.length]
  obtain ⟨ha,hb⟩ := bundle_fee hr
  have hp := ExteriorDual.group_length r
  omega

end FourierSchur.ExteriorCompress

end
end

-- Exterior Dual Row Range
section

/-! Amplitudes are sampled at the occupied subset. On an increasing row
there is no sign, since the largest entry is inserted first. -/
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

def entries (a : Fin m → Fin d) : Finset (Fin d) := Finset.univ.image a

theorem entries_succ (a : Fin (m+1) → Fin d) :
    entries a = insert (a 0) (entries fun i : Fin m => a i.succ) := by
  ext j
  simp only [entries,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert]
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ i => exact Or.inr ⟨i,rfl⟩
  · rintro (rfl|⟨i,rfl⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨i.succ,rfl⟩

theorem act_entries (a : Fin m → Fin d) (f : Test d) (I : Finset (Fin d)) :
    actRow a f I = actRow a 1 I * f (entries a ∪ I) := by
  induction m generalizing f with
  | zero => simp [actRow,entries]
  | succ m ih =>
    rw [act_succ,act_succ,entries_succ,Finset.insert_union,ih _ (create _ f),ih _ (create _ 1)]
    unfold create
    split <;> simp [mul_assoc]

theorem act_read (a : Fin m → Fin d) (f : Test d) :
    actRow a f ∅ = actRow a 1 ∅ * f (entries a) := by
  simpa only [Finset.union_empty] using act_entries a f ∅

theorem act_sorted (a : Fin m → Fin d) (ha : StrictMono a) (f : Test d) :
    actRow a f ∅ = f (entries a) := by
  induction m generalizing f with
  | zero => simp [actRow,entries]
  | succ m ih =>
    let b := fun i : Fin m => a i.succ
    have hl (u) (hu : u ∈ entries b) : a 0 < u := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      exact ha (Fin.succ_pos _)
    have hn : a 0 ∉ entries b := fun h => (lt_irrefl _) (hl _ h)
    have hf : ((entries b).filter (· < a 0)) = ∅ := by
      simp only [Finset.filter_eq_empty_iff]
      exact fun j hj => not_lt.mpr (hl j hj).le
    rw [act_succ,ih b (fun _ _ hij => ha (Fin.succ_lt_succ_iff.mpr hij)),entries_succ,
      create,if_neg hn,signAt,hf,Finset.card_empty,pow_zero,one_mul]

end FourierSchur.ExteriorDual

end
end

-- Exterior Mask Prefix
section

/-! Both site lists enumerate their active letters in increasing order, with the second shifted by K. -/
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

def one (hk : k ≤ K) (i : Fin k) : Fin (K+K) := Fin.castAdd K (Fin.castLE hk i)
def two (hl : l ≤ K) (i : Fin l) : Fin (K+K) := Fin.natAdd K (Fin.castLE hl i)

theorem one_strict (hk : k ≤ K) : StrictMono (one hk) :=
  fun _ _ h => h

theorem two_strict (hl : l ≤ K) : StrictMono (two hl) :=
  fun _ _ h => Nat.add_lt_add_left h K

theorem left_sites (hk : k ≤ K) (l : ℕ) (q : ElementaryFixed.W p) :
    left (ctrl K k l q) = Finset.univ.image (one hk) := by
  ext i
  simp only [left,ctrl,mask,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,
    true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨j,h,rfl⟩
    exact ⟨⟨j.val,h⟩,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨Fin.castLE hk j,j.isLt,rfl⟩

theorem right_sites (k : ℕ) (hl : l ≤ K) (q : ElementaryFixed.W p) :
    right (ctrl K k l q) = Finset.univ.image (two hl) := by
  ext i
  simp only [right,ctrl,mask,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,
    true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨j,h,rfl⟩
    exact ⟨⟨j.val,h⟩,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨Fin.castLE hl j,j.isLt,rfl⟩

theorem left_size (hk : k ≤ K) (l : ℕ) (q : ElementaryFixed.W p) :
    (left (ctrl K k l q)).card = k := by
  rw [left_sites hk,Finset.card_image_of_injective _ (one_strict hk).injective,
    Finset.card_univ,Fintype.card_fin]

theorem right_size (k : ℕ) (hl : l ≤ K) (q : ElementaryFixed.W p) :
    (right (ctrl K k l q)).card = l := by
  rw [right_sites k hl,Finset.card_image_of_injective _ (two_strict hl).injective,
    Finset.card_univ,Fintype.card_fin]

theorem read_sites (h : s.card = k) (f : Fin k → Fin n) (hf : StrictMono f)
    (hs : s = Finset.univ.image f) (w : Word n b) (i : Fin s.card) :
    (wordEquiv s w).2 i = w (f (Fin.cast h i)) := by
  have he : (fun j : Fin s.card => f (Fin.cast h j)) = s.orderEmbOfFin rfl := by
    apply Finset.orderEmbOfFin_unique rfl
    · intro j
      exact (congrArg (fun A : Finset (Fin n) => f (Fin.cast h j) ∈ A) hs).mpr
        (Finset.mem_image_of_mem f (Finset.mem_univ _))
    · exact hf.comp (fun _ _ hij => hij)
  exact congrArg w (congrFun he i).symm

end FourierSchur.ExteriorMask

end
end

-- Exterior Mask Slice
section

/-! The spectator register is fixed, including when either of the active words is empty. -/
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

def store (s t : Finset (Fin n)) (z : Rest s t b) (x : Joint s.card t.card b) :
    Register n b :=
  WithLp.toLp 2 fun w => if (extract s t w).1 = z then x (extract s t w).2 else 0

theorem read_store (h : Disjoint s t) (z y : Rest s t b) (x : Joint s.card t.card b) :
    slice s t y (store s t z x) = if y = z then x else 0 := by
  ext ⟨i,j⟩
  change (if (extract s t (merge s t y i j)).1 = z then
    x (extract s t (merge s t y i j)).2 else 0) = _
  rw [extract_merge h]
  by_cases he : y = z
  · rw [if_pos he, if_pos he]
  rw [if_neg he, if_neg he]
  rfl

theorem store_norm (h : Disjoint s t) (z : Rest s t b) (x : Joint s.card t.card b) :
    ‖store s t z x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← slice_norm h]
  simp [read_store h,apply_ite]

theorem by_slice (s t : Finset (Fin n)) {u v : Register n b}
    (h : ∀ y : Rest s t b, slice s t y u = slice s t y v) : u = v := by
  ext w
  let a := extract s t w
  have e := congrArg (fun f : Joint s.card t.card b => f a.2) (h a.1)
  change u (merge s t a.1 a.2.1 a.2.2) = v (merge s t a.1 a.2.1 a.2.2) at e
  unfold a at e
  rw [merge_extract] at e
  exact e

theorem store_action (h : Disjoint s t) (z : Rest s t b)
    (x : HaarPair.Space s.card t.card b D) (dual : Bool) (τ : ℝ) :
    QueryPrecision.evolution (QueryPrecision.interaction b s t dual) D τ (store s t z x.val) =
    store s t z (OriginalAlphabet.Retained.evolution s.card t.card b D dual τ x).val := by
  apply by_slice s t
  intro y
  rw [slice_evolution h, read_store h, read_store h]
  by_cases hy : y = z
  · rw [if_pos hy,if_pos hy,OriginalAlphabet.full_evolution]
    rfl
  rw [if_neg hy,if_neg hy,map_zero]

end FourierSchur.ExteriorMask

end
end

-- Exterior Dual Unitary
section

/-! Self-adjointness on the whole joint space.  In a row of the swap the
auxiliary is read at the replaced data letter.  Exchanging that letter
with the free summation index turns the row into its adjoint. -/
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

open scoped ComplexConjugate
def exchange (i : Fin k) (z : Letters k r × Modes r) :
    Letters k r × Modes r := (Function.update z.1 i z.2,z.1 i)

theorem exchange_twice (i : Fin k) : Function.Involutive (exchange (r:=r) i) := by
  rintro ⟨w,u⟩
  simp [exchange]

theorem exchange_sum (i : Fin k) (F : Letters k r → Modes r → ℂ) :
    ∑ w, ∑ u, F (Function.update w i u) (w i) = ∑ w, ∑ u, F w u := by
  have h := Equiv.sum_comp (exchange_twice (r:=r) i).toPerm
    (fun z => F z.1 z.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  exact h

theorem data_adjoint (i : Fin k) (f g : Joint k r) :
    ∑ w, ∑ u, ∑ x, conj (collective (w i) u (f (Function.update w i u)) x) * g w x =
      ∑ w, ∑ u, ∑ x, conj (f w x) * collective (w i) u (g (Function.update w i u)) x := by
  rw [← exchange_sum i (fun w u =>
    ∑ x, conj (f w x) * collective (w i) u (g (Function.update w i u)) x)]
  simp only [Function.update_self,Function.update_idem,Function.update_eq_self]
  exact Finset.sum_congr rfl fun w _ =>
    Finset.sum_congr rfl fun u _ => collective_adjoint _ _ _ _

theorem lanes_adjoint (f g : Joint k r) :
    ∑ w, ∑ x, conj (lanes false f w x) * g w x =
      ∑ w, ∑ x, conj (f w x) * lanes false g w x := by
  simp only [lanes,Bool.false_eq_true,if_false,map_sum,Finset.sum_mul,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s:=Finset.univ (α:=Group r)) (t:=Finset.univ (α:=Fin k)),
    Finset.sum_comm (s:=Finset.univ (α:=Group r)) (t:=Finset.univ (α:=Modes r)),
    Finset.sum_comm (s:=Finset.univ (α:=Letters k r)) (t:=Finset.univ (α:=Fin k))]
  exact Finset.sum_congr rfl fun i _ => data_adjoint i f g

theorem H_symmetric (k r : ℕ) : IsSelfAdjoint (H k r false) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  simp only [PiLp.inner_apply,RCLike.inner_apply',Fintype.sum_prod_type]
  change ∑ w, ∑ x, conj (generator false (read f) w x) * read g w x =
      ∑ w, ∑ x, conj (read f w x) * generator false (read g) w x
  simp only [generator,Bool.false_eq_true,if_false,map_div₀,map_natCast,div_mul_eq_mul_div,
    mul_div_assoc',← Finset.sum_div]
  rw [lanes_adjoint]

theorem pulse_unitary (k r : ℕ) (t : ℝ) : pulse k r false t ∈ unitary (Operator k r) := by
  let +nondep : NormedAlgebra ℚ (Operator k r) := .restrictScalars ℚ ℂ _
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  apply (H_symmetric k r).smul_mem_skewAdjoint
  rw [skewAdjoint.mem_iff]
  simp

theorem pulse_norm (t : ℝ) (f : Vector k r) : ‖pulse k r false t f‖ = ‖f‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (pulse_unitary k r t) _

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Boundary
section

/-! Encoding on the two sides of the positive-swap pulse. The clock and
the unary data flags are retained. These identities hold on every data
coefficient of an arbitrary joint vector. -/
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

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open GridFlagAux (turn)
open PulseCompact (beside)

abbrev room (p n r : ℕ) := 2*p+4+n+cells r

def before (p n r : ℕ) : Circuit (room p n r) :=
  beside (2*p+4+n) (complement (cells r))

def correctionBank (p n r : ℕ) : Circuit (room p n r) :=
  place (flat (2*p+4+n) (cells r)) (flags p n)

def after (p n r : ℕ) : Circuit (room p n r) :=
  correctionBank p n r ++ beside (2*p+4+n) (dagger (complement (cells r)))

def encoded (t : Bits (2*p+4)) (x : Bits n) (f : Vector k r) (w : Letters k r) :
    Space (room p n r) :=
  slot (turn (flat (2*p+4+n) (cells r))) (join t x) (slice f w)

theorem before_run (t : Bits (2*p+4)) (x : Bits n) (f : Vector k r) (w : Letters k r) :
    run (before p n r) (encoded t x (transform k r f) w) = encoded t x f w := by
  rw [before,beside,encoded,slot_run,slice_forward]
  rfl

theorem phase_slot (t : Bits (2*p+4)) (x : Bits n) (v : Space (cells r)) :
    run (correctionBank p n r) (slot (turn (flat (2*p+4+n) (cells r))) (join t x) v) =
      correction (occupiedCount x) (decode p t) •
        slot (turn (flat (2*p+4+n) (cells r))) (join t x) v := by
  rw [← NandCompiler.expand v]
  simp only [map_sum,map_smul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [slot_ket,pack_turn,← slot_ket,correctionBank,slot_run,flags_run,map_smul,
    smul_comm,correction]

theorem after_run (hr : 0 < r) (t : Bits (2*p+4)) (x : Bits n) (hx : occupiedCount x = k)
    (f : Vector k r) (w : Letters k r) :
    run (after p n r) (encoded t x (pulse k r false (decode p t) f) w) =
      encoded t x (pulse k r true (decode p t) (transform k r f)) w := by
  rw [after,run_append,encoded,phase_slot,hx,map_smul,beside,slot_run,
    encoded,pulse_group hr,map_smul,map_smul,correction]

theorem after_distance (hr : 0 < r) (t : Bits (2*p+4)) (x : Bits n) (hx : occupiedCount x = k)
    (f : Vector k r) (w : Letters k r) (v : Space (room p n r)) :
    ‖run (after p n r) v - encoded t x (pulse k r true (decode p t) (transform k r f)) w‖ =
      ‖v - encoded t x (pulse k r false (decode p t) f) w‖ := by
  rw [← after_run hr t x hx,← map_sub,LinearIsometryEquiv.norm_map]

theorem bill (p n r : ℕ) :
    (before p n r).length + (after p n r).length ≤ 12*r^2 + n*(p+3) := by
  rw [before,after,correctionBank,List.length_append,beside,beside,
    place_length,place_length,place_length,flags_length]
  have h := group_length r
  simp only [dagger,List.length_map,List.length_reverse]
  omega

end FourierSchur.ExteriorDual

end
end

-- Exterior Compress Cost
section

/-! Explicit linear times cubic-logarithmic bounds per row, including uncomputation. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.ExteriorCompress
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (ket join)
open SmallValid (bits)
open scoped Classical
variable {n d m z a b : ℕ} {v : ℕ → Bool} {X Y : DataBank}

open ExteriorDual (Rows Orders sortedRows permRows middle occupancy cells orderAmplitude)
open OriginalAlphabet.Hot (rows)

open OriginalAlphabet.RowMove (tagged_ket)
open SmallCycleControl (tagged)
open PulseRoutePlace (transport transport_ket relabel run_relabel relabel_length liftWires transport_clean)
open OriginalAlphabet.PulseAddress
open GridTensorCore (read read_at state state_at)
open NandCompiler (zeros clean_ket)
variable {r p : ℕ}

def level (r : ℕ) := wideBits r (r+r)+1

theorem level_le (h : m ≤ r+(r+r)+1) : bits m ≤ level r :=
  (Nat.clog_mono_right 2 h).trans (Nat.le_succ _)

theorem stable_limit (_hr : 0 < r) (hm : 0<m) (hu : m ≤ 3*r)
    (ha : a ≤ 2*level r) (hb : b ≤ 2*level r) :
    stableCost m a b ≤ 2 + 420 * r * level r ^ 3 := by
  have h₀ : 0 < level r := Nat.succ_pos _
  have h₁ : bits (m+1) ≤ level r := level_le (by omega)
  have h₂ : bits m ≤ level r := level_le (by omega)
  have hs : packedSize a b m+1 ≤ 6*level r := by
    unfold packedSize
    omega
  unfold stableCost
  by_cases h : 1<m
  · refine Nat.add_le_add_left ((sort_limit h _).trans ?_) _
    have hh : 1+11*(packedSize a b m+1) ≤ 70*level r := by omega
    calc
      _ ≤ (3*r) * (2*(70*level r)*level r^2) := by gcongr
      _ = _ := by ring
  have he : m=1 := by omega
  rw [he,sort_count,show bits 1=0 by decide]
  simp

theorem room_limit (hr : 0<r) :
    perRow r ≤ 2000 * r * level r ^ 3 := by
  have h₀ : 0 < level r := Nat.succ_pos _
  have hu : bits (r+r) ≤ level r := level_le (by omega)
  have hi : wideBits r (r+r) + 1 = level r := rfl
  have hm : indexBits r (r+r) ≤ level r := hu
  have ha : firstBill r (r+r) ≤ 2 + 420*r*level r^3 :=
    stable_limit hr (by omega) (by omega) (by omega) (by omega)
  have hb : secondBill r (r+r) ≤ 2 + 420*r*level r^3 :=
    stable_limit hr (by omega) (by omega) (by omega) (by omega)
  have hc : readBill (r+r) ≤ 2 + 420*r*level r^3 :=
    stable_limit hr (by omega) (by omega) (by omega) (by omega)
  have hd : putBill r (r+r) ≤ 2 + 420*r*level r^3 :=
    stable_limit hr hr (by omega) (by omega) (by omega)
  have hl := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (level r)
  have h₁ : r ≤ r*level r^3 := Nat.le_mul_of_pos_right _ (by omega)
  have h₂ : src r (r+r) ≤ r*level r^3 := Nat.mul_le_mul_left _ (hu.trans hl)
  have h₃ : dst r (r+r) ≤ r*level r^3+(r+r) :=
    Nat.add_le_add_right (Nat.mul_le_mul_left r (show indexBits r (r+r) ≤ level r ^3 by omega)) _
  unfold perRow room
  rw [mul_assoc] at ha hb hc hd ⊢
  omega

theorem total_limit (hr : 0<r) : total r ≤ 2000 * r^2 * level r^3 := by
  have h : total r = r * perRow r := by
    rw [partition]
    unfold total dst cells col
    ring
  rw [h]
  exact (Nat.mul_le_mul_left r (room_limit hr)).trans_eq (by ring)

theorem hodge_limit (hr : 0<r) : (hodge hr).length ≤ 50000 * r^2 * level r^3 := by
  refine (hodge_fee hr).trans ?_
  have he : r^2 ≤ r^2 * level r^3 := Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)
  calc
    _ ≤ 2*(r*(12*(2000*r*level r^3))) + 6*(r^2*level r^3) := by
      have := room_limit hr
      gcongr
    _ = 48006 * r^2 * level r^3 := by ring
    _ ≤ _ := by gcongr;decide

end FourierSchur.ExteriorCompress

end
end

-- Exterior Dual Row Sign
section

/-! Exterior signs agree with physical permutation signs in a row. -/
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

theorem swap_succ (i j a : Fin m) :
    swap i.succ j.succ a.succ = (swap i j a).succ := by
  by_cases hi : a = i
  · simp [hi]
  by_cases hj : a = j
  · simp [hj]
  rw [Equiv.swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne hi) ((Fin.succ_injective _).ne hj),
    Equiv.swap_apply_of_ne_of_ne hi hj]

theorem act_front (a : Fin (m+2) → Fin d) (f : Test d) :
    actRow (a ∘ swap 0 (Fin.succ 0)) f = -(actRow a f) := by
  have e (i : Fin m) : swap 0 (Fin.succ 0) i.succ.succ = i.succ.succ :=
    Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      ((Fin.succ_injective _).ne (Fin.succ_ne_zero i))
  rw [act_succ,act_succ,act_succ a,act_succ (m:=m) (fun i => a i.succ)]
  simp only [Function.comp_apply,e,Equiv.swap_apply_left,Equiv.swap_apply_right]
  rw [skew_create,act_neg]

theorem act_adjacent (a : Fin (m+1) → Fin d) (f : Test d) (i : Fin m) :
    actRow (a ∘ swap i.castSucc i.succ) f = -(actRow a f) := by
  induction m generalizing f with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero]
      exact act_front a f
    | succ i =>
      rw [Fin.castSucc_succ,act_succ,act_succ a]
      simp only [Function.comp_apply,swap_succ,
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
      exact ih (fun j => a j.succ) _ i

theorem rowSign_mul (σ τ : Equiv.Perm (Fin m)) :
    rowSign (σ*τ) = rowSign σ * rowSign τ := by
  simp [rowSign]

theorem rowSign_reverse (σ : Equiv.Perm (Fin m)) : rowSign σ.symm = rowSign σ := by
  simp [rowSign]

theorem act_perm (σ : Equiv.Perm (Fin m)) (f : Test d) (I : Finset (Fin d)) :
    ∀ a : Fin m → Fin d, actRow (a ∘ σ) f I = rowSign σ * actRow a f I := by
  cases m with
  | zero =>
    rw [Subsingleton.elim σ (1 : Equiv.Perm (Fin 0))]
    simp [rowSign]
  | succ m =>
    let S := Set.range (fun i : Fin m => swap i.castSucc i.succ)
    have hs : σ ∈ Submonoid.closure S := by
      rw [show Submonoid.closure S = ⊤ from Equiv.Perm.mclosure_swap_castSucc_succ m]
      trivial
    induction hs using Submonoid.closure_induction with
    | mem σ h =>
      obtain ⟨i,rfl⟩ := h
      intro a
      rw [act_adjacent]
      have hi : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
      simp [rowSign,Equiv.Perm.sign_swap hi]
    | one => simp [rowSign]
    | mul σ τ _ _ hσ hτ =>
      intro a
      change actRow ((a ∘ σ) ∘ τ) f I = _
      rw [hτ,hσ,rowSign_mul]
      ring

end FourierSchur.ExteriorDual

end
end

-- Exterior Mask Padding
section

/-! Canonical zero-filled spectator assignments give the padded word in its physical order. -/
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

def blank (s t : Finset (Fin n)) (hb : 0 < b) : Rest s t b := fun _ => ⟨0,hb⟩

theorem blank_outside (hb : 0 < b) (q : ElementaryFixed.W p) (x : Word k b) (y : Word l b)
    (i : Fin (K+K))
    (hi : i ∉ left (ctrl K k l q) ∪ right (ctrl K k l q)) : double K hb x y i = ⟨0,hb⟩ := by
  cases i using Fin.addCases with
  | left j =>
    have h : ¬j.val < k := by
      intro hj
      apply hi
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr
        ⟨Finset.mem_univ j,decide_eq_true hj⟩,rfl⟩)
    rw [double,Fin.append_left,extend,dif_neg h]
  | right j =>
    have h : ¬j.val < l := by
      intro hj
      apply hi
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr
        ⟨Finset.mem_univ j,decide_eq_true hj⟩,rfl⟩)
    rw [double,Fin.append_right,extend,dif_neg h]

theorem read_double (hk : k ≤ K) (hl : l ≤ K) (hb : 0 < b) (q : ElementaryFixed.W p)
    (x : Word k b) (y : Word l b) :
    extract (left (ctrl K k l q)) (right (ctrl K k l q)) (double K hb x y) =
      (blank _ _ hb, x ∘ Fin.cast (left_size hk l q), y ∘ Fin.cast (right_size k hl q)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    exact blank_outside hb q x y i.val (Finset.mem_compl.mp i.property)
  · funext i
    change (wordEquiv (left (ctrl K k l q)) (double K hb x y)).2 i = _
    rw [read_sites (left_size hk l q) _ (one_strict hk) (left_sites hk l q),
      double,one,Fin.append_left,extend,Fin.val_castLE,dif_pos (show _ from (Fin.cast (left_size hk l q) i).isLt)]
    rfl
  · funext i
    change (wordEquiv (right (ctrl K k l q)) (double K hb x y)).2 i = _
    rw [read_sites (right_size k hl q) _ (two_strict hl) (right_sites k hl q),
      double,two,Fin.append_right,extend,Fin.val_castLE,dif_pos (show _ from (Fin.cast (right_size k hl q) i).isLt)]
    rfl

theorem merge_double (hk : k ≤ K) (hl : l ≤ K) (hb : 0 < b) (q : ElementaryFixed.W p)
    (x : Word k b) (y : Word l b) :
    merge (left (ctrl K k l q)) (right (ctrl K k l q)) (blank _ _ hb)
      (x ∘ Fin.cast (left_size hk l q)) (y ∘ Fin.cast (right_size k hl q)) =
    double K hb x y := by
  have e := merge_extract (left (ctrl K k l q)) (right (ctrl K k l q)) (double K hb x y)
  rw [read_double hk hl] at e
  exact e

end FourierSchur.ExteriorMask

end
end

-- Exterior Mask Width
section

/-! All assignments outside one active word occur as a fixed spectator and a word in the other mask. -/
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

theorem other_covers (s t : Finset (Fin n)) (hb : 0 < b) (u : Outside s b) :
    ∃ (z : Rest s t b) (y : Word t.card b), other s t z y = u := by
  let x : Word s.card b := fun _ => ⟨0,hb⟩
  let w := (wordEquiv s).symm (u,x)
  refine ⟨(extract s t w).1,(extract s t w).2.2,?_⟩
  have e := congrArg (wordEquiv s) (merge_extract s t w)
  rw [merge,Equiv.apply_symm_apply] at e
  exact congrArg Prod.fst (e.trans ((wordEquiv s).apply_symm_apply _))

theorem joint_fits (h : Disjoint s t) (hb : 0 < b) (v : Register n b)
    (hv : ∀ z, slice s t z v ∈ HaarPair.space s.card t.card b D) :
    fits D s v ∧ fits D t v := by
  constructor
  · intro u
    obtain ⟨z,y,rfl⟩ := other_covers s t hb u
    change Width D (subword s (words v) (other s t z y))
    rw [← first_slice]
    exact (hv z).1 y
  · intro u
    obtain ⟨z,x,rfl⟩ := other_covers t s hb u
    change Width D (subword t (words v) (other t s z x))
    have e : z = reverseRest (reverseRest z) := rfl
    rw [e, ← second_slice h]
    exact (hv (reverseRest z)).2 x

theorem store_fits (h : Disjoint s t) (hb : 0 < b) (z : Rest s t b)
    (x : HaarPair.Space s.card t.card b D) :
    fits D s (store s t z x.val) ∧ fits D t (store s t z x.val) := by
  apply joint_fits h hb
  intro y
  rw [read_store h]
  split
  · exact x.property
  · exact Submodule.zero_mem _

end FourierSchur.ExteriorMask

end
end

-- Exterior Compress Input
section

/-! No permutation ancilla is needed on input. The initial words occupy the contiguous prefix,
with one little-endian code per letter and all remaining wires at zero. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.ExteriorCompress
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (ket join)
open SmallValid (bits)
open scoped Classical
variable {n d m z a b : ℕ} {v : ℕ → Bool} {X Y : DataBank}

open ExteriorDual (Rows Orders sortedRows permRows middle occupancy cells orderAmplitude)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.ClockLift
open OriginalAlphabet.RowMove (tagged_ket)
open SmallCycleControl (tagged)
open PulseRoutePlace (transport transport_ket relabel run_relabel relabel_length liftWires transport_clean)
open OriginalAlphabet.PulseAddress
open GridTensorCore (read read_at state state_at)
open NandCompiler (zeros clean_ket)
variable {r p : ℕ}

def words (w : Rows r) : Bits (r*col r) :=
  (read (rows r (col r))).symm (fun i => letters (w i))

def front (w : Rows r) : Bits (r*dst r (r+r)) :=
  (read (rows r (dst r (r+r)))).symm
    (fun i => join (read (rows r (col r)) (words w) i)
      (read (rows r (r+r)) (zeros (cells r)) i))

theorem extend_word {a b M : ℕ} (h : a+b ≤ M) (w : Bits a) :
    ReachPad ((Nat.le_add_right a b).trans h) (ket w) =
    ReachPad h (ket (join w (zeros b))) := by
  rw [← ReachPad_comp (Nat.le_add_right a b) h,ReachPad_add,clean_ket]

theorem words_read (w : Rows r) (i : Fin r) :
    read (rows r (col r)) (words w) i = letters (w i) :=
  congrFun ((read (rows r (col r))).apply_symm_apply (fun i => letters (w i))) i

theorem front_row (w : Rows r) (i : Fin r) :
    ReachPad (source_le r (r+r)) (ket (letters (w i))) =
    ReachPad (target_le r (r+r)) (ket (read (rows r (dst r (r+r))) (front w) i)) := by
  rw [front,Equiv.apply_symm_apply]
  have hh : read (rows r (r+r)) (zeros (cells r)) i = zeros (r+r) := rfl
  rw [hh]
  refine Eq.trans ?_ (extend_word (a:=col r) (b:=r+r) (target_le r (r+r))
    (read (rows r (col r)) (words w) i))
  exact congrArg (fun a : Bits (col r) => ReachPad (source_le r (r+r)) (ket a)) (words_read w i).symm

theorem clean_word (w : Rows r) :
    wordState w =
    ReachPad ((Nat.le_add_right (r*col r) (cells r)).trans
      (Nat.le_add_right (r*col r+cells r) (r*work r))) (ket (words w)) := by
  unfold wordState rawIn
  simp only [front_row]
  rw [flatten,transport_clean,
    show transport (Stripe.merge r (col r) (r+r)) (ket (front w)) =
      ket (join (words w) (zeros (cells r))) from unstripe _ _,
    ← ReachPad_comp (Nat.le_add_right (r*col r) (cells r))
      (Nat.le_add_right (r*col r+cells r) (r*work r)),
    ReachPad_add,ReachPad_add]
  simp only [clean_ket]

theorem letters_bit (w : Row n d) (i : Fin n) (j : Fin (SmallValid.bits d)) :
    letters w (finProdFinEquiv (i,j)) = BitCircuit.code (w i) j := by
  rw [fin_numbered (w i)]
  change (number _ ((j.val+SmallValid.bits d*i.val)/SmallValid.bits d)).testBit
    ((j.val+SmallValid.bits d*i.val)%SmallValid.bits d) = _
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt j.isLt),Nat.div_eq_of_lt j.isLt,
    Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt,number,dif_pos i.isLt]

theorem words_bit (w : Rows r) (i j : Fin r) (k : Fin (SmallValid.bits (r+r))) :
    words w (finProdFinEquiv (i,finProdFinEquiv (j,k))) = BitCircuit.code (w i j) k := by
  have he : read (rows r (col r)) (words w) i (finProdFinEquiv (j,k)) = BitCircuit.code (w i j) k := by
    erw [words,Equiv.apply_symm_apply]
    exact letters_bit _ _ _
  exact he

end FourierSchur.ExteriorCompress

end
end

-- Exterior Dual Expanded
section

/-! The alternating embedding sampled on concrete words. Its coefficients
vanish for collisions, with canonical normalized weights otherwise. -/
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

theorem act_collision (a : Fin m → Fin d) (h : ¬Function.Injective a) (f : Test d)
    (I : Finset (Fin d)) : actRow a f I = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,he,hn⟩ := h
  have ha : a ∘ swap i j = a := by
    funext t
    by_cases hi : t = i
    · simp [hi,he]
    by_cases hj : t = j
    · simp [hj,he]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  have e := act_perm (swap i j) f I a
  rw [ha,rowSign,Equiv.Perm.sign_swap hn] at e
  simp only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_mul,one_mul] at e
  linear_combination e / 2

def shape (W : Rows r) : Group r := fun i => entries (W i)
def rowAmplitude (a : Fin r → Modes r) := rowScale r * actRow a 1 ∅
def rowProduct (W : Rows r) := ∏ i, rowAmplitude (W i)
def expandRows (f : Group r → ℂ) (W : Rows r) := rowProduct W * f (shape W)

theorem sorted_entries (x : Group r) (h : middle x) (i : Fin r) :
    entries (sortedRows x h i) = x i := by
  ext a
  simp [entries,sorted_onto x h i a]

theorem perm_shape (x : Group r) (h : middle x) (σ : Orders r) :
    shape (permRows x h σ) = x := by
  funext i
  ext a
  simp only [shape,entries,permRows,Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
  rw [← sorted_onto x h i a]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨_,hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨σ i j,by simpa only [Equiv.symm_apply_apply] using hj⟩

theorem perm_factor (x : Group r) (h : middle x) (σ : Orders r) :
    rowProduct (permRows x h σ) = orderAmplitude σ := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [rowAmplitude,permRows,act_perm,rowSign_reverse,act_sorted _ (sorted_strict x h i)]
  simp

theorem expand_perm (x : Group r) (h : middle x) (σ : Orders r) (f : Group r → ℂ) :
    expandRows f (permRows x h σ) = orderAmplitude σ * f x := by
  rw [expandRows,perm_factor,perm_shape]

theorem expand_collision (f : Group r → ℂ) (W : Rows r) (i : Fin r)
    (hi : ¬Function.Injective (W i)) : expandRows f W = 0 := by
  have e : rowProduct W = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by
    rw [rowAmplitude,act_collision _ hi,mul_zero])
  rw [expandRows,e,zero_mul]

end FourierSchur.ExteriorDual

end
end

-- Exterior Mask Sector
section

/-! The native state of one retained sector has exactly the prescribed ket expansion. -/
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

open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState native_norm)
open NandCompiler (ket)

def sector (c : Controls p K) (u : Words K b) : Sections p K b :=
  fun d => if d = c then u else 0

theorem sector_support (c : Controls p K) (u : Words K b) :
    ∀ d, sector c u d ≠ 0 → d = c := by
  intro d hd
  by_contra h
  exact hd (if_neg h)

theorem sector_norm (c : Controls p K) (u : Words K b) :
    ‖nativeState (sector c u)‖ = ‖u‖ := by
  rw [native_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [state_norm]
  simp [sector,apply_ite]

theorem sector_pulse (D : ℕ) (T : Controls p K → ℝ) (c : Controls p K) (u : Words K b) :
    pulse D T (sector c u) = sector c
      (QueryPrecision.evolution (QueryPrecision.interaction b (left c) (right c) c.2.1) D
        (T c) u) := by
  funext d
  by_cases h : d = c
  · subst d
    simp only [pulse,sector,if_pos]
  simp only [pulse,sector,if_neg h,map_zero]

theorem sector_state (c : Controls p K) (u : Words K b) :
    nativeState (sector c u) = ∑ w, u w • ket (nativeCode c w) := by
  rw [nativeState,Fintype.sum_prod_type,Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
  · simp [sector]
  intro d _ hd
  simp [sector,hd]

theorem store_state (c : Controls p K) (h : Disjoint s t)
    (z : Rest s t b) (x : Joint s.card t.card b) (e : Word n b → Word (K+K) b) :
    (∑ w, store s t z x w • ket (nativeCode c (e w))) =
    ∑ i : Word s.card b × Word t.card b, x i • ket (nativeCode c (e (merge s t z i.1 i.2))) := by
  let f (a : Rest s t b × Word s.card b × Word t.card b) :=
    (if a.1 = z then x a.2 else 0) • ket (nativeCode c (e (merge s t a.1 a.2.1 a.2.2)))
  trans ∑ a, f a
  · refine Fintype.sum_equiv (partition h b) _ _ ?_
    intro w
    change (if (extract s t w).1 = z then x (extract s t w).2 else 0) • _ = f (extract s t w)
    unfold f
    rw [merge_extract]
  rw [Fintype.sum_prod_type,Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  · simp [f]
  intro y _ hy
  simp [f,hy]

end FourierSchur.ExteriorMask

end
end

-- Exterior Compress Canonical
section

/-! Restore the exterior orientation as a physical phase, including when the list is controlled. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.ExteriorCompress
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (ket join)
open SmallValid (bits)
open scoped Classical
variable {n d m z a b : ℕ} {v : ℕ → Bool} {X Y : DataBank}

open ExteriorDual (Rows Orders sortedRows permRows middle occupancy cells orderAmplitude)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.ClockLift
open OriginalAlphabet.RowMove (tagged_ket)
open SmallCycleControl (tagged)
open PulseRoutePlace (transport transport_ket relabel run_relabel relabel_length liftWires transport_clean)
open OriginalAlphabet.PulseAddress
open GridTensorCore (read read_at state state_at)
open NandCompiler (zeros clean_ket)
variable {r p : ℕ}

open ExteriorDual (orientation shuffleSign opposite middle_opposite signRow signRow_run)
open TMAdjoint (uniform_append uniform_dagger)

def parityWire (hr : 0<r) : Fin (total r) :=
  ⟨(r.choose 2*r)%2,by
    have h : 2 ≤ cells r :=
      (show 2 ≤ r+r by omega).trans (Nat.le_mul_of_pos_left _ hr)
    unfold total
    omega⟩

def offset (i : Fin n) := signRow i ++ [bitNot i] ++ signRow i ++ [bitNot i]

theorem offset_ket (i : Fin n) (b : Bits n) :
    run (offset i) (ket b) = (-1:ℂ)^i.val • ket b := by
  rw [offset,run_append,run_append,run_append,signRow_run,map_smul,not_run,map_smul,
    signRow_run,map_smul,map_smul,not_run,Toffoli.flip_twice]
  simp only [ExteriorDual.coeff,Toffoli.flip_same]
  cases b i <;> simp

theorem offset_run (i : Fin n) (x : Space n) :
    run (offset i) x = (-1:ℂ)^i.val • x := by
  rw [← NandCompiler.expand x]
  simp only [map_sum,map_smul,offset_ket,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem wire_sign (hr : 0<r) : (-1:ℂ)^(parityWire hr).val = orientation r := by
  let u := r.choose 2*r
  change (-1:ℂ)^(u%2) = _
  rw [ExteriorDual.orientation,← pow_mul]
  calc
    _ = (-1:ℂ)^(u%2+2*(u/2)) := by rw [pow_add,pow_mul];simp
    _ = _ := by rw [Nat.mod_add_div]

def canonical (hr : 0<r) := hodge hr ++ offset (parityWire hr)

theorem canonical_run (hr : 0<r) (x : ExteriorDual.Group r) (h : middle x) :
    run (canonical hr) (alternating x h) =
      shuffleSign x • alternating (opposite x) (middle_opposite h) := by
  have hh : orientation r * orientation r = 1 := by
    rw [ExteriorDual.orientation,← mul_pow,← mul_pow]
    simp
  rw [canonical,run_append,hodge_run,offset_run,wire_sign,smul_smul,
    ExteriorDual.canonical_scale h,← mul_assoc,hh,one_mul]

theorem canonical_reverse (hr : 0<r) (x : ExteriorDual.Group r) (h : middle x) :
    run (dagger (canonical hr))
      (shuffleSign x • alternating (opposite x) (middle_opposite h)) = alternating x h := by
  rw [← canonical_run hr x h,run_dagger,LinearIsometryEquiv.symm_apply_apply]

theorem canonical_print {f : ℕ → ℕ} (hf : Fast f) (hr : ∀ q, 0<f q) :
    Uniform parameters (fun q => total (f q)) (fun q => canonical (hr q)) ∧
    Uniform parameters (fun q => total (f q)) (fun q => dagger (canonical (hr q))) := by
  have hj : Fast (fun q => (parityWire (hr q)).val) := by
    simp only [parityWire,Nat.choose_two_right]
    exact TMDiv.nat_mod.comp ((nprod (TMDiv.nat_div.comp
      ((nprod hf (nat_sub.comp (hf.pair (fast_const 1)))).pair (fast_const 2))) hf).pair (fast_const 2))
  have hs := ExteriorDual.signRow_uniform (j:=fun q => parityWire (hr q)) (total_fast hf) hj
  have hx := uniform_not (i:=fun q => parityWire (hr q)) (total_fast hf) hj
  have hu := uniform_append (hodge_print hf hr).1
    (uniform_append (uniform_append (uniform_append hs hx) hs) hx)
  exact ⟨hu,uniform_dagger hu⟩

theorem canonical_limit (hr : 0<r) :
    (canonical hr).length ≤ 50000 * r^2 * level r^3 + 6 := by
  have h := (ExteriorDual.signRow_length (parityWire hr)).2
  have hh := hodge_limit hr
  simp only [canonical,offset,List.length_append,List.length_singleton]
  omega

end FourierSchur.ExteriorCompress

end
end

-- Exterior Dual Sites
section

/-! The exterior matrix unit is the sum of the physical matrix units
over a row.  All other rows may be in arbitrary joint superposition. -/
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

def rest (W : Rows r) (i : Fin r) : ℂ :=
  (∏ j ∈ Finset.univ.erase i, rowAmplitude (W j)) * rowScale r

def replace (W : Rows r) (i j : Fin r) (u : Modes r) :=
  Function.update W i (Function.update (W i) j u)

theorem shape_replace (W : Rows r) (i : Fin r) (b : Fin r → Modes r) :
    shape (Function.update W i b) = Function.update (shape W) i (entries b) := by
  funext j
  by_cases hj : j = i
  · simp [shape,hj]
  · simp [shape,hj]

theorem factor_replace (W : Rows r) (i : Fin r) (b : Fin r → Modes r) :
    rowProduct (Function.update W i b) = rest W i * actRow b 1 ∅ := by
  unfold rowProduct
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self]
  have e : (∏ j ∈ Finset.univ.erase i, rowAmplitude (Function.update W i b j)) =
      ∏ j ∈ Finset.univ.erase i, rowAmplitude (W j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [e,rowAmplitude,rest,mul_assoc]

theorem read_replace (W : Rows r) (i : Fin r) (b : Fin r → Modes r) (f : Group r → ℂ) :
    expandRows f (Function.update W i b) =
      rest W i * actRow b (fun J => f (Function.update (shape W) i J)) ∅ := by
  rw [expandRows,factor_replace,shape_replace,act_read b (fun J => f (Function.update (shape W) i J)),mul_assoc]

theorem expand_copy (W : Rows r) (i : Fin r) (u v : Modes r) (f : Group r → ℂ) :
    expandRows (Transfer.copyUnit i u v f) W =
      ∑ j, if W i j = v then expandRows f (replace W i j u) else 0 := by
  have h := factor_replace W i (W i)
  rw [Function.update_eq_self] at h
  let g := fun J => f (Function.update (shape W) i J)
  change rowProduct W * unitOp u v g (entries (W i)) = _
  rw [h,mul_assoc,← act_read,act_empty,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rw [replace,read_replace]
  · simp

theorem expand_collective (W : Rows r) (u v : Modes r) (f : Group r → ℂ) :
    expandRows (collective u v f) W =
      ∑ i, ∑ j, if W i j = v then expandRows f (replace W i j u) else 0 := by
  simp_rw [← expand_copy]
  simp only [expandRows,collective,Finset.mul_sum]

end FourierSchur.ExteriorDual

end
end

-- Exterior Mask Bridge
section

/-! Embedding a physical pair in one arbitrary retained control sector, with its exact real-time action. -/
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

theorem slot (c : Controls p K) (hu : |ElementaryFixed.val c.1| ≤ 1)
    (hk : (left c).card = k) (hl : (right c).card = l)
    (hb : 0 < b) (z : Rest (left c) (right c) b) (τ : ℝ)
    (f : Word k b → Word l b → Word (K+K) b)
    (hf : ∀ i j, merge (left c) (right c) z (i ∘ Fin.cast hk) (j ∘ Fin.cast hl) = f i j)
    (x : HaarPair.Space k l b D) :
    ∃ v : Sections p K b, Supported D v ∧ (∀ d, v d ≠ 0 → d = c) ∧
      ‖nativeState v‖ = ‖x‖ ∧
      nativeState v = ∑ i : Word k b × Word l b, x.val i • ket (nativeCode c (f i.1 i.2)) ∧
      nativeState (pulse D (fun _ => τ) v) = ∑ i : Word k b × Word l b,
        (evolution k l b D c.2.1 τ x).val i • ket (nativeCode c (f i.1 i.2)) := by
  subst k
  subst l
  have h := (masks c).1
  let u := store (left c) (right c) z x.val
  have hw (y : Joint (left c).card (right c).card b) :
      nativeState (sector c (store (left c) (right c) z y)) =
      ∑ i : Word (left c).card b × Word (right c).card b, y i • ket (nativeCode c (f i.1 i.2)) := by
    rw [sector_state]
    refine (store_state c h z y id).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : merge (left c) (right c) z i.1 i.2 = f i.1 i.2 := hf i.1 i.2
    rw [id_eq,he]
  refine ⟨sector c u,?_,sector_support c u,?_,hw x.val,?_⟩
  · intro d hd
    obtain rfl := sector_support c u d hd
    rw [sector,if_pos rfl]
    exact ⟨hu,store_fits h hb z x⟩
  · rw [sector_norm]
    exact store_norm h z x.val
  rw [sector_pulse]
  unfold u
  rw [store_action h]
  exact hw _

end FourierSchur.ExteriorMask

end
end
