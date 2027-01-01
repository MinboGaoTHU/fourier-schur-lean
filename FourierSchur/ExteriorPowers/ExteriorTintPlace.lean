import FourierSchur.CollectiveSwaps.Seed
import FourierSchur.PulseGeneration.PathSwitch
import FourierSchur.ExteriorPowers.ExteriorDualRow
import FourierSchur.Uniformity.BranchBchRate
import FourierSchur.CollectiveSwaps.RatioLarge
import FourierSchur.ExteriorPowers.ExteriorTintClock
import FourierSchur.ExteriorPowers.ExteriorFlowBinary
import FourierSchur.Hecke.BasisChange
import FourierSchur.CircuitPrimitives.SmallUniformPathUpdate
import FourierSchur.CollectiveSwaps.Outer
import FourierSchur.Interactions.CollectiveSimulation
import FourierSchur.PulseCircuits.Run
import FourierSchur.CollectiveSwaps.One
import FourierSchur.CollectiveSwaps.WideCeiling
import FourierSchur.PulseCircuits.TapePrinted

-- Exterior Tint Place
section

/-! The squared error over the untouched labels can be transferred to
the actual run of a single placed circuit. Distinct labels may carry
arbitrarily different lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops Model Control
open ExteriorHaar (W)
open ShuffleLift (slot slot_run)
open scoped Classical
attribute [local instance 9000] space_complete
variable {k l r g K n m u : ℕ} {q w : Bool} {a : Fin g}

theorem reverse_defect (F : Circuit n) (x y : Space n) :
    ‖run (dagger F) y - x‖ = ‖run F x - y‖ := by
  rw [run_dagger,← (run F).norm_map ((run F).symm y - x),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]

namespace Fiber

def joined (e : Layout n m u) (tag : Fiber k l r q w a → Bits u)
    (X : Fiber k l r q w a → Space m) : Space n :=
  ∑ z, slot e (tag z) (X z)

theorem place_error (e : Layout n m u) {tag : Fiber k l r q w a → Bits u}
    (ht : Function.Injective tag) (F : Circuit m) (x : W k l g r)
    {X Y : Fiber k l r q w a → Space m} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ z, ‖run F (X z) - Y z‖ ≤ δ * ‖read z x‖) :
    ‖run (place e F) (joined e tag X) - joined e tag Y‖ ≤ δ*‖x‖ ∧
    ‖run (dagger (place e F)) (joined e tag Y) - joined e tag X‖ ≤ δ*‖x‖ := by
  rw [reverse_defect,and_self]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mp
  have hsum :
      run (place e F) (joined e tag X) - joined e tag Y =
        ∑ z, slot e (tag z) (run F (X z) - Y z) := by
    simp only [joined,map_sum,slot_run,map_sub,Finset.sum_sub_distrib]
  rw [hsum,ExteriorTint.Masked.branch_norm e ht]
  exact defect (D:=fun z => run F (X z) - Y z) x h

end Fiber
end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Bits
section

/-! Raw bit identity between a row emitted by the gather network and
the alphabet used by the exterior circuit. Padding is explicit, as are
the true count and its binary order. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open Model NandCompiler
open Tableaux (Word)
open BitCircuit (code)
open SmallUniform (digitInput)
open OriginalAlphabet
open scoped Classical
variable {k j d i u n m b p w K : ℕ}

theorem ordered_digits (x : Word k j) :
    code x ∘ RowMove.Field.order k j = code (digitInput x) := by
  rw [RowMove.Field.ordered]
  funext v
  obtain ⟨⟨s,a⟩,rfl⟩ := (OriginalAlphabet.Hot.rows k (Nat.clog 2 j)).surjective v
  rw [RowMove.Field.letter_at]
  exact (LabelRankBits.code_fin (x s) a).symm.trans
    (SchurCode.pack_bit (fun z => code (x z)) s a).symm

theorem digit_pad {x : Word k i} {y : Word k j} {c : Fin d} {z : ℕ}
    (h : Nat.clog 2 d + k*Nat.clog 2 i ≤ n)
    (h' : Nat.clog 2 d + k*Nat.clog 2 j ≤ n)
    (he : i = j) (hc : c.val = z) (hv : ∀ t, (x t).val = (y t).val) :
    PulseSlot.padInput h (join (code c) (code x ∘ RowMove.Field.order k i)) =
    PulseSlot.padInput h' (join (RowMove.Field.label (Nat.clog 2 d) z) (code (digitInput y))) := by
  subst i
  have hxy : x = y := funext fun t => Fin.ext (hv t)
  rw [ordered_digits,hxy,← hc,RowMove.Field.label_fin]

open PulseRoute (bank Source packed bank_some length_exact)
open PulseSparse (Requests)
open PulseSlot.Variable (Frame)
open PulseSlot.Variable.Physical.Masked.Link (source group)
open SiteWidth (Outside)
open OriginalAlphabet.GroupRows (field count bits)
open PulseCompact (OutsideOnly)

theorem active_digits (q : Requests (p+1) m) (hu : PulseRoute.Unique q)
    (a : Fin (2^p)) (i : Fin m) (hi : q i = some (group true a))
    (c : Frame p w K k) (s : Finset (Fin k)) (hs : s.card ≤ b^2)
    (x : Outside s (2*(2^p*2^w))) (hx : OutsideOnly (letters (2^w) a) s x)
    (v : Word s.card (2^w+2^w)) (h : field K m w b ≤ n)
    (h' : count K m + b^2 * Nat.clog 2 (2^w+2^w) ≤ n) :
    let y := source (c.fill (PulseCompact.insert (letters (2^w) a) s x v))
    PulseSlot.padInput h (bits (b:=b) (w:=w) ((bank (b^2) q y).2 i)) =
    PulseSlot.padInput h' (join (RowMove.Field.label (count K m) s.card)
      (code (digitInput (ExteriorMask.extend (b^2) (show 0 < 2^w+2^w by positivity) v)))) := by
  intro y
  have he : (packed (group true a) y).1.card = s.card := (packed_masked a c s x hx v).1
  have hc : ((bank (b^2) q y).2 i).1.val = s.card :=
    (length_exact q hu y i (group true a) hi).trans he
  unfold bits
  refine digit_pad h h' (by rw [pow_succ',two_mul]) hc ?_
  intro j
  rw [bank_some q hu y i (group true a) hi,ExteriorMask.extend]
  by_cases hj : j.val < s.card
  · have hj' : (packed (group true a) y).1.card ≤ b^2 ∧
        j.val < (packed (group true a) y).1.card := by omega
    rw [dif_pos hj',dif_pos hj]
    exact congrArg Fin.val ((packed_masked a c s x hx v).2 ⟨j.val,hj'.2⟩ ⟨j.val,hj⟩ rfl)
  rw [dif_neg (show ¬ ((packed (group true a) y).1.card ≤ b^2 ∧
      j.val < (packed (group true a) y).1.card) by omega),dif_neg hj]

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Join Vac Digits
section

/-! A printer that receives the exponent of a dyadic denominator in
binary. It uses the bit count, so does not need a unary level parameter
or an exponentially large integer among the Fast outputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
variable {W Q f g : ℕ → ℕ}

theorem places_fast (hq : Fast Q) : Fast (fun z => fisherPlaces (2^Q z)) := by
  simp only [fisherPlaces,bits_dyadic]
  exact nplus (nplus hq (fast_const 1)) (fast_const 3)

theorem digit_width (hw : Fast W) (hq : Fast Q) :
    Fast (fun z => fisherDigitWidth (W z) (2^Q z)) :=
  nplus (nplus (fisherRouteWidth_fast hw (fast_const 0))
    (fisherScaleWidth_fast hw (places_fast hq))) (fisherRouteWidth_fast hw hw)

theorem digit_print (hw : Fast W) (hq : Fast Q) (h : ∀ z, 0<W z) :
    Uniform parameters (fun z => fisherDigitWidth (W z) (2^Q z))
      (fun z => fisherDigit (W z) (2^Q z)) := by
  have hd := digit_width hw hq
  have h₁ := widen_uniform (fisherRoute_print hw (fast_const 0) h) hd (fun _ => fisherHeadFit _ _)
  have h₂ := widen_uniform (fisherScale_print hw (places_fast hq) h) hd (fun _ => fisherPeakFit _ _)
  have h₃ := widen_uniform (fisherRoute_print hw hw h) hd (fun _ => fisherTailFit _ _)
  simp only [fisherDigit,dif_pos (h _)]
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append h₁ h₂) (TMAdjoint.uniform_dagger h₃)

theorem tape_width (hw : A2TM.Small f) (hq : Fast g) :
    Fast (fun j => cosetTapeWidth (f j) (2^g j)) := by
  unfold cosetTapeWidth cosetCellWidth cosetAccuracy
  simp only [← pow_add]
  exact cosetParallelWidth_fast hw.binary (A2TMSqrt.power hw)
    (digit_width hw.binary (nplus hw.binary hq))

theorem fisher_width (hw : A2TM.Small f) (hq : Fast g) :
    Fast (fun j => cosetFisherWidth (f j) (2^g j)) :=
  nplus (nplus (cosetReflectWidth_fast hw.binary (A2TMSqrt.power hw))
    (tape_width hw hq)) (fisherSparseWidth_fast hw)

theorem tape_print (hw : A2TM.Small f) (hq : Fast g) (hp : ∀ j, 0<f j) :
    Uniform parameters (fun j => cosetTapeWidth (f j) (2^g j))
      (fun j => cosetTape (f j) (2^g j)) := by
  have ha := nplus hw.binary hq
  have hu := TMPair.unpair.fst
  have hdigit {T : ℕ → ℕ} (ht : Fast T) :
      Uniform parameters (fun j => cosetCellWidth (f (T j)) (2^g (T j)))
        (fun j => fisherDigit (f (T j)) (cosetAccuracy (f (T j)) (2^g (T j)))) := by
    let family (z : ℕ → ℕ) := Uniform parameters
      (fun j => fisherDigitWidth (f (T j)) (z j)) (fun j => fisherDigit (f (T j)) (z j))
    have e : (fun j => cosetAccuracy (f (T j)) (2^g (T j))) =
        (fun j => 2^(f (T j)+g (T j))) := by
      funext j
      exact (pow_add (2:ℕ) _ _).symm
    change family (fun j => cosetAccuracy (f (T j)) (2^g (T j)))
    rw [e]
    exact digit_print (hw.binary.comp ht) (ha.comp ht) (fun j => hp (T j))
  have hwid : Fast (fun j => cosetCellWidth (f j) (2^g j)) := by
    unfold cosetCellWidth cosetAccuracy
    simp only [← pow_add]
    exact digit_width hw.binary ha
  exact cosetParallel_print (U:=fun j => fisherDigit (f j) (cosetAccuracy (f j) (2^g j)))
    hw.binary (A2TMSqrt.power hw) hwid
    (fun _ => fisherDigitFit _ _) (fun j => cosetDigit_nonempty (hp j) _)
    (hdigit hu)

end FourierSchur.ExteriorJoin

end
end

-- Exterior Tint Alternating
section

/-! The local word extracted from a jointly alternating state is
itself alternating. Repeated letters have zero amplitude exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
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
open ExteriorPulse (Order fill sgn weight)
open ExteriorHaar (initial)
open scoped BigOperators
variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]
open ExteriorDual (Orders reshape flatten Rows Long Letters Group Vector supported middle
  arrange arrange_exists permRows sortedRows rowScale rowSign orderAmplitude woven)

def insertOrders (q : Bool) (a : Fin g) (σ : Orders r) : Order (Bool × Fin g) r :=
  fun z => if z.1 = (q,a) then σ z.2 else 1

theorem insert_parity (q : Bool) (a : Fin g) (σ : Orders r) :
    parity (insertOrders q a σ) = ∏ i, rowSign (σ i) := by
  rw [parity,Fintype.prod_prod_type,Finset.prod_eq_single_of_mem (q,a) (Finset.mem_univ _)]
  · simp only [insertOrders,if_true]
    rfl
  intro b _ hb
  simp [insertOrders,hb,sgn]

def reorder (σ : Orders r) (b : Field r) : Field r :=
  flatten (fun i => reshape b i ∘ (σ i).symm)

theorem reorder_at (σ : Orders r) (b : Field r) (i j : Fin r) :
    reorder σ b (finProdFinEquiv (i,j)) =
      b (finProdFinEquiv (i,(σ i).symm j)) := by
  simp only [reorder,flatten,Equiv.symm_apply_apply,Function.comp_apply,reshape]

theorem reorder_setWord (q : Bool) (a : Fin g) (σ : Orders r) (x : Register g r) (b : Field r) :
    setWord x q a (reorder σ b) = reindex (insertOrders q a σ) (setWord x q a b) := by
  refine Prod.ext rfl ?_
  funext ⟨⟨h,i⟩,j⟩
  by_cases he : h = (q,a)
  · subst h
    simp only [setWord,if_true,reorder_at,reindex,Function.comp_apply,siteMap,
      Equiv.coe_fn_mk,insertOrders]
  simp [setWord,he,reindex,siteMap,insertOrders] <;> rfl

def LocalSign (y : Block m r) :=
  ∀ (σ : Orders r) (w : ExteriorDual.Letters m r) (b : Field r),
    y (w,reorder σ b) = (∏ i, rowSign (σ i)) * y (w,b)

theorem slice_sign {v : W k l g r} (h : Alternating v) (q : Bool) (a : Fin g)
    (x : Register g r) (T : Data k l g r m) :
    LocalSign (slice q a x T v) := by
  intro σ w b
  rw [slice_at,reorder_setWord,h,insert_parity,map_smul,Pi.smul_apply,smul_eq_mul,slice_at]

def transposition (c i j : Fin r) : Orders r :=
  fun t => if t = c then Equiv.swap i j else 1

theorem transposition_sign (c i j : Fin r) (h : i ≠ j) :
    (∏ t, rowSign (transposition c i j t)) = -1 := by
  rw [Finset.prod_eq_single_of_mem c (Finset.mem_univ _)]
  · simp [transposition,rowSign,Equiv.Perm.sign_swap h]
  intro d _ hd
  simp [transposition,hd,rowSign]

theorem transposition_eq (c i j : Fin r) (b : Field r) (h : reshape b c i = reshape b c j) :
    reorder (transposition c i j) b = b := by
  funext z
  obtain ⟨⟨t,s⟩,rfl⟩ := (finProdFinEquiv (m:=r) (n:=r)).surjective z
  rw [reorder_at]
  by_cases ht : t = c
  · subst t
    change reshape b c ((transposition c i j c).symm s) = reshape b c s
    simp only [transposition,if_true,Equiv.symm_swap]
    by_cases hi : s = i
    · subst s
      rw [Equiv.swap_apply_left,h]
    by_cases hj : s = j
    · subst s
      rw [Equiv.swap_apply_right,h]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  simp [transposition,ht] <;> rfl

theorem LocalSign.outside {y : Block m r} (h : LocalSign y) (w : ExteriorDual.Letters m r) (b : Field r)
    (hb : b ∉ Set.range (arrange (r:=r))) : y (w,b) = 0 := by
  have he : ¬∀ i, Function.Injective (reshape b i) := by
    intro hi
    obtain ⟨p,hp⟩ := arrange_exists _ hi
    exact hb ⟨p,by rw [arrange,hp,ExteriorDual.flatten_reshape]⟩
  push Not at he
  obtain ⟨c,hc⟩ := he
  unfold Function.Injective at hc
  push Not at hc
  obtain ⟨i,j,hij,hne⟩ := hc
  have hv := h (transposition c i j) w b
  rw [transposition_sign _ _ _ hne,transposition_eq _ _ _ _ hij,neg_one_mul] at hv
  have hz : (2:ℂ)*y (w,b) = 0 := by rw [two_mul,← sub_neg_eq_add,sub_eq_zero]; exact hv
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Slice Bounds
section

/-! The actual routed data on an exterior slice intertwine the collective units with the installed operators, with the dual orientation reversed twice. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops HaarTrace Collective
open ExteriorHaar (W Register localData standardData route routing route_data lettersByGroup group_letter)
open ExteriorFlow (Choice install install_data)
open TransportWords (filtration)
open WordCasimir (vec E V)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {k l g r m L b : ℕ} {M : ℝ} {d : Bool} {v : Choice} {hg : ∃ n : ℕ, g = 2^n}

def active (A : ExteriorHaar.Family k l g r) (a : Fin g) (flip : Bool)
    (i j : Fin (r+r)) : Module.End ℂ (W k l g r) :=
  if flip then -localData A a (finSumFinEquiv.symm j) (finSumFinEquiv.symm i)
  else localData A a (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

theorem active_route (p : HaarPulse.Pulse g r) (a : Fin g) (i j : Fin (r+r)) (x : W k l g r) :
    route k l p (active (ExteriorHaar.movedData k l p.dual p.which p.change)
      a (p.which && p.dual) i j x) =
    localData (standardData k l g r false p.which) a
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) (route k l p x) := by
  unfold active localData
  split
  · rename_i h
    rw [LinearMap.neg_apply,map_neg,← route_data]
    obtain ⟨hw,hd⟩ := Bool.and_eq_true_iff.mp h
    rw [hw,hd,ExteriorHaar.standard_dual,dual,LinearMap.neg_apply,neg_neg]
  · rename_i h
    rw [← route_data]
    have he : standardData k l g r p.dual p.which = standardData k l g r false p.which := by
      unfold standardData HaarPulse.collective
      simp only [Bool.and_false,Bool.eq_false_iff.mpr h]
    rw [he]

def observe (p : HaarPulse.Pulse g r) (a : Fin g) (q : Bool) (z : Register g r)
    (T : Data k l g r m) (w : Field r) : W k l g r →ₗ[ℂ] V m (r+r) :=
  (HaarPair.first w).comp ((slice q a z T).toLinearMap.comp (route k l p))

theorem observe_active {a : Fin g} {p : HaarPulse.Pulse g r}
    {T : Data k l g r m} (ht : Clause a p.which T)
    (q : Bool) (z : Register g r) (w : Field r) (i j : Fin (r+r)) (x : W k l g r) :
    observe p a q z T w (active (ExteriorHaar.movedData k l p.dual p.which p.change)
      a (p.which && p.dual) i j x) = E m i j (observe p a q z T w x) := by
  simp only [observe,LinearMap.comp_apply,ContinuousLinearMap.coe_coe]
  rw [active_route,slice_data ht,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact HaarPair.first_left _ _ _ _

theorem good_slice [NeZero r] (hL : 0 < L) (hM : 0 ≤ M) (hb : (r:ℝ) * M ≤ b)
    (hr : r+r ≤ b) {a : Fin g} {T : Data k l g r m} (ht : Clause a v.1 T)
    (q : Bool) (z : Register g r) {x : W k l g r}
    (hx : (install k l r hg d v).bad (install_data v d) L b M x = 0) :
    let y := slice q a z T (route k l (routing r hg d v) x)
    (∀ w, HaarPair.first w y ∈ filtration m (r+r) b 0) ∧ (y ≠ 0 → m ≤ b^2) := by
  intro y
  let op := install k l r hg d v
  let ha : AdjointUnits op.A := install_data v d
  let P := op.bad ha L b M
  let A := active op.A a (v.1 && d)
  have hc (i j) : Commute P (A i j) := by
    have h (s t) : Commute P (localData op.A a s t) :=
      op.bad_entry ha L b M _ _ ((group_letter a s).trans (group_letter a t).symm)
    unfold A active
    split
    · exact (h _ _).neg_right
    · exact h _ _
  have hA (i) (u : W k l g r) (hu : P u = 0) :
      ‖A i i u‖ ≤ (b:ℝ)*‖u‖ := by
    let j := lettersByGroup g r (a,finSumFinEquiv.symm i)
    have ht := (op.safe_diagonal ha hL hM u hu j).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    unfold A active
    split
    · rw [LinearMap.neg_apply,norm_neg]
      exact ht
    · exact ht
  have hw (w : Field r) : HaarPair.first w y ∈ filtration m (r+r) b 0 :=
    ExteriorSlice.observe_width hc hA (observe (routing r hg d v) a q z T w)
      (observe_active (p:=routing r hg d v) ht q z w) x hx
  refine ⟨hw,fun hy => ?_⟩
  obtain ⟨u,w,hn⟩ : ∃ u w, y (u,w) ≠ 0 := by
    by_contra! hh
    apply hy
    ext ⟨u,w⟩
    exact hh u w
  have h := OriginalAlphabet.length_of_support (w:=b) (hw w) u (by rwa [HaarPair.read_first])
  rw [sq]
  exact h.trans (Nat.mul_le_mul_right b hr)

open ExteriorDual (woven dataWidth Orders orderAmplitude permRows flatten woven_perm total_norm)

theorem woven_dataWidth {y : Block m r} (hw : ∀ w, HaarPair.first w y ∈ filtration m (r+r) b 0)
    {f : ExteriorDual.Vector m r} (he : woven m r f = y) : dataWidth b f := by
  obtain ⟨σ,hσ⟩ : ∃ σ : Orders r, orderAmplitude σ ≠ 0 := by
    by_contra! h
    have hp := total_norm r
    simp [h] at hp
  intro t ht
  let w := flatten (permRows t ht σ)
  have h : HaarPair.first w y = orderAmplitude σ •
      (vec m (r+r)).symm (fun u => f (u,t)) := by
    apply (vec m (r+r)).injective
    rw [HaarPair.read_first,← he,map_smul,LinearEquiv.apply_symm_apply]
    exact funext fun u => woven_perm f u t ht σ
  have hh := Submodule.smul_mem _ (orderAmplitude σ)⁻¹ (hw w)
  rwa [h,inv_smul_smul₀ hσ] at hh

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Recover
section

/-! Recover the full middle-degree vector. The normalization includes
all r independent factorials, also at the degenerate word length. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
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
open ExteriorPulse (Order fill sgn weight)
open ExteriorHaar (initial)
open scoped BigOperators
variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]
open ExteriorDual (Orders reshape flatten Rows Long Letters Group Vector supported middle
  arrange arrange_exists permRows sortedRows rowScale rowSign orderAmplitude woven)

def sortedCoeff (r : ℕ) : ℂ := ∏ _ : Fin r, rowScale r

theorem sortedCoeff_ne (r : ℕ) : sortedCoeff r ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  unfold rowScale
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos_of_pos (by exact_mod_cast Nat.factorial_pos r)).ne')

theorem order_factor (σ : Orders r) :
    orderAmplitude σ = (∏ i, rowSign (σ i)) * sortedCoeff r := by
  rw [orderAmplitude,Finset.prod_mul_distrib,mul_comm]
  rfl

def recover (y : Block m r) : Vector m r :=
  WithLp.toLp 2 fun z => if h : middle z.2 then
    (sortedCoeff r)⁻¹ * y (z.1,flatten (sortedRows z.2 h)) else 0

theorem recover_supported (y : Block m r) : supported (recover y) := by
  intro w z hz
  exact dif_neg hz

theorem reorder_sorted (z : Group r) (hz : middle z) (σ : Orders r) :
    reorder σ (flatten (sortedRows z hz)) = flatten (permRows z hz σ) := by
  simp only [reorder,ExteriorDual.reshape_flatten]
  rfl

theorem recover_woven {y : Block m r} (h : LocalSign y) : woven m r (recover y) = y := by
  apply PiLp.ext
  rintro ⟨w,b⟩
  by_cases hb : b ∈ Set.range (arrange (r:=r))
  · obtain ⟨⟨⟨z,hz⟩,σ⟩,rfl⟩ := hb
    change woven m r (recover y) (w,flatten (permRows z hz σ)) = _
    rw [ExteriorDual.woven_perm,order_factor]
    have he : recover y (w,z) = (sortedCoeff r)⁻¹ * y (w,flatten (sortedRows z hz)) :=
      dif_pos hz
    rw [he,mul_assoc,← mul_assoc (sortedCoeff r),mul_inv_cancel₀ (sortedCoeff_ne r),one_mul]
    have hi := h σ w (flatten (sortedRows z hz))
    rw [reorder_sorted] at hi
    exact hi.symm
  rw [ExteriorDual.woven_outside (recover y) w b hb,h.outside w b hb]

theorem slice_alternating {v : W k l g r} (h : Alternating v) (q : Bool) (a : Fin g)
    (x : Register g r) (T : Data k l g r m) :
    let f := recover (slice q a x T v)
    supported f ∧ slice q a x T v = woven m r f ∧ ‖f‖ = ‖slice q a x T v‖ := by
  intro f
  have he : woven m r f = slice q a x T v := recover_woven (slice_sign h q a x T)
  exact ⟨recover_supported _,he.symm,(ExteriorDual.woven_norm f (recover_supported _)).symm.trans
    (congrArg norm he)⟩

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Tint Prefix
section

/-! The actual prefix of any finite group schedule. Every next row
has the required degree, width, time and exchange orientation. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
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
variable {k l r g n m : ℕ}
open ExteriorPulse (Order fill sgn weight)
open ExteriorHaar (initial)
open scoped BigOperators
variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]
open ExteriorFlow (install install_data Choice)
open ExteriorHaar (route routing rawGroups)
open ExteriorDual (woven supported dataWidth)
open scoped ExteriorHaar
variable {hg : ∃ n : ℕ, g = 2^n} {L b : ℕ} {M : ℝ} {d : Bool} {v : Choice}

theorem Alternating.bad {x : W k l g r} (ha : Alternating x)
    (hg : ∃ n : ℕ, g = 2^n) (d : Bool) (v : Choice) (L b : ℕ) (M : ℝ) :
    Alternating ((install k l r hg d v).bad (install_data v d) L b M x) := by
  let op := install k l r hg d v
  let P := op.bad (install_data v d) L b M
  rw [carry_iff]
  intro σ
  let T : Module.End ℂ (W k l g r) := (carry k l σ).toLinearMap
  have hc (i j : Alphabet g r) : Commute (op.A i j) T := by
    change op.A i j * T = T * op.A i j
    apply LinearMap.ext
    intro y
    change ExteriorHaar.movedData k l d v.1 (ExteriorFlow.mix r hg v) i j (carry k l σ y) =
      carry k l σ (ExteriorHaar.movedData k l d v.1 (ExteriorFlow.mix r hg v) i j y)
    unfold ExteriorHaar.movedData
    exact carry_data σ y _
  have he := DFunLike.congr_fun (op.bad_independent (install_data v d) L b M T hc).eq x
  change P (carry k l σ x) = carry k l σ (P x) at he
  rw [(carry_iff x).mp ha,map_smul] at he
  exact he.symm

theorem Alternating.good {x : W k l g r} (ha : Alternating x)
    (hg : ∃ n : ℕ, g = 2^n) (d : Bool) (v : Choice) (L b : ℕ) (M : ℝ) :
    Alternating (x - (install k l r hg d v).bad (install_data v d) L b M x) := by
  rw [carry_iff]
  intro σ
  rw [map_sub,(carry_iff _).mp ha,(carry_iff _).mp (ha.bad hg d v L b M),smul_sub]

theorem recovered_prefix [NeZero r] (hL : 0 < L) (hM : 0 ≤ M)
    (hb : (r:ℝ) * M ≤ b) (hr : r+r ≤ b) {a : Fin g} {T : Data k l g r m}
    (ht : Clause a v.1 T) (z : Register g r) {x : W k l g r}
    (ha : Alternating x) (hx : (install k l r hg d v).bad (install_data v d) L b M x = 0)
    (G : List (Fin g)) (t : ℝ) :
    let y := rawGroups k l r d v G t (route k l (routing r hg d v) x)
    let j := slice v.2.1 a z T y
    let f := recover j
    supported f ∧ dataWidth b f ∧ (j ≠ 0 → m ≤ b^2) ∧
    j = woven m r f ∧ ‖f‖ = ‖j‖ ∧
    slice v.2.1 a z T (ExteriorFlow.phase (standardHamilton k l r d v.1 v.2.1 a) (-t) y) =
      woven m r (ExteriorDual.pulse m r (v.1 && d) t f) := by
  intro y j f
  have hy : Alternating y := (ha.basis _).groups d v G t
  obtain ⟨hf,he,hn⟩ := slice_alternating hy v.2.1 a z T
  have hj : (∀ w, HaarPair.first w j ∈ TransportWords.filtration m (r+r) b 0) ∧
      (j ≠ 0 → m ≤ b^2) := by
    obtain ⟨x',hx',he'⟩ := good_prefix hx G t
    unfold j y
    rw [he']
    exact good_slice hL hM hb hr ht v.2.1 z hx'
  exact ⟨hf,woven_dataWidth hj.1 he.symm,hj.2,he,hn,slice_woven ht v.2.1 z d y t f he⟩

end FourierSchur.ExteriorTint.Local

end
end

-- Main Swap Ratio
section

/-! All bounded-ratio slots, even across the sparse/dense device
boundary, can be run and printed with an empty swap transcript. The
precision is exactly the clock of Algorithm 5.1. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Ratio
open Model QueryPhysical
open PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Digit (request polynomial_rates charge)
open PulseSlot.Variable.Physical.Digit.Unified
open Query.Wire (nativeWorks sites sites_fast height height_fast ambient ambient_fast unpack_key)
open RecursionNode (dial digitalTolerance)
open Direct (rawKey)
open EffectiveLibraryBits
open SmallUniform (nprod npow)
variable {K D j t L N k : ℕ}

def small (k q : ℕ) : Bool :=
  decide (sites q ≤ ambient q * height q ^ k)

theorem small_fast (k : ℕ) : Fast (small k) :=
  by
    have h := EffectiveLibraryBinary.nat_le.comp
      (Query.Wire.sites_fast.pair (nprod Query.Wire.ambient_fast (npow Query.Wire.height_fast k)))
    unfold small
    exact h

theorem branch (hN : 1 ≤ L) (hK : 0 < K) (hj : j ≤ D) (k : ℕ) :
    small k (rawKey L K j D) = decide (K ≤ D*(L^2)^k) := by
  obtain ⟨e₁,e₂,e₃,_⟩ := unpack_key (D:=D) (Nat.one_le_pow 2 _ hN) hK hj
  unfold small rawKey
  rw [e₁,e₂,e₃]

def Works (V : ℕ → Σ n, Circuit n) (k t L₀ : ℕ) :=
  ∀ L ≥ L₀, ∀ K j D : ℕ, 0 < K → 0 < j → j ≤ D →
    (K:ℝ) ≤ Real.exp L → (D:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) → K ≤ D*(L^2)^k →
    let F := V (rawKey L K j D)
    F.1 + F.2.length + (dagger F.2).length ≤ K*((L^2)^t) ∧
    nativeWorks F.2 (dial L) K j D (digitalTolerance L)

theorem relax {n p : ℕ} {F : Circuit n} {ε δ : ℝ}
    (h : nativeWorks F p K j D ε) (hε : ε ≤ δ) : nativeWorks F p K j D δ := by
  obtain ⟨h,act⟩ := h
  refine ⟨h,?_⟩
  intro x y hxy
  obtain ⟨hx,hy⟩ := act _ _ hxy
  exact ⟨hx.trans (mul_le_mul_of_nonneg_right hε (norm_nonneg x)),
    hy.trans (mul_le_mul_of_nonneg_right hε (norm_nonneg y))⟩

theorem build (k : ℕ) :
    ∃ (V : ℕ → Σ n, Circuit n) (t L₀ : ℕ), Generated V ∧ 2 ≤ t ∧ Works V k t L₀ := by
  obtain ⟨V,G,R,h,_⟩ := ready_supply (A:=1) zero_le_one 10
  obtain ⟨b,t,ht,hb⟩ := polynomial_rates (G+2*(G+G*R)) 0
  obtain ⟨c,_,hc⟩ := h.wide growth_one
  refine ⟨V,k*3+t,max b c,h.generated,ht.trans (Nat.le_add_left _ _),?_⟩
  intro L hl K j D hk hj hj' he hd hr F
  let N := L^2
  have hn : L ≤ N := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) L
  have hm : max b c ≤ N := hl.trans hn
  obtain ⟨hn₁,hP,_⟩ := hb N ((le_max_left b c).trans hm)
  obtain ⟨_,_,_,_,hcert⟩ := hc N ((le_max_right b c).trans hm)
  have cert := hcert K D (hj.trans_le hj') hd (he.trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr hn)))
  have hp := cert.total (Nat.one_le_pow k N hn₁) hr hk le_rfl hj'
  have ha := (cert.records K j hk le_rfl hj').1
  refine ⟨hp.trans (Nat.mul_le_mul_left K ?_),relax ha (charge 1 10 N)⟩
  rw [pow_add,pow_mul]
  exact Nat.mul_le_mul_left _ hP

theorem ordinary {V : ℕ → Σ n, Circuit n} {L₀ : ℕ} (h : Works V k t L₀)
    (hl : L₀ ≤ L) (hk : 0 < K) (hj : 0 < j) (hj' : j ≤ D)
    (he : (K:ℝ) ≤ Real.exp L) (hd : (D:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ))
    (hr : K ≤ D*(L^2)^k) (lib : Library) :
    let F := V (rawKey L K j D)
    nativeWorks F.2 (dial L) K j D (digitalTolerance L) ∧
    ∃ g ≤ K*((L^2)^t), Billed lib F.2 g [] ∧ Billed lib (dagger F.2) g [] := by
  intro F
  obtain ⟨hs,ha⟩ := h _ hl K j D hk hj hj' he hd hr
  refine ⟨ha,F.2.length,(Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hs),
    .gates _,?_⟩
  simpa only [dagger_cost] using Billed.gates (lib:=lib) (dagger F.2)

end FourierSchur.MainSwap.Ratio

end
end

-- Exterior Flow Widen Route
section

/-! Swap the two clock positions by a layout. Masks, words and workspace are shared. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 4600
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Pad
open Model (Bits Circuit Layout dagger)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast fast_const)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open Control (flat nest promote pack pack_promote pack_nest place)
open GridFlagAux (turn pack_turn)
open NandCompiler (join)
open Dock (Printed flat_printed)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open SmallUniform (widen widen_uniform index_fast)
open TMAdjoint (uniform_append uniform_dagger)
variable {p q d m n K b : ℕ}

def lanes (p q d m n : ℕ) : Layout (p+d+m+(q+n)) (q+d+m+n) p :=
  let base := nest (turn (flat (p+d+m) (q+n))) (flat q n)
  let line := nest (turn (flat n (p+d+m))) (nest (flat (p+d) m) (turn (flat p d)))
  let read := promote base line
  let data := promote read (nest (flat (p+m) n) (turn (flat p m)))
  promote data (turn (flat p n))

theorem positions (x : Bits p) (y : Bits q) (u : Bits d) (v : Bits m) (t : Bits n) :
    pack (lanes p q d m n) x (join (join (join y u) v) t) =
      join (join (join x u) v) (join y t) := by
  change pack _ _ (pack (flat (q+d+m) n) t
    (pack (flat (q+d) m) v (pack (flat q d) u y))) = _
  dsimp only [lanes]
  simp only [pack_promote,pack_turn,pack_nest]
  rfl

variable {P Q D M N H B : ℕ → ℕ}

theorem lanes_print (hp : Fast P) (hq : Fast Q) (hd : Fast D) (hm : Fast M) (hn : Fast N) :
    Printed (fun z => lanes (P z) (Q z) (D z) (M z) (N z)) := by
  let R := fun z => P z + D z + M z
  have hr : Fast R := fadd (fadd hp hd) hm
  have hb := (flat_printed hr (fun z => Q z + N z)).flip.restrict (flat_printed hq N) hn
  have hu := (flat_printed (fadd hp hd) M).restrict (flat_printed hp D).flip hp
  have hl := (flat_printed hn R).flip.restrict hu (fadd hp hm)
  have hv := (flat_printed (fadd hp hm) N).restrict (flat_printed hp M).flip hp
  exact (((hb.extend hl hq).extend hv (fadd hq hd))).extend
    (flat_printed hp N).flip (fadd (fadd hq hd) hm)

def front (p q K b n : ℕ) :=
  load p q (1+(K+K)*1) ((K+K)*Nat.clog 2 b) n

def lines (p q K b n : ℕ) :=
  lanes (2*p+4) (2*q+4) (1+(K+K)*1) ((K+K)*Nat.clog 2 b) n

def space (p q K b n : ℕ) := nativeWidth p K b + (2*q+4+n)

def useWide (p q K b : ℕ) (F : Circuit n) : Circuit (space p q K b n) :=
  front p q K b n ++ place (lines p q K b n) (widen (Nat.le_add_left n (nativeWidth q K b)) F)
    ++ dagger (front p q K b n)

theorem generated {F : ∀ z, Circuit (N z)}
    (hp : Fast P) (hq : Fast Q) (hh : Fast H) (hb : Fast B) (hn : Fast N)
    (hf : Uniform parameters N F) :
    let R := fun z => space (P z) (Q z) (H z) (B z) (N z)
    let U := fun z => useWide (P z) (Q z) (H z) (B z) (F z)
    Fast R ∧ Uniform parameters R U ∧ Uniform parameters R (fun z => dagger (U z)) := by
  intro R U
  have hd := fadd (fast_const 1) (fmul (fadd hh hh) (fast_const 1))
  have hm := fmul (fadd hh hh) (index_fast.comp hb)
  have hP := fadd (fmul (fast_const 2) hp) (fast_const 4)
  have hQ := fadd (fmul (fast_const 2) hq) (fast_const 4)
  have hr : Fast R := fadd (fadd (fadd hP hd) hm) (fadd hQ hn)
  have hw := widen_uniform hf (fadd (fadd (fadd hQ hd) hm) hn)
    (fun z => Nat.le_add_left (N z) (nativeWidth (Q z) (H z) (B z)))
  have hbody := (lanes_print hP hQ hd hm hn).uniform hr hw
  have hfront := print_load hp hq hd hm hn
  have hu : Uniform parameters R U :=
    uniform_append (uniform_append hfront hbody) (uniform_dagger hfront)
  exact ⟨hr,hu,uniform_dagger hu⟩

end FourierSchur.ExteriorFlow.Exchange.Pad

end
end

-- Exterior Flow Sparse Whole
section

/-! I.1 at bounded K/D. The actual 7.1 circuit already costs K times
a polynomial here. Charge every gate as ordinary, with an empty list
of collective swaps. This covers the whole sparse regime, all masks,
both interactions, real retained times, and arbitrary reference systems. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1550
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open Model (Circuit dagger dagger_cost)
open QueryPhysical (Library Billed)
open EffectiveLibraryBits (Fast)
open PulseSlot.Variable.Physical.Digit (request floorLevel)
open PulseSlot.Variable.Physical.Digit.Unified
open HaarFinalParam (power bits cut cut_size)
open PaddedPhysical (countPower)
attribute [local instance] QueryPhysical.finiteBits

def Plain.{u} (V : Σ n, Circuit n) (b K j D e L : ℕ) (A : ℝ) : Prop :=
  V.1 + V.2.length + (dagger V.2).length ≤ K*L^e ∧
  (∀ lib : Library, Billed lib V.2 V.2.length [] ∧ Billed lib (dagger V.2) V.2.length []) ∧
  RealAction.{u} V.2 b K j D (Real.exp (-A*L))

theorem bounded_ratio (A C : ℝ) (r k : ℕ) (hA : 0 < A) :
    ∃ (V : ℕ → Σ n, Circuit n) (L₀ e : ℕ), Generated V ∧
      (∀ H S D₀ J : ℕ → ℕ, Fast H → Fast S → Fast D₀ → Fast J →
        Generated (fun i => V (request (scale C*H i) (S i) (D₀ i) (J i)))) ∧
      ∀ L K j D : ℕ, L₀ ≤ L → 0 < K → 0 < j → j ≤ D →
        (K:ℝ) ≤ Real.exp (C*L) → (D:ℝ) ≤ Real.exp (C*L) →
        K ≤ D*(scale C*L)^k →
        Plain (V (request (scale C*L) K D j)) (bitsAt A r (scale C)*L) K j D e L A := by
  let a := max 1 (power countPower:ℝ)
  have ha : (power countPower:ℝ) ≤ a := le_max_right _ _
  have ha' : 1 ≤ a := le_max_left _ _
  obtain ⟨V,G,R,L₀,_,hp,hw,hh⟩ := proposition_7_1 A C r hA ha ha'
  obtain ⟨L₁,t,ht⟩ := scale_cost (G+2*(G+G*R)) (scale C)
  refine ⟨V,max L₀ (max L₁ (max (floorLevel A r a) (scale C))),2*k*3+t,hp.generated,hw,?_⟩
  intro L K j D hl hk hj hjd hK hD hratio
  obtain ⟨hl₀,h₀⟩ := max_le_iff.mp hl
  obtain ⟨hl₁,hfl,hsc⟩ := And.imp_right max_le_iff.mp (max_le_iff.mp h₀)
  obtain ⟨hb,_,_,herr⟩ := hh L K j D hl₀ hk hj hjd hK hD
  let N := scale C*L
  have hn : 1 ≤ N := (Nat.succ_pos _).trans_le (hsc.trans (scale_level C L))
  have hex : Real.exp (C*L) ≤ Real.exp (a*N) :=
    (scale_exponent C L).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg N)))
  have hr : Range A r a N K D :=
    ⟨hfl.trans (scale_level C L),hj.trans_le hjd,hD.trans hex,hK.trans hex⟩
  have hc := (hp.certify K D N hr).total (Nat.one_le_pow k N hn) hratio hk le_rfl hjd
  have hd : N ≤ L^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hsc
  refine ⟨hc.trans (Nat.mul_le_mul_left K ?_),?_,?_⟩
  · rw [pow_add,pow_mul,pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left hd k) 3) (ht L hl₁)
  · intro lib
    refine ⟨.gates _,?_⟩
    simpa only [dagger_cost] using Billed.gates (lib:=lib)
      (dagger (V (request (scale C*L) K D j)).2)
  · rw [← hb]
    exact herr

theorem sparse_ratio {L K D : ℕ} (hl : 240 ≤ L) (hd : 1 ≤ D)
    (hk : K ≤ 2^bits L countPower D) : K ≤ D*L^(countPower+5) := by
  let m := max D (4*cut L countPower)
  have hm : 1 ≤ m := hd.trans (le_max_left _ _)
  have h₁ : K ≤ 2*m := hk.trans (Moments.dyadic_upper hm)
  have h₂ : m ≤ D*L^(countPower+4) := by
    apply max_le
    · exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ L (by omega))
    have h := cut_size hl countPower
    exact (show 4*cut L countPower ≤ L^(countPower+4) by omega).trans
      (Nat.le_mul_of_pos_left _ hd)
  rw [pow_succ,← mul_assoc,mul_comm _ L]
  exact h₁.trans (Nat.mul_le_mul (by omega) h₂)

theorem sparse_whole (A C : ℝ) (r : ℕ) (hA : 0 < A) :
    ∃ (V : ℕ → Σ n, Circuit n) (L₀ e : ℕ), Generated V ∧
      (∀ H S D₀ J : ℕ → ℕ, Fast H → Fast S → Fast D₀ → Fast J →
        Generated (fun i => V (request (scale C*H i) (S i) (D₀ i) (J i)))) ∧
      ∀ L K j D : ℕ, L₀ ≤ L → 0 < K → 0 < j → j ≤ D →
        (K:ℝ) ≤ Real.exp (C*L) → (D:ℝ) ≤ Real.exp (C*L) →
        K ≤ 2^bits (scale C*L) countPower D →
        Plain (V (request (scale C*L) K D j)) (bitsAt A r (scale C)*L) K j D e L A := by
  obtain ⟨V,L₀,e,hg,hw,h⟩ := bounded_ratio A C r (countPower+5) hA
  refine ⟨V,max L₀ 240,e,hg,hw,?_⟩
  intro L K j D hl hk hj hjd hK hD hs
  obtain ⟨hl',h₀⟩ := max_le_iff.mp hl
  exact h L K j D hl' hk hj hjd hK hD
    (sparse_ratio (h₀.trans (scale_level C L)) (hj.trans_le hjd) hs)

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Flow Widen State
section

/-! Exact embedding of a coherent section with both masks intact. -/
set_option autoImplicit false
set_option maxHeartbeats 1420000
set_option maxRecDepth 6100
set_option synthInstance.maxHeartbeats 255000
set_option synthInstance.maxSize 1500
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Pad
open Model (Bits clean run)
open ElementaryFixed (W val quant)
open BitCircuit (code)
open Tableaux (Word)
open NandCompiler (ket clean_ket)
open ShuffleLift (slot slot_ket)
open QueryPhysical (Controls Sections Supported digital pulse)
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState nativeWidth)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {p q K b : ℕ} {v : Sections p K b} {w : W p}

def On (w : W p) (v : Sections p K b) := ∀ c, v c ≠ 0 → w = c.1

def liftAt (q : ℕ) (w : W p) (v : Sections p K b) : Sections q K b :=
  fun c => if CTwoPackFixed.promote q w = c.1 then v (w,c.2) else 0

theorem lift_on (q : ℕ) (w : W p) (v : Sections p K b) :
    On (CTwoPackFixed.promote q w) (liftAt q w v) := by
  intro c hc
  by_contra h
  exact hc (if_neg h)

theorem lift_live {c : Controls q K} (h : liftAt q w v c ≠ 0) : v (w,c.2) ≠ 0 := by
  rwa [liftAt,if_pos (lift_on q w v c h)] at h

theorem lift_supported (hp : p ≤ q) (w : W p) (hv : QueryPhysical.Supported b v) :
    QueryPhysical.Supported b (liftAt q w v) := by
  intro c hc
  have he := lift_on q w v c hc
  have hs := hv (w,c.2) (lift_live hc)
  refine ⟨?_,?_⟩
  · rw [← he,CTwoPackFixed.val_promote hp]
    exact hs.1
  · rw [liftAt,if_pos he]
    exact hs.2

theorem lift_clock (hp : p ≤ q)
    (hs : ∀ c, v c ≠ 0 → c.2.1 = false) :
    ∀ c, liftAt q w v c ≠ 0 → c.2.1 = false ∧ quant q (val w) = c.1 := by
  intro c hc
  refine ⟨hs _ (lift_live hc),?_⟩
  rw [← lift_on q w v c hc,← CTwoPackFixed.val_promote hp w,PulseSlot.Signed.quant_exact]

theorem On.evolve (h : On w v) : On w (pulse b digital v) := by
  intro c hc
  exact h c fun hz => hc (by simp [pulse,hz])

theorem lift_step (q : ℕ) (w : W p) (v : Sections p K b) :
    liftAt q w (pulse b digital v) = pulse b (fun _ => val w) (liftAt q w v) := by
  funext c
  by_cases h : CTwoPackFixed.promote q w = c.1
  · simp only [pulse,liftAt,if_pos h]
    rfl
  · simp only [pulse,liftAt,if_neg h,map_zero]

theorem slices (h : On w v) :
    nativeState v =
      ∑ s : Bool, ∑ x : Bits K, ∑ y : Bits K, ∑ z : Tableaux.Word (K+K) b,
        v (w,s,x,y) z • ket (nativeCode (w,s,x,y) z) := by
  simp only [nativeState,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
  intro a _ ha
  have he (s : Bool) (x y : Bits K) : v (a,s,x,y) = 0 := by
    by_contra hz
    exact ha (h _ hz).symm
  simp [he]

theorem insert (q n : ℕ) (h : On w v) :
    Model.run (front p q K b n) (clean _ (2*q+4+n) (nativeState v)) =
      slot (lines p q K b n) (code w)
        (clean _ n (nativeState (liftAt q w v))) := by
  let a := (Model.run (front p q K b n)).toLinearIsometry.comp
    (clean (nativeWidth p K b) (2*q+4+n))
  let c := (slot (lines p q K b n) (code w)).comp (clean (nativeWidth q K b) n)
  change a (nativeState v) = c (nativeState (liftAt q w v))
  rewrite [slices h,slices (lift_on q w v)]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  have he : liftAt q w v (CTwoPackFixed.promote q w,s,x,y) = v (w,s,x,y) := if_pos rfl
  rewrite [he]
  refine congrArg (fun u : Model.Space (nativeWidth p K b + (2*q+4+n)) => v (w,s,x,y) z • u) ?_
  let u : Bits (1+(K+K)*1) := NandCompiler.join (code s)
    (PulseSlot.Variable.Physical.Query.Wire.masksAt (w,s,x,y))
  let r := PulseSlot.Variable.Physical.Query.Wire.fields (K:=K) z
  let t := NandCompiler.join (NandCompiler.join (code w) u) r
  let j := code (CTwoPackFixed.promote q w)
  let t' := NandCompiler.join (NandCompiler.join j u) r
  have ha := congrArg (Model.run (front p q K b n)) (clean_ket t (2*q+4+n))
  have hc := congrArg (slot (lines p q K b n) (code w)) (clean_ket t' n)
  have hs := slot_ket (lines p q K b n) (code w) (NandCompiler.join t' (NandCompiler.zeros n))
  have ht := congrArg ket (positions (code w) j u r (NandCompiler.zeros n))
  exact (ha.trans (load_run w u r q n)).trans ((hc.trans hs).trans ht).symm

theorem same_norm (q : ℕ) (h : On w v) :
    ‖nativeState (liftAt q w v)‖ = ‖nativeState v‖ := by
  have he := congrArg norm (insert q 0 h)
  erw [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,LinearIsometry.norm_map,LinearIsometry.norm_map] at he
  exact he.symm

end FourierSchur.ExteriorFlow.Exchange.Pad

end
end

-- Main Swap Safe
section

/-! Zero-width input keys lie outside the swap promise. Replacing them
by a fixed legal key gives a positive-width uniform printer on all inputs. -/
set_option autoImplicit false
set_option maxRecDepth 5600
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.MainSwap
open Model EffectiveLibraryBits SmallUniform A2TM
open SmallEraseTM (parameters)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorJoin (SwapAction)
variable {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)} {p C : ℝ} {d : ℕ}

theorem Whole.positive (h : Whole p C d D) {a t : ℕ}
    (ha : 1 ≤ a) (ht : 1 ≤ t) (he : (a:ℝ) ≤ Real.exp t) :
    1 ≤ w (Nat.pair a t) := by
  obtain ⟨hw,_⟩ := (h a t ha ht he).2
  unfold nativeWidth at hw
  omega

theorem positive_book (hp : 2 ≤ p) (hyp : Hypothesis p) :
    ∃ (C : ℝ) (d : ℕ) (w : ℕ → ℕ) (D : ∀ z, Circuit (w z)),
      0 < C ∧ Fast w ∧ (∀ z, 1 ≤ w z) ∧ Generation.Uniform parameters w D ∧
      Generation.Uniform parameters w (fun z => dagger (D z)) ∧ Whole p C d D := by
  obtain ⟨C,d,w,D,hC,hw,hf,_,h⟩ := whole_book hp hyp
  have h₁ : 1 ≤ w (Nat.pair 1 1) :=
    h.positive le_rfl le_rfl (by norm_num)
  obtain ⟨hw',hpos,hf',hr'⟩ := ensure_print hw h₁ hf
  refine ⟨C,d,_,_,hC,hw',hpos,hf',hr',?_⟩
  intro a t ha ht he
  have hj : ensure w (Nat.pair a t) = Nat.pair a t :=
    if_neg (ne_of_gt (h.positive ha ht he))
  let Works (i : ℕ) := ((D i).length:ℝ) ≤ price p C d a t ∧
    SwapAction (D i) (32*t) (a^2) a (Real.exp (-(t:ℝ)))
  exact Eq.mpr (congrArg Works hj) (h a t ha ht he)

theorem cube_action (h : Whole p C d D) {L b : ℕ}
    (hl : 1 ≤ L) (hb : 1 ≤ b) (he : (b:ℝ) ≤ Real.exp ((L^3:ℕ):ℝ)) :
    ((D (cubeKey L b)).length:ℝ) ≤ (b:ℝ)^p * (C*(L:ℝ)^(3*d)) ∧
    SwapAction (D (cubeKey L b)) (32*L^3) (b*b) b (Real.exp (-((L^3:ℕ):ℝ))) := by
  obtain ⟨hg,ha⟩ := h b (L^3) hb (Nat.one_le_pow 3 L hl) he
  rw [price,Nat.cast_pow,← pow_mul] at hg
  rw [← sq b]
  exact ⟨hg,ha⟩

end FourierSchur.MainSwap

end
end

-- Exterior Flow Charges
section

/-! Each addressed call pays for its own physical embedding.  Device
repetitions are preserved, also when their addresses coincide. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open Model QueryPhysical PulseSlot.Visit MainSwap
open DigitalPulse.Edge.Guard (Trace inverted)
variable {W : ℕ → ℕ} {D : ∀ z, Circuit (W z)}
  {b m M h e τ p q j c K L R n t T w : ℕ} {A a : ℝ}

theorem trace_bill {S : Circuit n} (ht : 1 ≤ t) (hT : t ≤ T)
    (hw : 1 ≤ w) (he : (w:ℝ) ≤ Real.exp t)
    (hs : Trace (D (Nat.pair w t)) S j)
    (hf : S.length = q + j*(D (Nat.pair w t)).length) :
    Billed (library D T R) S q (List.replicate j w) ∧
      Billed (library D T R) (dagger S) q (List.replicate j w) := by
  let F := D (Nat.pair w t)
  have hu : Tiles F 0 F 1 0 := .one .base
  obtain ⟨r,hr,hg⟩ := subtrace hu hs
  rw [Nat.mul_one,Nat.mul_zero,Nat.add_zero] at hr
  have eq : r = q := Nat.add_right_cancel (hg.symm.trans hf)
  subst r
  exact ⟨parts_paid (fun h => ⟨t,hT,ht,hw,he,0,Nat.zero_le _,rfl,.inl h⟩) hr,
    parts_paid (fun h => ⟨t,hT,ht,hw,he,0,Nat.zero_le _,rfl,.inr h⟩) (tiles_dagger hr)⟩

theorem swap_book (A a : ℝ) (R : ℕ) (hL : 240 ≤ L)
    (layout : Layout M (e+(2*p+4)+b+m) h)
    (address : ℕ → Fin (τ+2) → Fin e) (U : ℕ → Circuit (2*p+4+b+m))
    (ht : 1 ≤ t) (hw : 1 ≤ w) (he : (w:ℝ) ≤ Real.exp t)
    (hs : ∀ i < OriginalAlphabet.PulseAddress.total L, Trace (D (Nat.pair w t)) (U i) j)
    (hu : ∀ i < OriginalAlphabet.PulseAddress.total L, (U i).length ≤ q+j*(D (Nat.pair w t)).length)
    (hcost : q+2*(2*p+4) ≤ K*L^c) (harea : j*w^2 ≤ K*L^c) :
    let S := segment A a L layout address U
    let J := pulses A a L*j
    let bill := List.replicate J w
    let B := K*L^(roundsExponent A a+c)
    squares bill ≤ B ∧ (∀ i ∈ bill, i = w) ∧
      ∃ fee ≤ B, Billed (library D t R) S fee bill ∧ Billed (library D t R) (dagger S) fee bill ∧
        S.length = fee+J*(D (Nat.pair w t)).length := by
  intro S J bill B
  obtain ⟨hs',_,hc,f,hf,hl,_⟩ := segment_invoice A a L layout address U _
    hL hs hu hcost harea
  have hb := trace_bill (R:=R) ht le_rfl hw he hs' hl
  exact ⟨(parts_weight J w).trans_le hc,fun i hi => (List.mem_replicate.mp hi).2,
    f,hf,hb.1,hb.2,hl⟩

end FourierSchur.ExteriorFlow.Program

end
end
