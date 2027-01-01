import FourierSchur.Uniformity.GridOffset
import FourierSchur.Recursion.RecursiveTransformFrontOrder
import FourierSchur.Uniformity.AlphabetSupport
import FourierSchur.Encodings.RectCreateRoute
import FourierSchur.PulseCircuits.WireRows
import FourierSchur.Foundations.PulseOperations
import FourierSchur.AlphabetCircuits.ScheduleTM
import FourierSchur.AlphabetCircuits.GridSurround
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import FourierSchur.AlphabetCircuits.ClockFan
import FourierSchur.SparsePulses.SampleFull
import FourierSchur.CircuitPrimitives.CountPhase
import FourierSchur.CircuitPrimitives.PulseCompactPhysical
import FourierSchur.RowOperations.RowHalvingPaidAssembly

-- Exterior Compress Order
section

/-! Stable sorting of one injective exterior row interleaved with one delimiter per mode. -/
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

abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)

def Stable (f : Fin m → ℕ) (σ : Perm m) : Prop :=
  (∀ i j, i ≤ j → f (σ i) ≤ f (σ j)) ∧
    (∀ i j, i ≤ j → f (σ i) = f (σ j) → σ i ≤ σ j)

theorem describe {x : RoutingRecord.Data a b m} (hx : RecordInputs v x X Y)
    (h : Runs z (stableCost m a b) (stableRows z m a b X Y) v) :
    ∃ σ, StableValues v x σ (stableBank z m a b X Y) ∧ Stable (fun i => (x i).1.val) σ := by
  obtain ⟨σ,_,hσ,ho,hs⟩ := stable_output hx h
  exact ⟨σ,hσ,ho,fun i j hij he => hs i j hij (Fin.ext he)⟩

theorem strict_id {f : Fin m → Fin m} (hf : StrictMono f) (i : Fin m) : f i = i := by
  let p : Perm m := Equiv.ofBijective f (⟨hf.injective,Finite.surjective_of_injective hf.injective⟩)
  have h : p = 1 := (Equiv.Perm.monotone_iff p).mp hf.monotone
  exact congrArg (fun e : Perm m => e i) h

abbrev Row (n d : ℕ) := Fin n → Fin d
def addr (w : Row n d) (i : Fin (n+d)) : ℕ :=
  if h : i.val < n then (w ⟨i.val,h⟩).val else i.val-n
def flag (n : ℕ) (i : ℕ) := if i < n then 1 else 0
def rank (d : ℕ) (π : Perm n) (i : Fin (n+d)) : Fin (n+d) :=
  if h : i.val < n then ⟨d + (π.symm ⟨i.val,h⟩).val,by omega⟩ else ⟨i.val-n,by omega⟩

theorem rank_inj (d : ℕ) (π : Perm n) : Function.Injective (rank d π) := by
  intro i j he
  have h := congrArg Fin.val he
  unfold rank at h
  split at h <;> split at h <;> dsimp only at h
  · exact Fin.ext (congrArg (@Fin.val n) (π.symm.injective (Fin.ext (Nat.add_left_cancel h))))
  all_goals omega

theorem composite (x : Row n d) (hx : StrictMono x) (π : Perm n)
    (σ τ : Perm (n+d)) (hs : Stable (addr (x ∘ π.symm)) σ)
    (ht : Stable (fun i => flag n (σ i).val) τ) (i : Fin (n+d)) :
    rank d π (σ (τ i)) = i := by
  have hm : Monotone (rank d π ∘ σ ∘ τ) := by
    intro u w huw
    have ho := ht.1 u w huw
    have he := ht.2 u w huw
    simp only [Function.comp_apply]
    by_cases hu : (σ (τ u)).val < n <;> by_cases hw : (σ (τ w)).val < n
    · have h := hs.1 _ _ (he (by simp [flag,hu,hw]))
      simp only [addr,hu,hw,dif_pos,Function.comp_apply] at h
      simp only [rank,hu,hw,dif_pos]
      exact Nat.add_le_add_left (show _ ≤ _ from hx.le_iff_le.mp h) _
    · simp [flag,hu,hw] at ho
    · simp only [rank,hu,hw,dif_pos,dite_false,Fin.mk_le_mk]
      omega
    · have h := hs.1 _ _ (he (by simp [flag,hu,hw]))
      simp only [addr,hu,hw,dite_false] at h
      simpa only [rank,hu,hw,dite_false,Fin.mk_le_mk] using h
  exact strict_id (hm.strictMono_of_injective
    ((rank_inj d π).comp (σ.injective.comp τ.injective))) i

theorem split_sorted (x : Row n d) (hx : StrictMono x) (π : Perm n)
    (σ τ : Perm (n+d)) (hs : Stable (addr (x ∘ π.symm)) σ)
    (ht : Stable (fun i => flag n (σ i).val) τ) :
    (∀ i : Fin d, (σ (τ ⟨i.val,by omega⟩)).val = n+i.val) ∧
    (∀ j : Fin n, (σ (τ ⟨d+j.val,by omega⟩)).val = (π j).val) := by
  have hh := composite x hx π σ τ hs ht
  constructor
  · intro i
    apply congrArg Fin.val (rank_inj d π (show rank d π _ = rank d π ⟨n+i.val,by omega⟩ from ?_))
    rw [hh]
    simp [rank]
  · intro j
    apply congrArg Fin.val (rank_inj d π (show rank d π _ = rank d π ⟨(π j).val,by omega⟩ from ?_))
    rw [hh]
    simp [rank]

end FourierSchur.ExteriorCompress

end
end

-- Exterior Compress Marker
section

/-! A delimiter has an occupied predecessor exactly on the support of the word. -/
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

variable {σ : Perm (n+d)} {w : Row n d}

def prev (n : ℕ) {m : ℕ} (σ : Perm m) (i : Fin m) :=
  if i.val = 0 then 0 else flag n (σ ⟨i.val-1,by omega⟩).val

def present (x : Row n d) (i : Fin d) := decide (∃ j, x j = i)

theorem precedes (hs : Stable (addr w) σ) {i j : Fin (n+d)}
    (h : addr w i < addr w j ∨ (addr w i = addr w j ∧ i<j)) :
    σ.symm i < σ.symm j := by
  by_contra! e
  have h₁ := hs.1 _ _ e
  have h₂ := hs.2 _ _ e
  simp only [Equiv.apply_symm_apply] at h₁ h₂
  rcases h with h | ⟨h,h'⟩
  · exact h₁.not_gt h
  exact h'.not_ge (h₂ h.symm)

theorem next (hw : Function.Injective w) (hs : Stable (addr w) σ) (j : Fin n) :
    (σ.symm ⟨n+(w j).val,by omega⟩).val = (σ.symm ⟨j.val,by omega⟩).val+1 := by
  let i : Fin (n+d) := ⟨j.val,by omega⟩
  let k : Fin (n+d) := ⟨n+(w j).val,by omega⟩
  have hi : addr w i = (w j).val := by simp [addr,i]
  have hk : addr w k = (w j).val := by simp [addr,k]
  have he := precedes hs (i:=i) (j:=k) (.inr ⟨hi.trans hk.symm,by simp [i,k];omega⟩)
  change (σ.symm k).val = (σ.symm i).val+1
  by_contra h
  let t : Fin (n+d) := ⟨(σ.symm i).val+1, by omega⟩
  have hu : σ.symm i < t := Nat.lt_succ_self _
  have hv : t < σ.symm k := by change (σ.symm i).val+1 < (σ.symm k).val;omega
  have ha := hs.1 _ _ hu.le
  have hb := hs.1 _ _ hv.le
  rw [Equiv.apply_symm_apply,hi] at ha
  rw [Equiv.apply_symm_apply,hk] at hb
  have hh := hb.antisymm ha
  unfold addr at hh
  split at hh
  · have e := hw (Fin.ext hh)
    have eq : σ t = i := Fin.ext (congrArg (@Fin.val n) e)
    exact hu.ne (by rw [← eq,Equiv.symm_apply_apply])
  · have eq : σ t = k := by apply Fin.ext;dsimp only [k];omega
    exact hv.ne (by rw [← eq,Equiv.symm_apply_apply])

theorem previous_eq (x : Row n d) (hx : StrictMono x) (π : Perm n)
    (hs : Stable (addr (x ∘ π.symm)) σ)
    (i : Fin d) (t : Fin (n+d)) (ht : (σ t).val = n+i.val) :
    prev n σ t = (present x i).toNat := by
  have hw := hx.injective.comp π.symm.injective
  have hn := next hw hs
  by_cases h : ∃ j, x j = i
  · have hp : present x i = true := by simp [present,h]
    obtain ⟨j,rfl⟩ := h
    let a : Fin (n+d) := ⟨(π j).val,by omega⟩
    have he := hn (π j)
    simp only [Function.comp_apply,Equiv.symm_apply_apply] at he
    have eq : σ t = ⟨n+(x j).val,by omega⟩ := Fin.ext ht
    rw [← eq,Equiv.symm_apply_apply] at he
    change t.val = (σ.symm a).val+1 at he
    have hu : (⟨t.val-1,by omega⟩ : Fin (n+d)) = σ.symm a := Fin.ext (by dsimp only;omega)
    rw [prev,if_neg (by omega),hu,Equiv.apply_symm_apply,hp]
    simp [flag,a]
  · have hp : present x i = false := by simp [present,h]
    rw [prev,hp]
    split
    · rfl
    · rename_i ht₀
      let u : Fin (n+d) := ⟨t.val-1,by omega⟩
      unfold flag
      split
      · rename_i e
        let j : Fin n := ⟨(σ u).val,e⟩
        have he := hn j
        have eq : (⟨j.val,by omega⟩ : Fin (n+d)) = σ u := rfl
        rw [eq,Equiv.symm_apply_apply] at he
        have he' : σ.symm ⟨n+((x ∘ π.symm) j).val,by omega⟩ = t :=
          Fin.ext (by dsimp only [u] at he;omega)
        have hf := congrArg Fin.val (σ.symm_apply_eq.mp he')
        exact (h ⟨π.symm j,Fin.ext (Nat.add_left_cancel (hf.trans ht))⟩).elim
      · rfl

end FourierSchur.ExteriorCompress

end
end

-- Exterior Compress Recover
section

/-! Sorting the bitmap puts the occupied indices at the end, in increasing order. -/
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

theorem suffix (x : Row n d) (hx : StrictMono x) (σ : Perm d)
    (hs : Stable (fun i => (present x i).toNat) σ) (i : Fin n) :
    (σ.symm (x i)).val = (d-n)+i.val := by
  let f := fun j => (present x (σ j)).toNat
  have he : (Finset.univ.filter (fun j => f j < 1)) =
      (Finset.univ.image (fun j => σ.symm (x j)))ᶜ := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl,Finset.mem_image,f]
    simp only [Equiv.symm_apply_eq]
    by_cases h : ∃ i, x i = σ j <;> simp [present,h]
  have ha : (Finset.univ.filter (fun j => f j < 1)).card = d-n := by
    rw [he,Finset.card_compl,Finset.card_image_of_injective _ (show Function.Injective (fun j => σ.symm (x j)) from σ.symm.injective.comp hx.injective)]
    simp
  have hh : ∀ j, d-n ≤ (σ.symm (x j)).val := by
    intro j
    by_contra! e
    rw [← ha] at e
    have h := (Tuple.lt_card_lt_iff_apply_lt_of_monotone
      (f:=f) (j:=σ.symm (x j)) (a:=1) (fun _ _ hl => hs.1 _ _ hl)).mp e
    simp [f,present] at h
  let h : Fin n → Fin n := fun j => ⟨(σ.symm (x j)).val-(d-n),by have := hh j;omega⟩
  have hm : StrictMono h := by
    intro j k hjk
    have ht : σ.symm (x j) < σ.symm (x k) := by
      by_contra! hle
      have h₁ := hs.2 _ _ hle (by simp [present])
      simp only [Equiv.apply_symm_apply] at h₁
      exact (hx hjk).not_ge h₁
    have := hh j
    change (σ.symm (x j)).val-(d-n) < (σ.symm (x k)).val-(d-n)
    omega
  have e := congrArg Fin.val (strict_id hm i)
  dsimp only [h] at e
  have := hh i
  omega

theorem written (x : Row n d) (hx : StrictMono x) (σ : Perm d)
    (hs : Stable (fun i => (present x i).toNat) σ) (i : Fin n) :
    σ ⟨d-n+i.val,by have := Fintype.card_le_of_injective _ hx.injective; simp at this;omega⟩ = x i := by
  apply σ.symm.injective
  rw [Equiv.symm_apply_apply]
  exact Fin.ext (suffix x hx σ hs i).symm

theorem perm_back (π τ : Perm n) (hs : Stable (fun i => (π i).val) τ) (i : Fin n) :
    τ i = π.symm i := by
  have he : Monotone (π ∘ τ) := fun _ _ h => hs.1 _ _ h
  have e := strict_id (he.strictMono_of_injective (π.injective.comp τ.injective)) i
  exact π.injective (e.trans (π.apply_symm_apply i).symm)

def number {n : ℕ} (f : Fin n → ℕ) (j : ℕ) := if h : j<n then f ⟨j,h⟩ else 0

def letters (w : Row n d) := listWords n (bits d) (number (fun j => (w j).val))
def wideBits (n d : ℕ) := bits (n+d+1)
def indexBits (_n d : ℕ) := bits d
def serial (d : ℕ) (π : Perm n) :=
  listWords n (indexBits n d) (number (fun i => (π i).val))
def packet (x : Row n d) (π : Perm n) := join (serial d π) (present x)
abbrev src (n d : ℕ) := n*bits d
abbrev dst (n d : ℕ) := n*indexBits n d+d

end FourierSchur.ExteriorCompress

end
end

-- Exterior Compress Forward
section

/-! Reversible row compression. The payload that accompanies the occupation bitmap is the permutation back to the original positions. -/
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

def addressBank (n d : ℕ) : DataBank := fun i =>
  if i < n then wordAt 0 (bits d) i else fixedWord (src n d) (i-n)
def flagBank (n d : ℕ) : DataBank := fun i => fixedWord (src n d) (flag n i)
def firstBill (n d : ℕ) := stableCost (n+d) (bits d) 1
def secondBill (n d : ℕ) := stableCost (n+d) 1 (1+wideBits n d)
def scan (n d : ℕ) :=
  stableBank (src n d+2) (n+d) (bits d) 1 (addressBank n d) (flagBank n d)
def beforeFlag (n d : ℕ) : DataBank := fun i =>
  if i=0 then fixedWord (src n d) 0 else scan n d (i-1)
def shifted (n d : ℕ) : DataBank := fun i =>
  joinAt 1 (beforeFlag n d i) (placeBank 1 (scan n d) i)
def grouped (n d : ℕ) :=
  stableBank (src n d+2+firstBill n d) (n+d) 1 (1+wideBits n d) (scan n d) (shifted n d)
def orderedIndex (n d : ℕ) : DataBank := fun i => beyond 1 (grouped n d (d+i))
def tags (n d : ℕ) (i : ℕ) := grouped n d i 0

theorem readyA (n d : ℕ) :
    ReadyRows (src n d+2) (bits d) 1 (n+d) (addressBank n d) (flagBank n d) := by
  constructor
  · intro i hi
    unfold addressBank
    split
    · rename_i h
      exact (wordAt_before 0 n (bits d) i h).weaken (by rw [Nat.zero_add];exact Nat.le_add_right ..)
    exact fixedWord_safe _ _ _
  exact fun _ _ => fixedWord_safe _ _ _

theorem readyB (n d : ℕ) :
    ReadyRows (src n d+2+firstBill n d) 1 (1+wideBits n d) (n+d) (scan n d) (shifted n d) := by
  obtain ⟨hf,hp,_⟩ := stable_ranges (stable_before (readyA n d))
  refine ⟨hf,fun i hi => join_safe ?_ (hp _ hi)⟩
  unfold beforeFlag
  split
  · exact (fixedWord_safe _ _ _).weaken (Nat.le_add_right ..)
  exact hf _ (by omega)

def compress (n d : ℕ) (hd : 2 ≤ d) : BinaryMap (src n d) (dst n d) where
  count := 2+(firstBill n d+secondBill n d)
  rows := concatAt 2 firstPair (concatAt (firstBill n d)
    (stableRows (src n d+2) (n+d) (bits d) 1 (addressBank n d) (flagBank n d))
    (stableRows (src n d+2+firstBill n d) (n+d) 1 (1+wideBits n d) (scan n d) (shifted n d)))
  out := joinAt (n*indexBits n d) (interleave (indexBits n d) (orderedIndex n d)) (tags n d)
  pos := (by unfold dst;omega)
  safe := concat_safe (firstPair_safe _)
    (concat_safe (stable_safe (readyA n d)) (stable_safe (readyB n d)))
  ready := by
    rw [← Nat.add_assoc,← Nat.add_assoc]
    have h := (stable_ranges (stable_before (readyB n d))).1
    apply join_safe
    · apply interleave_safe
      exact fun i hi j hj => (split_safe (h (d+i) (by omega))).2 _
        (hj.trans_le (Nat.clog_mono_right 2 (show d ≤ n+d+1 by omega)))
    exact fun i hi => h i (by omega) 0 (by omega)

theorem flag_small (n i : ℕ) : flag n i < 2^1 := by unfold flag;split <;> decide
theorem prev_small (n : ℕ) (σ : Perm m) (i : Fin m) : prev n σ i < 2^1 := by
  unfold prev
  split
  · decide
  exact flag_small _ _

def rowsA (w : Row n d) : RoutingRecord.Data (bits d) 1 (n+d) :=
  fun i => (⟨addr w i,by
      apply lt_of_lt_of_le _ (Nat.le_pow_clog (by decide : 1 < 2) d)
      unfold addr
      split
      · exact Fin.isLt _
      omega⟩,⟨flag n i.val,flag_small _ _⟩)

def rowsB (n d : ℕ) (σ : Perm (n+d)) : RoutingRecord.Data 1 (1+wideBits n d) (n+d) :=
  fun i => (⟨flag n (σ i).val,flag_small _ _⟩,⟨field 1 (σ i).val (prev n σ i),
    field_bound ((σ i).isLt.trans_le ((Nat.le_succ _).trans
      (Nat.le_pow_clog (by decide : 1 < 2) _))) (prev_small _ _ _)⟩)

theorem startA {w : Row n d} (hx : AtBits v 0 (letters w)) (hz : FixedPair v (src n d)) :
    RecordInputs v (rowsA w) (addressBank n d) (flagBank n d) := by
  intro i
  refine ⟨?_,fixedWord_run hz _ _⟩
  change Encodes v _ (addressBank n d i.val) (addr w i)
  unfold addressBank addr
  by_cases hi : i.val < n
  · rw [if_pos hi,dif_pos hi]
    have h := listWord_input (a:=number (fun j => (w j).val)) hx hi
    rwa [number,dif_pos hi] at h
  rw [if_neg hi,dif_neg hi]
  exact fixedWord_run hz _ _

theorem startB {w : Row n d} {σ : Perm (n+d)} (hz : FixedPair v (src n d))
    (ha : StableValues v (rowsA w) σ (scan n d)) :
    RecordInputs v (rowsB n d σ) (scan n d) (shifted n d) := by
  intro i
  refine ⟨(ha i).1,join_value (prev_small _ _ _) ?_ (ha i).2.1⟩
  unfold beforeFlag prev
  split
  · exact fixedWord_run hz _ _
  exact (ha ⟨i.val-1,by omega⟩).1

theorem compress_run (hd : 2 ≤ d) (x : Row n d) (hx : StrictMono x) (π : Perm n) :
    ComputesBits (compress n d hd) (letters (x ∘ π.symm)) (packet x π) := by
  intro v hv h
  unfold compress at h
  obtain ⟨hp,hu⟩ := concat_run h
  obtain ⟨h₁,h₂⟩ := concat_run hu
  have hz := firstPair_run hp
  obtain ⟨σ,hσ,hs⟩ := describe (startA hv hz) h₁
  obtain ⟨τ,hτ,ht⟩ := describe (startB hz hσ) h₂
  obtain ⟨ht₁,ht₂⟩ := split_sorted x hx π σ τ hs ht
  have ho (i : Fin (n+d)) : Encodes v (1+wideBits n d)
      (grouped n d i.val) (field 1 (σ (τ i)).val (prev n σ (τ i))) := (hτ i).1
  apply Reads.joined
  · apply listWord_output
    intro j hj
    have he := (split_value (prev_small _ _ _) (ho ⟨d+j,by omega⟩)).2
    rw [ht₂ ⟨j,hj⟩] at he
    rw [number,dif_pos hj]
    exact fun _ h => he _ (h.trans_le (Nat.clog_mono_right 2 (show d ≤ n+d+1 by omega)))
  intro j
  have he := (split_value (prev_small _ _ _) (ho ⟨j.val,by omega⟩)).1
  rw [previous_eq x hx π hs j _ (ht₁ j)] at he
  have hr := he 0 (by decide)
  cases hh : present x j <;> rw [hh] at hr <;> exact hr

end FourierSchur.ExteriorCompress

end
end

-- Exterior Compress Reverse
section

/-! Expansion on the same row. Stable compaction retains the increasing order inside each bitmap class. -/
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

def bitmapBank (n d : ℕ) : DataBank := fun i _ => 0+n*indexBits n d+i
def readBill (d : ℕ) := stableCost d 1 0
def putBill (n d : ℕ) := stableCost n (indexBits n d) (bits d)
def readBank (n d : ℕ) :=
  stableBank (dst n d) d 1 0 (bitmapBank n d) (bitmapBank n d)
def tailBank (n d : ℕ) : DataBank := fun i => placeBank 0 (readBank n d) (d-n+i)
def putBank (n d : ℕ) :=
  stableBank (dst n d+readBill d) n (indexBits n d) (bits d)
    (wordAt 0 (indexBits n d)) (tailBank n d)

theorem readyC (n d : ℕ) : ReadyRows (dst n d) 1 0 d (bitmapBank n d) (bitmapBank n d) := by
  constructor
  · intro i hi j hj
    unfold bitmapBank dst
    omega
  exact fun _ _ _ h => by omega

theorem readyD (h : n ≤ d) :
    ReadyRows (dst n d+readBill d) (indexBits n d) (bits d) n
      (wordAt 0 (indexBits n d)) (tailBank n d) := by
  constructor
  · exact lift_bank (wordAt_before 0 n _) (by unfold dst;omega)
  have hc := (stable_ranges (stable_before (readyC n d))).2.1
  intro i hi j hj
  exact hc (d-n+i) (by omega) j (hj.trans_le (Nat.clog_mono_right 2 (Nat.le_succ d)))

def expand (n d : ℕ) (hn : 0<n) (hd : 2 ≤ d) (h : n ≤ d) :
    BinaryMap (dst n d) (src n d) where
  count := readBill d+putBill n d
  rows := concatAt (readBill d)
    (stableRows (dst n d) d 1 0 (bitmapBank n d) (bitmapBank n d))
    (stableRows (dst n d+readBill d) n (indexBits n d) (bits d)
      (wordAt 0 (indexBits n d)) (tailBank n d))
  out := interleave (bits d) (putBank n d)
  pos := Nat.mul_pos hn (Nat.clog_pos (by decide) hd)
  safe := concat_safe (stable_safe (readyC n d)) (stable_safe (readyD h))
  ready := by
    rw [← Nat.add_assoc]
    exact interleave_safe (stable_ranges (stable_before (readyD h))).1

def rowsC (x : Row n d) : RoutingRecord.Data 1 0 d :=
  fun i => (⟨(present x i).toNat,by cases present x i <;> decide⟩,0)

def rowsD (h : n ≤ d) (x : Row n d) (π : Perm n) : RoutingRecord.Data (indexBits n d) (bits d) n :=
  fun i => (⟨(π i).val,(π i).isLt.trans_le (h.trans
      (Nat.le_pow_clog (by decide) _))⟩,⟨(x i).val,(x i).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩)

theorem startC {x : Row n d} (ht : AtBits v (0+n*indexBits n d) (present x)) :
    RecordInputs v (rowsC x) (bitmapBank n d) (bitmapBank n d) := by
  intro i
  refine ⟨?_,fun _ h => by omega⟩
  intro j hj
  obtain rfl : j = 0 := by omega
  change v (0+n*indexBits n d+i.val) = (present x i).toNat.testBit 0
  rw [ht i]
  cases present x i <;> rfl

theorem startD {x : Row n d} (hx : StrictMono x) {π : Perm n} {σ : Perm d}
    (hp : AtBits v 0 (serial d π))
    (hs : StableValues v (rowsC x) σ (readBank n d))
    (ho : Stable (fun i => (present x i).toNat) σ) :
    RecordInputs v (rowsD (by simpa using Fintype.card_le_of_injective _ hx.injective) x π) (wordAt 0 (indexBits n d)) (tailBank n d) := by
  intro i
  constructor
  · have hi := listWord_input (a:=number (fun j => (π j).val)) hp i.isLt
    rw [number,dif_pos i.isLt] at hi
    exact hi
  have h : n ≤ d := by simpa using Fintype.card_le_of_injective _ hx.injective
  have he := (hs ⟨d-n+i.val,by omega⟩).2.1
  rw [written x hx σ ho i] at he
  exact fun _ hj => he _ (hj.trans_le (Nat.clog_mono_right 2 (Nat.le_succ d)))

theorem expand_run (hn : 0<n) (hd : 2 ≤ d) (h : n ≤ d)
    (x : Row n d) (hx : StrictMono x) (π : Perm n) :
    ComputesBits (expand n d hn hd h) (packet x π) (letters (x ∘ π.symm)) := by
  intro v hv hu
  obtain ⟨hp,ht⟩ := at_join.mp hv
  unfold expand at hu
  obtain ⟨hc,hs⟩ := concat_run hu
  obtain ⟨σ,hσ,ho⟩ := describe (startC ht) hc
  obtain ⟨τ,hτ,he⟩ := describe (startD hx hp hσ ho) hs
  apply listWord_output
  intro j hj
  have ht := (hτ ⟨j,hj⟩).1
  rw [perm_back π τ he] at ht
  rw [number,dif_pos hj]
  exact ht

def room (n d : ℕ) := src n d + dst n d + (2+(firstBill n d+secondBill n d)) +
    (readBill d+putBill n d) + 3

def circuit (hn : 0<n) (hd : 2 ≤ d) (h : n ≤ d) : Circuit (room n d) :=
  codec (compress n d hd) (expand n d hn hd h)

theorem source_le (n d : ℕ) : src n d ≤ room n d := by unfold room;omega
theorem target_le (n d : ℕ) : dst n d ≤ room n d := by unfold room;omega

theorem compress_word (hn : 0<n) (hd : 2 ≤ d) (h : n ≤ d)
    (x : Row n d) (hx : StrictMono x) (π : Perm n) :
    run (circuit hn hd h) (ReachPad (source_le n d) (ket (letters (x ∘ π.symm)))) =
      ReachPad (target_le n d) (ket (packet x π)) :=
  codec_run (compress_run hd x hx π) (expand_run hn hd h x hx π)

theorem expand_word (hn : 0<n) (hd : 2 ≤ d) (h : n ≤ d)
    (x : Row n d) (hx : StrictMono x) (π : Perm n) :
    run (dagger (circuit hn hd h)) (ReachPad (target_le n d) (ket (packet x π))) =
      ReachPad (source_le n d) (ket (letters (x ∘ π.symm))) :=
  codec_reverse (compress_run hd x hx π) (expand_run hn hd h x hx π)

theorem fee (hn : 0<n) (hd : 2 ≤ d) (h : n ≤ d) :
    (circuit hn hd h).length ≤ 12 * room n d := by
  refine (codec_fee (compress n d hd) (expand n d hn hd h)).trans ?_
  change 12*(2+(firstBill n d+secondBill n d)+(readBill d+putBill n d))+src n d+
    2*dst n d ≤ _
  unfold room
  omega

end FourierSchur.ExteriorCompress

end
end

-- Exterior Compress Printer
section

/-! Binary generation of the actual circuit, including indexing, routing and cleanup. -/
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

variable {f g : ℕ → ℕ}

theorem src_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => src (f q) (g q)) :=
  nprod hf (index_fast.comp hg)
theorem indexBits_fast (_hf : Fast f) (hg : Fast g) : Fast (fun q => indexBits (f q) (g q)) :=
  index_fast.comp hg
theorem wideBits_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => wideBits (f q) (g q)) :=
  index_fast.comp (nplus (nplus hf hg) (fast_const 1))
theorem dst_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => dst (f q) (g q)) :=
  nplus (nprod hf (indexBits_fast hf hg)) hg
theorem addressBank_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => addressBank (f q) (g q)) := by
  intro i hi j hj
  simp only [addressBank,ite_apply]
  exact A2TM.choose (p:=fun q => i q < f q) (nat_lt.comp (hi.pair hf))
    (wordAt_fast (fast_const 0) (index_fast.comp hg) hi hj)
    (fixedWord_fast (src_fast hf hg) (nat_sub.comp (hi.pair hf)) hj)
theorem flagBank_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => flagBank (f q) (g q)) := by
  intro i hi j hj
  exact fixedWord_fast (src_fast hf hg) (A2TM.choose (p:=fun q => i q < f q)
    (nat_lt.comp (hi.pair hf)) (fast_const 1) (fast_const 0)) hj
theorem firstBill_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => firstBill (f q) (g q)) :=
  stableCost_fast (nplus hf hg) (index_fast.comp hg) (fast_const 1)
theorem secondBill_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => secondBill (f q) (g q)) :=
  stableCost_fast (nplus hf hg) (fast_const 1) (nplus (fast_const 1) (wideBits_fast hf hg))
theorem scan_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => scan (f q) (g q)) :=
  stableBank_fast (nplus (src_fast hf hg) (fast_const 2)) (nplus hf hg)
    (index_fast.comp hg) (fast_const 1) (addressBank_fast hf hg) (flagBank_fast hf hg)
theorem beforeFlag_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => beforeFlag (f q) (g q)) := by
  intro i hi j hj
  simp only [beforeFlag,ite_apply]
  exact A2TM.choose (p:=fun q => i q = 0) (nat_eq.comp (hi.pair (fast_const 0)))
    (fixedWord_fast (src_fast hf hg) (fast_const 0) hj)
    (scan_fast hf hg (nat_sub.comp (hi.pair (fast_const 1))) hj)
theorem shifted_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => shifted (f q) (g q)) :=
  fun {_} hi => joinAt_fast (fast_const 1) (beforeFlag_fast hf hg hi)
    (beyond_fast (fast_const 1) (scan_fast hf hg hi))
theorem grouped_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => grouped (f q) (g q)) :=
  stableBank_fast (nplus (nplus (src_fast hf hg) (fast_const 2)) (firstBill_fast hf hg))
    (nplus hf hg) (fast_const 1) (nplus (fast_const 1) (wideBits_fast hf hg))
    (scan_fast hf hg) (shifted_fast hf hg)

theorem orderedIndex_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => orderedIndex (f q) (g q)) :=
  fun {_} hi => beyond_fast (fast_const 1) (grouped_fast hf hg (nplus hg hi))
theorem tags_fast (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => tags (f q) (g q)) :=
  fun {_} hi => grouped_fast hf hg hi (fast_const 0)
theorem printed_compress (hf : Fast f) (hg : Fast g) (hd : ∀ q, 2 ≤ g q) :
    BinaryPrinted (fun q => compress (f q) (g q) (hd q)) := by
  have ha := hf.comp TMPair.unpair.fst
  have hb := hg.comp TMPair.unpair.fst
  have hw := nplus (src_fast ha hb) (fast_const 2)
  have hj := indexBits_fast ha hb
  refine ⟨nplus (fast_const 2) (nplus (firstBill_fast hf hg) (secondBill_fast hf hg)),?_,?_⟩
  · intro j hj'
    exact concat_fast (fast_const 2) firstPair_fast (concat_fast (firstBill_fast ha hb)
      (stableRows_fast hw (nplus ha hb) (index_fast.comp hb) (fast_const 1)
        (addressBank_fast ha hb) (flagBank_fast ha hb))
      (stableRows_fast (nplus hw (firstBill_fast ha hb)) (nplus ha hb) (fast_const 1)
        (nplus (fast_const 1) (wideBits_fast ha hb)) (scan_fast ha hb) (shifted_fast ha hb))) hj'
  exact joinAt_fast (nprod ha hj) (interleave_fast hj (orderedIndex_fast ha hb)) (tags_fast ha hb)

theorem bitmapBank_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => bitmapBank (f q) (g q)) :=
  fun {_} hi {_} _ => nplus (nplus (fast_const 0) (nprod hf (indexBits_fast hf hg))) hi

theorem readBill_fast (hg : Fast g) : Fast (fun q => readBill (g q)) :=
  stableCost_fast hg (fast_const 1) (fast_const 0)
theorem putBill_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => putBill (f q) (g q)) :=
  stableCost_fast hf (indexBits_fast hf hg) (index_fast.comp hg)
theorem tailBank_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => tailBank (f q) (g q)) := by
  have h : BinaryBank (fun q => readBank (f q) (g q)) := stableBank_fast (dst_fast hf hg) hg (fast_const 1) (fast_const 0)
    (bitmapBank_fast hf hg) (bitmapBank_fast hf hg)
  exact fun {_} hi => beyond_fast (fast_const 0) (h (nplus (nat_sub.comp (hg.pair hf)) hi))

theorem printed_expand (hf : Fast f) (hg : Fast g) (hn : ∀ q, 0 < f q)
    (hd : ∀ q, 2 ≤ g q) (h : ∀ q, f q ≤ g q) :
    BinaryPrinted (fun q => expand (f q) (g q) (hn q) (hd q) (h q)) := by
  have ha := hf.comp TMPair.unpair.fst
  have hb := hg.comp TMPair.unpair.fst
  have hc := dst_fast ha hb
  have hh := nplus hc (readBill_fast hb)
  have hj := indexBits_fast ha hb
  have he := index_fast.comp hb
  refine ⟨nplus (readBill_fast hg) (putBill_fast hf hg),?_,?_⟩
  · intro j hj'
    exact concat_fast (readBill_fast hb) (stableRows_fast hc hb (fast_const 1) (fast_const 0) (bitmapBank_fast ha hb) (bitmapBank_fast ha hb))
      (stableRows_fast hh ha hj he (wordAt_fast (fast_const 0) hj) (tailBank_fast ha hb)) hj'
  exact interleave_fast he (stableBank_fast hh ha hj he (wordAt_fast (fast_const 0) hj) (tailBank_fast ha hb))

theorem room_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => room (f q) (g q)) :=
  nplus (nplus (nplus (nplus (src_fast hf hg) (dst_fast hf hg))
    (nplus (fast_const 2) (nplus (firstBill_fast hf hg) (secondBill_fast hf hg))))
    (nplus (readBill_fast hg) (putBill_fast hf hg))) (fast_const 3)

theorem printed (hf : Fast f) (hg : Fast g) (hn : ∀ q, 0 < f q)
    (hd : ∀ q, 2 ≤ g q) (h : ∀ q, f q ≤ g q) :
    Uniform parameters (fun q => room (f q) (g q)) (fun q => circuit (hn q) (hd q) (h q)) ∧
    Uniform parameters (fun q => room (f q) (g q))
      (fun q => dagger (circuit (hn q) (hd q) (h q))) := by
  have hu := codec_print (src_fast hf hg) (dst_fast hf hg)
    (printed_compress hf hg hd) (printed_expand hf hg hn hd h)
  exact ⟨hu,TMAdjoint.uniform_dagger hu⟩

end FourierSchur.ExteriorCompress

end
end

-- Exterior Dual Wire
section

/-! An occupied mode j contributes (-1)^j. The inverse bit flip is used
for the adjacent pair of identity gates in a row of even index. -/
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

open SmallReflectionTM (marker_numerators localSign)
open SmallEraseTM
open Toffoli (flip_twice)

def mark (i : Fin n) := DyadicFlag.signGate i true (-1) (by simp)

theorem mark_description (i : Fin n) (A : Numerators 1) (h : Accurate (localSign true) A p) :
    Describes p (mark i) (recordOne i.val A) := by
  refine ⟨A,h,?_⟩
  have hw : TMParse.wire (mark i) 0 = i.val := by
    change (BinaryQFT.localLayout (BinaryQFT.oneWire i) (.inl 0)).val = i.val
    rw [BinaryQFT.layout_active]
    rfl
  rw [TMMatrix.record_eq (mark i) A,(TMParse.one_heading (mark i) rfl).1,hw]
  rfl

variable {W : ℕ → ℕ} {j : ∀ t, Fin (W t)}
theorem mark_uniform (hw : Fast W) (hj : Fast (fun t => (j t).val)) :
    Uniform parameters W (fun t => [mark (j t)]) := by
  obtain ⟨A,hA,he⟩ := marker_numerators true
  have hp := fast_id (α:=ℕ × Ix)
  exact SmallUniform.uniform_single _ hw (fun x => recordOne (j x.1).val (A x.2))
    (fast_recordOne (hj.comp hp.fst) (hA.comp hp.snd))
    (fun t p => mark_description (j t) (A ⟨p⟩) (he ⟨p⟩))

def signRow (i : Fin n) : Circuit n :=
  if decide (i.val % 2 = 1) then [mark i] else [bitNot i] ++ [bitNot i]

theorem signRow_uniform (hw : Fast W) (hj : Fast (fun t => (j t).val)) :
    Uniform parameters W (fun t => signRow (j t)) := by
  have h := EffectiveLibraryBinary.nat_eq.comp
    ((TMDiv.nat_mod.comp (hj.pair (fast_const 2))).pair (fast_const 1))
  have hx := uniform_not (i:=j) hw hj
  exact SmallUniform.uniform_branch (mark_uniform (j:=j) hw hj)
    (TMAdjoint.uniform_append hx hx) h 2 (fun _ => Nat.le_succ 1) (fun _ => le_rfl)

def coeff (b : Bits n) (i : Fin n) : ℂ := if b i then (-1:ℂ)^i.val else 1

theorem signRow_run (i : Fin n) (b : Bits n) :
    run (signRow i) (ket b) = coeff b i • ket b := by
  have he : (-1:ℂ)^i.val = (-1:ℂ)^(i.val%2) := by
    calc
      _ = (-1:ℂ)^(i.val%2+2*(i.val/2)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul];simp
  rw [coeff,he,signRow]
  split
  · rename_i h
    rw [of_decide_eq_true h,pow_one]
    exact DyadicFlag.sign_on _ _ _ _ _
  · rename_i h
    have h0 : i.val%2 = 0 := by simp only [decide_eq_true_eq] at h;omega
    rw [run_append,not_run,not_run,flip_twice,h0,pow_zero,ite_self,one_smul]

theorem signRow_length (i : Fin n) : 1 ≤ (signRow i).length ∧ (signRow i).length ≤ 2 := by
  unfold signRow
  split <;> simp

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Sweep
section

/-! The complement runs in the occupancy register itself. The sign is applied
before the bit flips, using the input occupation pattern. -/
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

def signs (n : ℕ) : Circuit n := (List.finRange n).flatMap signRow
def flips (n : ℕ) : Circuit n := (List.finRange n).map bitNot
def complement (n : ℕ) := signs n ++ flips n

theorem signList (b : Bits n) (l : List (Fin n)) :
    run (l.flatMap signRow) (ket b) = (l.map (coeff b)).prod • ket b := by
  induction l with
  | nil => simp [run]
  | cons i l ih =>
    rw [List.flatMap_cons,run_append,signRow_run,map_smul,ih,smul_smul,List.map_cons,List.prod_cons]

theorem signs_run (b : Bits n) :
    run (signs n) (ket b) = (∏ i, coeff b i) • ket b := by
  have hs : (List.finRange n).toFinset = Finset.univ := by ext; simp
  rw [signs,signList,← List.prod_toFinset _ (List.nodup_finRange n),hs]

theorem flips_run (b : Bits n) : run (flips n) (ket b) = ket (fun i => !b i) := by
  rw [flips,DigitalPulse.Edge.Binary.xor_action_aux _ (List.nodup_finRange n)]
  simp

theorem complement_run (b : Bits n) :
    run (complement n) (ket b) = (∏ i, coeff b i) • ket (fun i => !b i) := by
  rw [complement,run_append,signs_run,map_smul,flips_run]

theorem signList_length (l : List (Fin n)) :
    l.length ≤ (l.flatMap signRow).length ∧ (l.flatMap signRow).length ≤ 2*l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    have h := signRow_length i
    omega

theorem signs_length (n : ℕ) : n ≤ (signs n).length ∧ (signs n).length ≤ 2*n := by
  simpa only [List.length_finRange,signs] using signList_length (List.finRange n)

theorem complement_length (n : ℕ) : (complement n).length ≤ 3*n := by
  rw [complement,flips,List.length_append,List.length_map,List.length_finRange]
  have h := signs_length n
  omega

variable {W : ℕ → ℕ}
def atWire (hw : 0 < n) (i : ℕ) : Fin n := ⟨i % n,Nat.mod_lt _ hw⟩

theorem atWire_list (hw : 0 < n) :
    (List.range n).map (atWire hw) = List.finRange n := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [List.getElem_map,List.getElem_range,List.getElem_finRange]
  exact Fin.ext (Nat.mod_eq_of_lt (by simpa using hj))

theorem atWire_fast (hw : Fast W) (hp : ∀ k, 0 < W k) :
    Fast (fun z : ℕ => (atWire (hp z.unpair.1) z.unpair.2).val) :=
  TMDiv.nat_mod.comp (TMPair.unpair.snd.pair (hw.comp TMPair.unpair.fst))

theorem signs_uniform (hw : Fast W) (hp : ∀ k, 0 < W k) :
    Uniform parameters W (fun k => signs (W k)) := by
  let R := fun k i => signRow (atWire (hp k) i)
  have he : SmallUniform.rows R W = (fun k => signs (W k)) := by
    funext k
    rw [signs,← atWire_list (hp k),List.flatMap_map]
    rfl
  rw [← he]
  refine uniform_range R hw hw ?_ ?_
  · intro k
    rw [he]
    exact (signs_length _).1
  · exact signRow_uniform (j:=fun z => atWire (hp z.unpair.1) z.unpair.2)
      (hw.comp TMPair.unpair.fst) (atWire_fast hw hp)

theorem flips_uniform (hw : Fast W) (hp : ∀ k, 0 < W k) :
    Uniform parameters W (fun k => flips (W k)) := by
  let R := fun k i => [bitNot (atWire (hp k) i)]
  have he : SmallUniform.rows R W = (fun k => flips (W k)) := by
    funext k
    rw [flips,← atWire_list (hp k),List.map_map,SmallUniform.rows]
    generalize List.range (W k) = l
    induction l <;> simp_all [R]
  rw [← he]
  refine uniform_range R hw hw ?_ ?_
  · intro k
    simp only [he,flips,List.length_map,List.length_finRange,le_refl]
  · exact uniform_not (i:=fun z => atWire (hp z.unpair.1) z.unpair.2)
      (hw.comp TMPair.unpair.fst) (atWire_fast hw hp)

theorem complement_uniform (hw : Fast W) (hp : ∀ k, 0 < W k) :
    Uniform parameters W (fun k => complement (W k)) ∧
    Uniform parameters W (fun k => dagger (complement (W k))) := by
  have h := TMAdjoint.uniform_append (signs_uniform hw hp) (flips_uniform hw hp)
  exact ⟨h,TMAdjoint.uniform_dagger h⟩

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Flag
section

/-! A signed pulse clock and a coherent occupancy flag implement the scalar
correction directly on the retained registers. -/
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

def factor (t : ℝ) (b : Bool) : ℂ :=
  if b then Complex.exp (Complex.I * t) else 1

theorem wave_flag (y : Bits 1) (t : ℝ) :
    Control.wave Phase.freq t (ket y) = factor t (y 0) • ket y := by
  apply PiLp.ext
  intro j
  rw [Control.wave_apply,PiLp.smul_apply,smul_eq_mul]
  by_cases h : j = y
  · subst j
    cases e : y 0 <;> simp [Phase.freq,e,factor,mul_comm]
  · simp [ket,h]

theorem single_flag (t : Bits (2*p+4)) (y : Bits 1) :
    run (program p) (ket (join t y)) = factor (decode p t) (y 0) • ket (join t y) := by
  have he : join t y = pack (Retained.front (2*p+4) 1) t y := by
    rw [Retained.front,pack_turn]
    rfl
  apply (split (Retained.front (2*p+4) 1)).injective
  apply PiLp.ext
  intro j
  rw [Twos.Phase.run_program,map_smul,PiLp.smul_apply,he,split_ket]
  by_cases h : j = t
  · simp only [h,if_true,wave_flag]
  · simp [h]

def flagLayout (m : ℕ) (i : Fin n) :=
  promote (flat m n) (localLayout (oneWire i))

def flag (p : ℕ) (i : Fin n) := place (flagLayout (2*p+4) i) (program p)

theorem flag_run (i : Fin n) (t : Bits (2*p+4)) (x : Bits n) :
    run (flag p i) (ket (join t x)) = factor (decode p t) (x i) • ket (join t x) := by
  obtain ⟨j,y,rfl⟩ := pack_surj (localLayout (oneWire i)) x
  have he : join t (pack (localLayout (oneWire i)) j y) =
      pack (flagLayout (2*p+4) i) j (join t y) :=
    (pack_promote _ _ _ _ _).symm
  have hy : pack (localLayout (oneWire i)) j y i = y 0 := by
    have h := Control.pack_left (localLayout (oneWire i)) j y 0
    rw [layout_active] at h
    exact h
  rw [flag,he,hy,← slot_ket,slot_run,single_flag,map_smul]

def flags (p n : ℕ) : Circuit (2*p+4+n) := (List.finRange n).flatMap (flag p)

theorem flags_length (p n : ℕ) : (flags p n).length = n * (p+3) := by
  have aux (l : List (Fin n)) : (l.flatMap (flag p)).length = l.length*(p+3) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,flag,place_length,Twos.Phase.length,ih,
        List.length_cons,Nat.succ_mul,add_comm]
  rw [flags,aux,List.length_finRange]

def occupiedCount (x : Bits n) := (Finset.univ.filter fun j => x j = true).card

theorem flags_run (t : Bits (2*p+4)) (x : Bits n) :
    run (flags p n) (ket (join t x)) =
      Complex.exp (Complex.I * (decode p t:ℂ) * occupiedCount x) • ket (join t x) := by
  have aux (l : List (Fin n)) : run (l.flatMap (flag p)) (ket (join t x)) =
      (l.map (fun i => factor (decode p t) (x i))).prod • ket (join t x) := by
    induction l with
    | nil => simp [run]
    | cons i l ih =>
      rw [List.flatMap_cons,run_append,flag_run,map_smul,ih,smul_smul,List.map_cons,List.prod_cons]
  have hs : (List.finRange n).toFinset = Finset.univ := by ext; simp
  rw [flags,aux,← List.prod_toFinset _ (List.nodup_finRange n),hs]
  simp only [factor,← Finset.prod_filter,Finset.prod_const,occupiedCount,← Complex.exp_nat_mul]
  rw [mul_comm (_:ℂ)]

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Occupancy
section

/-! An entire auxiliary group uses r copies of the middle exterior degree
in dimension r+r. Row-major order keeps the parity of each mode index. -/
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

open Transfer (Config signAll)

abbrev Modes (r : ℕ) := Fin (r+r)
abbrev Group (r : ℕ) := Config (r+r) r
abbrev cells (r : ℕ) := r*(r+r)
def occupancy (x : Group r) : Bits (cells r) :=
  fun i => let t := finProdFinEquiv.symm i; decide (t.2 ∈ x t.1)
def opposite (x : Group r) : Group r := fun i => (x i)ᶜ
def scale (x : Group r) : ℂ := ∏ i, signAll (x i)
def middle (x : Group r) : Prop := ∀ i, (x i).card = r

theorem occupancy_read (x : Group r) (i : Fin r) (j : Modes r) :
    occupancy x (finProdFinEquiv (i,j)) = decide (j ∈ x i) := by
  unfold occupancy
  rw [Equiv.symm_apply_apply]

theorem occupancy_injective (r : ℕ) : Function.Injective (occupancy (r:=r)) := by
  intro x y he
  funext i
  ext j
  have h := congrFun he (finProdFinEquiv (i,j))
  simpa only [occupancy_read,decide_eq_decide] using h

theorem occupancy_opposite (x : Group r) :
    occupancy (opposite x) = fun i => !occupancy x i := by
  funext i
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [occupancy_read,occupancy_read]
  simp [opposite]

theorem opposite_twice (x : Group r) : opposite (opposite x) = x := by
  funext i
  simp [opposite]

theorem middle_opposite {x : Group r} (h : middle x) : middle (opposite x) := by
  intro i
  rw [opposite,Finset.card_compl,Fintype.card_fin,h]
  omega

theorem coeff_read (x : Group r) (i : Fin r) (j : Modes r) :
    coeff (occupancy x) (finProdFinEquiv (i,j)) =
      if j ∈ x i then (-1:ℂ)^j.val else 1 := by
  unfold coeff
  simp only [occupancy_read,decide_eq_true_eq]
  change (if _ then (-1:ℂ)^(j.val + (r+r)*i.val) else _) = _
  rw [pow_add,pow_mul,show (-1:ℂ)^(r+r) = 1 by rw [← two_mul,pow_mul]; simp]
  simp

theorem scale_correct (x : Group r) : (∏ i, coeff (occupancy x) i) = scale x := by
  unfold scale signAll
  erw [← Equiv.prod_comp (finProdFinEquiv (m:=r) (n:=r+r)),Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [coeff_read]
  rw [← Finset.prod_filter]
  congr 1
  ext
  simp

theorem group_run (x : Group r) :
    run (complement (cells r)) (ket (occupancy x)) = scale x • ket (occupancy (opposite x)) := by
  rw [complement_run,scale_correct,occupancy_opposite]

theorem group_reverse (x : Group r) :
    run (dagger (complement (cells r))) (scale x • ket (occupancy (opposite x))) =
      ket (occupancy x) := by
  rw [← group_run,run_dagger,LinearIsometryEquiv.symm_apply_apply]

theorem group_length (r : ℕ) : (complement (cells r)).length ≤ 6*r^2 := by
  refine (complement_length _).trans_eq ?_
  unfold cells
  ring

theorem group_uniform {R : ℕ → ℕ} (hr : Fast R) (hp : ∀ z, 0 < R z) :
    Fast (fun z => cells (R z)) ∧
    Uniform parameters (fun z => cells (R z)) (fun z => complement (cells (R z))) ∧
    Uniform parameters (fun z => cells (R z)) (fun z => dagger (complement (cells (R z)))) := by
  have hw : Fast (fun z => cells (R z)) := fmul hr (fadd hr hr)
  exact ⟨hw,complement_uniform hw (fun z => Nat.mul_pos (hp z) (Nat.add_pos_left (hp z) _))⟩

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Print
section

/-! Polynomial-time printing on binary requests. The time and the group
length are coherent inputs. Only the precision and capacity go to the printer. -/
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

variable {P W : ℕ → ℕ} {I : ∀ z, Fin (W z)}
def flagAddress (m i j : ℕ) := if j < m then j else m+i

theorem flagAddress_exact (m : ℕ) (i : Fin n) (j : Fin (m+1)) :
    flagAddress m i.val j.val = (flagLayout m i (.inl j)).val := by
  obtain ⟨u,rfl⟩ := (flat m 1).surjective j
  cases u with
  | inl u => simp [flagAddress,flagLayout,promote,flat]
  | inr u =>
    have hu : u = 0 := Subsingleton.elim _ _
    subst u
    have he {b : ℕ} (e : Layout n 1 b) :
        m + (e (.inl 0)).val = (promote (flat m n) e (.inl (flat m 1 (.inr 0)))).val := by
      simp [promote,flat]
    have h := he (localLayout (oneWire i))
    rw [layout_active] at h
    refine Eq.trans ?_ h
    change flagAddress m i.val (m+(0:ℕ)) = m+i.val
    simp [flagAddress]

theorem flag_uniform (hp : Fast P) (hw : Fast W) (hi : Fast (fun z => (I z).val)) :
    Uniform parameters (fun z => 2*P z+4+W z) (fun z => flag (P z) (I z)) := by
  have hc : Fast (fun z => 2*P z+4) := fadd (fmul (fast_const 2) hp) (fast_const 4)
  have ht := fast_id (α:=ℕ × ℕ)
  have ha : Fast (fun x : ℕ × ℕ => flagAddress (2*P x.1+4) (I x.1).val x.2) :=
    A2TM.choose (EffectiveLibraryBinary.nat_lt.comp (ht.snd.pair (hc.comp ht.fst)))
      ht.snd ((fadd hc hi).comp ht.fst)
  have h := SmallUniform.uniform_reindex Twos.Phase.uniform hp
  exact Rewire.uniform (M:=fun z => 2*P z+4+W z) h
    (fun z => flagLayout (2*P z+4) (I z)) id (SmallUniform.binary_k _) _
    (fadd hc hw) (fun _ => rfl) (fun z => flagAddress (2*P z+4) (I z).val) ha
    (fun z => flagAddress_exact _ _)

theorem flags_uniform (hp : Fast P) (hw : Fast W) (hn : ∀ z, 0 < W z) :
    Uniform parameters (fun z => 2*P z+4+W z) (fun z => flags (P z) (W z)) := by
  let R := fun z i => flag (P z) (atWire (hn z) i)
  have he : SmallUniform.rows R W = (fun z => flags (P z) (W z)) := by
    funext z
    rw [flags,← atWire_list (hn z),List.flatMap_map]
    rfl
  rw [← he]
  refine uniform_range R (fadd (fadd (fmul (fast_const 2) hp) (fast_const 4)) hw) hw ?_ ?_
  · intro z
    rw [he]
    change W z ≤ (flags (P z) (W z)).length
    rw [flags_length]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · exact flag_uniform (I:=fun z => atWire (hn z.unpair.1) z.unpair.2)
      (hp.comp TMPair.unpair.fst) (hw.comp TMPair.unpair.fst) (atWire_fast hw hn)

theorem flags_inverse_uniform (hp : Fast P) (hw : Fast W) (hn : ∀ z, 0 < W z) :
    Uniform parameters (fun z => 2*P z+4+W z) (fun z => dagger (flags (P z) (W z))) :=
  TMAdjoint.uniform_dagger (flags_uniform hp hw hn)

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Copies
section

/-! Pullbacks are taken on test functions as in Transfer. Other copies
can remain entangled with the selected copy. -/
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

open Transfer (signAll unitOp copyUnit dual)

def pull (f : Group r → ℂ) (x : Group r) := scale x * f (opposite x)

def restSign (x : Group r) (t : Fin r) : ℂ :=
  ∏ j ∈ Finset.univ.erase t, signAll (x j)

theorem scale_split (x : Group r) (t : Fin r) :
    scale x = signAll (x t) * restSign x t :=
  (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)).symm

theorem opposite_update (x : Group r) (t : Fin r) (J : Finset (Modes r)) :
    opposite (Function.update x t J) = Function.update (opposite x) t Jᶜ := by
  funext j
  by_cases h : j = t
  · subst j
    simp [opposite]
  · simp [opposite,Function.update_of_ne h]

theorem restSign_update (x : Group r) (t : Fin r) (J : Finset (Modes r)) :
    restSign (Function.update x t J) t = restSign x t := by
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

theorem factor_pull (f : Group r → ℂ) (x : Group r) (t : Fin r) :
    (fun J => pull f (Function.update x t J)) =
    (fun J => restSign x t * dual (fun K => f (Function.update (opposite x) t K)) J) := by
  funext J
  rw [pull,scale_split _ t,restSign_update,Function.update_self,opposite_update,dual]
  ring

theorem unit_factor (u v : Modes r) (b : ℂ) (f : Transfer.Test (r+r)) (J : Finset (Modes r)) :
    unitOp u v (fun K => b * f K) J = b * unitOp u v f J := by
  simp only [unitOp,Transfer.create,Transfer.remove]
  split_ifs <;> ring

theorem copy_intertwining (f : Group r → ℂ) (x : Group r) (t : Fin r) (u v : Modes r) :
    copyUnit t u v (pull f) x =
      (if u = v then pull f x else 0) - pull (copyUnit t v u f) x := by
  rw [copyUnit,factor_pull,unit_factor,Transfer.exterior_intertwining]
  simp only [pull,dual,copyUnit,opposite]
  rw [show Function.update (opposite x) t (x t)ᶜ = opposite x from Function.update_eq_self _ _]
  rw [scale_split x t]
  split <;> ring

def collective (u v : Modes r) (f : Group r → ℂ) (x : Group r) :=
  ∑ t, copyUnit t u v f x

theorem collective_intertwining (f : Group r → ℂ) (x : Group r) (u v : Modes r) :
    collective u v (pull f) x = (if u = v then (r:ℂ) * pull f x else 0) -
      pull (collective v u f) x := by
  rw [collective]
  simp only [copy_intertwining,Finset.sum_sub_distrib]
  simp [collective,pull,Finset.mul_sum]

theorem scale_norm (x : Group r) : ‖scale x‖ = 1 := by simp [scale,signAll,norm_prod]

theorem group_superposition {ι : Type} [Fintype ι] (X : ι → Group r) (a : ι → ℂ) :
    run (complement (cells r)) (∑ i, a i • ket (occupancy (X i))) =
      ∑ i, (a i * scale (X i)) • ket (occupancy (opposite (X i))) := by
  simp only [map_sum,map_smul,group_run,smul_smul]

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Orientation
section

/-! The order sign of (I,Iᶜ) differs from the cheap diagonal by a fixed
constant on a fixed exterior degree.  Count the inversions between the
two increasing lists by the number of smaller elements of Iᶜ per row. -/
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

open Transfer (signAt signAll)

def crossings (I : Finset (Fin n)) : ℕ :=
  ∑ i ∈ I, (Iᶜ.filter (· < i)).card

theorem internal_sign (I : Finset (Fin n)) :
    (∏ i ∈ I, signAt i I) = (-1:ℂ)^(I.card.choose 2) := by
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert a I h ih =>
    have ha : a ∉ I := fun h' => (lt_irrefl a) (h _ h')
    have he : ∏ i ∈ I, signAt i (insert a I) = ∏ i ∈ I, signAt i I := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Transfer.signAt_insert ha,if_neg (not_lt.mpr (h i hi).le)]
    have e : I.filter (· < a) = I := Finset.filter_true_of_mem h
    rw [Finset.prod_insert ha,he,ih,Transfer.signAt_insert ha,if_neg (lt_irrefl a),
      Finset.card_insert_of_notMem ha,Nat.choose_succ_succ I.card 1,Nat.choose_one_right,pow_add]
    simp [signAt,e]

theorem order_sign (I : Finset (Fin n)) :
    signAll I = (-1:ℂ)^(I.card.choose 2) * (-1:ℂ)^crossings I := by
  unfold signAll crossings
  simp_rw [← Transfer.signAt_compl _ I]
  rw [Finset.prod_mul_distrib,internal_sign,← Finset.prod_pow_eq_pow_sum]
  rfl

def shuffleSign (x : Group r) := ∏ i, (-1:ℂ)^crossings (x i)
def orientation (r : ℕ) : ℂ := ((-1:ℂ)^(r.choose 2))^r

theorem canonical_scale {x : Group r} (hm : middle x) :
    scale x = orientation r * shuffleSign x := by
  have e (i : Fin r) : signAll (x i) = (-1:ℂ)^(r.choose 2) * (-1:ℂ)^crossings (x i) := by
    rw [order_sign,hm]
  simp only [scale,e,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,orientation,shuffleSign]

theorem canonical_run {x : Group r} (hm : middle x) :
    run (complement (cells r)) (ket (occupancy x)) =
      orientation r • (shuffleSign x • ket (occupancy (opposite x))) := by
  rw [group_run,canonical_scale hm,smul_smul]

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Tensor
section

/-! Ordered rows, physical row permutations and normalized alternating weights. -/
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

abbrev Rows (r : ℕ) := Fin r → Fin r → Modes r
abbrev Orders (r : ℕ) := Fin r → Equiv.Perm (Fin r)
def sortedRows (x : Group r) (h : middle x) : Rows r :=
  fun i j => (x i).orderEmbOfFin (h i) j
def permRows (x : Group r) (h : middle x) (σ : Orders r) : Rows r :=
  fun i => sortedRows x h i ∘ (σ i).symm

def rowSign (σ : Equiv.Perm (Fin r)) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
def rowScale (r : ℕ) : ℂ := (Real.sqrt (Nat.factorial r : ℝ) : ℂ)⁻¹
def orderAmplitude (σ : Orders r) : ℂ := ∏ i, rowScale r * rowSign (σ i)

theorem sorted_strict (x : Group r) (h : middle x) (i : Fin r) :
    StrictMono (sortedRows x h i) := ((x i).orderEmbOfFin (h i)).strictMono

theorem sorted_onto (x : Group r) (h : middle x) (i : Fin r) (a : Modes r) :
    (∃ j, sortedRows x h i j = a) ↔ a ∈ x i := by
  change a ∈ Set.range ((x i).orderEmbOfFin (h i)) ↔ _
  rw [Finset.range_orderEmbOfFin]
  rfl

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Precision
section

/-! The model prints a digital signed angle once. Quantizing the pulse time
on [-1,1] costs at most n·2⁻ᵖ for all lengths up to the group capacity n. -/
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

open BitCircuit (code)
open ElementaryFixed (quant)
variable {t u : ℝ}
def correction (k : ℕ) (t : ℝ) := Complex.exp (Complex.I * (t:ℂ) * k)

theorem correction_norm (k : ℕ) (t : ℝ) : ‖correction k t‖ = 1 := by
  rw [correction,Complex.norm_exp]
  simp

theorem correction_scalar (k : ℕ) (t : ℝ) (x : ℂ) :
    Complex.exp (-Complex.I * (t:ℂ) * (x - k)) =
      correction k t * Complex.exp (-Complex.I * (t:ℂ) * x) :=
  Transfer.corrected_phase _ _ _

theorem correction_lipschitz (k : ℕ) (u t : ℝ) :
    ‖correction k u - correction k t‖ ≤ |u-t| * k := by
  have he : correction k u - correction k t =
      (Complex.exp (Complex.I * (((u-t)*k:ℝ):ℂ)) - 1) * correction k t := by
    rw [sub_mul,one_mul,correction,correction,← Complex.exp_add]
    push_cast
    congr 2
    ring
  rw [he,norm_mul,correction_norm,mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs,abs_mul,Nat.abs_cast]

theorem correction_quantized (p n : ℕ) (x : Bits n) (ht : |t| ≤ 1) :
    ‖correction (occupiedCount x) (decode p (code (quant p t))) -
      correction (occupiedCount x) t‖ ≤ ((2:ℝ)^p)⁻¹ * n := by
  rw [PulseSlot.Signed.decode_quant p ht]
  have hc : occupiedCount x ≤ n :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_univ.trans (Fintype.card_fin n))
  exact (correction_lipschitz _ _ _).trans
    (mul_le_mul (QueryPrecision.time_error p ht) (Nat.cast_le.mpr hc)
      (Nat.cast_nonneg _) (by positivity))

theorem clock_rate (A a : ℝ) (L : ℕ) (hn : (n:ℝ) ≤ Real.exp (a*L)) :
    ((2:ℝ)^(QueryPrecision.bits (A+a) L))⁻¹ * n ≤ Real.exp (-A*L) := by
  refine (mul_le_mul (QueryPrecision.precision (A+a) L) hn (Nat.cast_nonneg _)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem flags_precision (A a : ℝ) (L : ℕ) (hn : (n:ℝ) ≤ Real.exp (a*L))
    (x : Bits n) (ht : |t| ≤ 1) :
    let p := QueryPrecision.bits (A+a) L
    let b := join (code (quant p t)) x
    ‖run (flags p n) (ket b) - correction (occupiedCount x) t • ket b‖ ≤ Real.exp (-A*L) := by
  intro p b
  unfold b
  rw [flags_run,← sub_smul,norm_smul]
  have hket (b : Bits (2*p+4+n)) : ‖ket b‖ = 1 := by simp [ket]
  rw [hket,mul_one]
  exact (correction_quantized p n x ht).trans (clock_rate A a L hn)

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Joint
section

/-! Group Hamiltonians on joint word and exterior amplitudes. Summing the
diagonal contribution over the occupied data positions gives exactly the
active length. No separability of the data and auxiliary systems is used. -/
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

abbrev Letters (k r : ℕ) := Fin k → Modes r
abbrev Joint (k r : ℕ) := Letters k r → Group r → ℂ

def complemented (f : Joint k r) : Joint k r := fun w => pull (f w)

def lanes (dual : Bool) (f : Joint k r) (w : Letters k r) (x : Group r) : ℂ :=
  ∑ i : Fin k, ∑ u : Modes r,
    collective (if dual then u else w i) (if dual then w i else u)
      (f (Function.update w i u)) x

theorem one_lane (f : Joint k r) (w : Letters k r) (x : Group r) (i : Fin k) :
    (∑ u : Modes r, collective u (w i) (complemented f (Function.update w i u)) x) =
      (r:ℂ) * complemented f w x -
      scale x * ∑ u : Modes r, collective (w i) u (f (Function.update w i u)) (opposite x) := by
  unfold complemented
  simp only [collective_intertwining,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    if_true,Function.update_eq_self,pull,Finset.mul_sum]

theorem all_lanes (f : Joint k r) (w : Letters k r) (x : Group r) :
    lanes true (complemented f) w x = (k:ℂ) * (r * complemented f w x) -
      complemented (lanes false f) w x := by
  unfold lanes
  simp only [if_true, Bool.false_eq_true,if_false,one_lane,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [complemented,pull,Finset.mul_sum]

def generator (dual : Bool) (f : Joint k r) (w : Letters k r) (x : Group r) : ℂ :=
  (if dual then -lanes dual f w x else lanes dual f w x) / r

theorem generator_correct (hr : 0 < r) (f : Joint k r) (w : Letters k r) (x : Group r) :
    generator true (complemented f) w x =
      complemented (generator false f) w x - (k:ℂ) * complemented f w x := by
  have h : (r:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  simp only [generator,Bool.false_eq_true,if_false,if_true,all_lanes,complemented,pull]
  field_simp
  ring

theorem collective_add (u v : Modes r) (f g : Group r → ℂ) (x : Group r) :
    collective u v (fun y => f y + g y) x = collective u v f x + collective u v g x := by
  unfold collective
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Transfer.copyUnit,Transfer.unitOp,Transfer.remove,Transfer.create]
  split_ifs <;> ring

theorem collective_scale (u v : Modes r) (c : ℂ) (f : Group r → ℂ) (x : Group r) :
    collective u v (fun y => c * f y) x = c * collective u v f x := by
  unfold collective
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => unit_factor _ _ _ _ _

theorem generator_add (dual : Bool) (f g : Joint k r) (w : Letters k r) (x : Group r) :
    generator dual (fun w y => f w y + g w y) w x =
      generator dual f w x + generator dual g w x := by
  simp only [generator,lanes,collective_add,Finset.sum_add_distrib]
  split <;> ring

theorem generator_scale (dual : Bool) (c : ℂ) (f : Joint k r) (w : Letters k r) (x : Group r) :
    generator dual (fun w y => c * f w y) w x = c * generator dual f w x := by
  simp only [generator,lanes,collective_scale,← Finset.mul_sum]
  split <;> ring

end FourierSchur.ExteriorDual

end
end

-- Exterior Compress Group
section

/-! Exact simultaneous compression of all rows of one exterior group.
Only the order state, independent of the occupied subset, remains live
beside the contiguous bitmap. All arithmetic and sorting work is clean. -/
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

theorem row_ket (x : Bits (r*m)) :
    state (rows r m) (fun i => ket (read (rows r m) x i)) = ket x := by
  apply PiLp.ext
  intro b
  rw [state_at]
  by_cases h : b = x
  · subst b
    simp [ket]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ((read (rows r m)).injective.ne h)
  change read (rows r m) b i ≠ read (rows r m) x i at hi
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ket,hi])]
  simp [ket,h]

theorem flatten (z : ℕ) (hu : p = m+z) (h : m ≤ p) (x : Bits (r*m)) :
    transport (Stripe.split r m z hu)
      (state (rows r p) (fun i => ReachPad h (ket (read (rows r m) x i)))) =
    clean (r*m) (r*z) (ket x) := by
  subst p
  have he := Stripe.tensor x (fun _ => ket (zeros z))
  rw [show state (rows r z) (fun _ => ket (zeros z)) = ket (zeros (r*z)) from
    GridTensor.state_zero _,tagged_ket] at he
  simp only [ReachPad_add,clean_ket]
  simp only [tagged_ket] at he
  exact he

theorem unstripe (x : Bits (r*m)) (y : Bits (r*n)) :
    transport (Stripe.merge r m n)
      (ket ((read (rows r (m+n))).symm (fun i =>
          join (read (rows r m) x i) (read (rows r n) y i)))) =
    ket (join x y) := by
  rw [transport_ket]
  apply congrArg ket
  funext i
  obtain ⟨a,rfl⟩ := (Stripe.merge r m n).surjective i
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  have h : (read (rows r (m+n))).symm (fun i =>
       join (read (rows r m) x i) (read (rows r n) y i)) = join x y ∘ Stripe.merge r m n := by
    apply (read (rows r (m+n))).injective
    rw [Equiv.apply_symm_apply]
    exact funext fun i => (Stripe.joined x y i).symm
  exact congrFun h a

abbrev col (r : ℕ) := r * indexBits r (r+r)
abbrev perRow (r : ℕ) := room r (r+r)
abbrev work (r : ℕ) := perRow r - dst r (r+r)
abbrev total (r : ℕ) := r*col r + cells r + r*work r

theorem partition (r : ℕ) : perRow r = dst r (r+r) + work r :=
  (Nat.add_sub_of_le (target_le r (r+r))).symm

def record (σ : Orders r) : Bits (r*col r) :=
  (read (rows r (col r))).symm (fun i => serial (r+r) (σ i))

theorem occupation (x : ExteriorDual.Group r) (h : middle x) (i : Fin r) :
    read (rows r (r+r)) (occupancy x) i = present (sortedRows x h i) := by
  funext j
  rw [read_at]
  change occupancy x (finProdFinEquiv (i,j)) = _
  rw [ExteriorDual.occupancy_read,present]
  exact decide_eq_decide.mpr (ExteriorDual.sorted_onto x h i j).symm

def joinedRows (σ : Orders r) (x : ExteriorDual.Group r) : Bits (r*dst r (r+r)) :=
  (read (rows r (dst r (r+r)))).symm
    (fun i => join (read (rows r (col r)) (record σ) i)
      (read (rows r (r+r)) (occupancy x) i))

theorem packet_row (σ : Orders r) (x : ExteriorDual.Group r) (h : middle x) (i : Fin r) :
    read (rows r (dst r (r+r))) (joinedRows σ x) i = packet (sortedRows x h i) (σ i) := by
  simp only [joinedRows,record,Equiv.apply_symm_apply,occupation x h,packet]

def raw (hr : 0<r) : Circuit (r*perRow r) :=
  Bank.bank (fun _ : Fin r => circuit hr (by omega : 2 ≤ r+r) (by omega))

def rawIn (w : Rows r) :=
  state (rows r (perRow r)) (fun i => ReachPad (source_le r (r+r)) (ket (letters (w i))))

theorem raw_run (hr : 0<r) (x : ExteriorDual.Group r) (h : middle x) (σ : Orders r) :
    run (raw hr) (rawIn (permRows x h σ)) =
      state (rows r (perRow r)) (fun i => ReachPad (target_le r (r+r))
        (ket (read (rows r (dst r (r+r))) (joinedRows σ x) i))) := by
  rw [raw,rawIn,Bank.run_bank]
  apply congrArg (state (rows r (perRow r)))
  funext i
  rw [packet_row σ x h]
  exact compress_word hr _ _ (sortedRows x h i) (ExteriorDual.sorted_strict x h i) (σ i)

def bundle (hr : 0<r) : Circuit (total r) :=
  relabel (liftWires (Stripe.merge r (col r) (r+r)) (r*work r))
    (relabel (Stripe.split r (dst r (r+r)) (work r) (partition r)) (raw hr))

def wordState (w : Rows r) : Space (total r) :=
  transport (liftWires (Stripe.merge r (col r) (r+r)) (r*work r))
    (transport (Stripe.split r (dst r (r+r)) (work r) (partition r)) (rawIn w))

def packedState (σ : Orders r) (x : ExteriorDual.Group r) : Space (total r) :=
  clean _ (r*work r) (ket (join (record σ) (occupancy x)))

theorem bundle_run (hr : 0<r) (x : ExteriorDual.Group r) (h : middle x) (σ : Orders r) :
    run (bundle hr) (wordState (permRows x h σ)) = packedState σ x := by
  rw [bundle,wordState,run_relabel,run_relabel,raw_run,flatten,transport_clean]
  rw [show transport (Stripe.merge r (col r) (r+r)) (ket (joinedRows σ x)) =
      ket (join (record σ) (occupancy x)) from unstripe _ _]
  rfl

def alternating (x : ExteriorDual.Group r) (h : middle x) :=
  ∑ σ : Orders r, orderAmplitude σ • wordState (permRows x h σ)
def compressed (x : ExteriorDual.Group r) :=
  ∑ σ : Orders r, orderAmplitude σ • packedState σ x

theorem compress_group (hr : 0<r) (x : ExteriorDual.Group r) (h : middle x) :
    run (bundle hr) (alternating x h) = compressed x := by
  simp only [alternating,compressed,map_sum,map_smul,bundle_run]

theorem expand_group (hr : 0<r) (x : ExteriorDual.Group r) (h : middle x) :
    run (dagger (bundle hr)) (compressed x) = alternating x h := by
  rw [← compress_group hr x h,run_dagger,LinearIsometryEquiv.symm_apply_apply]

end FourierSchur.ExteriorCompress

end
end

-- Exterior Dual Create
section

/-! Moving a matrix unit through one exterior creator. -/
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

theorem skew_create (a b : Fin d) (f : Test d) : create a (create b f) = -(create b (create a f)) := by
  funext I
  by_cases ha : a ∈ I
  · simp [create,ha]
  by_cases hb : b ∈ I
  · simp [create,hb]
  rcases lt_trichotomy a b with h|h|h
  · simp [create,ha,hb,h.ne,h.ne',Transfer.signAt_insert ha,Transfer.signAt_insert hb,h,
      not_lt.mpr h.le,Finset.insert_comm a]
    ring
  · subst b
    simp [create]
  · simp [create,ha,hb,h.ne,h.ne',Transfer.signAt_insert ha,Transfer.signAt_insert hb,h,
      not_lt.mpr h.le,Finset.insert_comm a]
    ring

theorem create_add (a : Fin d) (f g : Test d) : create a (f + g) = create a f + create a g := by
  funext I
  by_cases ha : a ∈ I <;> simp [create,ha,mul_add]

theorem remove_neg (a : Fin d) (f : Test d) : remove a (-f) = -(remove a f) := by
  funext I
  by_cases ha : a ∈ I <;> simp [remove,ha]

theorem commute_create (a u v : Fin d) (f : Test d) :
    create a (unitOp u v f) =
      unitOp u v (create a f) + if a = v then create u f else 0 := by
  unfold unitOp
  funext I
  have h := Transfer.car v a (create u f) I
  rw [skew_create a u,remove_neg,Pi.neg_apply] at h
  rw [← sub_eq_add_neg] at h
  rw [Pi.add_apply,add_comm,← sub_eq_iff_eq_add,h]
  by_cases he : a = v <;> simp [he,eq_comm]

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Operators
section

/-! Operator form of the correction. The proof works on the entire
two-word system, with no choice of eigenbasis and no product-state premise. -/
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

abbrev Basis (k r : ℕ) := Letters k r × Group r
abbrev Vector (k r : ℕ) := EuclideanSpace ℂ (Basis k r)
abbrev Operator (k r : ℕ) := Vector k r →L[ℂ] Vector k r

def read (f : Vector k r) : Joint k r := fun w x => f (w,x)

def transform (k r : ℕ) : Operator k r :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun f => WithLp.toLp 2 (fun i => complemented (read f) i.1 i.2)
       map_add' := by
         intro f g
         apply PiLp.ext
         intro i
         change scale i.2 * (f (i.1,opposite i.2) + g (i.1,opposite i.2)) = _
         exact mul_add _ _ _
       map_smul' := by
         intro c f
         apply PiLp.ext
         intro i
         change scale i.2 * (c * f (i.1,opposite i.2)) = c * (scale i.2 * f (i.1,opposite i.2))
         ring } : Vector k r →ₗ[ℂ] Vector k r)

def H (k r : ℕ) (dual : Bool) : Operator k r :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun f => WithLp.toLp 2 (fun i => generator dual (read f) i.1 i.2)
       map_add' := by
         intro f g
         apply PiLp.ext
         intro i
         exact generator_add dual (read f) (read g) i.1 i.2
       map_smul' := by
         intro c f
         apply PiLp.ext
         intro i
         exact generator_scale dual c (read f) i.1 i.2 } : Vector k r →ₗ[ℂ] Vector k r)

theorem H_correct (hr : 0 < r) (f : Vector k r) :
    H k r true (transform k r f) = transform k r (H k r false f) - (k:ℂ) • transform k r f := by
  apply PiLp.ext
  intro i
  exact generator_correct hr (read f) i.1 i.2

open NormedSpace

theorem identity_exp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (z : ℂ) : exp (z • (1 : E →L[ℂ] E)) = Complex.exp z • (1 : E →L[ℂ] E) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have h := NormedSpace.map_exp (algebraMap ℂ (E →L[ℂ] E)) (continuous_algebraMap _ _) z
  rw [Complex.exp_eq_exp_ℂ]
  simpa only [Algebra.algebraMap_eq_smul_one] using h.symm

def pulse (k r : ℕ) (dual : Bool) (t : ℝ) : Operator k r :=
  exp ((-Complex.I * (t:ℂ)) • H k r dual)

theorem pulse_correct (hr : 0 < r) (t : ℝ) (f : Vector k r) :
    pulse k r true t (transform k r f) =
      Complex.exp (Complex.I * (t:ℂ) * k) • transform k r (pulse k r false t f) := by
  let +nondep : NormedAlgebra ℚ (Operator k r) := .restrictScalars ℚ ℂ _
  let B := (-Complex.I * (t:ℂ)) • H k r false
  let C := (-Complex.I * (t:ℂ)) • H k r true
  let a := Complex.I * (t:ℂ) * k
  have hi (v : Vector k r) : C (transform k r v) =
      transform k r ((a • (1 : Operator k r) + B) v) := by
    unfold B C a
    rw [_root_.smul_apply,H_correct hr,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,
      one_apply_eq_self,map_add,map_smul,map_smul,smul_sub,smul_smul]
    simp only [neg_mul,neg_smul,sub_neg_eq_add,add_comm]
  have h := OriginalAlphabet.exp_intertwine (transform k r) _ _ hi f
  have hcomm : Commute (a • (1 : Operator k r)) B := (Commute.one_left B).smul_left a
  rw [exp_add_of_commute hcomm,identity_exp,smul_mul_assoc,one_mul,
    _root_.smul_apply,map_smul] at h
  exact h

end FourierSchur.ExteriorDual

end
end

-- Exterior Compress Batch
section

/-! A single binary printer for the full bank and its inverse. -/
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

def layoutAddr (r i : ℕ) :=
  if i < r*(col r+(r+r)) then Stripe.addr r (col r) (r+r) i else i

theorem lifted (u m n t : ℕ) (i : Fin (u*(m+n)+t)) :
    (if i.val < u*(m+n) then Stripe.addr u m n i.val else i.val) =
      (liftWires (Stripe.merge u m n) t i).val := by
  obtain ⟨y,rfl⟩ := (finSumFinEquiv : Fin (u*(m+n)) ⊕ Fin t ≃ _).surjective i
  cases y with
  | inl j =>
    simp only [liftWires,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl]
    change (if j.val < _ then _ else _) = (Stripe.merge u m n j).val
    rw [if_pos j.isLt]
    exact Stripe.addr_eq _ _ _ _
  | inr j =>
    simp only [liftWires,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inr]
    change (if u*(m+n)+j.val < _ then _ else u*(m+n)+j.val) = u*m+u*n+j.val
    rw [if_neg (by omega),Nat.mul_add]

theorem codec_pos {m n : ℕ} (F : BinaryMap n m) (G : BinaryMap m n) : 0 < (codec F G).length := by
  rw [codec,bridge_length _ G.pos]
  exact F.pos.trans_le (Nat.le_add_left _ _)

variable {f : ℕ → ℕ}

theorem col_fast (hf : Fast f) : Fast (fun q => col (f q)) :=
  nprod hf (indexBits_fast hf (nplus hf hf))
theorem cells_fast (hf : Fast f) : Fast (fun q => cells (f q)) :=
  nprod hf (nplus hf hf)
theorem width_fast (hf : Fast f) : Fast (fun q => perRow (f q)) :=
  room_fast hf (nplus hf hf)
theorem work_fast (hf : Fast f) : Fast (fun q => work (f q)) :=
  nat_sub.comp ((width_fast hf).pair (dst_fast hf (nplus hf hf)))
theorem total_fast (hf : Fast f) : Fast (fun q => total (f q)) :=
  nplus (nplus (nprod hf (col_fast hf)) (cells_fast hf)) (nprod hf (work_fast hf))
theorem lifted_fast {g m n : ℕ → ℕ} (hg : Fast g) (hm : Fast m) (hn : Fast n) :
    Fast (fun q : ℕ × ℕ => if q.2 < g q.1*(m q.1+n q.1)
      then Stripe.addr (g q.1) (m q.1) (n q.1) q.2 else q.2) := by
  have h := fast_id (α:=ℕ × ℕ)
  have hu := nprod hg (nplus hm hn)
  exact A2TM.choose (nat_lt.comp (h.snd.pair (hu.comp h.fst)))
    (Stripe.addr_fast hg hm hn) h.snd

theorem layout_fast (hf : Fast f) :
    Fast (fun q : ℕ × ℕ => layoutAddr (f q.1) q.2) :=
  lifted_fast (g:=f) (m:=fun q => col (f q)) (n:=fun q => f q+f q) hf (col_fast hf) (nplus hf hf)

theorem raw_print (hf : Fast f) (hr : ∀ q, 0<f q) :
    Uniform parameters (fun q => f q * perRow (f q)) (fun q => raw (hr q)) := by
  have h := (printed hf (nplus hf hf) hr (fun q => by have := hr q;omega)
    (fun q => Nat.le_add_right ..)).1
  exact Bank.uniform (D:=fun q _ => circuit (hr q) (by have := hr q;omega : 2 ≤ f q+f q)
    (Nat.le_add_right ..)) hr hf (width_fast hf)
    (SmallUniform.uniform_reindex h TMPair.unpair.fst) (fun _ _ => codec_pos _ _)

theorem bundle_print (hf : Fast f) (hr : ∀ q, 0<f q) :
    Uniform parameters (fun q => total (f q)) (fun q => bundle (hr q)) ∧
    Uniform parameters (fun q => total (f q)) (fun q => dagger (bundle (hr q))) := by
  have hb := Stripe.generated hf (dst_fast hf (nplus hf hf)) (work_fast hf)
    (fun _ => partition _) (raw_print hf hr)
  have hh := Stripe.uniform
    (fun q => liftWires (Stripe.merge (f q) (col (f q)) (f q+f q)) (f q*work (f q)))
    (fun q => layoutAddr (f q)) (layout_fast hf) (fun _ => lifted _ _ _ _)
    (total_fast hf) hb
  exact ⟨hh,TMAdjoint.uniform_dagger hh⟩

theorem bundle_fee (hr : 0<r) :
    (bundle hr).length ≤ r*(12*perRow r) ∧ (dagger (bundle hr)).length = (bundle hr).length := by
  refine ⟨?_,dagger_cost _⟩
  rw [bundle,relabel_length,relabel_length]
  exact (Bank.length_bank _ (fun _ => ⟨Nat.zero_le _,fee hr _ _⟩)).2

end FourierSchur.ExteriorCompress

end
end
