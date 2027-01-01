import FourierSchur.Permutations.StableOrder
import FourierSchur.Uniformity.BranchBchRate
import FourierSchur.RowOperations.RowRecursionSplitLength
import FourierSchur.Interactions.WindowMarks
set_option Elab.async true

-- Permutation Preparation Init Fill
section

/-! Compute the M preparation bounds directly from the quantum length.
The map and its inverse keep the whole Fourier image register untouched. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.PermutationPreparation
open Model SmallUniform
open NandCompiler (ket join zeros)
open BitCircuit (code)
open InitUniform (w)
open scoped Classical
variable {M d : ℕ}

abbrev frameSize (M : ℕ) := (FourierCode.code M).wires
abbrev dataSize (M d : ℕ) := M*w d
abbrev short (M d : ℕ) := frameSize M + dataSize M d
abbrev long (M d : ℕ) := frameSize M + (dataSize M d + dataSize M d)
abbrev label (z : InitLayout.Index M) := (FourierCode.code M).input z

theorem header_fits (M : ℕ) : SmallValid.bits (M+1) ≤ frameSize M :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem frame_pos (hm : 2≤M) : 0<frameSize M :=
  (pvHead_pos hm).trans_le (header_fits M)

theorem data_pos (hm : 2≤M) (hd : 2≤d) : 0<dataSize M d :=
  Nat.mul_pos (by omega) (Nat.clog_pos (by decide) hd)

theorem header_read (z : InitLayout.Index M) {v : ℕ → Bool} (h : AtBits v 0 (label z)) :
    Reads v id (code z.1) := by
  intro i
  let p : Fin (frameSize M) := ⟨i.val,i.isLt.trans_le (header_fits M)⟩
  refine (reads_seq h p).trans ?_
  change FourierCode.pack M _ (FourierCode.fields (FourierCode.images z)) p = _
  rw [FourierCode.at_bit _ 0 i p (by simp [p])]
  exact (fin_numbered z.1 i).symm

def limit (hd : 2≤d) (M i : ℕ) : BinaryMap (short M d) (w d) :=
  pvCut hd ((header_fits M).trans (Nat.le_add_right _ _)) i 0
    (fixedWord_safe (short M d) (d-1) _)

def fill (hm : 2≤M) (hd : 2≤d) : BinaryMap (short M d) (long M d) :=
  (BinaryMap.fst (frame_pos hm) (dataSize M d)).pair
    ((BinaryMap.tab (limit hd M) (pvCutFee M d) (fun _ => le_rfl) (by omega : 0<M)).pair
      (BinaryMap.snd (frameSize M) (data_pos hm hd)))

def drop (hm : 2≤M) (hd : 2≤d) : BinaryMap (long M d) (short M d) :=
  (BinaryMap.fst (frame_pos hm) (dataSize M d + dataSize M d)).pair
    ((BinaryMap.snd (dataSize M d) (data_pos hm hd)).comp
      (BinaryMap.snd (frameSize M) (Nat.add_pos_left (data_pos hm hd) _)))

def high (hd : 2≤d) (k : Fin (M+1)) (i : Fin M) : Fin d :=
  if i.val < k.val then ⟨d-1,by omega⟩ else ⟨0,by omega⟩

theorem high_eq (hd : 2≤d) (k : Fin (M+1)) :
    bounds d k = SchurCode.pack (fun i => code (high hd k i)) := by
  change SchurCode.pack (fun i => cosetBit (InitUniform.boundDigit d k i)) = _
  apply congrArg SchurCode.pack
  funext i j
  rw [fin_numbered (high hd k i) j]
  change (InitUniform.boundDigit d k i).val.testBit j.val = (high hd k i).val.testBit j.val
  by_cases h : i.val < k.val
  · rw [InitUniform.bound_val hd k i h,high,if_pos h]
  · simp [InitUniform.boundDigit,high,h]

theorem limit_run (hd : 2≤d) (z : InitLayout.Index M) (y : Bits (dataSize M d)) (i : Fin M) :
    ComputesBits (limit hd M i.val) (join (label z) y) (code (high hd z.1 i)) := by
  refine pvCut_run hd _ i.isLt.le _ _ _ z.1
    (fun _ hv => header_read z (at_join.mp hv).1) ?_ ?_
  · intro hi _ _ hz
    rw [high,if_pos hi]
    exact fixedWord_run hz (d-1) _
  · intro hi
    rw [high,if_neg (not_lt.mpr hi)]

theorem fill_run (hm : 2≤M) (hd : 2≤d) (z : InitLayout.Index M) (y : Bits (dataSize M d)) :
    ComputesBits (fill hm hd) (join (label z) y) (join (label z) (join (bounds d z.1) y)) := by
  rw [high_eq hd z.1]
  exact (ComputesBits.fst (frame_pos hm) _ _).pair
    ((ComputesBits.tab (Z:=fun i => code (high hd z.1 i)) _ _ (limit_run hd z y)).pair
      (ComputesBits.snd (data_pos hm hd) _ _))

theorem drop_run (hm : 2≤M) (hd : 2≤d) (z : InitLayout.Index M) (y : Bits (dataSize M d)) :
    ComputesBits (drop hm hd) (join (label z) (join (bounds d z.1) y)) (join (label z) y) :=
  (ComputesBits.fst (frame_pos hm) _ _).pair
    ((ComputesBits.snd (data_pos hm hd) _ _).comp
      (ComputesBits.snd (Nat.add_pos_left (data_pos hm hd) _) _ _))

abbrev fillRoom (M d : ℕ) := short M d + long M d + (0 + (pvCutFee M d*M + 0)) + (0+(0+0)) + 3

def insert (hm : 2≤M) (hd : 2≤d) : Circuit (fillRoom M d) :=
  codec (fill hm hd) (drop hm hd)

theorem insert_in (M d : ℕ) : short M d ≤ fillRoom M d := by unfold fillRoom; omega
theorem insert_out (M d : ℕ) : long M d ≤ fillRoom M d := by unfold fillRoom; omega

theorem insert_run (hm : 2≤M) (hd : 2≤d) (z : InitLayout.Index M) (y : Bits (dataSize M d)) :
    run (insert hm hd) (basisPad (fillRoom M d) (join (label z) y)) =
      basisPad (fillRoom M d) (join (label z) (join (bounds d z.1) y)) := by
  rw [basisPad_eq (insert_in M d),basisPad_eq (insert_out M d)]
  exact codec_run (fill_run hm hd z y) (drop_run hm hd z y)

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Fill TM
section

/-! Online address tables for inserting and erasing all M bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.PermutationPreparation
open Model Model.Generation EffectiveLibraryBits SmallUniform SmallEraseTM
open EffectiveLibraryBinary (nat_sub)
open InitUniform (w)
variable {m g e : ℕ → ℕ}

theorem frameSize_fast (hm : Fast m) : Fast (fun j => frameSize (m j)) :=
  recordSize_fast.comp hm

theorem dataSize_fast (hm : Fast m) (hd : Fast g) : Fast (fun j => dataSize (m j) (g j)) :=
  nprod hm (index_fast.comp hd)

theorem short_fast (hm : Fast m) (hd : Fast g) : Fast (fun j => short (m j) (g j)) :=
  nplus (frameSize_fast hm) (dataSize_fast hm hd)

theorem long_fast (hm : Fast m) (hd : Fast g) : Fast (fun j => long (m j) (g j)) :=
  nplus (frameSize_fast hm) (nplus (dataSize_fast hm hd) (dataSize_fast hm hd))

theorem limit_print (hm : Fast m) (hd : Fast g) (hi : Fast e) (hp : ∀ j, 2≤g j) :
    BinaryPrinted (fun j => limit (hp j) (m j) (e j)) := by
  have hs := short_fast hm hd
  have hu := TMPair.unpair.fst
  exact pvCut_print hm hd hs hi (fast_const 0) hp
    (fun j => (header_fits (m j)).trans (Nat.le_add_right _ _))
    (fun j => fixedWord_safe _ (g j-1) _)
    (fixedWord_fast (hs.comp hu) ((nat_sub.comp (hd.pair (fast_const 1))).comp hu))

theorem fill_print (hm : Fast m) (hd : Fast g) (hn : ∀ j, 2≤m j) (hp : ∀ j, 2≤g j) :
    BinaryPrinted (fun j => fill (hn j) (hp j)) := by
  have hf := frameSize_fast hm
  have hu := dataSize_fast hm hd
  have hs := short_fast hm hd
  have ht := BinaryPrinted.tab (D:=fun j => limit (hp j) (m j)) hs (index_fast.comp hd)
    (pvCutFee_fast hm hd) hm (fun _ _ => le_rfl) (fun j => by have := hn j; omega)
    (limit_print (hm.comp TMPair.unpair.fst) (hd.comp TMPair.unpair.fst) TMPair.unpair.snd
      (fun j => hp j.unpair.1))
  exact (BinaryPrinted.fst (fun j => frame_pos (hn j)) (fun j => dataSize (m j) (g j))).pair
    (ht.pair (BinaryPrinted.snd hf (fun j => data_pos (hn j) (hp j))) hs hu) hs hf

theorem drop_print (hm : Fast m) (hd : Fast g) (hn : ∀ j, 2≤m j) (hp : ∀ j, 2≤g j) :
    BinaryPrinted (fun j => drop (hn j) (hp j)) := by
  have hf := frameSize_fast hm
  have hu := dataSize_fast hm hd
  have hl := long_fast hm hd
  have ht := fun j => data_pos (hn j) (hp j)
  exact (BinaryPrinted.fst (fun j => frame_pos (hn j))
    (fun j => dataSize (m j) (g j) + dataSize (m j) (g j))).pair
      ((BinaryPrinted.snd hu ht).comp
        (BinaryPrinted.snd hf (fun j => Nat.add_pos_left (ht j) (dataSize (m j) (g j))))
        hl (nplus hu hu)) hl hf

theorem fillRoom_fast (hm : Fast m) (hd : Fast g) :
    Fast (fun j => fillRoom (m j) (g j)) :=
  nplus (nplus (nplus (nplus (short_fast hm hd) (long_fast hm hd))
    (nplus (fast_const 0) (nplus (nprod (pvCutFee_fast hm hd) hm) (fast_const 0))))
      (fast_const (0+(0+0)))) (fast_const 3)

theorem insert_print (hm : Fast m) (hd : Fast g) (hn : ∀ j, 2≤m j) (hp : ∀ j, 2≤g j) :
    Uniform parameters (fun j => fillRoom (m j) (g j)) (fun j => insert (hn j) (hp j)) :=
  codec_print (short_fast hm hd) (long_fast hm hd) (fill_print hm hd hn hp) (drop_print hm hd hn hp)

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Sample
section

/-! The exact list of gates for the simultaneous preparation, carrying the
input permutation register as an orthogonal spectator. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PermutationPreparation
open Model Model.Generation EffectiveLibraryBits SmallUniform SmallEraseTM
open NandCompiler (ket join zeros)
open ShuffleLift (slot)
open Control (flat)
open GridFlagAux (turn)
open SchurControl (carry)
open InitLayout (Input Index)
open Tableaux (Word)
open scoped Classical
variable {M d q N : ℕ} {m g e : ℕ → ℕ}

abbrev spare (M d q : ℕ) := digitRoom M d q + fillRoom M d
abbrev room (M d q : ℕ) := frameSize M + spare M d q

theorem room_in (M d q : ℕ) : frameSize M ≤ room M d q := Nat.le_add_right _ _
theorem spare_in (M d q : ℕ) : digitRoom M d q ≤ spare M d q := Nat.le_add_right _ _
theorem room_fill (M d q : ℕ) : fillRoom M d ≤ room M d q :=
  (Nat.le_add_left ..).trans (Nat.le_add_left ..)
theorem room_out (M d q : ℕ) : short M d ≤ room M d q :=
  (insert_in M d).trans (room_fill M d q)

def entry (hd : 2≤d) (z : Index M) (x : Word z.1.val d) :=
  join (label z) (letters hd z.1 x)

def sample (hd : 2≤d) (a : Input M) : Space (short M d) :=
  ∑ z : Index M, a.val z • ∑ x : Word z.1.val d,
    InitFlag.amplitude z.1.val d • ket (entry hd z x)

def seed (N d : ℕ) (z : Index M) := basisPad N (bounds d z.1)
def draw (hd : 2≤d) (N : ℕ) (z : Index M) :=
  ∑ x : Word z.1.val d, InitFlag.amplitude z.1.val d •
    basisPad N (join (bounds d z.1) (letters hd z.1 x))

def prepare (hm : 2≤M) (hd : 2≤d) (q : ℕ) : Circuit (room M d q) :=
  let E := widen (room_fill M d q) (insert hm hd)
  E ++ carry (frameSize M) (widen (spare_in M d q) (digits (by omega : 0<M) d q)) ++ dagger E

theorem prepare_before (hm : 2≤M) (hd : 2≤d) (q : ℕ) (a : Input M) :
    run (widen (room_fill M d q) (insert hm hd))
      (ReachPad (room_in M d q) (InitWires.src a)) =
    ∑ z : Index M, a.val z • slot (turn (flat (frameSize M) (spare M d q)))
      (label z) (seed (spare M d q) d z) := by
  simp only [InitWires.src,SignPost.load_eq,map_sum,map_smul,seed,cosetSlot]
  refine Finset.sum_congr rfl fun z _ => congrArg (fun u : Space (room M d q) => a.val z • u) ?_
  have he := widen_padded (room_fill M d q) (insert_in M d) (insert_out M d)
    (insert_run hm hd z (zeros (dataSize M d)))
  rw [basisPad_trailing,← basisPad_assoc,basisPad_trailing,basisPad_eq (room_in M d q)] at he
  exact he

theorem bank_pad {a b c : ℕ} (h : a≤b) (g : b≤c) (x : Bits a) :
    basisPad c x = ReachPad g (basisPad b x) := by
  rw [basisPad_eq (h.trans g),basisPad_eq h,ReachPad_comp]

theorem after_one {j k n p : ℕ} {F : Circuit n}
    (h : n≤p) (u : j≤n) (v : k≤n) {x : Bits j} {y : Bits k}
    (e : run F (basisPad n x) = basisPad n y) :
    run (widen h F) (ReachPad (u.trans h) (ket x)) = basisPad p y := by
  rw [← basisPad_eq]
  exact widen_padded h u v e

theorem prepare_after (hm : 2≤M) (hd : 2≤d) (q : ℕ) (a : Input M) :
    run (widen (room_fill M d q) (insert hm hd))
      (ReachPad (room_out M d q) (sample hd a)) =
    ∑ z : Index M, a.val z • slot (turn (flat (frameSize M) (spare M d q)))
      (label z) (draw hd (spare M d q) z) := by
  unfold sample
  change run _ (ReachPad (room_out M d q)
    (∑ z : Index M, a.val z • ∑ x : Word z.1.val d,
      InitFlag.amplitude z.1.val d • (ket (entry hd z x) : Space (short M d)))) = _
  simp only [draw,map_sum,map_smul,cosetSlot]
  refine Finset.sum_congr rfl fun z _ => congrArg (fun u : Space (room M d q) => a.val z • u) ?_
  refine Finset.sum_congr rfl fun x _ => congrArg (InitFlag.amplitude z.1.val d • ·) ?_
  exact after_one (room_fill M d q) (insert_in M d) (insert_out M d)
    (insert_run hm hd z (letters hd z.1 x))

theorem sample_widen (hm : 0<M) (hd : 2≤d) (hq : 0<q) (hu : digitRoom M d q ≤ N)
    (z : Index M) :
    ‖run (widen hu (digits hm d q)) (seed N d z) - draw hd N z‖ ≤ (M:ℝ)*(1/(q:ℝ)) := by
  have ht : dataSize M d + dataSize M d ≤ digitRoom M d q := Nat.le_add_right _ _
  have hs : dataSize M d ≤ digitRoom M d q := (Nat.le_add_right ..).trans ht
  have he : draw hd N z = ReachPad hu (draw hd (digitRoom M d q) z) := by
    simp only [draw,map_sum,map_smul]
    refine Finset.sum_congr rfl fun x _ => congrArg (InitFlag.amplitude z.1.val d • ·) ?_
    exact bank_pad ht hu _
  rw [he,seed,basisPad_eq (hs.trans hu),← ReachPad_comp hs hu,widen_run,
    ← map_sub,LinearIsometry.norm_map,← basisPad_eq]
  exact digits_run hm hd hq z.1

theorem prepare_run (hm : 2≤M) (hd : 2≤d) (hq : 0<q) (a : Input M) :
    ‖run (prepare hm hd q) (ReachPad (room_in M d q) (InitWires.src a)) -
      ReachPad (room_out M d q) (sample hd a)‖ ≤ (M:ℝ)*(1/(q:ℝ)) := by
  have ht := CosetPhysical.controlled (turn (flat (frameSize M) (spare M d q)))
    (@label M) (FourierCode.code M).input.injective
    (widen (spare_in M d q) (digits (by omega : 0<M) d q))
    (seed (spare M d q) d) (draw hd (spare M d q)) ((M:ℝ)*(1/(q:ℝ))) (by positivity)
    (sample_widen (by omega) hd hq (spare_in M d q)) a.val
  rw [a.property,mul_one,← prepare_before hm hd q a,← prepare_after hm hd q a] at ht
  rw [prepare,run_append,run_append,run_dagger,
    ← (run (widen (room_fill M d q) (insert hm hd))).norm_map,
    map_sub,LinearIsometryEquiv.apply_symm_apply]
  exact ht

theorem room_fast (hm : Fast m) (hd : Fast g) (hq : Fast e) :
    Fast (fun j => room (m j) (g j) (e j)) :=
  nplus (frameSize_fast hm) (nplus (digitRoom_fast hm hd hq) (fillRoom_fast hm hd))

theorem prepare_print (hm : Fast m) (hd : Fast g) (hq : Fast e)
    (hn : ∀ j, 2≤m j) (hp : ∀ j, 2≤g j) :
    Uniform parameters (fun j => room (m j) (g j) (e j))
      (fun j => prepare (hn j) (hp j) (e j)) := by
  have hu := widen_uniform (insert_print hm hd hn hp) (room_fast hm hd hq)
    (fun j => room_fill (m j) (g j) (e j))
  have ht := widen_uniform (digits_print hm hd hq (fun j => by have := hn j; omega) hp)
    (nplus (digitRoom_fast hm hd hq) (fillRoom_fast hm hd))
    (fun j => spare_in (m j) (g j) (e j))
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hu (carry_uniform ht (frameSize_fast hm)))
    (TMAdjoint.uniform_dagger hu)

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Expand
section

/-! Align the variable-length input with the padded stable-sort records. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.PermutationPreparation.Order
open Model SmallUniform SmallEraseTM EffectiveLibraryBits
open NandCompiler (join)
open InitLayout (Index)
open BitCircuit (code)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurSlice (W)
open scoped Classical
variable {n d : ℕ} {f g : ℕ → ℕ}

abbrev head (n : ℕ) := bits (n+1)
abbrev cap (z : Index n) := Nat.le_of_lt_succ z.1.isLt
abbrev padded (z : Index n) (x : Word z.1.val d) := CosetPad.pad (cap z) x
abbrev perm (z : Index n) := CosetPad.perm (cap z) z.2
abbrev wide (z : Index n) (x : Word z.1.val d) :=
  join (code z.1) (old (padded z x) (perm z))
abbrev thin (z : Index n) (x : Word z.1.val d) :=
  join (code z.1) (join (line (padded z x)) (label z))

theorem switch_run (hn : 2≤n) (z : Index n) (x : Word z.1.val d) :
    ComputesBits (pvFrameMap hn d true) (thin z x) (wide z x) ∧
    ComputesBits (pvFrameMap hn d false) (wide z x) (thin z x) := by
  let w : SchurFront.FrameKey n d := ⟨z.1,padded z x,z.2⟩
  have h1 : pvInputRecord w false = thin z x :=
    congrArg (fun a => join (code z.1) (join (line (padded z x)) a))
      (SchurFront.packet_code (pvFrameSeries w false))
  have h2 : pvInputRecord w true = wide z x :=
    congrArg (fun a => join (code z.1) (join (line (padded z x)) a))
      (SchurFront.packet_code (pvFrameSeries w true))
  rw [← h1,← h2]
  exact ⟨pvFrameMap_run hn w true,pvFrameMap_run hn w false⟩

def readHead (hn : 2≤n) (d : ℕ) : BinaryMap (short n d) (head n) :=
  BinaryMap.wiring (pvHead_pos hn) id (fun _ h =>
    h.trans_le ((header_fits n).trans (Nat.le_add_right _ _)))

theorem readHead_run (hn : 2≤n) (hd : 2≤d) (z : Index n) (x : Word z.1.val d) :
    ComputesBits (readHead hn d) (entry hd z x) (code z.1) :=
  fun _ hv _ => header_read z (at_join.mp hv).1

def split (hn : 2≤n) (hd : 2≤d) : BinaryMap (short n d) (pvSourceSpan n d) :=
  (readHead hn d).pair (BinaryMap.snd (frameSize n) (data_pos hn hd))

def raise (hn : 2≤n) (hd : 2≤d) : BinaryMap (short n d) (pvSpan n d) :=
  let A := (pvInsert hn hd).comp (split hn hd)
  let B := (BinaryMap.snd (head n) (pvSpectator_pos hn d)).comp A
  let C := BinaryMap.fst (frame_pos hn) (dataSize n d)
  (pvFrameMap hn d true).comp ((readHead hn d).pair (B.pair C))

theorem raise_run (hn : 2≤n) (hd : 2≤d) (z : Index n) (x : Word z.1.val d) :
    ComputesBits (raise hn hd) (entry hd z x) (wide z x) := by
  have hk := readHead_run hn hd z x
  have hx := hk.pair (ComputesBits.snd (data_pos hn hd) (label z) (letters hd z.1 x))
  have ha := (pvInsert_run hn hd z.1 x).comp hx
  have hb := (ComputesBits.snd (pvSpectator_pos hn d) (code z.1) (line (padded z x))).comp ha
  have hc := ComputesBits.fst (frame_pos hn) (label z) (letters hd z.1 x)
  exact (switch_run hn z x).1.comp (hk.pair (hb.pair hc))

def lower (hn : 2≤n) (hd : 2≤d) : BinaryMap (pvSpan n d) (short n d) :=
  let B := BinaryMap.snd (head n) (Nat.add_pos_left (pvSpectator_pos hn d) (frameSize n))
  let A := (BinaryMap.snd (digitLength n (d+n)) (frame_pos hn)).comp B
  let H := BinaryMap.fst (pvHead_pos hn) (bundle n (d+n))
  let X := (BinaryMap.fst (pvSpectator_pos hn d) (frameSize n)).comp B
  let E := (pvErase hn hd).comp (H.pair X)
  let Y := (BinaryMap.snd (head n) (data_pos hn hd)).comp E
  (A.pair Y).comp (pvFrameMap hn d false)

theorem lower_run (hn : 2≤n) (hd : 2≤d) (z : Index n) (x : Word z.1.val d) :
    ComputesBits (lower hn hd) (wide z x) (entry hd z x) := by
  let X := line (padded z x)
  let Y := label z
  have hb := ComputesBits.snd (Nat.add_pos_left (pvSpectator_pos hn d) (frameSize n))
    (code z.1) (join X Y)
  have ha := (ComputesBits.snd (frame_pos hn) X Y).comp hb
  have hh := ComputesBits.fst (pvHead_pos hn) (code z.1) (join X Y)
  have hx := (ComputesBits.fst (pvSpectator_pos hn d) X Y).comp hb
  have he := (pvErase_run hn hd z.1 x).comp (hh.pair hx)
  have hy := (ComputesBits.snd (data_pos hn hd) (code z.1) (letters hd z.1 x)).comp he
  exact (ha.pair hy).comp (switch_run hn z x).2

end FourierSchur.PermutationPreparation.Order

end
end

-- Permutation Preparation Init Expand TM
section

/-! The TM computes the address tables for both directions of the
variable-length permutation and suffix conversion. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.PermutationPreparation.Order
open SmallUniform SmallEraseTM EffectiveLibraryBits
open scoped Classical
variable {f g : ℕ → ℕ}

theorem readHead_print (hn : ∀ j, 2≤f j) (g : ℕ → ℕ) :
    BinaryPrinted (fun j => readHead (hn j) (g j)) :=
  ⟨fast_const 0,firstPair_fast,fun {_} hi => hi⟩

theorem split_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    BinaryPrinted (fun j => split (hn j) (hd j)) :=
  (readHead_print hn g).pair
    (BinaryPrinted.snd (frameSize_fast hf) (fun j => data_pos (hn j) (hd j)))
    (short_fast hf hg) (digit_function_fast.comp hf)

theorem raise_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    BinaryPrinted (fun j => raise (hn j) (hd j)) := by
  have hs := short_fast hf hg
  have hp := nplus hg hf
  have hh := digit_function_fast.comp hf
  have hx := digitLength_fast hf hp
  have ha := (pvRewrite_print hf hg hp hn (fun j => pvFits (hd j) (f j)) true).comp
    (split_print hf hg hn hd) hs (pvSourceSpan_fast hf hg)
  have hb := (BinaryPrinted.snd hh (fun j => pvSpectator_pos (hn j) (g j))).comp ha hs
    (pvSourceSpan_fast hf hp)
  have hc := BinaryPrinted.fst (fun j => frame_pos (hn j)) (fun j => dataSize (f j) (g j))
  exact (pvFrameMap_print hf hg hn true).comp
    ((readHead_print hn g).pair (hb.pair hc hs hx) hs hh) hs (pvFrameSpan_fast hf hg)

theorem lower_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    BinaryPrinted (fun j => lower (hn j) (hd j)) := by
  have hs := pvFrameSpan_fast hf hg
  have hp := nplus hg hf
  have hh := digit_function_fast.comp hf
  have hx := digitLength_fast hf hp
  have hw := frameSize_fast hf
  have hu := bundle_fast hf hp
  have ht := fun j => pvSpectator_pos (hn j) (g j)
  have hb := BinaryPrinted.snd hh (fun j => Nat.add_pos_left (ht j) (frameSize (f j)))
  have ha := (BinaryPrinted.snd hx (fun j => frame_pos (hn j))).comp hb hs hu
  have hhead := BinaryPrinted.fst (fun j => pvHead_pos (hn j))
    (fun j => bundle (f j) (g j+f j))
  have hwrd := (BinaryPrinted.fst ht (fun j => frameSize (f j))).comp hb hs hu
  have he := (pvRewrite_print hf hp hg hn hd false).comp (hhead.pair hwrd hs hh)
    hs (pvSourceSpan_fast hf hp)
  have hy := (BinaryPrinted.snd hh (fun j => data_pos (hn j) (hd j))).comp he
    hs (pvSourceSpan_fast hf hg)
  exact (ha.pair hy hs hw).comp (pvFrameMap_print hf hg hn false) hs hs

end FourierSchur.PermutationPreparation.Order

end
end

-- Permutation Preparation Init Pair
section

/-! Exact reversible pairing on all injective samples of all lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 7300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationPreparation.Order
open Model SmallUniform
open NandCompiler (join)
open InitLayout (Index)
open BitCircuit (code)
open Tableaux (Word)
open SmallValid (bits)
open RowHalvingPrint (pairBits)
open scoped Classical
variable {n d : ℕ}

def joint (hd : 2≤d) (z : Index n) (x : Word z.1.val d) : Bits (pairBits n d) :=
  join (pvWord hd z.1 (Coset.move z.2 x)) (pvWord hd z.1 x)

theorem joint_eq (hd : 2≤d) (z : Index n) (x : Word z.1.val d) :
    joint hd z x = RowHalvingPrint.enc n hd ⟨z.1,InitSlots.move z.2 x,x⟩ := by
  change _ = code (RowHalvingPrint.packed
    (HalfRoute.data hd (⟨z.1,InitSlots.move z.2 x,x⟩ : HalfRoute.Ix n d)))
  unfold RowHalvingPrint.packed RowHalvingPrint.packedSide
  rw [GridFlagAux.code_pair,GridFlagAux.code_pair,GridFlagAux.code_pair]
  rfl

theorem bundle_pos (hn : 2≤n) (d : ℕ) : 0<bundle n (d+n) :=
  Nat.add_pos_left (pvSpectator_pos hn d) _

theorem side_pos (hn : 2≤n) (d : ℕ) : 0<pvSourceSpan n d :=
  Nat.add_pos_left (pvHead_pos hn) _

def finish (hn : 2≤n) (hd : 2≤d) : BinaryMap (pvSpan n d) (pairBits n d) :=
  let H := BinaryMap.fst (pvHead_pos hn) (bundle n (d+n))
  let K := (forward hn (pvFits hd n)).comp (BinaryMap.snd (head n) (bundle_pos hn d))
  let A := (BinaryMap.fst (pvSpectator_pos hn d) (digitLength n (d+n))).comp K
  let B := (BinaryMap.snd (digitLength n (d+n)) (pvSpectator_pos hn d)).comp K
  ((pvErase hn hd).comp (H.pair A)).pair ((pvErase hn hd).comp (H.pair B))

theorem finish_run (hn : 2≤n) (hd : 2≤d) (z : Index n) (x : Word z.1.val d) :
    ComputesBits (finish hn hd) (wide z x) (joint hd z x) := by
  have hh := ComputesBits.fst (pvHead_pos hn) (code z.1) (old (padded z x) (perm z))
  have ht := ComputesBits.snd (bundle_pos hn d) (code z.1) (old (padded z x) (perm z))
  have hk := (forward_run hn (pvFits hd n) (padded z x) (perm z)).comp ht
  have he : new (padded z x) (perm z) =
      join (line (padded z (Coset.move z.2 x))) (line (padded z x)) := by
    unfold new padded perm
    rw [CosetPad.pad_move]
  rw [he] at hk
  have ha := (ComputesBits.fst (pvSpectator_pos hn d) _ _).comp hk
  have hb := (ComputesBits.snd (pvSpectator_pos hn d) _ _).comp hk
  exact ((pvErase_run hn hd z.1 (Coset.move z.2 x)).comp (hh.pair ha)).pair
    ((pvErase_run hn hd z.1 x).comp (hh.pair hb))

def recover (hn : 2≤n) (hd : 2≤d) : BinaryMap (pairBits n d) (pvSpan n d) :=
  let L := BinaryMap.fst (side_pos hn d) (pvSourceSpan n d)
  let R := BinaryMap.snd (pvSourceSpan n d) (side_pos hn d)
  let H := (BinaryMap.fst (pvHead_pos hn) (digitLength n d)).comp L
  let X := (BinaryMap.snd (head n) (pvSpectator_pos hn d)).comp (pvInsert hn hd)
  H.pair ((backward hn (pvFits hd n)).comp ((X.comp L).pair (X.comp R)))

theorem recover_run (hn : 2≤n) (hd : 2≤d) (z : Index n) (x : Word z.1.val d)
    (hi : Function.Injective x) :
    ComputesBits (recover hn hd) (joint hd z x) (wide z x) := by
  let y := Coset.move z.2 x
  have hl := ComputesBits.fst (side_pos hn d) (pvWord hd z.1 y) (pvWord hd z.1 x)
  have hr := ComputesBits.snd (side_pos hn d) (pvWord hd z.1 y) (pvWord hd z.1 x)
  have hh := (ComputesBits.fst (pvHead_pos hn) (code z.1) (letters hd z.1 y)).comp hl
  have hx (u : Word z.1.val d) :=
    (ComputesBits.snd (pvSpectator_pos hn d) (code z.1) (line (padded z u))).comp
      (pvInsert_run hn hd z.1 u)
  have ht := backward_run hn (pvFits hd n) (padded z x) (perm z)
    ((InitPacking.collision (cap z) x).mpr hi)
  have he : new (padded z x) (perm z) = join (line (padded z y)) (line (padded z x)) := by
    unfold new padded perm
    rw [CosetPad.pad_move]
  rw [he] at ht
  exact hh.pair (ht.comp (((hx y).comp hl).pair ((hx x).comp hr)))

def send (hn : 2≤n) (hd : 2≤d) := (finish hn hd).comp (raise hn hd)
def undo (hn : 2≤n) (hd : 2≤d) := (lower hn hd).comp (recover hn hd)

def convert (hn : 2≤n) (hd : 2≤d) : Σ k, Circuit k :=
  ⟨_,codec (send hn hd) (undo hn hd)⟩

theorem convert_in (hn : 2≤n) (hd : 2≤d) : short n d ≤ (convert hn hd).1 :=
  (Nat.le_add_right ..).trans (bridgeSpan (send hn hd) (undo hn hd))

theorem convert_out (hn : 2≤n) (hd : 2≤d) : pairBits n d ≤ (convert hn hd).1 :=
  (Nat.le_add_left ..).trans (bridgeSpan (send hn hd) (undo hn hd))

theorem convert_run (hn : 2≤n) (hd : 2≤d) (z : Index n) (x : Word z.1.val d)
    (hi : Function.Injective x) :
    run (convert hn hd).2 (ReachPad (convert_in hn hd) (NandCompiler.ket (entry hd z x))) =
      ReachPad (convert_out hn hd)
        (NandCompiler.ket (RowHalvingPrint.enc n hd ⟨z.1,InitSlots.move z.2 x,x⟩)) := by
  rw [← joint_eq hd z x]
  exact codec_run ((finish_run hn hd z x).comp (raise_run hn hd z x))
    ((lower_run hn hd z x).comp (recover_run hn hd z x hi))

end FourierSchur.PermutationPreparation.Order

end
end

-- Permutation Preparation Init Flag
section

/-! A coherent estimate for the collision branch without any physical
collision test. On rejected samples the comparison uses the actual
unitary applied to the input basis, so no assumption about that branch
is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.PermutationPreparation
open Model NandCompiler
open InitLayout (Input Index)
open InitPacking (Out)
open Tableaux (Word Perm)
open HalfRoute (Ix)
open HalfFrames (plain)
open RowHalvingPrint (pairBits enc)
open scoped Classical Matrix
variable {M d N : ℕ}

abbrev Bad (M d : ℕ) := Σ i : Fin (M+1), Perm i.val × Word i.val d

def flagged (z : Bad M d) : Out M d :=
  ⟨z.1,.inr (z.2.1,InitSlots.move z.2.1 z.2.2,z.2.2)⟩

def dirty (hd : 2≤d) (z : Bad M d) : Bits (short M d) :=
  entry hd ⟨z.1,z.2.1⟩ z.2.2

theorem plain_inj : Function.Injective (@plain M d) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have he : i=j := congrArg Sigma.fst h
  subst j
  exact congrArg (Sigma.mk i) (Sum.inl.inj (eq_of_heq (Sigma.mk.inj h).2))

theorem flagged_inj : Function.Injective (@flagged M d) := by
  rintro ⟨i,p,x⟩ ⟨j,q,y⟩ h
  have he : i=j := congrArg Sigma.fst h
  subst j
  have hx : (p,InitSlots.move p x,x) = (q,InitSlots.move q y,y) :=
    Sum.inr.inj (eq_of_heq (Sigma.mk.inj h).2)
  have a := (Prod.mk.inj hx).1
  have b := (Prod.mk.inj (Prod.mk.inj hx).2).2
  subst q y
  rfl

theorem dirty_inj (hd : 2≤d) : Function.Injective (@dirty M d hd) := by
  rintro ⟨i,p,x⟩ ⟨j,q,y⟩ h
  have ht := SchurCode.join_eq (show join (label (M:=M) ⟨i,p⟩) (letters hd i x) =
      join (label ⟨j,q⟩) (letters hd j y) from h)
  have he := (FourierCode.code M).input.injective ht.1
  have hij : i=j := congrArg Sigma.fst he
  subst j
  have hp : p=q := eq_of_heq (Sigma.mk.inj he).2
  have hw : SchurFront.zeroWord hd i x = SchurFront.zeroWord hd i y :=
    congrArg LabelConversion.Packed.data (BitCircuit.Encoding.inj ht.2)
  have hx : x=y := by
    funext k
    have e := congrFun hw (Fin.castLE (Nat.le_of_lt_succ i.isLt) k)
    simpa only [SchurFront.zeroWord,Fin.val_castLE,dif_pos k.isLt] using e
  subst y q
  rfl

theorem restrict_norm {I J : Type} [Fintype I] [Fintype J]
    (f : J → I) (hi : Function.Injective f) (u : I → ℂ) :
    ‖WithLp.toLp 2 (fun j => u (f j))‖ ≤ ‖WithLp.toLp 2 u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  have hs : ∑ j : J, ‖u (f j)‖^2 = ∑ i ∈ Finset.univ.image f, ‖u i‖^2 :=
    by rw [Finset.sum_image hi.injOn]
  exact hs.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => sq_nonneg _))

def column (hd : 2≤d) (c : Circuit N) (hi : short M d ≤ N) (ho : pairBits M d ≤ N) :
    Out M d → Space N
  | ⟨k,.inl p⟩ => ReachPad ho (ket (enc M hd ⟨k,p⟩))
  | ⟨k,.inr (g,y,x)⟩ =>
      if InitSlots.move g x = y then run c (ReachPad hi (ket (entry hd ⟨k,g⟩ x))) else 0

theorem column_split (hd : 2≤d) (c : Circuit N) (hi : short M d ≤ N) (ho : pairBits M d ≤ N)
    (u : Out M d → ℂ) :
    ∑ z, u z • column hd c hi ho z =
      ReachPad ho (∑ z : Ix M d, u (plain z) • ket (enc M hd z)) +
      run c (ReachPad hi (∑ z : Bad M d, u (flagged z) • ket (dirty hd z))) := by
  simp only [map_sum,map_smul,Fintype.sum_sigma,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sum_type]
  apply congrArg₂ (· + ·) rfl
  simp only [Fintype.sum_prod_type,column,flagged,dirty,ite_smul,zero_smul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  simp

theorem column_norm (hd : 2≤d) (c : Circuit N) (hi : short M d ≤ N) (ho : pairBits M d ≤ N)
    (u : Out M d → ℂ) :
    ‖∑ z, u z • column hd c hi ho z‖ ≤ 2*‖WithLp.toLp 2 u‖ := by
  rw [column_split,two_mul]
  apply (norm_add_le _ _).trans
  rw [LinearIsometry.norm_map,LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,
    ShuffleLift.norm_basis _ (enc M hd).injective,ShuffleLift.norm_basis _ (dirty_inj hd)]
  exact add_le_add (restrict_norm plain plain_inj u) (restrict_norm flagged flagged_inj u)

end FourierSchur.PermutationPreparation

end
end
