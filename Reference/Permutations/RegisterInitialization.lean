import Reference.Permutations.StableOrder
import Reference.Uniformity.BranchBchRate
import Reference.RowOperations.RowRecursionSplitLength
import Reference.Interactions.WindowMarks
set_option Elab.async true

-- Permutation Preparation Init Fill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem header_fits (M : ℕ) : SmallValid.bits (M+1) ≤ frameSize M := by sorry

theorem frame_pos (hm : 2≤M) : 0<frameSize M := by sorry

theorem data_pos (hm : 2≤M) (hd : 2≤d) : 0<dataSize M d := by sorry

theorem header_read (z : InitLayout.Index M) {v : ℕ → Bool} (h : AtBits v 0 (label z)) :
    Reads v id (code z.1) := by sorry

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
    bounds d k = SchurCode.pack (fun i => code (high hd k i)) := by sorry

theorem limit_run (hd : 2≤d) (z : InitLayout.Index M) (y : Bits (dataSize M d)) (i : Fin M) :
    ComputesBits (limit hd M i.val) (join (label z) y) (code (high hd z.1 i)) := by sorry

theorem fill_run (hm : 2≤M) (hd : 2≤d) (z : InitLayout.Index M) (y : Bits (dataSize M d)) :
    ComputesBits (fill hm hd) (join (label z) y) (join (label z) (join (bounds d z.1) y)) := by sorry

theorem drop_run (hm : 2≤M) (hd : 2≤d) (z : InitLayout.Index M) (y : Bits (dataSize M d)) :
    ComputesBits (drop hm hd) (join (label z) (join (bounds d z.1) y)) (join (label z) y) := by sorry

abbrev fillRoom (M d : ℕ) := short M d + long M d + (0 + (pvCutFee M d*M + 0)) + (0+(0+0)) + 3

def insert (hm : 2≤M) (hd : 2≤d) : Circuit (fillRoom M d) :=
  codec (fill hm hd) (drop hm hd)

theorem insert_in (M d : ℕ) : short M d ≤ fillRoom M d := by sorry

theorem insert_out (M d : ℕ) : long M d ≤ fillRoom M d := by sorry

theorem insert_run (hm : 2≤M) (hd : 2≤d) (z : InitLayout.Index M) (y : Bits (dataSize M d)) :
    run (insert hm hd) (basisPad (fillRoom M d) (join (label z) y)) =
      basisPad (fillRoom M d) (join (label z) (join (bounds d z.1) y)) := by sorry

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Fill TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem frameSize_fast (hm : Fast m) : Fast (fun j => frameSize (m j)) := by sorry

theorem dataSize_fast (hm : Fast m) (hd : Fast g) : Fast (fun j => dataSize (m j) (g j)) := by sorry

theorem short_fast (hm : Fast m) (hd : Fast g) : Fast (fun j => short (m j) (g j)) := by sorry

theorem long_fast (hm : Fast m) (hd : Fast g) : Fast (fun j => long (m j) (g j)) := by sorry

theorem limit_print (hm : Fast m) (hd : Fast g) (hi : Fast e) (hp : ∀ j, 2≤g j) :
    BinaryPrinted (fun j => limit (hp j) (m j) (e j)) := by sorry

theorem fill_print (hm : Fast m) (hd : Fast g) (hn : ∀ j, 2≤m j) (hp : ∀ j, 2≤g j) :
    BinaryPrinted (fun j => fill (hn j) (hp j)) := by sorry

theorem drop_print (hm : Fast m) (hd : Fast g) (hn : ∀ j, 2≤m j) (hp : ∀ j, 2≤g j) :
    BinaryPrinted (fun j => drop (hn j) (hp j)) := by sorry

theorem fillRoom_fast (hm : Fast m) (hd : Fast g) :
    Fast (fun j => fillRoom (m j) (g j)) := by sorry

theorem insert_print (hm : Fast m) (hd : Fast g) (hn : ∀ j, 2≤m j) (hp : ∀ j, 2≤g j) :
    Uniform parameters (fun j => fillRoom (m j) (g j)) (fun j => insert (hn j) (hp j)) := by sorry

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Sample
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem room_in (M d q : ℕ) : frameSize M ≤ room M d q := by sorry

theorem spare_in (M d q : ℕ) : digitRoom M d q ≤ spare M d q := by sorry

theorem room_fill (M d q : ℕ) : fillRoom M d ≤ room M d q := by sorry

theorem room_out (M d q : ℕ) : short M d ≤ room M d q := by sorry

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
      (label z) (seed (spare M d q) d z) := by sorry

theorem bank_pad {a b c : ℕ} (h : a≤b) (g : b≤c) (x : Bits a) :
    basisPad c x = ReachPad g (basisPad b x) := by sorry

theorem after_one {j k n p : ℕ} {F : Circuit n}
    (h : n≤p) (u : j≤n) (v : k≤n) {x : Bits j} {y : Bits k}
    (e : run F (basisPad n x) = basisPad n y) :
    run (widen h F) (ReachPad (u.trans h) (ket x)) = basisPad p y := by sorry

theorem prepare_after (hm : 2≤M) (hd : 2≤d) (q : ℕ) (a : Input M) :
    run (widen (room_fill M d q) (insert hm hd))
      (ReachPad (room_out M d q) (sample hd a)) =
    ∑ z : Index M, a.val z • slot (turn (flat (frameSize M) (spare M d q)))
      (label z) (draw hd (spare M d q) z) := by sorry

theorem sample_widen (hm : 0<M) (hd : 2≤d) (hq : 0<q) (hu : digitRoom M d q ≤ N)
    (z : Index M) :
    ‖run (widen hu (digits hm d q)) (seed N d z) - draw hd N z‖ ≤ (M:ℝ)*(1/(q:ℝ)) := by sorry

theorem prepare_run (hm : 2≤M) (hd : 2≤d) (hq : 0<q) (a : Input M) :
    ‖run (prepare hm hd q) (ReachPad (room_in M d q) (InitWires.src a)) -
      ReachPad (room_out M d q) (sample hd a)‖ ≤ (M:ℝ)*(1/(q:ℝ)) := by sorry

theorem room_fast (hm : Fast m) (hd : Fast g) (hq : Fast e) :
    Fast (fun j => room (m j) (g j) (e j)) := by sorry

theorem prepare_print (hm : Fast m) (hd : Fast g) (hq : Fast e)
    (hn : ∀ j, 2≤m j) (hp : ∀ j, 2≤g j) :
    Uniform parameters (fun j => room (m j) (g j) (e j))
      (fun j => prepare (hn j) (hp j) (e j)) := by sorry

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Expand
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ComputesBits (pvFrameMap hn d false) (wide z x) (thin z x) := by sorry

def readHead (hn : 2≤n) (d : ℕ) : BinaryMap (short n d) (head n) :=
  BinaryMap.wiring (pvHead_pos hn) id (fun _ h =>
    h.trans_le ((header_fits n).trans (Nat.le_add_right _ _)))

theorem readHead_run (hn : 2≤n) (hd : 2≤d) (z : Index n) (x : Word z.1.val d) :
    ComputesBits (readHead hn d) (entry hd z x) (code z.1) := by sorry

def split (hn : 2≤n) (hd : 2≤d) : BinaryMap (short n d) (pvSourceSpan n d) :=
  (readHead hn d).pair (BinaryMap.snd (frameSize n) (data_pos hn hd))

def raise (hn : 2≤n) (hd : 2≤d) : BinaryMap (short n d) (pvSpan n d) :=
  let A := (pvInsert hn hd).comp (split hn hd)
  let B := (BinaryMap.snd (head n) (pvSpectator_pos hn d)).comp A
  let C := BinaryMap.fst (frame_pos hn) (dataSize n d)
  (pvFrameMap hn d true).comp ((readHead hn d).pair (B.pair C))

theorem raise_run (hn : 2≤n) (hd : 2≤d) (z : Index n) (x : Word z.1.val d) :
    ComputesBits (raise hn hd) (entry hd z x) (wide z x) := by sorry

def lower (hn : 2≤n) (hd : 2≤d) : BinaryMap (pvSpan n d) (short n d) :=
  let B := BinaryMap.snd (head n) (Nat.add_pos_left (pvSpectator_pos hn d) (frameSize n))
  let A := (BinaryMap.snd (digitLength n (d+n)) (frame_pos hn)).comp B
  let H := BinaryMap.fst (pvHead_pos hn) (bundle n (d+n))
  let X := (BinaryMap.fst (pvSpectator_pos hn d) (frameSize n)).comp B
  let E := (pvErase hn hd).comp (H.pair X)
  let Y := (BinaryMap.snd (head n) (data_pos hn hd)).comp E
  (A.pair Y).comp (pvFrameMap hn d false)

theorem lower_run (hn : 2≤n) (hd : 2≤d) (z : Index n) (x : Word z.1.val d) :
    ComputesBits (lower hn hd) (wide z x) (entry hd z x) := by sorry

end FourierSchur.PermutationPreparation.Order

end
end

-- Permutation Preparation Init Expand TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    BinaryPrinted (fun j => readHead (hn j) (g j)) := by sorry

theorem split_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    BinaryPrinted (fun j => split (hn j) (hd j)) := by sorry

theorem raise_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    BinaryPrinted (fun j => raise (hn j) (hd j)) := by sorry

theorem lower_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    BinaryPrinted (fun j => lower (hn j) (hd j)) := by sorry

end FourierSchur.PermutationPreparation.Order

end
end

-- Permutation Preparation Init Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    joint hd z x = RowHalvingPrint.enc n hd ⟨z.1,InitSlots.move z.2 x,x⟩ := by sorry

theorem bundle_pos (hn : 2≤n) (d : ℕ) : 0<bundle n (d+n) := by sorry

theorem side_pos (hn : 2≤n) (d : ℕ) : 0<pvSourceSpan n d := by sorry

def finish (hn : 2≤n) (hd : 2≤d) : BinaryMap (pvSpan n d) (pairBits n d) :=
  let H := BinaryMap.fst (pvHead_pos hn) (bundle n (d+n))
  let K := (forward hn (pvFits hd n)).comp (BinaryMap.snd (head n) (bundle_pos hn d))
  let A := (BinaryMap.fst (pvSpectator_pos hn d) (digitLength n (d+n))).comp K
  let B := (BinaryMap.snd (digitLength n (d+n)) (pvSpectator_pos hn d)).comp K
  ((pvErase hn hd).comp (H.pair A)).pair ((pvErase hn hd).comp (H.pair B))

theorem finish_run (hn : 2≤n) (hd : 2≤d) (z : Index n) (x : Word z.1.val d) :
    ComputesBits (finish hn hd) (wide z x) (joint hd z x) := by sorry

def recover (hn : 2≤n) (hd : 2≤d) : BinaryMap (pairBits n d) (pvSpan n d) :=
  let L := BinaryMap.fst (side_pos hn d) (pvSourceSpan n d)
  let R := BinaryMap.snd (pvSourceSpan n d) (side_pos hn d)
  let H := (BinaryMap.fst (pvHead_pos hn) (digitLength n d)).comp L
  let X := (BinaryMap.snd (head n) (pvSpectator_pos hn d)).comp (pvInsert hn hd)
  H.pair ((backward hn (pvFits hd n)).comp ((X.comp L).pair (X.comp R)))

theorem recover_run (hn : 2≤n) (hd : 2≤d) (z : Index n) (x : Word z.1.val d)
    (hi : Function.Injective x) :
    ComputesBits (recover hn hd) (joint hd z x) (wide z x) := by sorry

def send (hn : 2≤n) (hd : 2≤d) := (finish hn hd).comp (raise hn hd)
def undo (hn : 2≤n) (hd : 2≤d) := (lower hn hd).comp (recover hn hd)

def convert (hn : 2≤n) (hd : 2≤d) : Σ k, Circuit k :=
  ⟨_,codec (send hn hd) (undo hn hd)⟩

theorem convert_in (hn : 2≤n) (hd : 2≤d) : short n d ≤ (convert hn hd).1 := by sorry

theorem convert_out (hn : 2≤n) (hd : 2≤d) : pairBits n d ≤ (convert hn hd).1 := by sorry

theorem convert_run (hn : 2≤n) (hd : 2≤d) (z : Index n) (x : Word z.1.val d)
    (hi : Function.Injective x) :
    run (convert hn hd).2 (ReachPad (convert_in hn hd) (NandCompiler.ket (entry hd z x))) =
      ReachPad (convert_out hn hd)
        (NandCompiler.ket (RowHalvingPrint.enc n hd ⟨z.1,InitSlots.move z.2 x,x⟩)) := by sorry

end FourierSchur.PermutationPreparation.Order

end
end

-- Permutation Preparation Init Flag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem plain_inj : Function.Injective (@plain M d) := by sorry

theorem flagged_inj : Function.Injective (@flagged M d) := by sorry

theorem dirty_inj (hd : 2≤d) : Function.Injective (@dirty M d hd) := by sorry

theorem restrict_norm {I J : Type} [Fintype I] [Fintype J]
    (f : J → I) (hi : Function.Injective f) (u : I → ℂ) :
    ‖WithLp.toLp 2 (fun j => u (f j))‖ ≤ ‖WithLp.toLp 2 u‖ := by sorry

def column (hd : 2≤d) (c : Circuit N) (hi : short M d ≤ N) (ho : pairBits M d ≤ N) :
    Out M d → Space N
  | ⟨k,.inl p⟩ => ReachPad ho (ket (enc M hd ⟨k,p⟩))
  | ⟨k,.inr (g,y,x)⟩ =>
      if InitSlots.move g x = y then run c (ReachPad hi (ket (entry hd ⟨k,g⟩ x))) else 0

theorem column_split (hd : 2≤d) (c : Circuit N) (hi : short M d ≤ N) (ho : pairBits M d ≤ N)
    (u : Out M d → ℂ) :
    ∑ z, u z • column hd c hi ho z =
      ReachPad ho (∑ z : Ix M d, u (plain z) • ket (enc M hd z)) +
      run c (ReachPad hi (∑ z : Bad M d, u (flagged z) • ket (dirty hd z))) := by sorry

theorem column_norm (hd : 2≤d) (c : Circuit N) (hi : short M d ≤ N) (ho : pairBits M d ≤ N)
    (u : Out M d → ℂ) :
    ‖∑ z, u z • column hd c hi ho z‖ ≤ 2*‖WithLp.toLp 2 u‖ := by sorry

end FourierSchur.PermutationPreparation

end
end
