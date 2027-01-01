import FourierSchur.Uniformity.BranchSignTM
import FourierSchur.Uniformity.GridOffset
import FourierSchur.Uniformity.AlphabetSupport
import FourierSchur.QueryCircuits.QueryCapacityPackBase
import FourierSchur.Interactions.ApproximateDesigns
set_option Elab.async true

-- Small Uniform Chronology Dense IO Layout Map
section

/-! # Selecting a single channel by relabeling the active wires -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open NandCompiler (zeros left right join_left join_right)
open ShuffleLift (slot slot_ket)
open Control (place place_length pack_left pack_right)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {W m b a : ℕ} {x : Tableaux.Word n D}

/-- Active wires address the GT block, one chosen channel and finally clean scratch. -/
def streamActive (L b off S j : ℕ) :=
  if j<L then j else if j<L+b then j+off else S+j

/-- Vacated positions in the spectator register are exchanged with clean scratch. -/
def streamPassive (L b off S j : ℕ) :=
  if j<L then S+j else if j<L+off then j else if j<L+off+b then S+(j-off) else j

variable {L off M : ℕ}

def streamWire (hs : L+off+b≤M) (hw : L+b≤W) : Fin W ⊕ Fin M → Fin (M+W)
  | .inl j => ⟨streamActive L b off M j.val,by unfold streamActive;split_ifs <;> omega⟩
  | .inr j => ⟨streamPassive L b off M j.val,by unfold streamPassive;split_ifs <;> omega⟩

theorem streamWire_injective (hs : L+off+b≤M) (hw : L+b≤W) :
    Function.Injective (streamWire hs hw) := by
  intro i j he
  have h := congrArg Fin.val he
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      apply congrArg Sum.inl
      apply Fin.ext
      change streamActive L b off M i.val = streamActive L b off M j.val at h
      unfold streamActive at h
      split_ifs at h <;> omega
    | inr j =>
      change streamActive L b off M i.val = streamPassive L b off M j.val at h
      unfold streamActive streamPassive at h
      split_ifs at h <;> omega
  | inr i =>
    cases j with
    | inl j =>
      change streamPassive L b off M i.val = streamActive L b off M j.val at h
      unfold streamActive streamPassive at h
      split_ifs at h <;> omega
    | inr j =>
      apply congrArg Sum.inr
      apply Fin.ext
      change streamPassive L b off M i.val = streamPassive L b off M j.val at h
      unfold streamPassive at h
      split_ifs at h <;> omega

def streamEquiv (hs : L+off+b≤M) (hw : L+b≤W) : Model.Layout (M+W) W M :=
  Equiv.ofBijective (streamWire hs hw)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨streamWire_injective hs hw,
      by simp [Nat.add_comm]⟩)

theorem streamRoom (D : ℕ) (i : Fin n) :
    levelsSize n D D+bits D*i.val+bits D ≤ denseSpan n D := by
  rw [Nat.add_assoc,← Nat.mul_succ]
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ i.isLt).trans_eq (Nat.mul_comm _ n)) _

def streamLayout (D : ℕ) (i : Fin n) (hw : rackWidth n D D ≤ W) :
    Model.Layout (denseSpan n D+W) W (denseSpan n D) :=
  streamEquiv (streamRoom D i) hw

theorem streamLayout_active (D : ℕ) (i : Fin n) (hw : rackWidth n D D ≤ W) (j : Fin W) :
    (streamLayout D i hw (.inl j)).val =
      streamActive (levelsSize n D D) (bits D) (bits D*i.val) (denseSpan n D) j.val := rfl

theorem streamLayout_passive (D : ℕ) (i : Fin n) (hw : rackWidth n D D ≤ W)
    (j : Fin (denseSpan n D)) :
    (streamLayout D i hw (.inr j)).val =
      streamPassive (levelsSize n D D) (bits D) (bits D*i.val) (denseSpan n D) j.val := rfl

def streamRest (D : ℕ) (i : Fin n) (z : Fin n → ℕ) : Bits (denseSpan n D) :=
  join (zeros (levelsSize n D D))
    (SchurCode.pack (fun j => if j=i then zeros (bits D) else channelBand D (z j)))

theorem streamRest_eq (D : ℕ) (i : Fin n) {z z' : Fin n → ℕ}
    (he : ∀ j, j ≠ i → z j = z' j) :
    streamRest D i z = streamRest D i z' := by
  unfold streamRest
  congr 2
  funext j
  by_cases h : j=i
  · simp only [if_pos h]
  · rw [he j h]

theorem stream_place_length (D : ℕ) (i : Fin n) (hw : rackWidth n D D ≤ W) (F : Circuit W) :
    (place (streamLayout D i hw) F).length = F.length := place_length _ _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Slot
section

/-! # The active rack and the untouched letter channels on each basis word -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT SchurLabel Cell row col gt gt_mem gt_lower)
open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open NandCompiler (zeros left right join_left join_right)
open ShuffleLift (slot slot_ket)
open Control (place place_length pack_left pack_right)
variable {n D w s i j k r z N : ℕ} {v : ℕ → Bool} {A B X Y : DataBank}
variable {f g e l u : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {R : ℕ → DataBank}
variable {W m b a : ℕ} {x : Tableaux.Word n D}

variable {L : ℕ}

theorem streamPad_left (x : Bits L) (y : Bits b) (j : Fin N) (i : Fin L) (h : j.val=i.val) :
    Reach.zeroFill N (join x y) j = x i := by
  rw [Reach.zeroFill,dif_pos (by omega)]
  exact (congrArg (join x y) (show (⟨j.val,by omega⟩ : Fin (L+b)) = left L b i
    from Fin.ext h)).trans (join_left _ _ _)

theorem streamPad_right (x : Bits L) (y : Bits b) (j : Fin N) (i : Fin b) (h : j.val=L+i.val) :
    Reach.zeroFill N (join x y) j = y i := by
  rw [Reach.zeroFill,dif_pos (by omega)]
  exact (congrArg (join x y) (show (⟨j.val,by omega⟩ : Fin (L+b)) = right L b i
    from Fin.ext h)).trans (join_right _ _ _)

theorem streamPad_tail (x : Bits L) (j : Fin N) (h : L≤j.val) :
    Reach.zeroFill N x j = false := by
  rw [Reach.zeroFill,dif_neg (Nat.not_lt.mpr h)]

theorem streamPad_active (x : Bits L) (z : Fin n → Bits b) (i : Fin n)
    (j : Fin W) (t : Fin N)
    (he : t.val = streamActive L b (b*i.val) (L+n*b) j.val) :
    Reach.zeroFill W (join x (z i)) j =
      Reach.zeroFill N (join x (SchurCode.pack z)) t := by
  unfold streamActive at he
  by_cases hj : j.val<L
  · rw [if_pos hj] at he
    exact (streamPad_left _ _ _ ⟨_,hj⟩ rfl).trans (streamPad_left _ _ _ ⟨_,hj⟩ he).symm
  rw [if_neg hj] at he
  by_cases hk : j.val<L+b
  · rw [if_pos hk] at he
    let a : Fin b := ⟨j.val-L,by omega⟩
    rw [streamPad_right _ _ _ a (by dsimp [a];omega),
      streamPad_right _ _ _ (finProdFinEquiv (i,a)) (by
        change t.val=L+(a.val+b*i.val)
        dsimp [a]
        omega),SchurCode.pack_bit]
  rw [if_neg hk] at he
  rw [streamPad_tail _ _ (by omega),streamPad_tail _ _ (by omega)]

theorem streamPad_passive_channel (x : Bits L) (z : Fin n → Bits b) (i k : Fin n)
    (a : Fin b) (t : Fin N)
    (he : t.val = streamPassive L b (b*i.val) (L+n*b) (L+(a.val+b*k.val))) :
    (if k=i then zeros b else z k) a =
      Reach.zeroFill N (join x (SchurCode.pack z)) t := by
  rw [streamPassive,if_neg (by omega)] at he
  by_cases h : k=i
  · subst k
    rw [if_neg (by omega),if_pos (by omega)] at he
    rw [if_pos rfl,streamPad_tail _ _ (by omega)]
    rfl
  have ht : t.val = L+(a.val+b*k.val) := by
    rcases lt_or_gt_of_ne h with hk|hk
    · have hh := Nat.mul_le_mul_left b (show k.val+1 ≤ i.val from hk)
      rw [Nat.mul_succ] at hh
      rwa [if_pos (by omega)] at he
    · have hh := Nat.mul_le_mul_left b (show i.val+1 ≤ k.val from hk)
      rw [Nat.mul_succ] at hh
      rwa [if_neg (by omega),if_neg (by omega)] at he
  rw [if_neg h,streamPad_right _ _ _ (finProdFinEquiv (k,a)) ht,SchurCode.pack_bit]

theorem streamPad_passive (x : Bits L) (z : Fin n → Bits b) (i : Fin n)
    (j : Fin (L+n*b)) (t : Fin N)
    (he : t.val = streamPassive L b (b*i.val) (L+n*b) j.val) :
    join (zeros L) (SchurCode.pack (fun k => if k=i then zeros b else z k)) j =
      Reach.zeroFill N (join x (SchurCode.pack z)) t := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin L ⊕ Fin (n*b) ≃ Fin (L+n*b)).surjective j
  cases j with
  | inl j =>
    change t.val = streamPassive L b (b*i.val) (L+n*b) j.val at he
    rw [streamPassive,if_pos j.isLt] at he
    exact (join_left _ _ j).trans (streamPad_tail _ _ (by omega)).symm
  | inr j =>
    obtain ⟨⟨k,a⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin b ≃ Fin (n*b)).surjective j
    refine (join_right _ _ (finProdFinEquiv (k,a))).trans ?_
    rw [SchurCode.pack_bit]
    exact streamPad_passive_channel x z i k a t he

theorem stream_slot (i : Fin n) (hw : rackWidth n D D ≤ W) (X : ℕ → ℕ → ℕ) (z : Fin n → ℕ) :
    slot (streamLayout D i hw) (streamRest D i z) (basisPad W (rackWord n D D X (z i))) =
      basisPad (denseSpan n D+W) (streamWord n D X z) := by
  rw [basisPad,slot_ket,basisPad]
  apply congrArg ket
  funext j
  obtain ⟨j,rfl⟩ := (streamLayout D i hw).surjective j
  cases j with
  | inl j =>
    rw [pack_left]
    exact streamPad_active (lowerLevels n D D X) (fun k => channelBand D (z k)) i
      j _ (streamLayout_active D i hw j)
  | inr j =>
    rw [pack_right]
    exact streamPad_passive (lowerLevels n D D X) (fun k => channelBand D (z k)) i
      j _ (streamLayout_passive D i hw j)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Pair
section

/-! # Two parallel vectors with a shared clean workspace -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

open NandCompiler (zeros left right join_left join_right)
open Control (place place_length pack_left pack_right)
variable {t P M : ℕ}

def cosetPairActive (w P M j : ℕ) :=
  if j<w then j+P else if j<w+w then M+(j-w+P) else M+M+j
def cosetPairPassive (w P M j : ℕ) :=
  if P≤j ∧ j<P+w then M+M+(j-P)
  else if M+P≤j ∧ j<M+P+w then M+M+w+(j-(M+P)) else j

def cosetPairWire (hi : P+w≤M) (hw : w+w≤N) : Fin N ⊕ Fin (M+M) → Fin (M+M+N)
  | .inl j => ⟨cosetPairActive w P M j.val,by unfold cosetPairActive;split_ifs <;> omega⟩
  | .inr j => ⟨cosetPairPassive w P M j.val,by unfold cosetPairPassive;split_ifs <;> omega⟩

theorem cosetPairWire_inj (hi : P+w≤M) (hw : w+w≤N) :
    Function.Injective (cosetPairWire hi hw) := by
  intro i j he
  have h := congrArg Fin.val he
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      apply congrArg Sum.inl
      apply Fin.ext
      change cosetPairActive w P M i.val = cosetPairActive w P M j.val at h
      unfold cosetPairActive at h
      split_ifs at h <;> omega
    | inr j =>
      change cosetPairActive w P M i.val = cosetPairPassive w P M j.val at h
      unfold cosetPairActive cosetPairPassive at h
      split_ifs at h <;> omega
  | inr i =>
    cases j with
    | inl j =>
      change cosetPairPassive w P M i.val = cosetPairActive w P M j.val at h
      unfold cosetPairActive cosetPairPassive at h
      split_ifs at h <;> omega
    | inr j =>
      apply congrArg Sum.inr
      apply Fin.ext
      change cosetPairPassive w P M i.val = cosetPairPassive w P M j.val at h
      unfold cosetPairPassive at h
      split_ifs at h <;> omega

theorem cosetPairRoom (w : ℕ) (i : Fin n) : w*i.val+w≤n*w := by
  rw [← Nat.mul_succ,mul_comm n w]
  exact Nat.mul_le_mul_left _ i.isLt

def cosetPairLayout (i : Fin n) (hw : w+w≤N) : Model.Layout (n*w+n*w+N) N (n*w+n*w) :=
  Equiv.ofBijective (cosetPairWire (cosetPairRoom w i) hw)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨cosetPairWire_inj _ _,
      by simp [Nat.add_comm]⟩)

def cosetPairRest (i : Fin n) (x y : Fin n → Bits w) :=
  join (SchurCode.pack (fun k => if k=i then zeros w else x k))
    (SchurCode.pack (fun k => if k=i then zeros w else y k))

theorem cosetPairActive_at (x y : Fin n → Bits w) (i : Fin n) (j : Fin N) (t : Fin m)
    (he : t.val = cosetPairActive w (w*i.val) (n*w) j.val) :
    Reach.zeroFill N (join (x i) (y i)) j =
      Reach.zeroFill m (join (SchurCode.pack x) (SchurCode.pack y)) t := by
  unfold cosetPairActive at he
  by_cases hj : j.val<w
  · rw [if_pos hj] at he
    let a : Fin w := ⟨_,hj⟩
    rw [streamPad_left _ _ j a rfl,streamPad_left _ _ _ (finProdFinEquiv (i,a)) he,
      SchurCode.pack_bit]
  rw [if_neg hj] at he
  by_cases hk : j.val<w+w
  · rw [if_pos hk] at he
    let a : Fin w := ⟨j.val-w,by omega⟩
    rw [streamPad_right _ _ _ a (by dsimp [a];omega),
      streamPad_right _ _ _ (finProdFinEquiv (i,a)) he,SchurCode.pack_bit]
  rw [if_neg hk] at he
  rw [streamPad_tail _ _ (by omega),streamPad_tail _ _ (by omega)]

theorem cosetPairOther {i k : Fin n} (h : k≠i) (a : Fin w) :
    ¬ (w*i.val ≤ a.val+w*k.val ∧ a.val+w*k.val < w*i.val+w) := by
  rcases lt_or_gt_of_ne h with hk|hk
  · have ht := Nat.mul_le_mul_left w (show k.val+1 ≤ i.val from hk)
    rw [Nat.mul_succ] at ht
    omega
  · have ht := Nat.mul_le_mul_left w (show i.val+1 ≤ k.val from hk)
    rw [Nat.mul_succ] at ht
    omega

theorem cosetPairPassive_at (x y : Fin n → Bits w) (i : Fin n) (j : Fin (n*w+n*w)) (t : Fin m)
    (he : t.val = cosetPairPassive w (w*i.val) (n*w) j.val) :
    cosetPairRest i x y j = Reach.zeroFill m (join (SchurCode.pack x) (SchurCode.pack y)) t := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin (n*w) ⊕ Fin (n*w) ≃ Fin _).surjective j
  have hi := cosetPairRoom w i
  cases j with
  | inl j =>
    obtain ⟨⟨k,a⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin w ≃ Fin _).surjective j
    refine (join_left _ _ (finProdFinEquiv (k,a))).trans ?_
    rw [SchurCode.pack_bit]
    change t.val = cosetPairPassive w (w*i.val) (n*w) (a.val+w*k.val) at he
    have hk := cosetPairRoom w k
    by_cases h : k=i
    · subst k
      rw [cosetPairPassive,if_pos (by omega)] at he
      rw [if_pos rfl,streamPad_tail _ _ (by omega)]
      rfl
    rw [cosetPairPassive,if_neg (cosetPairOther h a),if_neg (by omega)] at he
    rw [if_neg h,streamPad_left _ _ _ (finProdFinEquiv (k,a)) he,SchurCode.pack_bit]
  | inr j =>
    obtain ⟨⟨k,a⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin w ≃ Fin _).surjective j
    refine (join_right _ _ (finProdFinEquiv (k,a))).trans ?_
    rw [SchurCode.pack_bit]
    change t.val = cosetPairPassive w (w*i.val) (n*w) (n*w+(a.val+w*k.val)) at he
    rw [cosetPairPassive,if_neg (by omega)] at he
    by_cases h : k=i
    · subst k
      rw [if_pos (by omega)] at he
      rw [if_pos rfl,streamPad_tail _ _ (by omega)]
      rfl
    have ht := cosetPairOther h a
    rw [if_neg (by omega)] at he
    rw [if_neg h,streamPad_right _ _ _ (finProdFinEquiv (k,a)) he,SchurCode.pack_bit]

theorem cosetPair_slot (i : Fin n) (hw : w+w≤N) (x y : Fin n → Bits w) :
    slot (cosetPairLayout i hw) (cosetPairRest i x y) (basisPad N (join (x i) (y i))) =
      basisPad (n*w+n*w+N) (join (SchurCode.pack x) (SchurCode.pack y)) := by
  rw [basisPad,slot_ket,basisPad]
  apply congrArg ket
  funext j
  obtain ⟨j,rfl⟩ := (cosetPairLayout i hw).surjective j
  cases j with
  | inl j =>
    rw [pack_left]
    exact cosetPairActive_at x y i j _ rfl
  | inr j =>
    rw [pack_right]
    exact cosetPairPassive_at x y i j _ rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Batch
section

/-! # Uniform printing of successive operations on corresponding vector entries -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

open Control (place place_length)
abbrev cosetParallelWidth (w N : ℕ) := 2^w*w+2^w*w+N

def cosetParallelSite (w i : ℕ) : Fin (2^w) :=
  ⟨min i (2^w-1),lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (by positivity) Nat.one_pos)⟩

theorem cosetParallelSite_eq (i : Fin (2^w)) : cosetParallelSite w i.val = i :=
  Fin.ext (min_eq_left (by omega))

def cosetSingle (hw : w+w≤N) (U : Circuit N) (i : ℕ) : Circuit (cosetParallelWidth w N) :=
  place (cosetPairLayout (cosetParallelSite w i) hw) U
def cosetParallel (hw : w+w≤N) (U : Circuit N) (k : ℕ) : Circuit (cosetParallelWidth w N) :=
  rowRange (cosetSingle hw U) k

theorem cosetParallel_next (hw : w+w≤N) (U : Circuit N) (i : Fin (2^w)) :
    cosetParallel hw U (i.val+1) = cosetParallel hw U i.val ++ place (cosetPairLayout i hw) U := by
  simp [cosetParallel,rowRange,List.range_succ,cosetSingle,cosetParallelSite_eq]

theorem cosetParallel_length (hw : w+w≤N) (U : Circuit N) (k : ℕ) :
    (cosetParallel hw U k).length = k*U.length := by
  unfold cosetParallel rowRange
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,ih,
      cosetSingle,place_length,Nat.succ_mul]

def cosetParallelAddress (p : ℕ × ℕ × ℕ) := cosetPairActive p.1 p.2.1 p.2.2

theorem cosetParallelAddress_fast :
    Fast (fun t : (ℕ × ℕ × ℕ) × ℕ => cosetParallelAddress t.1 t.2) := by
  have ht := fast_id (α:=(ℕ × ℕ × ℕ) × ℕ)
  have hl := ht.fst.fst
  have hp := ht.fst.snd.fst
  have hm := ht.fst.snd.snd
  exact A2TM.choose (nat_lt.comp (ht.snd.pair hl)) (nplus ht.snd hp)
    (A2TM.choose (nat_lt.comp (ht.snd.pair (nplus hl hl)))
      (nplus hm (nplus (nat_sub.comp (ht.snd.pair hl)) hp)) (nplus (nplus hm hm) ht.snd))

theorem cosetParallelWidth_fast (hf : Fast f) (hk : Fast (fun q => 2^f q)) (hh : Fast h) :
    Fast (fun q => cosetParallelWidth (f q) (h q)) :=
  nplus (nplus (nprod hk hf) (nprod hk hf)) hh

theorem cosetSingle_print {U : ∀ q, Circuit (h q)}
    (hf : Fast f) (hk : Fast (fun q => 2^f q)) (hh : Fast h) (hi : Fast g)
    (hw : ∀ q, f q + f q ≤ h q) (hu : Uniform parameters h U) :
    Uniform parameters (fun q => cosetParallelWidth (f q) (h q))
      (fun q => cosetSingle (hw q) (U q) (g q)) := by
  have hb := binary_k U
  have hl := (TMPlaceCore.fast_unsigned.comp (cosetParallelWidth_fast hf hk hh)).apply (u:=Prod.fst) hb
  have ht := min_binary hi (nat_sub.comp (hk.pair (fast_const 1)))
  have hp := (hf.pair ((nprod hf ht).pair (nprod hk hf))).apply (u:=Prod.fst) hb
  exact uniform_place (u:=fun q => cosetParallelWidth (f q) (h q))
    (a:=fun q => 2^f q*f q + 2^f q*f q) hu
    (fun q => cosetPairLayout (cosetParallelSite (f q) (g q)) (hw q))
    (fun q => (f q,f q*(cosetParallelSite (f q) (g q)).val,2^f q*f q))
    cosetParallelAddress cosetParallelAddress_fast (fun _ _ => rfl) hl hp

theorem cosetParallel_print {U : ∀ q, Circuit (h q)}
    (hf : Fast f) (hk : Fast (fun q => 2^f q)) (hh : Fast h) (hw : ∀ q, f q + f q ≤ h q)
    (hl : ∀ q, 0<(U q).length)
    (hu : Uniform parameters (fun q : ℕ => h q.unpair.1) (fun q => U q.unpair.1)) :
    Uniform parameters (fun q => cosetParallelWidth (f q) (h q))
      (fun q => cosetParallel (hw q) (U q) (2^f q)) := by
  let D := fun q => cosetSingle (hw q) (U q)
  have hm (q : ℕ) : 2^f q ≤ (rows D (fun q => 2^f q) q).length := by
    change 2^f q ≤ (cosetParallel (hw q) (U q) (2^f q)).length
    rw [cosetParallel_length]
    exact Nat.le_mul_of_pos_right _ (hl q)
  have hb := TMPair.unpair.fst
  exact uniform_range D (cosetParallelWidth_fast hf hk hh) hk hm
    (cosetSingle_print (hf.comp hb) (hk.comp hb) (hh.comp hb) TMPair.unpair.snd
      (fun q => hw q.unpair.1) hu)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Choices
section

/-! # Independently bounded distances with a partially populated tape -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

open Coset (amp)
abbrev cosetChoice (x : RoutingRecord.Word w) := { y : RoutingRecord.Word w // y ≤ x }
abbrev cosetPrefix (x : Fisher.Vec w) (k : ℕ) :=
  { y : Fisher.Vec w // ∀ j, y j ≤ x j ∧ (k ≤ j.val → y j = 0) }

def cosetVacant (x : Fisher.Vec w) (k : ℕ) : cosetPrefix x k :=
  ⟨fun _ => 0, fun _ => ⟨Fin.zero_le _,fun _ => rfl⟩⟩

def cosetAdjoin (x : Fisher.Vec w) (i : RoutingRecord.Word w) :
    cosetPrefix x i.val × cosetChoice (x i) ≃ cosetPrefix x (i.val+1) where
  toFun p := ⟨Function.update p.1.val i p.2.val, by
    intro j
    by_cases h : j=i
    · subst j
      rw [Function.update_self]
      exact ⟨p.2.property,fun h => by omega⟩
    rw [Function.update_of_ne h]
    exact ⟨(p.1.property j).1, fun h => (p.1.property j).2 (by omega)⟩⟩
  invFun y := (⟨Function.update y.val i 0, by
    intro j
    by_cases h : j=i
    · subst j
      rw [Function.update_self]
      exact ⟨Fin.zero_le _,fun _ => rfl⟩
    rw [Function.update_of_ne h]
    have hne : j.val≠i.val := fun he => h (Fin.ext he)
    exact ⟨(y.property j).1,fun h' => (y.property j).2 (by omega)⟩⟩,⟨y.val i,(y.property i).1⟩)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change Function.update (Function.update p.1.val i p.2.val) i 0 = p.1.val
      rw [Function.update_idem]
      funext j
      by_cases h : j=i
      · subst j
        rw [Function.update_self,(p.1.property i).2 le_rfl]
      exact Function.update_of_ne h ..
    · exact Subtype.ext (Function.update_self ..)
  right_inv y := by
    apply Subtype.ext
    change Function.update (Function.update y.val i 0) i (y.val i) = y.val
    rw [Function.update_idem,Function.update_eq_self]

def cosetAllChoices (s : Fisher.Labels w) :
    cosetPrefix (Fisher.reflect s.val) (2^w) ≃ Fisher.Distances s.val where
  toFun y i := ⟨y.val i,(y.property i).1⟩
  invFun y := ⟨fun i => (y i).val,fun i => ⟨(y i).property,fun h => by omega⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem cosetAmp_norm (I : Type) [Fintype I] [Nonempty I] :
    ‖WithLp.toLp 2 (fun _ : I => amp I)‖ = 1 := by
  have hs := congrArg norm (Coset.amp_sq I)
  simp only [norm_mul,Complex.norm_natCast,norm_one] at hs
  have he : ‖WithLp.toLp 2 (fun _ : I => amp I)‖^2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [sq,mul_comm]
    exact hs
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : I => amp I))]

theorem cosetAmp_eq {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) :
    amp I = amp J := by
  unfold amp
  rw [Fintype.card_congr e]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Choice Slot
section

/-! # Identifying the retained distance prefix with the spectator register -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

open NandCompiler (zeros left right join_left join_right)
open Control (place)
open Coset (amp)
abbrev cosetBit (x : RoutingRecord.Word w) : Bits w := code (BitVec.ofFin x)

theorem cosetBit_zero (w : ℕ) : cosetBit (0:RoutingRecord.Word w) = zeros w := by
  funext i
  change Nat.testBit 0 i.val = false
  simp

theorem cosetVector_zero (w : ℕ) :
    cosetVector (fun _ : RoutingRecord.Word w => 0) = zeros (2^w*w) := by
  funext i
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin (2^w) × Fin w ≃ Fin _).surjective i
  exact (SchurCode.pack_bit (fun _ => cosetBit (0:RoutingRecord.Word w)) i j).trans
    (congrFun (cosetBit_zero w) j)

theorem cosetAppendZero (N : ℕ) (x : Bits n) (m : ℕ) :
    basisPad N (join x (zeros m)) = basisPad N x := by
  apply congrArg ket
  funext j
  by_cases h : j.val < n
  · rw [streamPad_left _ _ j ⟨_,h⟩ rfl,Reach.zeroFill,dif_pos h]
  rw [streamPad_tail x j (by omega)]
  by_cases hu : j.val < n+m
  · exact streamPad_right _ _ _ ⟨j.val-n,by omega⟩ (by dsimp;omega)
  exact streamPad_tail _ _ (by omega)

def cosetWitness (x : Fisher.Vec w) (i : RoutingRecord.Word w) (y : cosetPrefix x i.val) :=
  cosetPairRest i (fun j => cosetBit (x j)) (fun j => cosetBit (y.val j))

theorem cosetWitness_inj (x : Fisher.Vec w) (i : RoutingRecord.Word w) :
    Function.Injective (cosetWitness x i) := by
  intro y z h
  apply Subtype.ext
  funext k
  by_cases he : k=i
  · subst k
    rw [(y.property i).2 le_rfl,(z.property i).2 le_rfl]
  have hb : cosetBit (y.val k) = cosetBit (z.val k) := by
    funext j
    have hj := congrFun h (right (2^w*w) (2^w*w) (finProdFinEquiv (k,j)))
    unfold cosetWitness cosetPairRest at hj
    rw [join_right,join_right,SchurCode.pack_bit,SchurCode.pack_bit,if_neg he,if_neg he] at hj
    exact hj
  exact congrArg BitVec.toFin (Encoding.inj hb)

def cosetDistanceWord (x y : Fisher.Vec w) := join (cosetVector x) (cosetVector y)
def cosetWordSource (N : ℕ) (x : RoutingRecord.Word w) := basisPad N (cosetBit x)
def cosetWordTarget (N : ℕ) (x : RoutingRecord.Word w) :=
  amp (cosetChoice x) • ∑ y : cosetChoice x, basisPad N (join (cosetBit x) (cosetBit y.val))
def cosetPartial (N : ℕ) (x : Fisher.Vec w) (k : ℕ) :=
  amp (cosetPrefix x k) • ∑ y : cosetPrefix x k,
    basisPad (cosetParallelWidth w N) (cosetDistanceWord x y.val)

theorem cosetWitness_source (hw : w+w≤N) (x : Fisher.Vec w) (i : RoutingRecord.Word w)
    (y : cosetPrefix x i.val) :
    slot (cosetPairLayout i hw) (cosetWitness x i y) (cosetWordSource N (x i)) =
      basisPad (cosetParallelWidth w N) (cosetDistanceWord x y.val) := by
  have hh := cosetPair_slot i hw (fun j => cosetBit (x j)) (fun j => cosetBit (y.val j))
  rw [(y.property i).2 le_rfl,cosetBit_zero,cosetAppendZero] at hh
  exact hh

theorem cosetWitness_target (hw : w+w≤N) (x : Fisher.Vec w) (i : RoutingRecord.Word w)
    (y : cosetPrefix x i.val) (a : cosetChoice (x i)) :
    slot (cosetPairLayout i hw) (cosetWitness x i y)
      (basisPad N (join (cosetBit (x i)) (cosetBit a.val))) =
    basisPad (cosetParallelWidth w N) (cosetDistanceWord x (cosetAdjoin x i (y,a)).val) := by
  let z := Function.update y.val i a.val
  have hh := cosetPair_slot i hw (fun j => cosetBit (x j)) (fun j => cosetBit (z j))
  have he : cosetPairRest i (fun j => cosetBit (x j)) (fun j => cosetBit (z j)) =
      cosetWitness x i y := by
    unfold cosetPairRest cosetWitness
    have ht : (fun j => if j=i then zeros w else cosetBit (z j)) =
        (fun j => if j=i then zeros w else cosetBit (y.val j)) := by
      funext j
      by_cases h : j=i
      · simp only [if_pos h]
      · rw [if_neg h,if_neg h]
        exact congrArg cosetBit (Function.update_of_ne h ..)
    rw [ht]
    rfl
  rw [he,show z i = a.val from Function.update_self ..] at hh
  exact hh

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Partial
section

/-! # Norm-one prefix weights and coherent addition of the next distance -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open SchurSlice (Sorted W)
open Tableaux (Word Perm)
open LabelConversion (Packed)
open SmallValid (bits)
open CosetBoundary (starts)
open CosetCode (images)
open BitCircuit (code width Encoding)
open ShuffleLift (slot slot_ket)
open Control (flat)
open GridFlagAux (turn pack_turn)
variable {n d m N w b a j k t u z q : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x : Word n d} {μ : Sorted n d} {σ τ : Perm n}

open Coset (amp)
open Control (place)

theorem cosetPartial_zero (N : ℕ) (x : Fisher.Vec w) :
    cosetPartial N x 0 = basisPad (cosetParallelWidth w N) (cosetVector x) := by
  let : Unique (cosetPrefix x 0) := ⟨⟨cosetVacant x 0⟩,fun y =>
    Subtype.ext (funext (fun i => (y.property i).2 (Nat.zero_le _)))⟩
  rw [cosetPartial,Fintype.sum_unique]
  have h : amp (cosetPrefix x 0) = 1 := by simp [amp]
  rw [h,one_smul]
  change basisPad _ (join (cosetVector x) (cosetVector (fun _ : RoutingRecord.Word w => 0))) = _
  rw [cosetVector_zero,cosetAppendZero]

theorem cosetPartial_source (hw : w+w≤N) (x : Fisher.Vec w) (i : RoutingRecord.Word w) :
    cosetPartial N x i.val =
      ∑ y : cosetPrefix x i.val, (amp (cosetPrefix x i.val)) •
        slot (cosetPairLayout i hw) (cosetWitness x i y) (cosetWordSource N (x i)) := by
  rw [cosetPartial,Finset.smul_sum]
  exact Finset.sum_congr rfl fun y _ => congrArg (_ • ·) (cosetWitness_source hw x i y).symm

theorem cosetPartial_target (hw : w+w≤N) (x : Fisher.Vec w) (i : RoutingRecord.Word w) :
    cosetPartial N x (i.val+1) =
      ∑ y : cosetPrefix x i.val, (amp (cosetPrefix x i.val)) •
        slot (cosetPairLayout i hw) (cosetWitness x i y) (cosetWordTarget N (x i)) := by
  rw [cosetPartial,← cosetAmp_eq (cosetAdjoin x i),Coset.amp_prod,← Equiv.sum_comp (cosetAdjoin x i),
    Fintype.sum_prod_type,Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_smul,cosetWordTarget,map_smul,map_sum]
  simp only [cosetWitness_target]

def CosetDigitAction (w q : ℕ) (U : Circuit N) : Prop :=
  ∀ x : RoutingRecord.Word w, ‖run U (cosetWordSource N x) - cosetWordTarget N x‖ ≤ 1 / (q:ℝ)

theorem cosetPartial_step (hw : w+w≤N) {U : Circuit N} (hu : CosetDigitAction w q U)
    (x : Fisher.Vec w) (i : RoutingRecord.Word w) :
    ‖run (place (cosetPairLayout i hw) U) (cosetPartial N x i.val) -
      cosetPartial N x (i.val+1)‖ ≤ 1/(q:ℝ) := by
  let : Nonempty (cosetPrefix x i.val) := ⟨cosetVacant x i.val⟩
  have ht := CosetPhysical.controlled (cosetPairLayout i hw) (cosetWitness x i)
    (cosetWitness_inj x i) U (fun _ => cosetWordSource N (x i))
    (fun _ => cosetWordTarget N (x i)) (1/(q:ℝ)) (by positivity)
    (fun _ => hu (x i)) (fun _ => amp (cosetPrefix x i.val))
  rw [cosetAmp_norm,mul_one] at ht
  rw [cosetPartial_source hw x i,cosetPartial_target hw x i]
  exact ht

theorem cosetParallel_run (hw : w+w≤N) {U : Circuit N} (hu : CosetDigitAction w q U)
    (x : Fisher.Vec w) (hk : k ≤ 2^w) :
    ‖run (cosetParallel hw U k) (basisPad (cosetParallelWidth w N) (cosetVector x)) -
      cosetPartial N x k‖ ≤ (k:ℝ) * (1/(q:ℝ)) := by
  induction k with
  | zero =>
    rw [cosetPartial_zero]
    change ‖basisPad _ (cosetVector x) - basisPad _ (cosetVector x)‖ ≤ _
    simp
  | succ k ih =>
    let i : RoutingRecord.Word w := ⟨k,hk⟩
    have ht := cosetPartial_step hw hu x i
    rw [cosetParallel_next hw U i,run_append,Nat.cast_succ,add_mul,one_mul]
    have htri (x y z : Space (cosetParallelWidth w N)) :
        ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by simpa only [dist_eq_norm] using dist_triangle x y z
    refine (htri _ (run (place (cosetPairLayout i hw) U) (cosetPartial N x k)) _).trans
      (add_le_add ?_ ht)
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact ih (Nat.le_of_succ_le hk)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Join
section

/-! # Parallel table queries with identity fallback, including duplicate keys -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

variable {p : Updates a w m} {q : Queries a k} {y : Fin k → Word w}

def fsKeepRows (n w : ℕ) (F : ℕ → ℕ) (A B : DataBank) :=
  tile (4*w) (fun i => moveRows (n+4*w*i) (F i) (A i) (B i))

theorem fsKeep_safe {F : ℕ → ℕ} (hf : Accepts n k F) (ha : Available n k w A)
    (hb : Available n k w B) : Live n (4*w*k) (fsKeepRows n w F A B) := by
  apply tile_safe
  intro i hi
  exact move_safe ((ha i hi).weaken (Nat.le_add_right ..))
    ((hb i hi).weaken (Nat.le_add_right ..)) ((hf i hi).trans_le (Nat.le_add_right ..))

def fsJoinRows (n m k a w : ℕ) (X Y A B : DataBank) :=
  concatAt (ledgerJoinSize m k a w) (ledgerJoinRows n m k a w X Y A)
    (fsKeepRows (n+ledgerJoinSize m k a w) w
      (ledgerJoinFlag n m k a w) (ledgerJoinBank n m k a w X Y A) B)

theorem fsJoin_safe (hp : ReadyRows n a w m X Y) (hq : Available n k a A)
    (hb : Available n k w B) :
    Live n (ledgerExactSize m k a w) (fsJoinRows n m k a w X Y A B) :=
  concat_safe (ledgerJoin_safe hp hq) (fsKeep_safe (ledgerJoin_before hp hq).1
    (ledgerJoin_before hp hq).2 (lift_bank hb (Nat.le_add_right ..)))

def fsApply (p : Updates a w m) (q : Queries a k) (y : Fin k → Word w) (i : Fin k) :=
  if (LabelRankJoin.lookup (p,q) i).1 then (LabelRankJoin.lookup (p,q) i).2 else y i

theorem fsJoin_action (hp : RecordInputs v p X Y) (hq : WordBank v A q) (hb : WordBank v B y)
    (h : Runs n (ledgerExactSize m k a w) (fsJoinRows n m k a w X Y A B) v) :
    WordBank v (ledgerExactBank n m k a w) (fsApply p q y) := by
  obtain ⟨ha,hd⟩ := concat_run h
  obtain ⟨h₁,h₂⟩ := ledgerJoin_action hp hq ha
  intro i
  have he := move_result (tile_run hd i.val i.isLt) (h₁ i) (hb i)
  rw [h₂] at he
  unfold fsApply
  split <;> rename_i hg
  · rw [if_pos hg] at he
    change Encodes v w _ (if (LabelRankJoin.lookup (p,q) i).1
      then LabelConversion.lookup p q i else (0:Word w)).val
    rw [if_pos hg]
    exact he
  · rw [if_neg hg] at he
    exact he

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Tags
section

/-! # Static block coordinates separating concurrent sparse joins -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

variable {y q x : Fin m → Word w} {F G : ℕ → ℕ}

def fsKey (a : ℕ) (x : Word w) : Word (w+(w+1)) :=
  ⟨field w (a % (2^(w+1))) x.val,
    field_bound (Nat.mod_lt a (by positivity : 0<2^(w+1))) x.isLt⟩

theorem fsKey_val {a : ℕ} (ha : a<2^(w+1)) (x : Word w) :
    (fsKey a x).val = field w a x.val := by
  simp only [fsKey,Nat.mod_eq_of_lt ha]

theorem fsKey_inj {x y : Word w} (ha : a<2^(w+1)) (hb : b<2^(w+1))
    (hh : fsKey a x = fsKey b y) : a=b ∧ x=y := by
  have he := congrArg Fin.val hh
  rw [fsKey_val ha,fsKey_val hb] at he
  have ht : a=b := by
    rcases lt_trichotomy a b with h|h|h
    · exact (field_lt x.isLt (x':=b) (y':=y.val) (.inl h)).ne he |>.elim
    · exact h
    exact (field_lt y.isLt (x':=a) (y':=x.val) (.inl h)).ne he.symm |>.elim
  subst b
  exact ⟨rfl,Fin.ext (Nat.add_right_cancel he)⟩

def fsTag (w z : ℕ) (F : ℕ → ℕ) (X : DataBank) (i : ℕ) :=
  joinAt w (X i) (fixedWord z (F i))

def fsTags (F : ℕ → ℕ) (x : Fin m → Word w) (i : Fin m) := fsKey (F i.val) (x i)

def fsPrice (m w : ℕ) := ledgerExactSize m m (w+(w+1)) w
def fsRows (n m w z : ℕ) (F G : ℕ → ℕ) (X Y A : DataBank) :=
  fsJoinRows n m m (w+(w+1)) w (fsTag w z F X) Y (fsTag w z G A) A
def fsBank (n m w : ℕ) := ledgerExactBank n m m (w+(w+1)) w

theorem fsBefore (n m w : ℕ) : Available (n+fsPrice m w) m w (fsBank n m w) := by
  rw [fsPrice,ledgerExactSize,← Nat.add_assoc]
  exact keep_before _ _ _

theorem fsTag_safe (hz : z+2≤n) (hx : Available n m w X) (F : ℕ → ℕ) :
    Available n m (w+(w+1)) (fsTag w z F X) :=
  fun i hi => join_safe (hx i hi) ((fixedWord_safe _ _ _).weaken hz)

theorem fsSafe (hz : z+2≤n) (hx : Available n m w X) (hy : Available n m w Y)
    (ha : Available n m w A) (F G : ℕ → ℕ) :
    Live n (fsPrice m w) (fsRows n m w z F G X Y A) :=
  fsJoin_safe ⟨fsTag_safe hz hx F,hy⟩ (fsTag_safe hz ha G) ha

theorem fsTag_read (hz : FixedPair v z) (hx : WordBank v X x)
    (hf : ∀ i : Fin m, F i.val<2^(w+1)) :
    WordBank v (fsTag w z F X) (fsTags F x) := by
  intro i
  rw [fsTags,fsKey_val (hf i)]
  exact join_value (x i).isLt (hx i) (fixedWord_run hz _ _)

theorem fsAction {ans : Fin m → Word w} (hz : FixedPair v z)
    (hx : WordBank v X x) (hy : WordBank v Y y) (hq : WordBank v A q)
    (hf : ∀ i : Fin m, F i.val<2^(w+1)) (hg : ∀ i : Fin m, G i.val<2^(w+1))
    (hit : ∀ i j : Fin m, F j.val=G i.val → x j=q i → y j=ans i)
    (miss : ∀ i : Fin m, (∀ j : Fin m, F j.val=G i.val → x j≠q i) → q i=ans i)
    (h : Runs n (fsPrice m w) (fsRows n m w z F G X Y A) v) :
    WordBank v (fsBank n m w) ans := by
  let p := fun i : Fin m => (fsTags F x i,y i)
  have hp : RecordInputs v p (fsTag w z F X) Y := fun i =>
    ⟨fsTag_read hz hx hf i,hy i⟩
  have he := fsJoin_action hp (fsTag_read hz hq hg) hq h
  have hs : fsApply p (fsTags G q) q = ans := by
    funext i
    unfold fsApply
    rcases LabelRankJoin.spec (p,fsTags G q) i with ⟨e,H⟩|⟨j,hj,e⟩
    · rw [e]
      exact miss i (fun j ha hb => H j (by change fsKey (F j.val) (x j) = fsKey _ _;rw [ha,hb]))
    · obtain ⟨ha,hb⟩ := fsKey_inj (hf j) (hg i) hj
      rw [e]
      exact hit i j ha hb
  rw [hs] at he
  exact he

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Blocks
section

/-! # Dyadic block addresses of the product and the two children -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

def fsBase (d i : ℕ) := i / 2^d * 2^d
def fsLeft (d i : ℕ) := fsBase (d+1) i
def fsRight (d i : ℕ) := fsLeft d i + 2^d

theorem fsBase_le (d i : ℕ) : fsBase d i ≤ i := Nat.div_mul_le_self _ _

theorem fsBase_lt (d i : ℕ) : i < fsBase d i + 2^d := by
  have h := Nat.lt_mul_div_succ i (by positivity : 0 < 2^d)
  rwa [Nat.mul_succ,Nat.mul_comm (2^d) (i / 2^d)] at h

theorem fsBase_fit (hd : d≤w) (hi : i<2^w) : fsBase d i + 2^d ≤ 2^w := by
  obtain ⟨a,ha⟩ := pow_dvd_pow 2 hd
  rw [ha,Nat.mul_comm]
  rw [ha,Nat.mul_comm] at hi
  rw [fsBase,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^d)).mpr hi)

theorem fsBase_eq (h : 2^d ∣ a) (hl : a≤ i) (hr : i<a+2^d) : fsBase d i = a := by
  obtain ⟨k,hk⟩ := h
  rw [Nat.mul_comm] at hk
  rw [hk] at hl hr ⊢
  rw [← Nat.succ_mul] at hr
  rw [fsBase,Nat.div_eq_of_lt_le hl hr]

theorem fsBase_multiple (d i : ℕ) : 2^d ∣ fsBase d i := dvd_mul_left _ _

theorem fsLeft_multiple (d i : ℕ) : 2^d ∣ fsLeft d i :=
  (pow_dvd_pow 2 (Nat.le_succ d)).trans (fsBase_multiple _ _)

theorem fsRight_multiple (d i : ℕ) : 2^d ∣ fsRight d i :=
  dvd_add (fsLeft_multiple d i) (dvd_refl _)

theorem fsRight_fit (hd : d<w) (hi : i<2^w) : fsRight d i + 2^d ≤ 2^w := by
  have h := fsBase_fit hd hi
  rw [pow_succ,mul_two,← Nat.add_assoc] at h
  exact h

theorem fsRight_gt (d i : ℕ) : i < fsRight d i + 2^d := by
  have h := fsBase_lt (d+1) i
  rw [pow_succ,mul_two,← Nat.add_assoc] at h
  exact h

theorem fsBase_left (hi : i < fsRight d i) : fsBase d i = fsLeft d i :=
  fsBase_eq (fsLeft_multiple _ _) (fsBase_le _ _) hi

theorem fsBase_right (hi : fsRight d i ≤ i) : fsBase d i = fsRight d i :=
  fsBase_eq (fsRight_multiple _ _) hi (fsRight_gt _ _)

theorem fsBase_zero (i : ℕ) : fsBase 0 i = i := by simp [fsBase]

theorem fsBase_top (hi : i<2^w) : fsBase w i = 0 := by
  rw [fsBase,Nat.div_eq_of_lt hi,zero_mul]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Product
section

/-! # A row pair for every source address, covering the support of each dyadic product -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

variable {y : Vec w}

abbrev fsDual (w : ℕ) := 2^w+2^w

def fsSite (w i : ℕ) := if i<2^w then i else i-2^w

def fsKeys (y : Vec w) : Fin (fsDual w) → Word w :=
  Fin.append (id : Vec w) y

def fsResult (y : Vec w) (d : ℕ) (i : Fin (fsDual w)) :=
  Fisher.block y (fsBase d (fsSite w i.val)) (2^d) (fsKeys y i)

def fsMap (y : Vec w) (i : Word w) := Fisher.block y 0 (2^w) i

def fsSlice (y : Vec w) (d : ℕ) (i : Word w) :=
  Fisher.block y (fsBase d i.val) (2^d) i

theorem fsSite_left (i : Word w) : fsSite w (Fin.castAdd (2^w) i).val = i.val :=
  if_pos i.isLt

theorem fsSite_right (i : Word w) : fsSite w (Fin.natAdd (2^w) i).val = i.val := by
  simp only [Fin.val_natAdd,fsSite,if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)),
    Nat.add_sub_cancel_left]

theorem fsSite_lt (i : Fin (fsDual w)) : fsSite w i.val < 2^w := by
  have hi : i.val<2^w+2^w := i.isLt
  unfold fsSite
  split <;> omega

theorem fsKeys_left (y : Vec w) (i : Word w) : fsKeys y (Fin.castAdd (2^w) i) = i :=
  Fin.append_left _ _ _

theorem fsKeys_right (y : Vec w) (i : Word w) : fsKeys y (Fin.natAdd (2^w) i) = y i :=
  Fin.append_right _ _ _

theorem fsResult_zero (y : Vec w) : fsResult y 0 = Fin.append y (id : Vec w) := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    rw [fsResult,fsSite_left,fsBase_zero,Fisher.block_leaf,Fisher.addr_id,fsKeys_left,
      Equiv.swap_apply_left,Fin.append_left]
  | right i =>
    rw [fsResult,fsSite_right,fsBase_zero,Fisher.block_leaf,Fisher.addr_id,fsKeys_right,
      Equiv.swap_apply_right,Fin.append_right]
    rfl

theorem fsResult_top (y : Vec w) (i : Word w) :
    fsResult y w (Fin.castAdd (2^w) i) = fsMap y i := by
  rw [fsResult,fsSite_left,fsBase_top i.isLt,fsKeys_left]
  rfl

theorem fsSlice_zero (y : Vec w) : fsSlice y 0 = y := by
  funext i
  rw [fsSlice,fsBase_zero,Fisher.block_leaf,Fisher.addr_id,Equiv.swap_apply_left]

theorem fsSlice_top (y : Vec w) : fsSlice y w = fsMap y := by
  funext i
  rw [fsSlice,fsBase_top i.isLt]
  rfl

theorem fs_miss_product (y : Vec w) (x : Word w)
    (ha : 2^d ∣ a) (hl : a+2^d≤2^w)
    (hn : ∀ j : Fin (fsDual w), fsBase d (fsSite w j.val)=a → fsKeys y j≠x) :
    x = Fisher.block y a (2^d) x := by
  symm
  apply Fisher.block_fixed
  intro i hi
  let r := Fisher.addr w (a+i)
  have hr : r.val=a+i := Fisher.addr_val (by omega)
  have hm : fsBase d r.val=a := fsBase_eq ha (by omega) (by omega)
  have hx := hn (Fin.castAdd (2^w) r) (by rw [fsSite_left,hm])
  have hy := hn (Fin.natAdd (2^w) r) (by rw [fsSite_right,hm])
  rw [fsKeys_left] at hx
  rw [fsKeys_right] at hy
  exact ⟨hx,hy⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Merge
section

/-! # Two batched lookups multiply the child permutations on all parent keys -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

variable {y : Vec w}

def fsTagBase (w d i : ℕ) := fsBase d (fsSite w i)
def fsTarget (w : ℕ) (F : ℕ → ℕ) (i : ℕ) := F (fsSite w i)
def fsUnitPrice (w : ℕ) := fsPrice (fsDual w) w
def fsProductRows (n w z d : ℕ) (F : ℕ → ℕ) (X Y A : DataBank) :=
  fsRows n (fsDual w) w z (fsTagBase w d) (fsTarget w F) X Y A

theorem fsProduct_safe (hz : z+2≤n) (hx : Available n (fsDual w) w X)
    (hy : Available n (fsDual w) w Y) (ha : Available n (fsDual w) w A)
    (d : ℕ) (F : ℕ → ℕ) :
    Live n (fsUnitPrice w) (fsProductRows n w z d F X Y A) :=
  fsSafe hz hx hy ha _ _

theorem fsBase_fits (w d : ℕ) (i : Fin (fsDual w)) :
    fsTagBase w d i.val < 2^(w+1) :=
  ((fsBase_le _ _).trans_lt (fsSite_lt i)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem fsProduct_action {F : ℕ → ℕ} {q : Fin (fsDual w) → Word w}
    (hz : FixedPair v z) (hx : WordBank v X (fsKeys y))
    (hy : WordBank v Y (fsResult y d)) (ha : WordBank v A q)
    (hf : ∀ i<2^w, 2^d ∣ F i) (hg : ∀ i<2^w, F i + 2^d ≤ 2^w)
    (h : Runs n (fsUnitPrice w) (fsProductRows n w z d F X Y A) v) :
    WordBank v (fsBank n (fsDual w) w)
      (fun i => Fisher.block y (F (fsSite w i.val)) (2^d) (q i)) := by
  refine fsAction hz hx hy ha (fsBase_fits w d) ?_ ?_ ?_ h
  · intro i
    exact ((Nat.le_add_right _ _).trans (hg _ (fsSite_lt i))).trans_lt
      (by rw [pow_succ];have : 0<2^w := (by positivity);omega)
  · intro i j hs ht
    change fsBase d (fsSite w j.val)=F (fsSite w i.val) at hs
    rw [fsResult,hs,ht]
  · intro i hi
    exact fs_miss_product y (q i) (hf _ (fsSite_lt i)) (hg _ (fsSite_lt i)) hi

def fsMergePrice (w : ℕ) := fsUnitPrice w + fsUnitPrice w
def fsMergeRows (n w z d : ℕ) (X Y : DataBank) :=
  concatAt (fsUnitPrice w) (fsProductRows n w z d (fsLeft d) X Y X)
    (fsProductRows (n+fsUnitPrice w) w z d (fsRight d) X Y
      (fsBank n (fsDual w) w))
def fsMergeBank (n w : ℕ) := fsBank (n+fsUnitPrice w) (fsDual w) w

theorem fsMerge_safe (hz : z+2≤n) (hx : Available n (fsDual w) w X)
    (hy : Available n (fsDual w) w Y) (d : ℕ) :
    Live n (fsMergePrice w) (fsMergeRows n w z d X Y) :=
  concat_safe (fsProduct_safe hz hx hy hx _ _) (fsProduct_safe
    (hz.trans (Nat.le_add_right ..)) (lift_bank hx (Nat.le_add_right ..))
    (lift_bank hy (Nat.le_add_right ..)) (fsBefore _ _ _) _ _)

theorem fsMerge_before (n w : ℕ) :
    Available (n+fsMergePrice w) (fsDual w) w (fsMergeBank n w) := by
  rw [fsMergePrice,← Nat.add_assoc]
  exact fsBefore _ _ _

theorem fsMerge_action (hd : d<w) (hz : FixedPair v z) (hx : WordBank v X (fsKeys y))
    (hy : WordBank v Y (fsResult y d))
    (h : Runs n (fsMergePrice w) (fsMergeRows n w z d X Y) v) :
    WordBank v (fsMergeBank n w) (fsResult y (d+1)) := by
  obtain ⟨ha,hb⟩ := concat_run h
  have hm := fsProduct_action hz hx hy hx (fun i _ => fsLeft_multiple d i)
    (fun i hi => (Nat.le_add_right (fsRight d i) _).trans (fsRight_fit hd hi)) ha
  have hs := fsProduct_action hz hx hy hm (fun i _ => fsRight_multiple d i)
    (fun _ hi => fsRight_fit hd hi) hb
  intro i
  rw [fsResult,Fisher.block_merge]
  exact hs i

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Chain
section

/-! # Straight-line loops with constant-size stages and retained history -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

def fsLayer (n s : ℕ) (X : DataBank) (Z : ℕ → DataBank) (i : ℕ) :=
  if i=0 then X else Z (n+s*(i-1))

def fsChain (n s : ℕ) (X : DataBank) (Z : ℕ → DataBank)
    (P : ℕ → ℕ → DataBank → ℕ → Step) :=
  tile s (fun i => P i (n+s*i) (fsLayer n s X Z i))

variable {s : ℕ} {Z : ℕ → DataBank} {P : ℕ → ℕ → DataBank → ℕ → Step}

theorem fsLayer_next (n s : ℕ) (X : DataBank) (Z : ℕ → DataBank) (i : ℕ) :
    fsLayer n s X Z (i+1) = Z (n+s*i) := by simp [fsLayer]

theorem fsLayer_before (hx : Available n m w X)
    (hz : ∀ a, Available (a+s) m w (Z a)) (i : ℕ) :
    Available (n+s*i) m w (fsLayer n s X Z i) := by
  cases i with
  | zero => simpa only [fsLayer,ite_true,Nat.mul_zero,Nat.add_zero] using hx
  | succ i =>
    rw [fsLayer_next,Nat.mul_succ,← Nat.add_assoc]
    exact hz _

theorem fsChain_safe (hx : Available n m w X)
    (hz : ∀ a, Available (a+s) m w (Z a))
    (hp : ∀ i<k, ∀ a, n≤a → ∀ B, Available a m w B → Live a s (P i a B)) :
    Live n (s*k) (fsChain n s X Z P) :=
  tile_safe (fun i hi => hp i hi _ (Nat.le_add_right _ _) _ (fsLayer_before hx hz i))

theorem fsChain_action (D : ℕ → Fin m → Word w)
    (hx : WordBank v X (D 0))
    (hp : ∀ i<k, ∀ a B, WordBank v B (D i) →
      Runs a s (P i a B) v → WordBank v (Z a) (D (i+1)))
    (h : Runs n (s*k) (fsChain n s X Z P) v) :
    WordBank v (fsLayer n s X Z k) (D k) := by
  suffices ∀ i≤k, WordBank v (fsLayer n s X Z i) (D i) from this k le_rfl
  intro i hi
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [fsLayer_next]
    exact hp i hi _ _ (ih (by omega)) (tile_run h i hi)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Forward
section

/-! # Uniform dyadic product evaluation on input and destination rows -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

variable {y : Vec w}

def fsIndices (z : ℕ) : DataBank := fun i => fixedWord z i
def fsKeyBank (z w : ℕ) (Y : DataBank) := mixBanks (2^w) (fsIndices z) Y
def fsStart (z w : ℕ) (Y : DataBank) := mixBanks (2^w) Y (fsIndices z)
def fsFirst (w z : ℕ) (Y : DataBank) (d a : ℕ) (B : DataBank) :=
  fsMergeRows a w z (min d w) (fsKeyBank z w Y) B
def fsFwdPrice (w : ℕ) := fsMergePrice w * w
def fsFwd (n w z : ℕ) (Y : DataBank) :=
  fsChain n (fsMergePrice w) (fsStart z w Y) (fun a => fsMergeBank a w) (fsFirst w z Y)
def fsFwdBank (n w z : ℕ) (Y : DataBank) :=
  fsLayer n (fsMergePrice w) (fsStart z w Y) (fun a => fsMergeBank a w) w

theorem fsIndices_safe (hz : z+2≤n) (w : ℕ) : Available n (2^w) w (fsIndices z) :=
  fun _ _ => (fixedWord_safe _ _ _).weaken hz

theorem fsIndices_read (hz : FixedPair v z) (w : ℕ) :
    WordBank v (fsIndices z) (id : Vec w) := fun i => fixedWord_run hz _ _

theorem fsMix_read {a b : Vec w} (ha : WordBank v X a) (hb : WordBank v Y b) :
    WordBank v (mixBanks (2^w) X Y) (Fin.append a b) := by
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [mixBanks,Fin.val_castAdd,if_pos i.isLt,Fin.append_left]
    exact ha i
  | right i =>
    simp only [mixBanks,Fin.val_natAdd,if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left,Fin.append_right]
    exact hb i

theorem fsFwd_safe (hz : z+2≤n) (hy : Available n (2^w) w Y) :
    Live n (fsFwdPrice w) (fsFwd n w z Y) := by
  have hi := fsIndices_safe hz w
  apply fsChain_safe (mixBanks_ready hy hi) (fun a => fsMerge_before a w)
  intro d hd a ha B hb
  exact fsMerge_safe (hz.trans ha) (lift_bank (mixBanks_ready hi hy) ha) hb _

theorem fsFwd_before (hz : z+2≤n) (hy : Available n (2^w) w Y) :
    Available (n+fsFwdPrice w) (2^w) w (fsFwdBank n w z Y) := by
  have hs := fsLayer_before (mixBanks_ready hy (fsIndices_safe hz w))
    (fun a => fsMerge_before a w) w
  intro i hi
  exact hs i (hi.trans_le (Nat.le_add_right _ _))

theorem fsFwd_action (hz : FixedPair v z) (hy : WordBank v Y y)
    (h : Runs n (fsFwdPrice w) (fsFwd n w z Y) v) :
    WordBank v (fsFwdBank n w z Y) (fsMap y) := by
  have hi := fsIndices_read hz w
  have hs : WordBank v (fsStart z w Y) (fsResult y 0) := by
    rw [fsResult_zero]
    exact fsMix_read hy hi
  have ht := fsChain_action (fsResult y) hs (P:=fsFirst w z Y)
    (Z:=fun a => fsMergeBank a w) (s:=fsMergePrice w) (k:=w) (n:=n)
  have hu := ht (fun i ha a B hb hr => by
    rw [fsFirst,min_eq_left ha.le] at hr
    exact fsMerge_action ha hz (fsMix_read hi hy) hb hr) h
  intro i
  rw [← fsResult_top]
  exact hu (Fin.castAdd (2^w) i)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Jump
section

/-! # Shortcutting all right-child products in parallel -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

variable {y : Vec w}

theorem fsRight_same (h : fsBase d j = fsRight d i) :
    fsRight d j = fsRight d i ∧ fsRight d i ≤ j := by
  have hm := fsBase_le d j
  have hn := fsBase_lt d j
  rw [h] at hm hn
  refine ⟨?_,hm⟩
  have hl : fsLeft d i ≤ j := (Nat.le_add_right ..).trans hm
  have hu : j < fsLeft d i + 2^(d+1) := by rw [pow_succ,mul_two,← Nat.add_assoc];exact hn
  exact congrArg (· + 2^d) (fsBase_eq (fsBase_multiple _ _) hl hu)

theorem fs_low (y : Vec w) (hy : Valid y) (i : Word w) (hi : i.val<fsRight d i.val) :
    (fsSlice y d i).val < fsRight d i.val := by
  rw [fsSlice,fsBase_left hi]
  exact Fisher.block_below _ _ hy _ _ hi

theorem fs_right_value (y : Vec w) (hy : Valid y) (i : Word w)
    (hi : fsRight d i.val ≤ i.val) : fsSlice y (d+1) i = fsSlice y d i := by
  rw [fsSlice,fsSlice,fsBase_right hi,Fisher.block_merge,
    Fisher.block_above y (fsBase (d+1) i.val) hy (2^d) i hi]
  rfl

theorem fs_left_value (y : Vec w) (hy : Valid y) (hd : d<w) (i : Word w)
    (hi : i.val<fsRight d i.val) :
    (Fisher.step y (fsRight d i.val) d)^[2^w] (fsSlice y (d+1) i) = fsSlice y d i := by
  have lo := fs_low y hy i hi
  have ha : fsSlice y (d+1) i = Fisher.block y (fsRight d i.val) (2^d) (fsSlice y d i) := by
    rw [fsSlice,fsSlice,fsBase_left hi,Fisher.block_merge]
    rfl
  have hs := Fisher.step_returns y (fsRight d i.val) d hy (fsRight_fit hd i.isLt) _ lo
  have hf : Fisher.step y (fsRight d i.val) d (fsSlice y d i) = fsSlice y d i :=
    if_neg (fun p => lo.not_ge p.1)
  have hh : 2^d≤2^w := Nat.pow_le_pow_right (by decide) hd.le
  suffices ∀ a : ℕ,
      (Fisher.step y (fsRight d i.val) d)^[a+2^d] (fsSlice y (d+1) i) = fsSlice y d i by
    simpa only [Nat.sub_add_cancel hh] using this (2^w-2^d)
  intro a
  rw [Function.iterate_add_apply,ha,hs,Function.iterate_fixed hf]

def fsJump (y : Vec w) (d j : ℕ) (i : Word w) :=
  if i.val<fsRight d i.val then fsSlice y (d+1) i else
    (Fisher.step y (fsRight d i.val) d)^[2^j] i

theorem fsJump_zero (y : Vec w) (hy : Valid y) (d : ℕ) :
    fsJump y d 0 = fsSlice y (d+1) := by
  funext i
  rw [fsJump]
  split
  · rfl
  rename_i h
  have hl := Nat.le_of_not_gt h
  rw [fs_right_value y hy i hl,fsSlice,fsBase_right hl,pow_zero,Function.iterate_one,
    Fisher.step,if_pos ⟨hl,fsRight_gt d i.val⟩]

theorem fsJump_hit (y : Vec w) (j : ℕ) (r : Word w)
    (hr : fsBase d r.val = fsRight d i) :
    fsJump y d j r = (Fisher.step y (fsRight d i) d)^[2^j] r := by
  obtain ⟨he,hl⟩ := fsRight_same hr
  rw [fsJump,he,if_neg (Nat.not_lt.mpr hl)]

theorem fsJump_miss (y : Vec w) (j : ℕ) (q : Word w)
    (hn : ∀ r : Word w, fsBase d r.val = fsRight d i → r ≠ q) :
    q = (Fisher.step y (fsRight d i) d)^[2^j] q := by
  symm
  apply Function.iterate_fixed
  apply if_neg
  intro h
  exact hn q (fsBase_eq (fsRight_multiple d i) h.1 h.2) rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Batch
section

/-! # Parallel sparse doubling and extraction by a disabled sentinel tag -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

variable {y : Vec w}

def fsUse (w d : ℕ) (last : Bool) (i : ℕ) :=
  if i<fsRight d i then (if last then fsRight d i else 2^w)
  else (if last then 2^w else fsRight d i)

def fsJumpPrice (w : ℕ) := fsPrice (2^w) w
def fsJumpRows (n w z d : ℕ) (last : Bool) (Y A : DataBank) :=
  fsRows n (2^w) w z (fsBase d) (fsUse w d last) (fsIndices z) Y A
def fsJumpBank (n w : ℕ) := fsBank n (2^w) w

theorem fsJump_safe (hz : z+2≤n) (hy : Available n (2^w) w Y)
    (ha : Available n (2^w) w A) (d : ℕ) (last : Bool) :
    Live n (fsJumpPrice w) (fsJumpRows n w z d last Y A) :=
  fsSafe hz (fsIndices_safe hz w) hy ha _ _

theorem fsUse_fit (hd : d<w) (last : Bool) (i : Word w) :
    fsUse w d last i.val < 2^(w+1) := by
  have hi := fsRight_fit hd i.isLt
  have : 0<2^w := by positivity
  have hb : 2^w < 2^(w+1) := by rw [pow_succ,mul_two];exact Nat.lt_add_of_pos_right this
  have hs := ((Nat.le_add_right _ _).trans hi).trans_lt hb
  unfold fsUse
  split_ifs <;> first | exact hs | exact hb

theorem fsUse_cases (w d i : ℕ) (last : Bool) :
    fsUse w d last i = 2^w ∨ fsUse w d last i = fsRight d i := by
  unfold fsUse
  split_ifs <;> simp

def fsBatch (y : Vec w) (d j : ℕ) (last : Bool) (q : Vec w) (i : Word w) :=
  if fsUse w d last i.val = 2^w then q i else
    (Fisher.step y (fsRight d i.val) d)^[2^j] (q i)

theorem fsBatch_action {last : Bool} {q : Vec w} (hd : d<w)
    (hz : FixedPair v z) (hy : WordBank v Y (fsJump y d j)) (hq : WordBank v A q)
    (h : Runs n (fsJumpPrice w) (fsJumpRows n w z d last Y A) v) :
    WordBank v (fsJumpBank n w) (fsBatch y d j last q) := by
  refine fsAction hz (fsIndices_read hz w) hy hq ?_ (fsUse_fit hd last) ?_ ?_ h
  · intro i
    exact ((fsBase_le _ _).trans_lt i.isLt).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  · intro i r hr hx
    have hu := (fsBase_le d r.val).trans_lt r.isLt
    rw [fsBatch,if_neg (fun hh => hu.ne (hr.trans hh))]
    have he := (fsUse_cases w d i.val last).resolve_left (fun hh => hu.ne (hr.trans hh))
    rw [fsJump_hit y j r (hr.trans he)]
    exact congrArg _ hx
  · intro i hm
    unfold fsBatch
    split
    · rfl
    rename_i he
    have hh := (fsUse_cases w d i.val last).resolve_left he
    exact fsJump_miss y j (q i) (fun r hr => hm r (hr.trans hh.symm))

theorem fsBatch_double (y : Vec w) (hd : d<w) (j : ℕ) :
    fsBatch y d j false (fsJump y d j) = fsJump y d (j+1) := by
  funext i
  have hh := fsRight_fit hd i.isLt
  have hp : 0<2^d := by positivity
  have hn : fsRight d i.val ≠ 2^w := by omega
  by_cases h : i.val<fsRight d i.val
  · simp only [fsBatch,fsUse,if_pos h,Bool.false_eq_true,if_false,ite_true,fsJump]
  simp only [fsBatch,fsUse,if_neg h,Bool.false_eq_true,if_false,if_neg hn,fsJump,
    pow_succ 2 j,mul_two,Function.iterate_add_apply]

theorem fsBatch_last (y : Vec w) (hy : Valid y) (hd : d<w) :
    fsBatch y d w true (fsSlice y (d+1)) = fsSlice y d := by
  funext i
  have hh := fsRight_fit hd i.isLt
  have hp : 0<2^d := by positivity
  have hn : fsRight d i.val ≠ 2^w := by omega
  by_cases h : i.val<fsRight d i.val
  · simpa only [fsBatch,fsUse,if_pos h,ite_true,if_neg hn] using fs_left_value y hy hd i h
  simpa only [fsBatch,fsUse,if_neg h,ite_true] using fs_right_value y hy i (Nat.le_of_not_gt h)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Inverse
section

/-! # Recovering all insertion digits by full-width doubling sweeps -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

variable {y : Vec w}

def fsSplitPrice (w : ℕ) := fsJumpPrice w * w + fsJumpPrice w
def fsSplitBank (n w : ℕ) := fsJumpBank (n+fsJumpPrice w*w) w
def fsSplitRows (n w z d : ℕ) (Y : DataBank) :=
  concatAt (fsJumpPrice w*w)
    (fsChain n (fsJumpPrice w) Y (fun a => fsJumpBank a w)
      (fun _ a B => fsJumpRows a w z d false B B))
    (fsJumpRows (n+fsJumpPrice w*w) w z d true
      (fsLayer n (fsJumpPrice w) Y (fun a => fsJumpBank a w) w) Y)

theorem fsSplit_safe (hz : z+2≤n) (hy : Available n (2^w) w Y) (d : ℕ) :
    Live n (fsSplitPrice w) (fsSplitRows n w z d Y) :=
  concat_safe (fsChain_safe hy (fun a => fsBefore a (2^w) w)
    (fun _ _ _ ha _ hb => fsJump_safe (hz.trans ha) hb hb _ _))
    (fsJump_safe (hz.trans (Nat.le_add_right ..))
      (fsLayer_before hy (fun a => fsBefore a (2^w) w) w)
      (lift_bank hy (Nat.le_add_right ..)) _ _)

theorem fsSplit_before (n w : ℕ) :
    Available (n+fsSplitPrice w) (2^w) w (fsSplitBank n w) := by
  rw [fsSplitPrice,← Nat.add_assoc]
  exact fsBefore _ _ _

theorem fsSplit_action (hV : Valid y) (hd : d<w)
    (hz : FixedPair v z) (hy : WordBank v Y (fsSlice y (d+1)))
    (h : Runs n (fsSplitPrice w) (fsSplitRows n w z d Y) v) :
    WordBank v (fsSplitBank n w) (fsSlice y d) := by
  obtain ⟨ha,hb⟩ := concat_run h
  have hu := fsChain_action (fsJump y d) (by rw [fsJump_zero y hV];exact hy)
    (fun j _ a B hx hs => by rw [← fsBatch_double y hd];exact fsBatch_action hd hz hx hx hs) ha
  rw [← fsBatch_last y hV hd]
  exact fsBatch_action hd hz hu hy hb

def fsInvPrice (w : ℕ) := fsSplitPrice w * w
def fsInvRows (n w z : ℕ) (Y : DataBank) :=
  fsChain n (fsSplitPrice w) Y (fun a => fsSplitBank a w)
    (fun i a => fsSplitRows a w z (w-i-1))
def fsInvBank (n w : ℕ) (Y : DataBank) :=
  fsLayer n (fsSplitPrice w) Y (fun a => fsSplitBank a w) w

theorem fsInv_safe (hz : z+2≤n) (hy : Available n (2^w) w Y) :
    Live n (fsInvPrice w) (fsInvRows n w z Y) :=
  fsChain_safe hy (fun a => fsSplit_before a w)
    (fun _ _ _ ha _ hb => fsSplit_safe (hz.trans ha) hb _)

theorem fsInv_before (hy : Available n (2^w) w Y) :
    Available (n+fsInvPrice w) (2^w) w (fsInvBank n w Y) :=
  fsLayer_before hy (fun a => fsSplit_before a w) w

theorem fsInv_action (hV : Valid y) (hz : FixedPair v z) (hy : WordBank v Y (fsMap y))
    (h : Runs n (fsInvPrice w) (fsInvRows n w z Y) v) :
    WordBank v (fsInvBank n w Y) y := by
  have hu := fsChain_action (fun d => fsSlice y (w-d)) (by
    rw [Nat.sub_zero,fsSlice_top];exact hy)
    (fun j hj a B hx hs => by
      rw [Nat.sub_add_eq]
      have hm : w-j=(w-j-1)+1 := by omega
      have hy' : WordBank v B (fsSlice y (w-j-1+1)) := hm ▸ hx
      exact fsSplit_action hV (by omega) hz hy' hs) h
  rw [Nat.sub_self,fsSlice_zero] at hu
  exact hu

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Join TM
section

/-! # Binary random access for batched sparse queries and repeated sweeps -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

variable {H J : ℕ → ℕ → ℕ} {U : ℕ → DataBank}

theorem fsKeep_fast (hl : Fast l) (he : Fast e)
    (hH : TableBits H) (hS : BinaryBank S) (hT : BinaryBank T) :
    TableRows (fun q => fsKeepRows (l q) (e q) (H q) (S q) (T q)) := by
  intro j hj
  apply tile_fast (nprod (fast_const 4) he) hj
  intro i k hi hk
  exact move_fast (nplus hl (nprod (nprod (fast_const 4) he) hi))
    (hH hi) (hS hi) (hT hi) hk

theorem fsJoin_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (he : Fast e) (hr : Fast r)
    (hS : BinaryBank S) (hT : BinaryBank T) (hR : BinaryBank R) (hU : BinaryBank U) :
    TableRows (fun q => fsJoinRows (l q) (f q) (g q) (e q) (r q) (S q) (T q) (R q) (U q)) :=
  fun {_} hi => concat_fast (ledgerJoinSize_fast hf hg he hr)
    (ledgerJoinRows_fast hl hf hg he hr hS hT hR)
    (fsKeep_fast (nplus hl (ledgerJoinSize_fast hf hg he hr)) hr
      (ledgerJoinFlag_fast hl hf hg he hr) (ledgerJoinBank_fast hl hf hg he hr hS hT hR) hU) hi

theorem fsTag_fast (he : Fast e) (hr : Fast r) (hH : TableBits H) (hS : BinaryBank S) :
    BinaryBank (fun q => fsTag (e q) (r q) (H q) (S q)) :=
  fun {_} hi => joinAt_fast he (hS hi) (fixedWord_fast hr (hH hi))

theorem fsPrice_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => fsPrice (f q) (e q)) :=
  ledgerExactSize_fast hf hf (nplus he (nplus he (fast_const 1))) he

theorem fsRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hr : Fast r)
    (hH : TableBits H) (hJ : TableBits J)
    (hS : BinaryBank S) (hT : BinaryBank T) (hR : BinaryBank R) :
    TableRows (fun q => fsRows (l q) (f q) (e q) (r q) (H q) (J q) (S q) (T q) (R q)) :=
  fsJoin_fast hl hf hf (nplus he (nplus he (fast_const 1))) he (fsTag_fast he hr hH hS)
    hT (fsTag_fast he hr hJ hR) hR

theorem fsBank_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    BinaryBank (fun q => fsBank (l q) (f q) (e q)) :=
  ledgerExactBank_fast hl hf hf (nplus he (nplus he (fast_const 1))) he

variable {Z : ℕ → ℕ → DataBank} {P : ℕ → ℕ → ℕ → DataBank → ℕ → Step}

theorem fsLayer_fast (hl : Fast l) (hf : Fast f) (hS : BinaryBank S)
    (hZ : ∀ {a : ℕ → ℕ}, Fast a → BinaryBank (fun q => Z q (a q))) (he : Fast e) :
    BinaryBank (fun q => fsLayer (l q) (f q) (S q) (Z q) (e q)) := by
  intro i hi j hj
  simp only [fsLayer,ite_apply]
  exact A2TM.choose (p:=fun q => e q=0) (nat_eq.comp (he.pair (fast_const 0)))
    (hS hi hj) (hZ (nplus hl (nprod hf (nat_sub.comp (he.pair (fast_const 1))))) hi hj)

theorem fsChain_fast (hl : Fast l) (hf : Fast f) (hS : BinaryBank S)
    (hZ : ∀ {a : ℕ → ℕ}, Fast a → BinaryBank (fun q => Z q (a q)))
    (hP : ∀ {i a : ℕ → ℕ} {B : ℕ → DataBank}, Fast i → Fast a → BinaryBank B →
      TableRows (fun q => P q (i q) (a q) (B q))) :
    TableRows (fun q => fsChain (l q) (f q) (S q) (Z q) (P q)) := by
  intro j hj
  apply tile_fast hf hj
  intro i k hi hk
  exact hP hi (nplus hl (nprod hf hi)) (fsLayer_fast hl hf hS hZ hi) hk

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Address
section

/-! # Binary access to both children without expanding an unbounded exponent -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

variable {H J : ℕ → ℕ → ℕ} {U : ℕ → DataBank}

theorem fsBase_fast (hd : Small e) (hi : Fast f) :
    Fast (fun q => fsBase (e q) (f q)) :=
  nprod (TMDiv.nat_div.comp (hi.pair (A2TMSqrt.power hd))) (A2TMSqrt.power hd)

theorem fsLeft_fast (hd : Small e) (hi : Fast f) :
    Fast (fun q => fsLeft (e q) (f q)) := by
  have hp := nprod (A2TMSqrt.power hd) (fast_const 2)
  simp only [fsLeft,fsBase,pow_succ]
  exact nprod (TMDiv.nat_div.comp (hi.pair hp)) hp

theorem fsRight_fast (hd : Small e) (hi : Fast f) :
    Fast (fun q => fsRight (e q) (f q)) :=
  nplus (fsLeft_fast hd hi) (A2TMSqrt.power hd)

theorem fsSite_fast (hw : Small g) (hi : Fast f) :
    Fast (fun q => fsSite (g q) (f q)) :=
  A2TM.choose (p:=fun q => f q < 2^g q)
    (nat_lt.comp (hi.pair (A2TMSqrt.power hw))) hi
    (nat_sub.comp (hi.pair (A2TMSqrt.power hw)))

theorem fsUse_fast (hw : Small g) (hd : Small e) (last : Bool) :
    TableBits (fun q => fsUse (g q) (e q) last) := by
  intro i hi
  have hj := fsRight_fast hd hi
  have hm := nat_lt.comp (hi.pair hj)
  cases last
  · exact A2TM.choose (p:=fun q => i q < fsRight (e q) (i q)) hm (A2TMSqrt.power hw) hj
  · exact A2TM.choose (p:=fun q => i q < fsRight (e q) (i q)) hm hj (A2TMSqrt.power hw)

theorem fsDual_fast (hw : Small g) : Fast (fun q => fsDual (g q)) :=
  nplus (A2TMSqrt.power hw) (A2TMSqrt.power hw)

theorem fsUnitPrice_fast (hw : Small g) : Fast (fun q => fsUnitPrice (g q)) :=
  fsPrice_fast (fsDual_fast hw) hw.binary

theorem fsMergePrice_fast (hw : Small g) : Fast (fun q => fsMergePrice (g q)) :=
  nplus (fsUnitPrice_fast hw) (fsUnitPrice_fast hw)

theorem fsJumpPrice_fast (hw : Small g) : Fast (fun q => fsJumpPrice (g q)) :=
  fsPrice_fast (A2TMSqrt.power hw) hw.binary

theorem fsSplitPrice_fast (hw : Small g) : Fast (fun q => fsSplitPrice (g q)) :=
  nplus (nprod (fsJumpPrice_fast hw) hw.binary) (fsJumpPrice_fast hw)

theorem fsFwdPrice_fast (hw : Small g) : Fast (fun q => fsFwdPrice (g q)) :=
  nprod (fsMergePrice_fast hw) hw.binary

theorem fsInvPrice_fast (hw : Small g) : Fast (fun q => fsInvPrice (g q)) :=
  nprod (fsSplitPrice_fast hw) hw.binary

theorem fsIndices_fast (hr : Fast r) : BinaryBank (fun q => fsIndices (r q)) :=
  fun {_} hi => fixedWord_fast hr hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Forward TM
section

/-! # Printing the upward sweep of sparse transpositions -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

variable {H J : ℕ → ℕ → ℕ} {U : ℕ → DataBank}

theorem fsProduct_fast (hl : Fast l) (hw : Small g) (hr : Fast r) (hd : Small e)
    (hH : TableBits H) (hS : BinaryBank S) (hT : BinaryBank T) (hR : BinaryBank R) :
    TableRows (fun q => fsProductRows (l q) (g q) (r q) (e q)
      (H q) (S q) (T q) (R q)) :=
  fsRows_fast (H:=fun q => fsTagBase (g q) (e q)) (J:=fun q => fsTarget (g q) (H q)) hl (fsDual_fast hw) hw.binary hr
    (fun {i} hi => fsBase_fast (f:=fun q => fsSite (g q) (i q)) hd (fsSite_fast hw hi))
    (fun {i} hi => hH (i:=fun q => fsSite (g q) (i q)) (fsSite_fast hw hi)) hS hT hR

theorem fsMerge_fast (hl : Fast l) (hw : Small g) (hr : Fast r) (hd : Small e)
    (hS : BinaryBank S) (hT : BinaryBank T) :
    TableRows (fun q => fsMergeRows (l q) (g q) (r q) (e q) (S q) (T q)) :=
  fun {_} hi => concat_fast (fsUnitPrice_fast hw)
    (fsProduct_fast hl hw hr hd (fun {_} hj => fsLeft_fast hd hj) hS hT hS)
    (fsProduct_fast (nplus hl (fsUnitPrice_fast hw)) hw hr hd
      (fun {_} hj => fsRight_fast hd hj) hS hT (fsBank_fast hl (fsDual_fast hw) hw.binary)) hi

theorem fsMergeBank_fast (hl : Fast l) (hw : Small g) :
    BinaryBank (fun q => fsMergeBank (l q) (g q)) :=
  fsBank_fast (nplus hl (fsUnitPrice_fast hw)) (fsDual_fast hw) hw.binary

theorem fsStart_fast (hw : Small g) (hr : Fast r) (hT : BinaryBank T) :
    BinaryBank (fun q => fsStart (r q) (g q) (T q)) :=
  mixBanks_fast (A2TMSqrt.power hw) hT (fsIndices_fast hr)

theorem fsFwd_fast (hl : Fast l) (hw : Small g) (hr : Fast r) (hT : BinaryBank T) :
    TableRows (fun q => fsFwd (l q) (g q) (r q) (T q)) := by
  apply fsChain_fast hl (fsMergePrice_fast hw) (fsStart_fast hw hr hT)
    (fun {_} ha => fsMergeBank_fast ha hw)
  intro i a B hi ha hb
  have hd := small_of_cap (min_binary hi hw.binary) hw (fun _ => min_le_right ..)
  intro j hj
  exact fsMerge_fast ha hw hr hd
    (mixBanks_fast (A2TMSqrt.power hw) (fsIndices_fast hr) hT) hb hj

theorem fsFwdBank_fast (hl : Fast l) (hw : Small g) (hr : Fast r) (hT : BinaryBank T) :
    BinaryBank (fun q => fsFwdBank (l q) (g q) (r q) (T q)) :=
  fsLayer_fast hl (fsMergePrice_fast hw) (fsStart_fast hw hr hT)
    (fun {_} ha => fsMergeBank_fast ha hw) hw.binary

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Inverse TM
section

/-! # Printing all shortcutting passes of the inverse sweep -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

variable {H J : ℕ → ℕ → ℕ} {U : ℕ → DataBank}

theorem fsJumpRows_fast (hl : Fast l) (hw : Small g) (hr : Fast r) (hd : Small e)
    (last : Bool) (hS : BinaryBank S) (hT : BinaryBank T) :
    TableRows (fun q => fsJumpRows (l q) (g q) (r q) (e q) last (S q) (T q)) :=
  fsRows_fast hl (A2TMSqrt.power hw) hw.binary hr (fun {_} hi => fsBase_fast hd hi)
    (fsUse_fast hw hd last) (fsIndices_fast hr) hS hT

theorem fsJumpBank_fast (hl : Fast l) (hw : Small g) :
    BinaryBank (fun q => fsJumpBank (l q) (g q)) :=
  fsBank_fast hl (A2TMSqrt.power hw) hw.binary

theorem fsSplitBank_fast (hl : Fast l) (hw : Small g) :
    BinaryBank (fun q => fsSplitBank (l q) (g q)) :=
  fsJumpBank_fast (nplus hl (nprod (fsJumpPrice_fast hw) hw.binary)) hw

theorem fsLastBank_fast (hl : Fast l) (hw : Small g) (hT : BinaryBank T) :
    BinaryBank (fun q => fsLayer (l q) (fsJumpPrice (g q)) (T q)
      (fun a => fsJumpBank a (g q)) (g q)) :=
  fsLayer_fast (Z:=fun q a => fsJumpBank a (g q)) hl (fsJumpPrice_fast hw) hT
    (fun {_} ha => fsJumpBank_fast ha hw) hw.binary

theorem fsSplitRows_fast (hl : Fast l) (hw : Small g) (hr : Fast r) (hd : Small e)
    (hT : BinaryBank T) :
    TableRows (fun q => fsSplitRows (l q) (g q) (r q) (e q) (T q)) := by
  intro i hi
  apply concat_fast (nprod (fsJumpPrice_fast hw) hw.binary) _ _ hi
  · apply fsChain_fast (Z:=fun q a => fsJumpBank a (g q)) hl (fsJumpPrice_fast hw) hT (fun {_} ha => fsJumpBank_fast ha hw)
    intro _ a B _ ha hb j hj
    exact fsJumpRows_fast ha hw hr hd false hb hb hj
  · intro j hj
    exact fsJumpRows_fast (nplus hl (nprod (fsJumpPrice_fast hw) hw.binary))
      hw hr hd true (fsLastBank_fast hl hw hT) hT hj

theorem fsInv_fast (hl : Fast l) (hw : Small g) (hr : Fast r) (hT : BinaryBank T) :
    TableRows (fun q => fsInvRows (l q) (g q) (r q) (T q)) := by
  apply fsChain_fast (Z:=fun q a => fsSplitBank a (g q)) hl (fsSplitPrice_fast hw) hT (fun {_} ha => fsSplitBank_fast ha hw)
  intro i a B hi ha hb j hj
  have hd := small_of_cap (nat_sub.comp ((nat_sub.comp (hw.binary.pair hi)).pair
    (fast_const 1))) hw (fun q => (Nat.sub_le _ _).trans (Nat.sub_le _ _))
  exact fsSplitRows_fast ha hw hr hd hb hj

theorem fsInvBank_fast (hl : Fast l) (hw : Small g) (hT : BinaryBank T) :
    BinaryBank (fun q => fsInvBank (l q) (g q) (T q)) :=
  fsLayer_fast (Z:=fun q a => fsSplitBank a (g q)) hl (fsSplitPrice_fast hw) hT
    (fun {_} ha => fsSplitBank_fast ha hw) hw.binary

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Mirror
section

/-! # Turning reflected Fisher choices into dynamic distances and back -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

variable {y : Vec w}

def fsFlipFee (w : ℕ) := diffFee w * 2^w
def fsFlip (n z w : ℕ) (Y : DataBank) :=
  tile (diffFee w) (fun i => diffRows (n+diffFee w*i) z w (fixedWord z i) (Y i))
def fsFlipped (n w i : ℕ) := diffWord (n+diffFee w*i) w

theorem fsFlip_safe (hz : z+2≤n) (hy : Available n (2^w) w Y) :
    Live n (fsFlipFee w) (fsFlip n z w Y) := by
  apply tile_safe
  intro i hi
  exact diff_safe (hz.trans (Nat.le_add_right ..))
    ((fixedWord_safe _ _ _).weaken (hz.trans (Nat.le_add_right ..)))
    ((hy i hi).weaken (Nat.le_add_right ..))

theorem fsFlip_before (n w : ℕ) : Available (n+fsFlipFee w) (2^w) w (fsFlipped n w) := by
  intro i hi
  apply (diff_before (n+diffFee w*i) w).weaken
  rw [Nat.add_assoc,← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

theorem fsFlip_action (hV : Valid y) (hz : FixedPair v z) (hy : WordBank v Y y)
    (h : Runs n (fsFlipFee w) (fsFlip n z w Y) v) :
    WordBank v (fsFlipped n w) (Fisher.reflect y) := by
  intro i
  have hs := stores_nat.mp (diff_run (x:=BitVec.ofFin i) (y:=BitVec.ofFin (y i))
    hz (fixedWord_run hz i.val w) (hy i) (tile_run h i.val i.isLt))
  have hl : BitVec.ofFin (y i) ≤ BitVec.ofFin i := hV i
  rw [BitVec.toNat_sub_of_le hl] at hs
  exact hs

theorem fsFlipFee_fast (hw : Small g) : Fast (fun q => fsFlipFee (g q)) :=
  nprod (diffFee_fast hw.binary) (A2TMSqrt.power hw)

theorem fsFlip_fast (hl : Fast l) (hr : Fast r) (hw : Small g) (hT : BinaryBank T) :
    TableRows (fun q => fsFlip (l q) (r q) (g q) (T q)) := by
  intro j hj
  apply tile_fast (diffFee_fast hw.binary) hj
  intro i k hi hk
  exact diffRows_fast (nplus hl (nprod (diffFee_fast hw.binary) hi)) hr hw.binary
    (fixedWord_fast hr hi) (hT hi) hk

theorem fsFlipped_fast (hl : Fast l) (hw : Small g) :
    BinaryBank (fun q => fsFlipped (l q) (g q)) :=
  fun {_} hi => diffWord_fast (nplus hl (nprod (diffFee_fast hw.binary) hi)) hw.binary

theorem fsVector_read (h : AtBits v z (cosetVector y)) :
    WordBank v (wordAt z w) y := by
  intro i
  have hp := packed_at (P:=Packed.mk (fun i => BitVec.ofFin (y i))) h i
  exact stores_nat.mp ((stores_code (x:=BitVec.ofFin (y i))).mpr hp)

theorem fsVector_write (h : WordBank v X y) :
    Reads v (interleave w X) (cosetVector y) :=
  reads_packed (x:=Packed.mk (fun i => BitVec.ofFin (y i))) (Z:=X)
    (fun i => (stores_code (x:=BitVec.ofFin (y i))).mp (stores_nat.mpr (h i)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse To
section

/-! # Explicit binary-addressed map from a pair of reflected vectors to the output list -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

variable {y : Vec w}

def fsSize (w : ℕ) := 2^w*w
def fsPair (w : ℕ) := fsSize w + fsSize w
def fsPrefix (w : ℕ) := 2 + fsFlipFee w
def fsOff (w : ℕ) := fsPair w + fsPrefix w
def fsHeader (w : ℕ) :=
  concatAt 2 firstPair (fsFlip (fsPair w+2) (fsPair w) w (wordAt 0 w))
def fsFirstOut (w : ℕ) := fsFlipped (fsPair w+2) w

theorem fsPair_pos (hw : 0<w) : 0<fsPair w := by unfold fsPair fsSize; positivity

theorem fsHeader_safe (w : ℕ) : Live (fsPair w) (fsPrefix w) (fsHeader w) := by
  apply concat_safe (firstPair_safe _)
  apply fsFlip_safe le_rfl
  exact lift_bank (wordAt_before 0 (2^w) w) (by unfold fsPair fsSize;omega)

theorem fsFirst_before (w : ℕ) :
    Available (fsOff w) (2^w) w (fsFirstOut w) := by
  rw [fsOff,fsPrefix,← Nat.add_assoc]
  exact fsFlip_before _ _

theorem fsSecond_before (w : ℕ) :
    Available (fsOff w) (2^w) w (wordAt (fsSize w) w) :=
  lift_bank (wordAt_before _ _ _) (Nat.le_add_right _ _)

theorem fsFixed_before (w : ℕ) : fsPair w+2 ≤ fsOff w :=
  Nat.add_le_add_left (Nat.le_add_right _ _) _

theorem fsHeader_read (hV : Valid y) (hy : AtBits v 0 (cosetVector y))
    (h : Runs (fsPair w) (fsPrefix w) (fsHeader w) v) :
    FixedPair v (fsPair w) ∧ WordBank v (fsFirstOut w) (Fisher.reflect y) := by
  obtain ⟨ha,hb⟩ := concat_run h
  have hz := firstPair_run ha
  exact ⟨hz,fsFlip_action hV hz (fsVector_read hy) hb⟩

def fsToPrice (w : ℕ) := fsPrefix w + (fsFlipFee w + fsFwdPrice w)

def fsTo (hw : 0<w) : BinaryMap (fsPair w) (fsPair w) where
  count := fsToPrice w
  rows := concatAt (fsPrefix w) (fsHeader w)
    (concatAt (fsFlipFee w) (fsFlip (fsOff w) (fsPair w) w (wordAt (fsSize w) w))
      (fsFwd (fsOff w+fsFlipFee w) w (fsPair w) (fsFlipped (fsOff w) w)))
  out := joinAt (fsSize w) (interleave w (fsFirstOut w))
    (interleave w (fsFwdBank (fsOff w+fsFlipFee w) w (fsPair w) (fsFlipped (fsOff w) w)))
  pos := fsPair_pos hw
  safe := concat_safe (fsHeader_safe w)
    (concat_safe (fsFlip_safe (fsFixed_before w) (fsSecond_before w))
      (fsFwd_safe ((fsFixed_before w).trans (Nat.le_add_right ..)) (fsFlip_before _ _)))
  ready := by
    rw [fsToPrice,← Nat.add_assoc,← Nat.add_assoc]
    exact join_safe (interleave_safe (lift_bank (fsFirst_before w)
      ((Nat.le_add_right ..).trans (Nat.le_add_right ..))))
      (interleave_safe (fsFwd_before ((fsFixed_before w).trans (Nat.le_add_right ..))
        (fsFlip_before _ _)))

theorem fsTo_action {s : Vec w} (hw : 0<w) (hs : Valid s) (hy : Valid y) :
    ComputesBits (fsTo hw)
      (NandCompiler.join (cosetVector (Fisher.reflect s)) (cosetVector y))
      (NandCompiler.join (cosetVector s) (cosetVector (fsMap (Fisher.reflect y)))) := by
  intro v hv hr
  obtain ⟨ha,hb⟩ := at_join.mp hv
  rw [Nat.zero_add] at hb
  obtain ⟨hm,ht⟩ := concat_run hr
  obtain ⟨hz,hF⟩ := fsHeader_read (Fisher.reflected_valid s) ha hm
  rw [Fisher.reflect_inverse s hs] at hF
  obtain ⟨h₁,h₂⟩ := concat_run ht
  have hh := fsFlip_action hy hz (fsVector_read hb) h₁
  have hu := fsFwd_action hz hh h₂
  exact (fsVector_write hF).joined (fsVector_write hu)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse From
section

/-! # Reverse binary map and exact recovery of the variable distances -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

variable {y : Vec w}

def fsFromPrice (w : ℕ) := fsPrefix w + (fsInvPrice w + fsFlipFee w)

def fsFrom (hw : 0<w) : BinaryMap (fsPair w) (fsPair w) where
  count := fsFromPrice w
  rows := concatAt (fsPrefix w) (fsHeader w)
    (concatAt (fsInvPrice w) (fsInvRows (fsOff w) w (fsPair w) (wordAt (fsSize w) w))
      (fsFlip (fsOff w+fsInvPrice w) (fsPair w) w (fsInvBank (fsOff w) w (wordAt (fsSize w) w))))
  out := joinAt (fsSize w) (interleave w (fsFirstOut w))
    (interleave w (fsFlipped (fsOff w+fsInvPrice w) w))
  pos := fsPair_pos hw
  safe := concat_safe (fsHeader_safe w)
    (concat_safe (fsInv_safe (fsFixed_before w) (fsSecond_before w))
      (fsFlip_safe ((fsFixed_before w).trans (Nat.le_add_right ..))
        (fsInv_before (fsSecond_before w))))
  ready := by
    rw [fsFromPrice,← Nat.add_assoc,← Nat.add_assoc]
    exact join_safe (interleave_safe (lift_bank (fsFirst_before w)
      ((Nat.le_add_right ..).trans (Nat.le_add_right ..))))
      (interleave_safe (fsFlip_before _ _))

theorem fsFrom_action {s : Vec w} (hw : 0<w) (hs : Valid s) (hy : Valid y) :
    ComputesBits (fsFrom hw)
      (NandCompiler.join (cosetVector s) (cosetVector (fsMap (Fisher.reflect y))))
      (NandCompiler.join (cosetVector (Fisher.reflect s)) (cosetVector y)) := by
  intro v hv hr
  obtain ⟨ha,hb⟩ := at_join.mp hv
  rw [Nat.zero_add] at hb
  obtain ⟨hm,ht⟩ := concat_run hr
  obtain ⟨hz,hF⟩ := fsHeader_read hs ha hm
  obtain ⟨h₁,h₂⟩ := concat_run ht
  have hh := fsInv_action (Fisher.reflected_valid y) hz (fsVector_read hb) h₁
  have hu := fsFlip_action (Fisher.reflected_valid y) hz hh h₂
  rw [Fisher.reflect_inverse y hy] at hu
  exact (fsVector_write hF).joined (fsVector_write hu)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Circuit
section

/-! # The two-way Fisher–Yates insertion-code circuit with explicit wire order -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

open NandCompiler (join)

def fisherSparseWidth (w : ℕ) := fsPair w + fsPair w + fsToPrice w + fsFromPrice w + 3

def fisherSparse (w : ℕ) : Circuit (fisherSparseWidth w) :=
  if hw : 0<w then codec (fsTo hw) (fsFrom hw) else []

theorem fisherSparse_fit (w : ℕ) :
    2^w*w + 2^w*w ≤ fisherSparseWidth w := by
  unfold fisherSparseWidth fsPair fsSize
  omega

theorem fisherSparse_eq (hw : 0<w) :
    fisherSparse w = codec (fsTo hw) (fsFrom hw) := by
  exact @dif_pos (0 < w) inferInstance hw (Circuit (fisherSparseWidth w))
    (fun h => codec (fsTo h) (fsFrom h)) (fun _ => [])

theorem fisherSparse_pair (hw : 0<w) {s y : Vec w} (hs : Valid s) (hy : Valid y) :
    run (fisherSparse w) (basisPad (fisherSparseWidth w)
      (join (cosetVector (Fisher.reflect s)) (cosetVector y))) =
    basisPad (fisherSparseWidth w)
      (join (cosetVector s) (cosetVector (fsMap (Fisher.reflect y)))) := by
  rw [fisherSparse_eq hw,basisPad_eq (fisherSparse_fit w),basisPad_eq (fisherSparse_fit w)]
  exact codec_run (fsTo_action hw hs hy) (fsFrom_action hw hs hy)

theorem fisherSparse_run (hw : 0<w) (s : Fisher.Labels w) (y : Fisher.Distances s.val) :
    run (fisherSparse w) (basisPad (fisherSparseWidth w)
      (join (cosetVector (Fisher.reflect s.val)) (cosetVector (fun i => (y i).val)))) =
    basisPad (fisherSparseWidth w) (join (cosetVector s.val)
      (cosetVector (fun i => (Fisher.permute s.val s.property y).val i))) :=
  fisherSparse_pair hw s.property.1 (y:=fun i => (y i).val)
    (fun i => (y i).property.trans (Fisher.gap_le _ _))

theorem fisherSparse_reverse (hw : 0<w) (s : Fisher.Labels w) (y : Fisher.Distances s.val) :
    run (dagger (fisherSparse w)) (basisPad (fisherSparseWidth w)
      (join (cosetVector s.val) (cosetVector (fun i => (Fisher.permute s.val s.property y).val i)))) =
    basisPad (fisherSparseWidth w)
      (join (cosetVector (Fisher.reflect s.val)) (cosetVector (fun i => (y i).val))) :=
  undo_action (fisherSparse_run hw s y)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Print
section

/-! # Polynomial-time binary output of Fisher–Yates codecs -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

theorem fsSize_fast (hw : Small g) : Fast (fun q => fsSize (g q)) :=
  nprod (A2TMSqrt.power hw) hw.binary

theorem fsPair_fast (hw : Small g) : Fast (fun q => fsPair (g q)) :=
  nplus (fsSize_fast hw) (fsSize_fast hw)

theorem fsPrefix_fast (hw : Small g) : Fast (fun q => fsPrefix (g q)) :=
  nplus (fast_const 2) (fsFlipFee_fast hw)

theorem fsOff_fast (hw : Small g) : Fast (fun q => fsOff (g q)) :=
  nplus (fsPair_fast hw) (fsPrefix_fast hw)

theorem fsHeader_fast (hw : Small g) :
    TableRows (fun q => fsHeader (g q)) :=
  fun {_} hi => concat_fast (fast_const 2) firstPair_fast
    (fsFlip_fast (nplus (fsPair_fast hw) (fast_const 2)) (fsPair_fast hw) hw
      (wordAt_fast (fast_const 0) hw.binary)) hi

theorem fsFirstOut_fast (hw : Small g) :
    BinaryBank (fun q => fsFirstOut (g q)) :=
  fsFlipped_fast (nplus (fsPair_fast hw) (fast_const 2)) hw

theorem fsToPrice_fast (hw : Small g) : Fast (fun q => fsToPrice (g q)) :=
  nplus (fsPrefix_fast hw) (nplus (fsFlipFee_fast hw) (fsFwdPrice_fast hw))

theorem fsFromPrice_fast (hw : Small g) : Fast (fun q => fsFromPrice (g q)) :=
  nplus (fsPrefix_fast hw) (nplus (fsInvPrice_fast hw) (fsFlipFee_fast hw))

theorem fsTo_print (hw : Small g) (hg : ∀ q, 0<g q) :
    BinaryPrinted (fun q => fsTo (hg q)) := by
  have ht := hw.comp TMPair.unpair.fst
  have hl := fsOff_fast ht
  have hr := fsPair_fast ht
  have hc := fsFlipFee_fast ht
  have ha : BinaryBank (fun q => wordAt (fsSize (g (Nat.unpair q).1)) (g (Nat.unpair q).1)) :=
    wordAt_fast (fsSize_fast ht) ht.binary
  refine ⟨fsToPrice_fast hw,?_,?_⟩
  · intro i hi
    apply concat_fast (fsPrefix_fast ht) (fsHeader_fast ht) _ hi
    intro j hj
    exact concat_fast hc (fsFlip_fast hl hr ht ha)
      (fsFwd_fast (nplus hl hc) ht hr (fsFlipped_fast hl ht)) hj
  · intro i hi
    exact joinAt_fast (fsSize_fast ht)
      (interleave_fast ht.binary (fsFirstOut_fast ht))
      (interleave_fast ht.binary (fsFwdBank_fast (nplus hl hc) ht hr
        (fsFlipped_fast hl ht))) hi

theorem fsFrom_print (hw : Small g) (hg : ∀ q, 0<g q) :
    BinaryPrinted (fun q => fsFrom (hg q)) := by
  have ht := hw.comp TMPair.unpair.fst
  have hl := fsOff_fast ht
  have hr := fsPair_fast ht
  have hc := fsInvPrice_fast ht
  have ha : BinaryBank (fun q => wordAt (fsSize (g (Nat.unpair q).1)) (g (Nat.unpair q).1)) :=
    wordAt_fast (fsSize_fast ht) ht.binary
  refine ⟨fsFromPrice_fast hw,?_,?_⟩
  · intro i hi
    apply concat_fast (fsPrefix_fast ht) (fsHeader_fast ht) _ hi
    intro j hj
    exact concat_fast hc (fsInv_fast hl ht hr ha)
      (fsFlip_fast (nplus hl hc) hr ht (fsInvBank_fast hl ht ha)) hj
  · intro i hi
    exact joinAt_fast (fsSize_fast ht)
      (interleave_fast ht.binary (fsFirstOut_fast ht))
      (interleave_fast ht.binary (fsFlipped_fast (nplus hl hc) ht)) hi

theorem fisherSparseWidth_fast (hw : Small g) :
    Fast (fun q => fisherSparseWidth (g q)) :=
  nplus (nplus (nplus (nplus (fsPair_fast hw) (fsPair_fast hw))
    (fsToPrice_fast hw)) (fsFromPrice_fast hw)) (fast_const 3)

theorem fisherSparse_print (hw : Small g) (hg : ∀ q, 0<g q) :
    Uniform parameters (fun q => fisherSparseWidth (g q)) (fun q => fisherSparse (g q)) := by
  have he : (fun q => fisherSparse (g q)) =
      (fun q => codec (fsTo (hg q)) (fsFrom (hg q))) :=
    funext fun q => fisherSparse_eq (hg q)
  rw [he]
  exact codec_print (fsPair_fast hw) (fsPair_fast hw) (fsTo_print hw hg) (fsFrom_print hw hg)

theorem fisherSparse_reverse_print (hw : Small g) (hg : ∀ q, 0<g q) :
    Uniform parameters (fun q => fisherSparseWidth (g q)) (fun q => dagger (fisherSparse (g q))) :=
  TMAdjoint.uniform_dagger (fisherSparse_print hw hg)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse
section

/-! # Fisher–Yates permutation recovery in O(2^w (w+1)^5) space and gates -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallValid (bits)
open RoutingRecord (Word)
open Fisher (Vec Valid block addr images)
open LabelConversion (Updates Queries Packed)
open BitCircuit (width code)
open NandCompiler (ket)
open scoped Classical
variable {n m N k t u w z i j d a b : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S T R : ℕ → DataBank}

theorem fsPrice_le (hm : 0<m) (hm' : m≤fsDual w) :
    fsPrice m w ≤ 23400*2^w*(w+1)^3 := by
  unfold fsDual at hm'
  have hp : 0 < 2^w := by positivity
  have hc : bits (m+m+1) ≤ w+3 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    norm_num
    omega
  apply (ledgerExact_bound (m:=m) (k:=m) (by omega) (w+(w+1)) w).trans
  unfold joinMass
  calc
    _ ≤ 130*((4*2^w)*(5*(w+1))*(3*(w+1))^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul (by omega) (by omega)) (Nat.pow_le_pow_left (by omega) _))
    _ = _ := by ring

theorem fsInvPrice_le (w : ℕ) :
    fsInvPrice w ≤ 23400*2^w*(w+1)^5 := by
  have h : fsJumpPrice w ≤ 23400*2^w*(w+1)^3 :=
    fsPrice_le (by positivity) (Nat.le_add_right ..)
  rw [fsInvPrice,fsSplitPrice,← Nat.mul_succ]
  calc
    _ ≤ (23400*2^w*(w+1)^3)*(w+1)*(w+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ h) (Nat.le_succ _)
    _ = _ := by ring

theorem fsFwdPrice_le (w : ℕ) :
    fsFwdPrice w ≤ 46800*2^w*(w+1)^5 := by
  have h : fsUnitPrice w ≤ 23400*2^w*(w+1)^3 :=
    fsPrice_le (by unfold fsDual; positivity) le_rfl
  rw [fsFwdPrice,fsMergePrice]
  calc
    _ ≤ (23400*2^w*(w+1)^3+23400*2^w*(w+1)^3)*(w+1)^2 :=
      Nat.mul_le_mul (Nat.add_le_add h h) (by rw [sq]; nlinarith)
    _ = _ := by ring

theorem fsShort_le (w : ℕ) :
    fsFlipFee w ≤ 21*2^w*(w+1)^5 ∧ fsPair w ≤ 2*2^w*(w+1)^5 := by
  have h : w+1 ≤ (w+1)^5 := Nat.le_self_pow (by decide) _
  constructor
  · unfold fsFlipFee diffFee sumFee
    rw [Nat.mul_comm]
    calc
      _ ≤ 2^w*(21*(w+1)^5) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  · unfold fsPair fsSize
    calc
      _ ≤ 2^w*(w+1)^5+2^w*(w+1)^5 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring

theorem fisherSparse_bound (hw : 0<w) :
    (fisherSparse w).length ≤ 1000000*2^w*(w+1)^5 ∧
    fisherSparseWidth w ≤ 1000000*2^w*(w+1)^5 := by
  have he := codec_fee (fsTo hw) (fsFrom hw)
  change (codec (fsTo hw) (fsFrom hw)).length ≤
    12*(fsToPrice w+fsFromPrice w)+fsPair w+2*fsPair w at he
  have h₁ := fsInvPrice_le w
  have h₂ := fsFwdPrice_le w
  obtain ⟨h₃,h₄⟩ := fsShort_le w
  have hp : 0<2^w*(w+1)^5 := by positivity
  rw [fisherSparse_eq hw]
  unfold fisherSparseWidth
  unfold fsToPrice fsFromPrice fsPrefix at he ⊢
  simp only [Nat.mul_assoc] at h₁ h₂ h₃ h₄ ⊢
  constructor
  · exact he.trans (by omega)
  · omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Block Flow
section

/-! # Linear, norm-preserving transition relations for arbitrary coherent inputs -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

structure BlockFlow (n : ℕ) where
  step : Space n → Space n → Prop
  zero : step 0 0
  add : ∀ {x x' y y'}, step x y → step x' y' → step (x+x') (y+y')
  scale : ∀ α : ℂ, ∀ {x y}, step x y → step (α • x) (α • y)
  norm : ∀ {x y}, step x y → ‖y‖ = ‖x‖

namespace BlockFlow
variable {R T : BlockFlow n} {F G : Circuit n} {x y : Space n}

def Implements (R : BlockFlow n) (F : Circuit n) (δ : ℝ) : Prop :=
  ∀ x y, R.step x y → ‖run F x-y‖ ≤ δ*‖x‖

theorem sum {α : Type} [Fintype α] {x y : α → Space n}
    (h : ∀ i, R.step (x i) (y i)) : R.step (∑ i,x i) (∑ i,y i) := by
  suffices ∀ s : Finset α, R.step (∑ i ∈ s,x i) (∑ i ∈ s,y i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using R.zero
  | @insert i s hni ih =>
    rw [Finset.sum_insert hni,Finset.sum_insert hni]
    exact R.add (h i) ih

theorem weighted {α : Type} [Fintype α] {x y : α → Space n}
    (f : α → ℂ) (h : ∀ i, R.step (x i) (y i)) :
    R.step (∑ i,f i • x i) (∑ i,f i • y i) :=
  sum (fun i => R.scale _ (h i))

def joinStep (R T : BlockFlow n) : BlockFlow n where
  step x y := ∃ z, R.step x z ∧ T.step z y
  zero := ⟨0,R.zero,T.zero⟩
  add := by
    rintro _ _ _ _ ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
    exact ⟨a+b,R.add ha hb,T.add ha' hb'⟩
  scale := by
    rintro α _ _ ⟨a,ha,ha'⟩
    exact ⟨α • a,R.scale _ ha,T.scale _ ha'⟩
  norm := by
    rintro _ _ ⟨_,ha,hb⟩
    exact (T.norm hb).trans (R.norm ha)

theorem Implements.append (hr : R.Implements F δ) (ht : T.Implements G ε) :
    (R.joinStep T).Implements (F++G) (δ+ε) := by
  rintro x y ⟨z,hz,hy⟩
  rw [run_append]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (run G z) _).trans
  rw [← map_sub,LinearIsometryEquiv.norm_map,add_mul]
  exact add_le_add (hr _ _ hz) ((ht _ _ hy).trans_eq (by rw [R.norm hz]))

def strict (F : Circuit n) : BlockFlow n where
  step x y := run F x=y
  zero := map_zero _
  add := fun h g => by rw [map_add,h,g]
  scale := fun α _ _ h => by rw [map_smul,h]
  norm := fun h => by rw [← h,LinearIsometryEquiv.norm_map]

theorem strict_ok (F : Circuit n) : (strict F).Implements F 0 := by
  intro x y h
  change run F x=y at h
  rw [h,sub_self,norm_zero,zero_mul]

theorem Implements.mono (hr : R.Implements F δ) (he : δ≤ε) : R.Implements F ε :=
  fun x y h => (hr x y h).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

def lift (R : BlockFlow n) (h : n≤N) : BlockFlow N where
  step x y := ∃ a b, R.step a b ∧ x=ReachPad h a ∧ y=ReachPad h b
  zero := ⟨0,0,R.zero,(map_zero _).symm,(map_zero _).symm⟩
  add := by
    rintro _ _ _ _ ⟨a,b,ha,rfl,rfl⟩ ⟨c,d,hc,rfl,rfl⟩
    exact ⟨a+c,b+d,R.add ha hc,(map_add _ _ _).symm,(map_add _ _ _).symm⟩
  scale := by
    rintro α _ _ ⟨a,b,ha,rfl,rfl⟩
    exact ⟨α • a,α • b,R.scale _ ha,(map_smul _ _ _).symm,(map_smul _ _ _).symm⟩
  norm := by
    rintro _ _ ⟨a,b,ha,rfl,rfl⟩
    rw [LinearIsometry.norm_map,LinearIsometry.norm_map,R.norm ha]

theorem lift_step (h : n≤N) (hr : R.step x y) :
    (R.lift h).step (ReachPad h x) (ReachPad h y) := ⟨x,y,hr,rfl,rfl⟩

theorem Implements.lift (hr : R.Implements F δ) (h : n≤N) :
    (R.lift h).Implements (widen h F) δ := by
  rintro _ _ ⟨a,b,ha,rfl,rfl⟩
  rw [widen_run,← map_sub,LinearIsometry.norm_map,LinearIsometry.norm_map]
  exact hr _ _ ha

end BlockFlow

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Block Lanes
section

/-! # Isometric lifting through idle wires, including arbitrary entanglement with those wires -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

namespace BlockFlow
variable {R T : BlockFlow n} {F G : Circuit n} {x y : Space n}

def lane (R : BlockFlow n) (e : Model.Layout N n a) : BlockFlow N where
  step x y := ∀ u, R.step (split e x u) (split e y u)
  zero := fun _ => by simp only [map_zero,PiLp.zero_apply,R.zero]
  add := fun hx hy i => by
    rw [map_add,map_add,PiLp.add_apply,PiLp.add_apply]
    exact R.add (hx i) (hy i)
  scale := fun α _ _ hx i => by
    rw [map_smul,map_smul,PiLp.smul_apply,PiLp.smul_apply]
    exact R.scale α (hx i)
  norm := by
    intro x y h
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← (split e).norm_map y,← (split e).norm_map x,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl (fun i _ => congrArg (fun t : ℝ => t^2) (R.norm (h i)))

theorem lane_step (e : Model.Layout N n a) (u : Bits a) (h : R.step x y) :
    (R.lane e).step (slot e u x) (slot e u y) := by
  intro i
  rw [slot_block,slot_block]
  split
  · exact h
  exact R.zero

theorem Implements.lane (hr : R.Implements F δ) (hd : 0≤δ) (e : Model.Layout N n a) :
    (R.lane e).Implements (place e F) δ := by
  intro x y h
  apply le_of_sq_le_sq _ (by positivity)
  rw [← (split e).norm_map,← (split e).norm_map x,map_sub,PiLp.norm_sq_eq_of_L2,
    mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [PiLp.sub_apply,place_run,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hr _ _ (h i)) _

def beside (R : BlockFlow n) (m : ℕ) := R.lane (turn (flat m n))

theorem beside_step (u : Bits m) (h : R.step x y) :
    (R.beside m).step (slot (turn (flat m n)) u x) (slot (turn (flat m n)) u y) :=
  lane_step _ u h

theorem Implements.beside (hr : R.Implements F δ) (hd : 0≤δ) (m : ℕ) :
    (R.beside m).Implements (carry m F) δ := hr.lane hd _

theorem lift_basis {u : Bits k} {v : Bits t} (h : n≤N) (hu : k≤n) (hv : t≤n)
    (hr : R.step (basisPad n u) (basisPad n v)) :
    (R.lift h).step (basisPad N u) (basisPad N v) := by
  rw [basisPad_eq hu,basisPad_eq hv] at hr
  rw [basisPad_eq (hu.trans h),basisPad_eq (hv.trans h),← ReachPad_comp hu h,← ReachPad_comp hv h]
  exact lift_step h hr

theorem beside_basis {u : Bits k} {v : Bits t} (w : Bits m)
    (hr : R.step (basisPad n u) (basisPad n v)) :
    (R.beside m).step (basisPad (m+n) (join w u)) (basisPad (m+n) (join w v)) := by
  have he {k : ℕ} (u : Bits k) : slot (turn (flat m n)) w (basisPad n u) =
      basisPad (m+n) (join w u) := by
    rw [basisPad,draw_slot,basisPad]
    have hh := Reach.zeroFill_front n w u
    rw [pack_turn,pack_turn] at hh
    exact congrArg ket hh.symm
  rw [← he,← he]
  exact beside_step w hr

end BlockFlow

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Column Oper
section

/-! # Column synthesis and energy of a real orthogonal block on complex amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

def columnSum (X : α → Space n) (f : α → ℂ) := ∑ i, f i • X i
def realColumn (A : Matrix β α ℝ) (Y : β → Space n) (j : α) :=
  ∑ i, (A i j:ℂ) • Y i

theorem columnSum_add (x : α → Space n) (f g : α → ℂ) :
    columnSum x (f+g) = columnSum x f + columnSum x g := by
  simp only [columnSum,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem columnSum_scale (x : α → Space n) (c : ℂ) (f : α → ℂ) :
    columnSum x (c • f) = c • columnSum x f := by
  simp only [columnSum,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

theorem columnSum_unit (x : α → Space n) (i : α) :
    columnSum x (fun j => if j=i then (1:ℂ) else 0) = x i := by
  simp [columnSum,ite_smul]

theorem columnSum_zero (x : α → Space n) : columnSum x 0 = 0 := by simp [columnSum]

omit [Fintype α] in
theorem realColumn_mul (A : Matrix β α ℝ) (B : Matrix γ β ℝ) (Y : γ → Space n) (j : α) :
    realColumn A (realColumn B Y) j = realColumn (B*A) Y j := by
  simp only [realColumn,Finset.smul_sum,smul_smul,Matrix.mul_apply,Complex.ofReal_sum,
    Complex.ofReal_mul,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]

theorem columnSum_orthogonal (A : Matrix β α ℝ) (ho : A.transpose * A = 1)
    (Y : β → Bits n) (hy : Function.Injective Y) (f : α → ℂ) :
    ‖columnSum (realColumn A (fun i => ket (Y i))) f‖ =
      ‖(WithLp.toLp 2 f : EuclideanSpace ℂ α)‖ := by
  let V := realColumn A (fun i => ket (Y i))
  have hd (i j : β) : ⟪ket (Y i),ket (Y j)⟫_ℂ = if i=j then 1 else 0 := by
    simp [ket,EuclideanSpace.inner_single_left,hy.eq_iff]
  have hv (i j : α) : ⟪V i,V j⟫_ℂ = if i=j then ((1:ℝ):ℂ)^2 else 0 := by
    have he := congrArg (fun M : Matrix α α ℝ => M i j) ho
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] at he
    simp only [V,realColumn,sum_inner,inner_smul_left,inner_sum,inner_smul_right,
      Complex.conj_ofReal,hd,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,Complex.ofReal_one,one_pow]
    simpa only [mul_comm,Complex.ofReal_sum,Complex.ofReal_mul,apply_ite Complex.ofReal,
      Complex.ofReal_one,Complex.ofReal_zero] using congrArg Complex.ofReal he
  exact (ShuffleLift.norm_sum V 1 zero_le_one hv f).trans (one_mul _)

theorem columnSum_after (n D t : ℕ) (f : BranchMid μ d → ℂ) :
    columnSum (realColumn (afterMatrix μ d) (fun r => ket (outPattern n D t r))) f =
      ∑ r, afterVector f r • ket (outPattern n D t r) := by
  simp only [columnSum,realColumn,afterVector,Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Mixed
section

/-! # A superposition of active channels and inactive higher letters in the same physical step -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

def skipMix (u v : Space n) := skipSlot n true u + skipSlot n false v

theorem skipMix_energy (u v : Space n) :
    ‖skipMix u v‖^2 = ‖u‖^2 + ‖v‖^2 := by
  have ne : skipper true ≠ skipper false := by
    intro he
    have hh := congrFun he 0
    simp [skipper] at hh
  have h : ⟪skipSlot n true u,skipSlot n false v⟫_ℂ = 0 := by
    rw [← (split (flat n 3)).inner_map_map,PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [skipSlot,skipSlot,slot_block,slot_block]
    by_cases hi : i=skipper true
    · rw [hi,if_neg ne,inner_zero_right]
    rw [if_neg hi,inner_zero_left]
  simp only [skipMix,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h,
    LinearIsometry.norm_map]

theorem skipMix_right (u v : Space n) : ‖v‖ ≤ ‖skipMix u v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [skipMix_energy]
  exact le_add_of_nonneg_left (sq_nonneg _)

def mixFlow (A : Matrix β α ℝ) (ho : A.transpose * A = 1)
    (X : α → Bits n) (hx : Function.Injective X) (Y : β → Bits n)
    (hy : Function.Injective Y) : BlockFlow (n+3) where
  step x y := ∃ (u : Space n) (f : α → ℂ),
    x=skipMix u (columnSum (fun i => ket (X i)) f) ∧
    y=skipMix u (columnSum (realColumn A (fun i => ket (Y i))) f)
  zero := ⟨0,0,by simp [columnSum_zero,skipMix]⟩
  add := by
    rintro _ _ _ _ ⟨u,f,rfl,rfl⟩ ⟨v,g,rfl,rfl⟩
    refine ⟨u+v,f+g,?_⟩
    simp only [columnSum_add,skipMix,map_add]
    constructor <;> abel
  scale := by
    rintro c _ _ ⟨u,f,rfl,rfl⟩
    exact ⟨c • u,c • f,by simp only [columnSum_scale,skipMix,map_smul,smul_add,and_self]⟩
  norm := by
    rintro _ _ ⟨u,f,rfl,rfl⟩
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [skipMix_energy,skipMix_energy,columnSum_orthogonal _ ho Y hy,columnSum,norm_basis _ hx]

theorem mixFlow_idle (A : Matrix β α ℝ) (ho : A.transpose * A = 1)
    (X : α → Bits n) (hx : Function.Injective X) (Y : β → Bits n)
    (hy : Function.Injective Y) (u : Space n) :
    (mixFlow A ho X hx Y hy).step (skipSlot _ true u) (skipSlot _ true u) :=
  ⟨u,0,by simp [columnSum_zero,skipMix]⟩

theorem mixFlow_live (A : Matrix β α ℝ) (ho : A.transpose * A = 1)
    (X : α → Bits n) (hx : Function.Injective X) (Y : β → Bits n)
    (hy : Function.Injective Y) (j : α) :
    (mixFlow A ho X hx Y hy).step (skipSlot _ false (ket (X j)))
      (skipSlot _ false (realColumn A (fun i => ket (Y i)) j)) :=
  ⟨0,fun i => if i=j then 1 else 0,by simp [columnSum_unit,skipMix]⟩

def levelFlow (hn : k+1≤n) (hd : d≤D) (t : ℕ) (μ : Shape k) :=
  mixFlow (afterMatrix μ d) (after_orthogonal μ d).1 _ (midPattern_inj hn hd t μ) _
    (outPattern_inj hn hd t μ)

theorem levelFlow_ok (hn : k+1≤n) (hd : d≤D) (t : ℕ) (μ : Shape k) :
    (levelFlow hn hd t μ).Implements (levelCircuit n D d t) ((2:ℝ)^t)⁻¹ := by
  rintro _ _ ⟨u,f,rfl,rfl⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (skipMix_right _ _) (by positivity))
  rw [columnSum_after,columnSum,skipMix,skipMix,map_add,levelCircuit_physical,if_pos rfl,
    add_sub_add_left_eq_sub]
  exact levelCircuit_action hn hd t f

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Shape Control
section

/-! # Selecting the old shape coherently, including different sizes of the lower alphabet subword -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

def shapeBand (n D : ℕ) (μ : Shape k) : Bits (bandSize n D) :=
  code (bandWord n D (lengths μ))

structure ShapeKey (n D d : ℕ) (v : Bits (bandSize n D)) where
  count : ℕ
  old : Shape count
  bound : count+1 ≤ n
  rows : rowShape (lengths old) (d+1)
  mark : shapeBand n D old = v

theorem equalWeight {ν : Shape m} (h : lengths μ=lengths ν) : k=m := by
  let a := max (Tableaux.height μ) (Tableaux.height ν)
  rw [← length_sum μ (show Tableaux.height μ ≤ a from le_max_left ..),
    ← length_sum ν (show Tableaux.height ν ≤ a from le_max_right ..),h]

theorem shapeKey_unique {v : Bits (bandSize n D)} (hd : d<D)
    (x y : ShapeKey n D d v) : x=y := by
  obtain ⟨k,μ,hk,hμ,hx⟩ := x
  obtain ⟨m,ν,hm,hν,hy⟩ := y
  have he := bandWord_injective (D₀:=D) (n:=n) hd hμ hν
    (fun r => (SmallCorner.length_le μ r).trans (by omega))
    (fun r => (SmallCorner.length_le ν r).trans (by omega))
    (BitCircuit.Encoding.inj (hx.trans hy.symm))
  obtain rfl := equalWeight he
  obtain rfl := lengths_injective he
  rfl

def markedFlow (n t : ℕ) (hd : d<D) (v : Bits (bandSize n D)) :
    BlockFlow (rotationSpan n D d t+3) :=
  if h : Nonempty (ShapeKey n D d v) then
    let u := Classical.choice h
    levelFlow u.bound hd.le t u.old
  else BlockFlow.strict (levelCircuit n D d t)

theorem markedFlow_ok (n t : ℕ) (hd : d<D) (v : Bits (bandSize n D)) :
    (markedFlow n t hd v).Implements (levelCircuit n D d t) ((2:ℝ)^t)⁻¹ := by
  rw [markedFlow]
  split
  · exact levelFlow_ok _ _ _ _
  exact (BlockFlow.strict_ok _).mono (by positivity)

theorem markedFlow_idle (n t : ℕ) (hd : d<D) (v : Bits (bandSize n D)) (u : Space (rotationSpan n D d t)) :
    (markedFlow n t hd v).step (skipSlot _ true u) (skipSlot _ true u) := by
  rw [markedFlow]
  split
  · exact mixFlow_idle _ _ _ _ _ _ _
  exact levelCircuit_physical _ _ _ _ true u

theorem markedFlow_active (hn : k+1≤n) (hd : d<D) (t : ℕ) (c : BranchMid μ d) :
    (markedFlow n t hd (shapeBand n D μ)).step (skipSlot _ false (ket (midPattern n D t c)))
      (skipSlot _ false (realColumn (afterMatrix μ d) (fun r => ket (outPattern n D t r)) c)) := by
  let z : ShapeKey n D d (shapeBand n D μ) := ⟨k,μ,hn,midShape c,rfl⟩
  have hz : Nonempty (ShapeKey n D d (shapeBand n D μ)) := ⟨z⟩
  rw [markedFlow,dif_pos hz,shapeKey_unique hd (Classical.choice hz) z]
  exact mixFlow_live _ _ _ _ _ _ _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Parallel Flow
section

/-! # Common physical program with different exact logical actions on each spectator value -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

namespace BlockFlow
variable {L : Bits a → BlockFlow n} {F : Circuit n} {x y : Space n}

def parallel (L : Bits a → BlockFlow n) (e : Model.Layout N n a) : BlockFlow N where
  step x y := ∀ u, (L u).step (split e x u) (split e y u)
  zero := fun u => by simp only [map_zero,PiLp.zero_apply,(L u).zero]
  add := fun hx hy i => by
    rw [map_add,map_add,PiLp.add_apply,PiLp.add_apply]
    exact (L i).add (hx i) (hy i)
  scale := fun α _ _ hx i => by
    rw [map_smul,map_smul,PiLp.smul_apply,PiLp.smul_apply]
    exact (L i).scale α (hx i)
  norm := by
    intro x y h
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← (split e).norm_map y,← (split e).norm_map x,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl (fun i _ => congrArg (fun t : ℝ => t^2) ((L i).norm (h i)))

theorem parallel_step (e : Model.Layout N n a) (u : Bits a) (h : (L u).step x y) :
    (parallel L e).step (slot e u x) (slot e u y) := by
  intro i
  rw [slot_block,slot_block]
  split
  · subst i
    exact h
  exact (L i).zero

theorem parallel_ok (hr : ∀ i, (L i).Implements F δ) (hd : 0≤δ) (e : Model.Layout N n a) :
    (parallel L e).Implements (place e F) δ := by
  intro x y h
  apply le_of_sq_le_sq _ (by positivity)
  rw [← (split e).norm_map,← (split e).norm_map x,map_sub,PiLp.norm_sq_eq_of_L2,
    mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [PiLp.sub_apply,place_run,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hr i _ _ (h i)) _

omit [Fintype α] in
theorem columns {R : BlockFlow n} {x y : β → Space n} (A : Matrix β α ℝ) (j : α)
    (h : ∀ i, R.step (x i) (y i)) :
    R.step (realColumn A x j) (realColumn A y j) :=
  weighted (fun i => (A i j:ℂ)) h

end BlockFlow

def stageLayout (n D d t : ℕ) := turn (flat (bandSize n D) (rotationSpan n D d t+3))

def stageFlow (n t : ℕ) (hd : d<D) : BlockFlow (stageSpan n D d t) :=
  BlockFlow.parallel (markedFlow n t hd) (stageLayout n D d t)

def stageCore (n D d t : ℕ) := carry (bandSize n D) (levelCircuit n D d t)

theorem stageFlow_ok (n t : ℕ) (hd : d<D) :
    (stageFlow n t hd).Implements (stageCore n D d t) ((2:ℝ)^t)⁻¹ :=
  BlockFlow.parallel_ok (markedFlow_ok n t hd) (by positivity) _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Stage Flow
section

/-! # Realization on all eligible intermediate GT basis states and every bypass state -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

def midRecord (n D t : ℕ) (c : BranchMid μ d) :=
  stageRecord n D d t (lengths μ) c.path (packedChoice (midChoice c).val)
def endRecord (n D t : ℕ) (r : LetterResults μ (d+1)) :=
  stageRecord n D d t (lengths μ) (cutRows (gtRows r.2) d) (outChoice r).val.val

theorem stageFlow_idle (n t : ℕ) (hd : d<D) (hj : d<j) (B : ℕ → ℕ) (X : ℕ → ℕ → ℕ) :
    let x := ket (stageRecord n D d t B X j)
    (stageFlow n t hd).step x x := by
  intro x
  let z := join (lowerLevels n D d X) (registerPattern n D d t B (X d) j)
  let v : Bits (bandSize n D) := code (bandWord n D B)
  have he : x = slot (turn (flat (bandSize n D) _)) v
      (skipSlot _ true (ket z)) := by
    rw [skipSlot_ket,draw_slot]
    unfold x stageRecord
    rw [decide_eq_true hj]
  rw [he]
  exact BlockFlow.parallel_step (L:=markedFlow n t hd) _ _ (markedFlow_idle n t hd _ _)

theorem stageFlow_live (hn : k+1≤n) (hd : d<D) (t : ℕ) (c : BranchMid μ d) :
    (stageFlow n t hd).step (ket (midRecord n D t c))
      (realColumn (afterMatrix μ d) (fun r => ket (endRecord n D t r)) c) := by
  have he := BlockFlow.parallel_step (L:=markedFlow n t hd) (turn (flat (bandSize n D) _))
    (shapeBand n D μ) (markedFlow_active hn hd t c)
  have hx : join (shapeBand n D μ) (join (midPattern n D t c) (skipper false)) =
      midRecord n D t c := by
    rw [midRecord,stageRecord,decide_eq_false (Nat.not_lt_of_ge (packedChoice_le _))]
    rfl
  have hy (r : LetterResults μ (d+1)) :
      join (shapeBand n D μ) (join (outPattern n D t r) (skipper false)) =
        endRecord n D t r := by
    rw [endRecord,stageRecord,cut_top,
      decide_eq_false (Nat.not_lt_of_ge (Nat.le_of_lt_succ (outChoice r).val.isLt))]
    rfl
  simp only [realColumn,map_sum,map_smul,skipSlot_ket,draw_slot,hx,hy] at he
  exact he

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Conversion
section

/-! # Clean basis conjugations, lifts and layout changes on real branching columns -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT)
open AlphabetRestriction (lengths lengths_mono)
open scoped InnerProductSpace
variable {a b d w j r D : ℕ} {μ : Shape k} {θ : Shape t} {δ ε : ℝ}
variable {B C : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ} {v : ℕ → Bool}
variable {n' D' d' t' : ℕ → ℕ}

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

namespace BlockFlow

def convert (R : BlockFlow n) (f g : Circuit n) : BlockFlow n where
  step x y := R.step (run f x) (run g y)
  zero := by rw [map_zero,map_zero];exact R.zero
  add := fun hx hy => by rw [map_add,map_add];exact R.add hx hy
  scale := fun c _ _ h => by rw [map_smul,map_smul];exact R.scale c h
  norm := fun h => by simpa only [LinearIsometryEquiv.norm_map] using R.norm h

theorem Implements.convert {R : BlockFlow n} {c : Circuit n} (h : R.Implements c δ)
    (f g : Circuit n) : (R.convert f g).Implements (f++c++dagger g) δ := by
  intro x y he
  rw [run_append,run_append,run_dagger,← (run g).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply]
  simpa only [LinearIsometryEquiv.norm_map] using h (run f x) (run g y) he

omit [Fintype α] in
theorem convert_column {R : BlockFlow n} {f g : Circuit n}
    {x y : Space n} {u v : β → Space n} (A : Matrix β α ℝ) (i : α)
    (hx : run f x=y) (hu : ∀ j, run g (u j)=v j)
    (h : R.step y (realColumn A v i)) : (R.convert f g).step x (realColumn A u i) := by
  change R.step (run f x) (run g (realColumn A u i))
  rw [hx]
  simp only [realColumn,map_sum,map_smul,hu]
  exact h

omit [Fintype α] in
theorem lift_column {R : BlockFlow n} {x : Bits m} {u : β → Bits t}
    (h : n≤N) (hx : m≤n) (hu : t≤n) (A : Matrix β α ℝ) (i : α)
    (he : R.step (basisPad n x) (realColumn A (fun j => basisPad n (u j)) i)) :
    (R.lift h).step (basisPad N x) (realColumn A (fun j => basisPad N (u j)) i) := by
  have hr := lift_step h he
  simp only [basisPad_eq hx,basisPad_eq hu,realColumn,map_sum,map_smul,ReachPad_comp] at hr
  simp only [basisPad_eq (hx.trans h),basisPad_eq (hu.trans h),realColumn]
  exact hr

omit [Fintype α] in
theorem lift_ket_column {R : BlockFlow n} {x : Bits n} {u : β → Bits n}
    (h : n≤N) (A : Matrix β α ℝ) (i : α)
    (he : R.step (ket x) (realColumn A (fun j => ket (u j)) i)) :
    (R.lift h).step (basisPad N x) (realColumn A (fun j => basisPad N (u j)) i) := by
  have hr := lift_step h he
  simp only [realColumn,map_sum,map_smul] at hr
  simp only [basisPad_eq h,realColumn]
  exact hr

theorem lift_ket {R : BlockFlow n} {x y : Bits n} (h : n≤N)
    (he : R.step (ket x) (ket y)) : (R.lift h).step (basisPad N x) (basisPad N y) := by
  rw [basisPad_eq h,basisPad_eq h]
  exact lift_step h he

theorem slot_pad (w : Bits a) (u : Bits k) :
    slot (turn (flat a n)) w (basisPad n u) = basisPad (a+n) (join w u) := by
  rw [basisPad,draw_slot,basisPad]
  have hh := Reach.zeroFill_front n w u
  rw [pack_turn,pack_turn] at hh
  exact congrArg ket hh.symm

omit [Fintype α] in
theorem beside_column {R : BlockFlow n} {x : Bits m} {u : β → Bits t} (w : Bits a)
    (A : Matrix β α ℝ) (i : α)
    (he : R.step (basisPad n x) (realColumn A (fun j => basisPad n (u j)) i)) :
    (R.beside a).step (basisPad (a+n) (join w x))
      (realColumn A (fun j => basisPad (a+n) (join w (u j))) i) := by
  have hr := beside_step w he
  simp only [realColumn,map_sum,map_smul,slot_pad] at hr
  exact hr

end BlockFlow

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Cell
section

/-! # Conditional addition and subtraction in a single GT row -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open NandCompiler (ket join)
open BitCircuit (code)
open LabelConversion (Packed)
variable {n D d t j r w z N a b : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ → ℕ} {B C J Y : ℕ → ℕ}
variable {post down : Bool}
variable {n' D' d' t' w' z' N' a' b' i' : ℕ → ℕ} {J' Y' : ℕ → ℕ → ℕ}

/-- A single address test gates both directions of the row update. -/
def ioEnable (z d r : ℕ) (post : Bool) :=
  if d<r then z else if post then z+1 else z

def ioDelta (d j r : ℕ) (post : Bool) :=
  if d<r then 0 else if post then (if j=r then 1 else 0) else 0

def ioBand (d j : ℕ) (post : Bool) (B : ℕ → ℕ) := if post then updateBand d j B else B

theorem ioBand_row (d j r : ℕ) (post : Bool) (B : ℕ → ℕ) :
    ioBand d j post B r = B r + ioDelta d j r post := by
  cases post
  · simp [ioBand,ioDelta]
  · by_cases h : j=r
    · subst r
      rcases le_or_gt j d with he|he
      · simp [ioBand,updateBand,ioDelta,incRow,he,not_lt.mpr he]
      · simp [ioBand,updateBand,ioDelta,he,not_le.mpr he]
    · by_cases he : j≤d <;> simp [ioBand,updateBand,incRow,ioDelta,he,h,Ne.symm h]

def ioCellCost (w : ℕ) := exactCost w + (sumFee w + diffFee w)
def ioCellRows (N z w d r : ℕ) (post : Bool) (J Y : ℕ → ℕ) :=
  let e := N + exactCost w
  let flag := lowFlag z (exactAddr N w)
  concatAt (exactCost w) (exactRows N w J (fixedWord z r) (ioEnable z d r post))
    (concatAt (sumFee w) (sumRows e Y flag) (diffRows (e+sumFee w) z w Y flag))
def ioCellWord (N w : ℕ) (down : Bool) :=
  if down then diffWord (N+exactCost w+sumFee w) w else sumWord (N+exactCost w)

theorem ioCell_safe (hz : z+2≤N) (hj : Accepts N w J) (hy : Accepts N w Y)
    (d r : ℕ) (post : Bool) : Live N (ioCellCost w) (ioCellRows N z w d r post J Y) := by
  have he : ioEnable z d r post < N := by unfold ioEnable; split_ifs <;> omega
  have hf := lowFlag_safe (show z < N+exactCost w by omega) (exact_before N w) w
  have h := hy.weaken (Nat.le_add_right N (exactCost w))
  exact concat_safe (exact_safe hj ((fixedWord_safe z r w).weaken hz) he)
    (concat_safe (sum_safe h hf) (diff_safe (by omega)
      (h.weaken (Nat.le_add_right ..)) (hf.weaken (Nat.le_add_right ..))))

theorem ioCell_before (N w : ℕ) (down : Bool) :
    Accepts (N+ioCellCost w) w (ioCellWord N w down) := by
  rw [ioCellCost,← Nat.add_assoc,← Nat.add_assoc]
  unfold ioCellWord
  split
  · exact diff_before _ _
  · exact (sum_before _ _).weaken (Nat.le_add_right ..)

theorem ioCell_run {x : BitVec w} (hz : FixedPair v z) (hj : Encodes v w J j)
    (hy : Stores v Y x) (hj' : j<2^w) (hr : r<2^w) (hw : 0<w)
    (h : Runs N (ioCellCost w) (ioCellRows N z w d r post J Y) v) (down : Bool) :
    let y := BitVec.ofNat w (ioDelta d j r post)
    Stores v (ioCellWord N w down) (if down then x-y else x+y) := by
  obtain ⟨ha,hb⟩ := concat_run h
  obtain ⟨hp,hm⟩ := concat_run hb
  have ht := lowFlag_run hz (exactAddr N w) w
  have he : (if v (exactAddr N w) then 1 else 0) = ioDelta d j r post := by
    rw [exact_result ha hj (fixedWord_run hz _ _) hj' hr]
    cases post <;> by_cases hd : d<r <;> simp [ioEnable,ioDelta,hd,hz.1,hz.2]
  rw [he] at ht
  have hs : ioDelta d j r post < 2^w := by
    have hu := Nat.pow_le_pow_right (by decide : 0<2) hw
    unfold ioDelta
    split_ifs <;> omega
  have hu := stores_value hs ht
  cases down
  · exact sum_run hy hu hp
  · exact diff_run hz hy hu hm

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Scan
section

/-! # Rowwise band conversion and the skip bit -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open NandCompiler (ket join)
open BitCircuit (code)
open LabelConversion (Packed)
variable {n D d t j r w z N a b : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ → ℕ} {B C J Y : ℕ → ℕ}
variable {post down : Bool}
variable {n' D' d' t' w' z' N' a' b' i' : ℕ → ℕ} {J' Y' : ℕ → ℕ → ℕ}

def ioHeader (D : ℕ) := 2+(1+7*bits D)
def ioSkip (N D : ℕ) := N+2+7*bits D
def ioScanCost (n D : ℕ) := ioHeader D + ioCellCost (bandBits n D)*(D+3)
def ioCellBase (N n D r : ℕ) := N+ioHeader D+ioCellCost (bandBits n D)*r

/-- Read a top band at offset a and a channel at b. All other input bits are passed by wire. -/
def ioScanRows (N n D d a b : ℕ) (post : Bool) :=
  concatAt (ioHeader D)
    (concatAt 2 firstPair (compareRows (N+2) (fixedWord N d) (fun i => b+i)))
    (tile (ioCellCost (bandBits n D)) fun r =>
      ioCellRows (ioCellBase N n D r) N (bandBits n D) d r post
        (zeroHigh N (bits D) (fun i => b+i)) (wordAt a (bandBits n D) r))
def ioScanBus (N n D : ℕ) (down : Bool) (r : ℕ) :=
  ioCellWord (ioCellBase N n D r) (bandBits n D) down
def ioScanTop (N n D : ℕ) (down : Bool) :=
  interleave (bandBits n D) (ioScanBus N n D down)

theorem ioScan_safe (ha : a+bandSize n D≤N) (hb : b+bits D≤N) (d : ℕ) (post : Bool) :
    Live N (ioScanCost n D) (ioScanRows N n D d a b post) := by
  have hj := (seq_at b (bits D)).weaken hb
  refine concat_safe (concat_safe (firstPair_safe _)
    (compare_safe (fixedWord_safe _ _ _) (hj.weaken (Nat.le_add_right _ _)))) ?_
  apply tile_safe
  intro r hr
  have he : N+2 ≤ ioCellBase N n D r := by unfold ioCellBase ioHeader; omega
  have hf := (Nat.le_add_right N 2).trans he
  exact ioCell_safe he (zeroHigh_safe (by omega) (hj.weaken hf) _)
    ((wordAt_before a (D+3) (bandBits n D) r hr).weaken (ha.trans hf)) _ _ _

theorem ioScan_before (N n D : ℕ) (down : Bool) (hr : r≤D) :
    Accepts (N+ioScanCost n D) (upperWidth r (bandBits n D)) (ioScanTop N n D down) := by
  apply interleave_safe
  intro i hi
  rw [ioScanCost,← Nat.add_assoc]
  exact (ioCell_before _ _ _).weaken (step_limit _ _ (show i<D+3 by omega))

theorem ioSkip_before (N n D : ℕ) : ioSkip N D < N+ioScanCost n D := by
  unfold ioSkip ioScanCost ioHeader
  omega

theorem ioScan_flag (hd : d<D) (hj : j<D)
    (hx : AtBits v b (channelBand D j))
    (h : Runs N (ioScanCost n D) (ioScanRows N n D d a b post) v) :
    FixedPair v N ∧ v (ioSkip N D) = decide (d<j) := by
  obtain ⟨ha,_⟩ := concat_run h
  obtain ⟨hz,hc⟩ := concat_run ha
  have he := firstPair_run hz
  have ht := stores_nat.mp ((stores_code (x:=BitVec.ofNat (bits D) j)).mpr (reads_at hx))
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (hj.trans (prefix_digits _))] at ht
  exact ⟨he,compare_result hc (fixedWord_run he _ _) ht (hd.trans (prefix_digits _))
    (hj.trans (prefix_digits _))⟩

theorem ioIndex_fit (n D : ℕ) (hr : r<D+3) : r<2^bandBits n D := by
  have ht := prefix_digits D
  have hv := digitsFit n D
  exact lt_of_lt_of_le (by omega : r < 2^channelDigits n D)
    (Nat.pow_le_pow_right (by decide) (by unfold bandBits; omega))

theorem ioScan_top (hj : j<D) (hr : r≤D)
    (hx : AtBits v b (channelBand D j))
    (hy : AtBits v a (code (bandWord n D (if down then ioBand d j post B else B))))
    (h : Runs N (ioScanCost n D) (ioScanRows N n D d a b post) v) :
    Reads v (ioScanTop N n D down)
      (deckTop r (bandBits n D) (if down then B else ioBand d j post B)) := by
  obtain ⟨ha,ht⟩ := concat_run h
  have hz := firstPair_run (concat_run ha).1
  have hh := stores_nat.mp ((stores_code (x:=BitVec.ofNat (bits D) j)).mpr (reads_at hx))
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (hj.trans (prefix_digits _))] at hh
  have hu := zeroPad_read hz hh (hj.trans (prefix_digits _)) (bandBits n D)
  refine reads_packed (x:=Packed.mk (fun i : Fin (r+3) => BitVec.ofNat (bandBits n D)
    ((if down then B else ioBand d j post B) i.val))) (Z:=ioScanBus N n D down) ?_
  intro i
  have hi : i.val < D+3 := by omega
  have hs := ioCell_run (j:=j) (w:=bandBits n D) (N:=ioCellBase N n D i.val) (d:=d) (post:=post) hz hu
    (deckTop_store (B:=if down then ioBand d j post B else B) (d:=D) (w:=bandBits n D) hy hi)
    (ioIndex_fit n D (r:=j) (by omega)) (ioIndex_fit n D hi)
    (Nat.lt_trans (by decide) (channelWidth_ok n D)) (tile_run ht _ hi) down
  refine stores_code.mp ?_
  cases down
  · change Stores v _ (BitVec.ofNat (bandBits n D) (ioBand d j post B i.val))
    rw [ioBand_row,BitVec.ofNat_add]
    exact hs
  · simp only [↓reduceIte,ioBand_row,BitVec.ofNat_add,BitVec.add_sub_cancel] at hs
    exact hs

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Layout
section

/-! # Reading and writing the final band of a packed GT chain -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open NandCompiler (ket join)
open BitCircuit (code)
open LabelConversion (Packed)
variable {n D d t j r w z N a b : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ → ℕ} {B C J Y : ℕ → ℕ}
variable {post down : Bool}
variable {n' D' d' t' w' z' N' a' b' i' : ℕ → ℕ} {J' Y' : ℕ → ℕ → ℕ}

theorem ioLevels_bands (X : ℕ → ℕ → ℕ) (n D d z : ℕ) (v : ℕ → Bool) :
    AtBits v z (lowerLevels n D d X) ↔
      ∀ i<d, AtBits v (z+levelsSize n D i) (code (bandWord n D (X (i+1)))) := by
  constructor
  · intro h i hi
    have hu := packed_at (P:=Packed.mk (fun l : Fin d => bandWord n D (X (l.val+1)))) h ⟨i,hi⟩
    rw [levelsSize,Nat.mul_comm]
    exact hu
  · intro h i
    obtain ⟨⟨l,m⟩,rfl⟩ :=
      (finProdFinEquiv : Fin d × Fin (bandSize n D) ≃ Fin (levelsSize n D d)).surjective i
    have ht := h l.val l.isLt m
    rw [levelsSize,Nat.mul_comm,Nat.add_assoc,Nat.add_comm _ m.val] at ht
    exact ht.trans (SchurCode.pack_bit (fun l : Fin d => code (bandWord n D (X (l.val+1)))) l m).symm

theorem ioLevels_split :
    AtBits v z (lowerLevels n D (d+1) (extendRows X d B)) ↔
      AtBits v z (lowerLevels n D d X) ∧ AtBits v (z+levelsSize n D d) (code (bandWord n D B)) := by
  rw [ioLevels_bands,ioLevels_bands]
  constructor
  · intro h
    constructor
    · intro i hi
      simpa only [extendRows,if_pos (show i+1≤d from hi)] using h i (by omega)
    · simpa only [extendRows,if_neg (show ¬ d+1≤d by omega)] using h d (by omega)
  · rintro ⟨hx,hb⟩ i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with he|he
    · subst i
      rw [extendRows,if_neg (by omega)]
      exact hb
    · rw [extendRows,if_pos (show i+1≤d from he)]
      exact hx i he

theorem ioLevels_write (hx : Reads v J (lowerLevels n D d X))
    (hb : Reads v Y (code (bandWord n D B))) :
    Reads v (joinAt (levelsSize n D d) J Y) (lowerLevels n D (d+1) (extendRows X d B)) := by
  let u := fun i => v (joinAt (levelsSize n D d) J Y i)
  have hu : AtBits u 0 (lowerLevels n D (d+1) (extendRows X d B)) := by
    rw [ioLevels_split,Nat.zero_add]
    constructor
    · intro i
      rw [Nat.zero_add]
      change v (joinAt (levelsSize n D d) J Y i.val) = _
      rw [joinAt,if_pos i.isLt]
      exact hx i
    · intro i
      change v (joinAt (levelsSize n D d) J Y (levelsSize n D d + i.val)) = _
      rw [joinAt,if_neg (Nat.not_lt_of_le (Nat.le_add_right _ _)),Nat.add_sub_cancel_left]
      exact hb i
  exact reads_seq hu

theorem ioFill_write {x : Bits a} (hz : FixedPair v z) (hx : Reads v J x) (N : ℕ) :
    Reads v (zeroHigh z a J) (Reach.zeroFill N x) := by
  intro i
  unfold zeroHigh Reach.zeroFill
  split
  next h => exact hx ⟨i.val,h⟩
  next => exact hz.1

theorem ioFill_read {x : Bits a} (ha : a≤N) (h : AtBits v z (Reach.zeroFill N x)) :
    AtBits v z x := by
  intro i
  have ht := h (Fin.castLE ha i)
  rw [Reach.zeroFill,dif_pos (show (Fin.castLE ha i).val<a from i.isLt)] at ht
  exact ht

theorem ioSkip_read {s : Bool} (hz : FixedPair v z) (ha : v a=s) :
    Reads v (lowFlag z a) (skipper s) := by
  intro i
  by_cases hi : i=0
  · subst i
    exact ha
  · rw [skipper,if_neg hi,lowFlag,if_neg (show i.val≠0 from fun he => hi (Fin.ext he))]
    exact hz.1

theorem ioLevel_succ (n D d : ℕ) :
    levelsSize n D (d+1) = levelsSize n D d + bandSize n D := Nat.succ_mul _ _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Register
section

/-! # Exposing both controls and copying back the channel -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open NandCompiler (ket join)
open BitCircuit (code)
open LabelConversion (Packed)
variable {n D d t j r w z N a b : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ → ℕ} {B C J Y : ℕ → ℕ}
variable {post down : Bool}
variable {n' D' d' t' w' z' N' a' b' i' : ℕ → ℕ} {J' Y' : ℕ → ℕ → ℕ}

def ioMiddleBus (N n D d r : ℕ) :=
  if d=0 then fixedWord N 0 else wordAt (levelsSize n D (d-1)) (bandBits n D) r
def ioMiddle (N n D d : ℕ) := interleave (bandBits n D) (ioMiddleBus N n D d)

theorem ioMiddle_safe (hd : d≤D) (hl : levelsSize n D d≤N) :
    Accepts (N+ioScanCost n D) (upperWidth d (bandBits n D)) (ioMiddle N n D d) := by
  apply interleave_safe
  intro i hi
  unfold ioMiddleBus
  split
  · exact (fixedWord_safe _ _ _).weaken (by unfold ioScanCost ioHeader; omega)
  next h =>
    refine (wordAt_before _ (D+3) _ i (by omega)).weaken ?_
    change levelsSize n D (d-1)+bandSize n D ≤ _
    rw [← ioLevel_succ,Nat.sub_add_cancel (by omega)]
    exact hl.trans (Nat.le_add_right _ _)

theorem ioMiddle_read (hd : d≤D) (hX : RowChain X d)
    (hx : AtBits v 0 (lowerLevels n D d X)) (hz : FixedPair v N) :
    Reads v (ioMiddle N n D d) (deckTop d (bandBits n D) (X d)) := by
  refine reads_packed (x:=Packed.mk (fun i : Fin (d+3) => BitVec.ofNat (bandBits n D) (X d i.val)))
    (Z:=ioMiddleBus N n D d) ?_
  intro i
  change Reads v (ioMiddleBus N n D d i.val) (code (BitVec.ofNat (bandBits n D) (X d i.val)))
  unfold ioMiddleBus
  split
  next he =>
    subst d
    rw [hX.base]
    exact stores_code.mp (const_stores hz 0 _)
  next he =>
    have ht := (ioLevels_bands _ _ _ _ _ _).mp hx (d-1) (by omega)
    rw [Nat.zero_add,Nat.sub_add_cancel (by omega)] at ht
    exact stores_code.mp (deckTop_store (d:=D) (w:=bandBits n D) (B:=X d) ht (r:=i.val) (by omega))

def ioRegister (N n D d b : ℕ) :=
  let w := bandBits n D
  zeroHigh N (controlWidth d w + bits D)
    (joinAt (controlWidth d w)
      (joinAt (upperWidth d w) (ioScanTop N n D true) (ioMiddle N n D d))
      (fun i => b+i))

theorem ioRegister_safe (hd : d≤D) (hl : levelsSize n D d≤N) (hb : b+bits D≤N) (t : ℕ) :
    Accepts (N+ioScanCost n D) (plannedWidth n D d t) (ioRegister N n D d b) :=
  zeroHigh_safe (by unfold ioScanCost ioHeader; omega)
    (join_safe (join_safe (ioScan_before N n D true hd) (ioMiddle_safe hd hl))
      ((seq_at b (bits D)).weaken (hb.trans (Nat.le_add_right _ _)))) _

theorem ioRegister_write (hd : d≤D) (hX : RowChain X d)
    (hx : AtBits v 0 (lowerLevels n D d X)) (hz : FixedPair v N)
    (hj : AtBits v b (channelBand D j))
    (ht : Reads v (ioScanTop N n D true) (deckTop d (bandBits n D) B)) (t : ℕ) :
    Reads v (ioRegister N n D d b) (registerPattern n D d t B (X d) j) :=
  ioFill_write hz ((ht.joined (ioMiddle_read hd hX hx hz)).joined (reads_at hj)) _

def ioChannelBase (n D d : ℕ) :=
  bandSize n D + levelsSize n D d + controlWidth d (bandBits n D)

theorem ioChannelBase_fit (n D d t : ℕ) :
    ioChannelBase n D d + bits D ≤ stageSpan n D d t := by
  have h : controlWidth d (bandBits n D)+bits D ≤ plannedWidth n D d t :=
    channelTagBound _ _ _ _
  unfold ioChannelBase stageSpan rotationSpan
  omega

theorem ioRegister_read (h : AtBits v (bandSize n D + levelsSize n D d)
    (registerPattern n D d t B C j)) : AtBits v (ioChannelBase n D d) (channelBand D j) := by
  have ht := ioFill_read (channelTagBound d (bandBits n D) (bits D) (channelPrecision D t)) h
  exact (at_join.mp ht).2

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Table
section

/-! # Both directed tables of the physical level bridge -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open NandCompiler (ket join)
open BitCircuit (code)
open LabelConversion (Packed)
variable {n D d t j r w z N a b : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ → ℕ} {B C J Y : ℕ → ℕ}
variable {post down : Bool}
variable {n' D' d' t' w' z' N' a' b' i' : ℕ → ℕ} {J' Y' : ℕ → ℕ → ℕ}

theorem ioRack_split (n D d : ℕ) : levelsSize n D d + bandSize n D ≤ rackWidth n D (d+1) := by
  rw [rackWidth,ioLevel_succ]
  exact Nat.le_add_right ..

theorem ioRack_pos (n D d : ℕ) : 0<rackWidth n D (d+1) := by
  have ht : 0<bandSize n D :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.lt_trans (by decide) (channelWidth_ok n D))
  exact lt_of_lt_of_le (Nat.add_pos_right _ ht) (ioRack_split n D d)

theorem ioStage_pos (n D d t : ℕ) : 0<stageSpan n D d t := by
  unfold stageSpan
  omega

def ioForwardPorts (N n D d t : ℕ) :=
  joinAt (bandSize n D) (ioScanTop N n D true)
    (joinAt (rotationSpan n D d t)
      (joinAt (levelsSize n D d) id (ioRegister N n D d (levelsSize n D (d+1))))
      (lowFlag N (ioSkip N D)))

def ioForward (n D d t : ℕ) (hd : d≤D) (post : Bool) :
    WireRule (rackWidth n D (d+1)) (stageSpan n D d t) (ioScanCost n D) where
  rows := ioScanRows (rackWidth n D (d+1)) n D d (levelsSize n D d) (levelsSize n D (d+1)) post
  taps := ioForwardPorts (rackWidth n D (d+1)) n D d t
  live := ioScan_safe (ioRack_split n D d) le_rfl _ _
  before := by
    have hl := (Nat.le_add_right _ _).trans (ioRack_split n D d)
    exact join_safe (ioScan_before _ _ _ true le_rfl)
      (join_safe (join_safe ((seq_safe _).weaken (hl.trans (Nat.le_add_right _ _)))
        (ioRegister_safe hd hl le_rfl t)) (lowFlag_safe
          (by unfold ioScanCost ioHeader; omega) (ioSkip_before _ _ _) _))

def ioReversePorts (N n D d : ℕ) :=
  joinAt (levelsSize n D (d+1))
    (joinAt (levelsSize n D d) (fun i => bandSize n D+i) (ioScanTop N n D false))
    (fun i => ioChannelBase n D d+i)

def ioReverse (n D d t : ℕ) (post : Bool) :
    WireRule (stageSpan n D d t) (rackWidth n D (d+1)) (ioScanCost n D) where
  rows := ioScanRows (stageSpan n D d t) n D d 0 (ioChannelBase n D d) post
  taps := ioReversePorts (stageSpan n D d t) n D d
  live := ioScan_safe (by unfold stageSpan; omega) (ioChannelBase_fit _ _ _ _) _ _
  before := by
    apply join_safe _ ((seq_at _ _).weaken ((ioChannelBase_fit n D d t).trans (Nat.le_add_right _ _)))
    rw [ioLevel_succ]
    exact join_safe ((seq_at _ _).weaken (by unfold stageSpan rotationSpan; omega))
      (ioScan_before _ _ _ false le_rfl)

theorem ioForward_run (hd : d<D) (hj : j<D) (hX : RowChain X d) (n t : ℕ)
    (post : Bool) (B : ℕ → ℕ) :
    (ioForward n D d t hd.le post).Maps
      (rackWord n D (d+1) (extendRows X d (ioBand d j post B)) j)
      (stageRecord n D d t B X j) := by
  intro v hv hs
  obtain ⟨hx,hb⟩ := at_join.mp hv
  obtain ⟨hx,hy⟩ := ioLevels_split.mp hx
  rw [Nat.zero_add] at hy hb
  dsimp only [ioForward] at hs
  obtain ⟨hz,hk⟩ := ioScan_flag hd hj hb hs
  have ht := ioScan_top (B:=B) (down:=true) hj le_rfl hb hy hs
  have hu := ioScan_top (B:=B) (down:=true) hj hd.le hb hy hs
  have hr := ioRegister_write (B:=B) hd.le hX hx hz hb hu t
  exact ht.joined (((reads_seq hx).joined hr).joined (ioSkip_read hz hk))

theorem ioReverse_run (hj : j<D) (n d t : ℕ) (post : Bool) (B : ℕ → ℕ)
    (X : ℕ → ℕ → ℕ) :
    (ioReverse n D d t post).Maps (stageRecord n D d t B X j)
      (rackWord n D (d+1) (extendRows X d (ioBand d j post B)) j) := by
  intro v hv hs
  obtain ⟨hy,hv⟩ := at_join.mp hv
  change AtBits v (0+bandSize n D) _ at hv
  rw [Nat.zero_add] at hv
  obtain ⟨hx,hb⟩ := at_join.mp (at_join.mp hv).1
  have hc := ioRegister_read hb
  dsimp only [ioReverse] at hs
  have ht := ioScan_top (B:=B) (down:=false) hj le_rfl hc hy hs
  exact (ioLevels_write (B:=ioBand d j post B) (reads_at hx) ht).joined (reads_at hc)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Physical
section

/-! # Clean conversion on both sides of the controlled level rotation -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open NandCompiler (ket join)
open BitCircuit (code)
open LabelConversion (Packed)
variable {n D d t j r w z N a b : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ → ℕ} {B C J Y : ℕ → ℕ}
variable {post down : Bool}
variable {n' D' d' t' w' z' N' a' b' i' : ℕ → ℕ} {J' Y' : ℕ → ℕ → ℕ}

/-- A common width for setup and for the adjoint of the output conversion. -/
def stageIOWidth (n D d t : ℕ) :=
  rackWidth n D (d+1) + stageSpan n D d t + ioScanCost n D + 1

theorem stageIOWidth_rack (n D d t : ℕ) : rackWidth n D (d+1) ≤ stageIOWidth n D d t := by
  unfold stageIOWidth
  omega

theorem stageIOWidth_stage (n D d t : ℕ) : stageSpan n D d t ≤ stageIOWidth n D d t := by
  unfold stageIOWidth
  omega

theorem ioBridge_fit (n D d t : ℕ) :
    rackWidth n D (d+1) + stageSpan n D d t + ioScanCost n D < stageIOWidth n D d t :=
  Nat.lt_succ_self _

def stagePrep (n D d t : ℕ) (post : Bool) : Circuit (stageIOWidth n D d t) :=
  if hd : d<D then
    wireBridge (ioForward n D d t hd.le post) (ioReverse n D d t post)
      (ioRack_pos _ _ _) (ioStage_pos _ _ _ _) (ioBridge_fit _ _ _ _)
  else []

theorem stagePrep_run (n t : ℕ) (hd : d<D) (hj : j<D) (hX : RowChain X d)
    (B : ℕ → ℕ) (post : Bool) :
    run (stagePrep n D d t post) (basisPad (stageIOWidth n D d t)
      (rackWord n D (d+1) (extendRows X d (ioBand d j post B)) j)) =
      basisPad (stageIOWidth n D d t) (stageRecord n D d t B X j) := by
  rw [stagePrep,dif_pos hd,basisPad_eq (stageIOWidth_rack _ _ _ _),
    basisPad_eq (stageIOWidth_stage _ _ _ _)]
  exact wireBridge_run _ _ _ _ _ (ioForward_run hd hj hX n t post B)
    (ioReverse_run hj n d t post B X)

theorem stagePrep_pre (n t : ℕ) (hd : d<D) (hj : j<D) (hX : RowChain X d) (B : ℕ → ℕ) :
    run (stagePrep n D d t false) (basisPad (stageIOWidth n D d t)
      (rackWord n D (d+1) (extendRows X d B) j)) =
      basisPad (stageIOWidth n D d t) (stageRecord n D d t B X j) :=
  stagePrep_run n t hd hj hX B false

theorem stagePrep_post (n t : ℕ) (hd : d<D) (hj : j<D) (hX : RowChain X d) (B : ℕ → ℕ) :
    run (stagePrep n D d t true) (basisPad (stageIOWidth n D d t)
      (rackWord n D (d+1) (extendRows X d (updateBand d j B)) j)) =
      basisPad (stageIOWidth n D d t) (stageRecord n D d t B X j) :=
  stagePrep_run n t hd hj hX B true

theorem ioBridge_fee (n D d t : ℕ) (hd : d<D) (post : Bool) :
    (stagePrep n D d t post).length ≤ 24*ioScanCost n D + rackWidth n D (d+1) + 2*stageSpan n D d t := by
  rw [stagePrep,dif_pos hd]
  exact (wireBridge_fee _ _ _ _ _).2

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Scan TM
section

/-! # Uniform binary addressing of the row scan -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open NandCompiler (ket join)
open BitCircuit (code)
open LabelConversion (Packed)
variable {n D d t j r w z N a b : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ → ℕ} {B C J Y : ℕ → ℕ}
variable {post down : Bool}
variable {n' D' d' t' w' z' N' a' b' i' : ℕ → ℕ} {J' Y' : ℕ → ℕ → ℕ}

theorem ioEnable_fast (hz : Fast z') (hd : Fast d') (hi : Fast i') (post : Bool) :
    Fast (fun q => ioEnable (z' q) (d' q) (i' q) post) := by
  apply A2TM.choose (p:=fun q => d' q < i' q) (nat_lt.comp (hd.pair hi)) hz
  cases post
  · exact hz
  · exact nplus hz (fast_const 1)

theorem ioCellCost_fast (hw : Fast w') : Fast (fun q => ioCellCost (w' q)) :=
  nplus (exactCost_fast hw) (nplus (sumFee_fast hw) (diffFee_fast hw))

theorem ioCellRows_fast (hN : Fast N') (hz : Fast z') (hw : Fast w') (hd : Fast d')
    (hi : Fast i') (post : Bool) (hj : TableBits J') (hy : TableBits Y') :
    TableRows (fun q => ioCellRows (N' q) (z' q) (w' q) (d' q) (i' q) post (J' q) (Y' q)) := by
  have he := nplus hN (exactCost_fast hw)
  have ht : TableBits (fun q => lowFlag (z' q) (exactAddr (N' q) (w' q))) :=
    fun {_} hr => lowFlag_fast hz (exactAddr_fast hN hw) hr
  intro k hk
  exact concat_fast (exactCost_fast hw)
    (exactRows_fast hN hw hj (fixedWord_fast hz hi) (ioEnable_fast hz hd hi post))
    (fun {_} hr => concat_fast (sumFee_fast hw) (sumRows_fast he hy ht)
      (diffRows_fast (nplus he (sumFee_fast hw)) hz hw hy ht) hr) hk

theorem ioCellWord_fast (hN : Fast N') (hw : Fast w') (down : Bool) :
    TableBits (fun q => ioCellWord (N' q) (w' q) down) := by
  have he := nplus hN (exactCost_fast hw)
  cases down
  · exact fun {_} hi => sumWord_fast he hi
  · exact fun {_} hi => diffWord_fast (nplus he (sumFee_fast hw)) hw hi

theorem ioHeader_fast (hD : Fast D') : Fast (fun q => ioHeader (D' q)) :=
  nplus (fast_const 2) (nplus (fast_const 1) (nprod (fast_const 7) (bits_small.binary.comp hD)))

theorem ioSkip_fast (hN : Fast N') (hD : Fast D') : Fast (fun q => ioSkip (N' q) (D' q)) :=
  nplus (nplus hN (fast_const 2)) (nprod (fast_const 7) (bits_small.binary.comp hD))

theorem ioScanCost_fast (hn : Fast n') (hD : Fast D') :
    Fast (fun q => ioScanCost (n' q) (D' q)) :=
  nplus (ioHeader_fast hD) (nprod (ioCellCost_fast (bandBits_fast hn hD))
    (nplus hD (fast_const 3)))

theorem ioCellBase_fast (hN : Fast N') (hn : Fast n') (hD : Fast D') (hi : Fast i') :
    Fast (fun q => ioCellBase (N' q) (n' q) (D' q) (i' q)) :=
  nplus (nplus hN (ioHeader_fast hD)) (nprod (ioCellCost_fast (bandBits_fast hn hD)) hi)

theorem ioScanRows_fast (hN : Fast N') (hn : Fast n') (hD : Fast D') (hd : Fast d')
    (ha : Fast a') (hb : Fast b') (post : Bool) :
    TableRows (fun q => ioScanRows (N' q) (n' q) (D' q) (d' q) (a' q) (b' q) post) := by
  have hx : TableBits (fun q i => b' q+i) := fun {_} hi => nplus hb hi
  have hw := bandBits_fast hn hD
  intro i hi
  apply concat_fast (ioHeader_fast hD) _ _ hi
  · intro k hk
    exact concat_fast (fast_const 2) firstPair_fast
      (compare_fast (nplus hN (fast_const 2)) (fixedWord_fast hN hd) hx) hk
  · intro k hk
    apply tile_fast (ioCellCost_fast hw) hk
    intro a b hu hv
    exact ioCellRows_fast (ioCellBase_fast hN hn hD hu) hN hw hd hu post
      (zeroHigh_fast hN (bits_small.binary.comp hD) hx) (wordAt_fast ha hw hu) hv

theorem ioScanTop_fast (hN : Fast N') (hn : Fast n') (hD : Fast D') (down : Bool) :
    TableBits (fun q => ioScanTop (N' q) (n' q) (D' q) down) :=
  interleave_fast (bandBits_fast hn hD) (fun {_} hi => ioCellWord_fast
    (ioCellBase_fast hN hn hD hi) (bandBits_fast hn hD) down)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Ports TM
section

/-! # Uniform addressing for padding and the untouched GT bands -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open NandCompiler (ket join)
open BitCircuit (code)
open LabelConversion (Packed)
variable {n D d t j r w z N a b : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ → ℕ} {B C J Y : ℕ → ℕ}
variable {post down : Bool}
variable {n' D' d' t' w' z' N' a' b' i' : ℕ → ℕ} {J' Y' : ℕ → ℕ → ℕ}

theorem ioRackWidth_fast (hn : Fast n') (hD : Fast D') (hd : Fast d') :
    Fast (fun q => rackWidth (n' q) (D' q) (d' q)) :=
  nplus (levelsSize_fast hn hD hd) (bits_small.binary.comp hD)

theorem ioStageSpan_fast (hn : Fast n') (hD : Fast D') (hd : Fast d') (ht : Fast t') :
    Fast (fun q => stageSpan (n' q) (D' q) (d' q) (t' q)) :=
  nplus (bandSize_fast hn hD) (nplus (rotationSpan_fast hn hD hd ht) (fast_const 3))

theorem stageIOWidth_fast (hn : Fast n') (hD : Fast D') (hd : Fast d') (ht : Fast t') :
    Fast (fun q => stageIOWidth (n' q) (D' q) (d' q) (t' q)) :=
  nplus (nplus (nplus (ioRackWidth_fast hn hD (nplus hd (fast_const 1)))
    (ioStageSpan_fast hn hD hd ht)) (ioScanCost_fast hn hD)) (fast_const 1)

theorem ioMiddle_fast (hN : Fast N') (hn : Fast n') (hD : Fast D') (hd : Fast d') :
    TableBits (fun q => ioMiddle (N' q) (n' q) (D' q) (d' q)) := by
  intro k hk
  apply interleave_fast (bandBits_fast hn hD) _ hk
  intro i hi j hj
  unfold ioMiddleBus
  simp only [ite_apply]
  exact fast_if_eq (z:=0) hd (fixedWord_fast hN (fast_const 0) hj)
    (wordAt_fast (levelsSize_fast hn hD (nat_sub.comp (hd.pair (fast_const 1))))
      (bandBits_fast hn hD) hi hj)

theorem ioChannelBase_fast (hn : Fast n') (hD : Fast D') (hd : Fast d') :
    Fast (fun q => ioChannelBase (n' q) (D' q) (d' q)) :=
  nplus (nplus (bandSize_fast hn hD) (levelsSize_fast hn hD hd))
    (controlWidth_fast hd (bandBits_fast hn hD))

theorem ioRegister_fast (hN : Fast N') (hn : Fast n') (hD : Fast D') (hd : Fast d') (hb : Fast b') :
    TableBits (fun q => ioRegister (N' q) (n' q) (D' q) (d' q) (b' q)) := by
  have hw := bandBits_fast hn hD
  have hc := controlWidth_fast hd hw
  intro k hk
  exact zeroHigh_fast hN (nplus hc (bits_small.binary.comp hD))
    (joinAt_fast (B:=fun q i => b' q + i) hc
      (joinAt_fast (upperWidth_fast hd hw) (ioScanTop_fast hN hn hD true)
        (ioMiddle_fast hN hn hD hd)) (fun {_} hi => nplus hb hi)) hk

theorem ioForwardPorts_fast (hN : Fast N') (hn : Fast n') (hD : Fast D') (hd : Fast d')
    (ht : Fast t') :
    TableBits (fun q => ioForwardPorts (N' q) (n' q) (D' q) (d' q) (t' q)) := by
  intro k hk
  exact joinAt_fast (bandSize_fast hn hD) (ioScanTop_fast hN hn hD true)
    (joinAt_fast (rotationSpan_fast hn hD hd ht)
      (joinAt_fast (A:=fun _ => id) (levelsSize_fast hn hD hd) (fun {_} hi => hi)
        (ioRegister_fast hN hn hD hd (levelsSize_fast hn hD (nplus hd (fast_const 1)))))
      (lowFlag_fast hN (ioSkip_fast hN hD))) hk

theorem ioReversePorts_fast (hN : Fast N') (hn : Fast n') (hD : Fast D') (hd : Fast d') :
    TableBits (fun q => ioReversePorts (N' q) (n' q) (D' q) (d' q)) := by
  intro k hk
  exact joinAt_fast (B:=fun q i => ioChannelBase (n' q) (D' q) (d' q) + i)
    (levelsSize_fast hn hD (nplus hd (fast_const 1)))
    (joinAt_fast (A:=fun q i => bandSize (n' q) (D' q) + i) (levelsSize_fast hn hD hd)
      (fun {_} hi => nplus (bandSize_fast hn hD) hi) (ioScanTop_fast hN hn hD false))
    (fun {_} hi => nplus (ioChannelBase_fast hn hD hd) hi) hk

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Print
section

/-! # A single uniform machine for each direction of the level conversion -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open NandCompiler (ket join)
open BitCircuit (code)
open LabelConversion (Packed)
variable {n D d t j r w z N a b : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ → ℕ} {B C J Y : ℕ → ℕ}
variable {post down : Bool}
variable {n' D' d' t' w' z' N' a' b' i' : ℕ → ℕ} {J' Y' : ℕ → ℕ → ℕ}

theorem stagePrep_print (hn : Fast n') (hD : Fast D') (hd : Fast d') (ht : Fast t')
    (hlt : ∀ q, d' q < D' q) (post : Bool) :
    Uniform parameters (fun q => stageIOWidth (n' q) (D' q) (d' q) (t' q))
      (fun q => stagePrep (n' q) (D' q) (d' q) (t' q) post) := by
  have h₁ := ioRackWidth_fast hn hD (nplus hd (fast_const 1))
  have h₂ := ioStageSpan_fast hn hD hd ht
  have a := hn.comp TMPair.unpair.fst
  have b := hD.comp TMPair.unpair.fst
  have c := hd.comp TMPair.unpair.fst
  have u := ht.comp TMPair.unpair.fst
  have h₃ := h₁.comp TMPair.unpair.fst
  have h₄ := h₂.comp TMPair.unpair.fst
  simp only [stagePrep,dif_pos (hlt _)]
  exact wireBridge_print
    (r:=fun q => ioForward (n' q) (D' q) (d' q) (t' q) (hlt q).le post)
    (s:=fun q => ioReverse (n' q) (D' q) (d' q) (t' q) post)
    h₁ h₂ (ioScanCost_fast hn hD) (stageIOWidth_fast hn hD hd ht)
    ⟨ioScanRows_fast h₃ a b c (levelsSize_fast a b c)
      (levelsSize_fast a b (nplus c (fast_const 1))) post,ioForwardPorts_fast h₃ a b c u⟩
    ⟨ioScanRows_fast h₄ a b c (fast_const 0) (ioChannelBase_fast a b c) post,
      ioReversePorts_fast h₄ a b c⟩
    (fun _ => ioRack_pos _ _ _) (fun _ => ioStage_pos _ _ _ _) (fun _ => ioBridge_fit _ _ _ _)

end FourierSchur.SmallUniform

end
end
