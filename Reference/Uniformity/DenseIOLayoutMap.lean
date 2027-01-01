import Reference.Uniformity.BranchSignTM
import Reference.Uniformity.GridOffset
import Reference.Uniformity.AlphabetSupport
import Reference.QueryCircuits.QueryCapacityPackBase
import Reference.Interactions.ApproximateDesigns
set_option Elab.async true

-- Small Uniform Chronology Dense IO Layout Map
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Function.Injective (streamWire hs hw) := by sorry

def streamEquiv (hs : L+off+b≤M) (hw : L+b≤W) : Model.Layout (M+W) W M :=
  Equiv.ofBijective (streamWire hs hw)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨streamWire_injective hs hw,
      by simp [Nat.add_comm]⟩)

theorem streamRoom (D : ℕ) (i : Fin n) :
    levelsSize n D D+bits D*i.val+bits D ≤ denseSpan n D := by sorry

def streamLayout (D : ℕ) (i : Fin n) (hw : rackWidth n D D ≤ W) :
    Model.Layout (denseSpan n D+W) W (denseSpan n D) :=
  streamEquiv (streamRoom D i) hw

theorem streamLayout_active (D : ℕ) (i : Fin n) (hw : rackWidth n D D ≤ W) (j : Fin W) :
    (streamLayout D i hw (.inl j)).val =
      streamActive (levelsSize n D D) (bits D) (bits D*i.val) (denseSpan n D) j.val := by sorry

theorem streamLayout_passive (D : ℕ) (i : Fin n) (hw : rackWidth n D D ≤ W)
    (j : Fin (denseSpan n D)) :
    (streamLayout D i hw (.inr j)).val =
      streamPassive (levelsSize n D D) (bits D) (bits D*i.val) (denseSpan n D) j.val := by sorry

def streamRest (D : ℕ) (i : Fin n) (z : Fin n → ℕ) : Bits (denseSpan n D) :=
  join (zeros (levelsSize n D D))
    (SchurCode.pack (fun j => if j=i then zeros (bits D) else channelBand D (z j)))

theorem streamRest_eq (D : ℕ) (i : Fin n) {z z' : Fin n → ℕ}
    (he : ∀ j, j ≠ i → z j = z' j) :
    streamRest D i z = streamRest D i z' := by sorry

theorem stream_place_length (D : ℕ) (i : Fin n) (hw : rackWidth n D D ≤ W) (F : Circuit W) :
    (place (streamLayout D i hw) F).length = F.length := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Dense IO Slot
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Reach.zeroFill N (join x y) j = x i := by sorry

theorem streamPad_right (x : Bits L) (y : Bits b) (j : Fin N) (i : Fin b) (h : j.val=L+i.val) :
    Reach.zeroFill N (join x y) j = y i := by sorry

theorem streamPad_tail (x : Bits L) (j : Fin N) (h : L≤j.val) :
    Reach.zeroFill N x j = false := by sorry

theorem streamPad_active (x : Bits L) (z : Fin n → Bits b) (i : Fin n)
    (j : Fin W) (t : Fin N)
    (he : t.val = streamActive L b (b*i.val) (L+n*b) j.val) :
    Reach.zeroFill W (join x (z i)) j =
      Reach.zeroFill N (join x (SchurCode.pack z)) t := by sorry

theorem streamPad_passive_channel (x : Bits L) (z : Fin n → Bits b) (i k : Fin n)
    (a : Fin b) (t : Fin N)
    (he : t.val = streamPassive L b (b*i.val) (L+n*b) (L+(a.val+b*k.val))) :
    (if k=i then zeros b else z k) a =
      Reach.zeroFill N (join x (SchurCode.pack z)) t := by sorry

theorem streamPad_passive (x : Bits L) (z : Fin n → Bits b) (i : Fin n)
    (j : Fin (L+n*b)) (t : Fin N)
    (he : t.val = streamPassive L b (b*i.val) (L+n*b) j.val) :
    join (zeros L) (SchurCode.pack (fun k => if k=i then zeros b else z k)) j =
      Reach.zeroFill N (join x (SchurCode.pack z)) t := by sorry

theorem stream_slot (i : Fin n) (hw : rackWidth n D D ≤ W) (X : ℕ → ℕ → ℕ) (z : Fin n → ℕ) :
    slot (streamLayout D i hw) (streamRest D i z) (basisPad W (rackWord n D D X (z i))) =
      basisPad (denseSpan n D+W) (streamWord n D X z) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Function.Injective (cosetPairWire hi hw) := by sorry

theorem cosetPairRoom (w : ℕ) (i : Fin n) : w*i.val+w≤n*w := by sorry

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
      Reach.zeroFill m (join (SchurCode.pack x) (SchurCode.pack y)) t := by sorry

theorem cosetPairOther {i k : Fin n} (h : k≠i) (a : Fin w) :
    ¬ (w*i.val ≤ a.val+w*k.val ∧ a.val+w*k.val < w*i.val+w) := by sorry

theorem cosetPairPassive_at (x y : Fin n → Bits w) (i : Fin n) (j : Fin (n*w+n*w)) (t : Fin m)
    (he : t.val = cosetPairPassive w (w*i.val) (n*w) j.val) :
    cosetPairRest i x y j = Reach.zeroFill m (join (SchurCode.pack x) (SchurCode.pack y)) t := by sorry

theorem cosetPair_slot (i : Fin n) (hw : w+w≤N) (x y : Fin n → Bits w) :
    slot (cosetPairLayout i hw) (cosetPairRest i x y) (basisPad N (join (x i) (y i))) =
      basisPad (n*w+n*w+N) (join (SchurCode.pack x) (SchurCode.pack y)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Batch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem cosetParallelSite_eq (i : Fin (2^w)) : cosetParallelSite w i.val = i := by sorry

def cosetSingle (hw : w+w≤N) (U : Circuit N) (i : ℕ) : Circuit (cosetParallelWidth w N) :=
  place (cosetPairLayout (cosetParallelSite w i) hw) U
def cosetParallel (hw : w+w≤N) (U : Circuit N) (k : ℕ) : Circuit (cosetParallelWidth w N) :=
  rowRange (cosetSingle hw U) k

theorem cosetParallel_next (hw : w+w≤N) (U : Circuit N) (i : Fin (2^w)) :
    cosetParallel hw U (i.val+1) = cosetParallel hw U i.val ++ place (cosetPairLayout i hw) U := by sorry

theorem cosetParallel_length (hw : w+w≤N) (U : Circuit N) (k : ℕ) :
    (cosetParallel hw U k).length = k*U.length := by sorry

def cosetParallelAddress (p : ℕ × ℕ × ℕ) := cosetPairActive p.1 p.2.1 p.2.2

theorem cosetParallelAddress_fast :
    Fast (fun t : (ℕ × ℕ × ℕ) × ℕ => cosetParallelAddress t.1 t.2) := by sorry

theorem cosetParallelWidth_fast (hf : Fast f) (hk : Fast (fun q => 2^f q)) (hh : Fast h) :
    Fast (fun q => cosetParallelWidth (f q) (h q)) := by sorry

theorem cosetSingle_print {U : ∀ q, Circuit (h q)}
    (hf : Fast f) (hk : Fast (fun q => 2^f q)) (hh : Fast h) (hi : Fast g)
    (hw : ∀ q, f q + f q ≤ h q) (hu : Uniform parameters h U) :
    Uniform parameters (fun q => cosetParallelWidth (f q) (h q))
      (fun q => cosetSingle (hw q) (U q) (g q)) := by sorry

theorem cosetParallel_print {U : ∀ q, Circuit (h q)}
    (hf : Fast f) (hk : Fast (fun q => 2^f q)) (hh : Fast h) (hw : ∀ q, f q + f q ≤ h q)
    (hl : ∀ q, 0<(U q).length)
    (hu : Uniform parameters (fun q : ℕ => h q.unpair.1) (fun q => U q.unpair.1)) :
    Uniform parameters (fun q => cosetParallelWidth (f q) (h q))
      (fun q => cosetParallel (hw q) (U q) (2^f q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Choices
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖WithLp.toLp 2 (fun _ : I => amp I)‖ = 1 := by sorry

theorem cosetAmp_eq {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) :
    amp I = amp J := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Choice Slot
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem cosetBit_zero (w : ℕ) : cosetBit (0:RoutingRecord.Word w) = zeros w := by sorry

theorem cosetVector_zero (w : ℕ) :
    cosetVector (fun _ : RoutingRecord.Word w => 0) = zeros (2^w*w) := by sorry

theorem cosetAppendZero (N : ℕ) (x : Bits n) (m : ℕ) :
    basisPad N (join x (zeros m)) = basisPad N x := by sorry

def cosetWitness (x : Fisher.Vec w) (i : RoutingRecord.Word w) (y : cosetPrefix x i.val) :=
  cosetPairRest i (fun j => cosetBit (x j)) (fun j => cosetBit (y.val j))

theorem cosetWitness_inj (x : Fisher.Vec w) (i : RoutingRecord.Word w) :
    Function.Injective (cosetWitness x i) := by sorry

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
      basisPad (cosetParallelWidth w N) (cosetDistanceWord x y.val) := by sorry

theorem cosetWitness_target (hw : w+w≤N) (x : Fisher.Vec w) (i : RoutingRecord.Word w)
    (y : cosetPrefix x i.val) (a : cosetChoice (x i)) :
    slot (cosetPairLayout i hw) (cosetWitness x i y)
      (basisPad N (join (cosetBit (x i)) (cosetBit a.val))) =
    basisPad (cosetParallelWidth w N) (cosetDistanceWord x (cosetAdjoin x i (y,a)).val) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Front Partial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    cosetPartial N x 0 = basisPad (cosetParallelWidth w N) (cosetVector x) := by sorry

theorem cosetPartial_source (hw : w+w≤N) (x : Fisher.Vec w) (i : RoutingRecord.Word w) :
    cosetPartial N x i.val =
      ∑ y : cosetPrefix x i.val, (amp (cosetPrefix x i.val)) •
        slot (cosetPairLayout i hw) (cosetWitness x i y) (cosetWordSource N (x i)) := by sorry

theorem cosetPartial_target (hw : w+w≤N) (x : Fisher.Vec w) (i : RoutingRecord.Word w) :
    cosetPartial N x (i.val+1) =
      ∑ y : cosetPrefix x i.val, (amp (cosetPrefix x i.val)) •
        slot (cosetPairLayout i hw) (cosetWitness x i y) (cosetWordTarget N (x i)) := by sorry

def CosetDigitAction (w q : ℕ) (U : Circuit N) : Prop :=
  ∀ x : RoutingRecord.Word w, ‖run U (cosetWordSource N x) - cosetWordTarget N x‖ ≤ 1 / (q:ℝ)

theorem cosetPartial_step (hw : w+w≤N) {U : Circuit N} (hu : CosetDigitAction w q U)
    (x : Fisher.Vec w) (i : RoutingRecord.Word w) :
    ‖run (place (cosetPairLayout i hw) U) (cosetPartial N x i.val) -
      cosetPartial N x (i.val+1)‖ ≤ 1/(q:ℝ) := by sorry

theorem cosetParallel_run (hw : w+w≤N) {U : Circuit N} (hu : CosetDigitAction w q U)
    (x : Fisher.Vec w) (hk : k ≤ 2^w) :
    ‖run (cosetParallel hw U k) (basisPad (cosetParallelWidth w N) (cosetVector x)) -
      cosetPartial N x k‖ ≤ (k:ℝ) * (1/(q:ℝ)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (hb : Available n k w B) : Live n (4*w*k) (fsKeepRows n w F A B) := by sorry

def fsJoinRows (n m k a w : ℕ) (X Y A B : DataBank) :=
  concatAt (ledgerJoinSize m k a w) (ledgerJoinRows n m k a w X Y A)
    (fsKeepRows (n+ledgerJoinSize m k a w) w
      (ledgerJoinFlag n m k a w) (ledgerJoinBank n m k a w X Y A) B)

theorem fsJoin_safe (hp : ReadyRows n a w m X Y) (hq : Available n k a A)
    (hb : Available n k w B) :
    Live n (ledgerExactSize m k a w) (fsJoinRows n m k a w X Y A B) := by sorry

def fsApply (p : Updates a w m) (q : Queries a k) (y : Fin k → Word w) (i : Fin k) :=
  if (LabelRankJoin.lookup (p,q) i).1 then (LabelRankJoin.lookup (p,q) i).2 else y i

theorem fsJoin_action (hp : RecordInputs v p X Y) (hq : WordBank v A q) (hb : WordBank v B y)
    (h : Runs n (ledgerExactSize m k a w) (fsJoinRows n m k a w X Y A B) v) :
    WordBank v (ledgerExactBank n m k a w) (fsApply p q y) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Tags
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (fsKey a x).val = field w a x.val := by sorry

theorem fsKey_inj {x y : Word w} (ha : a<2^(w+1)) (hb : b<2^(w+1))
    (hh : fsKey a x = fsKey b y) : a=b ∧ x=y := by sorry

def fsTag (w z : ℕ) (F : ℕ → ℕ) (X : DataBank) (i : ℕ) :=
  joinAt w (X i) (fixedWord z (F i))

def fsTags (F : ℕ → ℕ) (x : Fin m → Word w) (i : Fin m) := fsKey (F i.val) (x i)

def fsPrice (m w : ℕ) := ledgerExactSize m m (w+(w+1)) w
def fsRows (n m w z : ℕ) (F G : ℕ → ℕ) (X Y A : DataBank) :=
  fsJoinRows n m m (w+(w+1)) w (fsTag w z F X) Y (fsTag w z G A) A
def fsBank (n m w : ℕ) := ledgerExactBank n m m (w+(w+1)) w

theorem fsBefore (n m w : ℕ) : Available (n+fsPrice m w) m w (fsBank n m w) := by sorry

theorem fsTag_safe (hz : z+2≤n) (hx : Available n m w X) (F : ℕ → ℕ) :
    Available n m (w+(w+1)) (fsTag w z F X) := by sorry

theorem fsSafe (hz : z+2≤n) (hx : Available n m w X) (hy : Available n m w Y)
    (ha : Available n m w A) (F G : ℕ → ℕ) :
    Live n (fsPrice m w) (fsRows n m w z F G X Y A) := by sorry

theorem fsTag_read (hz : FixedPair v z) (hx : WordBank v X x)
    (hf : ∀ i : Fin m, F i.val<2^(w+1)) :
    WordBank v (fsTag w z F X) (fsTags F x) := by sorry

theorem fsAction {ans : Fin m → Word w} (hz : FixedPair v z)
    (hx : WordBank v X x) (hy : WordBank v Y y) (hq : WordBank v A q)
    (hf : ∀ i : Fin m, F i.val<2^(w+1)) (hg : ∀ i : Fin m, G i.val<2^(w+1))
    (hit : ∀ i j : Fin m, F j.val=G i.val → x j=q i → y j=ans i)
    (miss : ∀ i : Fin m, (∀ j : Fin m, F j.val=G i.val → x j≠q i) → q i=ans i)
    (h : Runs n (fsPrice m w) (fsRows n m w z F G X Y A) v) :
    WordBank v (fsBank n m w) ans := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Blocks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem fsBase_le (d i : ℕ) : fsBase d i ≤ i := by sorry

theorem fsBase_lt (d i : ℕ) : i < fsBase d i + 2^d := by sorry

theorem fsBase_fit (hd : d≤w) (hi : i<2^w) : fsBase d i + 2^d ≤ 2^w := by sorry

theorem fsBase_eq (h : 2^d ∣ a) (hl : a≤ i) (hr : i<a+2^d) : fsBase d i = a := by sorry

theorem fsBase_multiple (d i : ℕ) : 2^d ∣ fsBase d i := by sorry

theorem fsLeft_multiple (d i : ℕ) : 2^d ∣ fsLeft d i := by sorry

theorem fsRight_multiple (d i : ℕ) : 2^d ∣ fsRight d i := by sorry

theorem fsRight_fit (hd : d<w) (hi : i<2^w) : fsRight d i + 2^d ≤ 2^w := by sorry

theorem fsRight_gt (d i : ℕ) : i < fsRight d i + 2^d := by sorry

theorem fsBase_left (hi : i < fsRight d i) : fsBase d i = fsLeft d i := by sorry

theorem fsBase_right (hi : fsRight d i ≤ i) : fsBase d i = fsRight d i := by sorry

theorem fsBase_zero (i : ℕ) : fsBase 0 i = i := by sorry

theorem fsBase_top (hi : i<2^w) : fsBase w i = 0 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem fsSite_left (i : Word w) : fsSite w (Fin.castAdd (2^w) i).val = i.val := by sorry

theorem fsSite_right (i : Word w) : fsSite w (Fin.natAdd (2^w) i).val = i.val := by sorry

theorem fsSite_lt (i : Fin (fsDual w)) : fsSite w i.val < 2^w := by sorry

theorem fsKeys_left (y : Vec w) (i : Word w) : fsKeys y (Fin.castAdd (2^w) i) = i := by sorry

theorem fsKeys_right (y : Vec w) (i : Word w) : fsKeys y (Fin.natAdd (2^w) i) = y i := by sorry

theorem fsResult_zero (y : Vec w) : fsResult y 0 = Fin.append y (id : Vec w) := by sorry

theorem fsResult_top (y : Vec w) (i : Word w) :
    fsResult y w (Fin.castAdd (2^w) i) = fsMap y i := by sorry

theorem fsSlice_zero (y : Vec w) : fsSlice y 0 = y := by sorry

theorem fsSlice_top (y : Vec w) : fsSlice y w = fsMap y := by sorry

theorem fs_miss_product (y : Vec w) (x : Word w)
    (ha : 2^d ∣ a) (hl : a+2^d≤2^w)
    (hn : ∀ j : Fin (fsDual w), fsBase d (fsSite w j.val)=a → fsKeys y j≠x) :
    x = Fisher.block y a (2^d) x := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Merge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live n (fsUnitPrice w) (fsProductRows n w z d F X Y A) := by sorry

theorem fsBase_fits (w d : ℕ) (i : Fin (fsDual w)) :
    fsTagBase w d i.val < 2^(w+1) := by sorry

theorem fsProduct_action {F : ℕ → ℕ} {q : Fin (fsDual w) → Word w}
    (hz : FixedPair v z) (hx : WordBank v X (fsKeys y))
    (hy : WordBank v Y (fsResult y d)) (ha : WordBank v A q)
    (hf : ∀ i<2^w, 2^d ∣ F i) (hg : ∀ i<2^w, F i + 2^d ≤ 2^w)
    (h : Runs n (fsUnitPrice w) (fsProductRows n w z d F X Y A) v) :
    WordBank v (fsBank n (fsDual w) w)
      (fun i => Fisher.block y (F (fsSite w i.val)) (2^d) (q i)) := by sorry

def fsMergePrice (w : ℕ) := fsUnitPrice w + fsUnitPrice w
def fsMergeRows (n w z d : ℕ) (X Y : DataBank) :=
  concatAt (fsUnitPrice w) (fsProductRows n w z d (fsLeft d) X Y X)
    (fsProductRows (n+fsUnitPrice w) w z d (fsRight d) X Y
      (fsBank n (fsDual w) w))
def fsMergeBank (n w : ℕ) := fsBank (n+fsUnitPrice w) (fsDual w) w

theorem fsMerge_safe (hz : z+2≤n) (hx : Available n (fsDual w) w X)
    (hy : Available n (fsDual w) w Y) (d : ℕ) :
    Live n (fsMergePrice w) (fsMergeRows n w z d X Y) := by sorry

theorem fsMerge_before (n w : ℕ) :
    Available (n+fsMergePrice w) (fsDual w) w (fsMergeBank n w) := by sorry

theorem fsMerge_action (hd : d<w) (hz : FixedPair v z) (hx : WordBank v X (fsKeys y))
    (hy : WordBank v Y (fsResult y d))
    (h : Runs n (fsMergePrice w) (fsMergeRows n w z d X Y) v) :
    WordBank v (fsMergeBank n w) (fsResult y (d+1)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Chain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    fsLayer n s X Z (i+1) = Z (n+s*i) := by sorry

theorem fsLayer_before (hx : Available n m w X)
    (hz : ∀ a, Available (a+s) m w (Z a)) (i : ℕ) :
    Available (n+s*i) m w (fsLayer n s X Z i) := by sorry

theorem fsChain_safe (hx : Available n m w X)
    (hz : ∀ a, Available (a+s) m w (Z a))
    (hp : ∀ i<k, ∀ a, n≤a → ∀ B, Available a m w B → Live a s (P i a B)) :
    Live n (s*k) (fsChain n s X Z P) := by sorry

theorem fsChain_action (D : ℕ → Fin m → Word w)
    (hx : WordBank v X (D 0))
    (hp : ∀ i<k, ∀ a B, WordBank v B (D i) →
      Runs a s (P i a B) v → WordBank v (Z a) (D (i+1)))
    (h : Runs n (s*k) (fsChain n s X Z P) v) :
    WordBank v (fsLayer n s X Z k) (D k) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Forward
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem fsIndices_safe (hz : z+2≤n) (w : ℕ) : Available n (2^w) w (fsIndices z) := by sorry

theorem fsIndices_read (hz : FixedPair v z) (w : ℕ) :
    WordBank v (fsIndices z) (id : Vec w) := by sorry

theorem fsMix_read {a b : Vec w} (ha : WordBank v X a) (hb : WordBank v Y b) :
    WordBank v (mixBanks (2^w) X Y) (Fin.append a b) := by sorry

theorem fsFwd_safe (hz : z+2≤n) (hy : Available n (2^w) w Y) :
    Live n (fsFwdPrice w) (fsFwd n w z Y) := by sorry

theorem fsFwd_before (hz : z+2≤n) (hy : Available n (2^w) w Y) :
    Available (n+fsFwdPrice w) (2^w) w (fsFwdBank n w z Y) := by sorry

theorem fsFwd_action (hz : FixedPair v z) (hy : WordBank v Y y)
    (h : Runs n (fsFwdPrice w) (fsFwd n w z Y) v) :
    WordBank v (fsFwdBank n w z Y) (fsMap y) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Jump
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    fsRight d j = fsRight d i ∧ fsRight d i ≤ j := by sorry

theorem fs_low (y : Vec w) (hy : Valid y) (i : Word w) (hi : i.val<fsRight d i.val) :
    (fsSlice y d i).val < fsRight d i.val := by sorry

theorem fs_right_value (y : Vec w) (hy : Valid y) (i : Word w)
    (hi : fsRight d i.val ≤ i.val) : fsSlice y (d+1) i = fsSlice y d i := by sorry

theorem fs_left_value (y : Vec w) (hy : Valid y) (hd : d<w) (i : Word w)
    (hi : i.val<fsRight d i.val) :
    (Fisher.step y (fsRight d i.val) d)^[2^w] (fsSlice y (d+1) i) = fsSlice y d i := by sorry

def fsJump (y : Vec w) (d j : ℕ) (i : Word w) :=
  if i.val<fsRight d i.val then fsSlice y (d+1) i else
    (Fisher.step y (fsRight d i.val) d)^[2^j] i

theorem fsJump_zero (y : Vec w) (hy : Valid y) (d : ℕ) :
    fsJump y d 0 = fsSlice y (d+1) := by sorry

theorem fsJump_hit (y : Vec w) (j : ℕ) (r : Word w)
    (hr : fsBase d r.val = fsRight d i) :
    fsJump y d j r = (Fisher.step y (fsRight d i) d)^[2^j] r := by sorry

theorem fsJump_miss (y : Vec w) (j : ℕ) (q : Word w)
    (hn : ∀ r : Word w, fsBase d r.val = fsRight d i → r ≠ q) :
    q = (Fisher.step y (fsRight d i) d)^[2^j] q := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Batch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live n (fsJumpPrice w) (fsJumpRows n w z d last Y A) := by sorry

theorem fsUse_fit (hd : d<w) (last : Bool) (i : Word w) :
    fsUse w d last i.val < 2^(w+1) := by sorry

theorem fsUse_cases (w d i : ℕ) (last : Bool) :
    fsUse w d last i = 2^w ∨ fsUse w d last i = fsRight d i := by sorry

def fsBatch (y : Vec w) (d j : ℕ) (last : Bool) (q : Vec w) (i : Word w) :=
  if fsUse w d last i.val = 2^w then q i else
    (Fisher.step y (fsRight d i.val) d)^[2^j] (q i)

theorem fsBatch_action {last : Bool} {q : Vec w} (hd : d<w)
    (hz : FixedPair v z) (hy : WordBank v Y (fsJump y d j)) (hq : WordBank v A q)
    (h : Runs n (fsJumpPrice w) (fsJumpRows n w z d last Y A) v) :
    WordBank v (fsJumpBank n w) (fsBatch y d j last q) := by sorry

theorem fsBatch_double (y : Vec w) (hd : d<w) (j : ℕ) :
    fsBatch y d j false (fsJump y d j) = fsJump y d (j+1) := by sorry

theorem fsBatch_last (y : Vec w) (hy : Valid y) (hd : d<w) :
    fsBatch y d w true (fsSlice y (d+1)) = fsSlice y d := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Inverse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live n (fsSplitPrice w) (fsSplitRows n w z d Y) := by sorry

theorem fsSplit_before (n w : ℕ) :
    Available (n+fsSplitPrice w) (2^w) w (fsSplitBank n w) := by sorry

theorem fsSplit_action (hV : Valid y) (hd : d<w)
    (hz : FixedPair v z) (hy : WordBank v Y (fsSlice y (d+1)))
    (h : Runs n (fsSplitPrice w) (fsSplitRows n w z d Y) v) :
    WordBank v (fsSplitBank n w) (fsSlice y d) := by sorry

def fsInvPrice (w : ℕ) := fsSplitPrice w * w
def fsInvRows (n w z : ℕ) (Y : DataBank) :=
  fsChain n (fsSplitPrice w) Y (fun a => fsSplitBank a w)
    (fun i a => fsSplitRows a w z (w-i-1))
def fsInvBank (n w : ℕ) (Y : DataBank) :=
  fsLayer n (fsSplitPrice w) Y (fun a => fsSplitBank a w) w

theorem fsInv_safe (hz : z+2≤n) (hy : Available n (2^w) w Y) :
    Live n (fsInvPrice w) (fsInvRows n w z Y) := by sorry

theorem fsInv_before (hy : Available n (2^w) w Y) :
    Available (n+fsInvPrice w) (2^w) w (fsInvBank n w Y) := by sorry

theorem fsInv_action (hV : Valid y) (hz : FixedPair v z) (hy : WordBank v Y (fsMap y))
    (h : Runs n (fsInvPrice w) (fsInvRows n w z Y) v) :
    WordBank v (fsInvBank n w Y) y := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Join TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    TableRows (fun q => fsKeepRows (l q) (e q) (H q) (S q) (T q)) := by sorry

theorem fsJoin_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) (he : Fast e) (hr : Fast r)
    (hS : BinaryBank S) (hT : BinaryBank T) (hR : BinaryBank R) (hU : BinaryBank U) :
    TableRows (fun q => fsJoinRows (l q) (f q) (g q) (e q) (r q) (S q) (T q) (R q) (U q)) := by sorry

theorem fsTag_fast (he : Fast e) (hr : Fast r) (hH : TableBits H) (hS : BinaryBank S) :
    BinaryBank (fun q => fsTag (e q) (r q) (H q) (S q)) := by sorry

theorem fsPrice_fast (hf : Fast f) (he : Fast e) :
    Fast (fun q => fsPrice (f q) (e q)) := by sorry

theorem fsRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hr : Fast r)
    (hH : TableBits H) (hJ : TableBits J)
    (hS : BinaryBank S) (hT : BinaryBank T) (hR : BinaryBank R) :
    TableRows (fun q => fsRows (l q) (f q) (e q) (r q) (H q) (J q) (S q) (T q) (R q)) := by sorry

theorem fsBank_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    BinaryBank (fun q => fsBank (l q) (f q) (e q)) := by sorry

variable {Z : ℕ → ℕ → DataBank} {P : ℕ → ℕ → ℕ → DataBank → ℕ → Step}

theorem fsLayer_fast (hl : Fast l) (hf : Fast f) (hS : BinaryBank S)
    (hZ : ∀ {a : ℕ → ℕ}, Fast a → BinaryBank (fun q => Z q (a q))) (he : Fast e) :
    BinaryBank (fun q => fsLayer (l q) (f q) (S q) (Z q) (e q)) := by sorry

theorem fsChain_fast (hl : Fast l) (hf : Fast f) (hS : BinaryBank S)
    (hZ : ∀ {a : ℕ → ℕ}, Fast a → BinaryBank (fun q => Z q (a q)))
    (hP : ∀ {i a : ℕ → ℕ} {B : ℕ → DataBank}, Fast i → Fast a → BinaryBank B →
      TableRows (fun q => P q (i q) (a q) (B q))) :
    TableRows (fun q => fsChain (l q) (f q) (S q) (Z q) (P q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => fsBase (e q) (f q)) := by sorry

theorem fsLeft_fast (hd : Small e) (hi : Fast f) :
    Fast (fun q => fsLeft (e q) (f q)) := by sorry

theorem fsRight_fast (hd : Small e) (hi : Fast f) :
    Fast (fun q => fsRight (e q) (f q)) := by sorry

theorem fsSite_fast (hw : Small g) (hi : Fast f) :
    Fast (fun q => fsSite (g q) (f q)) := by sorry

theorem fsUse_fast (hw : Small g) (hd : Small e) (last : Bool) :
    TableBits (fun q => fsUse (g q) (e q) last) := by sorry

theorem fsDual_fast (hw : Small g) : Fast (fun q => fsDual (g q)) := by sorry

theorem fsUnitPrice_fast (hw : Small g) : Fast (fun q => fsUnitPrice (g q)) := by sorry

theorem fsMergePrice_fast (hw : Small g) : Fast (fun q => fsMergePrice (g q)) := by sorry

theorem fsJumpPrice_fast (hw : Small g) : Fast (fun q => fsJumpPrice (g q)) := by sorry

theorem fsSplitPrice_fast (hw : Small g) : Fast (fun q => fsSplitPrice (g q)) := by sorry

theorem fsFwdPrice_fast (hw : Small g) : Fast (fun q => fsFwdPrice (g q)) := by sorry

theorem fsInvPrice_fast (hw : Small g) : Fast (fun q => fsInvPrice (g q)) := by sorry

theorem fsIndices_fast (hr : Fast r) : BinaryBank (fun q => fsIndices (r q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Forward TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (H q) (S q) (T q) (R q)) := by sorry

theorem fsMerge_fast (hl : Fast l) (hw : Small g) (hr : Fast r) (hd : Small e)
    (hS : BinaryBank S) (hT : BinaryBank T) :
    TableRows (fun q => fsMergeRows (l q) (g q) (r q) (e q) (S q) (T q)) := by sorry

theorem fsMergeBank_fast (hl : Fast l) (hw : Small g) :
    BinaryBank (fun q => fsMergeBank (l q) (g q)) := by sorry

theorem fsStart_fast (hw : Small g) (hr : Fast r) (hT : BinaryBank T) :
    BinaryBank (fun q => fsStart (r q) (g q) (T q)) := by sorry

theorem fsFwd_fast (hl : Fast l) (hw : Small g) (hr : Fast r) (hT : BinaryBank T) :
    TableRows (fun q => fsFwd (l q) (g q) (r q) (T q)) := by sorry

theorem fsFwdBank_fast (hl : Fast l) (hw : Small g) (hr : Fast r) (hT : BinaryBank T) :
    BinaryBank (fun q => fsFwdBank (l q) (g q) (r q) (T q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Inverse TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    TableRows (fun q => fsJumpRows (l q) (g q) (r q) (e q) last (S q) (T q)) := by sorry

theorem fsJumpBank_fast (hl : Fast l) (hw : Small g) :
    BinaryBank (fun q => fsJumpBank (l q) (g q)) := by sorry

theorem fsSplitBank_fast (hl : Fast l) (hw : Small g) :
    BinaryBank (fun q => fsSplitBank (l q) (g q)) := by sorry

theorem fsLastBank_fast (hl : Fast l) (hw : Small g) (hT : BinaryBank T) :
    BinaryBank (fun q => fsLayer (l q) (fsJumpPrice (g q)) (T q)
      (fun a => fsJumpBank a (g q)) (g q)) := by sorry

theorem fsSplitRows_fast (hl : Fast l) (hw : Small g) (hr : Fast r) (hd : Small e)
    (hT : BinaryBank T) :
    TableRows (fun q => fsSplitRows (l q) (g q) (r q) (e q) (T q)) := by sorry

theorem fsInv_fast (hl : Fast l) (hw : Small g) (hr : Fast r) (hT : BinaryBank T) :
    TableRows (fun q => fsInvRows (l q) (g q) (r q) (T q)) := by sorry

theorem fsInvBank_fast (hl : Fast l) (hw : Small g) (hT : BinaryBank T) :
    BinaryBank (fun q => fsInvBank (l q) (g q) (T q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Mirror
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live n (fsFlipFee w) (fsFlip n z w Y) := by sorry

theorem fsFlip_before (n w : ℕ) : Available (n+fsFlipFee w) (2^w) w (fsFlipped n w) := by sorry

theorem fsFlip_action (hV : Valid y) (hz : FixedPair v z) (hy : WordBank v Y y)
    (h : Runs n (fsFlipFee w) (fsFlip n z w Y) v) :
    WordBank v (fsFlipped n w) (Fisher.reflect y) := by sorry

theorem fsFlipFee_fast (hw : Small g) : Fast (fun q => fsFlipFee (g q)) := by sorry

theorem fsFlip_fast (hl : Fast l) (hr : Fast r) (hw : Small g) (hT : BinaryBank T) :
    TableRows (fun q => fsFlip (l q) (r q) (g q) (T q)) := by sorry

theorem fsFlipped_fast (hl : Fast l) (hw : Small g) :
    BinaryBank (fun q => fsFlipped (l q) (g q)) := by sorry

theorem fsVector_read (h : AtBits v z (cosetVector y)) :
    WordBank v (wordAt z w) y := by sorry

theorem fsVector_write (h : WordBank v X y) :
    Reads v (interleave w X) (cosetVector y) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse To
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem fsPair_pos (hw : 0<w) : 0<fsPair w := by sorry

theorem fsHeader_safe (w : ℕ) : Live (fsPair w) (fsPrefix w) (fsHeader w) := by sorry

theorem fsFirst_before (w : ℕ) :
    Available (fsOff w) (2^w) w (fsFirstOut w) := by sorry

theorem fsSecond_before (w : ℕ) :
    Available (fsOff w) (2^w) w (wordAt (fsSize w) w) := by sorry

theorem fsFixed_before (w : ℕ) : fsPair w+2 ≤ fsOff w := by sorry

theorem fsHeader_read (hV : Valid y) (hy : AtBits v 0 (cosetVector y))
    (h : Runs (fsPair w) (fsPrefix w) (fsHeader w) v) :
    FixedPair v (fsPair w) ∧ WordBank v (fsFirstOut w) (Fisher.reflect y) := by sorry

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
      (NandCompiler.join (cosetVector s) (cosetVector (fsMap (Fisher.reflect y)))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse From
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (NandCompiler.join (cosetVector (Fisher.reflect s)) (cosetVector y)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    2^w*w + 2^w*w ≤ fisherSparseWidth w := by sorry

theorem fisherSparse_eq (hw : 0<w) :
    fisherSparse w = codec (fsTo hw) (fsFrom hw) := by sorry

theorem fisherSparse_pair (hw : 0<w) {s y : Vec w} (hs : Valid s) (hy : Valid y) :
    run (fisherSparse w) (basisPad (fisherSparseWidth w)
      (join (cosetVector (Fisher.reflect s)) (cosetVector y))) =
    basisPad (fisherSparseWidth w)
      (join (cosetVector s) (cosetVector (fsMap (Fisher.reflect y)))) := by sorry

theorem fisherSparse_run (hw : 0<w) (s : Fisher.Labels w) (y : Fisher.Distances s.val) :
    run (fisherSparse w) (basisPad (fisherSparseWidth w)
      (join (cosetVector (Fisher.reflect s.val)) (cosetVector (fun i => (y i).val)))) =
    basisPad (fisherSparseWidth w) (join (cosetVector s.val)
      (cosetVector (fun i => (Fisher.permute s.val s.property y).val i))) := by sorry

theorem fisherSparse_reverse (hw : 0<w) (s : Fisher.Labels w) (y : Fisher.Distances s.val) :
    run (dagger (fisherSparse w)) (basisPad (fisherSparseWidth w)
      (join (cosetVector s.val) (cosetVector (fun i => (Fisher.permute s.val s.property y).val i)))) =
    basisPad (fisherSparseWidth w)
      (join (cosetVector (Fisher.reflect s.val)) (cosetVector (fun i => (y i).val))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem fsSize_fast (hw : Small g) : Fast (fun q => fsSize (g q)) := by sorry

theorem fsPair_fast (hw : Small g) : Fast (fun q => fsPair (g q)) := by sorry

theorem fsPrefix_fast (hw : Small g) : Fast (fun q => fsPrefix (g q)) := by sorry

theorem fsOff_fast (hw : Small g) : Fast (fun q => fsOff (g q)) := by sorry

theorem fsHeader_fast (hw : Small g) :
    TableRows (fun q => fsHeader (g q)) := by sorry

theorem fsFirstOut_fast (hw : Small g) :
    BinaryBank (fun q => fsFirstOut (g q)) := by sorry

theorem fsToPrice_fast (hw : Small g) : Fast (fun q => fsToPrice (g q)) := by sorry

theorem fsFromPrice_fast (hw : Small g) : Fast (fun q => fsFromPrice (g q)) := by sorry

theorem fsTo_print (hw : Small g) (hg : ∀ q, 0<g q) :
    BinaryPrinted (fun q => fsTo (hg q)) := by sorry

theorem fsFrom_print (hw : Small g) (hg : ∀ q, 0<g q) :
    BinaryPrinted (fun q => fsFrom (hg q)) := by sorry

theorem fisherSparseWidth_fast (hw : Small g) :
    Fast (fun q => fisherSparseWidth (g q)) := by sorry

theorem fisherSparse_print (hw : Small g) (hg : ∀ q, 0<g q) :
    Uniform parameters (fun q => fisherSparseWidth (g q)) (fun q => fisherSparse (g q)) := by sorry

theorem fisherSparse_reverse_print (hw : Small g) (hg : ∀ q, 0<g q) :
    Uniform parameters (fun q => fisherSparseWidth (g q)) (fun q => dagger (fisherSparse (g q))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Fisher Sparse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    fsPrice m w ≤ 23400*2^w*(w+1)^3 := by sorry

theorem fsInvPrice_le (w : ℕ) :
    fsInvPrice w ≤ 23400*2^w*(w+1)^5 := by sorry

theorem fsFwdPrice_le (w : ℕ) :
    fsFwdPrice w ≤ 46800*2^w*(w+1)^5 := by sorry

theorem fsShort_le (w : ℕ) :
    fsFlipFee w ≤ 21*2^w*(w+1)^5 ∧ fsPair w ≤ 2*2^w*(w+1)^5 := by sorry

theorem fisherSparse_bound (hw : 0<w) :
    (fisherSparse w).length ≤ 1000000*2^w*(w+1)^5 ∧
    fisherSparseWidth w ≤ 1000000*2^w*(w+1)^5 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Block Flow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (h : ∀ i, R.step (x i) (y i)) : R.step (∑ i,x i) (∑ i,y i) := by sorry

theorem weighted {α : Type} [Fintype α] {x y : α → Space n}
    (f : α → ℂ) (h : ∀ i, R.step (x i) (y i)) :
    R.step (∑ i,f i • x i) (∑ i,f i • y i) := by sorry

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
    (R.joinStep T).Implements (F++G) (δ+ε) := by sorry

def strict (F : Circuit n) : BlockFlow n where
  step x y := run F x=y
  zero := map_zero _
  add := fun h g => by rw [map_add,h,g]
  scale := fun α _ _ h => by rw [map_smul,h]
  norm := fun h => by rw [← h,LinearIsometryEquiv.norm_map]

theorem strict_ok (F : Circuit n) : (strict F).Implements F 0 := by sorry

theorem Implements.mono (hr : R.Implements F δ) (he : δ≤ε) : R.Implements F ε := by sorry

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
    (R.lift h).step (ReachPad h x) (ReachPad h y) := by sorry

theorem Implements.lift (hr : R.Implements F δ) (h : n≤N) :
    (R.lift h).Implements (widen h F) δ := by sorry

end BlockFlow

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Block Lanes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (R.lane e).step (slot e u x) (slot e u y) := by sorry

theorem Implements.lane (hr : R.Implements F δ) (hd : 0≤δ) (e : Model.Layout N n a) :
    (R.lane e).Implements (place e F) δ := by sorry

def beside (R : BlockFlow n) (m : ℕ) := R.lane (turn (flat m n))

theorem beside_step (u : Bits m) (h : R.step x y) :
    (R.beside m).step (slot (turn (flat m n)) u x) (slot (turn (flat m n)) u y) := by sorry

theorem Implements.beside (hr : R.Implements F δ) (hd : 0≤δ) (m : ℕ) :
    (R.beside m).Implements (carry m F) δ := by sorry

theorem lift_basis {u : Bits k} {v : Bits t} (h : n≤N) (hu : k≤n) (hv : t≤n)
    (hr : R.step (basisPad n u) (basisPad n v)) :
    (R.lift h).step (basisPad N u) (basisPad N v) := by sorry

theorem beside_basis {u : Bits k} {v : Bits t} (w : Bits m)
    (hr : R.step (basisPad n u) (basisPad n v)) :
    (R.beside m).step (basisPad (m+n) (join w u)) (basisPad (m+n) (join w v)) := by sorry

end BlockFlow

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Column Oper
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    columnSum x (f+g) = columnSum x f + columnSum x g := by sorry

theorem columnSum_scale (x : α → Space n) (c : ℂ) (f : α → ℂ) :
    columnSum x (c • f) = c • columnSum x f := by sorry

theorem columnSum_unit (x : α → Space n) (i : α) :
    columnSum x (fun j => if j=i then (1:ℂ) else 0) = x i := by sorry

theorem columnSum_zero (x : α → Space n) : columnSum x 0 = 0 := by sorry

omit [Fintype α] in
theorem realColumn_mul (A : Matrix β α ℝ) (B : Matrix γ β ℝ) (Y : γ → Space n) (j : α) :
    realColumn A (realColumn B Y) j = realColumn (B*A) Y j := by sorry

theorem columnSum_orthogonal (A : Matrix β α ℝ) (ho : A.transpose * A = 1)
    (Y : β → Bits n) (hy : Function.Injective Y) (f : α → ℂ) :
    ‖columnSum (realColumn A (fun i => ket (Y i))) f‖ =
      ‖(WithLp.toLp 2 f : EuclideanSpace ℂ α)‖ := by sorry

theorem columnSum_after (n D t : ℕ) (f : BranchMid μ d → ℂ) :
    columnSum (realColumn (afterMatrix μ d) (fun r => ket (outPattern n D t r))) f =
      ∑ r, afterVector f r • ket (outPattern n D t r) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Mixed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖skipMix u v‖^2 = ‖u‖^2 + ‖v‖^2 := by sorry

theorem skipMix_right (u v : Space n) : ‖v‖ ≤ ‖skipMix u v‖ := by sorry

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
    (mixFlow A ho X hx Y hy).step (skipSlot _ true u) (skipSlot _ true u) := by sorry

theorem mixFlow_live (A : Matrix β α ℝ) (ho : A.transpose * A = 1)
    (X : α → Bits n) (hx : Function.Injective X) (Y : β → Bits n)
    (hy : Function.Injective Y) (j : α) :
    (mixFlow A ho X hx Y hy).step (skipSlot _ false (ket (X j)))
      (skipSlot _ false (realColumn A (fun i => ket (Y i)) j)) := by sorry

def levelFlow (hn : k+1≤n) (hd : d≤D) (t : ℕ) (μ : Shape k) :=
  mixFlow (afterMatrix μ d) (after_orthogonal μ d).1 _ (midPattern_inj hn hd t μ) _
    (outPattern_inj hn hd t μ)

theorem levelFlow_ok (hn : k+1≤n) (hd : d≤D) (t : ℕ) (μ : Shape k) :
    (levelFlow hn hd t μ).Implements (levelCircuit n D d t) ((2:ℝ)^t)⁻¹ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Shape Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem equalWeight {ν : Shape m} (h : lengths μ=lengths ν) : k=m := by sorry

theorem shapeKey_unique {v : Bits (bandSize n D)} (hd : d<D)
    (x y : ShapeKey n D d v) : x=y := by sorry

def markedFlow (n t : ℕ) (hd : d<D) (v : Bits (bandSize n D)) :
    BlockFlow (rotationSpan n D d t+3) :=
  if h : Nonempty (ShapeKey n D d v) then
    let u := Classical.choice h
    levelFlow u.bound hd.le t u.old
  else BlockFlow.strict (levelCircuit n D d t)

theorem markedFlow_ok (n t : ℕ) (hd : d<D) (v : Bits (bandSize n D)) :
    (markedFlow n t hd v).Implements (levelCircuit n D d t) ((2:ℝ)^t)⁻¹ := by sorry

theorem markedFlow_idle (n t : ℕ) (hd : d<D) (v : Bits (bandSize n D)) (u : Space (rotationSpan n D d t)) :
    (markedFlow n t hd v).step (skipSlot _ true u) (skipSlot _ true u) := by sorry

theorem markedFlow_active (hn : k+1≤n) (hd : d<D) (t : ℕ) (c : BranchMid μ d) :
    (markedFlow n t hd (shapeBand n D μ)).step (skipSlot _ false (ket (midPattern n D t c)))
      (skipSlot _ false (realColumn (afterMatrix μ d) (fun r => ket (outPattern n D t r)) c)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Parallel Flow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (parallel L e).step (slot e u x) (slot e u y) := by sorry

theorem parallel_ok (hr : ∀ i, (L i).Implements F δ) (hd : 0≤δ) (e : Model.Layout N n a) :
    (parallel L e).Implements (place e F) δ := by sorry

omit [Fintype α] in
theorem columns {R : BlockFlow n} {x y : β → Space n} (A : Matrix β α ℝ) (j : α)
    (h : ∀ i, R.step (x i) (y i)) :
    R.step (realColumn A x j) (realColumn A y j) := by sorry

end BlockFlow

def stageLayout (n D d t : ℕ) := turn (flat (bandSize n D) (rotationSpan n D d t+3))

def stageFlow (n t : ℕ) (hd : d<D) : BlockFlow (stageSpan n D d t) :=
  BlockFlow.parallel (markedFlow n t hd) (stageLayout n D d t)

def stageCore (n D d t : ℕ) := carry (bandSize n D) (levelCircuit n D d t)

theorem stageFlow_ok (n t : ℕ) (hd : d<D) :
    (stageFlow n t hd).Implements (stageCore n D d t) ((2:ℝ)^t)⁻¹ := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Stage Flow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (stageFlow n t hd).step x x := by sorry

theorem stageFlow_live (hn : k+1≤n) (hd : d<D) (t : ℕ) (c : BranchMid μ d) :
    (stageFlow n t hd).step (ket (midRecord n D t c))
      (realColumn (afterMatrix μ d) (fun r => ket (endRecord n D t r)) c) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Conversion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (f g : Circuit n) : (R.convert f g).Implements (f++c++dagger g) δ := by sorry

omit [Fintype α] in
theorem convert_column {R : BlockFlow n} {f g : Circuit n}
    {x y : Space n} {u v : β → Space n} (A : Matrix β α ℝ) (i : α)
    (hx : run f x=y) (hu : ∀ j, run g (u j)=v j)
    (h : R.step y (realColumn A v i)) : (R.convert f g).step x (realColumn A u i) := by sorry

omit [Fintype α] in
theorem lift_column {R : BlockFlow n} {x : Bits m} {u : β → Bits t}
    (h : n≤N) (hx : m≤n) (hu : t≤n) (A : Matrix β α ℝ) (i : α)
    (he : R.step (basisPad n x) (realColumn A (fun j => basisPad n (u j)) i)) :
    (R.lift h).step (basisPad N x) (realColumn A (fun j => basisPad N (u j)) i) := by sorry

omit [Fintype α] in
theorem lift_ket_column {R : BlockFlow n} {x : Bits n} {u : β → Bits n}
    (h : n≤N) (A : Matrix β α ℝ) (i : α)
    (he : R.step (ket x) (realColumn A (fun j => ket (u j)) i)) :
    (R.lift h).step (basisPad N x) (realColumn A (fun j => basisPad N (u j)) i) := by sorry

theorem lift_ket {R : BlockFlow n} {x y : Bits n} (h : n≤N)
    (he : R.step (ket x) (ket y)) : (R.lift h).step (basisPad N x) (basisPad N y) := by sorry

theorem slot_pad (w : Bits a) (u : Bits k) :
    slot (turn (flat a n)) w (basisPad n u) = basisPad (a+n) (join w u) := by sorry

omit [Fintype α] in
theorem beside_column {R : BlockFlow n} {x : Bits m} {u : β → Bits t} (w : Bits a)
    (A : Matrix β α ℝ) (i : α)
    (he : R.step (basisPad n x) (realColumn A (fun j => basisPad n (u j)) i)) :
    (R.beside a).step (basisPad (a+n) (join w x))
      (realColumn A (fun j => basisPad (a+n) (join w (u j))) i) := by sorry

end BlockFlow

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Cell
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ioBand d j post B r = B r + ioDelta d j r post := by sorry

def ioCellCost (w : ℕ) := exactCost w + (sumFee w + diffFee w)
def ioCellRows (N z w d r : ℕ) (post : Bool) (J Y : ℕ → ℕ) :=
  let e := N + exactCost w
  let flag := lowFlag z (exactAddr N w)
  concatAt (exactCost w) (exactRows N w J (fixedWord z r) (ioEnable z d r post))
    (concatAt (sumFee w) (sumRows e Y flag) (diffRows (e+sumFee w) z w Y flag))
def ioCellWord (N w : ℕ) (down : Bool) :=
  if down then diffWord (N+exactCost w+sumFee w) w else sumWord (N+exactCost w)

theorem ioCell_safe (hz : z+2≤N) (hj : Accepts N w J) (hy : Accepts N w Y)
    (d r : ℕ) (post : Bool) : Live N (ioCellCost w) (ioCellRows N z w d r post J Y) := by sorry

theorem ioCell_before (N w : ℕ) (down : Bool) :
    Accepts (N+ioCellCost w) w (ioCellWord N w down) := by sorry

theorem ioCell_run {x : BitVec w} (hz : FixedPair v z) (hj : Encodes v w J j)
    (hy : Stores v Y x) (hj' : j<2^w) (hr : r<2^w) (hw : 0<w)
    (h : Runs N (ioCellCost w) (ioCellRows N z w d r post J Y) v) (down : Bool) :
    let y := BitVec.ofNat w (ioDelta d j r post)
    Stores v (ioCellWord N w down) (if down then x-y else x+y) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Scan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live N (ioScanCost n D) (ioScanRows N n D d a b post) := by sorry

theorem ioScan_before (N n D : ℕ) (down : Bool) (hr : r≤D) :
    Accepts (N+ioScanCost n D) (upperWidth r (bandBits n D)) (ioScanTop N n D down) := by sorry

theorem ioSkip_before (N n D : ℕ) : ioSkip N D < N+ioScanCost n D := by sorry

theorem ioScan_flag (hd : d<D) (hj : j<D)
    (hx : AtBits v b (channelBand D j))
    (h : Runs N (ioScanCost n D) (ioScanRows N n D d a b post) v) :
    FixedPair v N ∧ v (ioSkip N D) = decide (d<j) := by sorry

theorem ioIndex_fit (n D : ℕ) (hr : r<D+3) : r<2^bandBits n D := by sorry

theorem ioScan_top (hj : j<D) (hr : r≤D)
    (hx : AtBits v b (channelBand D j))
    (hy : AtBits v a (code (bandWord n D (if down then ioBand d j post B else B))))
    (h : Runs N (ioScanCost n D) (ioScanRows N n D d a b post) v) :
    Reads v (ioScanTop N n D down)
      (deckTop r (bandBits n D) (if down then B else ioBand d j post B)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ∀ i<d, AtBits v (z+levelsSize n D i) (code (bandWord n D (X (i+1)))) := by sorry

theorem ioLevels_split :
    AtBits v z (lowerLevels n D (d+1) (extendRows X d B)) ↔
      AtBits v z (lowerLevels n D d X) ∧ AtBits v (z+levelsSize n D d) (code (bandWord n D B)) := by sorry

theorem ioLevels_write (hx : Reads v J (lowerLevels n D d X))
    (hb : Reads v Y (code (bandWord n D B))) :
    Reads v (joinAt (levelsSize n D d) J Y) (lowerLevels n D (d+1) (extendRows X d B)) := by sorry

theorem ioFill_write {x : Bits a} (hz : FixedPair v z) (hx : Reads v J x) (N : ℕ) :
    Reads v (zeroHigh z a J) (Reach.zeroFill N x) := by sorry

theorem ioFill_read {x : Bits a} (ha : a≤N) (h : AtBits v z (Reach.zeroFill N x)) :
    AtBits v z x := by sorry

theorem ioSkip_read {s : Bool} (hz : FixedPair v z) (ha : v a=s) :
    Reads v (lowFlag z a) (skipper s) := by sorry

theorem ioLevel_succ (n D d : ℕ) :
    levelsSize n D (d+1) = levelsSize n D d + bandSize n D := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Register
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Accepts (N+ioScanCost n D) (upperWidth d (bandBits n D)) (ioMiddle N n D d) := by sorry

theorem ioMiddle_read (hd : d≤D) (hX : RowChain X d)
    (hx : AtBits v 0 (lowerLevels n D d X)) (hz : FixedPair v N) :
    Reads v (ioMiddle N n D d) (deckTop d (bandBits n D) (X d)) := by sorry

def ioRegister (N n D d b : ℕ) :=
  let w := bandBits n D
  zeroHigh N (controlWidth d w + bits D)
    (joinAt (controlWidth d w)
      (joinAt (upperWidth d w) (ioScanTop N n D true) (ioMiddle N n D d))
      (fun i => b+i))

theorem ioRegister_safe (hd : d≤D) (hl : levelsSize n D d≤N) (hb : b+bits D≤N) (t : ℕ) :
    Accepts (N+ioScanCost n D) (plannedWidth n D d t) (ioRegister N n D d b) := by sorry

theorem ioRegister_write (hd : d≤D) (hX : RowChain X d)
    (hx : AtBits v 0 (lowerLevels n D d X)) (hz : FixedPair v N)
    (hj : AtBits v b (channelBand D j))
    (ht : Reads v (ioScanTop N n D true) (deckTop d (bandBits n D) B)) (t : ℕ) :
    Reads v (ioRegister N n D d b) (registerPattern n D d t B (X d) j) := by sorry

def ioChannelBase (n D d : ℕ) :=
  bandSize n D + levelsSize n D d + controlWidth d (bandBits n D)

theorem ioChannelBase_fit (n D d t : ℕ) :
    ioChannelBase n D d + bits D ≤ stageSpan n D d t := by sorry

theorem ioRegister_read (h : AtBits v (bandSize n D + levelsSize n D d)
    (registerPattern n D d t B C j)) : AtBits v (ioChannelBase n D d) (channelBand D j) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem ioRack_split (n D d : ℕ) : levelsSize n D d + bandSize n D ≤ rackWidth n D (d+1) := by sorry

theorem ioRack_pos (n D d : ℕ) : 0<rackWidth n D (d+1) := by sorry

theorem ioStage_pos (n D d t : ℕ) : 0<stageSpan n D d t := by sorry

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
      (stageRecord n D d t B X j) := by sorry

theorem ioReverse_run (hj : j<D) (n d t : ℕ) (post : Bool) (B : ℕ → ℕ)
    (X : ℕ → ℕ → ℕ) :
    (ioReverse n D d t post).Maps (stageRecord n D d t B X j)
      (rackWord n D (d+1) (extendRows X d (ioBand d j post B)) j) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem stageIOWidth_rack (n D d t : ℕ) : rackWidth n D (d+1) ≤ stageIOWidth n D d t := by sorry

theorem stageIOWidth_stage (n D d t : ℕ) : stageSpan n D d t ≤ stageIOWidth n D d t := by sorry

theorem ioBridge_fit (n D d t : ℕ) :
    rackWidth n D (d+1) + stageSpan n D d t + ioScanCost n D < stageIOWidth n D d t := by sorry

def stagePrep (n D d t : ℕ) (post : Bool) : Circuit (stageIOWidth n D d t) :=
  if hd : d<D then
    wireBridge (ioForward n D d t hd.le post) (ioReverse n D d t post)
      (ioRack_pos _ _ _) (ioStage_pos _ _ _ _) (ioBridge_fit _ _ _ _)
  else []

theorem stagePrep_run (n t : ℕ) (hd : d<D) (hj : j<D) (hX : RowChain X d)
    (B : ℕ → ℕ) (post : Bool) :
    run (stagePrep n D d t post) (basisPad (stageIOWidth n D d t)
      (rackWord n D (d+1) (extendRows X d (ioBand d j post B)) j)) =
      basisPad (stageIOWidth n D d t) (stageRecord n D d t B X j) := by sorry

theorem stagePrep_pre (n t : ℕ) (hd : d<D) (hj : j<D) (hX : RowChain X d) (B : ℕ → ℕ) :
    run (stagePrep n D d t false) (basisPad (stageIOWidth n D d t)
      (rackWord n D (d+1) (extendRows X d B) j)) =
      basisPad (stageIOWidth n D d t) (stageRecord n D d t B X j) := by sorry

theorem stagePrep_post (n t : ℕ) (hd : d<D) (hj : j<D) (hX : RowChain X d) (B : ℕ → ℕ) :
    run (stagePrep n D d t true) (basisPad (stageIOWidth n D d t)
      (rackWord n D (d+1) (extendRows X d (updateBand d j B)) j)) =
      basisPad (stageIOWidth n D d t) (stageRecord n D d t B X j) := by sorry

theorem ioBridge_fee (n D d t : ℕ) (hd : d<D) (post : Bool) :
    (stagePrep n D d t post).length ≤ 24*ioScanCost n D + rackWidth n D (d+1) + 2*stageSpan n D d t := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Scan TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => ioEnable (z' q) (d' q) (i' q) post) := by sorry

theorem ioCellCost_fast (hw : Fast w') : Fast (fun q => ioCellCost (w' q)) := by sorry

theorem ioCellRows_fast (hN : Fast N') (hz : Fast z') (hw : Fast w') (hd : Fast d')
    (hi : Fast i') (post : Bool) (hj : TableBits J') (hy : TableBits Y') :
    TableRows (fun q => ioCellRows (N' q) (z' q) (w' q) (d' q) (i' q) post (J' q) (Y' q)) := by sorry

theorem ioCellWord_fast (hN : Fast N') (hw : Fast w') (down : Bool) :
    TableBits (fun q => ioCellWord (N' q) (w' q) down) := by sorry

theorem ioHeader_fast (hD : Fast D') : Fast (fun q => ioHeader (D' q)) := by sorry

theorem ioSkip_fast (hN : Fast N') (hD : Fast D') : Fast (fun q => ioSkip (N' q) (D' q)) := by sorry

theorem ioScanCost_fast (hn : Fast n') (hD : Fast D') :
    Fast (fun q => ioScanCost (n' q) (D' q)) := by sorry

theorem ioCellBase_fast (hN : Fast N') (hn : Fast n') (hD : Fast D') (hi : Fast i') :
    Fast (fun q => ioCellBase (N' q) (n' q) (D' q) (i' q)) := by sorry

theorem ioScanRows_fast (hN : Fast N') (hn : Fast n') (hD : Fast D') (hd : Fast d')
    (ha : Fast a') (hb : Fast b') (post : Bool) :
    TableRows (fun q => ioScanRows (N' q) (n' q) (D' q) (d' q) (a' q) (b' q) post) := by sorry

theorem ioScanTop_fast (hN : Fast N') (hn : Fast n') (hD : Fast D') (down : Bool) :
    TableBits (fun q => ioScanTop (N' q) (n' q) (D' q) down) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Ports TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => rackWidth (n' q) (D' q) (d' q)) := by sorry

theorem ioStageSpan_fast (hn : Fast n') (hD : Fast D') (hd : Fast d') (ht : Fast t') :
    Fast (fun q => stageSpan (n' q) (D' q) (d' q) (t' q)) := by sorry

theorem stageIOWidth_fast (hn : Fast n') (hD : Fast D') (hd : Fast d') (ht : Fast t') :
    Fast (fun q => stageIOWidth (n' q) (D' q) (d' q) (t' q)) := by sorry

theorem ioMiddle_fast (hN : Fast N') (hn : Fast n') (hD : Fast D') (hd : Fast d') :
    TableBits (fun q => ioMiddle (N' q) (n' q) (D' q) (d' q)) := by sorry

theorem ioChannelBase_fast (hn : Fast n') (hD : Fast D') (hd : Fast d') :
    Fast (fun q => ioChannelBase (n' q) (D' q) (d' q)) := by sorry

theorem ioRegister_fast (hN : Fast N') (hn : Fast n') (hD : Fast D') (hd : Fast d') (hb : Fast b') :
    TableBits (fun q => ioRegister (N' q) (n' q) (D' q) (d' q) (b' q)) := by sorry

theorem ioForwardPorts_fast (hN : Fast N') (hn : Fast n') (hD : Fast D') (hd : Fast d')
    (ht : Fast t') :
    TableBits (fun q => ioForwardPorts (N' q) (n' q) (D' q) (d' q) (t' q)) := by sorry

theorem ioReversePorts_fast (hN : Fast N') (hn : Fast n') (hD : Fast D') (hd : Fast d') :
    TableBits (fun q => ioReversePorts (N' q) (n' q) (D' q) (d' q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Stage IO Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (fun q => stagePrep (n' q) (D' q) (d' q) (t' q) post) := by sorry

end FourierSchur.SmallUniform

end
end
