import FourierSchur.Recursion.MarketByCapRotor
import FourierSchur.Arithmetic.ConditionalProbabilities

-- Recursive Compiler Market Sides
section

/-! Binary access to the nonrecursive operations on either side of the two terminal Fourier calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

namespace Listing
open Direct (guard_pos requested)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast tagPos)
open RowRecursionChild (cap)
open SchurSlice (W)
open RowHalvingPrint (binaryPair_fast)
open Tail (Body)
open Direct

def capM (q : ℕ) := max 1 (fields (RecursiveCompiler.request q)).1
def capD (q : ℕ) := max 1 (fields (RecursiveCompiler.request q)).2.2
def capC (q : ℕ) := max 1 (Tail.height (RecursiveCompiler.request q))
def capV (q : ℕ) := max 1 (requested (RecursiveCompiler.request q))
def inner (q : ℕ) := RowRecursionChild.cap (capM q) (capC q) (capV q)

theorem mpos (q : ℕ) : 1≤capM q := le_max_left ..
theorem ipos (q : ℕ) : 1 ≤ Listing.inner q :=
  le_min (le_max_left _ _) (Nat.mul_pos (guard_pos _) (guard_pos _))
theorem opos (q : ℕ) : 1≤capD q*capV q := Nat.mul_pos (guard_pos _) (guard_pos _)

def compress (q : ℕ) := Direct.shrink (mpos q) (capC q) (capV q)
def stamp (q : ℕ) := Direct.marks (mpos q) (capD q) (capC q) (SchurSlice.W (Listing.inner q))
def framesAt (q : ℕ) := Direct.frames (ipos q) (opos q)

theorem mfast : Fast capM :=
  max_fast (fast_const 1) (fields_fast.fst.comp RecursiveCompiler.request_fast)
theorem cfast : Fast capC :=
  max_fast (fast_const 1) (Direct.height_fast.comp RecursiveCompiler.request_fast)
theorem dfast : Fast capD :=
  max_fast (fast_const 1) (fields_fast.snd.snd.comp RecursiveCompiler.request_fast)
theorem vfast : Fast capV := by
  have p := TMPair.unpair.comp TMPair.unpair.snd
  have u := (TMPair.unpair.comp p.fst).snd
  have sw := TMPair.unpair.comp p.snd
  have v : Fast requested := RowHalvingPrint.width_fast fields_fast.fst u sw.snd
  exact max_fast (fast_const 1) (v.comp RecursiveCompiler.request_fast)

theorem side_print : Printed compress ∧ Printed stamp ∧ Printed framesAt := by
  have a : Fast Listing.inner := RowExtensionPrinter.Stage.clip mfast (nprod cfast vfast)
  have p := header_fast mfast
  have hw := Resize.print p mfast a cfast (fun q => tagPos (mpos q))
  refine ⟨⟨Resize.bank_fast p mfast a cfast,hw,TMAdjoint.uniform_dagger hw⟩,?_,?_⟩
  · have h := Mark.circuit_print mfast cfast dfast mpos
    have h₂ : Printed (fun q => ⟨Mark.room (capM q),Mark.circuit (mpos q) (capC q) (capD q)⟩) :=
      ⟨Mark.room_fast mfast,h,TMAdjoint.uniform_dagger h⟩
    exact onHead_printed p (recordSize_fast.comp a) h₂
  · have h := Frames.print a (nprod dfast vfast) ipos opos
    exact ⟨Frames.room_fast a (nprod dfast vfast),h,TMAdjoint.uniform_dagger h⟩

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Wheel
section

/-! The two calls in a permutation are surrounded by a fixed list of binary-generated operations. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

namespace Listing
open Direct (guard_pos requested)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast tagPos)
open RowRecursionChild (cap)
open SchurSlice (W)
open RowHalvingPrint (binaryPair_fast)
open Tail (Body)
open Direct

def sides (T : Machine) : List Machine :=
  [PermutationPreparation.machine,PermutationCalls.loop T,Tail.beginInverse T,compress,stamp,framesAt,
    RecursiveCompiler.recover T]

def catalogue (T : Machine) (l : List Machine) := encoders ++ (sides T ++ l)

theorem catalogue_print (ht : Printed T) {l : List Machine} (hl : ∀ V ∈ l, Printed V) :
    ∀ V ∈ catalogue T l, Printed V := by
  intro V hv
  rcases List.mem_append.mp hv with h|h
  · exact encoder_print V h
  rcases List.mem_append.mp h with h|h
  · simp only [sides,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact PermutationPreparation.machine_printed
    · exact PermutationCalls.loop_printed ht
    · exact Tail.beginInverse_printed ht
    · exact side_print.1
    · exact side_print.2.1
    · exact side_print.2.2
    · exact RecursiveCompiler.recover_printed ht
  · exact hl V h

def middleWord (q : ℕ) (e f : Word) :=
  let a := header (capM q)
  concatenate (atom 7 q) (concatenate (shift a (invert e))
    (concatenate (atom 8 q) (concatenate (shift a (atom 9 q)) (shift a f))))

def wheel (q : ℕ) (e f : Word) :=
  concatenate (atom 4 q) (concatenate (atom 5 q)
    (concatenate (atom 6 q) (concatenate (middleWord q e f) (atom 10 q))))

variable {l : List Machine} {read : Token → List ℕ}

theorem standard (h : Standard (catalogue T l) read)
    (hi : i<11) (he : (catalogue T l).getD i Splice.small = U) (q : ℕ) :
    Represents (machine (catalogue T l)) read (atom i q) (U q) := by
  apply primitive he
  exact fun o b => h q i o b (by simp only [catalogue,sides,encoders,List.length_append,
    List.length_cons,List.length_nil];omega)

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Reel
section

/-! The permutation schedule, including both placements and the reversed first child. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

namespace Listing
open Direct (guard_pos requested)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast tagPos)
open RowRecursionChild (cap)
open SchurSlice (W)
open RowHalvingPrint (binaryPair_fast)
open Tail (Body)
open Direct
variable {l : List Machine} {read : Token → List ℕ} {w₁ w₂ : Word}

theorem rotor (h : Standard (catalogue T l) read) (q : ℕ)
    (h₁ : Represents (machine (catalogue T l)) read w₁ (Substitution.block X 3 q))
    (h₂ : Represents (machine (catalogue T l)) read w₂ (Substitution.block X 2 q)) :
    Represents (machine (catalogue T l)) read (wheel q w₁ w₂) (Substitution.device X T q) := by
  let a := header (capM q)
  have h₄ := standard (U:=PermutationPreparation.machine) h (by decide : 4<11) rfl q
  have h₅ := standard (U:=PermutationCalls.loop T) h (by decide : 5<11) rfl q
  have h₆ := standard (U:=Tail.beginInverse T) h (by decide : 6<11) rfl q
  have h₇ := standard (U:=compress) h (by decide : 7<11) rfl q
  have h₈ := standard (U:=stamp) h (by decide : 8<11) rfl q
  have h₉ := standard (U:=framesAt) h (by decide : 9<11) rfl q
  have h₁₀ := standard (U:=RecursiveCompiler.recover T) h (by decide : 10<11) rfl q
  have g := h₇.chain ((h₁.adjoint.leave a).chain
    (h₈.chain ((h₉.leave a).chain (h₂.leave a))))
  exact h₄.chain (h₅.chain (h₆.chain (g.chain h₁₀)))

theorem wheel_fast {e₁ e₂ : ℕ → Word} (hf : Fast f)
    (hw : WritesWord e₁) (hy : WritesWord e₂) :
    WritesWord (fun q => wheel (f q) (e₁ q) (e₂ q)) := by
  have s (i : ℕ) : WritesWord (fun q => atom i (f q)) := literal (fast_const i) hf
  have a := header_fast (mfast.comp hf)
  intro x y hx hb
  have hh : WritesWord (fun q => middleWord (f q) (e₁ q) (e₂ q)) := by
    intro o b ho hv
    exact WritesWord.chain (s 7) (WritesWord.chain (WritesWord.leave hw.adjoint a)
      (WritesWord.chain (s 8) (WritesWord.chain (WritesWord.leave (s 9) a) (hy.leave a)))) ho hv
  exact WritesWord.chain (s 4) (WritesWord.chain (s 5)
    (WritesWord.chain (s 6) (hh.chain (s 10)))) hx hb
end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Spin
section

/-! Substituting the two Fourier rectangles with the same capacity cap as the physical permutation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

namespace Listing
abbrev Script := ℕ → ℕ → Word

def Conforms (U : Machine) (read : Token → List ℕ) (w : Script) (X : Family) :=
  ∀ n v, Represents U read (w n v) (X n v)

def Available (w : Script) :=
  ∀ {n v : ℕ → ℕ}, Fast n → Fast v → WritesWord (fun x => w (n x) (v x))

def frameWord (w : Script) (b z : ℕ) :=
  let L := Nat.clog 2 z.unpair.1.unpair.1
  let M := z.unpair.2.unpair.1
  let r := z.unpair.2.unpair.2.unpair.1
  let v := z.unpair.2.unpair.2.unpair.2.unpair.1
  let d := b * delta L r
  let u := RowRecursionPrice.width M r v
  partWord (tag d u (L^2)) (w (d*u) v)

variable {l : List Machine} {read : Token → List ℕ} {script : Script}

theorem frame_run (h : Standard (catalogue T l) read)
    (hx : Conforms (machine (catalogue T l)) read script X) (b z : ℕ) :
    Represents (machine (catalogue T l)) read (frameWord script b z) (Substitution.block X b z) := by
  let L := Nat.clog 2 z.unpair.1.unpair.1
  let M := z.unpair.2.unpair.1
  let r := z.unpair.2.unpair.2.unpair.1
  let v := z.unpair.2.unpair.2.unpair.2.unpair.1
  let d := b * delta L r
  let u := RowRecursionPrice.width M r v
  exact at_tag (l:=sides T++l) (X:=fun n _ => X n v)
    h d u (L^2) (hx (d*u) v)

theorem frame_fast (hw : Available script) (b : ℕ) (hf : Fast f) :
    WritesWord (fun x => frameWord script b (f x)) := by
  have h := TMPair.unpair.comp hf
  have q := TMPair.unpair.comp h.fst
  have w := TMPair.unpair.comp h.snd
  have u := TMPair.unpair.comp w.snd
  have y := TMPair.unpair.comp u.snd
  have l := RowHalvingPrint.small_clog.comp q.fst
  have hd := nprod (fast_const b) (RowHalvingPrint.delta_fast l.binary u.fst)
  have hv := RowHalvingPrint.width_fast w.fst u.fst y.fst
  intro o r ho hr
  exact part_write (tag_fast hd hv (l.pow 2)) (hw (nprod hd hv) y.fst) ho hr

def permutationWord (w : Script) (q : ℕ) :=
  wheel q (frameWord w 3 q) (frameWord w 2 q)

theorem permutation_run (h : Standard (catalogue T l) read)
    (hx : Conforms (machine (catalogue T l)) read script X) (q : ℕ) :
    Represents (machine (catalogue T l)) read (permutationWord script q) (Substitution.device X T q) :=
  rotor (X:=X) h q (frame_run h hx 3 q) (frame_run h hx 2 q)

theorem permutation_write (hw : Available script) (hf : Fast f) :
    WritesWord (fun x => permutationWord script (f x)) := by
  intro o b ho hb
  exact wheel_fast hf (frame_fast hw 3 hf) (frame_fast hw 2 hf) ho hb

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Menu
section

/-! The shared machine for one level and all of its descendants. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

namespace Listing
open Roll (Feeds parent cut leftSize border letters rest suffix headRows child rightSize row
  enter upperPath upperOut lowerPath lowerOut upOffset downOffset upJobs downJobs rowJobs key
  pending order visitTurn turned)
open Insertion (timestamp timestamp_fast pathBody openFrame)
open Direct (guard_pos)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast pairSize pairSize_fast)
open InteractionLayerNext.Rows (pack)
open SignedTransposition (exchanged)
open Direct.Explicit
open RowHalvingPrint (binaryPair_fast)
variable {read : Token → List ℕ} {script : Script} {o q : ℕ} {rs ss : List ℕ}

def route (q : ℕ) := pathBody (guard_pos (parent q))
  (show 1≤border q * letters q from Nat.mul_pos (guard_pos _) (guard_pos _))

def fallback (q : ℕ) := Binary.callAt q.unpair.1 q.unpair.2

def localRow (T : Machine) := Roll.lookup Splice.small (Roll.table T)

def menu (T : Machine) := catalogue T [localRow T,route,fallback]

theorem menu_print (h : Printed T) : Printed (machine (menu T)) := by
  apply machine_print
  apply catalogue_print h
  intro U hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact Roll.lookup_print Splice.small_print (Roll.table_print h)
  · have m := max_fast (fast_const 1) Roll.parent_fast
    have n := nprod Roll.border_fast Roll.letters_fast
    have a : ∀ q, 1≤max 1 (parent q) := fun _ => guard_pos _
    have b : ∀ q, 1≤border q*letters q := fun _ => Nat.mul_pos (guard_pos _) (guard_pos _)
    have k := Frames.print n m b a
    have l : Printed (fun q => Direct.frames (b q) (a q)) :=
      ⟨Frames.room_fast n m,k,TMAdjoint.uniform_dagger k⟩
    exact chain_printed l (Visits.route_printed m a)
  · exact Binary.callAt_print TMPair.unpair.fst TMPair.unpair.snd

theorem immediate (h : Standard (menu T) read) (N n : ℕ) :
    Represents (machine (menu T)) read (atom 13 (Nat.pair N n)) (Binary.callAt N n) := by
  have v := primitive (l:=menu T) (U:=fallback) (i:=13) rfl (Nat.pair N n)
    (read:=read) (fun o b => h _ _ _ _ (by change 13<14;decide))
  simpa only [fallback,Nat.unpair_pair] using v

def borderWord (w : Script) (q : ℕ) :=
  let z := timestamp q
  let d := (fields z).2.2
  let v := Direct.requested z
  let N := z.unpair.1.unpair.1
  shift (header (max 1 (parent q))) (concatenate
    (invert (partWord (tag d v N) (w (d*v) v))) (atom 12 q))

def readBorder (X : Family) (q : ℕ) :=
  openFrame (guard_pos (parent q))
    (show 1≤border q * letters q from Nat.mul_pos (guard_pos _) (guard_pos _))
    (Substitution.request X (timestamp q))

theorem border_run (h : Standard (menu T) read)
    (hx : Conforms (machine (menu T)) read script X) (q : ℕ) :
    Represents (machine (menu T)) read (borderWord script q) (readBorder X q) := by
  let z := timestamp q
  let d := (fields z).2.2
  let v := Direct.requested z
  have hb := at_tag (l:=sides T ++ [localRow T,route,fallback]) (X:=X) h d v
    z.unpair.1.unpair.1 (hx (d*v) v)
  have hc := primitive (l:=menu T) (U:=route) (i:=12) rfl q
    (read:=read) (fun o b => h _ _ _ _ (by change 12<14;decide))
  exact (hb.adjoint.chain hc).leave _

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Pieces
section

/-! Expansion of each numbered instruction and its inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 187000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

namespace Listing
open Roll (Feeds parent cut leftSize border letters rest suffix headRows child rightSize row
  enter upperPath upperOut lowerPath lowerOut upOffset downOffset upJobs downJobs rowJobs key
  pending order visitTurn turned)
open Insertion (timestamp timestamp_fast pathBody openFrame)
open Direct (guard_pos)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast pairSize pairSize_fast)
open InteractionLayerNext.Rows (pack)
open SignedTransposition (exchanged)
open Direct.Explicit
open RowHalvingPrint (binaryPair_fast)
variable {read : Token → List ℕ} {script : Script} {o q : ℕ} {rs ss : List ℕ}

def instruction (w : Script) (i q : ℕ) : Word :=
  if i=2 then invert (permutationWord w q)
  else if i=4 then invert (permutationWord w (exchanged q))
  else if i=6 then permutationWord w q
  else if i=11 then borderWord w q
  else atom 11 (Nat.pair i q)

def unitWord (w : Script) (k : ℕ) :=
  shift k.unpair.1 (instruction w k.unpair.2.unpair.1 k.unpair.2.unpair.2)

def assemble (w : Script) (rs : List ℕ) : Word :=
  fun p b => (if b then rs.reverse else rs).flatMap (fun k => unitWord w k p b)

def Quotes (U : Machine) (read : Token → List ℕ) (w : Script) (rs : List ℕ) (o : ℕ) (E : Cell) :=
  ∀ p b, Feeds U ((assemble w rs p b).flatMap read) (p+o) (directed E b)

theorem Quotes.seq (a : Quotes U read script rs o E) (c : Quotes U read script ss o F) :
    Quotes U read script (rs++ss) o (chain E F) := by
  intro p b
  cases b
  · simp only [assemble,Bool.false_eq_true,if_false,List.flatMap_append]
    exact (a p false).seq (c p false)
  · simp only [assemble,if_true,List.reverse_append,List.flatMap_append]
    change Feeds _ _ _ (undo _)
    rw [Roll.inverse_chain]
    exact (c p true).seq (a p true)

theorem Quotes.nest {a b : ℕ} (h : Quotes U read script rs (a+b) E) :
    Quotes U read script rs a (leave b E) := by
  intro p v
  have g := h p v
  rw [← Nat.add_assoc] at g
  cases v
  · exact Roll.Feeds.shift g
  · change Feeds _ _ _ (undo _)
    rw [Roll.inverse_leave]
    exact Roll.Feeds.shift g

theorem marked (h : Represents U read (instruction script i q) E) (o : ℕ) :
    Quotes U read script [key o i q] o E := by
  intro p b
  simpa only [assemble,List.reverse_singleton,ite_self,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,unitWord,Roll.key,Nat.unpair_pair,shift] using h (p+o) b

theorem plain (h : Standard (menu T) read) (w : Script)
    {Z : Machine} (he : (Roll.table T).getD i Splice.small = Z)
    (hi : i≠2 ∧ i≠4 ∧ i≠6 ∧ i≠11) (o q : ℕ) :
    Quotes (machine (menu T)) read w [key o i q] o (Z q) := by
  apply marked
  simp only [instruction,if_neg hi.1,if_neg hi.2.1,if_neg hi.2.2.1,if_neg hi.2.2.2]
  have ht : (menu T).getD 11 Splice.small = localRow T := by
    unfold menu catalogue sides encoders
    simp only [List.getD,List.cons_append,List.nil_append,List.getElem?_cons_succ,
      List.getElem?_cons_zero,Option.getD_some]
  have v := primitive (l:=menu T) (U:=localRow T) (i:=11) ht (Nat.pair i q)
    (read:=read) (fun o b => h _ _ _ _ (by change 11<14;decide))
  simpa only [localRow,Roll.lookup,Nat.unpair_pair,he] using v

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Partitions
section

/-! Composition at the two offsets of a rectangular split. -/
set_option autoImplicit false
set_option maxHeartbeats 285000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

namespace Listing
open Roll (Feeds parent cut leftSize border letters rest suffix headRows child rightSize row
  enter upperPath upperOut lowerPath lowerOut upOffset downOffset upJobs downJobs rowJobs key
  pending order visitTurn turned)
open Insertion (timestamp timestamp_fast pathBody openFrame)
open Direct (guard_pos)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast pairSize pairSize_fast)
open InteractionLayerNext.Rows (pack)
open SignedTransposition (exchanged)
open Direct.Explicit
open RowHalvingPrint (binaryPair_fast)
variable {read : Token → List ℕ} {script : Script} {o q : ℕ} {rs ss : List ℕ}

variable (hs : Standard (menu T) read)
  (hx : Conforms (machine (menu T)) read script X)
include hs hx
local notation "Runs" => Quotes (machine (menu T)) read script

theorem upper (q : ℕ) (h : Runs rs (upOffset o q) E) :
    Runs (upJobs o q rs) o
      (Branch.prepare (guard_pos (parent q)) (guard_pos (leftSize q)) (cut q) E) := by
  rw [Roll.up_description]
  have a := plain hs script (i:=7) (Z:=enter) rfl (by decide) o q
  have b := plain hs script (i:=8) (Z:=upperPath) rfl (by decide) (upOffset o q) q
  have c := plain hs script (i:=9) (Z:=upperOut) rfl (by decide) o q
  exact a.seq ((Quotes.nest (a:=o) (b:=pairSize (max 1 (parent q))) (b.seq h)).seq c)

theorem child_run (q : ℕ) (h : Runs ss (downOffset o q) F) :
    Runs (([key (downOffset o q) 13 q] ++ ss) ++ [key o 14 q]) o
      (undo (Insertion.openChild (guard_pos (parent q)) (child q) (letters q) (Roll.right_pos q) F)) := by
  unfold Insertion.openChild Insertion.openFrame
  rw [Roll.inverse_chain,Roll.inverse_leave,Roll.inverse_chain,Roll.inverse_twice]
  have a := plain hs script (i:=13) (Z:=lowerPath) rfl (by decide) (downOffset o q) q
  have b := plain hs script (i:=14) (Z:=lowerOut) rfl (by decide) o q
  exact (Quotes.nest (a:=o) (b:=header (max 1 (parent q))) (a.seq h)).seq b

theorem lower_run_word (q : ℕ) (h : Runs ss (downOffset o q) F) :
    Runs (downJobs o q ss) o (Substitution.lower X T (timestamp q) F) := by
  have a := plain hs script (i:=10) (Z:=fun z => binaryPass T (timestamp z)) rfl (by decide) o q
  have b : Runs [key o 11 q] o (readBorder X q) := marked (i:=11) (q:=q) (border_run hs hx q) o
  have c := plain hs script (i:=12) (Z:=Roll.insert) rfl (by decide) o q
  have d := plain hs script (i:=15) (Z:=fun z => Tail.printer T (timestamp z)) rfl (by decide) o q
  have z := a.seq ((b.seq (c.seq (child_run hs hx q h))).seq d)
  unfold downJobs Substitution.lower Insertion.program Insertion.joinBody Insertion.work
    Insertion.choose Insertion.link
  simp only [readBorder,Roll.insert,headRows,border,rest,suffix,cut,letters,parent,child,rightSize] at z
  exact z

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Join
section

/-! The transposition calls retain their forward and backward order. -/
set_option autoImplicit false
set_option maxHeartbeats 285000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

namespace Listing
open Roll (Feeds parent cut leftSize border letters rest suffix headRows child rightSize row
  enter upperPath upperOut lowerPath lowerOut upOffset downOffset upJobs downJobs rowJobs key
  pending order visitTurn turned)
open Insertion (timestamp timestamp_fast pathBody openFrame)
open Direct (guard_pos)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast pairSize pairSize_fast)
open InteractionLayerNext.Rows (pack)
open SignedTransposition (exchanged)
open Direct.Explicit
open RowHalvingPrint (binaryPair_fast)
variable {read : Token → List ℕ} {script : Script} {o q : ℕ} {rs ss : List ℕ}

variable (hs : Standard (menu T) read)
  (hx : Conforms (machine (menu T)) read script X)
include hs hx

theorem joined (q : ℕ) (h : Quotes (machine (menu T)) read script rs (upOffset o q) E) (g : Quotes (machine (menu T)) read script ss (downOffset o q) F) :
    Quotes (machine (menu T)) read script (rowJobs o q rs ss) o
      (Substitution.fork X T (parent q) (cut q) (Roll.span q) (timestamp q) E F) :=
  (upper hs hx q h).seq (lower_run_word hs hx q g)

theorem split_run (h : Quotes (machine (menu T)) read script rs (upOffset o (row L m s w)) E)
    (g : Quotes (machine (menu T)) read script ss (downOffset o (row L m s w)) F) :
    Quotes (machine (menu T)) read script (rowJobs o (row L m s w) rs ss) o
      (Substitution.split X T L m s w (Encoding.up s 2) E F) := by
  have e := joined hs hx _ h g
  have a : parent (row L m s w) = min m (s*w) := by
    simp only [parent,fields,row,timestamp,InteractionLayerNext.Rows.pack,Nat.unpair_pair]
  have b : cut (row L m s w) = Encoding.up s 2 := by
    simp only [cut,row,timestamp,InteractionLayerNext.Rows.pack,Nat.unpair_pair]
  have c : Roll.span (row L m s w) = w := by
    simp only [Roll.span,row,timestamp,InteractionLayerNext.Rows.pack,Nat.unpair_pair]
  rw [a,b,c] at e
  unfold row at e
  rw [Insertion.timestamp_at] at e
  exact e

theorem transpose_run (h : Quotes (machine (menu T)) read script rs o E) (q : ℕ) :
    Quotes (machine (menu T)) read script (turned o q rs) o (Substitution.orient X T q E) := by
  have a := plain hs script (i:=3) (Z:=SignedTransposition.tableaux) rfl (by decide) o q
  have b : Quotes (machine (menu T)) read script [key o 4 q] o (undo (Substitution.device X T (exchanged q))) :=
    marked (i:=4) (q:=q) (permutation_run (l:=[localRow T,route,fallback]) hs hx (exchanged q)).adjoint o
  have c := plain hs script (i:=5) (Z:=SignedTransposition.images) rfl (by decide) o q
  have d : Quotes (machine (menu T)) read script [key o 6 q] o (Substitution.device X T q) :=
    marked (i:=6) (q:=q) (permutation_run (l:=[localRow T,route,fallback]) hs hx q) o
  exact (((a.seq h).seq b).seq c).seq d

theorem turning (h : Quotes (machine (menu T)) read script rs o E) (L m A s w : ℕ) :
    Quotes (machine (menu T)) read script (visitTurn L m A s w o rs) o (Substitution.turn X T L m A s w E) := by
  unfold visitTurn Substitution.turn
  split
  · exact transpose_run hs hx h _
  · exact h

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Forest
section

/-! Exact realization of every active row plan with a substitutable child program. -/
set_option autoImplicit false
set_option maxHeartbeats 285000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

namespace Listing
open Roll (Feeds parent cut leftSize border letters rest suffix headRows child rightSize row
  enter upperPath upperOut lowerPath lowerOut upOffset downOffset upJobs downJobs rowJobs key
  pending order visitTurn turned)
open Insertion (timestamp timestamp_fast pathBody openFrame)
open Direct (guard_pos)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast pairSize pairSize_fast)
open InteractionLayerNext.Rows (pack)
open SignedTransposition (exchanged)
open Direct.Explicit
open RowHalvingPrint (binaryPair_fast)
variable {read : Token → List ℕ} {script : Script} {o q : ℕ} {rs ss : List ℕ}

variable (hs : Standard (menu T) read)
  (hx : Conforms (machine (menu T)) read script X)
include hs hx

theorem plan_run {a : ℕ} (A : ℕ) (pl : Plan (L^5) m d j s w a) (o : ℕ) :
    Quotes (machine (menu T)) read script (order L m A j [pending o s w]) o (Substitution.compile X T L m A j s w) := by
  induction pl generalizing o with
  | @leaf j s w hv ho hm hw hs₁ =>
    rw [Roll.next,Roll.expand,if_pos hs₁,Roll.stays (by decide)]
    simp only [Substitution.compile,if_pos hs₁]
    exact plain hs script (i:=1) (Z:=Splice.leaf) rfl (by decide) o (job L (min m (s*w)) s w A 0)
  | @node j s w u r v a b hv ho hm hw hs₁ hu hr hv' hc upper lower iha ihb =>
    subst u r v
    rw [Roll.next,Roll.expand,if_neg (not_le.mpr hs₁)]
    dsimp only
    rw [Roll.splice]
    simp only [Roll.rotation,Substitution.compile,if_neg (not_le.mpr hs₁)]
    apply split_run hs hx
    · exact turning hs hx (iha _) _ _ _ _ _
    · exact turning hs hx (ihb _) _ _ _ _ _

theorem root_run (A : ℕ) (hu : usable L m d) :
    Quotes (machine (menu T)) read script (Roll.listing L m d A) 0 (Substitution.circuit X T L m d A) := by
  unfold Roll.listing Roll.seed
  rw [if_pos hu]
  obtain ⟨hl,hd,hm,hf⟩ := (usable_iff ..).mp hu
  have k : min m (m*d) = m := min_eq_left (Nat.le_mul_of_pos_right m hd)
  by_cases h : m≤(L^5)^4
  · rw [if_pos h,Roll.stays (by decide),Substitution.circuit]
    simp only [Roll.emit,if_pos h,if_pos (by decide : 0<7),k]
    exact plain hs script (i:=0) (Z:=fun q => undo (Splice.small q)) rfl (by decide) 0 (job L m m d A 0)
  · have hb : 16≤L^5 := (by decide : 16≤4^5).trans (Nat.pow_le_pow_left (by omega : 4≤L) _)
    obtain ⟨a,pl⟩ := Encoding.plan_exists hb hd hm le_rfl le_rfl
      (Encoding.logarithmic_depth (by omega) hm hf)
    rw [if_neg h,Roll.append,Roll.stays (i:=2) (by decide),Substitution.circuit]
    simp only [Roll.emit,if_neg h,if_pos (by decide : 2<7),k]
    exact (plan_run hs hx A pl 0).seq (marked (i:=2) (q:=job L m m d A 0)
      (permutation_run (l:=[localRow T,route,fallback]) hs hx (job L m m d A 0)).adjoint 0)

theorem assembled (A : ℕ) (hu : usable L m d) :
    Represents (machine (menu T)) read (assemble script (Roll.listing L m d A))
      (Substitution.circuit X T L m d A) := by
  intro p b
  exact root_run hs hx A hu p b

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Codes
section

/-! Polynomial time expansion of the instruction alphabet, including the timestamped cut. -/
set_option autoImplicit false
set_option maxHeartbeats 285000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

namespace Listing
open Roll (Feeds parent cut leftSize border letters rest suffix headRows child rightSize row
  enter upperPath upperOut lowerPath lowerOut upOffset downOffset upJobs downJobs rowJobs key
  pending order visitTurn turned)
open Insertion (timestamp timestamp_fast pathBody openFrame)
open Direct (guard_pos)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast pairSize pairSize_fast)
open InteractionLayerNext.Rows (pack)
open SignedTransposition (exchanged)
open Direct.Explicit
open RowHalvingPrint (binaryPair_fast)
variable {read : Token → List ℕ} {script : Script} {o q : ℕ} {rs ss : List ℕ}

open TMList (Rows)
open EffectiveLibraryBinary (nat_eq)
variable {r₁ r₂ : ℕ → Word}

theorem border_fast_word (hw : Available script) (hf : Fast f) :
    WritesWord (fun x => borderWord script (f x)) := by
  have z := timestamp_fast.comp hf
  have d := fields_fast.snd.snd.comp z
  have v := Binary.requested_fast.comp z
  have N := Insertion.timestamp_small.comp hf
  have p := header_fast (max_fast (fast_const 1) (Roll.parent_fast.comp hf))
  intro o b ho hb
  exact WritesWord.leave (WritesWord.chain
    (WritesWord.adjoint (part_write (tag_fast d v N) (hw (nprod d v) v)))
    (literal (fast_const 12) hf)) p ho hb

theorem select_word (hf : Fast f) (i : ℕ) (ha : WritesWord r₁) (hb : WritesWord r₂) :
    WritesWord (fun x => if f x=i then r₁ x else r₂ x) := by
  intro off b h₁ h₂
  have h := A2TM.choose (p:=fun x => f x=i)
    (nat_eq.comp (hf.pair (fast_const i))) (ha h₁ h₂) (hb h₁ h₂)
  convert h using 1
  funext x
  by_cases g : f x=i <;> simp only [g,if_true,if_false]

theorem instruction_fast (hw : Available script) (hf : Fast f) (hg : Fast g) :
    WritesWord (fun x => instruction script (f x) (g x)) := by
  have p : WritesWord (fun x => permutationWord script (g x)) := permutation_write hw hg
  have v : WritesWord (fun x => permutationWord script (exchanged (g x))) := permutation_write hw (SignedTransposition.exchanged_fast.comp hg)
  intro o b ho hb
  exact select_word hf 2 (WritesWord.adjoint p) (select_word hf 4 (WritesWord.adjoint v) (select_word hf 6 p
    (select_word hf 11 (border_fast_word hw hg)
      (literal (fast_const 11) (binaryPair_fast hf hg))))) ho hb

theorem unit_fast (hw : Available script) (hf : Fast f) :
    WritesWord (fun x => unitWord script (f x)) := by
  have a := TMPair.unpair.comp hf
  have b := TMPair.unpair.comp a.snd
  intro o r ho hr
  exact WritesWord.leave (instruction_fast hw b.fst b.snd) a.fst ho hr

def symbolic : Script := fun n v => atom 14 (Nat.pair n v)

theorem symbolic_fast : Available symbolic := by
  intro n v hn hv o b ho hb
  exact literal (fast_const 14) (binaryPair_fast hn hv) ho hb

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Assembly
section

/-! Uniform generation of the two traversal directions at arbitrary offsets. -/
set_option autoImplicit false
set_option maxHeartbeats 285000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

namespace Listing
open Roll (Feeds parent cut leftSize border letters rest suffix headRows child rightSize row
  enter upperPath upperOut lowerPath lowerOut upOffset downOffset upJobs downJobs rowJobs key
  pending order visitTurn turned)
open Insertion (timestamp timestamp_fast pathBody openFrame)
open Direct (guard_pos)
open RowExtension.Integrated (fields fields_fast)
open RowExtensionPrinter.Stage (header header_fast pairSize pairSize_fast)
open InteractionLayerNext.Rows (pack)
open SignedTransposition (exchanged)
open Direct.Explicit
open RowHalvingPrint (binaryPair_fast)
variable {read : Token → List ℕ} {script : Script} {o q : ℕ} {rs ss : List ℕ}

open TMList (Rows fast_flatMap)
variable {Y : Type} [Data Y] {off num : Y → ℕ} {flag : Y → Bool} {ls : Y → List ℕ}

theorem address_fast (hw : Available script) (hf : Fast num) (ho : Fast off) (b : Bool) :
    Fast (fun x => Rows.mk (unitWord script (num x) (off x) b)) := by
  have z := unit_fast hw TMPair.unpair.snd TMPair.unpair.fst (fast_const b)
  simpa only [Nat.unpair_pair] using z.comp (binaryPair_fast ho hf)

theorem rows_fast (hw : Available script) (hf : Fast (fun x => Rows.mk (ls x)))
    (ho : Fast off) (b : Bool) :
    Fast (fun x => Rows.mk ((ls x).flatMap (fun k => unitWord script k (off x) b))) := by
  have g := fast_id (α:=Y × ℕ)
  have z : Fast (fun y : Y × ℕ => Rows.mk (unitWord script y.2 (off y.1) b)) :=
    Listing.address_fast (num:=Prod.snd) (off:=fun y : Y × ℕ => off y.1) hw g.snd (ho.comp g.fst) b
  have hz := TMList.fast_flatMap (α:=Y) (β:=ℕ) (γ:=Token) z
  with_reducible_and_instances exact hz.comp ((fast_id (α:=Y)).pair hf)

theorem assembly_fast (hw : Available script) (hf : Fast (fun x => Rows.mk (ls x))) :
    WritesWord (fun x => assemble script (ls x)) := by
  intro o b ho hb
  have hv := Listing.rows_fast (ls:=fun x => (ls x).reverse) hw (TMWord.fast_reverse.comp hf) ho true
  have u := Listing.rows_fast hw hf ho false
  convert hb.branch hv u using 1
  funext x
  simp only [assemble]
  cases b x <;> rfl

def layer (L m d A : ℕ) := invert (assemble symbolic (Roll.listing L m d A))

theorem layer_fast {l q r c : Y → ℕ} (hl : Small l) (hm : Small q) (hd : Small r) (ha : Small c) :
    WritesWord (fun x => layer (l x) (q x) (r x) (c x)) := by
  intro o b ho hb
  exact WritesWord.adjoint (assembly_fast symbolic_fast (Roll.listing_fast hl hm hd ha)) ho hb

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end
