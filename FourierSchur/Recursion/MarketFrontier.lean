import FourierSchur.Recursion.MarketSides

-- Recursive Compiler Market Frontier
section

/-! A frontier contains both unexpanded Fourier calls and terminal machine addresses. -/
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

abbrev Item := Token × Ix × Ix × Ix × Ix
open RecursionNodePrint (sweep first spread freeze mass)
open TMList (Rows)
variable {b₀ : Bool} {z : Token} {x : Item} {us vs : List Item}

def done (z : Token) : Item := (z,⟨0⟩,⟨0⟩,⟨0⟩,⟨0⟩)
def task (m d j A o : ℕ) (b : Bool) : Item := ((b,o,0,0),⟨m⟩,⟨d⟩,⟨j⟩,⟨A⟩)
def stop (L n o : ℕ) (b : Bool) := done (b,o,13,Nat.pair (L^2) n)

def attach (L m d j A : ℕ) (z : Token) :=
  let n := z.2.2.2.unpair.1
  let v := z.2.2.2.unpair.2
  if z.2.2.1<14 then done z
  else if active m d n v ∧ (L^5)^4<n then
    task n (min d n) j (A+9) z.2.1 z.1
  else stop L n z.2.1 z.1

def step (L : ℕ) (x : Item) :=
  let m := x.2.1.val
  let d := x.2.2.1.val
  let j := x.2.2.2.1.val
  let A := x.2.2.2.2.val
  if m=0 then [x]
  else if j=0 ∨ m≤(L^5)^4 then [stop L m x.1.2.1 x.1.1]
  else (layer L m d (A+4) x.1.2.1 x.1.1).map (attach L m d (j-1) A)

def ticket (x : Item) := slot x.1
def finish (L k : ℕ) (us : List Item) := (sweep (step L) k us).map ticket

theorem frozen (L k : ℕ) (z : Token) : finish L k [done z] = [slot z] := by
  rw [finish,freeze (g:=step L) (x:=done z) (by simp [step,done])]
  rfl

theorem stop_run (T : Machine) (L k m o : ℕ) (b : Bool) :
    Feeds (machine (menu T)) (finish L k [stop L m o b]) o (directed (Binary.callAt (L^2) m) b) := by
  let rd := fun z : Token => [slot z]
  have h : Standard (menu T) rd := fun _ _ _ _ _ => rfl
  unfold stop
  rw [frozen]
  simpa only [atom,List.flatMap_cons,List.flatMap_nil,List.append_nil] using immediate h (L^2) m o b

def reading (L m d j A : ℕ) (z : Token) := finish L (j+1) [attach L m d j A z]

theorem standard_reading (T : Machine) (L m d j A : ℕ) :
    Standard (menu T) (reading L m d j A) := by
  intro q i o b hi
  change i<14 at hi
  simp only [reading,attach,if_pos hi,frozen]

theorem finish_list (L m d j A : ℕ) (zs : List Token) :
    finish L (j+1) (zs.map (attach L m d j A)) = zs.flatMap (reading L m d j A) := by
  induction zs with
  | nil => simp only [List.map_nil,finish,RecursionNodePrint.empty,List.flatMap_nil]
  | cons z zs ih =>
    rw [List.map_cons,List.flatMap_cons]
    change finish _ _ ([_] ++ _) = _
    unfold finish at ih ⊢
    rw [spread,List.map_append,ih]
    rfl

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Child
section

/-! Small calls are exactly binary calls. Larger children inherit the usable range. -/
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

open RecursionNodePrint (sweep first spread freeze mass)
open TMList (Rows)
variable {b₀ : Bool} {z : Token} {x : Item} {us vs : List Item}

theorem tiny (T : Machine) (L j A m d : ℕ) (h : m≤(L^5)^4) :
    forward T L j A m d = Binary.callAt (L^2) m := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [forward,body,Substitution.circuit,if_pos h]
    change undo (undo (Splice.small _)) = _
    rw [Roll.inverse_twice]
    simp only [Splice.small,job,Nat.unpair_pair,Nat.clog_pow _ _ (by decide : 1<2)]

theorem usable_child (hu : usable L m d) (hh : active m d n v) :
    usable L n (min d n) := by
  obtain ⟨hl,hd,hm,hb⟩ := (usable_iff ..).mp hu
  obtain ⟨a,b,c⟩ := hh
  exact (usable_iff ..).mpr ⟨hl,le_min hd (by omega),min_le_right ..,by omega⟩

def Executes (T : Machine) (L j : ℕ) :=
  ∀ {m d : ℕ}, usable L m d → ∀ (A o : ℕ) (b : Bool),
    Feeds (machine (menu T)) (finish L (j+1) [task m d j A o b]) o (directed (forward T L j A m d) b)

theorem calls_run (ih : Executes T L j) (hu : usable L m d) (A : ℕ) :
    Conforms (machine (menu T)) (reading L m d j A) symbolic
      (Substitution.insert L m d (forward T L j ((A:ℝ)+9))) := by
  intro n v
  apply singleton
  intro b o
  simp only [reading,attach,Nat.unpair_pair,if_neg (by decide : ¬14<14),Substitution.insert]
  by_cases h : active m d n v
  · rw [if_pos h]
    by_cases h' : (L^5)^4<n
    · rw [if_pos (And.intro h h')]
      have e := ih (usable_child hu h) (A+9) o b
      simpa only [Nat.cast_add,Nat.cast_ofNat] using e
    · rw [if_neg (show ¬(active m d n v ∧ (L^5)^4<n) from fun he => h' he.2)]
      have e := tiny T L j (A+9) n (min d n) (le_of_not_gt h')
      rw [Nat.cast_add,Nat.cast_ofNat] at e
      rw [e]
      exact stop_run ..
  · rw [if_neg h,if_neg (fun hh => h hh.1)]
    exact stop_run ..

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Recurrence
section

/-! The complete sweep realizes the recursively defined circuit, including both directions. -/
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

open RecursionNodePrint (sweep first spread freeze mass)
open TMList (Rows)
variable {b₀ : Bool} {z : Token} {x : Item} {us vs : List Item}

theorem finish_next (L k : ℕ) (x : Item) :
    finish L (k+1) [x] = finish L k (step L x) := by rw [finish,RecursionNodePrint.first];rfl

theorem expand_big (h : (L^5)^4<m) (d j A o : ℕ) (b : Bool) :
    step L (task m d (j+1) A o b) =
      (layer L m d (A+4) o b).map (attach L m d j A) := by
  have hm : m≠0 := by omega
  simp only [step,task,if_neg hm,Nat.succ_ne_zero,not_le.mpr h,false_or,if_false,
    Nat.add_sub_cancel]

theorem precision_label (A : ℕ) : ⌈(A:ℝ)+4⌉₊ = A+4 := by
  rw [show (A:ℝ)+4=((A+4:ℕ):ℝ) by push_cast;rfl,Nat.ceil_natCast]

theorem running (T : Machine) (L j : ℕ) : Executes T L j := by
  induction j with
  | zero =>
    intro m d hu A o b
    have hm : m≠0 := by obtain ⟨_,a,c,_⟩ := (usable_iff ..).mp hu;omega
    rw [finish_next]
    simp only [step,task,if_neg hm,true_or,if_true]
    exact stop_run ..
  | succ j ih =>
    intro m d hu A o b
    rw [finish_next]
    by_cases h : m≤(L^5)^4
    · have hm : m≠0 := by obtain ⟨_,a,c,_⟩ := (usable_iff ..).mp hu;omega
      rw [tiny T L (j+1) A m d h]
      simp only [step,task,if_neg hm,h,or_true,if_true]
      exact stop_run ..
    · rw [expand_big (lt_of_not_ge h),finish_list]
      have a := assembled (standard_reading T L m d j A) (calls_run ih hu A) (A+4) hu
      have k := a.adjoint o b
      change Feeds _ _ _ (directed (undo (body T L A (forward T L j ((A:ℝ)+9)) m d)) b)
      rw [body,precision_label]
      exact k

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Attach
section

/-! Bounded unary child labels computed from the binary rectangle address. -/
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

open RecursionNodePrint (sweep first spread freeze mass)
open TMList (Rows)
variable {b₀ : Bool} {z : Token} {x : Item} {us vs : List Item}

open EffectiveLibraryBinary (nat_eq nat_lt nat_le)
open RecursionNodePrint (single_fast least_fast)
variable {Y : Type} [Data Y] {l M' d' j' c o' : Y → ℕ} {b' : Y → Bool} {q' : Y → Token}

theorem small_below (h : Small M') (ho : Fast o') (e : ∀ a, o' a ≤ M' a) : Small o' := by
  obtain ⟨P,hP⟩ := h.bound
  exact EffectiveLibraryArithmetic.decode (EffectiveLibraryInteger.unsigned_iff.mpr ho)
    P (fun q => (e q).trans (hP q))

theorem done_fast (h : Fast q') : Fast (fun a => done (q' a)) :=
  h.pair (fast_const _)

theorem stop_fast (hl : Small l) (hm : Fast M') (ho : Fast o') (hb : Fast b') :
    Fast (fun a => stop (l a) (M' a) (o' a) (b' a)) :=
  done_fast (hb.pair (ho.pair ((fast_const 13).pair (binaryPair_fast (hl.pow 2).binary hm))))

theorem task_fast (hm : Small M') (hd : Small d') (hj : Small j') (ha : Small c)
    (ho : Fast o') (hb : Fast b') :
    Fast (fun a => task (M' a) (d' a) (j' a) (c a) (o' a) (b' a)) :=
  (hb.pair (ho.pair (fast_const ((0,0) : ℕ × ℕ)))).pair
    (Fast.pair hm (Fast.pair hd (Fast.pair hj ha)))

theorem attach_fast (hl : Small l) (hm : Small M') (hd : Small d') (hj : Small j') (ha : Small c)
    (hq : Fast q') :
    Fast (fun a => attach (l a) (M' a) (d' a) (j' a) (c a) (q' a)) := by
  let n := fun a => (q' a).2.2.2.unpair.1
  let v := fun a => (q' a).2.2.2.unpair.2
  have hn : Fast n := TMPair.unpair.fst.comp hq.snd.snd.snd
  have hv : Fast v := TMPair.unpair.snd.comp hq.snd.snd.snd
  have small := small_below hm (least_fast hn hm.binary) (fun _ => min_le_right ..)
  have sd := small_below hd (least_fast hd.binary hn) (fun _ => min_le_left ..)
  have t := task_fast small sd hj (ha.add (Small.const 9)) hq.snd.fst hq.fst
  have s := stop_fast hl hn hq.snd.fst hq.fst
  have p : Fast (fun a => decide (active (M' a) (d' a) (n a) (v a) ∧ (l a^5)^4<n a)) := by
    have t₀ := ((nat_le.comp ((fast_const 2).pair hn)).and
      ((nat_le.comp ((nprod (fast_const 2) hn).pair hm.binary)).and
        (nat_le.comp (hv.pair hd.binary)))).and
      (nat_lt.comp (((hl.pow 5).pow 4).binary.pair hn))
    convert t₀ using 1
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    rfl
  have h := A2TM.choose (nat_lt.comp (hq.snd.snd.fst.pair (fast_const 14)))
    (done_fast hq) (A2TM.choose p t s)
  convert h using 1
  funext a
  simp only [attach,n,v]
  split
  · rfl
  · split
    · next he => rw [min_eq_left (show (q' a).2.2.2.unpair.1≤M' a by have := he.1.2.1;omega)]
    · rfl

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Step
section

/-! The transition is total on arbitrary tapes, including empty and finished requests. -/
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

open RecursionNodePrint (sweep first spread freeze mass)
open TMList (Rows)
variable {b₀ : Bool} {z : Token} {x : Item} {us vs : List Item}

open EffectiveLibraryBinary (nat_eq nat_lt nat_le)
open RecursionNodePrint (single_fast least_fast)
variable {Y : Type} [Data Y] {l M' d' j' c o' : Y → ℕ} {b' : Y → Bool} {q' : Y → Token}

theorem spawn_fast (hl : Small l) (hm : Small M') (hd : Small d')
    (hj : Small j') (ha : Small c) (ho : Fast o') (hb : Fast b') :
    Fast (fun a => Rows.mk ((layer (l a) (M' a) (d' a) (c a+4) (o' a) (b' a)).map
      (attach (l a) (M' a) (d' a) (j' a-1) (c a)))) := by
  have hs := layer_fast hl hm hd (ha.add (Small.const 4)) ho hb
  have f := fast_id (α:=Y × Token)
  have h := attach_fast (hl.comp f.fst) (hm.comp f.fst) (hd.comp f.fst)
    ((hj.sub (Small.const 1)).comp f.fst) (ha.comp f.fst) f.snd
  exact (TMList.fast_map h).comp ((fast_id (α:=Y)).pair hs)

theorem step_fast (hl : Small l) {y : Y → Item} (h : Fast y) :
    Fast (fun a => Rows.mk (step (l a) (y a))) := by
  have hm := Small.of_fast h.snd.fst
  have hd := Small.of_fast h.snd.snd.fst
  have hj := Small.of_fast h.snd.snd.snd.fst
  have ha := Small.of_fast h.snd.snd.snd.snd
  have ho := h.fst.snd.fst
  have hb := h.fst.fst
  have stop₀ := single_fast (stop_fast hl hm.binary ho hb)
  have p : Fast (fun a => decide ((y a).2.2.2.1.val=0 ∨ (y a).2.1.val≤(l a^5)^4)) := by
    have g := (hj.eq (Small.const 0)).or (hm.le ((hl.pow 5).pow 4))
    convert g using 1
    funext a
    apply Bool.eq_iff_iff.mpr
    simp
  simp only [step,apply_ite Rows.mk]
  exact A2TM.choose (hm.eq (Small.const 0)) (single_fast h)
    (A2TM.choose p stop₀ (spawn_fast hl hm hd hj ha ho hb))

theorem ticket_fast : Fast ticket := slot_fast.comp (fast_id (α:=Item)).fst

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Translate
section

/-! All offsets are relative. Increasing the origin adds it to each emitted address once. -/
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

open RecursionNodePrint (sweep first spread freeze mass)
open TMList (Rows)
variable {b₀ : Bool} {z : Token} {x : Item} {us vs : List Item}

def plus (p : ℕ) (z : Token) : Token := (z.1,p+z.2.1,z.2.2)
def Relative (w : Word) := ∀ p o b, w (p+o) b = (w o b).map (plus p)

variable {u₁ u₂ : Word}

theorem literal_relative (i q : ℕ) : Relative (atom i q) := fun _ _ _ => rfl

theorem Relative.chain (h : Relative u₁) (g : Relative u₂) : Relative (concatenate u₁ u₂) := by
  intro p o b
  cases b <;> simp only [concatenate,if_true,Bool.false_eq_true,if_false,h _ _ _,g _ _ _,List.map_append]

theorem Relative.shifted (h : Relative u₁) (k : ℕ) : Relative (shift k u₁) := by
  intro p o b
  rw [shift,shift,Nat.add_assoc,h p (o+k) b]

theorem Relative.inverse (h : Relative u₁) : Relative (invert u₁) :=
  fun p o b => h p o (!b)

theorem part_relative (q : ℕ) (h : Relative u₁) : Relative (partWord q u₁) := by
  have v := (literal_relative 0 q).chain ((h.shifted (Direct.Explicit.Lane.keySize (count q) (scale q))).shifted (SchurVariable.u (count q)))
  let m := RectRegisters.W (count q)
  have w := v.shifted (InteractionLayerNext.Order.wordSize (count q) (scale q))
  exact (((literal_relative 1 q).chain (v.inverse.shifted m)).chain (literal_relative 2 q)).chain
    (((w.shifted m).chain (literal_relative 3 q)).chain w.inverse)

theorem permutation_relative (q : ℕ) : Relative (permutationWord symbolic q) := by
  have r (n : ℕ) : Relative (frameWord symbolic n q) := part_relative _ (literal_relative _ _)
  let a := header (capM q)
  have g : Relative (middleWord q (frameWord symbolic 3 q) (frameWord symbolic 2 q)) :=
    (literal_relative 7 q).chain (((r 3).inverse.shifted a).chain ((literal_relative 8 q).chain
      (((literal_relative 9 q).shifted a).chain ((r 2).shifted a))))
  exact (literal_relative 4 q).chain ((literal_relative 5 q).chain
    ((literal_relative 6 q).chain (g.chain (literal_relative 10 q))))

theorem unit_relative (k : ℕ) : Relative (unitWord symbolic k) := by
  apply Relative.shifted
  unfold instruction
  split
  · exact (permutation_relative _).inverse
  split
  · exact (permutation_relative _).inverse
  split
  · exact permutation_relative _
  split
  · exact (Relative.chain (part_relative _ (literal_relative _ _)).inverse (literal_relative _ _)).shifted _
  · exact literal_relative _ _

theorem layer_relative (L m d A p : ℕ) (b : Bool) :
    layer L m d A p b = (layer L m d A 0 b).map (plus p) := by
  simp only [layer,invert,assemble,List.map_flatMap]
  apply congrArg (fun f => List.flatMap f _)
  funext k
  simpa only [Nat.add_zero] using unit_relative k p 0 (!b)

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Floor
section

/-! Every nonterminal step pays for at least one gate in the exact final output. -/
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

open RecursionNodePrint (sweep first spread freeze mass)
open TMList (Rows)
variable {b₀ : Bool} {z : Token} {x : Item} {us vs : List Item}

open Roll (left_length convert_floor)

theorem split_floor (X : Family) (T : Machine) (L u : ℕ) (hd : 1≤d) (E F : Cell) :
    m ≤ (Substitution.split X T L m m d u E F).2.length := by
  have h : min m (m*d) = m := min_eq_left (Nat.le_mul_of_pos_right m hd)
  rw [Substitution.split]
  rw [h,Substitution.fork,Branch.branch,Branch.prepare,Branch.pairPath,Visits.route]
  apply le_trans _ (left_length ..)
  apply le_trans _ (left_length ..)
  apply le_trans _ (left_length ..)
  apply le_trans _ (left_length ..)
  exact (Nat.le_max_right 1 m).trans (convert_floor (Direct.guard_pos m))

theorem compile_next (X : Family) (T : Machine) (L m A j s w : ℕ) :
    Substitution.compile X T L m A (j+1) s w =
    if s ≤ (L^5)^2 then Splice.leaf (job L (min m (s*w)) s w A 0)
    else
      let u := Encoding.up s 2
      let p := s-u+2*Encoding.up u (L^5)
      let v := RowRecursionPrice.width (min m (s*w)) u w
      let E := Substitution.compile X T L m A j (max u w) (min u w)
      let F := Substitution.compile X T L m A j (max p v) (min p v)
      Substitution.split X T L m s w u (Substitution.turn X T L m A u w E) (Substitution.turn X T L m A p v F) := rfl

theorem compile_floor (X : Family) (T : Machine) (A j : ℕ) (hd : 1≤d) (hs : ¬ m≤(L^5)^2) :
    m ≤ (Substitution.compile X T L m A (j+1) m d).2.length := by
  rw [compile_next,if_neg hs]
  exact split_floor X T L _ hd _ _

theorem orient_length (E : Cell) (b : Bool) : (directed E b).2.length = E.2.length := by
  cases b
  · rfl
  · exact dagger_cost _

theorem large_floor (T : Machine) (j A : ℕ) (hu : usable L m d) (h : (L^5)^4<m) :
    m ≤ (forward T L (j+1) A m d).2.length := by
  obtain ⟨hl,hd,hw,_⟩ := (usable_iff ..).mp hu
  have hv : (L^5)^2 ≤ (L^5)^4 := Nat.pow_le_pow_right (by positivity) (by decide)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show 12*L≠0 by omega)
  change m ≤ (directed (body T L A (forward T L j ((A:ℝ)+9)) m d) true).2.length
  rw [orient_length,body,Substitution.circuit,if_neg (not_le.mpr h),Substitution.close,Splice.terminal]
  apply le_trans _ (left_length ..)
  rw [hk]
  exact compile_floor _ T _ k hd (by omega)

def workLeft (T : Machine) (L k : ℕ) (us : List Item) :=
  Roll.jobs (machine (menu T)) (finish L k us)

theorem exact_cost (T : Machine) (j A o : ℕ) (b : Bool) (hu : usable L m d) :
    workLeft T L (j+1) [task m d j A o b] = (forward T L j A m d).2.length :=
  (running T L j hu A o b).2.2.1.trans (orient_length ..)

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Move
section

/-! Rebasing a frontier item changes only its address, whose bit size grows additively. -/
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

open RecursionNodePrint (sweep first spread freeze mass)
open TMList (Rows)
variable {b₀ : Bool} {z : Token} {x : Item} {us vs : List Item}

open RecursionNodePrint (mass_single mass_append)

def move (p : ℕ) (x : Item) : Item := (plus p x.1,x.2)

theorem plus_attach (L m d j A p : ℕ) (z : Token) :
    attach L m d j A (plus p z) = move p (attach L m d j A z) := by
  dsimp only [attach,plus]
  by_cases h : z.2.2.1 < 14
  · erw [if_pos h,if_pos h]
    rfl
  erw [if_neg h,if_neg h]
  by_cases e : active m d z.2.2.2.unpair.1 z.2.2.2.unpair.2 ∧ (L^5)^4<z.2.2.2.unpair.1
  · erw [if_pos e,if_pos e]
    rfl
  · erw [if_neg e,if_neg e]
    rfl

theorem step_rebase (L m d j A o : ℕ) (b : Bool) :
    step L (task m d j A o b) = (step L (task m d j A 0 b)).map (move o) := by
  dsimp only [step,task]
  by_cases e : m=0
  · erw [if_pos e,if_pos e]
    rfl
  erw [if_neg e,if_neg e]
  by_cases h : j=0 ∨ m≤(L^5)^4
  · erw [if_pos h,if_pos h]
    rfl
  erw [if_neg h,if_neg h]
  rw [layer_relative L m d (A+4) o b]
  simp only [List.map_map,Function.comp_def,plus_attach]

theorem add_bits (a b : ℕ) : size (a+b) ≤ size a + size b + 1 := by
  apply TMRequest.size_bound
  rw [pow_succ]
  have h := (TMRequest.value_lt a).trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right (size a) (size b)))
  have g := (TMRequest.value_lt b).trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_left (size b) (size a)))
  omega

theorem move_size (x : Item) (p : ℕ) : size (move p x) ≤ size x + 4*(size p+1) := by
  obtain ⟨⟨b,o,i⟩,r⟩ := x
  simp only [move,plus,size_pair]
  have := add_bits p o
  omega

theorem room_of_mem (h : x ∈ us) :
    size x.1.2.1 ≤ size x ∧ 2*size x+1 ≤ mass us := by
  obtain ⟨⟨b,o,i⟩,r⟩ := x
  constructor
  · simp only [size_pair]
    omega
  · obtain ⟨l,r,hl⟩ := List.append_of_mem h
    rw [hl,← List.singleton_append,mass_append,mass_append,mass_single]
    omega

theorem length_mass (us : List Item) : us.length ≤ mass us := by
  induction us with
  | nil => exact le_rfl
  | cons x us ih =>
    rw [List.length_cons,← List.singleton_append,mass_append,mass_single]
    omega

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Limit
section

/-! A uniform polynomial bounds the local replacement at zero origin. -/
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

open RecursionNodePrint (sweep first spread freeze mass)
open TMList (Rows)
variable {b₀ : Bool} {z : Token} {x : Item} {us vs : List Item}

open Polynomial (eval_add eval_mul eval_X eval_ofNat eval_comp)

def Range (R L m d j A : ℕ) :=
  usable L m d ∧ L≤R ∧ m≤R ∧ A+9*j≤R

def Limit (R B : ℕ) :=
  100*R+100≤B ∧ ∀ L m d j A, Range R L m d j A → ∀ b,
    mass (step L (task m d j A 0 b)) ≤ B

theorem limited : ∃ P : Polynomial ℕ, ∀ R, Limit R (P.eval R) := by
  have r := fast_id (α:=Ix × Item)
  obtain ⟨P,h⟩ := Writes.output_bound (step_fast (Small.of_fast r.fst) r.snd)
  let X₀ : Polynomial ℕ := 100*Polynomial.X+100
  refine ⟨X₀+P.comp X₀,fun R => ?_⟩
  simp only [X₀,eval_add,eval_mul,eval_X,eval_ofNat,eval_comp]
  refine ⟨Nat.le_add_right _ _,?_⟩
  intro L m d j A hr b
  obtain ⟨hu,hl,hm,ha⟩ := hr
  obtain ⟨_,_,hd,_⟩ := (usable_iff ..).mp hu
  let z : Ix × Item := (⟨L⟩,task m d j A 0 b)
  have hz : size z ≤ 100*R+100 := by
    have zero : size (0:ℕ) = 0 := Nat.eq_zero_of_le_zero (TMRequest.size_bound _ _ (by decide))
    simp only [z,task,size_pair,size_ix,size_bool,zero]
    omega
  exact (h z).trans ((EffectiveLibraryOutput.poly_mono P hz).trans (Nat.le_add_left _ _))

theorem Range.next (h : Range R L m d (j+1) A) (e : active m d n v) :
    Range R L n (min d n) j (A+9) := by
  have he := e.2.1
  exact ⟨usable_child h.1 e,h.2.1,by have := h.2.2.1;omega,by have := h.2.2.2;omega⟩

def capSize (B H : ℕ) := 16*(B+H+1)

theorem input_mass (h : Range R L m d j A) (p : Limit R B) (ho : size o ≤ C) (b : Bool) :
    mass [task m d j A o b] ≤ capSize B C := by
  obtain ⟨hu,_,hm,ha⟩ := h
  obtain ⟨_,_,hd,_⟩ := (usable_iff ..).mp hu
  have zero : size (0:ℕ) = 0 := Nat.eq_zero_of_le_zero (TMRequest.size_bound _ _ (by decide))
  have := p.1
  simp only [RecursionNodePrint.mass_single,task,size_pair,size_ix,size_bool,zero,capSize]
  omega

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Bound
section

/-! Bit budget for all intermediate addresses in one expansion. -/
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

open RecursionNodePrint (sweep first spread freeze mass)
open TMList (Rows)
variable {b₀ : Bool} {z : Token} {x : Item} {us vs : List Item}

def Allows (B C j o : ℕ) := size o + (j+1)*(B+1) ≤ C

theorem allocation (h : Range R L m d j A) (p : Limit R B) (ho : Allows B C j o)
    (b : Bool) :
    let us := step L (task m d j A o b)
    us.length ≤ B ∧ ∀ x ∈ us, mass [x] ≤ capSize B C ∧
      size x.1.2.1 + j*(B+1) ≤ C := by
  have g := p.2 L m d j A h b
  rw [step_rebase]
  dsimp only
  constructor
  · rw [List.length_map]
    exact (length_mass _).trans g
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have a := move_size y o
  obtain ⟨a₁,a₂⟩ := room_of_mem hy
  unfold Allows at ho
  rw [Nat.succ_mul] at ho
  constructor
  · rw [RecursionNodePrint.mass_single,capSize]
    omega
  · change size (o+y.1.2.1) + j*(B+1) ≤ C
    have := add_bits o y.1.2.1
    omega

theorem next_cases (h : Range R L m d (j+1) A) (p : (L^5)^4<m)
    (hx : x ∈ step L (task m d (j+1) A o b₀)) :
    x.2.1.val=0 ∨ ∃ n v, Range R L n v j (A+9) ∧ x = task n v j (A+9) x.1.2.1 x.1.1 := by
  rw [expand_big p] at hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  simp only [attach]
  split
  · exact Or.inl rfl
  split
  · next e => exact Or.inr ⟨_,_,h.next e.1,rfl⟩
  · exact Or.inl rfl

theorem small_step (h : Range R L m d j A) (p : j=0 ∨ m≤(L^5)^4) (o : ℕ) (b : Bool) :
    step L (task m d j A o b) = [stop L m o b] := by
  have hm : m≠0 := by obtain ⟨_,a,c,_⟩ := (usable_iff ..).mp h.1;omega
  dsimp only [step,task]
  erw [if_neg hm,if_pos p]

theorem stationary (e : x.2.1.val=0) (L k : ℕ) : sweep (step L) k [x] = [x] :=
  freeze (by simp only [step,e,if_true]) k

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Pay
section

/-! Add the gate counts of all child tapes, preserving duplicates and reversed calls. -/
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

open RecursionNodePrint (sweep first spread freeze mass)
open TMList (Rows)
variable {b₀ : Bool} {z : Token} {x : Item} {us vs : List Item}

theorem work_split (T : Machine) (L j : ℕ) (us vs : List Item) :
    workLeft T L j (us++vs) = workLeft T L j us + workLeft T L j vs := by
  simp only [workLeft,Roll.jobs,finish,spread,List.map_append,List.sum_append]

theorem work_first (T : Machine) (L j : ℕ) (x : Item) :
    workLeft T L j (step L x) = workLeft T L (j+1) [x] := by rw [workLeft,workLeft,finish_next]

theorem sum_mass (T : Machine) (L j k B D : ℕ) (us : List Item)
    (h : ∀ x ∈ us, mass (sweep (step L) k [x]) ≤ B + D * workLeft T L j [x]) :
    mass (sweep (step L) k us) ≤ us.length*B + D * workLeft T L j us := by
  induction us with
  | nil => rw [RecursionNodePrint.empty,RecursionNodePrint.mass_nil];exact Nat.zero_le _
  | cons x xs ih =>
    have a := h x (List.mem_cons_self ..)
    have g := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons,← List.singleton_append,spread,RecursionNodePrint.mass_append,
      work_split,Nat.succ_mul,Nat.mul_add]
    omega

def price (B C j : ℕ) := j * (B * capSize B C)

theorem spend {J : ℕ} (hp : 1≤J) (hn : n≤B) :
    n * capSize B C + price B C j * J ≤ capSize B C + price B C (j+1) * J := by
  have h := (Nat.mul_le_mul_right (capSize B C) hn).trans
    (Nat.le_mul_of_pos_right _ hp)
  unfold price
  rw [Nat.succ_mul,Nat.add_mul]
  omega

theorem cheap (h : Range R L m d j A) (p : Limit R B) (ho : Allows B C j o)
    (hs : j=0 ∨ m≤(L^5)^4) (b : Bool) (k : ℕ) :
    mass (sweep (step L) (k+1) [task m d j A o b]) ≤ capSize B C := by
  have a := allocation h p ho b
  dsimp only at a
  rw [RecursionNodePrint.first,small_step h hs,stationary (show (stop L m o b).2.1.val=0 from rfl)]
  rw [small_step h hs] at a
  exact (a.2 _ (List.mem_singleton_self _)).1

end Listing

end FourierSchur.RecursiveCompiler.Substitution

end
end
