import FourierSchur.Recursion.Twin
import FourierSchur.CollectiveSwaps.Paths
import FourierSchur.RowOperations.RowRecursionPrintJoin

-- Recursive Compiler Matching
section

/-! A single index set for both rectangular encoders in Algorithm 5.2.
The projections are injective and exhaust the supports on both sides,
even when amplitudes cancel. No restriction on the lower paths. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Insertion
open Model
open RowRecursionBoundary (Live res fit)
open AppendInsert (Source preGood postGood project_at before_support after_support
  match_source join_width join_left join_right)
open RowCut (Words)
open RectShift (front)
open InteractionLayerNext (PortAction)
variable {M r d h v w n : ℕ} {t ε : ℝ}

abbrev Pair (M r d h v : ℕ) :=
  {p : Live M r d v × RowRecursionChild.Live M r (d+h) v //
    AppendInsert.join r d h p.2.val p.1.val}

def left (a : Pair M r d h v) := a.val.1
def right (a : Pair M r d h v) := a.val.2

theorem left_injective : Function.Injective (left (M:=M) (r:=r) (d:=d) (h:=h) (v:=v)) := by
  intro a b he
  have e : a.val.1.val = b.val.1.val := congrArg Subtype.val he
  have f := a.property
  rw [e] at f
  exact Subtype.ext (Prod.ext he (Subtype.ext (join_right f b.property)))

theorem right_injective : Function.Injective (right (M:=M) (r:=r) (d:=d) (h:=h) (v:=v)) := by
  intro a b he
  have e : a.val.2.val = b.val.2.val := congrArg Subtype.val he
  have f := a.property
  rw [e] at f
  exact Subtype.ext (Prod.ext (Subtype.ext (join_left f b.property)) he)

def coeff (t : ℝ) (ψ : Words (Source M r d h w)) (a : Pair M r d h v) :=
  preGood M w r d h v t ψ (left a).val

theorem coefficient (ht : 1 < t) (ψ : Words (Source M r d h w)) (a : Pair M r d h v) :
    postGood M w r d h v t ψ (right a).val = coeff t ψ a := by
  rw [coeff,postGood,preGood,project_at,project_at,if_pos (right a).property,
    if_pos (left a).property]
  exact match_source ht a.property ψ

theorem left_sum (hd : 0 < d) (ht : 1 < t) (ψ : Words (Source M r d h w))
    (F : Live M r d v → Space n) :
    ∑ i, preGood M w r d h v t ψ i.val • F i =
      ∑ a : Pair M r d h v, coeff t ψ a • F (left a) := by
  symm
  refine Fintype.sum_of_injective left left_injective _ _ ?_ (fun _ => rfl)
  intro i hi
  by_cases he : preGood M w r d h v t ψ i.val = 0
  · rw [he,zero_smul]
  rw [preGood,project_at,if_pos i.property] at he
  obtain ⟨j,hj,_⟩ := before_support ht he
  exact (hi ⟨⟨⟨i,⟨j,(join_width hd hj).trans_le i.property⟩⟩,hj⟩,rfl⟩).elim

theorem right_sum (hd : 0 < d) (ht : 1 < t) (ψ : Words (Source M r d h w))
    (F : RowRecursionChild.Live M r (d+h) v → Space n) :
    ∑ j, postGood M w r d h v t ψ j.val • F j =
      ∑ a : Pair M r d h v, coeff t ψ a • F (right a) := by
  symm
  refine Fintype.sum_of_injective right right_injective _ _ ?_ ?_
  · intro j hj
    by_cases he : postGood M w r d h v t ψ j.val = 0
    · rw [he,zero_smul]
    rw [postGood,project_at,if_pos j.property] at he
    obtain ⟨i,hi,_⟩ := after_support he
    exact (hj ⟨⟨⟨⟨i,(join_width hd hi).symm.trans_le j.property⟩,j⟩,hi⟩,rfl⟩).elim
  · intro a
    rw [coefficient ht ψ a]

def start (hd : 2 ≤ d) (a : Pair M r d h v) :=
  front (tags (left a)) (column hd 1 (fit (res (left a))))

def finish (hc : 2 ≤ d+h) (a : Pair M r d h v) :=
  front (Tail.badge (right a)) (column hc 1 (RowRecursionChild.res (right a)))

theorem coherent (hd : 2 ≤ d) (hc : 2 ≤ d+h) (ht : 1 < t)
    (ψ : Words (Source M r d h w)) {p : Tail.Body}
    (hgate : PortAction p.2 (start (M:=M) (r:=r) (h:=h) (v:=v) hd) (finish hc) ε) :
    ‖narrow hd 1 t v ψ‖ = ‖Tail.child hc 1 t v ψ‖ ∧
      Maps p (narrow hd 1 t v ψ) (Tail.child hc 1 t v ψ) (ε*‖Tail.child hc 1 t v ψ‖) := by
  obtain ⟨l,u,hp⟩ := hgate
  have e := hp (Pair M r d h v) id (coeff t ψ)
  let X := fun i : Live M r d v => front (tags i) (column hd 1 (fit (res i)))
  let Y := fun j : RowRecursionChild.Live M r (d+h) v =>
    front (Tail.badge j) (column hc 1 (RowRecursionChild.res j))
  have p₁ : narrow hd 1 t v ψ = ∑ a : Pair M r d h v, coeff t ψ a • start hd a :=
    left_sum (by omega) ht ψ X
  have p₂ : Tail.child hc 1 t v ψ = ∑ a : Pair M r d h v, coeff t ψ a • finish hc a :=
    right_sum (by omega) ht ψ Y
  rw [p₁,p₂]
  refine ⟨e.1,l,u,?_⟩
  exact e.2.trans_eq (congrArg (ε*·) e.1)

end FourierSchur.RecursiveCompiler.Insertion

end
end

-- Recursive Compiler Extract
section

/-! Read a Fourier record into two uncompressed streams of row indices.
Both streams include the clock. The zeroes after the clock stay zero. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.RecursiveCompiler.Visits
open Model SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursionPrint (bits bits_fast)
open RowExtensionPrinter (span packet span_fast)
open FourierCode (coords)
open NandCompiler (join)
open SchurSlice (W)
open BitCircuit (code)
variable {M d k n a : ℕ} {v : ℕ → Bool}

def block (M : ℕ) := span M (M+1)
def pairSize (M : ℕ) := block M + block M
def pair (hk : k≤M) (p : HeckeEncoding.Labels k d) : Bits (pairSize M) :=
  join (entry hk p false) (entry hk p true)
def xy (p : HeckeEncoding.Labels k d) := coords ⟨p.1.val,p.2⟩
def pick (M j : ℕ) := joinAt (bits M) id (interleave (bits M) (fun i => portField M i j))
def halves (M : ℕ) := joinAt (block M) (pick M 0) (pick M 2)

theorem clock_fits (M : ℕ) : bits M ≤ W M := by
  change bits M ≤ (M*4+1)*bits M
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem pick_safe (M : ℕ) (ha : a<4) : Accepts (W M) (block M) (pick M a) := by
  apply join_safe ((seq_safe _).weaken (clock_fits M))
  apply interleave_safe
  exact fun _ hi => portField_safe hi ha le_rfl

theorem padded_read (hk : k≤M) (p : HeckeEncoding.Labels k d) (hx : AtBits v 0 (records hk (xy p)))
    (i : Fin M) (j : Fin 4) (hi : k ≤ i.val) :
    Encodes v (bits M) (portField M i.val j.val) 0 := by
  intro a ha
  let b := (finProdFinEquiv (i,j)).succ
  have he := (hx (finProdFinEquiv (b,⟨a,ha⟩))).trans (record_bit hk (xy p) b ⟨a,ha⟩)
  have hy : (FourierCode.fields (recordFrame hk (xy p)) b).val = 0 :=
    congrArg Fin.val (FourierCode.padding (recordFrame hk (xy p)) i j hi)
  rw [hy] at he
  change v (0+(a+bits M*(j.val+4*i.val+1))) = _ at he
  rw [Nat.add_comm a,← Nat.add_assoc] at he
  exact he

theorem read_time (hk : k≤M) (p : HeckeEncoding.Labels k d) (hx : AtBits v 0 (records hk (xy p))) :
    Reads v id (code (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (M+1))) := by
  apply (reads_word (fin_numbered _)).mpr
  intro a ha
  have e := (hx (finProdFinEquiv (0,⟨a,ha⟩))).trans (record_bit hk (xy p) 0 ⟨a,ha⟩)
  change v (0+(a+bits M*0)) = _ at e
  rw [Nat.mul_zero,Nat.add_zero,Nat.zero_add] at e
  exact e

theorem pick_read (hk : k≤M) (p : HeckeEncoding.Labels k d) (hx : AtBits v 0 (records hk (xy p))) (b : Bool) :
    Reads v (pick M (if b then 2 else 0)) (entry hk p b) := by
  apply (read_time hk p hx).joined
  apply reads_packed (x:=(⟨letters hk p b⟩ : LabelConversion.Packed M (Fin (M+1))))
    (Z:=fun i => portField M i (if b then 2 else 0))
  intro i
  apply (reads_word (fin_numbered _)).mpr
  change Encodes v (bits M) (portField M i.val (if b then 2 else 0)) (letters hk p b i).val
  by_cases hi : i.val<k
  · rw [live hk p b i hi]
    cases b
    · exact portField_read le_rfl hx ⟨i.val,hi⟩ 0
    · exact portField_read le_rfl hx ⟨i.val,hi⟩ 2
  · have he := le_of_not_gt hi
    rw [padding hk p b i he]
    cases b
    · exact padded_read hk p hx i 0 he
    · exact padded_read hk p hx i 2 he

def expense (M : ℕ) := count M+count M
def extract (M : ℕ) : WireRule (W M) (pairSize M) (expense M) :=
  ⟨firstPair,halves M,by intro i _; simp [firstPair,permitted,fixedStep],
    (join_safe (pick_safe M (by decide : 0<4)) (pick_safe M (by decide : 2<4))).weaken
      (Nat.le_add_right _ _)⟩

theorem extract_run (hk : k≤M) (p : HeckeEncoding.Labels k d) :
    (extract M).Maps (records hk (xy p)) (pair hk p) := by
  intro v hx _
  exact (pick_read hk p hx false).joined (pick_read hk p hx true)
end FourierSchur.RecursiveCompiler.Visits

end
end

-- Recursive Compiler Restore
section

/-! Recompute the two columns from the two streams. There is one rank
scan per tableau, shared by every shape and by all input lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RecursiveCompiler.Visits
open Model SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursionPrint (bits)
open RowExtensionPrinter (span)
open SchurSlice (W)
open BitCircuit (code)
open FourierCode (fields)
variable {M k d a : ℕ} {v : ℕ → Bool}

def both (M : ℕ) := concatAt (count M) (scan (pairSize M) 0 M)
    (scan (pairSize M+count M) (block M) M)
def select (M i j : ℕ) :=
  if j = 0 then pos 0 M i else if j = 1 then masked (pairSize M) M i else
  if j = 2 then pos (block M) M i else masked (pairSize M+count M) M i
def fieldsAt (M l : ℕ) :=
  if l = 0 then id else select M ((l-1)/4) ((l-1)%4)

theorem both_safe (M : ℕ) : Live (pairSize M) (expense M) (both M) :=
  concat_safe (scan_safe (by unfold pairSize block; omega : 0+span M (M+1)≤pairSize M))
    (scan_safe (by unfold pairSize block; omega : block M+span M (M+1)≤pairSize M+count M))

theorem select_safe (M i j : ℕ) (hi : i<M) :
    Accepts (pairSize M+expense M) (bits M) (select M i j) := by
  unfold select
  split
  · exact ready (show 0+span M (M+1)≤pairSize M+expense M by unfold pairSize block; omega) i hi
  split
  · exact (scan_before (pairSize M) M i hi).weaken (by unfold expense; omega)
  split
  · exact ready (show block M+span M (M+1)≤pairSize M+expense M by unfold pairSize block; omega) i hi
  · rw [expense,← Nat.add_assoc]
    exact scan_before _ _ i hi

theorem all_safe (M : ℕ) :
    Accepts (pairSize M+expense M) (W M) (interleave (bits M) (fieldsAt M)) := by
  apply interleave_safe (k:=M*4+1)
  intro l hl
  unfold fieldsAt
  split
  · apply (seq_safe (bits M)).weaken
    unfold pairSize block span
    omega
  · exact select_safe _ _ _ (by omega)

def restore (M : ℕ) : WireRule (pairSize M) (W M) (expense M) :=
  ⟨both M,interleave (bits M) (fieldsAt M),both_safe M,all_safe M⟩

theorem row_read (hk : k≤M) (p : HeckeEncoding.Labels k d) (b : Bool) (hx : AtBits v a (entry hk p b))
    (i : Fin M) :
    Encodes v (bits M) (pos a M i.val) (letters hk p b i).val :=
  (reads_word (fin_numbered (letters hk p b i))).mp
    (reads_packed_at (x:=(⟨letters hk p b⟩ : LabelConversion.Packed M (Fin (M+1))))
      (at_join.mp hx).2 i)

theorem selection (hk : k≤M) (p : HeckeEncoding.Labels k d) (hx : AtBits v 0 (pair hk p))
    (hr : Runs (pairSize M) (expense M) (both M) v) (i : Fin M) (j : Fin 4) :
    Encodes v (bits M) (select M i.val j.val)
      (fields (recordFrame hk (xy p)) (finProdFinEquiv (i,j)).succ).val := by
  obtain ⟨hx,hy⟩ := at_join.mp hx
  rw [Nat.zero_add] at hy
  obtain ⟨hl,hr⟩ := concat_run hr
  have hc := (at_join.mp hx).1
  have u := row_read hk p false hx i
  have y := row_read hk p true hy i
  have x := scan_read hk p false hx hc hl i
  have z := scan_read hk p true hy hc hr i
  by_cases hi : i.val<k
  · rw [FourierCode.record (recordFrame hk (xy p)) i j hi]
    rw [live hk p false i hi] at u
    rw [live hk p true i hi] at y
    rw [dif_pos hi] at x z
    fin_cases j
    · exact u
    · exact x
    · exact y
    · exact z
  · have hg := le_of_not_gt hi
    rw [FourierCode.padding (recordFrame hk (xy p)) i j hg]
    rw [padding hk p false i hg] at u
    rw [padding hk p true i hg] at y
    rw [dif_neg hi] at x z
    fin_cases j
    · exact u
    · exact x
    · exact y
    · exact z

theorem restore_run (hk : k≤M) (p : HeckeEncoding.Labels k d) :
    (restore M).Maps (pair hk p) (records hk (xy p)) := by
  intro v hx h
  apply records_read (A:=fieldsAt M)
  intro a
  cases a using Fin.cases with
  | zero =>
    exact (reads_word (fin_numbered (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (M+1)))).mp
      (reads_seq (at_join.mp (at_join.mp hx).1).1)
  | succ a =>
    obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin M × Fin 4 ≃ Fin _).surjective a
    have e : fieldsAt M (finProdFinEquiv (i,j)).succ.val = select M i.val j.val := by
      change fieldsAt M (j.val+4*i.val+1) = _
      rw [fieldsAt,if_neg (by omega),Nat.add_sub_cancel,
        show (j.val+4*i.val)/4 = i.val by omega,show (j.val+4*i.val)%4 = j.val by omega]
    rw [e]
    exact selection hk p hx h i j

end FourierSchur.RecursiveCompiler.Visits

end
end

-- Recursive Compiler Streams
section

/-! The path conversion acts on the actual Fourier packet. The same
bridge extracts the two streams and recomputes both columns to clear
the input register, including on the empty path. -/
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RecursiveCompiler.Visits
open Model SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open SchurSlice (W)
open NandCompiler (ket)
open CutWidthProjection (Inputs)
variable {M k d w : ℕ}

def budget (M : ℕ) := 24*expense M+W M+2*pairSize M
def area (M : ℕ) := W M+pairSize M+expense M+1
theorem packet_fits (M : ℕ) : W M ≤ area M := by unfold area; omega
theorem streams_fit (M : ℕ) : pairSize M ≤ area M := by unfold area; omega
theorem nonempty (hm : 1 ≤ M) : 0 < pairSize M :=
  Nat.add_pos_left (RowExtensionPrinter.positive hm _) _

def convert (hm : 1 ≤ M) : Circuit (area M) :=
  wireBridge (extract M) (restore M) (Frames.pos hm) (nonempty hm) (Nat.lt_succ_self _)

theorem length (hm : 1 ≤ M) : (convert hm).length ≤ budget M :=
  (wireBridge_fee (extract M) (restore M) (Frames.pos hm) (nonempty hm) (Nat.lt_succ_self _)).2

theorem exact_pair (hm : 1 ≤ M) (hk : k ≤ M) (p : HeckeEncoding.Labels k d) :
    run (convert hm) (ReachPad (packet_fits M) (ket (records hk (xy p)))) =
      ReachPad (streams_fit M) (ket (pair hk p)) :=
  wireBridge_run (Frames.pos hm) (nonempty hm) (Nat.lt_succ_self _)
    (packet_fits M) (streams_fit M) (extract_run hk p) (restore_run hk p)

theorem actual (hm : 1 ≤ M) (q : Inputs M d w) :
    run (convert hm) (ReachPad (packet_fits M) (ket (RectEncoder.input (AppendPort.label q)))) =
      ReachPad (streams_fit M) (ket (pair (Nat.le_of_lt_succ q.1.isLt) q.2.val)) :=
  exact_pair hm (Nat.le_of_lt_succ q.1.isLt) q.2.val

theorem to_path (hm : 1 ≤ M) (hd : d≤2*M) (hk : k≤M) (p : HeckeEncoding.Labels k d) (b : Bool) :
    run (RowExtensionPrinter.converter hm (show M+1 ≤ 2*M+1 by omega) 0 (M+1))
      (ReachPad (RowExtensionPrinter.first M (M+1)) (ket (entry hk p b))) =
    ReachPad (RowExtensionPrinter.second M (M+1)) (ket (RowExtensionPrinter.packet
      ⟨k,Nat.lt_succ_of_le hk⟩ (AppendRoute.path M p b))) :=
  (RowExtensionPrinter.convert hm (by omega : M+1 ≤ 2*M+1) (by omega : 0+(M+1) ≤ 2*M)
    (by omega) (coded hd hk p b)).1
end FourierSchur.RecursiveCompiler.Visits

end
end

-- Recursive Compiler Streams TM
section

/-! Binary random access to both streams, including the rank scans
and their adjoints. No tableau is a classical parameter of the printer. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RecursiveCompiler.Visits
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_eq nat_sub)
open RowRecursionPrint (bits bits_fast)
open RowExtensionPrinter (span_fast)
open InteractionLayerNext (Printed)
variable {L I J : ℕ → ℕ}

theorem block_fast (m : Fast L) : Fast (fun q => block (L q)) :=
  span_fast m (nplus m (fast_const 1))
theorem pairSize_fast (m : Fast L) : Fast (fun q => pairSize (L q)) :=
  nplus (block_fast m) (block_fast m)
theorem expense_fast (m : Fast L) : Fast (fun q => expense (L q)) :=
  nplus (count_fast m) (count_fast m)
theorem area_fast (m : Fast L) : Fast (fun q => area (L q)) :=
  nplus (nplus (nplus (recordSize_fast.comp m) (pairSize_fast m)) (expense_fast m))
    (fast_const 1)

theorem pick_fast (m : Fast L) (j : Fast J) : TableBits (fun q => pick (L q) (J q)) :=
  joinAt_fast (bits_fast m) (A:=fun _ => id) (fun {_} h => h)
    (interleave_fast (bits_fast m) (fun {_} hi => portField_fast m hi j))

theorem halves_fast (m : Fast L) : TableBits (fun q => halves (L q)) :=
  joinAt_fast (block_fast m) (pick_fast m (fast_const 0)) (pick_fast m (fast_const 2))

theorem both_fast (m : Fast L) : TableRows (fun q => both (L q)) :=
  concat_fast (count_fast m) (scan_fast (pairSize_fast m) (fast_const 0) m)
    (scan_fast (nplus (pairSize_fast m) (count_fast m)) (block_fast m) m)

theorem select_fast (m : Fast L) (i : Fast I) (j : Fast J) :
    TableBits (fun q => select (L q) (I q) (J q)) := by
  intro a ha
  simp only [select,ite_apply]
  refine A2TM.choose (p:=fun q => J q = 0) (nat_eq.comp (j.pair (fast_const 0)))
    (pos_fast (fast_const 0) m i ha) ?_
  refine A2TM.choose (p:=fun q => J q = 1) (nat_eq.comp (j.pair (fast_const 1)))
    (masked_fast (pairSize_fast m) m i ha) ?_
  exact A2TM.choose (p:=fun q => J q = 2) (nat_eq.comp (j.pair (fast_const 2)))
    (pos_fast (block_fast m) m i ha)
    (masked_fast (nplus (pairSize_fast m) (count_fast m)) m i ha)

theorem fields_fast (m : Fast L) : BinaryBank (fun q => fieldsAt (L q)) := by
  intro i hi j hj
  have h := (nat_sub.comp (hi.pair (fast_const 1))).pair (fast_const 4)
  simp only [fieldsAt,ite_apply,id_eq]
  exact A2TM.choose (p:=fun q => i q = 0) (nat_eq.comp (hi.pair (fast_const 0)))
    hj (select_fast m (TMDiv.nat_div.comp h) (TMDiv.nat_mod.comp h) hj)

theorem print (m : Fast L) (hm : ∀ q, 1 ≤ L q) :
    Uniform parameters (fun q => area (L q)) (fun q => convert (hm q)) := by
  have u := m.comp TMPair.unpair.fst
  exact wireBridge_print (recordSize_fast.comp m) (pairSize_fast m) (expense_fast m)
    (area_fast m) (r:=fun q => extract (L q)) (s:=fun q => restore (L q))
    ⟨firstPair_fast,halves_fast u⟩
    ⟨both_fast u,interleave_fast (bits_fast u) (fields_fast u)⟩
    (fun q => Frames.pos (hm q)) (fun q => nonempty (hm q)) (fun _ => Nat.lt_succ_self _)

theorem printed (m : Fast L) (hm : ∀ q, 1 ≤ L q) :
    Printed (fun q => ⟨area (L q),convert (hm q)⟩) :=
  ⟨area_fast m,print m hm,TMAdjoint.uniform_dagger (print m hm)⟩

end FourierSchur.RecursiveCompiler.Visits

end
end

-- Recursive Compiler Streams Bound
section

/-! Both rank scans have linear cost up to the same cubic logarithm
as the alphabet separator. The bound includes all wires on both sides. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.Visits
open Model SmallUniform OriginalAlphabet
open RowRecursionPrint (bits)
open RowRecursionPrint.Stage (allowance stable_bound)
open SchurSlice (W)
variable {M : ℕ}

theorem simple (M : ℕ) : M*(bits M+1) ≤ allowance M :=
  Nat.mul_le_mul_left M (Nat.le_self_pow (by decide) _)

theorem scan_charge (hm : 1≤M) : expense M ≤ 480*allowance M := by
  have ha := simple M
  have hM : 1 ≤ allowance M := hm.trans
    ((Nat.le_mul_of_pos_right M (Nat.succ_pos _)).trans ha)
  have u : RankScan.unit (bits M) M ≤ 16*(bits M+1) := by
    change 1+7*bits M+((1+5*bits M)+4*bits M) ≤ _
    omega
  have x : RankScan.cost M (bits M) ≤ 18*allowance M := by
    have f := Nat.mul_le_mul u (Nat.sub_le M 1)
    rw [Nat.mul_assoc, Nat.mul_comm (bits M+1)] at f
    unfold RankScan.cost
    omega
  have l := stable_bound hm (Nat.le_succ (bits M)) (Nat.zero_le (bits M+1))
  have r := stable_bound hm (Nat.le_succ (bits M)) (Nat.le_succ (bits M))
  have y : fee M ≤ 218*allowance M := by
    change stableCost M (bits M) 0 + (RankScan.cost M (bits M) +
      stableCost M (bits M) (bits M)) ≤ _
    omega
  have z : countPair (bits M)*M ≤ 11*allowance M := by
    have e : countPair (bits M) ≤ 11*(bits M+1) := by unfold countPair; omega
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left M e).trans
      (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left 11 ha)
  unfold expense count
  omega

theorem charge (hm : 1≤M) :
    (convert hm).length+6*area M ≤ 15000*allowance M := by
  have h := simple M
  have ht : bits M+1 ≤ allowance M := (Nat.le_mul_of_pos_left _ hm).trans h
  have hp : M*bits M ≤ allowance M := (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans h
  have hw : W M ≤ 5*allowance M :=
    (FourierCode.wires_le hm).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 5 hp)
  have hf : pairSize M ≤ 4*allowance M := by
    change bits M+M*bits M+(bits M+M*bits M) ≤ _
    omega
  refine (Nat.add_le_add_right (length hm) _).trans ?_
  have he := scan_charge hm
  unfold budget area
  omega
end FourierSchur.RecursiveCompiler.Visits

end
end
