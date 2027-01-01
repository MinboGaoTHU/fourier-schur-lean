import FourierSchur.CollectiveSwaps.One

-- Exterior Dual Dense Placed
section

/-! The explicit input layout with one common clock, an auxiliary prefix,
then the ordinary addressed letters and clean workspace. -/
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

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Dense
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorJoin (timeBits headBits title wide board embed SwapAction repeatGate tariff)
open GroupRows (field)
open SignalCopy (loc loc_fast)
open EffectiveLibraryBinary (nat_sub)
variable {s g e q b : ℕ} {G E N S M : ℕ → ℕ}

open PulseRoute (Source)
open Tape (attach)

def requests (hg : g = 2^q) := Unpack.table (q+1) (g+g)
  (by rw [hg,pow_succ,Nat.mul_two])

def dataRows (h : field K (g+g) w b ≤ n) (hg : g = 2^q) (x : PulseRoute.Source (q+1) w K) :=
  (transport (GroupRows.perm (g+g) h)).symm (ket (GroupRows.data b n (requests hg) x))

def installed (p e : ℕ) (h : field K (g+g) w b ≤ n) (hg : g = 2^q)
    (x : PulseRoute.Source (q+1) w K) :
    Space (active (timeBits p) g e n) →ₗᵢ[ℂ] Space (space K g q w b p e n) :=
  let S := timeBits p+g*e
  let P := Window.prepare S ((g+g)*n) K (g+g) (q+1) w (b^2)
  (Unpack.change S K (g+g) (q+1) w (b^2) ((g+g)*n)).toLinearIsometry.comp
    ((run P).symm.toLinearIsometry.comp (Window.embed S h (requests hg) x))

def physical (K g q w b p e n : ℕ) (x : PulseRoute.Source (q+1) w K) (z : Space (timeBits p+g*e)) :=
  Tape.attach z (ReachPad (Unpack.lower_bound K (g+g) (q+1) w (b^2) ((g+g)*n)) (ket (Unpack.plain x)))

theorem positioned (p e : ℕ) (h : field K (g+g) w b ≤ n) (hg : g = 2^q)
    (x : PulseRoute.Source (q+1) w K) (z : Space (timeBits p+g*e)) :
    installed p e h hg x (Tape.attach z (dataRows h hg x)) = physical K g q w b p e n x z := by
  have hp := Window.placed h (requests hg) x z
    ((transport (GroupRows.perm (g+g) h)).apply_symm_apply (ket (GroupRows.data b n (requests hg) x)))
  change Unpack.change _ _ _ _ _ _ _ ((run (Window.prepare _ _ _ _ _ _ _)).symm
    (Window.embed _ h (requests hg) x (Tape.attach z (dataRows h hg x)))) = _
  rw [dataRows,← hp,LinearIsometryEquiv.symm_apply_apply]
  exact Unpack.on_state (by rw [hg,pow_succ,Nat.mul_two]) x z _ _

theorem dispatch_run (p e : ℕ) (h : field K (g+g) w b ≤ n) (hg : g = 2^q)
    (x : PulseRoute.Source (q+1) w K) (V : Circuit (timeBits p+(e+n)))
    (v : Space (active (timeBits p) g e n)) :
    run (dispatch K g q w b p e n h V) (installed p e h hg x v) =
      installed p e h hg x (run (bankRun (timeBits p) g e n V) v) := by
  let S := timeBits p+g*e
  let P := Window.prepare S ((g+g)*n) K (g+g) (q+1) w (b^2)
  let A := Window.embed S h (requests hg) x
  let T := Unpack.change S K (g+g) (q+1) w (b^2) ((g+g)*n)
  change run _ (T ((run P).symm (A v))) = T ((run P).symm (A _))
  rw [dispatch]
  unfold T
  rw [Unpack.same_run]
  apply congrArg _
  unfold P A
  rw [Window.execute,Window.wrap,run_append,run_append,LinearIsometryEquiv.apply_symm_apply,
    Window.spun,run_dagger]

end Dense
end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Dense Forward
section

/-! A single reversible loader can serve every possible runtime length.
The original count is carried as an unchanged spectator. -/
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

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Dense
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorJoin (timeBits headBits title wide board embed SwapAction repeatGate tariff)
open GroupRows (field)
open SignalCopy (loc loc_fast)
open EffectiveLibraryBinary (nat_sub)
variable {s g e q b : ℕ} {G E N S M : ℕ → ℕ}

open SmallUniform hiding timeBits
open ExteriorMask (mask ctrl double)
open SmallValid (bits)
open PulseSlot.Variable.Physical.Query.Wire (masksAt nativeCode)
variable {u v j i a d : ℕ} {x : ℕ → Bool}

open ExteriorJoin (short raw toCall pairBank pair_before castWord recoverPorts)
variable {l z c : ℕ}

def shifted (d : ℕ) (x : ℕ → Bool) := fun i => x (d+i)
def shiftAddress (d : ℕ) (A : ℕ → ℕ) := fun i => d+A i

theorem read_shift {v : Bits n} {A : ℕ → ℕ} (h : Reads (shifted d x) A v) :
    Reads x (shiftAddress d A) v := h

theorem at_shift {v : Bits n} (h : AtBits x (0+d) v) :
    AtBits (shifted d x) 0 v := by
  intro i
  simpa only [shifted,Nat.zero_add] using h i

theorem fixed_shift (h : FixedPair x (d+n)) : FixedPair (shifted d x) n := by
  simp only [shifted,FixedPair,← Nat.add_assoc]
  exact h

theorem shift_safe {A : ℕ → ℕ} (h : Accepts (z+2) n A) :
    Accepts (d+z+rate a K) n (shiftAddress d A) := by
  intro i hi
  have hh := h _ hi
  unfold shiftAddress rate
  omega

def mixed (z d K l i : ℕ) :=
  if i < K then value z d K i else bitAddr z (decide (i-K<l))

theorem mixed_before (z d K l : ℕ) :
    Accepts (z+rate d K) ((K+K)*1) (mixed z d K l) := by
  intro i _
  unfold mixed
  split
  · exact prefix_before _ _ _ _ ‹_›
  unfold bitAddr rate
  split <;> omega

theorem mixed_read {q : ElementaryFixed.W p}
    (h : Reads x (value n d K) (mask K k)) (hz : FixedPair x n) :
    Reads x (mixed n d K l) (masksAt (ctrl K k l q)) := by
  intro i
  rw [ExteriorJoin.mask_at,mixed]
  split
  · rename_i hi
    exact h ⟨i.val,hi⟩
  exact bitAddr_run hz _

def ports (p K l j b d : ℕ) :=
  let z := short p K l j
  let n := d+z
  let clock := shiftAddress d id
  joinAt d id
    (joinAt (headBits p K) (joinAt (timeBits p) clock (value n d K))
      (joinAt (title p K)
        (joinAt (timeBits p) clock (joinAt 1 (fun _ => n) (mixed n d K l)))
        (shiftAddress d (interleave (bits b) (pairBank z p K l K j)))))

def forward (p K l j b d : ℕ) :
    BinaryMap (d+short p K l j) (d+wide p K b) where
  count := rate d K
  rows := maskTable (d+short p K l j) 0 d K
  out := ports p K l j b d
  pos := by unfold wide headBits timeBits; omega
  safe := prefix_safe (by omega)
  ready := by
    have hc := shift_safe (d:=d) (a:=d) (K:=K) (ExteriorJoin.clock_before p K l j)
    apply join_safe (fun i hi => by change i < _; omega)
    apply join_safe (join_safe hc (prefix_before _ _ _))
    exact join_safe (join_safe hc (join_safe (fun _ _ => by unfold rate;omega)
      (mixed_before _ _ _ _))) (shift_safe (interleave_safe (pair_before _ _ _ _ _ _)))

theorem extend_twice (K : ℕ) (hj : 0<j) (hb : 0<b) (h : j≤b)
    (u : Tableaux.Word k j) :
    ExteriorMask.extend K hb (castWord h (ExteriorMask.extend K hj u)) =
      ExteriorMask.extend K hb (castWord h u) := by
  funext i
  apply Fin.ext
  simp only [ExteriorMask.extend,dif_pos i.isLt,castWord,Fin.val_castLE]
  split <;> rfl

def encodedCount (a : Bits d) (c : ℕ) := ∀ i, a i = c.testBit i.val

theorem forward_run (K : ℕ) (hj : 0<j) (hb : 0<b) (h : j≤b)
    (q : ElementaryFixed.W p) (u : Tableaux.Word k j) (y : Tableaux.Word l j)
    (a : Bits d) (hc : c < 2^d) (ha : encodedCount a c) (hk : narrowed K c = k) :
    ComputesBits (forward p K l j b d)
      (join a (raw q (ExteriorMask.extend K hj u) y))
      (join a (toCall K hb h q u y)) := by
  intro v hv hu
  obtain ⟨ha₀,hv⟩ := at_join.mp hv
  have hcnt : Encodes v d (fun i => 0+i) c := fun i hi =>
    (ha₀ ⟨i,hi⟩).trans (ha _)
  obtain ⟨hz,hm⟩ := prefix_run hc hcnt hu
  rw [hk] at hm
  have h₀ : Reads v id a := by simpa only [AtBits,Reads,Nat.zero_add,id] using ha₀
  apply Reads.joined h₀
  have ht := at_shift hv
  obtain ⟨hq,hw⟩ := at_join.mp ht
  obtain ⟨hq,hy⟩ := at_join.mp hq
  have hclock : Reads (shifted d v) id (code q) := by
    intro i
    have e := hq i
    rw [Nat.zero_add] at e
    exact e
  have he : Reads v (fun _ => d+short p K l j) (code false) := fun _ => hz.1
  have hm₁ := mixed_read (q:=q) (l:=l) hm hz
  have hp := ExteriorJoin.pair_read K hb h hy hw (fixed_shift hz)
  rw [double,extend_twice] at hp
  unfold toCall ExteriorJoin.active nativeCode
  rw [ExteriorJoin.fields_as_packed]
  exact ((read_shift hclock).joined hm).joined
    (((read_shift hclock).joined (he.joined hm₁)).joined (read_shift (digitLetters_write hp)))

end Dense
end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Dense Mask TM
section

/-! Gate addressing for conversion from the protected binary count to
a clipped prefix. All comparisons are written by one uniform program. -/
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

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Dense
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorJoin (timeBits headBits title wide board embed SwapAction repeatGate tariff)
open GroupRows (field)
open SignalCopy (loc loc_fast)
open EffectiveLibraryBinary (nat_sub)
variable {s g e q b : ℕ} {G E N S M : ℕ → ℕ}

open SmallUniform
variable {u v j i a d : ℕ} {x : ℕ → Bool}

variable {Z A D H I : ℕ → ℕ}

theorem digits_fast (hd : Fast D) (hh : Fast H) :
    Fast (fun z => digits (D z) (H z)) :=
  fadd hd (index_fast.comp (fadd hh (fast_const 1)))

theorem stride_fast (hd : Fast D) (hh : Fast H) :
    Fast (fun z => stride (D z) (H z)) :=
  fadd (fast_const 1) (fmul (fast_const 7) (digits_fast hd hh))

theorem checks_fast (hd : Fast D) (hh : Fast H) :
    Fast (fun z => checks (D z) (H z)) :=
  fmul (stride_fast hd hh) (fadd hh (fast_const 1))

theorem rate_fast (hd : Fast D) (hh : Fast H) :
    Fast (fun z => rate (D z) (H z)) :=
  fadd (fast_const 2) (fadd (checks_fast hd hh) (fmul (fast_const 4) hh))

theorem bus_fast (hz : Fast Z) (ha : Fast A) (hd : Fast D) :
    TableBits (fun z => bus (Z z) (A z) (D z)) :=
  joinAt_fast hd (fun {_} hi => fadd ha hi) (fixedWord_fast hz (fast_const 0))

theorem flagAt_fast (hz : Fast Z) (hd : Fast D) (hh : Fast H) (hi : Fast I) :
    Fast (fun z => flagAt (Z z) (D z) (H z) (I z)) :=
  fadd (fadd (fadd hz (fast_const 2)) (fmul (stride_fast hd hh) hi))
    (fmul (fast_const 7) (digits_fast hd hh))

theorem value_fast (hz : Fast Z) (hd : Fast D) (hh : Fast H) :
    TableBits (fun z => value (Z z) (D z) (H z)) :=
  fun {_} hi => fadd (fadd (fadd (fadd hz (fast_const 2)) (checks_fast hd hh))
    (fmul (fast_const 4) hi)) (fast_const 3)

theorem maskTable_fast (hz : Fast Z) (ha : Fast A) (hd : Fast D) (hh : Fast H) :
    TableRows (fun z => maskTable (Z z) (A z) (D z) (H z)) := by
  intro i hi
  refine concat_fast (fast_const 2) firstPair_fast ?_ hi
  intro j hj
  refine concat_fast (checks_fast hd hh) ?_ ?_ hj
  · intro l hl
    refine tile_fast (stride_fast hd hh) hl ?_
    intro a b ha' hb'
    exact compare_fast (fadd (fadd hz (fast_const 2)) (fmul (stride_fast hd hh) ha'))
      (fixedWord_fast hz ha') (bus_fast hz ha hd) hb'
  intro l hl
  refine tile_fast (fast_const 4) hl ?_
  intro a b ha' hb'
  exact select_fast (fadd (fadd (fadd hz (fast_const 2)) (checks_fast hd hh))
    (fmul (fast_const 4) ha')) hz (flagAt_fast hz hd hh ha') (flagAt_fast hz hd hh hh) hb'

end Dense
end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Dense Extract
section

/-! Evaluate every active wire of a gathered computational basis word:
the clock is common, the auxiliary word is private, and the data comes
from the indicated group tagged by the active mask. -/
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

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Dense
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorJoin (timeBits headBits title wide board embed SwapAction repeatGate tariff)
open GroupRows (field)
open SignalCopy (loc loc_fast)
open EffectiveLibraryBinary (nat_sub)
variable {s g e q b : ℕ} {G E N S M : ℕ → ℕ}

open GridTensorCore (read read_at)

def bankBits (h : field K (g+g) w b ≤ n) (hg : g = 2^q)
    (x : PulseRoute.Source (q+1) w K) : Bits ((g+g)*n) :=
  GroupRows.data b n (requests hg) x ∘ GroupRows.perm (g+g) h

theorem bank_data (h : field K (g+g) w b ≤ n) (hg : g = 2^q)
    (x : PulseRoute.Source (q+1) w K) : dataRows h hg x = ket (bankBits h hg x) := by
  apply (transport (GroupRows.perm (g+g) h)).injective
  rw [dataRows,LinearIsometryEquiv.apply_symm_apply,transport_ket,bankBits,
    Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]

def rowBits (h : field K (g+g) w b ≤ n) (hg : g = 2^q)
    (x : PulseRoute.Source (q+1) w K) (i : Fin g) :=
  PulseSlot.padInput h (GroupRows.bits (w:=w) (b:=b)
    ((PulseRoute.bank (b^2) (requests hg) x).2 (Fin.natAdd g i)))

theorem bank_read (h : field K (g+g) w b ≤ n) (hg : g = 2^q)
    (x : PulseRoute.Source (q+1) w K) (i : Fin g) :
    GridTensorCore.read (Hot.rows (g+g) n) (bankBits h hg x) (Fin.natAdd g i) = rowBits h hg x i :=
  GroupRows.read_data h (requests hg) x (Fin.natAdd g i)

theorem pins_read (i : Fin g) (u : Bits s) (v : Bits (g*e)) (x : Bits ((g+g)*n)) :
    join (join u v) x ∘ pins s e n i =
      join u (join (GridTensorCore.read (Hot.rows g e) v i) (GridTensorCore.read (Hot.rows (g+g) n) x (Fin.natAdd g i))) := by
  apply bits_ext
  · intro j
    rw [Function.comp_apply,time_at,join_left,join_left,join_left]
  intro j
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin e ⊕ Fin n ≃ _).surjective j
  cases j with
  | inl j =>
    change join _ _ (pins _ _ _ _ (right _ _ (left _ _ j))) =
      join _ _ (right _ _ (left _ _ j))
    rw [aux_at,join_left,join_right,join_right,join_left]
    rfl
  | inr j =>
    change join _ _ (pins _ _ _ _ (right _ _ (right _ _ j))) =
      join _ _ (right _ _ (right _ _ j))
    rw [row_at,join_right,join_right,join_right]
    rfl

end Dense
end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Dense Backward
section

/-! Recover all the original count bits, including in the overflow
case, and erase the dynamically constructed control masks. -/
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

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Dense
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorJoin (timeBits headBits title wide board embed SwapAction repeatGate tariff)
open GroupRows (field)
open SignalCopy (loc loc_fast)
open EffectiveLibraryBinary (nat_sub)
variable {s g e q b : ℕ} {G E N S M : ℕ → ℕ}

open SmallUniform hiding timeBits
open ExteriorMask (mask ctrl double)
open SmallValid (bits)
open PulseSlot.Variable.Physical.Query.Wire (masksAt nativeCode)
variable {u v j i a d : ℕ} {x : ℕ → Bool}

open ExteriorJoin (short raw toCall pairBank pair_before castWord recoverPorts)
variable {l z c : ℕ}

def backward (p d : ℕ) (hl : l ≤ K) (h : j ≤ b) :
    BinaryMap (d+wide p K b) (d+short p K l j) where
  count := 2
  rows := firstPair
  out := joinAt d id (shiftAddress d (recoverPorts p K K j b))
  pos := by unfold short timeBits;omega
  safe := firstPair_safe _
  ready := by
    apply join_safe (fun i hi => by change i < _; omega)
    intro i hi
    have he : recoverPorts p K K j b i < wide p K b+2 :=
      (ExteriorJoin.backward p (le_refl K) hl h).ready i hi
    unfold shiftAddress
    omega

theorem recover_read (hl : l ≤ K) (hj : 0<j) (hb : 0<b) (h : j≤b)
    (q : ElementaryFixed.W p) (u : Tableaux.Word k j) (y : Tableaux.Word l j)
    (hv : AtBits x 0 (toCall K hb h q u y)) :
    Reads x (recoverPorts p K K j b) (raw q (ExteriorMask.extend K hj u) y) := by
  unfold toCall ExteriorJoin.active nativeCode at hv
  rw [ExteriorJoin.fields_as_packed] at hv
  obtain ⟨hc,ha⟩ := at_join.mp hv
  have hq : Reads x id (code q) := by
    have hp := (at_join.mp hc).1
    simpa only [AtBits,Reads,Nat.zero_add,id] using hp
  have hh := digitLetters_read (at_join.mp ha).2
  apply Reads.joined
  · apply Reads.joined hq
    apply digitLetters_write
    intro i t ht
    have he := hh (i.castAdd K) t (ht.trans_le (Nat.clog_mono_right 2 h))
    rw [double,Fin.append_left,← extend_twice K hj hb h u,ExteriorMask.extend,dif_pos i.isLt] at he
    rw [ExteriorJoin.fromLetters,Nat.zero_add i.val]
    exact he
  apply digitLetters_write
  intro i t ht
  have he := hh (Fin.natAdd K (Fin.castLE hl i)) t (ht.trans_le (Nat.clog_mono_right 2 h))
  rw [double,Fin.append_right,ExteriorMask.extend,dif_pos (show (Fin.castLE hl i).val < l from i.isLt)] at he
  exact he

theorem backward_run (hl : l ≤ K) (hj : 0<j) (hb : 0<b) (h : j≤b)
    (q : ElementaryFixed.W p) (u : Tableaux.Word k j) (y : Tableaux.Word l j) (a : Bits d) :
    ComputesBits (backward p d hl h)
      (join a (toCall K hb h q u y)) (join a (raw q (ExteriorMask.extend K hj u) y)) := by
  intro v hv _
  obtain ⟨ha,hb'⟩ := at_join.mp hv
  have h₀ : Reads v id a := by simpa only [AtBits,Reads,Nat.zero_add,id] using ha
  exact h₀.joined (read_shift (recover_read hl hj hb h q u y (at_shift hb')))

abbrev crossing (p d K l j b : ℕ) :=
  (d+short p K l j)+(d+wide p K b)+rate d K+2+3

def loadGate (p d : ℕ) (hl : l ≤ K) (h : j ≤ b) : Circuit (crossing p d K l j b) :=
  codec (forward p K l j b d) (backward p d hl h)

theorem load_run (hl : l ≤ K) (hj : 0<j) (hb : 0<b) (h : j≤b)
    (q : ElementaryFixed.W p) (u : Tableaux.Word k j) (y : Tableaux.Word l j)
    (a : Bits d) (hc : c < 2^d) (ha : encodedCount a c) (hk : narrowed K c = k) :
    run (loadGate p d hl h) (ReachPad (by change d+short p K l j ≤ _; unfold crossing;omega)
      (ket (join a (raw q (ExteriorMask.extend K hj u) y)))) =
    ReachPad (by change d+wide p K b ≤ _; unfold crossing;omega)
      (ket (join a (toCall K hb h q u y))) :=
  codec_run (forward_run K hj hb h q u y a hc ha hk) (backward_run hl hj hb h q u y a)

theorem load_fee (p d : ℕ) (hl : l ≤ K) (h : j ≤ b) :
    (loadGate p d hl h).length ≤
      12*(rate d K+2)+(d+short p K l j)+2*(d+wide p K b) :=
  codec_fee _ _

end Dense
end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Dense Joint
section

/-! The exact in-place conversion of a count-controlled group of
arbitrary entangled data letters and an alternating auxiliary word. -/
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

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Dense
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorJoin (timeBits headBits title wide board embed SwapAction repeatGate tariff)
open GroupRows (field)
open SignalCopy (loc loc_fast)
open EffectiveLibraryBinary (nat_sub)
variable {s g e q b : ℕ} {G E N S M : ℕ → ℕ}

open SmallUniform hiding timeBits
open ExteriorMask (mask ctrl double)
open SmallValid (bits)
open PulseSlot.Variable.Physical.Query.Wire (masksAt nativeCode)
variable {u v j i a d : ℕ} {x : ℕ → Bool}

open ExteriorJoin (short raw toCall pairBank pair_before castWord recoverPorts)
variable {l z c : ℕ}

open SmallCycleControl (tagged)
open OriginalAlphabet.RowMove (tagged_ket)
open ExteriorJoin (adjust phaseGate baseWidth front inputWidth fit prepared)
open ExteriorCompress (longSlice longWidth long_le physical_open loaded)
open SchurControl (carry)
variable {M : ℕ}

def localWords (K : ℕ) (hj : 0<j) (t : ElementaryFixed.W p)
    (v : HaarPair.Joint k l j) : Space (short p K l j) :=
  ∑ i, v i • ket (raw t (ExteriorMask.extend K hj i.1) i.2)

theorem load_joint (hl : l ≤ K) (hj : 0<j) (hb : 0<b) (h : j≤b)
    (t : ElementaryFixed.W p) (v : HaarPair.Joint k l j)
    (a : Bits d) (hc : c < 2^d) (ha : encodedCount a c) (hk : narrowed K c = k)
    (hk' : k≤K) :
    run (loadGate p d hl h) (ReachPad (by unfold crossing;omega)
      (tagged a (localWords K hj t v))) =
    ReachPad (by unfold crossing;omega) (tagged a
      (prepared hk' hl hb t (padJoint k l (Fin.castLEEmb h) v))) := by
  rw [ExteriorJoin.prepared_pad]
  simp only [localWords,tagged,map_sum,map_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg (fun z => v i • z) ?_
  have hp : d+short p K l j ≤ crossing p d K l j b := by unfold crossing;omega
  have hq : d+wide p K b ≤ crossing p d K l j b := by unfold crossing;omega
  exact (congrArg (fun y => run (loadGate p d hl h) (ReachPad hp y)) (tagged_ket _ _)).trans
    ((load_run hl hj hb h t i.1 i.2 a hc ha hk).trans (congrArg (ReachPad hq) (tagged_ket _ _).symm))

theorem local_long (K : ℕ) (hr : 0<r) (f : ExteriorDual.Vector k r) (q : ElementaryFixed.W p) :
    localWords K (by omega) q (woven k r f) =
      ∑ w : ExteriorDual.Letters k r,
        tagged (join (code q) (code (digitInput (ExteriorMask.extend K (by omega) w)))) (longSlice f w) := by
  rw [localWords,Fintype.sum_prod_type]
  simp only [longSlice,tagged,map_sum,map_smul]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ =>
    congrArg (fun z => woven k r f (w,i) • z) ?_
  exact (tagged_ket _ _).symm

theorem phase_local (K : ℕ) (q : ElementaryFixed.W p) (hr : 0<r) (dual : Bool) {f : ExteriorDual.Vector k r}
    (hf : supported f) :
    run (phaseGate p K hr dual) (ReachPad (fit p K r) (localWords K (by omega) q (woven k r f))) =
      ReachPad (fit p K r) (localWords K (by omega) q (woven k r (adjust dual f))) := by
  cases dual
  · rfl
  rw [local_long K hr,local_long K hr]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  let z : Bits (front p K r) := join (code q) (code (digitInput (ExteriorMask.extend K (by omega) w)))
  have he (v : Space (longWidth r)) : ReachPad (fit p K r) (tagged z v) =
      tagged z (ReachPad (long_le r) v) := ClockLift.Stripe.pad (long_le r) z v
  calc
    _ = run (carry (front p K r) (ExteriorCompress.hodge hr)) (tagged z (loaded f w)) :=
      congrArg (run (carry (front p K r) (ExteriorCompress.hodge hr))) (he (longSlice f w))
    _ = tagged z (run (ExteriorCompress.hodge hr) (loaded f w)) := ShuffleLift.slot_run _ _ _ _
    _ = tagged z (loaded (unstar f) w) := congrArg (tagged z) (physical_open hr hf w)
    _ = _ := (he (longSlice (unstar f) w)).symm

end Dense
end FourierSchur.ExteriorDual

end
end
