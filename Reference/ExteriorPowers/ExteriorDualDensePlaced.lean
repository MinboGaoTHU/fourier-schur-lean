import Reference.CollectiveSwaps.One

-- Exterior Dual Dense Placed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    installed p e h hg x (Tape.attach z (dataRows h hg x)) = physical K g q w b p e n x z := by sorry

theorem dispatch_run (p e : ℕ) (h : field K (g+g) w b ≤ n) (hg : g = 2^q)
    (x : PulseRoute.Source (q+1) w K) (V : Circuit (timeBits p+(e+n)))
    (v : Space (active (timeBits p) g e n)) :
    run (dispatch K g q w b p e n h V) (installed p e h hg x v) =
      installed p e h hg x (run (bankRun (timeBits p) g e n V) v) := by sorry

end Dense
end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Dense Forward
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Reads x (shiftAddress d A) v := by sorry

theorem at_shift {v : Bits n} (h : AtBits x (0+d) v) :
    AtBits (shifted d x) 0 v := by sorry

theorem fixed_shift (h : FixedPair x (d+n)) : FixedPair (shifted d x) n := by sorry

theorem shift_safe {A : ℕ → ℕ} (h : Accepts (z+2) n A) :
    Accepts (d+z+rate a K) n (shiftAddress d A) := by sorry

def mixed (z d K l i : ℕ) :=
  if i < K then value z d K i else bitAddr z (decide (i-K<l))

theorem mixed_before (z d K l : ℕ) :
    Accepts (z+rate d K) ((K+K)*1) (mixed z d K l) := by sorry

theorem mixed_read {q : ElementaryFixed.W p}
    (h : Reads x (value n d K) (mask K k)) (hz : FixedPair x n) :
    Reads x (mixed n d K l) (masksAt (ctrl K k l q)) := by sorry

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
      ExteriorMask.extend K hb (castWord h u) := by sorry

def encodedCount (a : Bits d) (c : ℕ) := ∀ i, a i = c.testBit i.val

theorem forward_run (K : ℕ) (hj : 0<j) (hb : 0<b) (h : j≤b)
    (q : ElementaryFixed.W p) (u : Tableaux.Word k j) (y : Tableaux.Word l j)
    (a : Bits d) (hc : c < 2^d) (ha : encodedCount a c) (hk : narrowed K c = k) :
    ComputesBits (forward p K l j b d)
      (join a (raw q (ExteriorMask.extend K hj u) y))
      (join a (toCall K hb h q u y)) := by sorry

end Dense
end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Dense Mask TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun z => digits (D z) (H z)) := by sorry

theorem stride_fast (hd : Fast D) (hh : Fast H) :
    Fast (fun z => stride (D z) (H z)) := by sorry

theorem checks_fast (hd : Fast D) (hh : Fast H) :
    Fast (fun z => checks (D z) (H z)) := by sorry

theorem rate_fast (hd : Fast D) (hh : Fast H) :
    Fast (fun z => rate (D z) (H z)) := by sorry

theorem bus_fast (hz : Fast Z) (ha : Fast A) (hd : Fast D) :
    TableBits (fun z => bus (Z z) (A z) (D z)) := by sorry

theorem flagAt_fast (hz : Fast Z) (hd : Fast D) (hh : Fast H) (hi : Fast I) :
    Fast (fun z => flagAt (Z z) (D z) (H z) (I z)) := by sorry

theorem value_fast (hz : Fast Z) (hd : Fast D) (hh : Fast H) :
    TableBits (fun z => value (Z z) (D z) (H z)) := by sorry

theorem maskTable_fast (hz : Fast Z) (ha : Fast A) (hd : Fast D) (hh : Fast H) :
    TableRows (fun z => maskTable (Z z) (A z) (D z) (H z)) := by sorry

end Dense
end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Dense Extract
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (x : PulseRoute.Source (q+1) w K) : dataRows h hg x = ket (bankBits h hg x) := by sorry

def rowBits (h : field K (g+g) w b ≤ n) (hg : g = 2^q)
    (x : PulseRoute.Source (q+1) w K) (i : Fin g) :=
  PulseSlot.padInput h (GroupRows.bits (w:=w) (b:=b)
    ((PulseRoute.bank (b^2) (requests hg) x).2 (Fin.natAdd g i)))

theorem bank_read (h : field K (g+g) w b ≤ n) (hg : g = 2^q)
    (x : PulseRoute.Source (q+1) w K) (i : Fin g) :
    GridTensorCore.read (Hot.rows (g+g) n) (bankBits h hg x) (Fin.natAdd g i) = rowBits h hg x i := by sorry

theorem pins_read (i : Fin g) (u : Bits s) (v : Bits (g*e)) (x : Bits ((g+g)*n)) :
    join (join u v) x ∘ pins s e n i =
      join u (join (GridTensorCore.read (Hot.rows g e) v i) (GridTensorCore.read (Hot.rows (g+g) n) x (Fin.natAdd g i))) := by sorry

end Dense
end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Dense Backward
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Reads x (recoverPorts p K K j b) (raw q (ExteriorMask.extend K hj u) y) := by sorry

theorem backward_run (hl : l ≤ K) (hj : 0<j) (hb : 0<b) (h : j≤b)
    (q : ElementaryFixed.W p) (u : Tableaux.Word k j) (y : Tableaux.Word l j) (a : Bits d) :
    ComputesBits (backward p d hl h)
      (join a (toCall K hb h q u y)) (join a (raw q (ExteriorMask.extend K hj u) y)) := by sorry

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
      (ket (join a (toCall K hb h q u y))) := by sorry

theorem load_fee (p d : ℕ) (hl : l ≤ K) (h : j ≤ b) :
    (loadGate p d hl h).length ≤
      12*(rate d K+2)+(d+short p K l j)+2*(d+wide p K b) := by sorry

end Dense
end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Dense Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (prepared hk' hl hb t (padJoint k l (Fin.castLEEmb h) v))) := by sorry

theorem local_long (K : ℕ) (hr : 0<r) (f : ExteriorDual.Vector k r) (q : ElementaryFixed.W p) :
    localWords K (by omega) q (woven k r f) =
      ∑ w : ExteriorDual.Letters k r,
        tagged (join (code q) (code (digitInput (ExteriorMask.extend K (by omega) w)))) (longSlice f w) := by sorry

theorem phase_local (K : ℕ) (q : ElementaryFixed.W p) (hr : 0<r) (dual : Bool) {f : ExteriorDual.Vector k r}
    (hf : supported f) :
    run (phaseGate p K hr dual) (ReachPad (fit p K r) (localWords K (by omega) q (woven k r f))) =
      ReachPad (fit p K r) (localWords K (by omega) q (woven k r (adjust dual f))) := by sorry

end Dense
end FourierSchur.ExteriorDual

end
end
