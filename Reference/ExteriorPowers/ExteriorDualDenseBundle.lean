import Reference.ExteriorPowers.ExteriorFlowBinary
import Reference.ExteriorPowers.ExteriorDualDensePlaced
import Reference.CollectiveSwaps.Seed
import Reference.CollectiveSwaps.WideCeiling
import Reference.PulseGeneration.RouteInsertRateDense
import Reference.CircuitPrimitives.SmallQFTLog

-- Exterior Dual Dense Bundle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same loader and inverse are generated for all counts. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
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
variable {s g e q b : ℕ} {G E N S : ℕ → ℕ}

open SmallUniform hiding timeBits
open ExteriorMask (mask ctrl double)
open SmallValid (bits)
open PulseSlot.Variable.Physical.Query.Wire (masksAt nativeCode)
variable {u v j i a d : ℕ} {x : ℕ → Bool}

open ExteriorJoin (short raw toCall pairBank pair_before castWord recoverPorts)
variable {l z c : ℕ}

variable {P H L J B D Z : ℕ → ℕ}

theorem shift_fast {X : ℕ → ℕ → ℕ} (hd : Fast D) (hx : TableBits X) :
    TableBits (fun z => shiftAddress (D z) (X z)) := by sorry

theorem source_fast : TableBits (fun _ : ℕ => id) := by sorry

theorem mixed_fast (hz : Fast Z) (hd : Fast D) (hh : Fast H) (hl : Fast L) :
    TableBits (fun z => mixed (Z z) (D z) (H z) (L z)) := by sorry

theorem ports_fast (hp : Fast P) (hh : Fast H) (hl : Fast L)
    (hj : Fast J) (hb : Fast B) (hd : Fast D) :
    TableBits (fun z => ports (P z) (H z) (L z) (J z) (B z) (D z)) := by sorry

theorem forward_print (hp : Fast P) (hh : Fast H) (hl : Fast L)
    (hj : Fast J) (hb : Fast B) (hd : Fast D) :
    BinaryPrinted (fun z => forward (P z) (H z) (L z) (J z) (B z) (D z)) := by sorry

theorem backward_print (hp : Fast P) (hh : Fast H)
    (hj : Fast J) (hb : Fast B) (hd : Fast D)
    (hlh : ∀ z, L z ≤ H z) (he : ∀ z, J z ≤ B z) :
    BinaryPrinted (fun z => backward (P z) (D z) (hlh z) (he z)) := by sorry

theorem load_print (hp : Fast P) (hh : Fast H) (hl : Fast L)
    (hj : Fast J) (hb : Fast B) (hd : Fast D)
    (hlh : ∀ z, L z ≤ H z) (he : ∀ z, J z ≤ B z) :
    let F := fun z => forward (P z) (H z) (L z) (J z) (B z) (D z)
    let G := fun z => backward (P z) (D z) (hlh z) (he z)
    Fast (fun z => bridgeRoom (F z) (G z)) ∧
      Uniform parameters _ (fun z => codec (F z) (G z)) := by sorry

end Dense
end FourierSchur.ExteriorDual
end

/-! Actual phase, runtime-mask loader and H⁺ register preparation with
clean ancillas. One circuit works for all clipped lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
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
variable {s g e q b : ℕ} {G E N S : ℕ → ℕ}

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

abbrev leg (p d K r b n : ℕ) :=
  (d+baseWidth p K r) + crossing p d K (r*r) (r+r) b + (d+(headBits p K+n))

theorem fit_leg (p d K r b n : ℕ) :
    d+inputWidth p K r ≤ leg p d K r b n := by sorry

theorem fit_board (p d K r b n : ℕ) :
    d+(headBits p K+n) ≤ leg p d K r b n := by sorry

def enter (p d n : ℕ) (hr : 0<r) (hl : r*r ≤ K) (h : r+r ≤ b) (dual : Bool) :
    Circuit (leg p d K r b n) :=
  widen (by unfold leg;omega) (carry d (phaseGate p K hr dual)) ++
    widen (by unfold leg;omega) (loadGate p d hl h)

def loadedState (K b n : ℕ) (hr : 0<r) (a : Bits d) (t : ElementaryFixed.W p)
    (f : Vector k r) :=
  ReachPad (fit_leg p d K r b n) (tagged a (localWords K (by omega) t (woven k r f)))

theorem clipped_le (h : narrowed K c = k) : k ≤ K := by sorry

theorem tagged_phase (K : ℕ) (hr : 0<r) (dual : Bool)
    (a : Bits d) (t : ElementaryFixed.W p) {f : Vector k r} (hf : supported f) :
    run (carry d (phaseGate p K hr dual))
      (ReachPad (Nat.add_le_add_left (fit p K r) d)
        (tagged a (localWords K (by omega) t (woven k r f)))) =
      ReachPad (Nat.add_le_add_left (fit p K r) d)
        (tagged a (localWords K (by omega) t (woven k r (adjust dual f)))) := by sorry

theorem fit_ready (p d K r b n : ℕ) : d+wide p K b ≤ leg p d K r b n := by sorry

theorem enter_ready (n : ℕ) (hr : 0<r) (hl : r*r ≤ K) (h : r+r ≤ b) (dual : Bool)
    (a : Bits d) (hc : c < 2^d) (ha : encodedCount a c) (hk : narrowed K c = k)
    (t : ElementaryFixed.W p) {f : Vector k r} (hf : supported f) :
    run (enter p d n hr hl h dual) (loadedState K b n hr a t f) =
      ReachPad (fit_ready p d K r b n)
        (tagged a (prepared (clipped_le hk) hl (by omega) t (embed h dual f))) := by sorry

theorem enter_board (hN : nativeWidth p K b ≤ n) (hr : 0<r)
    (hl : r*r ≤ K) (h : r+r ≤ b) (dual : Bool)
    (a : Bits d) (hc : c < 2^d) (ha : encodedCount a c) (hk : narrowed K c = k)
    (t : ElementaryFixed.W p) {f : Vector k r} (hf : supported f) :
    run (enter p d n hr hl h dual) (loadedState K b n hr a t f) =
      ReachPad (fit_board p d K r b n)
        (tagged a (board hN (clipped_le hk) hl (by omega) t (embed h dual f))) := by sorry

end Dense
end FourierSchur.ExteriorDual
end

/-! Dynamic masked exterior evolution for both polarities, with the
original count returned unmodified. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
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
variable {s g e q b : ℕ} {G E N S : ℕ → ℕ}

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

variable {U : Circuit n} {ε y : ℝ} {D : ℕ}

def perform (p d m : ℕ) (hr : 0<r) (hl : r*r ≤ K) (h : r+r ≤ b)
    (dual : Bool) (U : Circuit n) : Circuit (leg p d K r b n) :=
  enter p d n hr hl h dual ++
  widen (fit_board p d K r b n) (carry d (repeatGate p K m dual U)) ++
  dagger (enter p d n hr hl h dual)

theorem masked_error (hu : SwapAction U p K b ε) (hr : 0<r)
    (hl : r*r ≤ K) (h : r+r ≤ b) (dual : Bool)
    (a : Bits d) (hc : c < 2^d) (ha : encodedCount a c) (hk : narrowed K c = k)
    (hw : r ≤ D) (hD : D ≤ b) (hm : b = m*r)
    {f : Vector k r} (hf : supported f) (hd : dataWidth D f) (hy : |y| ≤ 1) :
    let F := perform p d m hr hl h dual U
    let X := loadedState K b n hr a (ElementaryFixed.quant p y) f
    let Y := loadedState K b n hr a (ElementaryFixed.quant p y) (pulse k r dual y f)
    ‖run F X - Y‖ ≤ tariff p k m ε * ‖f‖ ∧
    ‖run (dagger F) Y - X‖ ≤ tariff p k m ε * ‖f‖ := by sorry

theorem perform_trace (p d m : ℕ) (hr : 0<r) (hl : r*r ≤ K) (h : r+r ≤ b)
    (dual : Bool) (U : Circuit n) :
    Trace U (perform p d m hr hl h dual U) m := by sorry

def rowCharge (p d K r b m : ℕ) :=
  2*(50000*r^2*ExteriorCompress.level r^3 +
    (12*(rate d K + 2) + (d+short p K (r*r) (r+r)) + 2*(d+wide p K b))) +
    m*2 + K*(p+3)

theorem perform_fee (p d m : ℕ) (hr : 0<r) (hl : r*r ≤ K) (h : r+r ≤ b)
    (dual : Bool) (U : Circuit n) :
    (perform p d m hr hl h dual U).length ≤ rowCharge p d K r b m + m*U.length := by sorry

theorem perform_positive (p d : ℕ) (hm : 0<m) (hr : 0<r) (hl : r*r ≤ K) (h : r+r ≤ b)
    (dual : Bool) (U : Circuit n) :
    0 < (perform p d m hr hl h dual U).length := by sorry

end Dense
end FourierSchur.ExteriorDual
end

/-! The runtime length does not enter the classical request to the printer. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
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
variable {s g e q b : ℕ} {G E N S : ℕ → ℕ}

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

variable {P D H B A C R₀ : ℕ → ℕ}

theorem perform_print {V : ∀ z, Circuit (A z)}
    (hp : Fast P) (hd : Fast D) (hh : Fast H) (hr : Fast R₀) (hb : Fast B)
    (ha : Fast A) (hm : Fast C) (hrp : ∀ z, 0 < R₀ z) (hl : ∀ z, R₀ z*R₀ z ≤ H z)
    (h : ∀ z, R₀ z+R₀ z ≤ B z) (hv : Uniform parameters A V) (dual : Bool) :
    let L := fun z => leg (P z) (D z) (H z) (R₀ z) (B z) (A z)
    let F := fun z => perform (P z) (D z) (C z) (hrp z) (hl z) (h z) dual (V z)
    Fast L ∧ Uniform parameters L F ∧ Uniform parameters L (fun z => dagger (F z)) := by sorry

end Dense
end FourierSchur.ExteriorDual
end

/-! Physical time, auxiliary, count and data registers are permuted into
count, time, data and auxiliary, leaving all remaining wires unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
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
variable {s g e q b : ℕ} {G E N S : ℕ → ℕ}

variable {u d : ℕ}

variable {D A : ℕ → ℕ}

theorem order_print (hs : Fast S) (he : Fast E) (hd : Fast D) (hu : Fast A) (hn : Fast N)
    (h : ∀ z, D z + S z + A z + E z ≤ N z)
    {V : ∀ z, Circuit (N z)} (hv : Uniform parameters N V) :
    Uniform parameters N (fun z => relabel (order (h z)) (V z)) := by sorry

end Dense
end FourierSchur.ExteriorDual
end

/-! Expose the shared time, auxiliary word and count-first data row in
the physical order used by the stable sorter. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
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
variable {s g e q b : ℕ} {G E N S : ℕ → ℕ}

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

abbrev envelope (p d K r b n : ℕ) := timeBits p+(longWidth r+leg p d K r b n)

theorem extra_room (p d K r b n : ℕ) : leg p d K r b n ≤ envelope p d K r b n := by sorry

theorem full_room (p d K r b n : ℕ) :
    d+timeBits p+K*SmallValid.bits (r+r)+longWidth r ≤ envelope p d K r b n := by sorry

def relay (p d m : ℕ) (hr : 0<r) (hl : r*r ≤ K) (h : r+r ≤ b)
    (dual : Bool) (U : Circuit n) : Circuit (envelope p d K r b n) :=
  relabel (order (full_room p d K r b n))
    (widen (extra_room p d K r b n) (perform p d m hr hl h dual U))

def relayState (K b n : ℕ) (hr : 0<r) (a : Bits d) (t : ElementaryFixed.W p)
    (f : Vector k r) :=
  transport (order (full_room p d K r b n))
    (ReachPad (extra_room p d K r b n) (loadedState K b n hr a t f))

theorem relay_fee (p d m : ℕ) (hr : 0<r) (hl : r*r ≤ K) (h : r+r ≤ b)
    (dual : Bool) (U : Circuit n) :
    (relay p d m hr hl h dual U).length ≤ rowCharge p d K r b m + m*U.length := by sorry

theorem relay_trace (p d m : ℕ) (hr : 0<r) (hl : r*r ≤ K) (h : r+r ≤ b)
    (dual : Bool) (U : Circuit n) :
    Trace U (relay p d m hr hl h dual U) m := by sorry

theorem relay_positive (p d : ℕ) (hm : 0<m) (hr : 0<r) (hl : r*r ≤ K) (h : r+r ≤ b)
    (dual : Bool) (U : Circuit n) :
    0 < (relay p d m hr hl h dual U).length := by sorry

theorem relay_error {U : Circuit n} {ε y : ℝ} {D : ℕ}
    (hu : SwapAction U p K b ε) (hr : 0<r)
    (hl : r*r ≤ K) (h : r+r ≤ b) (dual : Bool)
    (a : Bits d) (hc : c < 2^d) (ha : encodedCount a c) (hk : narrowed K c = k)
    (hw : r ≤ D) (hD : D ≤ b) (hm : b = m*r)
    {f : Vector k r} (hf : supported f) (hd : dataWidth D f) (hy : |y| ≤ 1) :
    let F := relay p d m hr hl h dual U
    let X := relayState K b n hr a (ElementaryFixed.quant p y) f
    let Y := relayState K b n hr a (ElementaryFixed.quant p y) (pulse k r dual y f)
    ‖run F X - Y‖ ≤ tariff p k m ε * ‖f‖ ∧
    ‖run (dagger F) Y - X‖ ≤ tariff p k m ε * ‖f‖ := by sorry

variable {P D H B A C R₀ : ℕ → ℕ}

theorem relay_print {V : ∀ z, Circuit (A z)}
    (hp : Fast P) (hd : Fast D) (hh : Fast H) (hr : Fast R₀) (hb : Fast B)
    (ha : Fast A) (hm : Fast C) (hrp : ∀ z, 0 < R₀ z) (hl : ∀ z, R₀ z*R₀ z ≤ H z)
    (h : ∀ z, R₀ z+R₀ z ≤ B z) (hv : Uniform parameters A V) (dual : Bool) :
    let L := fun z => envelope (P z) (D z) (H z) (R₀ z) (B z) (A z)
    let F := fun z => relay (P z) (D z) (C z) (hrp z) (hl z) (h z) dual (V z)
    Fast L ∧ Uniform parameters L F ∧ Uniform parameters L (fun z => dagger (F z)) := by sorry

end Dense
end FourierSchur.ExteriorDual
end

/-! The complete call ledger, including real routing at every active
group, a shared clock, data-dependent masks and both print directions. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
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
variable {s g e q b : ℕ} {G E N S : ℕ → ℕ}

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

abbrev letterCount (K g : ℕ) := GroupRows.count K (g+g)
abbrev allocated (K g w b p n : ℕ) := leg p (letterCount K g) (b^2) (2^w) b n

theorem row_fits (K g w b p n : ℕ) :
    GroupRows.field K (g+g) w b ≤ allocated K g w b p n := by sorry

abbrev loadSpace (K g q w b p n : ℕ) :=
  space K g q w b p (longWidth (2^w)) (allocated K g w b p n)

theorem aux_fits (h : 2^w + 2^w ≤ b) : 2^w * 2^w ≤ b^2 := by sorry

def programAt (K g q w b p m : ℕ) (h : 2^w+2^w ≤ b) (dual : Bool) (U : Circuit n) :
    Circuit (loadSpace K g q w b p n) :=
  dispatch K g q w b p (longWidth (2^w)) (allocated K g w b p n) (row_fits _ _ _ _ _ _)
    (relay p (letterCount K g) m (by positivity) (aux_fits h) h dual U)

theorem program_trace (K g q w b p m : ℕ) (h : 2^w+2^w ≤ b) (dual : Bool) (U : Circuit n) :
    Trace U (programAt K g q w b p m h dual U) (g*m) := by sorry

def ordinary (K g q w b p m : ℕ) :=
  overhead K g q w b + g*rowCharge p (letterCount K g) (b^2) (2^w) b m

theorem program_cost (K g q w b p m : ℕ) (h : 2^w+2^w ≤ b) (dual : Bool) (U : Circuit n) :
    (programAt K g q w b p m h dual U).length ≤
      ordinary K g q w b p m + (g*m)*U.length := by sorry

variable {P D H B A C Q : ℕ → ℕ}

theorem program_print {V : ∀ z, Circuit (A z)}
    (hk : Fast D) (hg : Fast G) (hq : Fast Q) (hw : Fast W)
    (hr : Fast (fun z => 2^(W z))) (hb : Fast B) (hp : Fast P)
    (ha : Fast A) (hm : Fast C) (hg₁ : ∀ z, 1≤G z) (hm₁ : ∀ z, 0<C z)
    (h : ∀ z, 2^(W z)+2^(W z) ≤ B z) (hv : Uniform parameters A V) (dual : Bool) :
    let L := fun z => loadSpace (D z) (G z) (Q z) (W z) (B z) (P z) (A z)
    let F := fun z => programAt (D z) (G z) (Q z) (W z) (B z) (P z) (C z) (h z) dual (V z)
    Fast L ∧ Uniform parameters L F ∧ Uniform parameters L (fun z => dagger (F z)) := by sorry

end Dense
end FourierSchur.ExteriorDual
end

/-! The physically exposed row equals the stable sorter's bit order. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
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
variable {s g e q b : ℕ} {G E N S : ℕ → ℕ}

variable {d u : ℕ}

theorem move_bits (h : d+u ≤ n)
    (hp : d+s+u+e ≤ s+(e+n)) (hw : d+(s+u+e) ≤ s+(e+n))
    (x : Bits s) (y : Bits e) (a : Bits d) (v : Bits u) :
    transport (order hp) (ReachPad hw (ket (join a (join (join x v) y)))) =
      ket (join x (join y (PulseSlot.padInput h (join a v)))) := by sorry

end Dense
end FourierSchur.ExteriorDual
end

end

-- Exterior Tint Operation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The dense physical pulse. The entire sorting bank, both original
data words, both exterior trays, the common clock and clean workspace
are present in the gate list. The relabeling only reassociates widths.
The trace counts every occurrence of the supplied positive exchange. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorTint.Masked
open Model Model.Generation OriginalAlphabet
open ExteriorDual
open ExteriorJoin (timeBits)
open ExteriorCompress (longWidth)
open PulseRoutePlace (relabel relabel_length)
open PulseSlot.Variable.Physical.Masked
open DigitalPulse.Edge.Guard (Trace)
open ExteriorFlow (Choice)
open scoped Classical
variable {K j w b p R n : ℕ}

abbrev workSize (K j w b p n : ℕ) := Dense.loadSpace K (2^j) j w b p n

abbrev operationSize (K j w b p n : ℕ) :=
  span (timeBits p) K j w (workSize K j w b p n)

abbrev wordSize (K j w : ℕ) := Unpack.raw K (j+1) w

abbrev traySize (j w : ℕ) := 2^j*longWidth (2^w)

abbrev dataBank (K j w b p n : ℕ) :=
  Unpack.bank K (2^j+2^j) (j+1) w (b^2)
    ((2^j+2^j)*Dense.allocated K (2^j) w b p n)

theorem wordFits (K j w b p n : ℕ) : wordSize K j w ≤ dataBank K j w b p n := by sorry

theorem workFits (K j w b p n : ℕ) :
    dataBank K j w b p n - wordSize K j w ≤ workSize K j w b p n := by sorry

theorem tray_size (j w : ℕ) : traySize j w = tray (2^j) w := by sorry

theorem words_size (K j w : ℕ) : wordSize K j w + wordSize K j w = Link.data K j w := by sorry

theorem total_size (K j w b p n : ℕ) :
    ExteriorDual.Select.size (timeBits p) (wordSize K j w) (Link.scratch K) (traySize j w)
      (workSize K j w b p n) = operationSize K j w b p n := by sorry

def inside (K j w b p R : ℕ) (h : 2^w+2^w ≤ b) (d : Bool) (v : Choice) (U : Circuit n) :
    Circuit (operationSize K j w b p n) :=
  relabel (finCongr (total_size K j w b p n))
    (ExteriorDual.Select.route (timeBits p) (wordSize K j w) (Link.scratch K) (traySize j w)
      (workSize K j w b p n) v.2.1 v.1 (wordFits K j w b p n) (workFits K j w b p n)
      (Dense.programAt K (2^j) j w b p R h (v.1 && d) U))

def operation (K j w b p R : ℕ) (h : 2^w+2^w ≤ b) (d : Bool) (v : Choice) (U : Circuit n) :
    Circuit (operationSize K j w b p n) :=
  wrap (timeBits p) K j w (workSize K j w b p n) d v (inside K j w b p R h d v U)

def allowance (K j w b p R : ℕ) :=
  Dense.ordinary K (2^j) j w b p R + 2*K*(j+41)

theorem operation_bill (K j w b p R : ℕ) (h : 2^w+2^w ≤ b) (d : Bool) (v : Choice)
    (U : Circuit n) :
    let F := operation K j w b p R h d v U
    Trace U F (2^j * R) ∧ Trace (dagger U) (dagger F) (2^j * R) ∧
      ∃ i ≤ allowance K j w b p R, F.length = i + (2^j*R)*U.length ∧
        (dagger F).length = i + (2^j*R)*U.length := by sorry

end FourierSchur.ExteriorTint.Masked

end
end

-- Exterior Tint Row
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The row induced by the grouping network is exactly the binary
clock, exterior long word, count, zero-padded active word and clean
scratch, with no hidden permutation of the data letters. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops HaarTrace Collective
open Tableaux (Word)
open ExteriorPulse (Row Slot)
open ExteriorHaar (W Register localData localField standardData standardHamilton)
open ExteriorTint.Masked (groupWord group_at)
open OriginalAlphabet (fullEntries fullHamiltonian)
open Finset (sum_congr sum_comm)
open WordCasimir (vec E)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {k l r g n m d : ℕ}
open Model
open ElementaryFixed (quant)
open ExteriorDual.Dense (order full_room extra_room fit_leg localWords envelope
  relay narrowed relay_error relayState encodedCount leg move_bits)
open PulseRoutePlace (transport)
open SmallCycleControl (tagged)
open OriginalAlphabet.RowMove (tagged_ket)
open ExteriorJoin (SwapAction tariff timeBits)
open ExteriorCompress (longCode longWidth)
open SmallUniform (digitInput)
open SmallValid (bits)
open NandCompiler (join ket)
open BitCircuit (code)
open ExteriorDual (woven)
variable {u p R b : ℕ}

def rowBlock (b n : ℕ) (hr : 0 < r) (a : Bits u) (z : ElementaryFixed.W p)
    (y : Block m r) : Space (envelope p u (b^2) r b n) :=
  transport (order (full_room p u (b^2) r b n))
    (ReachPad (extra_room p u (b^2) r b n) (ReachPad (fit_leg p u (b^2) r b n)
      (SmallCycleControl.tagged a (localWords (b^2) (by omega) z y))))

theorem rowBlock_zero (m b n : ℕ) (hr : 0 < r) (a : Bits u) (z : ElementaryFixed.W p) :
    rowBlock b n hr a z (0 : Block m r) = 0 := by sorry

theorem rowBlock_woven (b n : ℕ) (hr : 0 < r) (a : Bits u) (z : ElementaryFixed.W p)
    (f : ExteriorDual.Vector m r) :
    rowBlock b n hr a z (woven m r f) = relayState (b^2) b n hr a z f := by sorry

theorem row_room (p u b r n : ℕ) :
    u+b^2*bits (r+r) ≤ leg p u (b^2) r b n := by sorry

def wordBits (b : ℕ) (hr : 0 < r) (x : Word m (r+r)) :=
  code (digitInput (ExteriorMask.extend (b^2) (by omega) x))

def rowBits (b n : ℕ) (hr : 0 < r) (a : Bits u) (q : ElementaryFixed.W p)
    (x : Word m (r+r)) (y : Field r) : Bits (envelope p u (b^2) r b n) :=
  join (code q) (join (longCode y)
    (PulseSlot.padInput (row_room p u b r n) (join a (wordBits b hr x))))

theorem rowBlock_expand (b n : ℕ) (hr : 0 < r) (a : Bits u) (q : ElementaryFixed.W p)
    (v : Block m r) :
    rowBlock b n hr a q v = ∑ z, v z • NandCompiler.ket (rowBits b n hr a q z.1 z.2) := by sorry

theorem rowBlock_ket (b n : ℕ) (hr : 0 < r) (a : Bits u) (q : ElementaryFixed.W p)
    (x : Word m (r+r)) (y : Field r) :
    rowBlock b n hr a q (EuclideanSpace.single (x,y) 1) = NandCompiler.ket (rowBits b n hr a q x y) := by sorry

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Flow Dense Rate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Linear accounting for the actual dense routing, compression, two
masks, Hodge and tensor dispatch. Only address lengths enter the
polynomial multiplying the allocated volume. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.ExteriorFlow.Program.DenseCost
open DigitalPulse.Edge.Dispatch.Coordinate.Inline.Rates
open OriginalAlphabet.GroupRows (count_eq)
open PulseRoute (widthN)
open ExteriorDual.Dense (rate checks stride digits rowCharge letterCount ordinary)
open ExteriorJoin (short wide headBits timeBits)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open SmallValid (bits)
open ExteriorCompress (level wideBits)
variable {K g j w m b r d p X : ℕ}

def rowFactor {Z : Type} [CommSemiring Z] (s : Z) :=
  100000*(s+1)^3 + 2000*(s+1)

def routeFactor {Z : Type} [CommSemiring Z] (s : Z) :=
  4*(2*s) + 4*(12*scratchRate s + (3*s+1))

def factor {Z : Type} [CommSemiring Z] (s : Z) :=
  routeFactor s + rowFactor s + 2*(s+41) + (4*s+8)

theorem factor_eval (n v : ℕ) :
    (factor (Polynomial.X^v : Polynomial ℕ)).eval n = factor (n^v) := by sorry

theorem mask_bound (hd : d ≤ X) (hK : 1 ≤ K) (hw : bits (K+1) ≤ X) :
    ExteriorDual.Dense.rate d K ≤ K * (8+28*X) := by sorry

theorem row_bound (hr : r+r ≤ b) (hb : 1 ≤ b) (hd : d ≤ X) (hp : p ≤ X)
    (hm : m ≤ X) (hw : bits (b^2+1) ≤ X) (hh : level r ≤ X+1) :
    rowCharge p d (b^2) r b m ≤ b^2 * rowFactor X := by sorry

theorem routing_bound (hb : 0 < b) (hk : 0 < K)
    (h : widthN (K+(g+g)*b^2) ≤ X) (hp : j+1+1 ≤ X) (hw : w+1 ≤ X) :
    ExteriorDual.Dense.overhead K g j w b ≤ (K+(g+g)*b^2)*routeFactor X := by sorry

theorem allowance_bound (hk : 0 < K) (hr : 2^w+2^w ≤ b)
    (hs : widthN (K+(2^j+2^j)*b^2) ≤ X) (hj : j+1+1 ≤ X) (hw : w+1 ≤ X)
    (hp : p ≤ X) (hm : m ≤ X) :
    ExteriorTint.Masked.allowance K j w b p m + 2*(2*p+4) ≤ (K+(2^j+2^j)*b^2)*factor X := by sorry

end FourierSchur.ExteriorFlow.Program.DenseCost

end
end
