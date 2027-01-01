import Reference.ExteriorPowers.ExteriorDualWoven
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.PulseCircuits.SparseCapSeedJoin
import Reference.ExteriorPowers.ExteriorDualRow
import Reference.AlphabetCircuits.GridSurround
import Reference.AlphabetCircuits.ActiveKeysJoint
import Reference.QueryCircuits.QueryKeyCost
import Reference.ExteriorPowers.ExteriorCompressOrder
import Reference.PulseCircuits.Run
import Reference.AlphabetCircuits.ScheduleTM
import Reference.Hecke.BasisChange

-- Exterior Tint Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single active width for clock, words and the two banks. Additional
clean wires may be allocated to the table routing and the pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint.Masked
open Model Model.Generation Control GridFlagAux HaarLoops
open NandCompiler (ket join)
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open PulseSlot.Variable PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {K : ℕ} {N P W S : ℕ → ℕ} {D E : ℕ → Bool} {V : ℕ → Choice}
open ShuffleLift (slot slot_ket slot_run slot_block)
open ExteriorHaar (Register route unroute route_at unroute_at rawGroups concrete_phase)
open SmallUniform (digitInput)
open HaarTail (routeBasis)
open PulseSlot.Variable.Physical.Masked.Link (entered)
open ExteriorFlow (phase install)
open scoped InnerProductSpace
variable {a b m u : ℕ}

abbrev span (a K p w n : ℕ) := a + room K p w + n

def frame (n : ℕ) (z : Bits a) :
    Space b →ₗᵢ[ℂ] Space (a+b+n) :=
  (Model.clean (a+b) n).comp (slot (GridFlagAux.turn (flat a b)) z)

def mount (a n : ℕ) (C : Circuit b) : Circuit (a+b+n) :=
  place (flat (a+b) n) (place (GridFlagAux.turn (flat a b)) C)

theorem frame_ket (n : ℕ) (z : Bits a) (x : Bits b) :
    frame n z (ket x) = ket (join (join z x) (NandCompiler.zeros n)) := by sorry

theorem mount_run (n : ℕ) (z : Bits a) (C : Circuit b) (x : Space b) :
    run (mount a n C) (frame n z x) = frame n z (run C x) := by sorry

def input (n : ℕ) (z : Bits a) (c : Frame p w K k) (f : Frame p w K l)
    (x : ExteriorHaar.W k l (2^p) (2^w)) : Space (span a K p w n) :=
  frame n z (shell c f x)

def table (n : ℕ) (z : Bits a) (c : Frame p w K k) (f : Frame p w K l)
    (x : ExteriorHaar.W k l (2^p) (2^w)) : Space (span a K p w n) :=
  frame n z (staged c f x)

def start (a K p w n : ℕ) (d : Bool) (v : Choice) : Circuit (span a K p w n) :=
  mount a n (place (flat (total K p w) (extra (2^p) w)) (enter K p w d v))

theorem start_run (n : ℕ) (z : Bits a) (c : Frame p w K k) (f : Frame p w K l)
    (d : Bool) (v : Choice) (x : ExteriorHaar.W k l (2^p) (2^w)) :
    run (start a K p w n d v) (input n z c f x) =
    table n z c f (route k l (ExteriorTint.basis p w d v) x) := by sorry

theorem end_run (n : ℕ) (z : Bits a) (c : Frame p w K k) (f : Frame p w K l)
    (d : Bool) (v : Choice) (x : ExteriorHaar.W k l (2^p) (2^w)) :
    run (dagger (start a K p w n d v)) (table n z c f x) =
    input n z c f (unroute k l (ExteriorTint.basis p w d v) x) := by sorry

theorem input_norm (n : ℕ) (z : Bits a) (c : Frame p w K k) (f : Frame p w K l)
    (x : ExteriorHaar.W k l (2^p) (2^w)) : ‖input n z c f x‖ = ‖x‖ := by sorry

theorem input_distance (n : ℕ) (z : Bits a) (c : Frame p w K k) (f : Frame p w K l)
    (x y : ExteriorHaar.W k l (2^p) (2^w)) :
    ‖input n z c f x - input n z c f y‖ = ‖x-y‖ := by sorry

end FourierSchur.ExteriorTint.Masked

end
end

-- Exterior Tint Wrap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact transfer of the physical defect to the grouped call.
No factor depending on the number of exterior basis states occurs. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1250
noncomputable section
namespace FourierSchur.ExteriorTint.Masked
open Model Model.Generation Control GridFlagAux HaarLoops
open NandCompiler (ket join)
open OriginalAlphabet
open OriginalAlphabet.Unpack (raw plain axis)
open DigitalPulse.Edge.Dispatch
open DigitalPulse.Edge.Series.Tests (turnI)
open ExteriorFlow (Choice mix)
open ExteriorPulse (turn turn_eq)
open PulseRoute (Source)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {g r k l p w n : ℕ}

open PulseSlot.Variable PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {K : ℕ} {N P W S : ℕ → ℕ} {D E : ℕ → Bool} {V : ℕ → Choice}
open ShuffleLift (slot slot_ket slot_run slot_block)
open ExteriorHaar (Register route unroute route_at unroute_at rawGroups concrete_phase)
open SmallUniform (digitInput)
open HaarTail (routeBasis)
open PulseSlot.Variable.Physical.Masked.Link (entered)
open ExteriorFlow (phase install)
open scoped InnerProductSpace
variable {a b m u : ℕ}

open scoped ExteriorHaar

def pulse (hg : ∃ b : ℕ, g = 2^b) (d : Bool) (v : Choice) (t : ℝ)
    (x : ExteriorHaar.W k l g r) : ExteriorHaar.W k l g r :=
  ExteriorFlow.phase (ExteriorFlow.install k l r hg d v).hamilton (-t) x

def wrap (a K p w n : ℕ) (d : Bool) (v : Choice) (C : Circuit (span a K p w n)) :=
  start a K p w n d v ++ C ++ dagger (start a K p w n d v)

theorem wrap_defect (z : Bits a) (c : Frame p w K k) (f : Frame p w K l)
    (d : Bool) (v : Choice) (C : Circuit (span a K p w n))
    (L : List (Fin (2^p))) (hL : L.Nodup) (hfull : ∀ i, i ∈ L) (t : ℝ)
    (x : ExteriorHaar.W k l (2^p) (2^w)) :
    let y := route k l (ExteriorTint.basis p w d v) x
    ‖run (wrap a K p w n d v C) (input n z c f x) -
      input n z c f (pulse ⟨p,rfl⟩ d v t x)‖ =
    ‖run C (table n z c f y) -
      table n z c f (rawGroups k l (2^w) d v L t y)‖ := by sorry

theorem wrap_reverse (z : Bits a) (c : Frame p w K k) (f : Frame p w K l)
    (d : Bool) (v : Choice) (C : Circuit (span a K p w n))
    (L : List (Fin (2^p))) (hL : L.Nodup) (hfull : ∀ i, i ∈ L) (t : ℝ)
    (x : ExteriorHaar.W k l (2^p) (2^w)) :
    let y := route k l (ExteriorTint.basis p w d v) x
    ‖run (dagger (wrap a K p w n d v C)) (input n z c f x) -
      input n z c f (pulse ⟨p,rfl⟩ d v t x)‖ =
    ‖run (dagger C) (table n z c f y) -
      table n z c f (rawGroups k l (2^w) d v L t y)‖ := by sorry

theorem start_bound (a K p w n : ℕ) (d : Bool) (v : Choice) :
    (start a K p w n d v).length ≤ K*(p+41) := by sorry

theorem wrap_bound (a K p w n : ℕ) (d : Bool) (v : Choice) (C : Circuit (span a K p w n)) :
    (wrap a K p w n d v C).length ≤ C.length + 2*K*(p+41) := by sorry

variable {F T U : ℕ → ℕ}

theorem mount_uniform {C : ∀ z, Circuit (F z)} (ha : Fast T) (hf : Fast F) (hn : Fast U)
    (hc : Uniform parameters _ C) :
    Uniform parameters (fun z => T z + F z + U z)
      (fun z => mount (T z) (U z) (C z)) := by sorry

theorem extra_fast (hp : Small P) (hw : Small W) :
    Fast (fun z => extra (2^(P z)) (W z)) := by sorry

theorem room_fast (hN : Fast N) (hp : Small P) (hw : Small W) :
    Fast (fun z => room (N z) (P z) (W z)) := by sorry

theorem span_fast (ht : Fast T) (hN : Fast N) (hp : Small P) (hw : Small W) (hu : Fast U) :
    Fast (fun z => span (T z) (N z) (P z) (W z) (U z)) := by sorry

theorem start_uniform (ht : Fast T) (hn : ∀ z, 0 < N z) (hN : Fast N)
    (hp : Small P) (hw : Small W) (hb : Fast U)
    (hd : Fast D) (hc : Fast (fun z => (V z).1))
    (ha : Fast (fun z => (V z).2.1)) (hu : Fast (fun z => (V z).2.2.val)) :
    Uniform parameters (fun z => span (T z) (N z) (P z) (W z) (U z))
      (fun z => start (T z) (N z) (P z) (W z) (U z) (D z) (V z)) := by sorry

theorem wrap_uniform (ht : Fast T) (hn : ∀ z, 0 < N z) (hN : Fast N)
    (hp : Small P) (hw : Small W) (hb : Fast U)
    (hd : Fast D) (hc : Fast (fun z => (V z).1))
    (ha : Fast (fun z => (V z).2.1)) (hu : Fast (fun z => (V z).2.2.val))
    {C : ∀ z, Circuit (span (T z) (N z) (P z) (W z) (U z))} (hC : Uniform parameters _ C) :
    let R := fun z => wrap (T z) (N z) (P z) (W z) (U z) (D z) (V z) (C z)
    Uniform parameters _ R ∧ Uniform parameters _ (fun z => dagger (R z)) := by sorry

end FourierSchur.ExteriorTint.Masked

end
end

-- Pulse Slot Sparse Cap Seed Orthogonal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Orthogonality from the actual retained time address holds even when the two
input payloads have different masks, different lengths, and different amplitudes. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation Control
open NandCompiler (zeros join)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters uniform_flat)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open Fan.Request (limit level exponent dim)
open HaarFinalParam (bits cut power)
open PaddedPhysical (countPower)
open HaarLoops (States)
open RationalPair (library)
open Vacua.Print (walk)
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary (suffix_fast)
open scoped Classical
variable {k l z : ℕ} {A C a : ℝ} {dual : Bool} {T : ℕ → ℕ}

attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.input
  Fan.Request.limit Fan.Request.slots Fan.Request.depth

open ActiveKeys (Stamp Clocks)
open SparseFees (Branches labels sparseStamp)
open OriginalAlphabet.Retained
open scoped InnerProductSpace
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
attribute [local irreducible] Fan.Request.exponent
  seedStart sparseStamp
variable {j : ℕ}

open ShuffleLift (slot)
open ActiveKeys (clockReady)

theorem seedPort_injective (A C a : ℝ) (dual : Bool) (z : ℕ) :
    Function.Injective (fun t : Clocks A C z => join (zeros (seedMemory a z))
      (join (clockReady A C a dual (Fan.Request.input z) t)
        (zeros (Port.extra A C a dual (Fan.Request.input z))))) := by sorry

theorem seedPost_inner {n r w : ℕ} (F : Space r →ₗᵢ[ℂ] Space w)
    (G H : Space n →ₗᵢ[ℂ] Space r) (x y : Space n) :
    ⟪(F.comp G) x, (F.comp H) y⟫_ℂ = ⟪G x,H y⟫_ℂ := by sorry

theorem sparseSurface_orthogonal (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    {t u : Clocks A C z} (h : t ≠ u) (x y : Space (sparseData z)) :
    ⟪sparseSurface A C a dual T z t x, sparseSurface A C a dual T z u y⟫_ℂ = 0 := by sorry

theorem seedStart_orthogonal {k' l' : ℕ}
    (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    {t u : Clocks A C z} (h : t ≠ u)
    (L : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) k)
    (R : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) l)
    (L' : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) k')
    (R' : Frame (Fan.Request.exponent z) 0 (Fan.Request.limit z) l')
    (x : States k l (2^Fan.Request.exponent z) (2^0))
    (y : States k' l' (2^Fan.Request.exponent z) (2^0)) :
    ⟪seedStart A C a dual T z t L R x, seedStart A C a dual T z u L' R' y⟫_ℂ = 0 := by sorry

theorem sparsePacket_orthogonal (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    {t u : Clocks A C z} (h : t ≠ u) (x y : Space (SparseFees.wordWidth z)) :
    ⟪sparsePacket A C a dual T z t x, sparsePacket A C a dual T z u y⟫_ℂ = 0 := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Sparse Cap Seed Energy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact norm accounting for a signed clock and any joint superposition of mask sectors. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model Model.Generation Control
open NandCompiler (zeros join)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters uniform_flat)
open OriginalAlphabet
open GridPrinter (fadd fmul)
open Fan.Request (limit level exponent dim)
open HaarFinalParam (bits cut power)
open PaddedPhysical (countPower)
open HaarLoops (States)
open RationalPair (library)
open Vacua.Print (walk)
open DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.SparseBoundary (suffix_fast)
open scoped Classical
variable {k l z : ℕ} {A C a : ℝ} {dual : Bool} {T : ℕ → ℕ}

attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.input
  Fan.Request.limit Fan.Request.slots Fan.Request.depth

open ActiveKeys (Stamp Clocks)
open SparseFees (Branches labels sparseStamp)
open OriginalAlphabet.Retained
open scoped InnerProductSpace
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
attribute [local irreducible] Fan.Request.exponent sparseExtent sparsePort sparseData
  seedStart sparseStamp
variable {j : ℕ}

theorem sparseStamp_orthogonal {n m : ℕ} {D : Stamp n m} {u v : Bits m}
    {x y : Space n} (hx : D.Stamped u x) (hy : D.Stamped v y) (h : u ≠ v) :
    ⟪x,y⟫_ℂ = 0 := by sorry

theorem sparseBranch_orthogonal (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (hj : j ≤ sparseDim z) (hw : Fan.Request.dim z ≤ sparseDim z)
    (x y : sparseFamily A C z j) {i u : sparseBranchIndex A C z} (h : i ≠ u) :
    ⟪sparseBranch A C a dual T z hj hw x i, sparseBranch A C a dual T z hj hw y u⟫_ℂ = 0 := by sorry

theorem seedEnergy {ι : Type} [Fintype ι] {n : ℕ} (x : ι → Space n)
    (h : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℂ = 0) :
    ‖∑ i, x i‖^2 = ∑ i, ‖x i‖^2 := by sorry

theorem sparseBundle_norm (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (hj : j ≤ sparseDim z) (hw : Fan.Request.dim z ≤ sparseDim z) (x : sparseFamily A C z j) :
    ‖sparseBundle A C a dual T z hj hw x‖ = Real.sqrt (∑ t, ‖x t‖^2) := by sorry

theorem sparsePacket_norm (A C a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ)
    (x : Clocks A C z → Space (SparseFees.wordWidth z)) :
    ‖∑ t, sparsePacket A C a dual T z t (x t)‖^2 = ∑ t, ‖x t‖^2 := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Exterior Dual Packet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The pulse boundaries operate on the full word register, padded to a
common length, and include the complementary register before and after.
Only the occupation flags are read for the phase. -/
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

abbrev wordBits (n r : ℕ) := n*width (Modes r)
abbrev extent (p n r : ℕ) := room p n r + wordBits n r
def padded (_h : k ≤ n) (w : Letters k r) : Bits (wordBits n r) :=
  fun i => let b := finProdFinEquiv.symm i
           if hj : b.1.val < k then code (w ⟨b.1.val,hj⟩) b.2 else false

theorem padded_read (h : k ≤ n) (w : Letters k r) (i : Fin k) (j : Fin (width (Modes r))) :
    padded h w (finProdFinEquiv (Fin.castLE h i,j)) = code (w i) j := by sorry

theorem padded_injective (h : k ≤ n) :
    Function.Injective (padded (r:=r) h) := by sorry

def unstar (f : Vector k r) : Vector k r :=
  WithLp.toLp 2 (fun i => scale (opposite i.2) * f (i.1,opposite i.2))

theorem unstar_left (f : Vector k r) : transform k r (unstar f) = f := by sorry

def packet (t : Bits (2*p+4)) (x : Bits n) (h : k ≤ n) (f : Vector k r) : Space (extent p n r) :=
  ∑ w, slot (flat (room p n r) (wordBits n r)) (padded h w) (encoded t x f w)

theorem packet_norm (t : Bits (2*p+4)) (x : Bits n) (h : k ≤ n) (f : Vector k r) :
    ‖packet t x h f‖ = ‖f‖ := by sorry

def openGroup (p n r : ℕ) : Circuit (extent p n r) :=
  place (flat (room p n r) (wordBits n r)) (before p n r)

def closeGroup (p n r : ℕ) : Circuit (extent p n r) :=
  place (flat (room p n r) (wordBits n r)) (after p n r)

theorem open_run (t : Bits (2*p+4)) (x : Bits n) (h : k ≤ n) (f : Vector k r) :
    run (openGroup p n r) (packet t x h f) = packet t x h (unstar f) := by sorry

theorem close_run (hr : 0 < r) (t : Bits (2*p+4)) (x : Bits n)
    (h : k ≤ n) (hx : occupiedCount x = k) (f : Vector k r) :
    run (closeGroup p n r) (packet t x h (pulse k r false (decode p t) (unstar f))) =
      packet t x h (pulse k r true (decode p t) f) := by sorry

theorem residual (hr : 0 < r) (t : Bits (2*p+4)) (x : Bits n) (h : k ≤ n)
    (hx : occupiedCount x = k) (f : Vector k r) (U : Circuit (extent p n r)) :
    ‖run (openGroup p n r ++ U ++ closeGroup p n r) (packet t x h f) -
        packet t x h (pulse k r true (decode p t) f)‖ =
      ‖run U (packet t x h (unstar f)) - packet t x h (pulse k r false (decode p t) (unstar f))‖ := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Degree
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The joint middle degree is invariant under both pulses. This justifies
using a reversible word compression specified on r-subsets after a pulse. -/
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

def filterDegree (f : Group r → ℂ) (x : Group r) : ℂ :=
  if middle x then f x else 0

theorem middle_replace (x : Group r) (i : Fin r) (J : Finset (Modes r))
    (h : J.card = (x i).card) :
    middle (Function.update x i J) ↔ middle x := by sorry

theorem copy_degree (i : Fin r) (u v : Modes r) (f : Group r → ℂ) (x : Group r) :
    Transfer.copyUnit i u v (filterDegree f) x =
      filterDegree (Transfer.copyUnit i u v f) x := by sorry

theorem collective_degree (u v : Modes r) (f : Group r → ℂ) (x : Group r) :
    collective u v (filterDegree f) x = filterDegree (collective u v f) x := by sorry

theorem generator_degree (d : Bool) (f : Joint k r) (w : Letters k r) (x : Group r) :
    generator d (fun a => filterDegree (f a)) w x =
      filterDegree (generator d f w) x := by sorry

def projector (k r : ℕ) : Operator k r :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun f => WithLp.toLp 2 (fun i => filterDegree (read f i.1) i.2)
       map_add' := by
         intro f g
         apply PiLp.ext
         intro i
         by_cases h : middle i.2 <;> simp [filterDegree,h,read]
       map_smul' := by
         intro c f
         apply PiLp.ext
         intro i
         by_cases h : middle i.2 <;> simp [filterDegree,h,read] } : Vector k r →ₗ[ℂ] Vector k r)

def supported (f : Vector k r) := ∀ w x, ¬middle x → f (w,x) = 0

theorem projector_fixed (f : Vector k r) : projector k r f = f ↔ supported f := by sorry

theorem H_degree (d : Bool) (f : Vector k r) :
    H k r d (projector k r f) = projector k r (H k r d f) := by sorry

theorem pulse_degree (d : Bool) (t : ℝ) {f : Vector k r} (hf : supported f) :
    supported (pulse k r d t f) := by sorry

theorem unstar_degree {f : Vector k r} (hf : supported f) : supported (unstar f) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Generated
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Cost and Definition 2.1 printability of the two physical boundaries.
No generator sees a basis word, clock value, occupied length, or group state. -/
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

variable {P N R W M : ℕ → ℕ}

theorem flat_uniform {U : ∀ z, Circuit (W z)} (hw : Fast W) (hm : Fast M)
    (h : Uniform parameters W U) :
    Uniform parameters (fun z => W z+M z) (fun z => place (flat (W z) (M z)) (U z)) := by sorry

theorem group_generated (hp : Fast P) (hn : Fast N) (hr : Fast R)
    (hnp : ∀ z, 0 < N z) (hrp : ∀ z, 0 < R z) :
    let w := fun z => extent (P z) (N z) (R z)
    let U := fun z => openGroup (P z) (N z) (R z)
    let V := fun z => closeGroup (P z) (N z) (R z)
    Fast w ∧ Uniform parameters w U ∧ Uniform parameters w V ∧
      Uniform parameters w (fun z => dagger (U z)) ∧
      Uniform parameters w (fun z => dagger (V z)) := by sorry

theorem extent_eq (p n r : ℕ) :
    extent p n r = 2*p+4+n+2*r^2+n*Nat.clog 2 (r+r) := by sorry

theorem boundary_length (p n r : ℕ) :
    (openGroup p n r).length + (closeGroup p n r).length ≤ 12*r^2+n*(p+3) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Metric
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The alternating embedding is isometric on the joint middle degree,
including arbitrary entanglement with the first word. -/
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

open Transfer (Test create remove unitOp signAt)
variable {m d : ℕ}

theorem rowSign_norm (σ : Equiv.Perm (Fin r)) : ‖rowSign σ‖ = 1 := by sorry

theorem order_norm (σ : Orders r) :
    ‖orderAmplitude σ‖^2 = (Nat.factorial r : ℝ)⁻¹^r := by sorry

theorem total_norm (r : ℕ) : ∑ σ : Orders r, ‖orderAmplitude σ‖^2 = 1 := by sorry

theorem woven_sq (f : Vector k r) (w : Letters k r) (hf : supported f) :
    ∑ b : Long r, ‖woven k r f (w,b)‖^2 = ∑ x : Group r, ‖f (w,x)‖^2 := by sorry

theorem woven_norm (f : Vector k r) (hf : supported f) : ‖woven k r f‖ = ‖f‖ := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Error committed by the phase boundary alone, on the entire joint register,
and a triangle inequality separating it from an error in the positive pulse. -/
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

open ElementaryFixed (quant)

theorem packet_scale (t : Bits (2*p+4)) (x : Bits n) (h : k ≤ n) (c : ℂ) (f : Vector k r) :
    packet t x h (c • f) = c • packet t x h f := by sorry

theorem closing (t : Bits (2*p+4)) (x : Bits n) (h : k ≤ n) (f : Vector k r) :
    run (closeGroup p n r) (packet t x h f) =
      correction (occupiedCount x) (decode p t) • packet t x h (transform k r f) := by sorry

theorem closing_error (A a : ℝ) (L : ℕ) (hn : (n:ℝ) ≤ Real.exp (a*L))
    (x : Bits n) (h : k ≤ n) (hx : occupiedCount x = k) {τ : ℝ} (ht : |τ| ≤ 1)
    (f : Vector k r) :
    let p := QueryPrecision.bits (A+a) L
    let t := code (quant p τ)
    ‖run (closeGroup p n r) (packet t x h f) -
      correction k τ • packet t x h (transform k r f)‖ ≤ Real.exp (-A*L) * ‖f‖ := by sorry

theorem closing_pulse (hr : 0 < r) (A a : ℝ) (L : ℕ) (hn : (n:ℝ) ≤ Real.exp (a*L))
    (x : Bits n) (h : k ≤ n) (hx : occupiedCount x = k) {τ : ℝ} (ht : |τ| ≤ 1)
    (f : Vector k r) :
    let p := QueryPrecision.bits (A+a) L
    let t := code (quant p τ)
    ‖run (closeGroup p n r) (packet t x h (pulse k r false τ (unstar f))) -
      packet t x h (pulse k r true τ f)‖ ≤ Real.exp (-A*L) * ‖pulse k r false τ (unstar f)‖ := by sorry

theorem total_error (hr : 0 < r) (A a : ℝ) (L : ℕ) (hn : (n:ℝ) ≤ Real.exp (a*L))
    (x : Bits n) (h : k ≤ n) (hx : occupiedCount x = k) {τ : ℝ} (ht : |τ| ≤ 1)
    (f : Vector k r) (U : Circuit (extent (QueryPrecision.bits (A+a) L) n r)) :
    let p := QueryPrecision.bits (A+a) L
    let t := code (quant p τ)
    ‖run (openGroup p n r ++ U ++ closeGroup p n r) (packet t x h f) -
        packet t x h (pulse k r true τ f)‖ ≤
      ‖run U (packet t x h (unstar f)) - packet t x h (pulse k r false τ (unstar f))‖ +
        Real.exp (-A*L) * ‖pulse k r false τ (unstar f)‖ := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Compress Long
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit identification with the ordinary binary encoding of the second word of the swap Hamiltonian. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.ExteriorCompress
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (ket join)
open SmallValid (bits)
open scoped Classical
variable {n d m z a b : ℕ} {v : ℕ → Bool} {X Y : DataBank}

open ExteriorDual (Rows Orders sortedRows permRows middle occupancy cells orderAmplitude)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.ClockLift
open OriginalAlphabet.RowMove (tagged_ket)
open SmallCycleControl (tagged)
open PulseRoutePlace (transport transport_ket relabel run_relabel relabel_length liftWires transport_clean)
open OriginalAlphabet.PulseAddress
open GridTensorCore (read read_at state state_at)
open NandCompiler (zeros clean_ket)
variable {r p : ℕ}

open ExteriorDual (Middle Long Letters Vector woven supported)
open BitCircuit (code)
variable {k : ℕ}

abbrev longWidth (r : ℕ) := r*r*SmallValid.bits (r+r)
def longCode (w : Long r) : Bits (longWidth r) := code (digitInput w)
theorem length_eq (r : ℕ) : longWidth r = r*col r := by sorry

theorem long_le (r : ℕ) : longWidth r ≤ total r := by sorry

theorem at_code (w : Long r) (j : Fin (r*r)) (a : Fin (SmallValid.bits (r+r))) :
    longCode w (finProdFinEquiv (j,a)) = code (w j) a := by sorry

theorem row_index (i j : Fin r) (k : Fin (SmallValid.bits (r+r))) :
    Fin.cast (length_eq r) (finProdFinEquiv (finProdFinEquiv (i,j),k)) =
      finProdFinEquiv (i,finProdFinEquiv (j,k)) := by sorry

theorem long_at (w : Rows r) (i : Fin (longWidth r)) :
    longCode (ExteriorDual.flatten w) i = words w (Fin.cast (length_eq r) i) := by sorry

theorem pad_same {N : ℕ} (e : n=m) (h : n ≤ N) (k : m ≤ N)
    (x : Bits n) (y : Bits m) (he : ∀ i, x i = y (Fin.cast e i)) :
    ReachPad h (ket x) = ReachPad k (ket y) := by sorry

theorem exact_word (w : Rows r) :
    ReachPad (long_le r) (ket (longCode (ExteriorDual.flatten w))) = wordState w := by sorry

def longSlice (f : Vector k r) (w : Letters k r) :=
  ∑ b : Long r, woven k r f (w,b) • ket (longCode b)

theorem long_slice (f : Vector k r) (w : Letters k r) :
    ReachPad (long_le r) (longSlice f w) =
      ∑ x : Middle r, f (w,x.val) • alternating x.val x.property := by sorry

end FourierSchur.ExteriorCompress

end
end

-- Exterior Dual Promise
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Retain the data width promise in each auxiliary slice. -/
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

open Transfer (Test create remove unitOp signAt)
variable {m d : ℕ}

open WordCasimir (vec)
open TransportWords (filtration)

def dataWidth (D : ℕ) (f : Vector k r) :=
  ∀ x : Group r, middle x →
    (vec k (r+r)).symm (fun w => f (w,x)) ∈ filtration k (r+r) D 0

theorem dataWidth_unstar {D : ℕ} {f : Vector k r} (h : dataWidth D f) :
    dataWidth D (unstar f) := by sorry

theorem data_at {D : ℕ} {f : Vector k r} (hf : supported f) (h : dataWidth D f) (x : Group r) :
    (vec k (r+r)).symm (fun w => f (w,x)) ∈ filtration k (r+r) D 0 := by sorry

theorem pair_width {D : ℕ} (hr : r ≤ D) {f : Vector k r} (hf : supported f)
    (h : dataWidth D f) : woven k r f ∈ HaarPair.space k (r*r) (r+r) D := by sorry

def promise {D : ℕ} (hr : r ≤ D) {f : Vector k r} (hf : supported f) (h : dataWidth D f) :
    HaarPair.Space k (r*r) (r+r) D :=
  ⟨woven k r f,pair_width hr hf h⟩

theorem promise_norm {D : ℕ} (hr : r ≤ D) {f : Vector k r} (hf : supported f) (h : dataWidth D f) :
    ‖promise hr hf h‖ = ‖f‖ := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Reference
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common circuit for all external reference labels. Distinct real clocks
may have identical rounded words. The reference labels are retained. -/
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

open ElementaryFixed (quant)

theorem unstar_norm (f : Vector k r) : ‖unstar f‖ = ‖f‖ := by sorry

theorem dual_pulse_norm (hr : 0 < r) (t : ℝ) (f : Vector k r) :
    ‖pulse k r true t f‖ = ‖f‖ := by sorry

theorem reverse_distance {n : ℕ} (U : Circuit n) (a b : Space n) :
    ‖run (dagger U) b - a‖ = ‖run U a - b‖ := by sorry

theorem dual_residual (hr : 0 < r) (t : Bits (2*p+4)) (x : Bits n) (h : k ≤ n)
    (hx : occupiedCount x = k) (f : Vector k r) (U : Circuit (extent p n r)) :
    ‖run (dagger (openGroup p n r ++ U ++ closeGroup p n r))
        (packet t x h (pulse k r true (decode p t) f)) - packet t x h f‖ =
      ‖run (dagger U) (packet t x h (pulse k r false (decode p t) (unstar f))) -
        packet t x h (unstar f)‖ := by sorry

theorem close_pair (hr : 0 < r) (A a : ℝ) (L : ℕ) (hn : (n:ℝ) ≤ Real.exp (a*L))
    (x : Bits n) (h : k ≤ n) (hx : occupiedCount x = k) {τ : ℝ} (ht : |τ| ≤ 1)
    (f : Vector k r) :
    let p := QueryPrecision.bits (A+a) L
    let t := code (quant p τ)
    let U := closeGroup p n r
    let v := packet t x h (pulse k r false τ (unstar f))
    let w := packet t x h (pulse k r true τ f)
    ‖run U v - w‖ ≤ ‖f‖ * Real.exp (-A*L) ∧
      ‖run (dagger U) w - v‖ ≤ ‖f‖ * Real.exp (-A*L) := by sorry

theorem close_reference {ι : Type*} (hr : 0 < r)
    (A a : ℝ) (L : ℕ) (hn : (n:ℝ) ≤ Real.exp (a*L))
    (x : ι → Bits n) (K : ι → ℕ) (h : ∀ i, K i ≤ n) (hx : ∀ i, occupiedCount (x i) = K i)
    (τ : ι → ℝ) (ht : ∀ i, |τ i| ≤ 1)
    (f : ∀ i, Vector (K i) r) (hf : HasSum (fun i => ‖f i‖^2) 1) :
    let p := QueryPrecision.bits (A+a) L
    let t := fun i => code (quant p (τ i))
    let U := closeGroup p n r
    let v := fun i => packet (t i) (x i) (h i) (pulse (K i) r false (τ i) (unstar (f i)))
    let w := fun i => packet (t i) (x i) (h i) (pulse (K i) r true (τ i) (f i))
    let E := fun i => ‖run U (v i) - w i‖ ^ 2
    let F := fun i => ‖run (dagger U) (w i) - v i‖ ^ 2
    (Summable E ∧ Real.sqrt (∑' i, E i) ≤ Real.exp (-A*L)) ∧
      (Summable F ∧ Real.sqrt (∑' i, F i) ≤ Real.exp (-A*L)) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Compress Reserve
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The occupied-set output is an isometric embedding with a normalized,
input-independent order register. This also identifies the map on an
arbitrary joint wavefunction supported in the middle degree. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.ExteriorCompress
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (ket join)
open SmallValid (bits)
open scoped Classical
variable {n d m z a b : ℕ} {v : ℕ → Bool} {X Y : DataBank}

open ExteriorDual (Rows Orders sortedRows permRows middle occupancy cells orderAmplitude)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.ClockLift
open OriginalAlphabet.RowMove (tagged_ket)
open SmallCycleControl (tagged)
open PulseRoutePlace (transport transport_ket relabel run_relabel relabel_length liftWires transport_clean)
open OriginalAlphabet.PulseAddress
open GridTensorCore (read read_at state state_at)
open NandCompiler (zeros clean_ket)
variable {r p : ℕ}

open ExteriorDual (Middle Long Letters Vector woven supported)
open BitCircuit (code)
variable {k : ℕ}

open GridFlagAux (turn)
open Control (flat)
open ShuffleLift (slot)

def markers (σ : Orders r) : Rows r := fun i j => (σ i j).castAdd r

theorem record_eq (σ : Orders r) : record σ = words (markers σ) := by sorry

theorem record_injective (r : ℕ) : Function.Injective (record (r:=r)) := by sorry

def residue (r : ℕ) (v : Space (cells r)) :=
  ∑ σ : Orders r, slot (turn (flat (r*col r) (cells r))) (record σ) (orderAmplitude σ • v)

theorem residue_norm (r : ℕ) (v : Space (cells r)) : ‖residue r v‖ = ‖v‖ := by sorry

def residueMap (r : ℕ) :
    Space (cells r) →ₗᵢ[ℂ] Space (r*col r+cells r) :=
    { toFun := residue r
      map_add' := by intros;simp only [residue,smul_add,map_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c v
        simp only [residue,map_smul,Finset.smul_sum,RingHom.id_apply]
        exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
      norm_map' := residue_norm r }

def reserve (r : ℕ) : Space (cells r) →ₗᵢ[ℂ] Space (total r) :=
  (clean _ (r*work r)).comp (residueMap r)

theorem reserve_ket (x : ExteriorDual.Group r) :
    reserve r (ket (occupancy x)) = compressed x := by sorry

theorem group_unit (hr : 0<r) (x : ExteriorDual.Group r) (h : middle x) :
    ‖alternating x h‖ = 1 := by sorry

theorem slice_run (hr : 0<r) (f : Vector k r) (hf : supported f) (w : Letters k r) :
    run (bundle hr) (ReachPad (long_le r) (longSlice f w)) =
      reserve r (ExteriorDual.slice f w) := by sorry

theorem slice_reverse (hr : 0<r) (f : Vector k r) (hf : supported f) (w : Letters k r) :
    run (dagger (bundle hr)) (reserve r (ExteriorDual.slice f w)) =
      ReachPad (long_le r) (longSlice f w) := by sorry

end FourierSchur.ExteriorCompress

end
end

-- Exterior Dual Pad
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Convert the normalized exterior swap into H⁺ on exactly b letters
at width b. The positive swap cannot introduce a letter absent in both words. -/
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

open Transfer (Test create remove unitOp signAt)
variable {m d : ℕ}

open OriginalAlphabet (interaction pad pad_ops pad_absent padJoint)
open HaarPair (ops)
variable {b D j l : ℕ}

theorem swap_embed (e : Fin j ↪ Fin b) (hw : D ≤ b) (v : HaarPair.Space k l j D) :
    interaction k l b b false (pad k l e hw v) =
      pad k l e hw (interaction k l j D false v) := by sorry

def alphabet (h : r+r ≤ b) : Modes r ↪ Fin b := ⟨Fin.castLE h,Fin.castLE_injective h⟩

def forSwap (h : r+r ≤ b) (hw : r ≤ D) (hD : D ≤ b) {f : Vector k r}
    (hf : supported f) (hd : dataWidth D f) : HaarPair.Space k (r*r) b b :=
  pad k (r*r) (alphabet h) hD (promise hw hf hd)

theorem forSwap_norm (h : r+r ≤ b) (hw : r ≤ D) (hD : D ≤ b) {f : Vector k r}
    (hf : supported f) (hd : dataWidth D f) : ‖forSwap h hw hD hf hd‖ = ‖f‖ := by sorry

theorem on_b_letters (h : r+r ≤ b) (hb : 0 < b) (hw : r ≤ D) (hD : D ≤ b)
    {f : Vector k r} (hf : supported f) (hd : dataWidth D f) (t : ℝ) :
    (QueryPrecision.evolution (interaction k (r*r) b b false) b (t*b/r)
      (forSwap h hw hD hf hd)).val =
      padJoint k (r*r) (alphabet h) (woven k r (pulse k r false t f)) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single binary request for the group change of basis in I.1.
The two lists may be generated independently. A request specifies L, n, r
and contains no clock value or active data length. -/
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

def request (L n r : ℕ) := Nat.pair L (Nat.pair (n-1) (r-1))
def level (z : ℕ) := z.unpair.1
def capacity (z : ℕ) := z.unpair.2.unpair.1+1
def copies (z : ℕ) := z.unpair.2.unpair.2+1
def precision (A a : ℝ) (z : ℕ) := QueryPrecision.bits (A+a) (level z)

theorem unpack_request (L : ℕ) (hn : 0 < n) (hr : 0 < r) :
    level (request L n r) = L ∧ capacity (request L n r) = n ∧
    copies (request L n r) = r := by sorry

theorem printed (A a : ℝ) :
    let D := fun z => extent (precision A a z) (capacity z) (copies z)
    let U := fun z => openGroup (precision A a z) (capacity z) (copies z)
    let V := fun z => closeGroup (precision A a z) (capacity z) (copies z)
    Fast D ∧ Uniform parameters D U ∧ Uniform parameters D V ∧
    Uniform parameters D (fun z => dagger (U z)) ∧
    Uniform parameters D (fun z => dagger (V z)) ∧
    ∀ z, (U z).length + (V z).length ≤
      12*(copies z)^2 + (capacity z)*(2*⌈A+a⌉₊*(level z)+3) := by sorry

theorem joint_error (hr : 0 < r) (A a : ℝ) (L : ℕ) (hn : (n:ℝ) ≤ Real.exp (a*L))
    (x : Bits n) (h : k ≤ n) (hx : occupiedCount x = k) {τ : ℝ} (ht : |τ| ≤ 1)
    (f : Vector k r) (U : Circuit (extent (QueryPrecision.bits (A+a) L) n r)) :
    let p := QueryPrecision.bits (A+a) L
    let t := code (ElementaryFixed.quant p τ)
    let V := openGroup p n r ++ U ++ closeGroup p n r
    let f₀ := packet t x h f
    let f₁ := packet t x h (pulse k r true τ f)
    let g₀ := packet t x h (unstar f)
    let g₁ := packet t x h (pulse k r false τ (unstar f))
    ‖run V f₀ - f₁‖ ≤ ‖run U g₀ - g₁‖ + Real.exp (-A*L)*‖f‖ ∧
    ‖run (dagger V) f₁ - f₀‖ ≤ ‖run (dagger U) g₁ - g₀‖ + Real.exp (-A*L)*‖f‖ := by sorry

theorem middle_states (f : Vector k r) (hf : supported f) (τ : ℝ) :
    supported (unstar f) ∧ supported (pulse k r false τ (unstar f)) ∧
      supported (pulse k r true τ f) := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Compress Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact conjugation on occupied auxiliary words. The shared phase correction
is displayed on the retained-time branch, including its sign. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.ExteriorCompress
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (ket join)
open SmallValid (bits)
open scoped Classical
variable {n d m z a b : ℕ} {v : ℕ → Bool} {X Y : DataBank}

open ExteriorDual (Rows Orders sortedRows permRows middle occupancy cells orderAmplitude)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.ClockLift
open OriginalAlphabet.RowMove (tagged_ket)
open SmallCycleControl (tagged)
open PulseRoutePlace (transport transport_ket relabel run_relabel relabel_length liftWires transport_clean)
open OriginalAlphabet.PulseAddress
open GridTensorCore (read read_at state state_at)
open NandCompiler (zeros clean_ket)
variable {r p : ℕ}

open ExteriorDual (Middle Long Letters Vector woven supported)
open BitCircuit (code)
variable {k : ℕ}

open ExteriorDual (slice complement group_run pulse unstar unstar_degree)

def loaded (f : Vector k r) (w : Letters k r) :=
  ReachPad (long_le r) (longSlice f w)

theorem all_patterns (r : ℕ) : Function.Surjective (occupancy (r:=r)) := by sorry

theorem holes_reserve (v : Space (cells r)) :
    run (holes r) (reserve r v) = reserve r (run (complement (cells r)) v) := by sorry

theorem holes_inverse (v : Space (cells r)) :
    run (dagger (holes r)) (reserve r v) =
      reserve r (run (dagger (complement (cells r))) v) := by sorry

theorem loaded_norm (hr : 0<r) {f : Vector k r} (hf : supported f) (w : Letters k r) :
    ‖loaded f w‖ = ‖slice f w‖ := by sorry

theorem physical_open (hr : 0<r) {f : Vector k r} (hf : supported f) (w : Letters k r) :
    run (hodge hr) (loaded f w) = loaded (unstar f) w := by sorry

theorem physical_close (hr : 0<r) {f : Vector k r} (hf : supported f) (w : Letters k r) :
    run (dagger (hodge hr)) (loaded (unstar f) w) = loaded f w := by sorry

theorem corrected_return (hr : 0<r) {f : Vector k r} (hf : supported f)
    (w : Letters k r) (t : ℝ) :
    run (dagger (hodge hr))
      (Complex.exp (Complex.I * (t:ℂ) * k) • loaded (pulse k r false t (unstar f)) w) =
      loaded (pulse k r true t f) w := by sorry

end FourierSchur.ExteriorCompress

end
end

-- Exterior Dual Slices
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A binary-computable subdivision count and the actual unit-time calls
to the word swap. The positive word pulse never needs a contraction call. -/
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

open Transfer (Test create remove unitOp signAt)
variable {m d : ℕ}

open OriginalAlphabet (padJoint)
open OriginalAlphabet.Retained (evolution evolution_add evolution_zero)
variable {b l D : ℕ}

def divisions (b r : ℕ) := b/r + 1
def duration (b r : ℕ) (t : ℝ) := t*b/r / divisions b r

theorem divisions_fast {B R : ℕ → ℕ} (hb : Fast B) (hr : Fast R) :
    Fast (fun z => divisions (B z) (R z)) := by sorry

theorem divisions_bound (hr : 0 < r) (h : r ≤ b) :
    b ≤ divisions b r * r ∧ divisions b r * r ≤ 2*b := by sorry

theorem duration_allowed (hr : 0 < r) (h : r ≤ b) {t : ℝ} (ht : |t| ≤ 1) :
    |duration b r t| ≤ 1 := by sorry

def singleCall (k l b : ℕ) (t : ℝ) (v : HaarPair.Space k l b b) :=
  evolution k l b b false t v

theorem call_add (N : ℕ) (t : ℝ) (v : HaarPair.Space k l b b) :
    (singleCall k l b t)^[N] v = evolution k l b b false (N*t) v := by sorry

def swapCalls (k b r : ℕ) (t : ℝ) :=
  (singleCall k (r*r) b (duration b r t))^[divisions b r]

theorem word_calls (h : r+r ≤ b) (hb : 0 < b) (hw : r ≤ D) (hD : D ≤ b)
    {f : Vector k r} (hf : supported f) (hd : dataWidth D f) (t : ℝ) :
    (swapCalls k b r t (forSwap h hw hD hf hd)).val =
      padJoint k (r*r) (alphabet h) (woven k r (pulse k r false t f)) := by sorry

theorem legal_calls (h : r+r ≤ b) (hr : 0 < r) (hk : k ≤ b^2) {t : ℝ} (ht : |t| ≤ 1) :
    k ≤ b^2 ∧ r*r ≤ b^2 ∧ |duration b r t| ≤ 1 ∧ divisions b r * r ≤ 2*b := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Return
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The corrected identity on the actual b-letter words.  Signs and the
physical time subdivision refer to the same normalized group vector. -/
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

open Transfer (Test create remove unitOp signAt)
variable {m d : ℕ}

open OriginalAlphabet (padJoint)
variable {b D : ℕ}

theorem unstar_right (f : Vector k r) : unstar (transform k r f) = f := by sorry

theorem unstar_scale (c : ℂ) (f : Vector k r) : unstar (c • f) = c • unstar f := by sorry

theorem corrected_swap (hr : 0 < r) (t : ℝ) (f : Vector k r) :
    unstar (pulse k r true t f) = correction k t • pulse k r false t (unstar f) := by sorry

def dualInput (h : r+r ≤ b) (hw : r ≤ D) (hD : D ≤ b) {f : Vector k r}
    (hf : supported f) (hd : dataWidth D f) :=
  forSwap h hw hD (unstar_degree hf) (dataWidth_unstar hd)

theorem dualInput_norm (h : r+r ≤ b) (hw : r ≤ D) (hD : D ≤ b) {f : Vector k r}
    (hf : supported f) (hd : dataWidth D f) :
    ‖dualInput h hw hD hf hd‖ = ‖f‖ := by sorry

def target (h : r+r ≤ b) (f : Vector k r) :=
  padJoint k (r*r) (alphabet h) (woven k r (unstar f))

theorem corrected_calls (h : r+r ≤ b) (hr : 0 < r) (hw : r ≤ D) (hD : D ≤ b)
    {f : Vector k r} (hf : supported f) (hd : dataWidth D f) (t : ℝ) :
    correction k t • (swapCalls k b r t (dualInput h hw hD hf hd)).val =
      target h (pulse k r true t f) := by sorry

theorem swapCalls_norm (t : ℝ) (v : HaarPair.Space k (r*r) b b) :
    ‖swapCalls k b r t v‖ = ‖v‖ := by sorry

theorem corrected_calls_bound (h : r+r ≤ b) (hr : 0 < r) (hw : r ≤ D) (hD : D ≤ b)
    {f : Vector k r} (hf : supported f) (hd : dataWidth D f) (A a : ℝ) (L : ℕ)
    (hn : (n:ℝ) ≤ Real.exp (a*L)) (x : Bits n) (hx : occupiedCount x = k)
    {t : ℝ} (ht : |t| ≤ 1) :
    let p := QueryPrecision.bits (A+a) L
    let δ := PulseSlot.Signed.decode p (BitCircuit.code (ElementaryFixed.quant p t))
    let v := dualInput h hw hD hf hd
    ‖correction k δ • (swapCalls k b r t v).val - target h (pulse k r true t f)‖ ≤
      Real.exp (-A*L)*‖f‖ := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Repeat
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A physical circuit for repeated swap calls followed by the controlled
phase.  The raw word layout and all work bits are included. -/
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

variable {b N : ℕ}

def chain (m : ℕ) (U : Circuit N) := (List.range m).flatMap (fun _ => U)

theorem chain_succ (m : ℕ) (U : Circuit N) : chain (m+1) U = chain m U ++ U := by sorry

theorem chain_length (m : ℕ) (U : Circuit N) : (chain m U).length = m*U.length := by sorry

theorem chain_error (m : ℕ) (U : Circuit N) (x : ℕ → Space N) :
    ‖run (chain m U) (x 0) - x m‖ ≤
      ∑ i ∈ Finset.range m, ‖run U (x i) - x (i+1)‖ := by sorry

def stepCircuit (p n m N : ℕ) (U : Circuit (2*p+4+n+N)) : Circuit (2*p+4+n+N) :=
  chain m U ++ place (flat (2*p+4+n) N) (flags p n)

def attach (t : Bits (2*p+4)) (x : Bits n) : Space N →ₗᵢ[ℂ] Space (2*p+4+n+N) :=
  slot (turn (flat (2*p+4+n) N)) (join t x)

theorem step_length (p n m N : ℕ) (U : Circuit (2*p+4+n+N)) :
    (stepCircuit p n m N U).length = m*U.length+n*(p+3) := by sorry

theorem attach_phase (t : Bits (2*p+4)) (x : Bits n) (v : Space N) :
    run (place (flat (2*p+4+n) N) (flags p n)) (attach t x v) =
      correction (occupiedCount x) (decode p t) • attach t x v := by sorry

theorem step_error (t : Bits (2*p+4)) (x : Bits n) (m : ℕ) (U : Circuit (2*p+4+n+N))
    (v : ℕ → Space N) (y : Space N) :
    ‖run (stepCircuit p n m N U) (attach t x (v 0)) - attach t x y‖ ≤
      (∑ i ∈ Finset.range m, ‖run U (attach t x (v i)) - attach t x (v (i+1))‖) +
        ‖correction (occupiedCount x) (decode p t) • v m - y‖ := by sorry

end FourierSchur.ExteriorDual

end
end

-- Exterior Join Swap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The permitted H⁺ primitive of Appendix I, on the binary registers of Proposition 7.1. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState nativeWidth native_norm)
open ElementaryFixed (W quant)
open BitCircuit (code)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n r p k l j b K N M : ℕ}

open QueryPhysical (Sections Supported pulse)
open PulseCompact (defect)

def SwapAction (F : Circuit N) (p K b : ℕ) (ε : ℝ) : Prop :=
  ∃ h : nativeWidth p K b ≤ N, ∀ (v : Sections p K b) (t : ℝ),
    Supported b v → (∀ c, v c ≠ 0 → c.2.1 = false ∧ quant p t = c.1) → |t| ≤ 1 →
    ‖defect F h (nativeState v) (nativeState (pulse b (fun _ => t) v))‖ ≤ ε * ‖nativeState v‖

end FourierSchur.ExteriorJoin

end
end
