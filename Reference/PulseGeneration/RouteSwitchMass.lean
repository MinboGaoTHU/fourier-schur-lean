import Reference.AlphabetCircuits.InterlockApplication

-- Digital Pulse Edge TM Route Switch Mass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The sampled physical comparison is an isometry on every digital vector, regardless of support. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def Records (F : PairWords k l g r → Points g r κ → Space m) : Prop :=
  ∃ f : Points g r κ × PairWords k l g r → Bits m,
    Function.Injective f ∧ ∀ i z, F i z = ket (f (z,i))

theorem mass (F : PairWords k l g r → Points g r κ → Space m) (h : Records F)
    (x : Digital (2^κ) k l g r) :
    ‖wordState F x‖ = ‖x‖ := by sorry

theorem difference (F : PairWords k l g r → Points g r κ → Space m) (h : Records F)
    (x y : Digital (2^κ) k l g r) :
    ‖wordState F x - wordState F y‖ = ‖x-y‖ := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Pulse Slot Masked Link Fast
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Output-sensitive generation of the occupancy-to-group permutation in both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (width code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open OriginalAlphabet.ClockLift (Stripe.merge Stripe.joined)
variable {N P W S : ℕ → ℕ} {A E : ℕ → Bool}

open OriginalAlphabet (dataSize dataWires pairIndex pairIndex_left pairIndex_right letterIndex)
open OriginalAlphabet (letterIndex_val)
open OriginalAlphabet.ClockLift

namespace Link
open PulseRoute (outer inner mask Source body)
open OriginalAlphabet.Unpack (raw plain)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)

theorem rotate_fast (hn : Fast N) :
    Uniform parameters (fun z => N z+2) (fun z => rotate (N z)) := by sorry

theorem flip_fast (hn : ∀ z, 0 < N z) (hN : Fast N) (hp : Fast P) (hw : Fast W) :
    Uniform parameters (fun z => (N z+N z)*(P z+W z+2))
      (fun z => flip (N z) (P z) (W z)) := by sorry

theorem unflip_fast (hn : ∀ z, 0 < N z) (hN : Fast N) (hp : Fast P) (hw : Fast W) :
    Uniform parameters (fun z => (N z+N z)*(P z+W z+2))
      (fun z => dagger (flip (N z) (P z) (W z))) := by sorry

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Original Alphabet Coherent Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical sorter and matrix-packet execution with the actual
retained input as prefix. The sorted row state is shared by both
directions of the reversible readout. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

abbrev held (s g w c : ℕ) := s + g*head (2^w) c

def stage (k K p w b q c : ℕ) (V : Circuit (held s g w c)) (F : Circuit (N+1)) :=
  Window.execute k g p w b (held s g w c) (spanAt k g K w b q c N)
    (enough k g K w b q c N)
    (Cell.execute coeff s g K (2^widthN (k+g)) (2^(w+1)) (2^w) b q c V F)

def observe (k K p w b q c N : ℕ) (V : Circuit (held s g w c)) :=
  Dispatch.view p (enough k g K w b q c N)
    (place (flat (held s g w c) (g*spanAt k g K w b q c N)) V)

def flag (K b q c N : ℕ) (a : Requests p g) (x : Source p w k) (u : Bits s) :=
  (Window.embed (held s g w c) (enough k g K w b q c N) a x).comp
    (prefixMap u (cut k g K w b q c N) g)

def rows (hk : k ≤ K) (b q N : ℕ) (a : Requests p g) (x : Source p w k)
    (v : Header (ticks c)) (z : Fin g → Planes (2^w) (2*c)) :=
  rowState N b q (cap_letters w) (by positivity) (GroupRows.line b hk (command v z) a x)

theorem actual (hk : k ≤ K) (b q : ℕ) (V : Circuit (held s g w c)) (F : Circuit (N+1))
    (a : Requests p g) (ha : PulseRoute.Unique a) (x : Source p w k) (u : Bits s)
    (v : Header (ticks c)) (z : Fin g → Planes (2^w) (2*c))
    (d : Space (held s g w c))
    (h : run V d = slot (flat s (g*head (2^w) c)) (data v (arrays z)) (ket u)) :
    let X := Window.input (g*spanAt k g K w b q c N) (b^2) a x d
    let E := observe k K p w b q c N V
    let C := stage k K p w b q c V F
    let B := batch coeff g K (2^widthN (k+g)) (2^(w+1)) (2^w) b q c F
    let I := flag K b q c N a x u
    let J := rows hk b q N a x v z
    run E X = I J ∧ run E (run C X) = I (run B J) := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact changeDefect accounting at the real physical waveform input, including the adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def sampled (F : PairWords k l g r → Points g r κ → Space m) (u : Bool) (x : W k l g r) :=
  wordState F (encodeBasis (2^κ) k l g r u x)

def loss (κ : ℕ) (u v : Bool) (x : W k l g r) :=
  ‖PulseGrid.changeDefect (k:=k) (l:=l) (2^κ) (axesOrder g r) u v x‖

theorem defect (hκ : 0 < κ) (u v : Bool) (F : PairWords k l g r → Points g r κ → Space m)
    (hF : Records F) (C : Circuit m) (h : ∀ i, Maps (F i) u v C) (x : W k l g r) :
    ‖run C (sampled F u x) - sampled F v x‖ = loss κ u v x ∧
    ‖run (dagger C) (sampled F v x) - sampled F u x‖ = loss κ u v x := by sorry

theorem grid_inj : Function.Injective (field (g:=g) (r:=r) (κ:=κ)) := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Pulse Slot Masked Link Head
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Combine the exact basis change and transposition in one uniformly generated list, including its inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (width code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open OriginalAlphabet.ClockLift (Stripe.merge Stripe.joined)
variable {N P W S : ℕ → ℕ} {A E : ℕ → Bool}

open OriginalAlphabet (dataSize dataWires pairIndex pairIndex_left pairIndex_right letterIndex)
open OriginalAlphabet (letterIndex_val)
open OriginalAlphabet.ClockLift

namespace Link
open PulseRoute (outer inner mask Source body)
open OriginalAlphabet.Unpack (raw plain)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)

variable {R : ℕ → Bool}
abbrev data (K p w : ℕ) := (K+K)*(p+w+2)
abbrev scratch (K : ℕ) := (K+K)*1

def head (K p w : ℕ) (a r : Bool) : Circuit (total K p w) :=
  circuit K p w a r ++ place (flat (data K p w) (scratch K)) (flip K p w)

theorem head_price (K p w : ℕ) (a r : Bool) :
    (head K p w a r).length = K*cost p a+(K+K)*3 := by sorry

theorem lifted_fast {V : ∀ z, Circuit (N z)} (hn : Fast N) (hs : Fast S)
    (hv : Uniform parameters N V) :
    Uniform parameters (fun z => N z + S z) (fun z => place (flat (N z) (S z)) (V z)) := by sorry

theorem head_uniform (hn : ∀ z, 0 < N z) (hN : Fast N) (hp : Fast P) (hw : Fast W)
    (ha : Fast A) (hr : Fast R) :
    Uniform parameters (fun z => total (N z) (P z) (W z))
      (fun z => head (N z) (P z) (W z) (A z) (R z)) := by sorry

theorem tail_uniform (hn : ∀ z, 0 < N z) (hN : Fast N) (hp : Fast P) (hw : Fast W)
    (ha : Fast A) (hr : Fast R) :
    Uniform parameters (fun z => total (N z) (P z) (W z))
      (fun z => dagger (head (N z) (P z) (W z) (A z) (R z))) := by sorry

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Original Alphabet Coherent Exchange
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact equality of the errors on full joint superpositions. In
particular no factor proportional to the number of words is lost. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

theorem flags (K b q c N : ℕ) (a : Requests p g) (x y : Source p w k) (u v : Bits s)
    (V W : Space (g * frame k g K w b q c N)) :
    ⟪flag K b q c N a x u V,flag K b q c N a y v W⟫_ℂ =
      if (PulseRoute.bank (b^2) a x).1 = (PulseRoute.bank (b^2) a y).1 then
        if u = v then ⟪V,W⟫_ℂ else 0 else 0 := by sorry

def distance (U : Circuit n) (d : ι → Space n) (f h : ι → ℂ) :=
  ‖run U (∑ j, f j • d j) - ∑ j, h j • d j‖

theorem expose (U E : Circuit n) (d : ι → Space n) (f h : ι → ℂ)
    (T : ι → Space m → Space n) (x y : ι → Space m)
    (hd : ∀ i, run E (d i) = T i (y i) ∧ run E (run U (d i)) = T i (x i)) :
    distance U d f h = ‖(∑ i, f i • T i (x i)) - ∑ i, h i • T i (y i)‖ := by sorry

def sorted (K b q c N : ℕ) (a : Requests p g) (x : ι → Source p w k)
    (d : ι → Space (held s g w c)) :=
  fun i => Window.input (g*spanAt k g K w b q c N) (b^2) a (x i) (d i)

theorem compare (hk : k ≤ K) (b q : ℕ) (F : Circuit (N+1))
    (a : Requests p g) (ha : PulseRoute.Unique a) (x : ι → Source p w k)
    (v : ι → Header (ticks c)) (z : ι → Fin g → Planes (2^w) (2*c))
    (V : Circuit (held s g w c)) (d : ι → Space (held s g w c)) (u : ι → Bits s)
    (h : ∀ i, run V (d i) = slot (flat s (g*head (2^w) c)) (data (v i) (arrays (z i))) (ket (u i)))
    (W : Circuit (held m g w c)) (e : ι → Space (held m g w c)) (t : ι → Bits m)
    (he : ∀ i, run W (e i) = slot (flat m (g*head (2^w) c)) (data (v i) (arrays (z i))) (ket (t i)))
    (ht : ∀ i j, u i = u j ↔ t i = t j) (f h' : ι → ℂ) :
    distance (stage k K p w b q c V F) (sorted K b q c N a x d) f h' =
      distance (stage k K p w b q c W F) (sorted K b q c N a x e) f h' := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Point
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Injective word encodings in the shared Active.input register keep the exact physical comparison norm. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def table (m n : ℕ) (f : PairWords k l g r → Bits (m+n*span c))
    (i : PairWords k l g r) (z : Points g r (2*c)) :=
  Active.input m n g r c (samples z) (ket (f i))

def pointBits (m n : ℕ) (x : Bits (m+n*span c)) (z : Points g r (2*c)) :=
  join (join (join (Control.pack (flat _ _) (field z) x)
    (zeros (g*(span c+bytes r (2*c))))) (zeros 1)) (zeros (g*(span (ticks c)+bytes r (2*c))))

theorem point_inj (m n : ℕ) {x y : Bits (m+n*span c)} {z t : Points g r (2*c)}
    (h : pointBits m n x z = pointBits m n y t) : z = t ∧ x = y := by sorry

theorem registered (m n : ℕ) (f : PairWords k l g r → Bits (m+n*span c))
    (hf : Function.Injective f) : Records (table (c:=c) m n f) := by sorry

theorem registered_error (m n : ℕ) (hc : 0 < c) (u v : Bool)
    (f : PairWords k l g r → Bits (m+n*span c)) (hf : Function.Injective f)
    (x : W k l g r) :
    let Y := table (c:=c) m n f
    let U := installed m n g r c u v
    ‖run U (sampled Y u x) - sampled Y v x‖ = loss (2*c) u v x ∧
    ‖run (dagger U) (sampled Y v x) - sampled Y u x‖ = loss (2*c) u v x := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Pulse Slot Masked Link Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The complete input to the grouped loader, with both words in standard order and all auxiliary bits clean. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (width code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open OriginalAlphabet.ClockLift (Stripe.merge Stripe.joined)
variable {N P W S : ℕ → ℕ} {A E : ℕ → Bool}

open OriginalAlphabet (dataSize dataWires pairIndex pairIndex_left pairIndex_right letterIndex)
open OriginalAlphabet (letterIndex_val)
open OriginalAlphabet.ClockLift

namespace Link
open PulseRoute (outer inner mask Source body)
open OriginalAlphabet.Unpack (raw plain)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)

open HaarDynamics HaarTail HaarPulse HaarPulse.Pulse HaarLoops FockUnitary PulseGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner

def after (c : Frame p w K k) (f : Frame p w K l) (v : States k l (2^p) (2^w)) :
    Space (raw K (p+1) w + raw K (p+1) w) :=
  ∑ i, v.val i • ket (out (paired c f i))

def entered (c : Frame p w K k) (f : Frame p w K l) (v : States k l (2^p) (2^w)) :=
  Model.clean (data K p w) (scratch K)
    (transport (matchWidth K p w).symm (after c f v))

theorem placed (x : Pair p w K) :
    run (place (flat (data K p w) (scratch K)) (flip K p w))
        (loaded K p w (ket (code x))) =
      Model.clean (data K p w) (scratch K)
        (transport (matchWidth K p w).symm (ket (out x))) := by sorry

theorem entrance (c : Frame p w K k) (f : Frame p w K l) (v : States k l (2^p) (2^w)) :
    run (place (flat (data K p w) (scratch K)) (flip K p w))
      (loaded K p w (registerPair c f v)) = entered c f v := by sorry

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Original Alphabet Coherent Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Fan-out from the retained signed clock leaves an orthogonal label
that remembers exactly the original bystanders and sampled planes. -/
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

open Port (span)
open Fan (bytes)
open BitCircuit (code)
open GridTensorCore (read)

variable {r : ℕ}

def carried (y : Bits m) (z : Bits (n*span c)) (v : Header c)
    (b : Fin g → Planes r (2*c)) : Bits (Active.offset m n g r c) :=
  join (join (join (join y z) (Dispatch.planes b)) (data v (arrays b))) (zeros 1)

theorem carried_eq (y y' : Bits m) (z : Bits (n*span c)) (v : Header c)
    (b b' : Fin g → Planes r (2*c)) :
    carried y z v b = carried y' z v b' ↔ y = y' ∧ b = b' := by sorry

theorem carries (y : Bits m) (z : Bits (n*span c)) (v : Header c)
    (b : Fin g → Planes r (2*c)) :
    retainedData v (arrays b) (Fan.held z (bundle (arrays b)) (ket y)) = ket (carried y z v b) := by sorry

def withPort (y : Bits m) (z : Bits (n*span c)) (b : Fin g → Planes r (2*c)) :=
  Active.input m n g r c b (slot (flat m (n*span c)) z (ket y))

def fan (m r c : ℕ) (hg : 1 ≤ g) (i : Fin n) :=
  board (m:=m) c (bytes r (2*c)) hg i []

theorem receipt (hg : 1 ≤ g) (i : Fin n) (y : Bits m) (z : Bits (n*span c))
    (v : Header c) (h : read (Hot.rows n (span c)) z i = code v)
    (b : Fin g → Planes r (2*c)) :
    run (fan m r c hg i) (withPort y z b) =
      slot (flat (Active.offset m n g r c) (g*head r c))
        (data (lift v) (arrays b)) (ket (carried y z v b)) := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Source
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The standalone pulse's original source stores the untouched clock header beside the matrix controls. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

def letters (B n : ℕ) (x : Source p w k) : Bits (Unpack.bank k (2^p) p w B n) :=
  fun i => if h : i.val < Unpack.raw k p w then plain x ⟨i,h⟩ else false

theorem letters_inj (B n : ℕ) : Function.Injective (letters (k:=k) (p:=p) (w:=w) B n) := by sorry

theorem exterior_eq (B n : ℕ) (x : Source p w k) (y : Space m) :
    Ma.exterior k p w B n x y = slot (flat m _) (letters B n x) y := by sorry

def sent (m g r c : ℕ) (u v : Bool) :=
  lift (g*head r c) (owned (m+1*face c) g r c u v)

theorem start_run (u v : Bool) (x : Bits m) (y : Header (ticks c)) (z : Points g r (2*c)) :
    run (sent m g r c u v) (Dispatch.start x y (samples z)) =
      ∑ t : Points g r (2*c), run (standard g r (2*c) u v) (ket (gridCode z)) (gridCode t)
        • Dispatch.start x y (samples t) := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Pulse Slot Masked Link Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same printed circuit implements the physical Ma on the requested word and makes the enlarged keys available to the actual router. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (width code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open OriginalAlphabet.ClockLift (Stripe.merge Stripe.joined)
variable {N P W S : ℕ → ℕ} {A E : ℕ → Bool}

open OriginalAlphabet (dataSize dataWires pairIndex pairIndex_left pairIndex_right letterIndex)
open OriginalAlphabet (letterIndex_val)
open OriginalAlphabet.ClockLift

namespace Link
open PulseRoute (outer inner mask Source body)
open OriginalAlphabet.Unpack (raw plain)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)

open HaarDynamics HaarTail HaarPulse HaarPulse.Pulse HaarLoops FockUnitary PulseGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner

theorem forward (dual : Bool) (y : PulseChoice) (c : Frame p w K k) (f : Frame p w K l)
    (v : States k l (2^p) (2^w)) :
    run (head K p w y.2.1 y.1) (loaded K p w (registerPair c f v)) =
      entered c f (routeBasis k l (chosen (2^w) ⟨p,rfl⟩ dual y) v) := by sorry

theorem reverse (dual : Bool) (y : PulseChoice) (c : Frame p w K k) (f : Frame p w K l)
    (v : States k l (2^p) (2^w)) :
    run (dagger (head K p w y.2.1 y.1))
      (entered c f (routeBasis k l (chosen (2^w) ⟨p,rfl⟩ dual y) v)) =
      loaded K p w (registerPair c f v) := by sorry

theorem exact_count (y : PulseChoice) (K p w : ℕ) :
    let V := head K p w y.2.1 y.1
    V.length + (dagger V).length = 2*K*(cost p y.2.1+6) := by sorry

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Original Alphabet Coherent Transfer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Equality of the actual coherent error and the error for the
pulse table, with an arbitrary spectator encoding. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

open Port (span)
open Fan (bytes)
open BitCircuit (code)
open GridTensorCore (read)

variable {r : ℕ}

theorem transfer (hk : k ≤ K) (b q : ℕ) (F : Circuit (N+1))
    (a : Requests p g) (ha : PulseRoute.Unique a) (x : ι → Source p w k)
    (hg : 1 ≤ g) (i : Fin n) (z : Bits (n*span c))
    (v : Header c) (h : read (Hot.rows n (span c)) z i = code v)
    (y : ι → Bits m) (t : ι → Bits s) (ht : ∀ i j, y i = y j ↔ t i = t j)
    (B : ι → Fin g → Planes (2^w) (2*c)) (f h' : ι → ℂ) :
    distance (stage k K p w b q c (fan m (2^w) c hg i) F)
        (sorted K b q c N a x (fun j => withPort (y j) z (B j))) f h' =
      distance (Dispatch.dispatch k K p w b q c s hg F)
        (fun j => Dispatch.source K b q N a (x j) (t j) (lift v) (B j)) f h' := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Original Alphabet Coherent Record
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The prefix used by the comparison is read directly from the real
prepared packet. Its bit string is injective in the retained data and seed. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

open Port (span)
open Fan (bytes)
open BitCircuit (code)
open GridTensorCore (read)

variable {r : ℕ}

open Retained
open GridPrinter.Request (Input)
open Interlock (Packet)
open Interlock.Packet (Times ClockInput)
open PulseAddress.Bank
variable {A C a : ℝ} {dual side : Bool} {x : Input}
variable {θ : Times A C a dual x}

def record (A C a : ℝ) (dual : Bool) (x : Input)
    (θ : Times A C a dual x) (t : ClockInput A C x) (b : Bits (Opening.width a x)) :
    Bits (Commands.size A C a dual x) :=
  join (join (join t (join b (Select.words (Tape.depth A a x) θ)))
    (Select.words (Tape.depth A a x) (Select.take A C a dual x t θ)))
    (Commands.staticBits A C a dual x)

theorem record_injective (θ : Times A C a dual x) (t : ClockInput A C x) :
    Function.Injective (record A C a dual x θ t) := by sorry

theorem join_kets (u : Bits k) (w w₁ : Bits l) (v : Bits m) (b : Bits n) :
    slot (flat (k+(n+l)+l) m) v
        (slot (flat (k+(n+l)) l) w₁ (Select.prepared u w (ket b))) =
      ket (join (join (join u (join b w)) w₁) v) := by sorry

theorem record_ket (θ : Times A C a dual x) (t : ClockInput A C x)
    (b : Bits (Opening.width a x)) :
    Interlock.recorded A C a dual x θ t (ket b) = ket (record A C a dual x θ t b) := by sorry

theorem witnessed (hr : Commands.Records A C a dual x θ)
    (hs : Select.Controls A C a dual x θ) (t : ClockInput A C x)
    (i : Fin (Tape.index A C a dual x)) :
    let v := Select.take A C a dual x t θ i
    let c := Tape.depth A a x
    let z := Port.snapshot A C a dual x t θ
    |v| ≤ 1 ∧ ∃ u : Header c,
      read (Hot.rows (Tape.index A C a dual x) (span c)) z i = code u ∧
      lift u = Loss.wave c dual (Series.pick A C a dual x i) v := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Record
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Isometric embeddings for both word orientations, with all routing slots still clear. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

def sourceLeft (B n : ℕ) (y : Header (ticks c)) (i : PairWords k l (2^p) (2^w))
    (z : Points (2^p) (2^w) (2*c)) :=
  Ma.exterior k p w B n i.1 (Dispatch.start (BitCircuit.code i.2) y (samples z))

def sourceRight (B n : ℕ) (y : Header (ticks c)) (i : PairWords k l (2^p) (2^w))
    (z : Points (2^p) (2^w) (2*c)) :=
  sourceLeft B n y i.swap z

def sourceBits (B n : ℕ) (y : Header (ticks c))
    (z : Points (2^p) (2^w) (2*c) × PairWords k l (2^p) (2^w)) :=
  Control.pack (flat _ _) (letters B n z.2.1)
    (join (label (BitCircuit.code z.2.2) y (samples z.1)) (zeros (2^p*head (2^w) c)))

theorem left_record (B n : ℕ) (y : Header (ticks c)) :
    Records (sourceLeft (k:=k) (l:=l) (p:=p) (w:=w) B n y) := by sorry

theorem right_record (B n : ℕ) (y : Header (ticks c)) :
    Records (sourceRight (k:=k) (l:=l) (p:=p) (w:=w) B n y) := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Pulse Slot Masked Link Select
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Occupied requests in the two encodings select exactly the same ordered sites. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (width code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open OriginalAlphabet.ClockLift (Stripe.merge Stripe.joined)
variable {N P W S : ℕ → ℕ} {A E : ℕ → Bool}

open OriginalAlphabet (dataSize dataWires pairIndex pairIndex_left pairIndex_right letterIndex)
open OriginalAlphabet (letterIndex_val)
open OriginalAlphabet.ClockLift

namespace Link
open PulseRoute (outer inner mask Source body)
open OriginalAlphabet.Unpack (raw plain)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)

open OriginalAlphabet.ActiveKeys (list unique)
open PulseSparse (Requests key stop key_lt key_inj)
open PulseRoute (Unique packed_mem packed_at length_exact length_zero bank_some bank_none
  position_at within destination_iff flag_iff cells_at mask_congr outer_letters inner_letters)
open RoutingRecord (Word)
variable {m B : ℕ} {q : Requests p m} {a : Word p}

def tagged (x : Initial p w K) := tag x.1 x.2

theorem tag_mask (x : Initial p w K) (i : Fin K) :
    mask (tagged x) i = if x.1 i then key (mask x.2 i) else stop p := by sorry

theorem selected (x : Initial p w K) (a : Word p) :
    (PulseRoute.packed (group true a) (source x)).1 =
      (PulseRoute.packed (key a) (tagged x)).1 := by sorry

theorem same_site {S T : Finset (Fin K)} (h : S = T)
    (i : Fin S.card) (j : Fin T.card) (he : i.val = j.val) :
    (S.orderIsoOfFin rfl i).val = (T.orderIsoOfFin rfl j).val := by sorry

theorem same_letter (x : Initial p w K) (a : Word p)
    (i : Fin (PulseRoute.packed (group true a) (source x)).1.card)
    (j : Fin (PulseRoute.packed (key a) (tagged x)).1.card) (he : i.val = j.val) :
    (PulseRoute.packed (group true a) (source x)).2.2 i =
      (PulseRoute.packed (key a) (tagged x)).2.2 j := by sorry

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Original Alphabet Coherent Shell
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Preserve the joint error under the actual address setup, sorting
shell, placement permutation, and common workspace extension. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

open Port (span)
open Fan (bytes)
open BitCircuit (code)
open GridTensorCore (read)

variable {r : ℕ}

open PulseRoutePlace (relabel run_relabel)
open Interlock (Located joinMap joinMap_eq entered)
open Unpack (bank lower_bound plain table shell)
open Reassemble (reg)
open PulseGrid (extendCircuit extend_action)

theorem intertwines (U : Circuit n) (V : Circuit m) (e : Space n →ₗᵢ[ℂ] Space m)
    (h : ∀ x, run V (e x) = e (run U x)) (d : ι → Space n) (y : ι → Space m)
    (hy : ∀ i, e (d i) = y i) (f t : ι → ℂ) :
    distance V y f t = distance U d f t := by sorry

theorem shell_error (a : g = 2^p) (U : Circuit (s+bank k g p w (b^2) (g*n)))
    (x : ι → Source p w k) (d : ι → Space s) (f t : ι → ℂ) :
    distance (shell s k g p w (b^2) (g*n) U)
        (fun i => reg k g p w b n (x i) (d i)) f t =
      distance U (fun i => Window.input (g*n) (b^2) (table p g a) (x i) (d i)) f t := by sorry

theorem enlarge (U : Circuit n) (h : n ≤ m) (d : ι → Space n) (y : ι → Space m)
    (hy : ∀ i, Dynamic.Extends h (d i) (y i)) (f t : ι → ℂ) :
    distance (extendCircuit h U) y f t = distance U d f t := by sorry

theorem placed {a : ℕ} {e : Equiv.Perm (Fin s)}
    (P Q : ι → Bits (Unpack.raw k p w) → Space s) (h : ∀ i, Located a e (P i) (Q i))
    (U : Circuit (s+bank k g p w (b^2) (g*n))) (x : ι → Source p w k)
    (f t : ι → ℂ) :
    let L := joinMap a (lower_bound k g p w (b^2) (g*n)) e
    distance (relabel L U)
        (fun i => entered (bank k g p w (b^2) (g*n)) (P i) (plain (x i))) f t =
      distance U (fun i => reg k g p w b n (x i) (Q i (zeros _))) f t := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Apply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The coordinate gate stream acting on the raw Algorithm 7.2 source. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

def mover (k l p w B n c : ℕ) (u v : Bool) :=
  lift (Unpack.bank k (2^p) p w B n)
    (sent (side l p w) (2^p) (2^w) c u v)

theorem maps_left (B n : ℕ) (u v : Bool) (y : Header (ticks c))
    (i : PairWords k l (2^p) (2^w)) :
    Maps (sourceLeft (p:=p) (w:=w) B n y i) u v (mover k l p w B n c u v) := by sorry

theorem maps_right (B n : ℕ) (u v : Bool) (y : Header (ticks c))
    (i : PairWords k l (2^p) (2^w)) :
    Maps (sourceRight (p:=p) (w:=w) B n y i) u v (mover l k p w B n c u v) := by sorry

theorem price (k l p w B n c : ℕ) (u v : Bool) :
    (mover k l p w B n c u v).length ≤ dim (2^p) (2^w) * ((2*c)^2+3*(2*c)+2) := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Pulse Slot Masked Link Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact lengths, overflow decisions and row contents for arbitrary lists of distinct active requests, including missing requests. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (width code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open OriginalAlphabet.ClockLift (Stripe.merge Stripe.joined)
variable {N P W S : ℕ → ℕ} {A E : ℕ → Bool}

open OriginalAlphabet (dataSize dataWires pairIndex pairIndex_left pairIndex_right letterIndex)
open OriginalAlphabet (letterIndex_val)
open OriginalAlphabet.ClockLift

namespace Link
open PulseRoute (outer inner mask Source body)
open OriginalAlphabet.Unpack (raw plain)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)

open OriginalAlphabet.ActiveKeys (list)
open PulseSparse (Requests key stop key_lt key_inj)
open PulseRoute (Unique packed_mem packed_at length_exact length_zero bank_some bank_none
  position_at within destination_iff flag_iff cells_at mask_congr outer_letters inner_letters)
open RoutingRecord (Word)
variable {m B : ℕ} {q : Requests p m} {a : Word p}

theorem row_length (x : Initial p w K) (hu : Unique q) (t : Fin m) :
    PulseRoute.length (list q) (source x) t =
      PulseRoute.length (slots q) (tagged x) t := by sorry

theorem row_at (x : Initial p w K) (hu : Unique q) (t : Fin m) (j : Fin B) :
    ((PulseRoute.bank B (list q) (source x)).2 t).2 j =
      ((PulseRoute.bank B (slots q) (tagged x)).2 t).2 j := by sorry

theorem rows_eq (x : Initial p w K) (hu : Unique q) (B : ℕ) :
    (PulseRoute.bank B (list q) (source x)).2 =
      (PulseRoute.bank B (slots q) (tag x.1 x.2)).2 := by sorry

theorem actual_cell (c : Frame p w K k) (hu : Unique q) (B : ℕ)
    (v : Source p w k) (t : Fin m) :
    ((PulseRoute.bank B (list q) (source (c.fill v))).2 t).2 =
      ((PulseRoute.bank B q v).2 t).2 := by sorry

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Original Alphabet Coherent Dense
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The unsorted word representation and the physically generated
row layout have exactly the same joint error as the pulse table. -/
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

open Port (span)
open Fan (bytes)
open BitCircuit (code)
open GridTensorCore (read)

variable {r : ℕ}

open Reassemble (reg sized)
variable {u : ℕ}

def body (k K p w b q c m : ℕ) (hu : u = 2^(w+1)) (hg : 1 ≤ g) (i : Fin n)
    (F : Circuit (N+1)) :=
  sized K k g p w u b q c N hu
    (Cell.execute coeff (Active.offset m n g (2^w) c) g K (2^widthN (k+g)) u
      (2^w) b q c (fan m (2^w) c hg i) F)

def plain (K b q c u N : ℕ) (x : ι → Source p w k)
    (y : ι → Bits m) (z : Bits (n*span c)) (B : ι → Fin g → Planes (2^w) (2*c)) :=
  fun j => reg k g p w b (Window.span k g K w u b q c N) (x j) (withPort (y j) z (B j))

theorem table_unique (he : g = 2^p) : PulseRoute.Unique (Unpack.table p g he) := by sorry

theorem dense (hk : k ≤ K) (b q : ℕ) (hu : u = 2^(w+1)) (F : Circuit (N+1))
    (he : g = 2^p) (x : ι → Source p w k)
    (hg : 1 ≤ g) (i : Fin n) (z : Bits (n*span c))
    (v : Header c) (h : read (Hot.rows n (span c)) z i = code v)
    (y : ι → Bits m) (t : ι → Bits s) (ht : ∀ i j, y i = y j ↔ t i = t j)
    (B : ι → Fin g → Planes (2^w) (2*c)) (f h' : ι → ℂ) :
    distance (body k K p w b q c m hu hg i F)
        (plain K b q c u N x y z B) f h' =
      distance (Dispatch.dispatch k K p w b q c s hg F)
        (fun j => Dispatch.source K b q N (Unpack.table p g he) (x j) (t j) (lift v) (B j)) f h' := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Inputs
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Agreement of the single sampled source with both selected-coordinate encodings. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

def sampleLeft (K b q c N : ℕ) (y : Header (ticks c)) (u : Bool) (x : W k l (2^p) (2^w)) :=
  Ma.input K b q N y (dataLeft (2*c) u x)
def sampleRight (K b q c N : ℕ) (y : Header (ticks c)) (u : Bool) (x : W k l (2^p) (2^w)) :=
  Ma.input K b q N y (dataRight (2*c) u x)

theorem sample_left (K b q c N : ℕ) (y : Header (ticks c)) (u : Bool)
    (x : W k l (2^p) (2^w)) :
    sampleLeft K b q c N y u x =
      sampled (sourceLeft (p:=p) (w:=w) (b^2) (Ma.tail k K p w b q c N) y) u x := by sorry

theorem sample_right (K b q c N : ℕ) (y : Header (ticks c)) (u : Bool)
    (x : W k l (2^p) (2^w)) :
    sampleRight K b q c N y u x =
      sampled (sourceRight (p:=p) (w:=w) (b^2) (Ma.tail l K p w b q c N) y) u x := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Pulse Slot Masked Link Hit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Match the exact flag used when reversing compaction. An inactive letter is never written into an allocated row. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (width code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open OriginalAlphabet.ClockLift (Stripe.merge Stripe.joined)
variable {N P W S : ℕ → ℕ} {A E : ℕ → Bool}

open OriginalAlphabet (dataSize dataWires pairIndex pairIndex_left pairIndex_right letterIndex)
open OriginalAlphabet (letterIndex_val)
open OriginalAlphabet.ClockLift

namespace Link
open PulseRoute (outer inner mask Source body)
open OriginalAlphabet.Unpack (raw plain)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)

open OriginalAlphabet.ActiveKeys (list)
open PulseSparse (Requests key stop key_lt key_inj)
open PulseRoute (Unique packed_mem packed_at length_exact length_zero bank_some bank_none
  position_at within destination_iff flag_iff cells_at mask_congr outer_letters inner_letters)
open RoutingRecord (Word)
variable {m B : ℕ} {q : Requests p m} {a : Word p}

theorem original_request (x : Initial p w K) (i : Fin K) (a : Word p) :
    mask (tagged x) i = key a ↔ x.1 i = true ∧ mask x.2 i = a := by sorry

theorem at_position (x : Initial p w K) (q : Requests p m) (i : Fin K)
    (ho : x.1 i = true) :
    PulseRoute.position (list q) (source x) i = PulseRoute.position (slots q) (tagged x) i := by sorry

theorem target (x : Initial p w K) (hu : Unique q) (i : Fin K) (t : Fin m) (j : Fin B) :
    PulseRoute.index (list q) (source x) i = PulseRoute.destination (list q) (source x) t j ↔
    PulseRoute.index (slots q) (tagged x) i = PulseRoute.destination (slots q) (tagged x) t j := by sorry

theorem hit (x : Initial p w K) (hu : Unique q) (i : Fin K) (B : ℕ) :
    (PulseRoute.back B (list q) (source x) i).1 =
      (PulseRoute.back B (slots q) (tagged x) i).1 := by sorry

theorem spare (x : Initial p w K) (i : Fin K) (q : Requests p m) (B : ℕ)
    (ho : x.1 i = false) : (PulseRoute.back B (list q) (source x) i).1 ≠ true := by sorry

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Original Alphabet Coherent Arrows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! These equalities account for the actual packet and command wires
on both words, including all cross terms of a coherent input. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

open Port (span)
open Fan (bytes)
open BitCircuit (code)
open GridTensorCore (read)

variable {r : ℕ}

open Retained
open GridPrinter.Request (Input)
open Interlock (Packet)
open Interlock.Packet (Times ClockInput)
open PulseAddress.Bank
variable {A C a : ℝ} {dual side : Bool} {x : Input}
variable {θ : Times A C a dual x}

open Fan.Request
open ClockLift.Request (population capacity alphabet)
open Rack (block groupBits localBits)
open Interlock (raw beginAt payload patch atWord)
open Interlock.Packet (Matrices)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
variable {z i : ℕ}

def rawEntry (y : Packet A C a dual (Fan.Request.input z)) (side : Bool)
    (B : Matrices A a z) (u : Bits (raw side z)) :=
  Packet.inlet A C a dual z B (y.rawState (patch (beginAt side z) y.data u))

theorem arrows (Z : Request → ℤ) (i : ℕ) (side : Bool)
    (y : ι → Packet A C a dual (Fan.Request.input z)) (B : ι → Matrices A a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (f t : ι → ℂ) :
    distance (Dynamic.onSide Z A C a dual side z i) (fun j => Dynamic.state (y j) (B j)) f t =
      distance (Dynamic.collected Z A C a dual side z i) (fun j => (y j).into side hL (B j)) f t := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Full
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Before and after a source pulse, rotate the oscillator quadrature and charge each actual change of representation once. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

theorem compare (P Q : Circuit n) (x y x' y' : Space n)
    {a b d : ℝ} (hx : ‖run P x - x'‖ = a) (hy : ‖run P y - y'‖ = b)
    (hp : ‖run Q x' - y'‖ ≤ d) :
    let V := P ++ Q ++ dagger P
    ‖run V x - y‖ ≤ a+d+b ∧ ‖run (dagger V) y - x‖ ≤ a+d+b := by sorry

def sourceMove (k l K p w b q d N : ℕ) (u v : Bool) :=
  mover k l p w (b^2) (Ma.tail k K p w b q d N) d u v

def full (k l K p w q d : ℕ) (hb : 2 ≤ b) (a u v : Bool) : Circuit (area k l K p w q d hb) :=
  let P := sourceMove k l K p w b q d (extra hb d) u v
  P ++ Ma.pulse k l K p w q d hb a ++ dagger P

theorem move_left (K b q N : ℕ) (hc : 0 < c) (y : Header (ticks c)) (u v : Bool)
    (x : W k l (2^p) (2^w)) :
    ‖run (sourceMove k l K p w b q c N u v) (sampleLeft K b q c N y u x)
      - sampleLeft K b q c N y v x‖ = loss (2*c) u v x := by sorry

theorem move_right (K b q N : ℕ) (hc : 0 < c) (y : Header (ticks c)) (u v : Bool)
    (x : W k l (2^p) (2^w)) :
    ‖run (sourceMove l k K p w b q c N u v) (sampleRight K b q c N y u x)
      - sampleRight K b q c N y v x‖ = loss (2*c) u v x := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Pulse Slot Masked Link Header
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The reversible header records exactly the masks and overflow contents. On spare sites the original payload appears unmodified. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (width code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open OriginalAlphabet.ClockLift (Stripe.merge Stripe.joined)
variable {N P W S : ℕ → ℕ} {A E : ℕ → Bool}

open OriginalAlphabet (dataSize dataWires pairIndex pairIndex_left pairIndex_right letterIndex)
open OriginalAlphabet (letterIndex_val)
open OriginalAlphabet.ClockLift

namespace Link
open PulseRoute (outer inner mask Source body)
open OriginalAlphabet.Unpack (raw plain)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)

open OriginalAlphabet.ActiveKeys (list)
open PulseSparse (Requests key stop key_lt key_inj)
open PulseRoute (Unique packed_mem packed_at length_exact length_zero bank_some bank_none
  position_at within destination_iff flag_iff cells_at mask_congr outer_letters inner_letters)
open RoutingRecord (Word)
variable {m B : ℕ} {q : Requests p m} {a : Word p}

open PulseRoute (spill letters_recover)

theorem header_eq {k p w m : ℕ} (x y : Source p w k) (q : Requests p m) (B : ℕ) :
    (PulseRoute.bank B q x).1 = (PulseRoute.bank B q y).1 ↔
      mask x = mask y ∧ spill B q x = spill B q y := by sorry

theorem selected_spill (x : Initial p w K) (hu : Unique q) (B : ℕ)
    (i : Fin K) (ho : x.1 i = true) :
    spill B (list q) (source x) i = spill B (slots q) (tagged x) i := by sorry

theorem spare_spill (x : Initial p w K) (hu : Unique q) (B : ℕ)
    (i : Fin K) (ho : x.1 i = false) :
    spill B (list q) (source x) i = PulseRoute.body (x.2 i) ∧
    spill B (slots q) (tagged x) i = 0 := by sorry

theorem data_inj (x y : CharAt p w) (ha : PulseRoute.outer x = PulseRoute.outer y)
    (hb : PulseRoute.body x = PulseRoute.body y) : x = y := by sorry

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Original Alphabet Coherent Header
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Decode the untouched spectator, seed, selected time word and
oscillator planes from a literal active input to the generated circuit. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

open Port (span)
open Fan (bytes)
open BitCircuit (code)
open GridTensorCore (read)

variable {r : ℕ}

open Retained
open GridPrinter.Request (Input)
open Interlock (Packet)
open Interlock.Packet (Times ClockInput)
open PulseAddress.Bank
variable {A C a : ℝ} {dual side : Bool} {x : Input}
variable {θ : Times A C a dual x}

open Fan.Request
open ClockLift.Request (population capacity alphabet)
open Rack (block groupBits localBits)
open Interlock (raw beginAt payload patch atWord)
open Interlock.Packet (Matrices)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
variable {z i : ℕ}

open Interlock.Packet (DataState)
abbrev Aux (a : ℝ) (z : ℕ) := Bits (Opening.seed a (Fan.Request.input z))

def input (A C a : ℝ) (dual : Bool) (z : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (u : Aux a z) (d : DataState z) : Packet A C a dual (Fan.Request.input z) :=
  (θ,t,u,d)

def frozen (a : ℝ) (side : Bool) (z : ℕ) (u : Aux a z) (d : DataState z) :=
  join (patch (beginAt side z) d (zeros (raw side z))) u

def history (A C a : ℝ) (dual side : Bool) (z : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (u : Aux a z) (d : DataState z) :=
  record A C a dual (Fan.Request.input z) θ t (frozen a side z u d)

theorem sends (side : Bool) (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z) (d : DataState z)
    (B : Matrices A a z) :
    (input A C a dual z θ t u d).erased side B =
      withPort (m:=prefixSize A C a dual z) (n:=Fan.Request.count A C a dual z)
        (history A C a dual side z θ t u d) (Port.snapshot A C a dual (Fan.Request.input z) t θ) B := by sorry

omit [Fintype ι] in
theorem dispatches (side : Bool) (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : ι → Aux a z) (d : ι → DataState z)
    (B : ι → Matrices A a z) (hL : 1 ≤ (Fan.Request.input z).2.2.1) :
    (fun j => (input A C a dual z θ t (u j) (d j)).into side hL (B j)) =
      plain (m:=prefixSize A C a dual z) (n:=Fan.Request.count A C a dual z)
        (limit z) (capacity z) (Request.rounds z) (depth A a z) (alphabet z) (Rack.workspace A a z)
        (fun j => payload side z hL (d j)) (fun j => history A C a dual side z θ t (u j) (d j))
        (Port.snapshot A C a dual (Fan.Request.input z) t θ) B := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Left
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 7.2 on the original left input, including both oscillator changes and their individual defects. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

theorem fullLeft (hk : k ≤ K) (hl : l ≤ K) (hK : 0 < K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L)
    (he : (b:ℝ) ≤ Real.exp (C*L)) (hq' : (q:ℝ) ≤ Real.exp (C*L))
    (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (ht : |t| ≤ 1)
    (u : Bool) (v : W k l (2^p) (2^w))
    (hv : Promise k l hr (chosen (2^w) ⟨p,rfl⟩ dual y)
      q (Deploy.fractionAt (Arithmetic.digits A C L)) t v) :
    let d := Arithmetic.digits A C L
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let v' := (op.groupH k l).U t v
    let V := full k l K p w q d hb y.2.1 u op.momentum
    let E := PulseSlot.header dual y (clockWord (ticks d) t)
    let x := sampleLeft K b q d (extra hb d) E u v
    let z := sampleLeft K b q d (extra hb d) E u v'
    let ε := loss (2*d) u op.momentum v + ‖v‖ * (((2^p:ℕ):ℝ) * Real.exp (-A*L)) +
      loss (2*d) u op.momentum v'
    ‖run V x - z‖ ≤ ε ∧ ‖run (dagger V) z - x‖ ≤ ε := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Pulse Slot Masked Link Project
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Equality of the actual retained registers is exactly equality of the abstract header, the occupancy word and all spare letters. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (width code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open OriginalAlphabet.ClockLift (Stripe.merge Stripe.joined)
variable {N P W S : ℕ → ℕ} {A E : ℕ → Bool}

open OriginalAlphabet (dataSize dataWires pairIndex pairIndex_left pairIndex_right letterIndex)
open OriginalAlphabet (letterIndex_val)
open OriginalAlphabet.ClockLift

namespace Link
open PulseRoute (outer inner mask Source body)
open OriginalAlphabet.Unpack (raw plain)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)

open OriginalAlphabet.ActiveKeys (list)
open PulseSparse (Requests key stop key_lt key_inj)
open PulseRoute (Unique packed_mem packed_at length_exact length_zero bank_some bank_none
  position_at within destination_iff flag_iff cells_at mask_congr outer_letters inner_letters)
open RoutingRecord (Word)
variable {m B : ℕ} {q : Requests p m} {a : Word p}

open PulseRoute (spill)
theorem header_from (x y : Initial p w K) (hu : Unique q) (B : ℕ)
    (h : (PulseRoute.bank B (list q) (source x)).1 =
      (PulseRoute.bank B (list q) (source y)).1) :
    (PulseRoute.bank B (slots q) (tagged x)).1 =
        (PulseRoute.bank B (slots q) (tagged y)).1 ∧
      x.1 = y.1 ∧ keep x.1 x.2 = keep y.1 y.2 := by sorry

theorem header_to (x y : Initial p w K) (hu : Unique q) (B : ℕ)
    (h : (PulseRoute.bank B (slots q) (tagged x)).1 =
        (PulseRoute.bank B (slots q) (tagged y)).1)
    (hh : x.1 = y.1) (hk : keep x.1 x.2 = keep y.1 y.2) :
    (PulseRoute.bank B (list q) (source x)).1 =
      (PulseRoute.bank B (list q) (source y)).1 := by sorry

theorem header_iff (x y : Initial p w K) (hu : Unique q) (B : ℕ) :
    (PulseRoute.bank B (list q) (source x)).1 = (PulseRoute.bank B (list q) (source y)).1 ↔
    (PulseRoute.bank B (slots q) (tag x.1 x.2)).1 =
        (PulseRoute.bank B (slots q) (tag y.1 y.2)).1 ∧
      x.1 = y.1 ∧ keep x.1 x.2 = keep y.1 y.2 := by sorry

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Original Alphabet Coherent Chamber
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Specialization to the physically emitted call on a retained packet
of the five-parameter machine, with its own time and coefficient table. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

open Port (span)
open Fan (bytes)
open BitCircuit (code)
open GridTensorCore (read)

variable {r : ℕ}

open Retained
open GridPrinter.Request (Input)
open Interlock (Packet)
open Interlock.Packet (Times ClockInput)
open PulseAddress.Bank
variable {A C a : ℝ} {dual side : Bool} {x : Input}
variable {θ : Times A C a dual x}

open Fan.Request
open ClockLift.Request (population capacity alphabet)
open Rack (block groupBits localBits)
open Interlock (raw beginAt payload patch atWord)
open Interlock.Packet (Matrices)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
variable {z i : ℕ}

open Device (gates)
open Interlock.Packet (DataState)
variable {θ' : Times A C a dual (Fan.Request.input z)}

def tableCall (A a : ℝ) (side : Bool) (z s : ℕ) :=
  Dispatch.dispatch (population side z) (limit z) (groupBits z) (localBits z) (capacity z)
    (Request.rounds z) (depth A a z) s (slots_pos z) (trigger (gates A a z))

def tableEntry (A a : ℝ) (side : Bool) (z : ℕ)
    (he : slots z = 2^groupBits z) (x : Dynamic.Letters side z)
    (u : Bits s) (v : Header (ticks (depth A a z))) (B : Matrices A a z) :=
  Dispatch.source (limit z) (capacity z) (Request.rounds z) (Rack.workspace A a z)
    (Unpack.table (groupBits z) (slots z) he) x u v B

def header (A C a : ℝ) (dual : Bool) (z i : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z)) :=
  Loss.wave (depth A a z) dual (Series.label A C a dual (Fan.Request.input z) i)
    (Series.duration A C a dual (Fan.Request.input z) θ t i)

theorem table_action (i : ℕ) (side : Bool)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ')
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ')
    (t : ClockInput A C (Fan.Request.input z)) (u : ι → Aux a z) (d : ι → DataState z)
    (B : ι → Matrices A a z) (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (hk : population side z ≤ limit z) (he : slots z = 2^groupBits z)
    (T : ι → Bits s) (ht : ∀ j l, frozen a side z (u j) (d j) =
      frozen a side z (u l) (d l) ↔ T j = T l) (f h : ι → ℂ) :
    distance (Dynamic.onSide coeff A C a dual side z i)
        (fun j => Dynamic.state (input A C a dual z θ' t (u j) (d j)) (B j)) f h =
      distance (tableCall A a side z s)
        (fun j => tableEntry A a side z he (payload side z hL (d j))
          (T j) (header A C a dual z i θ' t) (B j)) f h := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Right
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 7.2 on the original right input, including both oscillator changes and their individual defects. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

theorem fullRight (hk : k ≤ K) (hl : l ≤ K) (hK : 0 < K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L)
    (he : (b:ℝ) ≤ Real.exp (C*L)) (hq' : (q:ℝ) ≤ Real.exp (C*L))
    (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (ht : |t| ≤ 1)
    (u : Bool) (v : W k l (2^p) (2^w))
    (hv : Promise k l hr (chosen (2^w) ⟨p,rfl⟩ dual y)
      q (Deploy.fractionAt (Arithmetic.digits A C L)) t v) :
    let d := Arithmetic.digits A C L
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let v' := (op.groupH k l).U t v
    let V := full l k K p w q d hb y.2.1 u op.momentum
    let E := PulseSlot.header dual y (clockWord (ticks d) t)
    let x := sampleRight K b q d (extra hb d) E u v
    let z := sampleRight K b q d (extra hb d) E u v'
    let ε := loss (2*d) u op.momentum v + ‖v‖ * (((2^p:ℕ):ℝ) * Real.exp (-A*L)) +
      loss (2*d) u op.momentum v'
    ‖run V x - z‖ ≤ ε ∧ ‖run (dagger V) z - x‖ ≤ ε := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! In the widened layout each occupied word occupies a contiguous
physical interval, whether selected on the left or the right. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open PulseRoute (Source)
open PulseSparse (Requests)
open PulseSlot.Variable (Initial Frame)
open PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked.Link (source out packed matchWidth)
open Unpack (raw plain)
open Interlock (Writes Located)
open ClockLift
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan (Planes bytes)
open Port (span)
open ShuffleLift (slot)
open scoped Classical
variable {k l g p w b q c N K m s n r i : ℕ}
variable {side : Bool}
variable {ι : Type} [Fintype ι]

def offset (side : Bool) (r : ℕ) := if side then r else 0

def choose (side : Bool) (a b : Bits r) : Bits (r+r) :=
  if side then join a b else join b a

theorem fits (side : Bool) (r : ℕ) : offset side r + r ≤ r+r := by sorry

theorem side_bits (side : Bool) (a : Bits r) : Writes (offset side r) (choose side a) := by sorry

def line (K p w : ℕ) (side : Bool) (a b : Bits (raw K (p+1) w)) :
    Bits (Masked.total K p w) :=
  join (choose side a b ∘ matchWidth K p w) (zeros (Masked.Link.scratch K))

theorem aligned (side : Bool) (a : Bits (raw K (p+1) w)) :
    Writes (offset side (raw K (p+1) w)) (line K p w side a) := by sorry

theorem room (side : Bool) (K p w : ℕ) :
    offset side (raw K (p+1) w) + raw K (p+1) w ≤ Masked.total K p w := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Other
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Equality of the retained labels is precisely equality of the
unused word and seed. No tests on the other letters are required. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

open Port (span)
open Fan (bytes)
open BitCircuit (code)
open GridTensorCore (read)

variable {r : ℕ}

open Retained
open GridPrinter.Request (Input)
open Interlock (Packet)
open Interlock.Packet (Times ClockInput)
open PulseAddress.Bank
variable {A C a : ℝ} {dual side : Bool} {x : Input}
variable {θ : Times A C a dual x}

open Fan.Request
open ClockLift.Request (population capacity alphabet)
open Rack (block groupBits localBits)
open Interlock (raw beginAt payload patch atWord)
open Interlock.Packet (Matrices)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
variable {z i : ℕ}

open Device (gates)
open Interlock.Packet (DataState)
variable {θ' : Times A C a dual (Fan.Request.input z)}

open Interlock (takeWord interval)

theorem complement {u v : ℕ} (h : v+l ≤ s)
    (hd : ∀ i < s, ¬(u ≤ i ∧ i < u+k) ↔ (v ≤ i ∧ i < v+l))
    (x y : Bits s) :
    patch u x (zeros k) = patch u y (zeros k) ↔ takeWord h x = takeWord h y := by sorry

theorem covers (side : Bool) (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (j : ℕ) (hj : j < Opening.data (Fan.Request.input z)) :
    ¬ (beginAt side z ≤ j ∧ j < beginAt side z + raw side z) ↔
      beginAt (!side) z ≤ j ∧ j < beginAt (!side) z + raw (!side) z := by sorry

theorem frozen_eq (side : Bool) (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (u v : Aux a z) (x y : DataState z) :
    frozen a side z u x = frozen a side z v y ↔
      payload (!side) z hL x = payload (!side) z hL y ∧ u = v := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Compile
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Generating the movable quadrature bank at the width of the actual grouped source. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

variable {S T J P B' Q : ℕ → ℕ} {A₀ : ℕ → Bool}

theorem mover_uniform (hk : Fast S) (hl : Fast T) (hp : Fast P) (hw : Fast R)
    (hg : Fast (fun z => 2^P z)) (hr : Fast (fun z => 2^R z))
    (hb : Fast B') (hn : Fast N') (hd : Fast D) (hu : Fast U) (hv : Fast V)
    (hd₀ : ∀ z, 0 < D z) :
    Uniform parameters _ (fun z =>
      mover (S z) (T z) (P z) (R z) (B' z) (N' z) (D z) (U z) (V z)) := by sorry

theorem source_uniform (hk : Fast S) (hl : Fast T) (hK : Fast J)
    (hp : Fast P) (hw : Fast R) (hg : Fast (fun z => 2^P z)) (hr : Fast (fun z => 2^R z))
    (hB : Fast B') (hb : ∀ z, 2 ≤ B' z) (hq : Fast Q) (hq₁ : ∀ z, 1 ≤ Q z) (hd : Fast D)
    (hu : Fast U) (hv : Fast V) (hd₀ : ∀ z, 0 < D z) :
    Uniform parameters _ (fun z => sourceMove (S z) (T z) (J z) (P z) (R z)
      (B' z) (Q z) (D z) (extra (hb z) (D z)) (U z) (V z)) := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The addressed mask, time and matrix words are the actual registers
at the entrance of the occupied-group router. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open PulseRoute (Source)
open PulseSparse (Requests)
open PulseSlot.Variable (Initial Frame)
open PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked.Link (source out packed matchWidth)
open Unpack (raw plain)
open Interlock (Writes Located)
open ClockLift
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan (Planes bytes)
open Port (span)
open ShuffleLift (slot)
open scoped Classical
variable {k l g p w b q c N K m s n r i : ℕ}
variable {side : Bool}
variable {ι : Type} [Fintype ι]

open FourierSchur.OriginalAlphabet.Coherent (held withPort)
open ClockLift.Cell (head)
open PulseRoutePlace (transport_ket relabel run_relabel)

abbrev start (K p w m : ℕ) := Masked.total K p w+m
abbrev top (K p w m n g c : ℕ) :=
  held (Active.offset (start K p w m) n g (2^w) c) g w c

def prefixAt (K p w : ℕ) (side : Bool) (a : Bits (raw K (p+1) w))
    (y : Bits m) (z : Bits (n*span c)) (B : Fin g → Planes (2^w) (2*c))
    (x : Bits (raw K (p+1) w)) : Space (top K p w m n g c) :=
  withPort (join (line K p w side a x) y) z B

def record (K p w : ℕ) (side : Bool) (a : Bits (raw K (p+1) w))
    (y : Bits m) (z : Bits (n*span c)) (B : Fin g → Planes (2^w) (2*c))
    (x : Bits (raw K (p+1) w)) : Bits (top K p w m n g c) :=
  let h := join (join (line K p w side a x) y) z
  let f := join h (Dispatch.planes B)
  let u := join f (zeros (g*(span c+bytes (2^w) (2*c))))
  join (join u (zeros 1)) (zeros (g*head (2^w) c))

theorem prefix_ket (side : Bool) (a : Bits (raw K (p+1) w))
    (y : Bits m) (z : Bits (n*span c)) (B : Fin g → Planes (2^w) (2*c))
    (x : Bits (raw K (p+1) w)) :
    prefixAt K p w side a y z B x = ket (record K p w side a y z B x) := by sorry

theorem positioned (side : Bool) (a : Bits (raw K (p+1) w))
    (y : Bits m) (z : Bits (n*span c)) (B : Fin g → Planes (2^w) (2*c)) :
    let P := prefixAt K p w side a y z B
    Located (offset side (raw K (p+1) w)) (Equiv.refl (Fin (top K p w m n g c))) P P := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Pairs
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The true packet is indexed by either oriented pair of words. This
permutation is only an analysis device, acting on no additional wires. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

open Port (span)
open Fan (bytes)
open BitCircuit (code)
open GridTensorCore (read)

variable {r : ℕ}

open Retained
open GridPrinter.Request (Input)
open Interlock (Packet)
open Interlock.Packet (Times ClockInput)
open PulseAddress.Bank
variable {A C a : ℝ} {dual side : Bool} {x : Input}
variable {θ : Times A C a dual x}

open Fan.Request
open ClockLift.Request (population capacity alphabet)
open Rack (block groupBits localBits)
open Interlock (raw beginAt payload patch atWord)
open Interlock.Packet (Matrices)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
variable {z i : ℕ}

open Device (gates)
open Interlock.Packet (DataState)
variable {θ' : Times A C a dual (Fan.Request.input z)}

abbrev Pairs (side : Bool) (z : ℕ) :=
  Dynamic.Letters side z × Dynamic.Letters (!side) z

def oriented (side : Bool) (z : ℕ) (hL : 1 ≤ (Fan.Request.input z).2.2.1) :
    DataState z ≃ Pairs side z :=
  let e := pairIndex (Fan.Request.input z).1 (Fan.Request.input z).2.1
    ((pow_add 2 (groupBits z) (localBits z)).symm.trans (congrArg (2^·) (Interlock.bits_fit z hL)))
  match side with
  | false => e
  | true => e.trans (Equiv.prodComm _ _)

theorem oriented_at (side : Bool) (hL : 1 ≤ (Fan.Request.input z).2.2.1) (x : DataState z) :
    oriented side z hL x = (payload side z hL x,payload (!side) z hL x) := by sorry

def pair (side : Bool) (z : ℕ) (hL : 1 ≤ (Fan.Request.input z).2.2.1) (x : Pairs side z) :=
  (oriented side z hL).symm x

theorem pair_at (side : Bool) (hL : 1 ≤ (Fan.Request.input z).2.2.1) (x : Pairs side z) :
    payload side z hL (pair side z hL x) = x.1 ∧
      payload (!side) z hL (pair side z hL x) = x.2 := by sorry

theorem pair_eq (side : Bool) (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (u : Aux a z) (x y : Pairs side z) :
    frozen a side z u (pair side z hL x) = frozen a side z u (pair side z hL y) ↔
      BitCircuit.code x.2 = BitCircuit.code y.2 := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Device
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The complete two-basis pulse and its adjoint are uniformly generated, with unchanged exact tensor call counts. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

variable {S T J P B' Q : ℕ → ℕ} {A₀ : ℕ → Bool}

theorem full_uniform (hk : Fast S) (hl : Fast T) (hK : Fast J)
    (hp : Fast P) (hw : Fast R) (hg : Fast (fun z => 2^P z)) (hr : Fast (fun z => 2^R z))
    (hB : Fast B') (hb : ∀ z, 2 ≤ B' z) (hq : Fast Q) (hq₁ : ∀ z, 1 ≤ Q z) (hd : Fast D)
    (ha : Fast A₀) (hu : Fast U) (hv : Fast V) (hd₀ : ∀ z, 0 < D z) :
    let w := fun z => area (S z) (T z) (J z) (P z) (R z) (Q z) (D z) (hb z)
    let F := fun z => full (S z) (T z) (J z) (P z) (R z) (Q z) (D z) (hb z)
      (A₀ z) (U z) (V z)
    Fast w ∧ Uniform parameters w F ∧ Uniform parameters w (fun z => dagger (F z)) := by sorry

theorem counts (k l K p w q d : ℕ) (hb : 2 ≤ b) (a u v : Bool) :
    let V := full k l K p w q d hb a u v
    let F := Deploy.table hb d
    Trace (ctrl hb d) V (2^p*q) ∧ Trace (dagger (ctrl hb d)) (dagger V) (2^p*q) ∧
    Trace (dagger F) V (2^p*q) ∧ Trace F (dagger V) (2^p*q) ∧
    Trace (Echo.Local.selected F) V (2^p*q) ∧
    Trace (dagger (Echo.Local.selected F)) (dagger V) (2^p*q) := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Compare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Entry with raw occupied words on a zero workspace and the full
retained time prefix. Equality compares complete amplitude sums. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open PulseRoute (Source)
open PulseSparse (Requests)
open PulseSlot.Variable (Initial Frame)
open PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked.Link (source out packed matchWidth)
open Unpack (raw plain)
open Interlock (Writes Located)
open ClockLift
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan (Planes bytes)
open Port (span)
open ShuffleLift (slot)
open scoped Classical
variable {k l g p w b q c N K m s n r i : ℕ}
variable {side : Bool}
variable {ι : Type} [Fintype ι]

open FourierSchur.OriginalAlphabet.Coherent (held withPort)
open ClockLift.Cell (head)
open PulseRoutePlace (transport_ket relabel run_relabel)

open FourierSchur.OriginalAlphabet.Coherent (distance intertwines stage fan sorted transfer)
open PulseSlot (Header)
open Dispatch (spanAt)
open GridTensorCore (read)
open BitCircuit (code)

theorem shell_error (he : g = 2^p) (U : Circuit (s+Unpack.bank k g (p+1) w (b^2) (g*n)))
    (x : ι → Source (p+1) w k) (d : ι → Space s) (f t : ι → ℂ) :
    distance (shell s k g p w (b^2) (g*n) U)
        (fun i => Reassemble.reg k g (p+1) w b n (x i) (d i)) f t =
      distance U (fun i => Window.input (g*n) (b^2) (table p g he) (x i) (d i)) f t := by sorry

def stream (K p w m b q c : ℕ) (hg : 1 ≤ g) (i : Fin n) (F : Circuit (N+1)) :=
  shell (top K p w m n g c) K g p w (b^2) (g*spanAt K g K w b q c N)
    (stage K K (p+1) w b q c (fan (start K p w m) (2^w) c hg i) F)

theorem identity (b q : ℕ) (F : Circuit (N+1)) (he : g = 2^p) (x : ι → Source (p+1) w K)
    (hg : 1 ≤ g) (i : Fin n) (z : Bits (n*span c))
    (v : Header c) (h : read (Hot.rows n (span c)) z i = code v)
    (y : ι → Bits (start K p w m)) (t : ι → Bits s) (ht : ∀ i j, y i = y j ↔ t i = t j)
    (B : ι → Fin g → Planes (2^w) (2*c)) (f h' : ι → ℂ) :
    distance (stream K p w m b q c hg i F)
        (fun j => Reassemble.reg K g (p+1) w b (spanAt K g K w b q c N) (x j)
          (withPort (y j) z (B j))) f h' =
      distance (Dispatch.dispatch K K (p+1) w b q c s hg F)
        (fun j => Dispatch.source K b q N (table p g he) (x j) (t j) (lift v) (B j)) f h' := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Field
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Joint comparison on all grid points and word pairs at once. The
group-count cast disappears before the comparison reaches the pulse table. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

open Port (span)
open Fan (bytes)
open BitCircuit (code)
open GridTensorCore (read)

variable {r : ℕ}

open Retained
open GridPrinter.Request (Input)
open Interlock (Packet)
open Interlock.Packet (Times ClockInput)
open PulseAddress.Bank
variable {A C a : ℝ} {dual side : Bool} {x : Input}
variable {θ : Times A C a dual x}

open Fan.Request
open ClockLift.Request (population capacity alphabet)
open Rack (block groupBits localBits)
open Interlock (raw beginAt payload patch atWord)
open Interlock.Packet (Matrices)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
variable {z i : ℕ}

open Device (gates)
open Interlock.Packet (DataState)
variable {θ' : Times A C a dual (Fan.Request.input z)}

open Interlock.Packet (Grid view)
open PulseSlot (GridAmplitudes)
open Dispatch (Pair)
open PulseCoordinate (Axis)

def tableDist (K b q : ℕ) (F : Circuit (N+1)) (v : Header (ticks c))
    (X Y : GridAmplitudes k l p w (2*c)) :=
  let U := Dispatch.dispatch k K p w b q c (Dispatch.side l p w) (Dispatch.live p) F
  ‖run U (Dispatch.super K b q N v X) - Dispatch.super K b q N v Y‖

abbrev Points (p w c : ℕ) := Axis (2^p) (2^w) → ZMod (2^(2*c))
abbrev Cell (k l p w c : ℕ) := Points p w c × Pair k l p w

def scan (X : GridAmplitudes k l p w (2*c)) (u : Cell k l p w c) := X u.1 u.2

def feed (K b q N : ℕ) (he : g = 2^p) (v : Header (ticks c)) (u : Cell k l p w c) :=
  Dispatch.source K b q N (Unpack.table p g he) u.2.1 (code u.2.2) v
    (Loss.observed (Fin.cast he) u.1)

theorem together (K b q : ℕ) (F : Circuit (N+1)) (hg : 1 ≤ g) (he : g = 2^p)
    (v : Header (ticks c)) (X Y : GridAmplitudes k l p w (2*c)) :
    distance (Dispatch.dispatch k K p w b q c (Dispatch.side l p w) hg F)
        (feed K b q N he v) (scan X) (scan Y) =
      tableDist K b q F v X Y := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Full two-sided generation costs, and exact cancellation of both coordinate passes in the selected basis. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

variable {S T J P B' Q : ℕ → ℕ} {A₀ : ℕ → Bool}

def expense (k K p w b d : ℕ) (a : Bool) :=
  2*(dim (2^p) (2^w) * ((2*d)^2+3*(2*d)+2)) + Ma.budget k K p w b d a

theorem full_cost (k l K p : ℕ) (hr : 2*2^w ≤ b) (hb : 2 ≤ b)
    (hq : 0 < q) (hd : 0 < d) (hd' : b ≤ 2^d) (a u v : Bool) :
    let Z := full k l K p w q d hb a u v
    let P := expense k K p w b d a
    (∃ t ≤ P, Z.length = t+2^p*q*(ctrl hb d).length) ∧
      Z.length ≤ P + 2^p*q*(30*(Deploy.table hb d).length) ∧
      Z.length ≤ P + 2^p*q*(30*(64000000000000*b^5*d^3)) ∧ (dagger Z).length = Z.length := by sorry

theorem full_same (k l K p w q d : ℕ) (hb : 2 ≤ b) (a u : Bool) :
    full k l K p w q d hb a u u = Ma.pulse k l K p w q d hb a := by sorry

theorem loss_self (κ : ℕ) (u : Bool) (x : W k l g r) : loss κ u u x = 0 := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Locate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A fixed physical location for either occupied word.  In particular the
inactive letters and the unused word both remain distinguishable. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open PulseRoute (Source)
open PulseSparse (Requests)
open PulseSlot.Variable (Initial Frame)
open PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked.Link (source out packed matchWidth)
open Unpack (raw plain)
open Interlock (Writes Located)
open ClockLift
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan (Planes bytes)
open Port (span)
open ShuffleLift (slot)
open scoped Classical
variable {k l g p w b q c N K m s n r i : ℕ}
variable {side : Bool}
variable {ι : Type} [Fintype ι]

open FourierSchur.OriginalAlphabet.Coherent (held withPort)
open ClockLift.Cell (head)
open PulseRoutePlace (transport_ket relabel run_relabel)

open FourierSchur.OriginalAlphabet.Coherent (distance intertwines stage fan sorted transfer)
open PulseSlot (Header)
open Dispatch (spanAt)
open GridTensorCore (read)
open BitCircuit (code)

open PulseSlot.Variable (Pair)
open PulseSlot.Variable.Physical.Masked.Link (data_inj mask_source body_source group_eq)
open PulseRoute (mask)
open Interlock (joinMap entered)
open Tape (attach)

theorem source_inj : Function.Injective (source (K:=K) (p:=p) (w:=w)) := by sorry

theorem plain_inj : Function.Injective (fun x : Initial p w K => plain (source x)) := by sorry

theorem line_inj (side : Bool) (x : Bits (raw K (p+1) w)) :
    Function.Injective (fun a => line K p w side a x) := by sorry

def pair (side : Bool) (x a : Initial p w K) : Pair p w K :=
  if side then (a,x) else (x,a)

abbrev space (K g p w b q c N : ℕ) :=
  Unpack.bank K g (p+1) w (b^2) (g*spanAt K g K w b q c N)

def ready (b q N : ℕ) (x : Pair p w K) (y : Bits m) (z : Bits (n*span c))
    (B : Fin g → Planes (2^w) (2*c)) :=
  attach (withPort (join (join (packed x) (zeros (Masked.Link.scratch K))) y) z B)
    (ket (zeros (space K g p w b q c N)))

theorem placed_at (side : Bool) (b q N : ℕ) (x a : Initial p w K) (y : Bits m)
    (z : Bits (n*span c)) (B : Fin g → Planes (2^w) (2*c)) :
    ready b q N (pair side x a) y z B =
      entered (space K g p w b q c N) (prefixAt K p w side (plain (source a)) y z B)
        (plain (source x)) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Joint pulse identity for arbitrary coherent word and oscillator
amplitudes on the retained physical register. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

open Port (span)
open Fan (bytes)
open BitCircuit (code)
open GridTensorCore (read)

variable {r : ℕ}

open Retained
open GridPrinter.Request (Input)
open Interlock (Packet)
open Interlock.Packet (Times ClockInput)
open PulseAddress.Bank
variable {A C a : ℝ} {dual side : Bool} {x : Input}
variable {θ : Times A C a dual x}

open Fan.Request
open ClockLift.Request (population capacity alphabet)
open Rack (block groupBits localBits)
open Interlock (raw beginAt payload patch atWord)
open Interlock.Packet (Matrices)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
variable {z i : ℕ}

open Device (gates)
open Interlock.Packet (DataState)
variable {θ' : Times A C a dual (Fan.Request.input z)}

open Interlock.Packet (Grid view)
open PulseSlot (GridAmplitudes)
open Dispatch (Pair)
open PulseCoordinate (Axis)

abbrev Bundle (A a : ℝ) (side : Bool) (z : ℕ) :=
  Cell (population side z) (population (!side) z) (groupBits z) (localBits z) (depth A a z)

abbrev Amplitudes (A a : ℝ) (side : Bool) (z : ℕ) :=
  GridAmplitudes (population side z) (population (!side) z) (groupBits z) (localBits z)
    (2*depth A a z)

def vector (A C a : ℝ) (dual side : Bool) (z : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (u : Aux a z) (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (d : Bundle A a side z) :=
  Dynamic.state (input A C a dual z θ t u (pair side z hL d.2)) (view he d.1)

def assemble (A C a : ℝ) (dual side : Bool) (z : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (u : Aux a z) (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (X : Amplitudes A a side z) :=
  ∑ d, scan X d • vector A C a dual side z θ t u hL he d

def loss (U : Circuit (Dynamic.tape A C a dual z)) (side : Bool)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (u : Aux a z) (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (X Y : Amplitudes A a side z) :=
  distance U (vector A C a dual side z θ t u hL he) (scan X) (scan Y)

theorem pulse (i : ℕ) (side : Bool)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ')
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ')
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (hk : population side z ≤ limit z) (he : slots z = 2^groupBits z)
    (X Y : Amplitudes A a side z) :
    loss (A:=A) (C:=C) (a:=a) (dual:=dual) (z:=z) (Dynamic.onSide coeff A C a dual side z i)
        side θ' t u hL he X Y =
      tableDist (limit z) (capacity z) (Request.rounds z) (trigger (gates A a z))
        (header A C a dual z i θ' t) X Y := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Key
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The complete gate stream from one binary key containing both basis selectors and the ordinary numerical pulse parameters. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

variable {S T J P B' Q : ℕ → ℕ} {A₀ : ℕ → Bool}

namespace BinaryKey
open Echo.Explicit.Request (groups bound boundS boundU rank dim)
open A2TM

def key (k l K p w b q d : ℕ) (a u v : Bool) :=
  Nat.pair (Standalone.key k l K p w b q d) (Nat.pair a.toNat (Nat.pair u.toNat v.toNat))
def select (z : ℕ) := decide (z.unpair.2.unpair.1 = 1)
def fromBasis (z : ℕ) := decide (z.unpair.2.unpair.2.unpair.1 = 1)
def toBasis (z : ℕ) := decide (z.unpair.2.unpair.2.unpair.2 = 1)
def depth (t : ℕ) := Echo.Explicit.Request.depth t-1+1
def width (z : ℕ) :=
  let t := z.unpair.1
  area (boundS t) (boundU t) (bound t) (Standalone.P t) (Standalone.R t)
    (Echo.Explicit.Request.repeats t) (depth t) (Echo.Explicit.Request.positive t)
def program (z : ℕ) : Circuit (width z) :=
  let t := z.unpair.1
  full (boundS t) (boundU t) (bound t) (Standalone.P t) (Standalone.R t)
    (Echo.Explicit.Request.repeats t) (depth t)
    (Echo.Explicit.Request.positive t) (select z) (fromBasis z) (toBasis z)

theorem selected {X : ℕ → ℕ} (h : Fast X) : Fast (fun z => decide (X z = 1)) := by sorry

theorem depth_fast {X : ℕ → ℕ} (h : Fast X) : Fast (fun z => X z - 1 + 1) := by sorry

theorem depth_pos (z : ℕ) : 0 < depth z := by sorry

theorem printed :
    Fast width ∧ Uniform parameters width program ∧
      Uniform parameters width (fun z => dagger (program z)) := by sorry

theorem identifies (k l K : ℕ) (hr : 2*2^w ≤ b) (hb : 2 ≤ b) (hq : 0 < q) (hd : 0 < d)
    (p : ℕ) (a u v : Bool) :
    let z := key k l K p w b q d a u v
    width z = area k l K p w q d hb ∧
    HEq (program z) (full k l K p w q d hb a u v) ∧
    HEq (dagger (program z)) (dagger (full k l K p w q d hb a u v)) := by sorry

end BinaryKey

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Joint-state comparison for the hardware route, in the very same
physical wire order returned by the occupied change of basis. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open PulseRoute (Source)
open PulseSparse (Requests)
open PulseSlot.Variable (Initial Frame)
open PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked.Link (source out packed matchWidth)
open Unpack (raw plain)
open Interlock (Writes Located)
open ClockLift
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan (Planes bytes)
open Port (span)
open ShuffleLift (slot)
open scoped Classical
variable {k l g p w b q c N K m s n r i : ℕ}
variable {side : Bool}
variable {ι : Type} [Fintype ι]

open FourierSchur.OriginalAlphabet.Coherent (held withPort)
open ClockLift.Cell (head)
open PulseRoutePlace (transport_ket relabel run_relabel)

open FourierSchur.OriginalAlphabet.Coherent (distance intertwines stage fan sorted transfer)
open PulseSlot (Header)
open Dispatch (spanAt)
open GridTensorCore (read)
open BitCircuit (code)

open PulseSlot.Variable (Pair)
open PulseSlot.Variable.Physical.Masked.Link (data_inj mask_source body_source group_eq)
open PulseRoute (mask)
open Interlock (joinMap entered)
open Tape (attach)

def route (side : Bool) (K p w m b q c : ℕ) (hg : 1 ≤ g) (i : Fin n) (F : Circuit (N+1)) :=
  relabel (joinMap (offset side (raw K (p+1) w))
    (Unpack.lower_bound K g (p+1) w (b^2) (g*spanAt K g K w b q c N))
    (Equiv.refl (Fin (top K p w m n g c)))) (stream K p w m b q c hg i F)

theorem physical (side : Bool) (b q : ℕ) (F : Circuit (N+1)) (he : g = 2^p)
    (x a : ι → Initial p w K) (hg : 1 ≤ g) (i : Fin n) (y : Bits m)
    (z : Bits (n*span c)) (v : Header c) (h : read (Hot.rows n (span c)) z i = code v)
    (B : ι → Fin g → Planes (2^w) (2*c)) (f h' : ι → ℂ) :
    distance (route side K p w m b q c hg i F)
        (fun j => ready b q N (pair side (x j) (a j)) y z (B j)) f h' =
      distance (Dispatch.dispatch K K (p+1) w b q c (raw K (p+1) w) hg F)
        (fun j => Dispatch.source K b q N (table p g he) (source (x j))
          (plain (source (a j))) (lift v) (B j)) f h' := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Edit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The literal overwrite of one original-alphabet word has precisely
the indicated action on the oriented pair, even when a word is empty. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

open Port (span)
open Fan (bytes)
open BitCircuit (code)
open GridTensorCore (read)

variable {r : ℕ}

open Retained
open GridPrinter.Request (Input)
open Interlock (Packet)
open Interlock.Packet (Times ClockInput)
open PulseAddress.Bank
variable {A C a : ℝ} {dual side : Bool} {x : Input}
variable {θ : Times A C a dual x}

open Fan.Request
open ClockLift.Request (population capacity alphabet)
open Rack (block groupBits localBits)
open Interlock (raw beginAt payload patch atWord)
open Interlock.Packet (Matrices)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
variable {z i : ℕ}

open Device (gates)
open Interlock.Packet (DataState)
variable {θ' : Times A C a dual (Fan.Request.input z)}

open Interlock.Packet (Grid view)
open PulseSlot (GridAmplitudes)
open Dispatch (Pair)
open PulseCoordinate (Axis)

open FourierSchur.OriginalAlphabet.Dynamic (Letters)

theorem overwrite {j : ℕ} (x : Bits n) (u v : Bits m) :
    patch j (patch j x u) v = patch j x v := by sorry

theorem replacement (side : Bool) (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (x : DataState z) (b : Letters side z) :
    payload side z hL (patch (beginAt side z) x (Unpack.plain b)) = b ∧
    payload (!side) z hL (patch (beginAt side z) x (Unpack.plain b)) = payload (!side) z hL x := by sorry

theorem modify (side : Bool) (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (x : Pairs side z) (b : Letters side z) :
    patch (beginAt side z) (pair side z hL x) (Unpack.plain b) = pair side z hL (b,x.2) := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end
