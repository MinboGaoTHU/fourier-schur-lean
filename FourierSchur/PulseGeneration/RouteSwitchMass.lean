import FourierSchur.AlphabetCircuits.InterlockApplication

-- Digital Pulse Edge TM Route Switch Mass
section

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
    ‖wordState F x‖ = ‖x‖ := by
  obtain ⟨f,hf,he⟩ := h
  let a := fun t : Points g r κ × PairWords k l g r => (x t.1).val t.2
  have h₀ : wordState F x = ∑ j, a j • ket (f j) := by
    rw [Fintype.sum_prod_type]
    simp only [wordState,he,a]
  rw [h₀,ShuffleLift.norm_basis _ hf]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact (PiLp.norm_sq_eq_of_L2 _ (x z).val).symm

theorem difference (F : PairWords k l g r → Points g r κ → Space m) (h : Records F)
    (x y : Digital (2^κ) k l g r) :
    ‖wordState F x - wordState F y‖ = ‖x-y‖ := by
  rw [← mass F h (x-y)]
  simp only [wordState,PiLp.sub_apply,Submodule.coe_sub,sub_smul,Finset.sum_sub_distrib]

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Pulse Slot Masked Link Fast
section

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
    Uniform parameters (fun z => N z+2) (fun z => rotate (N z)) := by
  have he := fadd hn (fast_const 2)
  have hi := fadd hn (fast_const 1)
  have hu := Binary.cnot_uniform (i:=fun z => bit (N z)) (j:=fun z => flag (N z))
    he hn hi (fun _ => apart _)
  have hv := Binary.cnot_uniform (i:=fun z => flag (N z)) (j:=fun z => bit (N z))
    he hi hn (fun _ => (apart _).symm)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hu hv) hu

theorem flip_fast (hn : ∀ z, 0 < N z) (hN : Fast N) (hp : Fast P) (hw : Fast W) :
    Uniform parameters (fun z => (N z+N z)*(P z+W z+2))
      (fun z => flip (N z) (P z) (W z)) := by
  have h : ∀ z, 0 < N z + N z := fun z => Nat.add_pos_left (hn z) _
  apply OriginalAlphabet.PulseAddress.Bank.uniform
    (D:=fun i _ => rotate (P i+W i)) h (fadd hN hN) (fadd (fadd hp hw) (fast_const 2))
  · exact SmallUniform.uniform_reindex (rotate_fast (fadd hp hw)) TMPair.unpair.fst
  intro i _
  exact Nat.zero_lt_succ 2

theorem unflip_fast (hn : ∀ z, 0 < N z) (hN : Fast N) (hp : Fast P) (hw : Fast W) :
    Uniform parameters (fun z => (N z+N z)*(P z+W z+2))
      (fun z => dagger (flip (N z) (P z) (W z))) :=
  TMAdjoint.uniform_dagger (flip_fast hn hN hp hw)

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Original Alphabet Coherent Frame
section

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
    run E X = I J ∧ run E (run C X) = I (run B J) := by
  intro X E C B I J
  let W := place (flat (held s g w c) (g*spanAt k g K w b q c N)) V
  let T := Cell.execute coeff s g K (2^widthN (k+g)) (2^(w+1)) (2^w) b q c V F
  let y := GroupRows.line b hk (command v z) a x
  let L := tailState N b q (cap_letters w) (by positivity) y
  have ht := Dispatch.through (enough k g K w b q c N) T W a x d L
    (GroupRows.prepared b q N hk _ _ ha x)
  have hf := Dispatch.emitted u (cut k g K w b q c N) V B (data v (arrays z)) L J d h
    (Cell.joined N b q (cap_letters w) (by positivity) y (Dispatch.obeys b hk v z a x))
  let equ := Window.embed (held s g w c) (enough k g K w b q c N) a x
  exact ⟨ht.1.trans (congrArg equ hf.1),ht.2.trans (congrArg equ hf.2)⟩

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Error
section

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
    ‖run (dagger C) (sampled F v x) - sampled F u x‖ = loss κ u v x := by
  have hh : ‖run C (sampled F u x) - sampled F v x‖ = loss κ u v x := by
    unfold sampled loss
    rw [word_action hκ _ _ _ _ _ h,difference _ hF,PulseGrid.changeDefect,PulseGrid.coordDiff]
    have he := PulseGrid.direct_eq (gridDFTList (2^κ) (States k l g r) (axesOrder g r))
      u v (fun d => encodeBasis (2^κ) k l g r d x)
    rw [he]
    rfl
  exact ⟨hh,(PulseGrid.adjoint_error C _ _).trans hh⟩

theorem grid_inj : Function.Injective (field (g:=g) (r:=r) (κ:=κ)) := by
  intro x y h
  unfold field at h
  rw [← plane,← plane] at h
  apply PulseCompact.grid_inj g r κ
  funext i
  exact by simpa [Function.comp_apply] using congrFun h (layout g r κ i)

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Pulse Slot Masked Link Head
section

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
    (head K p w a r).length = K*cost p a+(K+K)*3 := by
  erw [head,List.length_append,price,place_length,flip_price]

theorem lifted_fast {V : ∀ z, Circuit (N z)} (hn : Fast N) (hs : Fast S)
    (hv : Uniform parameters N V) :
    Uniform parameters (fun z => N z + S z) (fun z => place (flat (N z) (S z)) (V z)) :=
  OriginalAlphabet.Rewire.uniform hv (fun z => flat (N z) (S z)) id (SmallUniform.binary_k V)
    _ (fadd hn hs) (fun _ => rfl) (fun _ j => j) (fast_id (α:=ℕ × ℕ)).snd (fun _ _ => rfl)

theorem head_uniform (hn : ∀ z, 0 < N z) (hN : Fast N) (hp : Fast P) (hw : Fast W)
    (ha : Fast A) (hr : Fast R) :
    Uniform parameters (fun z => total (N z) (P z) (W z))
      (fun z => head (N z) (P z) (W z) (A z) (R z)) := by
  have hf := lifted_fast (fmul (fadd hN hN) (fadd (fadd hp hw) (fast_const 2)))
    (fmul (fadd hN hN) (fast_const 1)) (flip_fast hn hN hp hw)
  exact TMAdjoint.uniform_append (Masked.generated hn hN hp hw ha hr) hf

theorem tail_uniform (hn : ∀ z, 0 < N z) (hN : Fast N) (hp : Fast P) (hw : Fast W)
    (ha : Fast A) (hr : Fast R) :
    Uniform parameters (fun z => total (N z) (P z) (W z))
      (fun z => dagger (head (N z) (P z) (W z) (A z) (R z))) :=
  TMAdjoint.uniform_dagger (head_uniform hn hN hp hw ha hr)

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Original Alphabet Coherent Exchange
section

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
        if u = v then ⟪V,W⟫_ℂ else 0 else 0 := by
  let E := Window.embed (held s g w c) (enough k g K w b q c N) a
  let L := fun f : Bits s => prefixMap f (cut k g K w b q c N) g
  change ⟪E x (L u V),E y (L v W)⟫_ℂ = _
  unfold E L
  rw [Dispatch.embed_product,Dispatch.prepend]

def distance (U : Circuit n) (d : ι → Space n) (f h : ι → ℂ) :=
  ‖run U (∑ j, f j • d j) - ∑ j, h j • d j‖

theorem expose (U E : Circuit n) (d : ι → Space n) (f h : ι → ℂ)
    (T : ι → Space m → Space n) (x y : ι → Space m)
    (hd : ∀ i, run E (d i) = T i (y i) ∧ run E (run U (d i)) = T i (x i)) :
    distance U d f h = ‖(∑ i, f i • T i (x i)) - ∑ i, h i • T i (y i)‖ := by
  unfold distance
  rw [← LinearIsometryEquiv.norm_map (run E) (_-_),map_sub]
  simp only [map_sum,map_smul,fun i => (hd i).1,fun i => (hd i).2]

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
      distance (stage k K p w b q c W F) (sorted K b q c N a x e) f h' := by
  let B := batch coeff g K (2^widthN (k+g)) (2^(w+1)) (2^w) b q c F
  let J := fun i => rows hk b q N a (x i) (v i) (z i)
  let T := fun i X => flag K b q c N a (x i) (u i) X
  let S := fun i X => flag K b q c N a (x i) (t i) X
  unfold sorted
  rw [expose _ (observe k K p w b q c N V) _ _ _ T (fun i => run B (J i)) J
    (fun i => actual hk b q V F a ha (x i) (u i) (v i) (z i) (d i) (h i)),
    expose _ (observe k K p w b q c N W) _ _ _ S (fun i => run B (J i)) J
    (fun i => actual hk b q W F a ha (x i) (t i) (v i) (z i) (e i) (he i))]
  refine Dispatch.norm_exchange T S _ _ _ _ ?_
  intro i j X Y
  change ⟪flag K b q c N a (x i) (u i) X,flag K b q c N a (x j) (u j) Y⟫_ℂ =
    ⟪flag K b q c N a (x i) (t i) X,flag K b q c N a (x j) (t j) Y⟫_ℂ
  rw [flags,flags]
  simp only [ht]

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Point
section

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
    (h : pointBits m n x z = pointBits m n y t) : z = t ∧ x = y := by
  have hh := (read_join (read_join (read_join h).1).1).1
  obtain ⟨ha,hb⟩ := (GridFlagAux.pack_eq _ _ _ _ _).mp hh
  exact ⟨grid_inj ha,hb⟩

theorem registered (m n : ℕ) (f : PairWords k l g r → Bits (m+n*span c))
    (hf : Function.Injective f) : Records (table (c:=c) m n f) := by
  refine ⟨fun j => pointBits m n (f j.2) j.1,?_,?_⟩
  · intro x y h
    obtain ⟨ha,hb⟩ := point_inj m n h
    exact Prod.ext ha (hf hb)
  · intro i z
    unfold table Active.input ClockLift.inlet ClockLift.start Fan.start pointBits
    rw [slot_ket,clean_ket,clean_ket,clean_ket]
    rfl

theorem registered_error (m n : ℕ) (hc : 0 < c) (u v : Bool)
    (f : PairWords k l g r → Bits (m+n*span c)) (hf : Function.Injective f)
    (x : W k l g r) :
    let Y := table (c:=c) m n f
    let U := installed m n g r c u v
    ‖run U (sampled Y u x) - sampled Y v x‖ = loss (2*c) u v x ∧
    ‖run (dagger U) (sampled Y v x) - sampled Y u x‖ = loss (2*c) u v x :=
  defect (by omega) u v _ (registered m n f hf) _ (fun i z => active m n u v z (ket (f i))) x

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Pulse Slot Masked Link Action
section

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
        (transport (matchWidth K p w).symm (ket (out x))) := by
  erw [loaded_ket,ready,← NandCompiler.clean_ket,run_place,flat,extend_clean,
    transport_ket,Equiv.symm_symm,flip_run]
  rfl

theorem entrance (c : Frame p w K k) (f : Frame p w K l) (v : States k l (2^p) (2^w)) :
    run (place (flat (data K p w) (scratch K)) (flip K p w))
      (loaded K p w (registerPair c f v)) = entered c f v := by
  rw [registerPair,entered,after,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,map_smul,map_smul,placed]

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Original Alphabet Coherent Prefix
section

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
    carried y z v b = carried y' z v b' ↔ y = y' ∧ b = b' := by
  constructor
  · intro h
    have ht := Dispatch.read_join (Dispatch.read_join (Dispatch.read_join h).1).1
    exact ⟨(Dispatch.read_join ht.1).1,Dispatch.planes_equal ht.2⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem carries (y : Bits m) (z : Bits (n*span c)) (v : Header c)
    (b : Fin g → Planes r (2*c)) :
    retainedData v (arrays b) (Fan.held z (bundle (arrays b)) (ket y)) = ket (carried y z v b) := by
  unfold retainedData Fan.held
  rw [ShuffleLift.slot_ket,ShuffleLift.slot_ket,ShuffleLift.slot_ket,clean_ket]
  rfl

def withPort (y : Bits m) (z : Bits (n*span c)) (b : Fin g → Planes r (2*c)) :=
  Active.input m n g r c b (slot (flat m (n*span c)) z (ket y))

def fan (m r c : ℕ) (hg : 1 ≤ g) (i : Fin n) :=
  board (m:=m) c (bytes r (2*c)) hg i []

theorem receipt (hg : 1 ≤ g) (i : Fin n) (y : Bits m) (z : Bits (n*span c))
    (v : Header c) (h : read (Hot.rows n (span c)) z i = code v)
    (b : Fin g → Planes r (2*c)) :
    run (fan m r c hg i) (withPort y z b) =
      slot (flat (Active.offset m n g r c) (g*head r c))
        (data (lift v) (arrays b)) (ket (carried y z v b)) := by
  have ht := display hg i [] z (arrays b) v h (slot (flat m (n*span c)) z (ket y)) (ket y) rfl
  rw [sent,carries] at ht
  exact ht

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Source
section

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

theorem letters_inj (B n : ℕ) : Function.Injective (letters (k:=k) (p:=p) (w:=w) B n) := by
  intro x y h
  apply Ma.plain_inj
  funext i
  have he := congrFun h (Fin.castLE (lower_bound k (2^p) p w B n) i)
  simpa [letters,i.isLt] using he

theorem exterior_eq (B n : ℕ) (x : Source p w k) (y : Space m) :
    Ma.exterior k p w B n x y = slot (flat m _) (letters B n x) y := by
  rw [Ma.exterior,ReachPad_ket,Select.attach_ket]
  rfl

def sent (m g r c : ℕ) (u v : Bool) :=
  lift (g*head r c) (owned (m+1*face c) g r c u v)

theorem start_run (u v : Bool) (x : Bits m) (y : Header (ticks c)) (z : Points g r (2*c)) :
    run (sent m g r c u v) (Dispatch.start x y (samples z)) =
      ∑ t : Points g r (2*c), run (standard g r (2*c) u v) (ket (gridCode z)) (gridCode t)
        • Dispatch.start x y (samples t) := by
  have h (t : Points g r (2*c)) :
      Dispatch.start x y (samples t) =
        Model.clean _ (g*head r c) (point t (ket (join x (headers y)))) := by
    rw [point,slot_ket]
    rfl
  rw [h,sent,lift_run,carried]
  simp only [map_sum,map_smul,h]

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Pulse Slot Masked Link Basis
section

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
      entered c f (routeBasis k l (chosen (2^w) ⟨p,rfl⟩ dual y) v) := by
  let T := run (place (flat (data K p w) (scratch K)) (flip K p w))
  erw [head,run_append]
  exact (congrArg T (Masked.action dual y c f v)).trans (entrance c f _)

theorem reverse (dual : Bool) (y : PulseChoice) (c : Frame p w K k) (f : Frame p w K l)
    (v : States k l (2^p) (2^w)) :
    run (dagger (head K p w y.2.1 y.1))
      (entered c f (routeBasis k l (chosen (2^w) ⟨p,rfl⟩ dual y) v)) =
      loaded K p w (registerPair c f v) := by
  erw [← forward dual y c f v,run_dagger,LinearIsometryEquiv.symm_apply_apply]

theorem exact_count (y : PulseChoice) (K p w : ℕ) :
    let V := head K p w y.2.1 y.1
    V.length + (dagger V).length = 2*K*(cost p y.2.1+6) := by
  intro V
  rw [dagger_cost,show V.length = _ from head_price _ _ _ _ _]
  ring

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Original Alphabet Coherent Transfer
section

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
        (fun j => Dispatch.source K b q N a (x j) (t j) (lift v) (B j)) f h' := by
  have he (j l : ι) : carried (y j) z v (B j) = carried (y l) z v (B l) ↔
      Dispatch.label (t j) (lift v) (B j) = Dispatch.label (t l) (lift v) (B l) := by
    rw [carried_eq,Dispatch.label_eq,ht]
    simp
  exact compare hk b q F a ha x (fun _ => lift v) B
    (fan m (2^w) c hg i) (fun j => withPort (y j) z (B j))
    (fun j => carried (y j) z v (B j)) (fun j => receipt hg i (y j) z v h (B j))
    (Dispatch.prepare s (2^w) c hg) (fun j => Dispatch.start (t j) (lift v) (B j))
    (fun j => Dispatch.label (t j) (lift v) (B j))
    (fun j => Dispatch.send (t j) (lift v) (B j) hg) he f h'

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Original Alphabet Coherent Record
section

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
    Function.Injective (record A C a dual x θ t) := by
  intro b b' h
  exact (Dispatch.read_join (Dispatch.read_join (Dispatch.read_join
    (Dispatch.read_join h).1).1).2).1

theorem join_kets (u : Bits k) (w w₁ : Bits l) (v : Bits m) (b : Bits n) :
    slot (flat (k+(n+l)+l) m) v
        (slot (flat (k+(n+l)) l) w₁ (Select.prepared u w (ket b))) =
      ket (join (join (join u (join b w)) w₁) v) := by
  rw [Select.prepared_ket,ShuffleLift.slot_ket,ShuffleLift.slot_ket]
  rfl

theorem record_ket (θ : Times A C a dual x) (t : ClockInput A C x)
    (b : Bits (Opening.width a x)) :
    Interlock.recorded A C a dual x θ t (ket b) = ket (record A C a dual x θ t b) := by
  exact join_kets t (Select.words (Tape.depth A a x) θ)
    (Select.words (Tape.depth A a x) (Select.take A C a dual x t θ))
    (Commands.staticBits A C a dual x) b

theorem witnessed (hr : Commands.Records A C a dual x θ)
    (hs : Select.Controls A C a dual x θ) (t : ClockInput A C x)
    (i : Fin (Tape.index A C a dual x)) :
    let v := Select.take A C a dual x t θ i
    let c := Tape.depth A a x
    let z := Port.snapshot A C a dual x t θ
    |v| ≤ 1 ∧ ∃ u : Header c,
      read (Hot.rows (Tape.index A C a dual x) (span c)) z i = code u ∧
      lift u = Loss.wave c dual (Series.pick A C a dual x i) v := by
  obtain ⟨h,o,j₀,rfl⟩ := All.decode (A:=A) (C:=C) (R:=Tape.outer A a) (a:=a)
    (dual:=dual) (x:=Tape.request x) i
  refine ⟨(hs t h o j₀).1,Fan.command A C a dual x θ t h o j₀,Port.header_at hr t h o j₀,?_⟩
  rw [long_clock hs t h o j₀,PulseAddress.trace_choice dual _ j₀.isLt,Series.pick_eq]
  rfl

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Record
section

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
    Records (sourceLeft (k:=k) (l:=l) (p:=p) (w:=w) B n y) := by
  refine ⟨sourceBits B n y,?_,?_⟩
  · intro a b h
    obtain ⟨hx,hy⟩ := (GridFlagAux.pack_eq _ _ _ _ _).mp h
    have hv := (read_join hy).1
    unfold label at hv
    obtain ⟨hs,hz⟩ := read_join hv
    exact Prod.ext (grid_inj hz)
      (Prod.ext (letters_inj B n hx) (Encoding.inj (read_join hs).1))
  · intro i z
    unfold sourceLeft sourceBits
    rw [exterior_eq,Dispatch.start,clean_ket,slot_ket]

theorem right_record (B n : ℕ) (y : Header (ticks c)) :
    Records (sourceRight (k:=k) (l:=l) (p:=p) (w:=w) B n y) := by
  obtain ⟨f,hf,he⟩ := left_record (k:=l) (l:=k) (p:=p) (w:=w) B n y
  refine ⟨fun x => f (x.1,x.2.swap),?_,fun i z => he _ _⟩
  intro x z h
  have hz := hf h
  obtain ⟨ha,hb⟩ := Prod.mk.inj hz
  exact Prod.ext ha (congrArg Prod.swap hb)

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Pulse Slot Masked Link Select
section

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
    mask (tagged x) i = if x.1 i then key (mask x.2 i) else stop p := by
  unfold mask tagged tag
  split <;> simp only [lit,blank,outer_letters]

theorem selected (x : Initial p w K) (a : Word p) :
    (PulseRoute.packed (group true a) (source x)).1 =
      (PulseRoute.packed (key a) (tagged x)).1 := by
  ext i
  rw [packed_mem,packed_mem,requested,tag_mask]
  cases h : x.1 i
  · exact iff_of_false (by simp) (key_lt a).ne'
  simp [key_inj.eq_iff]

theorem same_site {S T : Finset (Fin K)} (h : S = T)
    (i : Fin S.card) (j : Fin T.card) (he : i.val = j.val) :
    (S.orderIsoOfFin rfl i).val = (T.orderIsoOfFin rfl j).val := by
  subst T
  rw [Fin.ext he]

theorem same_letter (x : Initial p w K) (a : Word p)
    (i : Fin (PulseRoute.packed (group true a) (source x)).1.card)
    (j : Fin (PulseRoute.packed (key a) (tagged x)).1.card) (he : i.val = j.val) :
    (PulseRoute.packed (group true a) (source x)).2.2 i =
      (PulseRoute.packed (key a) (tagged x)).2.2 j := by
  let u := ((PulseRoute.packed (group true a) (source x)).1.orderIsoOfFin rfl i)
  have hs := ((requested x u.val a).mp ((packed_mem _ _ _).mp u.property)).1
  have h₁ := packed_at (group true a) (source x) i
  have h₂ := packed_at (key a) (tagged x) j
  rw [← same_site (selected x a) i j he] at h₂
  have h : PulseRoute.inner (source x u.val) = PulseRoute.inner (tagged x u.val) := by
    simp only [source,item,tagged,tag,hs,if_true,lit,inner_letters]
    simp only [PulseRoute.inner,Equiv.symm_apply_apply]
  unfold u at h
  rw [h₁,h₂,inner_letters,inner_letters] at h
  exact h

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Original Alphabet Coherent Shell
section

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
    distance V y f t = distance U d f t := by
  have he : y = fun i => e (d i) := funext (fun i => (hy i).symm)
  rw [distance,distance,he]
  simp only [← map_smul,← map_sum,h,← map_sub,LinearIsometry.norm_map]

theorem shell_error (a : g = 2^p) (U : Circuit (s+bank k g p w (b^2) (g*n)))
    (x : ι → Source p w k) (d : ι → Space s) (f t : ι → ℂ) :
    distance (shell s k g p w (b^2) (g*n) U)
        (fun i => reg k g p w b n (x i) (d i)) f t =
      distance U (fun i => Window.input (g*n) (b^2) (table p g a) (x i) (d i)) f t :=
  intertwines U (shell s k g p w (b^2) (g*n) U)
    (Unpack.change s k g p w (b^2) (g*n)).toLinearIsometry (Unpack.same_run U)
    _ _ (fun i => Unpack.on_state a (x i) (d i) (b^2) (g*n)) f t

theorem enlarge (U : Circuit n) (h : n ≤ m) (d : ι → Space n) (y : ι → Space m)
    (hy : ∀ i, Dynamic.Extends h (d i) (y i)) (f t : ι → ℂ) :
    distance (extendCircuit h U) y f t = distance U d f t :=
  intertwines U (extendCircuit h U) (ReachPad h) (extend_action h U) d y hy f t

theorem placed {a : ℕ} {e : Equiv.Perm (Fin s)}
    (P Q : ι → Bits (Unpack.raw k p w) → Space s) (h : ∀ i, Located a e (P i) (Q i))
    (U : Circuit (s+bank k g p w (b^2) (g*n))) (x : ι → Source p w k)
    (f t : ι → ℂ) :
    let L := joinMap a (lower_bound k g p w (b^2) (g*n)) e
    distance (relabel L U)
        (fun i => entered (bank k g p w (b^2) (g*n)) (P i) (plain (x i))) f t =
      distance U (fun i => reg k g p w b n (x i) (Q i (zeros _))) f t := by
  intro L
  refine intertwines U (relabel L U) (PulseRoutePlace.transport L).toLinearIsometry
    ?_ _ _ ?_ f t
  · intro y
    exact run_relabel L U y
  intro i
  unfold L
  rw [joinMap_eq (h i).1]
  exact (h i).out (lower_bound k g p w (b^2) (g*n)) (plain (x i))

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Apply
section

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
    Maps (sourceLeft (p:=p) (w:=w) B n y i) u v (mover k l p w B n c u v) := by
  intro z
  unfold sourceLeft mover lift
  rw [exterior_eq,slot_run,start_run]
  simp only [map_sum,map_smul,exterior_eq]

theorem maps_right (B n : ℕ) (u v : Bool) (y : Header (ticks c))
    (i : PairWords k l (2^p) (2^w)) :
    Maps (sourceRight (p:=p) (w:=w) B n y i) u v (mover l k p w B n c u v) :=
  maps_left B n u v y i.swap

theorem price (k l p w B n c : ℕ) (u v : Bool) :
    (mover k l p w B n c u v).length ≤ dim (2^p) (2^w) * ((2*c)^2+3*(2*c)+2) := by
  simp only [mover,lift,sent,owned,beside,place_length]
  exact cost _ _ _ _ _

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Pulse Slot Masked Link Rows
section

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
      PulseRoute.length (slots q) (tagged x) t := by
  cases h : q t with
  | none =>
    have h₁ : list q t = none := by rw [list,h]; rfl
    have h₂ : slots q t = none := by rw [slots,h]; rfl
    rw [length_zero _ _ _ h₁,length_zero _ _ _ h₂]
  | some a =>
    have h₁ : list q t = some (group true a) := by rw [list,h]; rfl
    have h₂ : slots q t = some (key a) := by rw [slots,h]; rfl
    apply Fin.ext
    rw [length_exact _ (OriginalAlphabet.ActiveKeys.unique hu) _ _ _ h₁,
      length_exact _ (slots_unique hu) _ _ _ h₂,selected]

theorem row_at (x : Initial p w K) (hu : Unique q) (t : Fin m) (j : Fin B) :
    ((PulseRoute.bank B (list q) (source x)).2 t).2 j =
      ((PulseRoute.bank B (slots q) (tagged x)).2 t).2 j := by
  cases h : q t with
  | none =>
    have h₁ : list q t = none := by rw [list,h]; rfl
    have h₂ : slots q t = none := by rw [slots,h]; rfl
    rw [bank_none _ _ _ h₁,bank_none _ _ _ h₂]
  | some a =>
    have h₁ : list q t = some (group true a) := by rw [list,h]; rfl
    have h₂ : slots q t = some (key a) := by rw [slots,h]; rfl
    apply Fin.ext
    rw [bank_some _ (OriginalAlphabet.ActiveKeys.unique hu) _ _ _ h₁,
      bank_some _ (slots_unique hu) _ _ _ h₂]
    have hs := congrArg Finset.card (selected x a)
    split_ifs with ha hb
    · exact congrArg Fin.val (same_letter x a _ _ rfl)
    · omega
    · omega
    · rfl

theorem rows_eq (x : Initial p w K) (hu : Unique q) (B : ℕ) :
    (PulseRoute.bank B (list q) (source x)).2 =
      (PulseRoute.bank B (slots q) (tag x.1 x.2)).2 :=
  funext fun t => Prod.ext (row_length x hu t) (funext (row_at x hu t))

theorem actual_cell (c : Frame p w K k) (hu : Unique q) (B : ℕ)
    (v : Source p w k) (t : Fin m) :
    ((PulseRoute.bank B (list q) (source (c.fill v))).2 t).2 =
      ((PulseRoute.bank B q v).2 t).2 := by
  rw [rows_eq _ hu]
  exact c.cell q hu v t B

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Original Alphabet Coherent Dense
section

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

theorem table_unique (he : g = 2^p) : PulseRoute.Unique (Unpack.table p g he) := by
  subst g
  exact all_unique p

theorem dense (hk : k ≤ K) (b q : ℕ) (hu : u = 2^(w+1)) (F : Circuit (N+1))
    (he : g = 2^p) (x : ι → Source p w k)
    (hg : 1 ≤ g) (i : Fin n) (z : Bits (n*span c))
    (v : Header c) (h : read (Hot.rows n (span c)) z i = code v)
    (y : ι → Bits m) (t : ι → Bits s) (ht : ∀ i j, y i = y j ↔ t i = t j)
    (B : ι → Fin g → Planes (2^w) (2*c)) (f h' : ι → ℂ) :
    distance (body k K p w b q c m hu hg i F)
        (plain K b q c u N x y z B) f h' =
      distance (Dispatch.dispatch k K p w b q c s hg F)
        (fun j => Dispatch.source K b q N (Unpack.table p g he) (x j) (t j) (lift v) (B j)) f h' := by
  subst u
  let V := fan m (2^w) c hg i
  let U := stage k K p w b q c V F
  exact (shell_error (n:=spanAt k g K w b q c N) (b:=b) he U x
    (fun j => withPort (y j) z (B j)) f h').trans
    (transfer hk b q F _ (table_unique he) x hg i z v h y t ht B f h')

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Inputs
section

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
      sampled (sourceLeft (p:=p) (w:=w) (b^2) (Ma.tail k K p w b q c N) y) u x := by
  rfl

theorem sample_right (K b q c N : ℕ) (y : Header (ticks c)) (u : Bool)
    (x : W k l (2^p) (2^w)) :
    sampleRight K b q c N y u x =
      sampled (sourceRight (p:=p) (w:=w) (b^2) (Ma.tail l K p w b q c N) y) u x := by
  unfold sampleRight Ma.input sampled wordState Ma.paired
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type_right]
  rfl

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Pulse Slot Masked Link Hit
section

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
    mask (tagged x) i = key a ↔ x.1 i = true ∧ mask x.2 i = a := by
  rw [tag_mask]
  cases x.1 i
  · exact iff_of_false (key_lt a).ne' (by simp)
  simp [key_inj.eq_iff]

theorem at_position (x : Initial p w K) (q : Requests p m) (i : Fin K)
    (ho : x.1 i = true) :
    PulseRoute.position (list q) (source x) i = PulseRoute.position (slots q) (tagged x) i := by
  let a := mask x.2 i
  obtain ⟨j,hj,hv⟩ := within (list q) (source x) i (group true a)
    ((requested _ _ _).mpr ⟨ho,rfl⟩)
  let h := congrArg Finset.card (selected x a)
  let u := Fin.cast h j
  have he := same_site (selected x a) j u rfl
  rw [hj] at he
  apply Fin.ext
  rw [hv,he,position_at]
  rfl

theorem target (x : Initial p w K) (hu : Unique q) (i : Fin K) (t : Fin m) (j : Fin B) :
    PulseRoute.index (list q) (source x) i = PulseRoute.destination (list q) (source x) t j ↔
    PulseRoute.index (slots q) (tagged x) i = PulseRoute.destination (slots q) (tagged x) t j := by
  rw [destination_iff,destination_iff,row_length x hu]
  cases h : q t with
  | none => simp [list,slots,h]
  | some a =>
    simp only [list,slots,h,Option.map_some,Option.some.injEq]
    rw [show group true a = mask (source x) i ↔ _ from eq_comm.trans (requested x i a),
      show key a = mask (tagged x) i ↔ _ from eq_comm.trans (original_request x i a)]
    constructor
    · rintro ⟨he,hl,hp⟩
      exact ⟨he,hl,(congrArg Fin.val (at_position x q i he.1).symm).trans hp⟩
    · rintro ⟨he,hl,hp⟩
      exact ⟨he,hl,(congrArg Fin.val (at_position x q i he.1)).trans hp⟩

theorem hit (x : Initial p w K) (hu : Unique q) (i : Fin K) (B : ℕ) :
    (PulseRoute.back B (list q) (source x) i).1 =
      (PulseRoute.back B (slots q) (tagged x) i).1 := by
  apply Bool.eq_iff_iff.mpr
  rw [flag_iff,flag_iff]
  apply exists_congr
  intro j
  obtain ⟨⟨s,t⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [cells_at,cells_at,eq_comm,target x hu i s t,eq_comm]

theorem spare (x : Initial p w K) (i : Fin K) (q : Requests p m) (B : ℕ)
    (ho : x.1 i = false) : (PulseRoute.back B (list q) (source x) i).1 ≠ true := by
  intro h
  obtain ⟨j,hj⟩ := (flag_iff _ _ _ _).mp h
  obtain ⟨⟨s,t⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [cells_at] at hj
  have hv := ((destination_iff _ _ _ _ _).mp hj.symm).1
  rw [list] at hv
  obtain ⟨a,_,he⟩ := Option.map_eq_some_iff.mp hv
  exact Bool.false_ne_true (ho.symm.trans ((requested _ _ _).mp he.symm).1)

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Original Alphabet Coherent Arrows
section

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
      distance (Dynamic.collected Z A C a dual side z i) (fun j => (y j).into side hL (B j)) f t := by
  let P := fun j => (y j).write side (B j)
  let Q := fun j => rawEntry (y j) side (B j)
  let X := fun j => payload side z hL (y j).data
  let V := Dynamic.collected Z A C a dual side z i
  let U := Dynamic.item Z A C a dual side z i
  have h := placed (a:=atWord A C side z) (e:=Interlock.order A C a dual z)
    (k:=population side z) (g:=slots z) (p:=groupBits z) (w:=localBits z)
    (b:=capacity z) (n:=block A a side z) P Q
    (fun j => (y j).placed side hL (B j)) V X f t
  let L := fun j => Interlock.entered (Interlock.bank A a side z) (P j) (Unpack.plain (X j))
  have hs (j : ι) : Dynamic.Extends (Dynamic.fits A C a dual side z)
      (L j) (Dynamic.state (y j) (B j)) := by
    have he : L j = (y j).initial side (B j) := (y j).uncut side (B j) hL
    rw [he]
    exact Dynamic.same (y j) side (B j)
  exact (enlarge U (Dynamic.fits A C a dual side z) L
    (fun j => Dynamic.state (y j) (B j)) hs f t).trans h

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Full
section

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
    ‖run V x - y‖ ≤ a+d+b ∧ ‖run (dagger V) y - x‖ ≤ a+d+b := by
  intro V
  have hh : ‖run V x - y‖ ≤ a+d+b := by
    rw [← LinearIsometryEquiv.norm_map (run P) (_-_),map_sub]
    unfold V
    rw [run_append,run_append,run_dagger,LinearIsometryEquiv.apply_symm_apply]
    refine (norm_sub_le_norm_sub_add_norm_sub _ y' _).trans (add_le_add ?_ ?_)
    · refine (norm_sub_le_norm_sub_add_norm_sub _ (run Q x') _).trans (add_le_add ?_ hp)
      rw [← map_sub,LinearIsometryEquiv.norm_map,hx]
    · rw [norm_sub_rev,hy]
  exact ⟨hh,(PulseGrid.adjoint_error V x y).trans_le hh⟩

def sourceMove (k l K p w b q d N : ℕ) (u v : Bool) :=
  mover k l p w (b^2) (Ma.tail k K p w b q d N) d u v

def full (k l K p w q d : ℕ) (hb : 2 ≤ b) (a u v : Bool) : Circuit (area k l K p w q d hb) :=
  let P := sourceMove k l K p w b q d (extra hb d) u v
  P ++ Ma.pulse k l K p w q d hb a ++ dagger P

theorem move_left (K b q N : ℕ) (hc : 0 < c) (y : Header (ticks c)) (u v : Bool)
    (x : W k l (2^p) (2^w)) :
    ‖run (sourceMove k l K p w b q c N u v) (sampleLeft K b q c N y u x)
      - sampleLeft K b q c N y v x‖ = loss (2*c) u v x := by
  rw [sample_left,sample_left]
  exact (defect (by omega) u v _ (left_record _ _ y) _ (maps_left _ _ u v y) x).1

theorem move_right (K b q N : ℕ) (hc : 0 < c) (y : Header (ticks c)) (u v : Bool)
    (x : W k l (2^p) (2^w)) :
    ‖run (sourceMove l k K p w b q c N u v) (sampleRight K b q c N y u x)
      - sampleRight K b q c N y v x‖ = loss (2*c) u v x := by
  rw [sample_right,sample_right]
  exact (defect (by omega) u v _ (right_record _ _ y) _ (maps_right _ _ u v y) x).1

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Pulse Slot Masked Link Header
section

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
      mask x = mask y ∧ spill B q x = spill B q y := by
  constructor
  · intro h
    have he := congrArg Prod.snd h
    constructor <;> funext i
    · have ht := congrArg Prod.fst (congrFun he i)
      exact ht
    have ht := congrArg Prod.snd (congrArg Prod.snd (congrFun he i))
    exact ht
  rintro ⟨hm,hs⟩
  refine Prod.ext rfl ?_
  funext i
  exact Prod.ext (congrFun hm i)
    (Prod.ext (congrFun (mask_congr B q hm).1 i) (congrFun hs i))

theorem selected_spill (x : Initial p w K) (hu : Unique q) (B : ℕ)
    (i : Fin K) (ho : x.1 i = true) :
    spill B (list q) (source x) i = spill B (slots q) (tagged x) i := by
  rw [spill,spill,hit x hu,body_source]
  simp only [tagged,tag,ho,if_true,lit,PulseRoute.body_eq]
  rfl

theorem spare_spill (x : Initial p w K) (hu : Unique q) (B : ℕ)
    (i : Fin K) (ho : x.1 i = false) :
    spill B (list q) (source x) i = PulseRoute.body (x.2 i) ∧
    spill B (slots q) (tagged x) i = 0 := by
  rw [spill,spill,← hit x hu,if_neg (spare x i q B ho),if_neg (spare x i q B ho),body_source]
  simp only [tagged,tag,ho,Bool.false_eq_true,if_false,blank,PulseRoute.body_eq]
  exact ⟨trivial,rfl⟩

theorem data_inj (x y : CharAt p w) (ha : PulseRoute.outer x = PulseRoute.outer y)
    (hb : PulseRoute.body x = PulseRoute.body y) : x = y := by
  have ht : PulseRoute.inner x = PulseRoute.inner y :=
    (finCongr (pow_succ' 2 w).symm).injective hb
  exact (letters_recover x).symm.trans (by rw [ha,ht,letters_recover])

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Original Alphabet Coherent Header
section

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
        (history A C a dual side z θ t u d) (Port.snapshot A C a dual (Fan.Request.input z) t θ) B := by
  have h := record_ket θ t (frozen a side z u d)
  unfold history withPort
  erw [← h]
  rfl

omit [Fintype ι] in
theorem dispatches (side : Bool) (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : ι → Aux a z) (d : ι → DataState z)
    (B : ι → Matrices A a z) (hL : 1 ≤ (Fan.Request.input z).2.2.1) :
    (fun j => (input A C a dual z θ t (u j) (d j)).into side hL (B j)) =
      plain (m:=prefixSize A C a dual z) (n:=Fan.Request.count A C a dual z)
        (limit z) (capacity z) (Request.rounds z) (depth A a z) (alphabet z) (Rack.workspace A a z)
        (fun j => payload side z hL (d j)) (fun j => history A C a dual side z θ t (u j) (d j))
        (Port.snapshot A C a dual (Fan.Request.input z) t θ) B := by
  funext j
  unfold Packet.into
  rw [sends]
  rfl

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Left
section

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
    ‖run V x - z‖ ≤ ε ∧ ‖run (dagger V) z - x‖ ≤ ε := by
  intro d op v' V E x z ε
  have hi := (Ma.pulseLeft hk hl hK hr hb hq hA hc hL hu he hq' dual y hy ht v hv).1
  have hd : 0 < d := (Arithmetic.bits_control hA hc hL).1
  have hs := move_left K b q (extra hb d) hd E u op.momentum v
  have ha := move_left K b q (extra hb d) hd E u op.momentum v'
  have hh := compare _ (Ma.pulse k l K p w q d hb y.2.1) _ _ _ _ hs ha hi
  unfold V full
  with_reducible exact hh

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Pulse Slot Masked Link Project
section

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
      x.1 = y.1 ∧ keep x.1 x.2 = keep y.1 y.2 := by
  obtain ⟨hm,hs⟩ := (header_eq _ _ _ _).mp h
  have he (i : Fin K) : x.1 i = y.1 i ∧ mask x.2 i = mask y.2 i := by
    have hi := congrFun hm i
    rw [mask_source,mask_source,group_eq] at hi
    exact hi
  refine ⟨(header_eq _ _ _ _).mpr ⟨?_,?_⟩,funext (fun i => (he i).1),?_⟩
  · funext i
    rw [tag_mask,tag_mask,(he i).1,(he i).2]
  · funext i
    cases ho : x.1 i
    · rw [(spare_spill x hu B i ho).2,(spare_spill y hu B i ((he i).1.symm.trans ho)).2]
    rw [← selected_spill x hu B i ho,← selected_spill y hu B i ((he i).1.symm.trans ho),hs]
  · funext i
    cases ho : x.1 i
    · have hi := congrFun hs i
      rw [(spare_spill x hu B i ho).1,(spare_spill y hu B i ((he i).1.symm.trans ho)).1] at hi
      simpa only [keep,← (he i).1,ho,Bool.false_eq_true,if_false] using data_inj _ _ (he i).2 hi
    simp only [keep,← (he i).1,ho,if_true]

theorem header_to (x y : Initial p w K) (hu : Unique q) (B : ℕ)
    (h : (PulseRoute.bank B (slots q) (tagged x)).1 =
        (PulseRoute.bank B (slots q) (tagged y)).1)
    (hh : x.1 = y.1) (hk : keep x.1 x.2 = keep y.1 y.2) :
    (PulseRoute.bank B (list q) (source x)).1 =
      (PulseRoute.bank B (list q) (source y)).1 := by
  obtain ⟨hm,hs⟩ := (header_eq _ _ _ _).mp h
  have hi (i : Fin K) (ho : x.1 i = false) : x.2 i = y.2 i := by
    have he := congrFun hk i
    simpa only [keep,← hh,ho,Bool.false_eq_true,if_false] using he
  apply (header_eq _ _ _ _).mpr
  constructor
  · funext i
    rw [mask_source,mask_source,hh]
    cases ho : x.1 i
    · rw [mask,mask,hi i ho]
    have he := congrFun hm i
    rw [tag_mask,tag_mask,← hh,if_pos ho,if_pos ho] at he
    rw [key_inj he]
  · funext i
    cases ho : x.1 i
    · rw [(spare_spill x hu B i ho).1,(spare_spill y hu B i (hh ▸ ho)).1,hi i ho]
    rw [selected_spill x hu B i ho,selected_spill y hu B i (hh ▸ ho),hs]

theorem header_iff (x y : Initial p w K) (hu : Unique q) (B : ℕ) :
    (PulseRoute.bank B (list q) (source x)).1 = (PulseRoute.bank B (list q) (source y)).1 ↔
    (PulseRoute.bank B (slots q) (tag x.1 x.2)).1 =
        (PulseRoute.bank B (slots q) (tag y.1 y.2)).1 ∧
      x.1 = y.1 ∧ keep x.1 x.2 = keep y.1 y.2 :=
  ⟨header_from x y hu B,fun ⟨h,hh,hk⟩ => header_to x y hu B h hh hk⟩

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Original Alphabet Coherent Chamber
section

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
          (T j) (header A C a dual z i θ' t) (B j)) f h := by
  let j := Series.atTime A C a dual (Fan.Request.input z) i
  obtain ⟨_,v,hv,hw⟩ := witnessed hr hs t j
  let Y := fun k => history A C a dual side z θ' t (u k) (d k)
  have hY (k l) : Y k = Y l ↔ T k = T l :=
    (record_injective θ' t).eq_iff.trans (ht k l)
  have h₁ := arrows coeff i side (fun j => input A C a dual z θ' t (u j) (d j)) B hL f h
  rw [dispatches] at h₁
  have h₂ := dense (m:=prefixSize A C a dual z) (n:=Fan.Request.count A C a dual z)
    (c:=depth A a z) hk (capacity z) (Request.rounds z) (Rack.letters z)
    (trigger (gates A a z)) he (fun j => payload side z hL (d j)) (slots_pos z)
    j (Port.snapshot A C a dual (Fan.Request.input z) t θ') v hv Y T hY B f h
  erw [hw] at h₂
  exact h₁.trans h₂

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Right
section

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
    ‖run V x - z‖ ≤ ε ∧ ‖run (dagger V) z - x‖ ≤ ε := by
  intro d op v' V E x z ε
  have hi := (Ma.pulseRight hk hl hK hr hb hq hA hc hL hu he hq' dual y hy ht v hv).1
  have hd : 0 < d := (Arithmetic.bits_control hA hc hL).1
  have hs := move_right K b q (extra hb d) hd E u op.momentum v
  have ha := move_right K b q (extra hb d) hd E u op.momentum v'
  have hh := compare _ (Ma.pulse l k K p w q d hb y.2.1) _ _ _ _ hs ha hi
  unfold V full
  with_reducible exact hh

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Pair
section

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

theorem fits (side : Bool) (r : ℕ) : offset side r + r ≤ r+r := by
  cases side <;> simp [offset]

theorem side_bits (side : Bool) (a : Bits r) : Writes (offset side r) (choose side a) := by
  cases side
  · exact (Writes.refl r).append (by omega) a
  exact (Writes.refl r).prepend a

def line (K p w : ℕ) (side : Bool) (a b : Bits (raw K (p+1) w)) :
    Bits (Masked.total K p w) :=
  join (choose side a b ∘ matchWidth K p w) (zeros (Masked.Link.scratch K))

theorem aligned (side : Bool) (a : Bits (raw K (p+1) w)) :
    Writes (offset side (raw K (p+1) w)) (line K p w side a) := by
  have ho : offset side (raw K (p+1) w) + raw K (p+1) w ≤ Masked.Link.data K p w := by
    rw [show Masked.Link.data K p w = raw K (p+1) w + raw K (p+1) w by
      unfold Masked.Link.data raw; ring]
    exact fits _ _
  have hh : Writes (offset side (raw K (p+1) w))
      (fun b => choose side a b ∘ matchWidth K p w) := by
    exact ⟨fun x i j h => (side_bits side a).1 x (matchWidth K p w i) j h,
      fun x y i h => (side_bits side a).2 x y (matchWidth K p w i) h⟩
  exact hh.append ho (zeros (Masked.Link.scratch K))

theorem room (side : Bool) (K p w : ℕ) :
    offset side (raw K (p+1) w) + raw K (p+1) w ≤ Masked.total K p w := by
  have h : Masked.total K p w = raw K (p+1) w+raw K (p+1) w+Masked.Link.scratch K := by
    unfold Masked.total Masked.Link.scratch raw
    ring
  rw [h]
  exact (fits side _).trans (Nat.le_add_right _ _)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Other
section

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
    patch u x (zeros k) = patch u y (zeros k) ↔ takeWord h x = takeWord h y := by
  constructor
  · intro hx
    funext i
    let j : Fin s := ⟨v+i.val,by omega⟩
    have hj := (hd j.val j.isLt).mpr (by dsimp only [j]; omega)
    have he := congrFun hx j
    rw [patch,patch,dif_neg hj,dif_neg hj] at he
    exact he
  intro hxy
  funext i
  by_cases hi : u ≤ i.val ∧ i.val < u+k
  · rw [patch,patch,dif_pos hi,dif_pos hi]
  rw [patch,patch,dif_neg hi,dif_neg hi]
  have hv := (hd _ i.isLt).mp hi
  have he := congrFun hxy (⟨i.val-v,by omega⟩ : Fin l)
  unfold takeWord at he
  simpa only [Nat.add_sub_of_le hv.1,Fin.eta] using he

theorem covers (side : Bool) (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (j : ℕ) (hj : j < Opening.data (Fan.Request.input z)) :
    ¬ (beginAt side z ≤ j ∧ j < beginAt side z + raw side z) ↔
      beginAt (!side) z ≤ j ∧ j < beginAt (!side) z + raw (!side) z := by
  rw [Opening.data,dataSize,Nat.add_mul] at hj
  unfold beginAt raw Interlock.fromSide Unpack.raw population
  rw [Interlock.bits_fit z hL]
  cases side <;> simp <;> omega

theorem frozen_eq (side : Bool) (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (u v : Aux a z) (x y : DataState z) :
    frozen a side z u x = frozen a side z v y ↔
      payload (!side) z hL x = payload (!side) z hL y ∧ u = v := by
  have he := complement (u:=beginAt side z) (k:=raw side z) (interval (!side) z hL)
    (covers side hL) x y
  let E := Unpack.axis (population (!side) z) (groupBits z) (localBits z)
  constructor
  · intro hf
    obtain ⟨hx,hu⟩ := Dispatch.read_join hf
    exact ⟨congrArg E (he.mp hx),hu⟩
  rintro ⟨hd,rfl⟩
  exact congrArg (fun b => join b u) (he.mpr (E.injective hd))

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Compile
section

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
      mover (S z) (T z) (P z) (R z) (B' z) (N' z) (D z) (U z) (V z)) := by
  have hm := fadd (side_fast hl hp hw) (fmul (fast_const 1) (span_long hd))
  obtain ⟨hf,he,_⟩ := printed hg hr hd hu hv
    (fun z => by positivity) (fun z => by positivity) hd₀
  have ht := RowMove.beside_uniform hm hf he
  have ht' := fmul hg (Cell.head_fast hr hd)
  have hs := lift_width (fadd hm hf) ht' ht
  have hc := fadd (GroupFlat.room_fast hk hg hp hw hb) hn
  exact lift_width (fadd (fadd hm hf) ht') hc hs

theorem source_uniform (hk : Fast S) (hl : Fast T) (hK : Fast J)
    (hp : Fast P) (hw : Fast R) (hg : Fast (fun z => 2^P z)) (hr : Fast (fun z => 2^R z))
    (hB : Fast B') (hb : ∀ z, 2 ≤ B' z) (hq : Fast Q) (hq₁ : ∀ z, 1 ≤ Q z) (hd : Fast D)
    (hu : Fast U) (hv : Fast V) (hd₀ : ∀ z, 0 < D z) :
    Uniform parameters _ (fun z => sourceMove (S z) (T z) (J z) (P z) (R z)
      (B' z) (Q z) (D z) (extra (hb z) (D z)) (U z) (V z)) := by
  obtain ⟨hj,hf,_⟩ := Deploy.raw_uniform hb hB hd
  have h₁ : Fast (fun z => Nat.clog 2 (2^widthN (S z+2^P z))) := by
    simp only [Nat.clog_pow _ _ (by decide : 1 < 2)]
    exact RankScan.width_fast (fadd hk hg)
  have h₂ : Fast (fun z => Nat.clog 2 (2^(R z+1))) := by
    simp only [Nat.clog_pow _ _ (by decide : 1 < 2)]
    exact fadd hw (fast_const 1)
  have hn := Cell.width_fast coeff_fast hK h₁ h₂ hr hB hd (fadd hj hj) hq hq₁
    (Echo.Local.uniform_trigger hf)
  have hB₂ : Fast (fun z => B' z^2) := by simp only [sq]; exact fmul hB hB
  exact mover_uniform hk hl hp hw hg hr hB₂ (fmul hg hn) hd hu hv hd₀

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Prefix
section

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
    prefixAt K p w side a y z B x = ket (record K p w side a y z B x) := by
  unfold prefixAt withPort Active.input ClockLift.inlet ClockLift.start Fan.start
  rw [ShuffleLift.slot_ket,ShuffleLift.slot_ket,clean_ket,clean_ket,clean_ket]
  rfl

theorem positioned (side : Bool) (a : Bits (raw K (p+1) w))
    (y : Bits m) (z : Bits (n*span c)) (B : Fin g → Planes (2^w) (2*c)) :
    let P := prefixAt K p w side a y z B
    Located (offset side (raw K (p+1) w)) (Equiv.refl (Fin (top K p w m n g c))) P P := by
  intro P
  have h₀ := room side K p w
  have h₁ := h₀.trans (Nat.le_add_right _ m)
  have h₂ := h₁.trans (Nat.le_add_right _ (n*span c))
  have h₃ := h₂.trans (Nat.le_add_right _ (g*bytes (2^w) (2*c)))
  have h₄ := h₃.trans (Nat.le_add_right _ (g*(span c+bytes (2^w) (2*c))))
  have h₅ := h₄.trans (Nat.le_add_right _ 1)
  have h₆ := h₅.trans (Nat.le_add_right _ (g*head (2^w) c))
  have ha := ((aligned side a).append h₀ y).append h₁ z
  have hb := (ha.append h₂ (Dispatch.planes B)).append h₃
    (zeros (g*(span c+bytes (2^w) (2*c))))
  have hc := (hb.append h₄ (zeros 1)).append h₅ (zeros (g*head (2^w) c))
  refine ⟨h₆,?_,record K p w side a y z B,hc,prefix_ket side a y z B⟩
  intro x
  unfold P
  rw [prefix_ket,transport_ket]
  rfl

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Pairs
section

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
    oriented side z hL x = (payload side z hL x,payload (!side) z hL x) := by
  rw [Interlock.payload_eq,Interlock.payload_eq]
  cases side <;> rfl

def pair (side : Bool) (z : ℕ) (hL : 1 ≤ (Fan.Request.input z).2.2.1) (x : Pairs side z) :=
  (oriented side z hL).symm x

theorem pair_at (side : Bool) (hL : 1 ≤ (Fan.Request.input z).2.2.1) (x : Pairs side z) :
    payload side z hL (pair side z hL x) = x.1 ∧
      payload (!side) z hL (pair side z hL x) = x.2 := by
  have h := (oriented side z hL).apply_symm_apply x
  rw [oriented_at] at h
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem pair_eq (side : Bool) (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (u : Aux a z) (x y : Pairs side z) :
    frozen a side z u (pair side z hL x) = frozen a side z u (pair side z hL y) ↔
      BitCircuit.code x.2 = BitCircuit.code y.2 := by
  rw [frozen_eq side hL,(pair_at side hL x).2,(pair_at side hL y).2,and_iff_left rfl]
  exact BitCircuit.Encoding.inj.eq_iff.symm

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Device
section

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
    Fast w ∧ Uniform parameters w F ∧ Uniform parameters w (fun z => dagger (F z)) := by
  have h₀ := source_uniform hk hl hK hp hw hg hr hB hb hq hq₁ hd hu hv hd₀
  obtain ⟨hs,hf,_⟩ := Ma.uniform hk hl hK hp hw hg hr hB hb hq hq₁ hd ha
  have h := TMAdjoint.uniform_append (TMAdjoint.uniform_append h₀ hf) (TMAdjoint.uniform_dagger h₀)
  exact ⟨hs,h,TMAdjoint.uniform_dagger h⟩

theorem counts (k l K p w q d : ℕ) (hb : 2 ≤ b) (a u v : Bool) :
    let V := full k l K p w q d hb a u v
    let F := Deploy.table hb d
    Trace (ctrl hb d) V (2^p*q) ∧ Trace (dagger (ctrl hb d)) (dagger V) (2^p*q) ∧
    Trace (dagger F) V (2^p*q) ∧ Trace F (dagger V) (2^p*q) ∧
    Trace (Echo.Local.selected F) V (2^p*q) ∧
    Trace (dagger (Echo.Local.selected F)) (dagger V) (2^p*q) := by
  intro V F
  have h : Trace (ctrl hb d) V (2^p*q) :=
    Guard.both_sides _ (Ma.counted k l K p w q d hb a).1
  have hl := Scanned.local_marks F
  have t₁ := Scanned.substitute hl.1 h
  have t₂ := Scanned.substitute hl.2 h
  rw [Nat.mul_one] at t₁ t₂
  have t₃ := Guard.inverted t₁
  rw [TMAdjoint.involutive] at t₃
  exact ⟨h,Guard.inverted h,t₁,t₃,t₂,Guard.inverted t₂⟩

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Compare
section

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
      distance U (fun i => Window.input (g*n) (b^2) (table p g he) (x i) (d i)) f t :=
  intertwines U (shell s k g p w (b^2) (g*n) U)
    (change s k g p w (b^2) (g*n)).toLinearIsometry (same_run U)
    _ _ (fun i => on_state he (x i) (d i) (b^2) (g*n)) f t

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
        (fun j => Dispatch.source K b q N (table p g he) (x j) (t j) (lift v) (B j)) f h' := by
  let U := stage K K (p+1) w b q c (fan (start K p w m) (2^w) c hg i) F
  exact (shell_error (n:=spanAt K g K w b q c N) (b:=b) he U x
    (fun j => withPort (y j) z (B j)) f h').trans
    (transfer (Nat.le_refl K) b q F _ (all_unique he) x hg i z v h y t ht B f h')

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Field
section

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
      tableDist K b q F v X Y := by
  subst g
  rw [distance,Fintype.sum_prod_type,Fintype.sum_prod_type]
  rfl

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Price
section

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
      Z.length ≤ P + 2^p*q*(30*(64000000000000*b^5*d^3)) ∧ (dagger Z).length = Z.length := by
  intro Z P
  have hp := Ma.price k l K p hr hb hq hd a
  have hm := price k l p w (b^2) (Ma.tail k K p w b q d (extra hb d)) d u v
  have hz : Z.length ≤ P + 2^p*q*(ctrl hb d).length := by
    unfold Z full sourceMove P expense
    rw [List.length_append,List.length_append,dagger_cost]
    omega
  have hc := hz.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Echo.Local.trigger_bound (Deploy.table hb d)).2) _)
  have hv := (Nat.le_add_right _ _).trans (Deploy.Bill.bill hb hd hd')
  exact ⟨Guard.unmarked (counts _ _ _ _ _ _ _ _ _ _ _).1 hz,hc,
    hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv)) _),
    dagger_cost Z⟩

theorem full_same (k l K p w q d : ℕ) (hb : 2 ≤ b) (a u : Bool) :
    full k l K p w q d hb a u u = Ma.pulse k l K p w q d hb a := by
  have h : sourceMove k l K p w b q d (extra hb d) u u = [] := by
    simp [sourceMove,mover,lift,sent,owned,beside,change,place]
  simp [full,h,dagger]

theorem loss_self (κ : ℕ) (u : Bool) (x : W k l g r) : loss κ u u x = 0 := by
  simp [loss,PulseGrid.changeDefect,PulseGrid.coordDiff,PulseGrid.direct]

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Locate
section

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

theorem source_inj : Function.Injective (source (K:=K) (p:=p) (w:=w)) := by
  intro x y h
  have e (i : Fin K) := (group_eq (x.1 i) (y.1 i) (mask x.2 i) (mask y.2 i)).mp
    ((mask_source x i).symm.trans (by rw [h,mask_source]))
  refine Prod.ext (funext (fun i => (e i).1)) (funext fun i => data_inj _ _ (e i).2 ?_)
  rw [← body_source x i,← body_source y i,h]

theorem plain_inj : Function.Injective (fun x : Initial p w K => plain (source x)) :=
  Dispatch.Ma.plain_inj.comp source_inj

theorem line_inj (side : Bool) (x : Bits (raw K (p+1) w)) :
    Function.Injective (fun a => line K p w side a x) := by
  intro a b h
  have t := (Dispatch.read_join h).1
  have e : choose side a x = choose side b x := by
    funext j
    obtain ⟨i,rfl⟩ := (matchWidth K p w).surjective j
    exact congrFun t i
  cases side
  · exact (Dispatch.read_join e).2
  exact (Dispatch.read_join e).1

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
        (plain (source x)) := by
  cases side <;> rfl

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Word
section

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
        (header A C a dual z i θ' t) X Y := by
  let T := fun j : Bundle A a side z => code j.2.2
  have h := table_action (ι:=Bundle A a side z) i side hr hs t (fun _ => u)
    (fun j => pair side z hL j.2) (fun j => view he j.1) hL hk he T
    (fun j l => pair_eq side hL u j.2 l.2) (scan X) (scan Y)
  have hw (j : Bundle A a side z) : payload side z hL (pair side z hL j.2) = j.2.1 :=
    (pair_at side hL j.2).1
  simp only [hw] at h
  exact h.trans (together (limit z) (capacity z) (Request.rounds z) (trigger (gates A a z))
    (slots_pos z) he (header A C a dual z i θ' t) X Y)

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Key
section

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

theorem selected {X : ℕ → ℕ} (h : Fast X) : Fast (fun z => decide (X z = 1)) :=
  EffectiveLibraryBinary.nat_eq.comp (h.pair (fast_const 1))

theorem depth_fast {X : ℕ → ℕ} (h : Fast X) : Fast (fun z => X z - 1 + 1) :=
  fadd (nat_sub.comp (h.pair (fast_const 1))) (fast_const 1)

theorem depth_pos (z : ℕ) : 0 < depth z := Nat.succ_pos _

theorem printed :
    Fast width ∧ Uniform parameters width program ∧
      Uniform parameters width (fun z => dagger (program z)) := by
  obtain ⟨hg,hK,hk,hl,hr,hb,hq,hd⟩ := Echo.Explicit.Request.fast
  have ht := TMPair.unpair.fst
  have hp := Printer.clog.comp (hg.comp ht)
  have hw := Printer.clog.comp (hr.comp ht)
  have h₁ := TMPair.unpair.comp TMPair.unpair.snd
  have h₂ := TMPair.unpair.comp h₁.snd
  have ha : Fast select := selected h₁.fst
  have hu : Fast fromBasis := selected h₂.fst
  have hv : Fast toBasis := selected h₂.snd
  have hD : Fast depth := depth_fast hd
  have hh := full_uniform (P:=fun z => Standalone.P z.unpair.1) (R:=fun z => Standalone.R z.unpair.1)
    (hk.comp ht) (hl.comp ht) (hK.comp ht)
    (Printer.clog.binary.comp (hg.comp ht)) (Printer.clog.binary.comp (hr.comp ht))
    (A2TMSqrt.power hp) (A2TMSqrt.power hw)
    (hb.comp ht) (fun z => Echo.Explicit.Request.positive z.unpair.1)
    (hq.comp ht) (fun _ => Nat.succ_pos _) (hD.comp ht) ha hu hv (fun z => depth_pos z.unpair.1)
  unfold width program
  dsimp only at hh
  with_reducible exact hh

theorem identifies (k l K : ℕ) (hr : 2*2^w ≤ b) (hb : 2 ≤ b) (hq : 0 < q) (hd : 0 < d)
    (p : ℕ) (a u v : Bool) :
    let z := key k l K p w b q d a u v
    width z = area k l K p w q d hb ∧
    HEq (program z) (full k l K p w q d hb a u v) ∧
    HEq (dagger (program z)) (dagger (full k l K p w q d hb a u v)) := by
  intro z
  let t := z.unpair.1
  have et : t = Standalone.key k l K p w b q d := by simp only [t,z,key,Nat.unpair_pair]
  obtain ⟨eg,eK,ek,el,er,eb,eq,ed⟩ := Echo.Explicit.Request.parse
    (by positivity : 0 < 2^p) K k l (by positivity : 0 < 2^w) hr hq hd
  have ep : Standalone.P t = p := by unfold Standalone.P; rw [et,Standalone.key,eg,Nat.clog_pow _ _ (by decide)]
  have ew : Standalone.R t = w := by unfold Standalone.R; rw [et,Standalone.key,er,Nat.clog_pow _ _ (by decide)]
  have ea : select z = a := by cases a <;> simp [select,z,key]
  have eu : fromBasis z = u := by cases u <;> simp [fromBasis,z,key]
  have ev : toBasis z = v := by cases v <;> simp [toBasis,z,key]
  have ed' : depth t = d := by
    rw [depth,(congrArg Echo.Explicit.Request.depth et).trans ed,Nat.sub_add_cancel hd]
  have same {S T J X Y B Q D : ℕ} {e i j : Bool} (h : 2 ≤ B) (e₁ : S = k) (e₂ : T = l)
      (e₃ : J = K) (e₄ : X = p) (e₅ : Y = w) (e₆ : B = b) (e₇ : Q = q) (e₈ : D = d)
      (e₉ : e = a) (eᵢ : i = u) (eⱼ : j = v) :
      area S T J X Y Q D h = area k l K p w q d hb ∧
      HEq (full S T J X Y Q D h e i j) (full k l K p w q d hb a u v) ∧
      HEq (dagger (full S T J X Y Q D h e i j)) (dagger (full k l K p w q d hb a u v)) := by
    subst S T J X Y B Q D e i j
    exact ⟨rfl,HEq.rfl,HEq.rfl⟩
  exact same (Echo.Explicit.Request.positive t)
    ((congrArg boundS et).trans ek) ((congrArg boundU et).trans el)
    ((congrArg bound et).trans eK) ep ew ((congrArg Echo.Explicit.Request.dim et).trans eb)
    ((congrArg Echo.Explicit.Request.repeats et).trans eq)
    ed' ea eu ev

end BinaryKey

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Physical
section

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
          (plain (source (a j))) (lift v) (B j)) f h' := by
  let R := raw K (p+1) w
  let P := fun j => prefixAt K p w side (plain (source (a j))) y z (B j)
  let t := fun j => plain (source (a j))
  let Q := fun j => join (line K p w side (t j) (zeros R)) y
  have ht (j l : ι) : Q j = Q l ↔ t j = t l := by
    constructor
    · intro e
      exact line_inj side (zeros R) (Dispatch.read_join e).1
    intro e
    unfold Q
    rw [e]
  have hp := Coherent.placed (a:=offset side R) (e:=Equiv.refl (Fin (top K p w m n g c)))
    (k:=K) (g:=g) (p:=p+1) (w:=w) (b:=b) (n:=spanAt K g K w b q c N)
    P P (fun j => positioned side (t j) y z (B j)) (stream K p w m b q c hg i F)
    (fun j => source (x j)) f h'
  simp only [placed_at]
  exact hp.trans (identity b q F he (fun j => source (x j)) hg i z v h Q t ht B f h')

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Edit
section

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
    patch j (patch j x u) v = patch j x v := by
  funext i
  by_cases hi : j ≤ i.val ∧ i.val < j+m
  · simp only [patch,dif_pos hi]
  simp only [patch,dif_neg hi]

theorem replacement (side : Bool) (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (x : DataState z) (b : Letters side z) :
    payload side z hL (patch (beginAt side z) x (Unpack.plain b)) = b ∧
    payload (!side) z hL (patch (beginAt side z) x (Unpack.plain b)) = payload (!side) z hL x := by
  constructor
  · exact (congrArg (Unpack.axis (population side z) (groupBits z) (localBits z))
      (Interlock.take_patch (Interlock.interval side z hL) x (Unpack.plain b))).trans
      (Unpack.axis_plain b)
  let u : Aux 1 z := zeros _
  refine ((frozen_eq side hL u u _ x).mp ?_).1
  unfold frozen
  exact congrArg (fun q => join q u) (overwrite x (Unpack.plain b) (zeros (raw side z)))

theorem modify (side : Bool) (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (x : Pairs side z) (b : Letters side z) :
    patch (beginAt side z) (pair side z hL x) (Unpack.plain b) = pair side z hL (b,x.2) := by
  obtain ⟨h₁,h₂⟩ := replacement side hL (pair side z hL x) b
  apply (oriented side z hL).injective
  rw [oriented_at,h₁,h₂,(pair_at side hL x).2]
  exact ((oriented side z hL).apply_symm_apply (b,x.2)).symm

end FourierSchur.OriginalAlphabet.Coherent

end
end
