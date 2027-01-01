import Reference.AlphabetCircuits.HotControl
import Reference.CircuitPrimitives.SmallUniformBoost
import Reference.AlphabetCircuits.Generators
import Reference.CircuitPrimitives.PulseCompactPhysical
import Reference.MainResults.TransformDefinitions

-- Small Uniform Block Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary access to raw cells, including clipping the short final block and switching tableau -/
set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

open SmallValid (bits Raw RawPath side read)
open BitCircuit (width)

def board (a : Bool) (i : ℕ) := side a (ruleAt i)

theorem board_fast (a : Bool) : Fast (board a) := by sorry

def cellNumber (k j l : ℕ) := min (min l (subRows k) + SmallValid.spanSize k * min j (subCols k)) (k-1)

theorem number_eq (hk : 0 < k) (j l : ℕ) :
    (blocksOf hk (item (subCols k) j) (item (subRows k) l)).val = cellNumber k j l := by sorry

theorem cellNumber_fast {s j l : ℕ → ℕ} (hs : Fast s) (hj : Fast j) (hl : Fast l) :
    Fast (fun q => cellNumber (s q) (j q) (l q)) := by sorry

def rawStride (k : ℕ) := bits k + bits k
def boardPos (k : ℕ) (a : Bool) (l j : ℕ) :=
  if a then k * rawStride k + (j + rawStride k*l) else j + rawStride k*l

def rawCellBit (a : Bool) (l : Fin k) (j : Fin (rawStride k)) : Fin (labelBits k) :=
  if a then Fin.natAdd (k * rawStride k) (finProdFinEquiv (l,j))
  else Fin.castAdd (k * rawStride k) (finProdFinEquiv (l,j))

theorem rawCellBit_val (a : Bool) (l : Fin k) (j : Fin (rawStride k)) :
    (rawCellBit a l j).val = boardPos k a l.val j.val := by sorry

theorem rawCellBit_read (a : Bool) (l : Fin k) (j : Fin (rawStride k)) (z : Raw k) :
    BitCircuit.code (A:=Raw k) z (rawCellBit a l j) =
      BitCircuit.code ((read a z).data l) j := by sorry

theorem rawStride_fast : Fast rawStride := by sorry

theorem boardPos_fast {s l j : ℕ → ℕ} {a : ℕ → Bool}
    (hs : Fast s) (ha : Fast a) (hl : Fast l) (hj : Fast j) :
    Fast (fun q => boardPos (s q) (a q) (l q) (j q)) := by sorry

def blockPos (a : Bool) (k i j l b : ℕ) :=
  boardPos k (board a i) (cellNumber k j l) b

theorem blockPos_fast {s i j l b : ℕ → ℕ} (a : Bool)
    (hs : Fast s) (hi : Fast i) (hj : Fast j) (hl : Fast l) (hb : Fast b) :
    Fast (fun q => blockPos a (s q) (i q) (j q) (l q) (b q)) := by sorry

theorem blockPos_read (hk : 0 < k) (a : Bool) (i j l : ℕ) (b : Fin (rawStride k)) (z : Raw k) :
    ∃ w : Fin (labelBits k), w.val = blockPos a k i j l b.val ∧
      BitCircuit.code (A:=Raw k) z w = BitCircuit.code
        ((read (side a (ruleAt i)) z).data (blocksOf hk (item (subCols k) j) (item (subRows k) l))) b := by sorry

theorem testbit_two {s b : ℕ → ℕ} (hs : Fast s) (hb : Fast b) :
    Fast (fun q => (s q).testBit (b q)) := by sorry

theorem stamp_fast {s j l b : ℕ → ℕ} (hs : Fast s) (hj : Fast j) (hl : Fast l) (hb : Fast b) :
    Fast (fun q => (cellNumber (s q) (j q) (l q)).testBit (b q)) := by sorry

theorem stamp_read (hk : 0 < k) (j l : ℕ)
    (b : Fin (width (SmallValid.Tag (bits k)))) :
    BitCircuit.code (SmallValid.stamp (blocksOf hk (item (subCols k) j) (item (subRows k) l))) b =
      (cellNumber k j l).testBit b.val := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Tap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit, bounded physical realization of one NAND or constant instruction -/
set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

structure Tap (N : ℕ) where
  x : Fin N
  y : Fin N
  z : Fin N
  fixed : Bool
  mark : Bool
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

def tapGate (s : Tap N) : Circuit N :=
  let g := [bitNot s.z]
  if s.fixed then (if s.mark then g else g ++ g)
  else (if s.mark then [controlNot s.x s.z s.xz] else triple s.x s.y s.z s.xy s.xz s.yz) ++ g

def tapValue (s : Tap N) (v : Bits N) : Bool :=
  if s.fixed then s.mark else !(if s.mark then v s.x else (v s.x && v s.y))

theorem tap_length (s : Tap N) : 0 < (tapGate s).length ∧ (tapGate s).length ≤ 6 := by sorry

theorem tap_run (s : Tap N) (v : Bits N) (h : v s.z = false) :
    run (tapGate s) (ket v) = ket (Function.update v s.z (tapValue s v)) := by sorry

def asTap (a : Wires n N) (d f g : Fin N) (h : ∀ i, a i ≠ d) (hf : ∀ i, a i ≠ g)
    (hfg : f ≠ g) (hfd : f ≠ d) (hgd : g ≠ d) (op : Op n) : Tap N :=
  match op with
  | .const b => ⟨f,g,d,true,b,hfg,hfd,hgd⟩
  | .nand i j =>
    if he : a i = a j then ⟨a i,g,d,false,true,hf i,h i,hgd⟩
    else ⟨a i,a j,d,false,false,he,h i,h j⟩

theorem asTap_run (a : Wires n N) (d f g : Fin N) (h : ∀ i, a i ≠ d) (hf : ∀ i, a i ≠ g)
    (hfg : f ≠ g) (hfd : f ≠ d) (hgd : g ≠ d) (op : Op n) (v : Bits N) (hv : v d = false) :
    run (tapGate (asTap a d f g h hf hfg hfd hgd op)) (ket v) =
      ket (Function.update v d (op.eval (v ∘ a))) := by sorry

variable {w : ℕ → ℕ} {s : ∀ q, Tap (w q)}

def TapFast (s : ∀ q, Tap (w q)) :=
  Fast (fun q => (s q).x.val) ∧ Fast (fun q => (s q).y.val) ∧ Fast (fun q => (s q).z.val) ∧
  Fast (fun q => (s q).fixed) ∧ Fast (fun q => (s q).mark)

theorem uniform_tap (hw : Fast w) (hs : TapFast s) :
    Uniform parameters w (fun q => tapGate (s q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Basis Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The physical set change on the two words beside the coherent grid register -/
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.PulseGrid
open Model NandCompiler BitCircuit Finset BinaryQFT HaarLoops HaarDynamics
open Control (place flat split_pack place_run)
open scoped Classical Matrix
variable {k l g r b t n : ℕ}
open HaarPulse HaarTail Tableaux HighestWeight
attribute [local instance 9000] space_complete
set_option maxRecDepth 4500

open PulseCompact PulseCoordinate
variable {κ m : ℕ}

theorem active_sum (C : Circuit m) (w : Space (m+n)) (x : Bits m) (y : Bits n) :
    run (place (flat m n) C) w (Control.pack (flat m n) y x) =
      ∑ z, Generation.entry m (run C) x z * w (Control.pack (flat m n) y z) := by sorry

theorem other_sum (C : Circuit n) (w : Space (m+n)) (x : Bits m) (y : Bits n) :
    run (beside m C) w (Control.pack (flat m n) y x) =
      ∑ z, Generation.entry n (run C) y z * w (Control.pack (flat m n) z x) := by sorry

theorem beside_comm (C : Circuit m) (D : Circuit n) (w : Space (m+n)) :
    run (place (flat m n) C) (run (beside m D) w) =
      run (beside m D) (run (place (flat m n) C) w) := by sorry

theorem switch_comm (κ : ℕ) (ms : List (Axis g r)) (d e : Bool)
    (D : Circuit n) (w : Space (gridBits g r κ+n)) :
    run (switchCircuit κ n ms d e) (run (beside (gridBits g r κ) D) w) =
      run (beside (gridBits g r κ) D) (run (switchCircuit κ n ms d e) w) := by sorry

theorem beside_cells (C : Circuit n) (x : (Axis g r → ZMod (2^κ)) → Space n) :
    run (beside (gridBits g r κ) C) (allCells x) = allCells (fun z => run C (x z)) := by sorry

def changedCells (κ k l : ℕ) (p : Pulse g r) (undo : Bool) (x : Digital (2^κ) k l g r) :=
  allCells (κ:=κ) (fun z => jointData k l g r (wordAction k l p undo (x z)))

theorem run_changed (κ : ℕ) (hg : g = 2^b) (hr : r = 2^t) (dual : Bool)
    (q : PulseChoice) (undo : Bool) (x : Digital (2^κ) k l g r) :
    run (beside (gridBits g r κ) (wordChange k l hg hr q undo)) (digitalWires κ k l g r x) =
      changedCells κ k l (chosen r ⟨b,hg⟩ dual q) undo x := by sorry

def basisStep (κ k l : ℕ) (hg : g = 2^b) (hr : r = 2^t) (q : PulseChoice)
    (ms : List (Axis g r)) (d e : Bool) :=
  beside (gridBits g r κ) (routeCircuit k l hg hr q) ++
    switchCircuit κ (pairBits k l g r) ms d e

theorem step_exact (hκ : 0 < κ) (hg : g = 2^b) (hr : r = 2^t) (dual : Bool)
    (q : PulseChoice) (ms : List (Axis g r)) (d e : Bool) (x : Digital (2^κ) k l g r) :
    run (basisStep κ k l hg hr q ms d e) (digitalWires κ k l g r x) =
      changedCells κ k l (chosen r ⟨b,hg⟩ dual q) false
        (switch (gridDFTList (2^κ) (States k l g r) ms) d e x) := by sorry

theorem step_length (κ k l : ℕ) (hg : g = 2^b) (hr : r = 2^t)
    (q : PulseChoice) (ms : List (Axis g r)) (d e : Bool) :
    (basisStep κ k l hg hr q ms d e).length ≤
      (if q.1 then l else k) * (if q.2.1 then b else 1) + ms.length * (κ^2+3*κ+2) := by sorry

end FourierSchur.PulseGrid

end
end

-- Small Uniform Transfers
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Copy terminal wires to the strided output column in physical order -/
set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

structure Transfers (m N : ℕ) where
  src : Wires (m+1) N
  dst : Wires (m+1) N
  apart : Apart src dst
  distinct : Function.Injective dst

def transfer (B : Transfers m N) (j : ℕ) :=
  [controlNot (B.src (item m j)) (B.dst (item m j)) (B.apart _ _)]

def transferPrefix (B : Transfers m N) (r : ℕ) :=
  (List.range r).flatMap (transfer B)

def sendBits (B : Transfers m N) := transferPrefix B (m+1)

theorem transferPrefix_length (B : Transfers m N) (r : ℕ) : (transferPrefix B r).length = r := by sorry

theorem transferPrefix_run (B : Transfers m N) (s : Bits N) {r : ℕ} (hr : r ≤ m+1) :
    ∃ y, run (transferPrefix B r) (ket s) = ket y ∧
      (∀ i, i.val < r → y (B.dst i) = (s (B.dst i) ^^ s (B.src i))) ∧
      ∀ j, (∀ i, i.val < r → B.dst i ≠ j) → y j = s j := by sorry

theorem sendBits_run (B : Transfers m N) (s : Bits N) :
    ∃ y, run (sendBits B) (ket s) = ket y ∧
      (∀ i, y (B.dst i) = (s (B.dst i) ^^ s (B.src i))) ∧ Frame B.dst s y := by sorry

def TransferFast {w r : ℕ → ℕ} (B : ∀ q, Transfers (r q) (w q)) :=
  Fast (fun z : ℕ => ((B z.unpair.1).src (item (r z.unpair.1) z.unpair.2)).val) ∧
  Fast (fun z : ℕ => ((B z.unpair.1).dst (item (r z.unpair.1) z.unpair.2)).val)

theorem uniform_sendBits {w r : ℕ → ℕ} {B : ∀ q, Transfers (r q) (w q)}
    (hw : Fast w) (hr : Fast r) (hb : TransferFast B) :
    Uniform parameters w (fun q => sendBits (B q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Basis Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lines 1 and 7 of Algorithm 7.2 on the physical pulse prefix
The set and coordinate changes use exactly the original paired word
encoding, and their inverse runs the adjoint of the same gate list.
-/
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 900
noncomputable section
namespace FourierSchur.PulseGrid
open Model NandCompiler BitCircuit Finset BinaryQFT HaarLoops HaarDynamics
open Control (place flat split_pack place_run)
open scoped Classical Matrix
variable {k l g r b t n : ℕ}
open HaarPulse HaarTail Tableaux HighestWeight
attribute [local instance 9000] space_complete
set_option maxRecDepth 4500

open PulseCompact PulseCoordinate FockUnitary HaarQuadrature HaarFinalParam
open scoped Real
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K L D c h κ : ℕ} {a A : ℝ}

def inBasisCells (κ k l : ℕ) (p : Pulse g r) (v : HaarPulse.Pulse.W k l g r) :=
  changedCells κ k l p false (encodeBasis (2^κ) k l g r p.momentum v)

def physicalStep (κ k l : ℕ) (hg : g = 2^b) (hr : r = 2^t) (q : PulseChoice) (d : Bool) :=
  basisStep κ k l hg hr q (univ : Finset (Axis g r)).toList d q.2.2.1

theorem adjoint_error (C : Circuit n) (x y : Space n) :
    ‖run (dagger C) y - x‖ = ‖run C x - y‖ := by sorry

theorem step_error (hκ : 0 < κ) (hg : g = 2^b) (hr : r = 2^t) (dual : Bool)
    (q : PulseChoice) (d : Bool) (v : HaarPulse.Pulse.W k l g r) :
    ‖run (physicalStep κ k l hg hr q d) (initialGrid κ k l g r d v) -
        inBasisCells κ k l (chosen r ⟨b,hg⟩ dual q) v‖ =
      ‖changeDefect (k:=k) (l:=l) (2^κ) (univ : Finset (Axis g r)).toList d q.2.2.1 v‖ := by sorry

theorem step_reference {I : Type*}
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |time i| ≤ duration L c)
    (q : PulseChoice) (d : Bool) (hA : 0 < A) :
    let κ := 2*clockDepth a A L c
    let op := chosen r (chosen_count hg) dual
    let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) time h
    let C := physicalStep κ k l (b:=bits L c D - Moments.groupBits K (bits L c D))
      (t:=Moments.groupBits K (bits L c D)) hg hr q d
    let X := fun i z => initialGrid κ k l g r d (v i z)
    let Y := fun i z => inBasisCells κ k l (op q) (v i z)
    let e := fun i => ∑ z, ‖run C (X i z) - Y i z‖^2
    let f := fun i => ∑ z, ‖run (dagger C) (Y i z) - X i z‖^2
    (Summable e ∧ √(∑' i, e i) ≤ Real.exp (-(A*L))) ∧
      (Summable f ∧ √(∑' i, f i) ≤ Real.exp (-(A*L))) := by sorry

theorem dense_step_price (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hd : 2^bits L c D ≤ K)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hA : 0 < A) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hk : k ≤ K) (hl : l ≤ K) (q : PulseChoice) (d : Bool) :
    let κ := 2*clockDepth a A L c
    let C := physicalStep κ k l (b:=bits L c D - Moments.groupBits K (bits L c D))
      (t:=Moments.groupBits K (bits L c D)) hg hr q d
    ((C.length + (dagger C).length : ℕ):ℝ) ≤
      2*K*clockFactor a A c*L + 64*K*(clockFactor a A c)^2*(L:ℝ)^2 := by sorry

end FourierSchur.PulseGrid

end
end

-- Small Uniform Trace Plan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Forward instructions, terminal XOR and the reverse pass as a single uniform circuit -/
set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

structure TracePlan (m N : ℕ) where
  cmds : List (Tap N)
  send : Transfers m N

def ahead (c : List (Tap N)) := c.flatMap tapGate
def emitPlan (r : TracePlan m N) := ahead r.cmds ++ sendBits r.send ++ dagger (ahead r.cmds)

theorem ahead_cost (c : List (Tap N)) : c.length ≤ (ahead c).length ∧
    (ahead c).length ≤ 6*c.length := by sorry

theorem emitPlan_cost (r : TracePlan m N) :
    m+1 ≤ (emitPlan r).length ∧ (emitPlan r).length ≤ 12*r.cmds.length+(m+1) := by sorry

def idleTap (h : 3 ≤ N) : Tap N :=
  ⟨⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,true,false,
    fun e => by have : 0 = (1:ℕ) := congrArg Fin.val e;omega,
    fun e => by have : 0 = (2:ℕ) := congrArg Fin.val e;omega,
    fun e => by have : 1 = (2:ℕ) := congrArg Fin.val e;omega⟩

def tapAt (h : 3 ≤ N) (c : List (Tap N)) (i : ℕ) := c.getD i (idleTap h)

theorem ahead_enum (h : 3 ≤ N) (c : List (Tap N)) :
    (List.range c.length).flatMap (fun i => tapGate (tapAt h c i)) = ahead c := by sorry

variable {w v : ℕ → ℕ} {r : ∀ q, TracePlan (v q) (w q)}

def PlanFast (h : ∀ q, 3 ≤ w q) (r : ∀ q, TracePlan (v q) (w q)) :=
  Fast (fun q => (r q).cmds.length) ∧
  TapFast (w:=fun z => w z.unpair.1) (fun z =>
    tapAt (h z.unpair.1) (r z.unpair.1).cmds z.unpair.2) ∧
  TransferFast (fun q => (r q).send)

theorem uniform_emitPlan (hw : Fast w) (hv : Fast v) (h : ∀ q, 3 ≤ w q) (hr : PlanFast h r) :
    Uniform parameters w (fun q => emitPlan (r q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Chain Norm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent errors with an arbitrary reference and a retained finite seed

We only need square summability of the differences. The separate ideal
and simulated columns need not satisfy auxiliary normalization promises.
-/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.PulseGrid
open Model Finset
open scoped Classical Real
variable {I α E : Type*} {n N : ℕ} {ε δ σ : ℝ}

variable [NormedAddCommGroup E]

abbrev CoherentBound (f : I → Fin n → E) (ε : ℝ) : Prop :=
  (Summable fun i => ∑ z, ‖f i z‖^2) ∧ √(∑' i, ∑ z, ‖f i z‖^2) ≤ ε

theorem coherent_mono {f g : I → Fin n → E} (h : CoherentBound f ε)
    (hle : ∀ i z, ‖g i z‖ ≤ ‖f i z‖) (he : ε ≤ δ) : CoherentBound g δ := by sorry

theorem coherent_part {f : I → Fin n → E} (h : CoherentBound f ε) (s : Finset I) :
    √(∑ p ∈ s ×ˢ (univ : Finset (Fin n)), ‖f p.1 p.2‖^2) ≤ ε := by sorry

theorem finite_square_add (s : Finset I) (f g : I → E)
    (hf : √(∑ i ∈ s, ‖f i‖^2) ≤ ε) (hg : √(∑ i ∈ s, ‖g i‖^2) ≤ δ) :
    ∑ i ∈ s, ‖f i + g i‖^2 ≤ (ε+δ)^2 := by sorry

theorem coherent_add {f g : I → Fin n → E} (hf : CoherentBound f ε) (hg : CoherentBound g δ) :
    CoherentBound (fun i z => f i z + g i z) (ε+δ) := by sorry

theorem coherent_triangle {x y z : I → Fin n → E}
    (h₁ : CoherentBound (fun i j => x i j - y i j) ε)
    (h₂ : CoherentBound (fun i j => y i j - z i j) δ) :
    CoherentBound (fun i j => x i j - z i j) (ε+δ) := by sorry

theorem coherent_zero (I : Type*) (n : ℕ) (E : Type*) [NormedAddCommGroup E] :
    CoherentBound (fun (_ : I) (_ : Fin n) => (0:E)) 0 := by sorry

end FourierSchur.PulseGrid

end
end

-- Small Uniform Bank Map
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Compile a NAND program to physical instructions on a prescribed bank and output column -/
set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

structure BankMap (n m t N : ℕ) where
  input : Wires n N
  target : Wires (m+1) N
  temp : Wires t N
  extra : Fin N
  it : Apart input target
  iw : Apart input temp
  tw : Apart target temp
  te : extra ≠ target 0
  we : ∀ j, extra ≠ temp j
  ti : Function.Injective target
  wi : Function.Injective temp

def advance (e : BankMap n m (t+1) N) : BankMap (n+1) m t N := {
  input := Fin.cons (e.temp 0) e.input
  target := e.target
  temp := e.temp ∘ Fin.succ
  extra := e.extra
  it := by
    intro i j
    cases i using Fin.cases with
    | zero => exact (e.tw j 0).symm
    | succ i => simpa using e.it i j
  iw := by
    intro i j
    cases i using Fin.cases with
    | zero => exact e.wi.ne (Fin.succ_ne_zero j).symm
    | succ i => simpa using e.iw i j.succ
  tw := fun i j => e.tw i j.succ
  te := e.te
  we := fun j => e.we j.succ
  ti := e.ti
  wi := e.wi.comp (Fin.succ_injective _) }

def bankTap (e : BankMap n m (t+1) N) (op : Op n) :=
  asTap e.input (e.temp 0) e.extra (e.target 0) (fun i => e.iw i 0) (fun i => e.it i 0)
    e.te (e.we 0) (e.tw 0 0) op

theorem bankTap_run (e : BankMap n m (t+1) N) (op : Op n) (v : Bits N)
    (hv : v (e.temp 0) = false) :
    run (tapGate (bankTap e op)) (ket v) =
      ket (Function.update v (e.temp 0) (op.eval (v ∘ e.input))) := by sorry

def addTap (s : Tap N) (r : TracePlan m N) : TracePlan m N :=
  ⟨s :: r.cmds,r.send⟩

def traceOf : {n t : ℕ} → Program n (m+1) t → BankMap n m t N → TracePlan m N
  | _, _, .outputs f, e =>
    ⟨[],e.input ∘ f,e.target,fun i j => e.it (f i) j,e.ti⟩
  | _, _, .step op p, e => addTap (bankTap e op) (traceOf p (advance e))

theorem traceOf_count (p : Program n (m+1) t) (e : BankMap n m t N) :
    (traceOf p e).cmds.length = t := by sorry

theorem traceOf_dst (p : Program n (m+1) t) (e : BankMap n m t N) :
    (traceOf p e).send.dst = e.target := by sorry

theorem addTap_emit (s : Tap N) (r : TracePlan m N) :
    emitPlan (addTap s r) = tapGate s ++ emitPlan r ++ dagger (tapGate s) := by sorry

theorem traceOf_run (p : Program n (m+1) t) (e : BankMap n m t N) :
    XorSpec p.eval e.input e.target e.temp (emitPlan (traceOf p e)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Chain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical sequences in the order of HaarTail.groupProduct

An entry at the head acts after all entries in the tail. Thus the
gate list for a tail is appended on the left of the current block.
-/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.PulseGrid
open Model Finset
open scoped Classical Real
variable {I α E : Type*} {n N : ℕ} {ε δ σ : ℝ}

abbrev CircuitBound (C : Circuit N) (x y : I → Fin n → Space N) (ε : ℝ) : Prop :=
  CoherentBound (fun i z => run C (x i z) - y i z) ε

theorem circuit_append {C D : Circuit N} {x y w : I → Fin n → Space N}
    (hC : CircuitBound C x y ε) (hD : CircuitBound D y w δ) :
    CircuitBound (C ++ D) x w (ε+δ) := by sorry

theorem circuit_idle (x : I → Fin n → Space N) : CircuitBound [] x x 0 := by sorry

theorem circuit_weaken {C : Circuit N} {x y : I → Fin n → Space N}
    (h : CircuitBound C x y ε) (he : ε ≤ δ) : CircuitBound C x y δ := by sorry

theorem circuit_reverse {C : Circuit N} {x y : I → Fin n → Space N}
    (h : CircuitBound C x y ε) : CircuitBound (dagger C) y x ε := by sorry

def chain (U : α → Circuit N) : List α → Circuit N
  | [] => []
  | j :: as => chain U as ++ U j

theorem chain_length (U : α → Circuit N) (a : List α) :
    (chain U a).length = (a.map fun j => (U j).length).sum := by sorry

theorem chain_cost (U : α → Circuit N) (a : List α) {maxPrice : ℕ}
    (h : ∀ j, (U j).length ≤ maxPrice) :
    (chain U a).length ≤ a.length * maxPrice := by sorry

theorem chain_price (U : α → Circuit N) (a : List α) {maxPrice : ℝ}
    (h : ∀ j, ((U j).length:ℝ) ≤ maxPrice) :
    ((chain U a).length:ℝ) ≤ (a.length:ℝ) * maxPrice := by sorry

theorem chain_weighted (U : α → Circuit N) (a : List α)
    (v : List α → I → Fin n → Space N) (err : α → ℝ)
    (h : ∀ (as : List α) (j : α), CircuitBound (U j) (v as) (v (j::as)) (err j)) :
    CircuitBound (chain U a) (v []) (v a) (a.map err).sum := by sorry

theorem chain_error (U : α → Circuit N) (a : List α)
    (v : List α → I → Fin n → Space N)
    (h : ∀ (as : List α) (j : α), CircuitBound (U j) (v as) (v (j::as)) ε) :
    CircuitBound (chain U a) (v []) (v a) ((a.length:ℝ) * ε) := by sorry

theorem chain_reference (U : α → Circuit N) (a : List α)
    (v : List α → I → Fin n → Space N) {maxPrice : ℝ}
    (hc : ∀ j, ((U j).length:ℝ) ≤ maxPrice)
    (h : ∀ (as : List α) (j : α),
      let e := fun i => ∑ z, ‖run (U j) (v as i z) - v (j::as) i z‖^2
      Summable e ∧ √(∑' i, e i) ≤ ε) :
    let e := fun i => ∑ z, ‖run (chain U a) (v [] i z) - v a i z‖^2
    ((chain U a).length:ℝ) ≤ a.length * maxPrice ∧ Summable e ∧ √(∑' i, e i) ≤ a.length * ε := by sorry

end FourierSchur.PulseGrid

end
end

-- Small Uniform Slots
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Fixed-size NAND schedules with outputs numbered by cell index, independent of the encoding equivalence -/
set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

open BitCircuit (width code)
open SmallValid (Chunks Raw flagPrice)

def chooseBits (f : Fin k → Fin m) : {n t : ℕ} → Program n m t → Program n k t
  | _, _, .outputs b => .outputs (b ∘ f)
  | _, _, .step op p => .step op (chooseBits f p)

theorem chooseBits_eval (f : Fin k → Fin m) (p : Program n m t) (x : Bits n) :
    (chooseBits f p).eval x = p.eval x ∘ f := by sorry

theorem exact_nodes (p : Program n m t) (ht : t ≤ u) :
    ∃ q : Program n m u, ∀ x, q.eval x = p.eval x := by sorry

theorem boolean_nodes {A : Type} [BitCircuit.Encoding A] {f : A → Fin (m+1) → Bool}
    (h : BitCircuit.HasCost f t) :
    ∃ p : Program (width A) (m+1) (16*t), ∀ x, p.eval (code x) = f x := by sorry

def pairNodes (k m : ℕ) := 16*flagPrice k (m+1)
abbrev ReplyProgram (k m : ℕ) := Program (labelBits k) (m+1) (pairNodes k m)
def SlotRule (c : Chunks k (n+1) (m+1)) (i : ℕ) (j : Fin (n+1)) (p : ReplyProgram k m) :=
  ∀ z : Raw k, p.eval (BitCircuit.code (A:=Raw k) z) = responsesAt c i z j

theorem slot_exists (c : Chunks k (n+1) (m+1)) (hm : m+1 ≤ k) (i : ℕ) (j : Fin (n+1)) :
    ∃ p, SlotRule c i j p := by sorry

theorem pairNodes_fast {s v : ℕ → ℕ} (hs : Fast s) (hv : Fast v) :
    Fast (fun q => pairNodes (s q) (v q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Chain Ends
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Pre- and post-processing around an ordered physical group sequence -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.PulseGrid
open Model Finset
open scoped Classical Real
variable {I α E : Type*} {n N : ℕ} {ε δ σ : ℝ}

def surround (B : Circuit N) (U : α → Circuit N) (a : List α) (D : Circuit N) :=
  B ++ chain U a ++ D

theorem surround_cost (B : Circuit N) (U : α → Circuit N) (a : List α) (D : Circuit N)
    {maxPrice : ℕ} (hc : ∀ j, (U j).length ≤ maxPrice) :
    (surround B U a D).length ≤ B.length + a.length * maxPrice + D.length := by sorry

theorem surround_price (B : Circuit N) (U : α → Circuit N) (a : List α) (D : Circuit N)
    {maxPrice : ℝ} (hc : ∀ j, ((U j).length:ℝ) ≤ maxPrice) :
    ((surround B U a D).length:ℝ) ≤ B.length + a.length * maxPrice + D.length := by sorry

theorem surround_error (B : Circuit N) (U : α → Circuit N) (a : List α) (D : Circuit N)
    (v : List α → I → Fin n → Space N) {x y : I → Fin n → Space N}
    (hB : CircuitBound B x (v []) δ)
    (h : ∀ (as : List α) (j : α), CircuitBound (U j) (v as) (v (j::as)) ε)
    (hD : CircuitBound D (v a) y σ) :
    CircuitBound (surround B U a D) x y (δ+a.length*ε+σ) := by sorry

theorem surround_bridge (B : Circuit N) (U : α → Circuit N) (a : List α) (D : Circuit N)
    (v : List α → I → Fin n → Space N) {x w y : I → Fin n → Space N} {β : ℝ}
    (hB : CircuitBound B x (v []) δ)
    (h : ∀ (as : List α) (j : α), CircuitBound (U j) (v as) (v (j::as)) ε)
    (hw : CoherentBound (fun i z => v a i z - w i z) β) (hD : CircuitBound D w y σ) :
    CircuitBound (surround B U a D) x y (δ+a.length*ε+β+σ) := by sorry

theorem surround_reference (B : Circuit N) (U : α → Circuit N) (a : List α) (D : Circuit N)
    (v : List α → I → Fin n → Space N) (x y : I → Fin n → Space N) {maxPrice : ℝ}
    (hc : ∀ j, ((U j).length:ℝ) ≤ maxPrice)
    (hB : let e := fun i => ∑ z, ‖run B (x i z) - v [] i z‖^2
      Summable e ∧ √(∑' i, e i) ≤ δ)
    (h : ∀ (as : List α) (j : α),
      let e := fun i => ∑ z, ‖run (U j) (v as i z) - v (j::as) i z‖^2
      Summable e ∧ √(∑' i, e i) ≤ ε)
    (hD : let e := fun i => ∑ z, ‖run D (v a i z) - y i z‖^2
      Summable e ∧ √(∑' i, e i) ≤ σ) :
    let C := surround B U a D
    let e := fun i => ∑ z, ‖run C (x i z) - y i z‖^2
    (C.length:ℝ) ≤ B.length + a.length*maxPrice + D.length ∧
      Summable e ∧ √(∑' i, e i) ≤ δ+a.length*ε+σ := by sorry

theorem sandwich_reference (B : Circuit N) (U : α → Circuit N) (a : List α)
    (v : List α → I → Fin n → Space N) (x y : I → Fin n → Space N) {maxPrice : ℝ}
    (hc : ∀ j, ((U j).length:ℝ) ≤ maxPrice)
    (hB : CircuitBound B x (v []) δ)
    (h : ∀ (as : List α) (j : α), CircuitBound (U j) (v as) (v (j::as)) ε)
    (hD : CircuitBound (dagger B) (v a) y δ) :
    let C := surround B U a (dagger B)
    (C.length:ℝ) ≤ 2*(B.length:ℝ) + a.length*maxPrice ∧
      CircuitBound C x y (2*δ+a.length*ε) := by sorry

end FourierSchur.PulseGrid

end
end

-- Small Uniform Response Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Direct addresses for the chunk-pair program, including a shared clean scratch bank -/
set_option autoImplicit false
set_option maxHeartbeats 65000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

open SmallValid (Chunks Raw flagPrice)
abbrev replyWidth (k m n : ℕ) := labelBits k+(1+replyScratch k m n)

theorem rowBit_pair (i : Fin (m+1)) (j : Fin (n+1)) :
    rowBit n i j = finProdFinEquiv (i,j) := by sorry

theorem cell_index (i i' : Fin (m+1)) (j j' : Fin (n+1)) :
    rowBit n i j = rowBit n i' j' ↔ i = i' ∧ j = j' := by sorry

def replyCell (k : ℕ) (i : Fin (m+1)) (j : Fin (n+1)) : Fin (replyWidth k m n) :=
  ⟨labelBits k+1+(rowBit n i j).val, by
    have := (rowBit n i j).isLt
    unfold replyWidth replyScratch;omega⟩

theorem cell_eq (k : ℕ) (i i' : Fin (m+1)) (j j' : Fin (n+1)) :
    replyCell k i j = replyCell k i' j' ↔ i = i' ∧ j = j' := by sorry

def replyTemp (k m n : ℕ) (i : Fin (pairNodes k m)) : Fin (replyWidth k m n) :=
  ⟨labelBits k+1+area m n+i.val,by
    have hi := i.isLt
    unfold pairNodes at hi
    unfold replyWidth replyScratch;omega⟩

def bankWith {H : ℕ} (j : Fin (n+1))
    (x : Fin (m+1) → Fin (N+(1+H))) (y : Fin t → Fin (N+(1+H)))
    (hx : ∀ i, (x i).val = N+1+(rowBit n i j).val)
    (hy : ∀ i, (y i).val = N+1+area m n+i.val) : BankMap N m t (N+(1+H)) := {
  input := left N (1+H)
  target := x
  temp := y
  extra := wire N H
  it := by
    intro a b e
    have h : a.val = (x b).val := congrArg Fin.val e
    rw [hx] at h;omega
  iw := by
    intro a b e
    have h : a.val = (y b).val := congrArg Fin.val e
    rw [hy] at h;omega
  tw := by
    intro a b e
    have h := congrArg Fin.val e
    rw [hx,hy] at h;omega
  te := by
    intro e
    have h : N = (x 0).val := congrArg Fin.val e
    rw [hx] at h;omega
  we := by
    intro a e
    have h : N = (y a).val := congrArg Fin.val e
    rw [hy] at h;omega
  ti := by
    intro i i' he
    have h := congrArg Fin.val he
    rw [hx,hx] at h
    exact ((cell_index i i' j j).mp (Fin.ext (Nat.add_left_cancel h))).1
  wi := by
    intro i i' he
    have h := congrArg Fin.val he
    rw [hy,hy] at h
    exact Fin.ext (Nat.add_left_cancel h) }

def responseBank (k m : ℕ) (j : Fin (n+1)) :
    BankMap (labelBits k) m (pairNodes k m) (replyWidth k m n) :=
  bankWith j (fun i => replyCell k i j) (replyTemp k m n) (fun _ => rfl) (fun _ => rfl)

def slotPlan (j : Fin (n+1)) (p : ReplyProgram k m) := traceOf p (responseBank k m j)
def slotGate (j : Fin (n+1)) (p : ReplyProgram k m) := emitPlan (slotPlan j p)

theorem programFee (p : Program n (m+1) t) (e : BankMap n m t N) :
    m+1 ≤ (emitPlan (traceOf p e)).length ∧ (emitPlan (traceOf p e)).length ≤ 12*t+(m+1) := by sorry

theorem pairFee (x m : ℕ) : 12*(16*x)+(m+1) = 192*x+(m+1) := by sorry

theorem slot_cost (j : Fin (n+1)) (p : ReplyProgram k m) :
    m+1 ≤ (slotGate j p).length ∧ (slotGate j p).length ≤ 192*flagPrice k (m+1)+(m+1) := by sorry

theorem execute_bank {p : Program n (m+1) t} {e : BankMap n m t N}
    {x : Bits n} {y : Bits (m+1)} {v : Bits N} (he : p.eval x = y)
    (hv : v ∘ e.input = x) (ht : ZeroOn e.temp v) :
    ∃ u, run (emitPlan (traceOf p e)) (ket v) = ket u ∧
      (∀ r, u (e.target r) = (v (e.target r) ^^ y r)) ∧ Frame e.target v u := by sorry

theorem slot_run_basis {c : Chunks k (n+1) (m+1)} {i : ℕ} {j : Fin (n+1)}
    {p : ReplyProgram k m} (h : SlotRule c i j p) (z : Raw k) (v : Bits (replyWidth k m n))
    (hv : v ∘ (responseBank k m j).input = BitCircuit.code (A:=Raw k) z)
    (ht : ZeroOn (responseBank k m j).temp v) :
    ∃ y, run (emitPlan (traceOf p (responseBank k m j))) (ket v) = ket y ∧
      (∀ r, y ((responseBank k m j).target r) = (v ((responseBank k m j).target r) ^^ responsesAt c i z j r)) ∧
      Frame (responseBank k m j).target v y := by sorry

theorem response_input (k m : ℕ) (j : Fin (n+1)) :
    (responseBank k m j).input = left (labelBits k) (1+replyScratch k m n) := by sorry

theorem response_target (k m : ℕ) (j : Fin (n+1)) :
    (responseBank k m j).target = (fun r => replyCell k (m:=m) r j) := by sorry

theorem response_temp (k m : ℕ) (j : Fin (n+1)) :
    (responseBank k m j).temp = replyTemp k m n := by sorry

theorem response_gate (j : Fin (n+1)) (p : ReplyProgram k m) :
    emitPlan (traceOf p (responseBank k m j)) = slotGate j p := by sorry

theorem slot_run_exact {c : Chunks k (n+1) (m+1)} {i : ℕ} {j : Fin (n+1)}
    {p : ReplyProgram k m} (h : SlotRule c i j p) (z : Raw k) (v : Bits (replyWidth k m n))
    (hv : v ∘ left (labelBits k) (1+replyScratch k m n) = BitCircuit.code (A:=Raw k) z)
    (ht : ZeroOn (replyTemp k m n) v) :
    ∃ y, run (slotGate j p) (ket v) = ket y ∧
      (∀ r, y (replyCell k r j) = (v (replyCell k r j) ^^ responsesAt c i z j r)) ∧
      Frame (fun r => replyCell k (m:=m) r j) v y := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Chain Pad
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One common physical width for a family of separately compiled gate lists -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.PulseGrid
open Model Finset
open scoped Classical Real
variable {I α E : Type*} {n N : ℕ} {ε δ σ : ℝ}

open PulseCompact
variable {m M : ℕ}

def extendCircuit (hw : m ≤ N) (U : Circuit m) : Circuit N :=
  Control.place ((Control.flat m (N-m)).trans (finCongr (Nat.add_sub_of_le hw))) U

theorem extend_length (hw : m ≤ N) (U : Circuit m) :
    (extendCircuit hw U).length = U.length := by sorry

theorem extend_action (hw : m ≤ N) (U : Circuit m) (x : Space m) :
    run (extendCircuit hw U) (ReachPad hw x) = ReachPad hw (run U x) := by sorry

theorem extend_defect (h : m ≤ M) (hw : M ≤ N) (U : Circuit M) (x y : Space m) :
    ‖defect (extendCircuit hw U) (h.trans hw) x y‖ = ‖defect U h x y‖ := by sorry

def padColumns (hw : m ≤ N) (x : I → Fin n → Space m) := fun i z => ReachPad hw (x i z)

theorem pad_error (hw : m ≤ N) {x y : I → Fin n → Space m}
    (h : CoherentBound (fun i z => x i z - y i z) ε) :
    CoherentBound (fun i z => padColumns hw x i z - padColumns hw y i z) ε := by sorry

theorem extend_bound (hw : m ≤ N) {U : Circuit m} {x y : I → Fin n → Space m}
    (h : CircuitBound U x y ε) :
    CircuitBound (extendCircuit hw U) (padColumns hw x) (padColumns hw y) ε := by sorry

theorem extend_bound_defect (h : m ≤ M) (hw : M ≤ N) (U : Circuit M)
    {x y : I → Fin n → Space m}
    (he : CoherentBound (fun i z => defect U h (x i z) (y i z)) ε) :
    CircuitBound (extendCircuit hw U) (padColumns (h.trans hw) x) (padColumns (h.trans hw) y) ε := by sorry

variable [Fintype α]

def chainWidth (m : ℕ) (W : α → ℕ) := max m (univ.sup W)

theorem chain_base (m : ℕ) (W : α → ℕ) : m ≤ chainWidth m W := by sorry

theorem chain_room (m : ℕ) (W : α → ℕ) (j : α) : W j ≤ chainWidth m W := by sorry

theorem chain_width_le (W : α → ℕ) (hm : m ≤ N) (hW : ∀ j, W j ≤ N) :
    chainWidth m W ≤ N := by sorry

def placedLayers (m : ℕ) {W : α → ℕ} (U : ∀ j, Circuit (W j)) :=
  fun j => extendCircuit (chain_room m W j) (U j)

theorem placed_bound {W : α → ℕ} (hW : ∀ j, m ≤ W j) (U : ∀ j, Circuit (W j))
    (v : List α → I → Fin n → Space m)
    (h : ∀ (as : List α) (j : α),
      CoherentBound (fun i z => defect (U j) (hW j) (v as i z) (v (j::as) i z)) ε)
    (as : List α) (j : α) :
    CircuitBound (placedLayers m U j) (padColumns (chain_base m W) (v as))
      (padColumns (chain_base m W) (v (j::as))) ε := by sorry

end FourierSchur.PulseGrid

end
end

-- Small Uniform Slot Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A full rectangular table by a sequential cyclic use of one scratch bank -/
set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

open SmallValid (Chunks Raw flagPrice)
abbrev SlotTable (k m n : ℕ) := Fin (n+1) → ReplyProgram k m

def slotAt (P : SlotTable k m n) (r : ℕ) := slotGate (item n r) (P (item n r))
def slotPrefix (P : SlotTable k m n) (r : ℕ) := (List.range r).flatMap (slotAt P)
def slotTable (P : SlotTable k m n) : ReplyGate k m n := slotPrefix P (n+1)

theorem slotTable_cost (P : SlotTable k m n) : (slotTable P).length ≤ replyFee k m n := by sorry

variable {H : ℕ}

def FlatSite (m n N H : ℕ) := Fin (m+1) → Fin (n+1) → Fin (N+(1+H))

def CompleteSlots (a : FlatSite m n N H) (x : Bits N) (F : ReplyTable m n)
    (r : ℕ) (v : Bits (N+(1+H))) :=
  (v ∘ left N (1+H) = x) ∧ v (wire N H) = false ∧
  (∀ l j, v (a l j) = if j.val < r then F j l else false) ∧
  ∀ j, N+1+area m n ≤ j.val → v j = false

variable {A : FlatSite m n N H} {x : Bits N} {F : ReplyTable m n}
    {V : Fin (n+1) → Circuit (N+(1+H))}
def SlotRow (n : ℕ) (b : Fin (m+1) → Fin (N+(1+H))) (x : Bits N)
    (f : Fin (m+1) → Bool) (U : Circuit (N+(1+H))) :=
  ∀ v, v ∘ left N (1+H) = x → (∀ u, N+1+area m n ≤ u.val → v u = false) →
    ∃ y, run U (ket v) = ket y ∧ (∀ r, y (b r) = (v (b r) ^^ f r)) ∧ Frame b v y

def SlotSpec (A : FlatSite m n N H) (x : Bits N) (F : ReplyTable m n)
    (V : Fin (n+1) → Circuit (N+(1+H))) :=
  ∀ j, SlotRow n (fun r => A r j) x (F j) (V j)

def SiteRule (A : FlatSite m n N H) :=
  ∀ i j, (A i j).val = N+1+(rowBit n i j).val

theorem matrix_initial (ha : SiteRule A) (x : Bits N) (F : ReplyTable m n) :
    CompleteSlots A x F 0 (join x (zeros (1+H))) := by sorry

theorem matrix_next (ha : SiteRule A) (h : SlotSpec A x F V)
    {r : ℕ} {v : Bits (N+(1+H))} (hr : r < n+1) (hv : CompleteSlots A x F r v) :
    ∃ y, run (V (item n r)) (ket v) = ket y ∧ CompleteSlots A x F (r+1) y := by sorry

theorem matrix_run (ha : SiteRule A) (h : SlotSpec A x F V) {r : ℕ} (hr : r ≤ n+1) :
    ∃ v, run ((List.range r).flatMap (fun i => V (item n i)))
      (ket (join x (zeros (1+H)))) = ket v ∧ CompleteSlots A x F r v := by sorry

theorem matrix_done (ha : SiteRule A) (h : SlotSpec A x F V) :
    ∃ v, run ((List.range (n+1)).flatMap (fun i => V (item n i)))
      (ket (join x (zeros (1+H)))) = ket v ∧ v (wire N H) = false ∧
      (∀ i : Fin (area m n), ∀ j, j.val = N+1+i.val → v j = packedRows F i) ∧
      ∀ j, N+1+area m n ≤ j.val → v j = false := by sorry

theorem matrix_record {B : Type} [BitCircuit.Encoding B] {G : B → ReplyTable m n}
    {A : FlatSite m n (BitCircuit.width B) H}
    {V : Fin (n+1) → Circuit (BitCircuit.width B+(1+H))} (ha : SiteRule A)
    (h : ∀ z, SlotSpec A (BitCircuit.code z) (G z) V) :
    Records G ((List.range (n+1)).flatMap (fun i => V (item n i))) := by sorry

theorem replyTemp_zero {v : Bits (replyWidth k m n)}
    (hz : ∀ j, labelBits k+1+area m n ≤ j.val → v j = false) : ZeroOn (replyTemp k m n) v := by sorry

theorem wiring_row {p : Program N (m+1) t} {e : BankMap N m t (N+(1+H))}
    {f : Fin (m+1) → Bool} (he : p.eval x = f)
    (hi : e.input = left N (1+H)) (ht : ∀ j, N+1+area m n ≤ (e.temp j).val) :
    SlotRow (N:=N) (H:=H) n e.target x f (emitPlan (traceOf p e)) := by sorry

theorem ready_column {c : Chunks k (n+1) (m+1)} {i : ℕ} {P : SlotTable k m n}
    (h : ∀ j, SlotRule c i j (P j)) (z : Raw k) (j : Fin (n+1)) :
    SlotRow (N:=labelBits k) (H:=replyScratch k m n) n
      (fun l => replyCell k (m:=m) l j) (BitCircuit.code (A:=Raw k) z) (responsesAt c i z j) (slotGate j (P j)) := by sorry

theorem slot_spec {c : Chunks k (n+1) (m+1)} {i : ℕ} {P : SlotTable k m n}
    (h : ∀ j, SlotRule c i j (P j)) (z : Raw k) :
    SlotSpec (N:=labelBits k) (H:=replyScratch k m n) (m:=m) (n:=n)
      (fun l j => replyCell k l j) (BitCircuit.code (A:=Raw k) z) (responsesAt c i z)
      (fun j => slotGate j (P j)) := by sorry

theorem table_valid {c : Chunks k (n+1) (m+1)} {i : ℕ} {P : SlotTable k m n}
    (h : ∀ j, SlotRule c i j (P j)) : ReplyCorrect c i (slotTable P) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Chain Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Dense gate list with arbitrary ancillary widths in the individual group calls -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.PulseGrid
open Model Finset
open scoped Classical Real
variable {I α E : Type*} {n N : ℕ} {ε δ σ : ℝ}

open PulseCompact
variable [Fintype α] {m : ℕ} {W : α → ℕ} {maxPrice : ℝ}

def jointChain (B : Circuit m) (U : ∀ j, Circuit (W j)) (a : List α) (D : Circuit m) :=
  surround (extendCircuit (chain_base m W) B) (placedLayers m U) a
    (extendCircuit (chain_base m W) D)

theorem joint_price (B : Circuit m) (U : ∀ j, Circuit (W j)) (a : List α) (D : Circuit m)
    (hc : ∀ j, ((U j).length:ℝ) ≤ maxPrice) :
    ((jointChain B U a D).length:ℝ) ≤ B.length + a.length*maxPrice + D.length := by sorry

theorem joint_error (B : Circuit m) (U : ∀ j, Circuit (W j)) (a : List α) (D : Circuit m)
    (hW : ∀ j, m ≤ W j) (v : List α → I → Fin n → Space m) {x y : I → Fin n → Space m}
    (hB : CircuitBound B x (v []) δ)
    (h : ∀ (as : List α) (j : α),
      CoherentBound (fun i z => defect (U j) (hW j) (v as i z) (v (j::as) i z)) ε)
    (hD : CircuitBound D (v a) y σ) :
    CoherentBound (fun i z => defect (jointChain B U a D) (chain_base m W) (x i z) (y i z))
      (δ+a.length*ε+σ) := by sorry

theorem joint_bridge (B : Circuit m) (U : ∀ j, Circuit (W j)) (a : List α) (D : Circuit m)
    (hW : ∀ j, m ≤ W j) (v : List α → I → Fin n → Space m)
    {x w y : I → Fin n → Space m} {β : ℝ}
    (hB : CircuitBound B x (v []) δ)
    (h : ∀ (as : List α) (j : α),
      CoherentBound (fun i z => defect (U j) (hW j) (v as i z) (v (j::as) i z)) ε)
    (hw : CoherentBound (fun i z => v a i z - w i z) β) (hD : CircuitBound D w y σ) :
    CoherentBound (fun i z => defect (jointChain B U a D) (chain_base m W) (x i z) (y i z))
      (δ+a.length*ε+β+σ) := by sorry

theorem joint_reference (B : Circuit m) (U : ∀ j, Circuit (W j)) (a : List α)
    (hW : ∀ j, m ≤ W j) (v : List α → I → Fin n → Space m) (x y : I → Fin n → Space m)
    (hc : ∀ j, ((U j).length:ℝ) ≤ maxPrice)
    (hB : CircuitBound B x (v []) δ)
    (h : ∀ (as : List α) (j : α),
      CoherentBound (fun i z => defect (U j) (hW j) (v as i z) (v (j::as) i z)) ε)
    (hD : CircuitBound (dagger B) (v a) y δ) :
    let C := jointChain B U a (dagger B)
    let e := fun i => ∑ z, ‖defect C (chain_base m W) (x i z) (y i z)‖^2
    (C.length:ℝ) ≤ 2*(B.length:ℝ) + a.length*maxPrice ∧
      Summable e ∧ √(∑' i, e i) ≤ 2*δ+a.length*ε := by sorry

theorem joint_fin {g : ℕ} {W : Fin g → ℕ} (B : Circuit m) (U : ∀ j, Circuit (W j))
    (hW : ∀ j, m ≤ W j) (v : List (Fin g) → I → Fin n → Space m)
    (x w y : I → Fin n → Space m) {β : ℝ}
    (hc : ∀ j, ((U j).length:ℝ) ≤ maxPrice)
    (hB : CircuitBound B x (v []) δ)
    (h : ∀ (as : List (Fin g)) (j : Fin g),
      CoherentBound (fun i z => defect (U j) (hW j) (v as i z) (v (j::as) i z)) ε)
    (hw : CoherentBound (fun i z => v (univ : Finset (Fin g)).toList i z - w i z) β)
    (hD : CircuitBound (dagger B) w y δ) :
    let C := jointChain B U (univ : Finset (Fin g)).toList (dagger B)
    let e := fun i => ∑ z, ‖defect C (chain_base m W) (x i z) (y i z)‖^2
    (C.length:ℝ) ≤ 2*(B.length:ℝ) + g*maxPrice ∧
      Summable e ∧ √(∑' i, e i) ≤ 2*δ+g*ε+β := by sorry

end FourierSchur.PulseGrid

end
end

-- Small Uniform Slot TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Definition 2.1 for the rectangular response table from the two flat instruction lookups -/
set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

theorem wide_response (k m n : ℕ) : 3 ≤ replyWidth k m n := by sorry

variable {s r v : ℕ → ℕ}
theorem replyWidth_fast (hs : Fast s) (hr : Fast r) (hv : Fast v) :
    Fast (fun q => replyWidth (s q) (r q) (v q)) := by sorry

theorem replyCell_fast {l : ∀ q, Fin (r q+1)} {j : ∀ q, Fin (v q+1)}
    (hs : Fast s) (hv : Fast v) (hl : Fast (fun q => (l q).val))
    (hj : Fast (fun q => (j q).val)) :
    Fast (fun q => (replyCell (s q) (l q) (j q)).val) := by sorry

theorem selected_cell {f : ℕ → ℕ} (hf : Fast f) :
    Fast (fun z : ℕ => (item (f z.unpair.1) z.unpair.2).val) := by sorry

theorem slot_destination (j : Fin (n+1)) (p : ReplyProgram k m) (l : Fin (m+1)) :
    ((slotPlan j p).send.dst l).val = (replyCell k l j).val := by sorry

theorem slot_commands (j : Fin (n+1)) (p : ReplyProgram k m) :
    (slotPlan j p).cmds.length = pairNodes k m := by sorry

def targetCell (r t j l : ℕ) := labelBits r+1+(l*(t+1)+j)

theorem tap_location (j : Fin (n+1)) (p : ReplyProgram k m) (i : Fin (m+1)) :
    ((slotPlan j p).send.dst i).val = targetCell k n j.val i.val := by sorry

def SlotFast (j : ∀ q, Fin (v q+1)) (p : ∀ q, ReplyProgram (s q) (r q)) : Prop :=
  PlanFast (w:=fun q => replyWidth (s q) (r q) (v q)) (v:=r)
    (fun _ => wide_response _ _ _) (fun q => slotPlan (j q) (p q))

theorem uniform_slotGate {j : ∀ q, Fin (v q+1)} {p : ∀ q, ReplyProgram (s q) (r q)}
    (hs : Fast s) (hr : Fast r) (hv : Fast v)
    (hp : SlotFast j p) :
    Uniform parameters (fun q => replyWidth (s q) (r q) (v q))
      (fun q => slotGate (j q) (p q)) := by sorry

def TableFast (P : ∀ q, SlotTable (s q) (r q) (v q)) :=
  SlotFast (s:=fun z => s z.unpair.1) (r:=fun z => r z.unpair.1) (v:=fun z => v z.unpair.1)
    (fun z => item (v z.unpair.1) z.unpair.2)
    (fun z => P z.unpair.1 (item (v z.unpair.1) z.unpair.2))

theorem uniform_slotTable {P : ∀ q, SlotTable (s q) (r q) (v q)}
    (hs : Fast s) (hr : Fast r) (hv : Fast v) (hp : TableFast P) :
    Uniform parameters (fun q => replyWidth (s q) (r q) (v q))
      (fun q => slotTable (P q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Chain Guard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The transition from the guarded group product to the next physical prefix -/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseGrid
open Model Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}

theorem cells_contract (κ : ℕ) (p : Pulse g r) (v w : HaarPulse.Pulse.W k l g r) :
    ‖inBasisCells κ k l p v - inBasisCells κ k l p w‖ ≤ ‖v-w‖ := by sorry

theorem cells_coherent (κ : ℕ) (p : Pulse g r)
    (x y : I → Multi (Fin n) (HaarPulse.Pulse.W k l g r))
    (h : (Summable fun i => ‖x i - y i‖^2) ∧ √(∑' i, ‖x i - y i‖^2) ≤ ε) :
    CoherentBound (fun i z => inBasisCells κ k l p (x i z) - inBasisCells κ k l p (y i z)) ε := by sorry

def prefixCells (κ k l b : ℕ) (p : Pulse g r) (t : ℝ) (as : List (Fin g))
    (v : HaarPulse.Pulse.W k l g r) :=
  inBasisCells κ k l p (groupProduct (guardedBlock k l p b t) as v)

theorem guard_transition (κ : ℕ)
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero (g*r) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (hA : Real.exp (A+4*(a+1)) ≤ L) :
    let op := chosen r (chosen_count hg) dual
    let v := fun j i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t j
    let R := prefixCells κ k l (capacity r L c) (op (p h)) (t h) univ.toList
    CoherentBound (fun i z => R (v h i z) - inBasisCells κ k l (op (p h)) (v (h+1) i z))
      (2*Real.exp (-(A*L))) := by sorry

end FourierSchur.PulseGrid

end
end

-- Pulse Grid Chain Time
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A concatenation indexed by pulse time with one common clean workspace -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.PulseGrid
open Model Finset
open scoped Classical Real
variable {I α E : Type*} {n N : ℕ} {ε δ σ : ℝ}

open PulseCompact
variable {m h : ℕ} {W : ℕ → ℕ}

def timeList (N : ℕ) (U : ∀ j, Circuit (W j)) : (h : ℕ) → (∀ j < h, W j ≤ N) → Circuit N
  | 0, _ => []
  | h+1, hw => timeList N U h (fun j hj => hw j (Nat.lt_succ_of_lt hj)) ++
      extendCircuit (hw h (Nat.lt_succ_self _)) (U h)

theorem timeList_length (U : ∀ j, Circuit (W j)) (hw : ∀ j < h, W j ≤ N) :
    (timeList N U h hw).length = ∑ j ∈ range h, (U j).length := by sorry

theorem timeList_error (U : ∀ j, Circuit (W j)) (hw : ∀ j < h, W j ≤ N)
    (hm : m ≤ N) (hl : ∀ j < h, m ≤ W j) (v : ℕ → I → Fin n → Space m)
    (ε : ℕ → ℝ)
    (he : ∀ j (hj : j < h),
      CoherentBound (fun i z => defect (U j) (hl j hj) (v j i z) (v (j+1) i z)) (ε j)) :
    CoherentBound (fun i z => defect (timeList N U h hw) hm (v 0 i z) (v h i z))
      (∑ j ∈ range h, ε j) := by sorry

def trackWidth (m h : ℕ) (W : ℕ → ℕ) := max m ((range h).sup W)

theorem track_base (m h : ℕ) (W : ℕ → ℕ) : m ≤ trackWidth m h W := by sorry

theorem track_room (m h : ℕ) (W : ℕ → ℕ) (j : ℕ) (hj : j < h) :
    W j ≤ trackWidth m h W := by sorry

theorem track_width_le (W : ℕ → ℕ) (hm : m ≤ N) (hW : ∀ j < h, W j ≤ N) :
    trackWidth m h W ≤ N := by sorry

def timeCircuit (m h : ℕ) (U : ∀ j, Circuit (W j)) :=
  timeList (trackWidth m h W) U h (track_room m h W)

theorem time_price (m : ℕ) (U : ∀ j, Circuit (W j)) {P : ℝ}
    (hp : ∀ j < h, ((U j).length:ℝ) ≤ P) :
    ((timeCircuit m h U).length:ℝ) ≤ h * P := by sorry

theorem time_error (U : ∀ j, Circuit (W j)) (hl : ∀ j < h, m ≤ W j)
    (v : ℕ → I → Fin n → Space m)
    (he : ∀ j (hj : j < h),
      CoherentBound (fun i z => defect (U j) (hl j hj) (v j i z) (v (j+1) i z)) ε) :
    CoherentBound (fun i z => defect (timeCircuit m h U) (track_base m h W)
      (v 0 i z) (v h i z)) (h*ε) := by sorry

end FourierSchur.PulseGrid

end
end

-- Small Uniform Slot Family
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The actual fixed-size programs and their Bennett compilation at both path endpoints -/
set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

open SmallValid (Chunks Raw flagPrice)

theorem nodes_pos (k m : ℕ) : 0 < pairNodes k m := by sorry

theorem dummy_slot (k m : ℕ) : Nonempty (ReplyProgram k m) := by sorry

abbrev Programs := ∀ k, ℕ → SlotTable k (subRows k) (subCols k)
def ProgramsValid (P : Programs) : Prop :=
  ∀ k, ∀ hk : 0 < k, ∀ i j, SlotRule (blocksOf hk) i j (P k i j)

def ProgramsFast (P : Programs) : Prop :=
  TableFast (s:=fun z => z.unpair.1) (r:=fun z => subRows z.unpair.1)
    (v:=fun z => subCols z.unpair.1) (fun z => P z.unpair.1 z.unpair.2)

theorem programs_exist : ∃ P, ProgramsValid P := by sorry

def compilePairs (P : Programs) : QueryLists := fun k i => slotTable (P k i)

theorem compilePairs_valid {P : Programs} (h : ProgramsValid P) : QueryValid (compilePairs P) := by sorry

theorem compilePairs_uniform {P : Programs} (h : ProgramsFast P) : QueryGenerated (compilePairs P) := by sorry

def compiledFamily (R : LocalLists) (P : Programs) := withQueries R (compilePairs P)

theorem compiledFamily_exists : ∃ R P, LocalValid R ∧ ProgramsValid P ∧
    Correct (compiledFamily R P) ∧ Bounds (compiledFamily R P) := by sorry

theorem compiledFamily_uniform {R : LocalLists} {P : Programs} (h : LocalValid R)
    (hv : ProgramsValid P) (hp : LocalPrinted R) (hf : ProgramsFast P) :
    Uniform parameters work (assemble (compiledFamily R P)) ∧
    Uniform parameters work (fun q => dagger (assemble (compiledFamily R P) q)) ∧
    Bounds (compiledFamily R P) := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Chain Prepare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Encoded preparation, exact pulse schedules and contraction of endpoint errors -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseGrid
open Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature PaddedPhysical
open Model (run Circuit)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}
variable {y u : ℝ}

def samplePrepared (κ k l g r : ℕ) (d dual : Bool) (dist : Haar.Design (g*r))
    (x : States k l g r) (z : Fin dist.n) :=
  initialGrid κ k l g r d ((preparation k l g r dual dist x) z)

def traceLabels (L : ℕ) (dual : Bool) (y : ℝ) :=
  fun j => (backwards firstChoice (Pulse.reverseWord (schedule L dual y)) j).1

def traceTimes (L : ℕ) (dual : Bool) (y u : ℝ) :=
  times firstChoice (Pulse.reverseWord (schedule L dual y)) u

theorem traceTimes_bound (hL : 240 ≤ L) (hu : |u| ≤ ((L:ℝ)^(smallPower A a))⁻¹)
    (dual : Bool) (y : ℝ) (i : ℕ) :
    |traceTimes L dual y u i| ≤ duration L countPower := by sorry

theorem initial_contract (κ : ℕ) (d : Bool) (v w : HaarPulse.Pulse.W k l g r) :
    ‖initialGrid κ k l g r d v - initialGrid κ k l g r d w‖ ≤ ‖v-w‖ := by sorry

theorem initial_square (κ : ℕ) (d : Bool)
    (v w : Multi (Fin n) (HaarPulse.Pulse.W k l g r)) :
    ∑ z, ‖initialGrid κ k l g r d (v z) - initialGrid κ k l g r d (w z)‖^2 ≤ ‖v-w‖^2 := by sorry

theorem prepare_zero (κ : ℕ) (d dual : Bool) (dist : Haar.Design (g*r)) (x : States k l g r)
    (op : PulseChoice → Pulse g r) (p : ℕ → PulseChoice) (t : ℕ → ℝ) (z : Fin dist.n) :
    initialGrid κ k l g r d (pulseState (k:=k) (l:=l) (g:=g) (r:=r)
      dual dist x (op ∘ p) t 0 z) = samplePrepared κ k l g r d dual dist x z := by sorry

theorem prepared_last (dual : Bool) (dist : Haar.Design (g*r)) (x : States k l g r)
    (op : PulseChoice → Pulse g r) (L : ℕ) (y u : ℝ) :
    pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist x (op ∘ traceLabels L dual y)
      (traceTimes L dual y u) (schedule L dual y).length =
      Duhamel.evolve (E:=PaddedPhysical.Space k l g r dist.n) (flow k l dist.n op)
        (schedule L dual y) u (preparation k l g r dual dist x) := by sorry

end FourierSchur.PulseGrid

end
end

-- Pulse Grid Chain Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent composition of both changes of basis, all group calls and the overflow estimate -/
set_option autoImplicit false
set_option maxHeartbeats 3050000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseGrid
open Model Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}

abbrev basisWidth (κ k l g r : ℕ) := gridBits g r κ + pairBits k l g r

theorem prefix_empty (κ b : ℕ) (p : Pulse g r) (t : ℝ) (v : HaarPulse.Pulse.W k l g r) :
    prefixCells κ k l b p t [] v = inBasisCells κ k l p v := by sorry

theorem chain_schedule
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero (g*r) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h+1 ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h+1, |t i| ≤ duration L c)
    (hA : 0 < A) (he : Real.exp (A+4*(a+1)) ≤ L) (d : Bool)
    {W : Fin g → ℕ} (U : ∀ j, Circuit (W j)) {maxPrice : ℝ}
    (hc : ∀ j, ((U j).length:ℝ) ≤ maxPrice)
    (hW : ∀ j, basisWidth (2*clockDepth a A L c) k l g r ≤ W j)
    (hU : let κ := 2*clockDepth a A L c
          let op := chosen r (chosen_count hg) dual
          let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h
          let y := fun as i z => prefixCells κ k l (capacity r L c) (op (p h)) (t h) as (v i z)
          ∀ (as : List (Fin g)) (j : Fin g),
            CoherentBound (fun i z => defect (U j) (hW j) (y as i z) (y (j::as) i z)) ε) :
    let κ := 2*clockDepth a A L c
    let op := chosen r (chosen_count hg) dual
    let v := fun j i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t j
    let B := physicalStep κ k l (b:=bits L c D - Moments.groupBits K (bits L c D))
      (t:=Moments.groupBits K (bits L c D)) hg hr (p h) d
    let Q := jointChain B U (univ : Finset (Fin g)).toList (dagger B)
    let X := fun j i z => initialGrid κ k l g r d (v j i z)
    let e := fun i => ∑ z, ‖defect Q (chain_base (basisWidth κ k l g r) W)
      (X h i z) (X (h+1) i z)‖^2
    (Q.length:ℝ) ≤ 2*(B.length:ℝ) + g*maxPrice ∧
      Summable e ∧ √(∑' i, e i) ≤ 4*Real.exp (-(A*L)) + g*ε := by sorry

end FourierSchur.PulseGrid

end
end

-- Small Uniform Slot Data
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary access to the controls and final sources suffices for the physical program -/
set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

variable {w l t r : ℕ → ℕ}

def NANDFields (h : ∀ q, 3 ≤ w q) (e : ∀ q, BankMap (l q) (r q) (t q) (w q))
    (p : ∀ q, Program (l q) (r q+1) (t q)) : Prop :=
  TapFast (w:=fun z => w z.unpair.1) (fun z =>
    tapAt (h z.unpair.1) (traceOf (p z.unpair.1) (e z.unpair.1)).cmds z.unpair.2) ∧
  Fast (fun z : ℕ =>
    ((traceOf (p z.unpair.1) (e z.unpair.1)).send.src (item (r z.unpair.1) z.unpair.2)).val)

def writePositions (b : ∀ q, Fin (r q+1) → Fin (w q)) :=
  Fast (fun z : ℕ => (b z.unpair.1 (item (r z.unpair.1) z.unpair.2)).val)

theorem printer_fields {h : ∀ q, 3 ≤ w q} {e : ∀ q, BankMap (l q) (r q) (t q) (w q)}
    {p : ∀ q, Program (l q) (r q+1) (t q)}
    {b : ∀ q, Fin (r q+1) → Fin (w q)} (ht : Fast t)
    (hb : writePositions b) (he : ∀ q, (e q).target = b q) (hp : NANDFields h e p) :
    PlanFast h (fun q => traceOf (p q) (e q)) := by sorry

def replySources {s v : ℕ → ℕ} (j : ∀ q, Fin (v q+1)) (p : ∀ q, ReplyProgram (s q) (r q)) :=
  NANDFields (l:=fun q => labelBits (s q)) (r:=r) (t:=fun q => pairNodes (s q) (r q))
    (w:=fun q => replyWidth (s q) (r q) (v q)) (fun _ => wide_response _ _ _)
    (fun q => responseBank (s q) (r q) (j q)) p

variable {s v : ℕ → ℕ}
theorem destinations_fast {j : ∀ q, Fin (v q+1)}
    (hs : Fast s) (hr : Fast r) (hv : Fast v) (hj : Fast (fun q => (j q).val)) :
    writePositions (r:=r) (w:=fun q => replyWidth (s q) (r q) (v q))
      (fun q i => replyCell (s q) i (j q)) := by sorry

theorem from_sources {j : ∀ q, Fin (v q+1)} {p : ∀ q, ReplyProgram (s q) (r q)}
    (hs : Fast s) (hr : Fast r) (hv : Fast v) (hj : Fast (fun q => (j q).val))
    (hp : replySources j p) : SlotFast j p := by sorry

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Endpoint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent Gaussian preparation and reset at the endpoints of the physical circuit -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open Control (flat place)
open ShuffleLift (slot slot_run)
open ExactThree (ket zeroBits)

theorem left_run {b a : ℕ} (c : Circuit b) (v : Space b) (w : Space a) :
    Model.run (place (flat b a) c) (withSeed v w) = withSeed (Model.run c v) w := by sorry

theorem left_norm {b a : ℕ} (v v' : Space b) (w : Space a) :
    ‖withSeed v w - withSeed v' w‖ = ‖v-v'‖ * ‖w‖ := by sorry

def blank (κ k l g r : ℕ) (dual : Bool) (dist : Haar.Design (g*r)) (v : States k l g r)
    (z : Fin dist.n) :=
  withSeed (ket (zeroBits (gridBits g r κ)))
    (jointData k l g r (seededData dual dist v z))

def excite (κ k l : ℕ) (c : Circuit (gridBits g r κ)) :=
  place (flat (gridBits g r κ) (pairBits k l g r)) c

theorem excite_length (κ k l : ℕ) (c : Circuit (gridBits g r κ)) :
    (excite (g:=g) (r:=r) κ k l c).length = c.length := by sorry

theorem excite_at (κ : ℕ) (c : Circuit (gridBits g r κ)) (dual : Bool)
    (dist : Haar.Design (g*r)) (v : States k l g r) (z : Fin dist.n) :
    ‖Model.run (excite (g:=g) (r:=r) κ k l c) (blank κ k l g r dual dist v z) -
      samplePrepared κ k l g r false dual dist v z‖ =
      ‖Model.run c (ket (zeroBits _)) - bank κ g r‖ * ‖seededData dual dist v z‖ := by sorry

theorem seeded_mass (dual : Bool) {s : ℕ} (dist : Haar.Design s)
    (v : HaarPair.PairSpace k l s) :
    ∑ z, ‖seededData dual dist v z‖^2 = ‖v‖^2 := by sorry

theorem excite_reference {I : Type*} (κ : ℕ) (c : Circuit (gridBits g r κ)) (dual : Bool)
    (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) :
    CircuitBound (excite (g:=g) (r:=r) κ k l c)
      (fun i => blank κ k l g r dual dist (x i))
      (fun i => samplePrepared κ k l g r false dual dist (x i))
      ‖Model.run c (ket (zeroBits _)) - bank κ g r‖ := by sorry

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Pulse Grid Chain Orbit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One full scheduled word compared to the ideal quartic orbit in the encoded seed space -/
set_option autoImplicit false
set_option maxHeartbeats 910000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseGrid
open Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature PaddedPhysical
open Model (run Circuit)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}
variable {y u : ℝ}

theorem on_set_zero (T S : States k l g r →ₗ[ℂ] PaddedPhysical.Space k l g r n)
    (h : ∀ x, SetZero x → ‖x‖ = 1 → ‖T x - S x‖ ≤ ε)
    (x : States k l g r) (hx : SetZero x) :
    ‖T x - S x‖ ≤ ‖x‖ * ε := by sorry

theorem sample_linear_bound (κ : ℕ) (d : Bool)
    (T S : States k l g r →ₗ[ℂ] PaddedPhysical.Space k l g r n)
    (h : ∀ x, SetZero x → ‖x‖ = 1 → ‖T x - S x‖ ≤ ε)
    (x : I → States k l g r) (hx : ∀ i, SetZero (x i)) (hn : HasSum (fun i => ‖x i‖^2) 1)
    (hε : 0 ≤ ε) :
    CoherentBound (fun i z => initialGrid κ k l g r d (T (x i) z) -
      initialGrid κ k l g r d (S (x i) z)) ε := by sorry

theorem orbit_reference (κ : ℕ) (d : Bool) [NeZero g] [NeZero r]
    (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (hx : ∀ i, SetZero (x i)) (hn : HasSum (fun i => ‖x i‖^2) 1)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (y u : ℝ) (hu : |u| ≤ ((L:ℝ)^(smallPower A (a+1)))⁻¹) :
    let op := chosen r (chosen_count hg) dual
    let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i)
      (op ∘ traceLabels L dual y) (traceTimes L dual y u) (schedule L dual y).length
    CoherentBound (fun i z => initialGrid κ k l g r d (v i z) -
      samplePrepared κ k l g r d dual dist (orbit dual y (x i) (u^4)) z) (Real.exp (-A*L)) := by sorry

end FourierSchur.PulseGrid

end
end

-- Pulse Grid Chain Repeat
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reuse one physical word and its workspace for every subdivision -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseGrid
open Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature PaddedPhysical
open Model (run Circuit)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}
variable {y u : ℝ}

variable {N m : ℕ}

def repetition (U : Circuit N) : ℕ → Circuit N
  | 0 => []
  | j+1 => repetition U j ++ U

theorem repetition_length (U : Circuit N) (n : ℕ) :
    (repetition U n).length = n*U.length := by sorry

theorem repeat_reference (U : Circuit N) (hw : m ≤ N) (v : ℕ → I → Fin n → Model.Space m)
    (h : ℕ) (he : ∀ j, j < h →
      CoherentBound (fun i z => defect U hw (v j i z) (v (j+1) i z)) ε) :
    CoherentBound (fun i z => defect (repetition U h) hw (v 0 i z) (v h i z)) (h*ε) := by sorry

theorem seeded_repeat (κ : ℕ) (d dual : Bool) (dist : Haar.Design (g*r))
    (U : Circuit N) (hw : gridBits g r κ + pairBits k l g r ≤ N)
    (y : ℝ) (m : ℕ) (hm : 0 < m) (x : I → States k l g r)
    (hx : ∀ i, SetZero (x i)) (hn : HasSum (fun i => ‖x i‖^2) 1)
    (he : ∀ w : I → States k l g r, (∀ i, SetZero (w i)) →
      HasSum (fun i => ‖w i‖^2) 1 →
      CoherentBound (fun i z => defect U hw
        (samplePrepared κ k l g r d dual dist (w i) z)
        (samplePrepared κ k l g r d dual dist
          (orbit dual y (w i) (PaddedTime.scale y m ^ 4)) z)) ε) :
    CoherentBound (fun i z => defect (repetition U m) hw
      (samplePrepared κ k l g r d dual dist (x i) z)
      (samplePrepared κ k l g r d dual dist
        (QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y (x i)) z))
      (m*ε) := by sorry

end FourierSchur.PulseGrid

end
end

-- Pulse Grid Chain Track
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A whole sequence of physical pulses, including every return to the fixed grid basis -/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseGrid
open Model Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}

variable {b u : ℕ} {W : ℕ → Fin g → ℕ}

def timeBlock (κ k l : ℕ) (hg : g = 2^b) (hr : r = 2^u)
    (p : ℕ → PulseChoice) (d : Bool) (U : ∀ s j, Circuit (W s j)) (s : ℕ) :=
  let B := physicalStep κ k l hg hr (p s) d
  jointChain B (U s) (univ : Finset (Fin g)).toList (dagger B)

def track (κ k l h : ℕ) (hg : g = 2^b) (hr : r = 2^u)
    (p : ℕ → PulseChoice) (d : Bool) (U : ∀ s j, Circuit (W s j)) :=
  timeCircuit (basisWidth κ k l g r) h (timeBlock κ k l hg hr p d U)

theorem trackPad (κ k l g r h : ℕ) (W : ℕ → Fin g → ℕ) :
    basisWidth κ k l g r ≤ trackWidth (basisWidth κ k l g r) h
      (fun s => chainWidth (basisWidth κ k l g r) (W s)) := by sorry

def basisCharge (κ k l g r b : ℕ) :=
  max k l * (b+1) + 4*(g*r)*r * (κ^2+3*κ+2)

theorem physical_charge (κ k l : ℕ) (hg : g = 2^b) (hr : r = 2^u)
    (q : PulseChoice) (d : Bool) :
    (physicalStep κ k l hg hr q d).length ≤ basisCharge κ k l g r b := by sorry

theorem track_price (κ k l : ℕ) (hg : g = 2^b) (hr : r = 2^u)
    (p : ℕ → PulseChoice) (d : Bool) (U : ∀ s j, Circuit (W s j)) {P : ℝ}
    (hc : ∀ s < h, ∀ j, ((U s j).length:ℝ) ≤ P) :
    ((track κ k l h hg hr p d U).length:ℝ) ≤
      h*(2*(basisCharge κ k l g r b:ℝ) + g*P) := by sorry

theorem track_price_dense (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hd : 2^bits L c D ≤ K)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hA : 0 < A) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hk : k ≤ K) (hl : l ≤ K) (p : ℕ → PulseChoice) (d : Bool)
    (U : ∀ s j, Circuit (W s j)) {P : ℝ} (hc : ∀ s < h, ∀ j, ((U s j).length:ℝ) ≤ P) :
    let κ := 2*clockDepth a A L c
    let Q := track κ k l h (b:=bits L c D - Moments.groupBits K (bits L c D))
      (u:=Moments.groupBits K (bits L c D)) hg hr p d U
    (Q.length:ℝ) ≤ h*(2*K*clockFactor a A c*L + 64*K*(clockFactor a A c)^2*(L:ℝ)^2 + g*P) := by sorry

end FourierSchur.PulseGrid

end
end

-- Small Uniform Merge Layer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # An arithmetic address formula for all parallel comparators in the sparse lookup sort -/
set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

open Primitives (width Net sorter merger lastLayer width_pow)

def toRight (b d u : ℕ) : Bool :=
  if b = d then decide (u < b) else if u+d < 2*b then decide (u/d%2 = 1) else false

def toLeft (b d u : ℕ) : Bool :=
  if b = d then decide (b ≤ u) else if d ≤ u then decide (u/d%2 = 0) else false

def lookRight (b d i : ℕ) := toRight b d (i%(2*b))
def lookLeft (b d i : ℕ) := toLeft b d (i%(2*b))

def peer (b d i : ℕ) :=
  if lookRight b d i then i+d else if lookLeft b d i then i-d else i

theorem twice_quot (v d e : ℕ) (he : e < 2) : (2*v+e)/(2*d) = v/d := by sorry

theorem twice_rem (v d e : ℕ) (he : e < 2) : (2*v+e)%(2*d) = 2*(v%d)+e := by sorry

theorem twice_right (b d u e : ℕ) (he : e < 2) :
    toRight (2*b) (2*d) (2*u+e) = toRight b d u := by sorry

theorem twice_left (b d u e : ℕ) (he : e < 2) :
    toLeft (2*b) (2*d) (2*u+e) = toLeft b d u := by sorry

theorem enough_left {b d i : ℕ} (h : lookLeft b d i = true) : d ≤ i := by sorry

theorem enough_right {b d i : ℕ} (h : lookRight b d i = true) (hi : i < 2*b) : i+d < 2*b := by sorry

theorem peer_fits (b d i : ℕ) (hi : i < 2*b) : peer b d i < 2*b := by sorry

variable {α : Type*} [LinearOrder α]

def compareLayer (b d : ℕ) (x : ℕ → α) (i : ℕ) :=
  if lookRight b d i then min (x i) (x (i+d)) else
  if lookLeft b d i then max (x (i-d)) (x i) else x i

theorem layer_lane (b d e : ℕ) (he : e < 2) (x : ℕ → α) (i : ℕ) :
    compareLayer (2*b) (2*d) x (2*i+e) = compareLayer b d (fun t => x (2*t+e)) i := by sorry

theorem layer_translate (b d t : ℕ) (h : 2*b ∣ t) (x : ℕ → α) (i : ℕ) :
    compareLayer b d x (t+i) = compareLayer b d (fun j => x (t+j)) i := by sorry

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single precision for oscillator preparation, readout, and all schedule calls -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open HaarFinalParam GaussianPreparation
variable {K L c D b : ℕ} {A a : ℝ}

theorem prep_clock (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hA : 0 < A)
    (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D)) :
    prepError (clockDepth a A L c) g r ≤ Real.exp (-(A*L)) := by sorry

theorem prep_dense (hg : g = Moments.groupCount K b) (hr : r = Moments.groupSize K b)
    (hd : 2^b ≤ K) (p : ℕ) :
    prepPrice p g r ≤ 8*K * (3*1500^8 * (p+3)^9) := by sorry

theorem prep_cost (hg : g = Moments.groupCount K b) (hr : r = Moments.groupSize K b)
    (hd : 2^b ≤ K) (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hA : 0 < A) :
    (prepPrice (clockDepth a A L c) g r:ℝ) ≤
      24 * K * 1500^8 * (clockFactor a A c)^9 * (L:ℝ)^9 := by sorry

theorem endpoints {I : Type*}
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hA : 0 < A) (hD : (D:ℝ) ≤ Real.exp (a*L)) :
    let p := clockDepth a A L c
    let κ := 2*p
    ∃ C : Circuit (gridBits g r κ + pairBits k l g r),
      C.length ≤ prepPrice p g r ∧ (dagger C).length = C.length ∧
      ∀ (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r),
        HasSum (fun i => ‖x i‖^2) 1 →
        let y := fun i => blank κ k l g r dual dist (x i)
        let z := fun i => samplePrepared κ k l g r false dual dist (x i)
        CircuitBound C y z (Real.exp (-(A*L))) ∧
          CircuitBound (dagger C) z y (Real.exp (-(A*L))) := by sorry

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Original Alphabet Grid Wires
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The bitwise wire equivalence from the walk registers to the physical digital data -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open PulseRoutePlace
open Control (flat pack)
open BinaryQFT (number number_injective)
variable {s b : ℕ}

theorem letter_size (e : s = 2^b) : width (Fin (2*s)) = b+1 := by sorry

theorem number_letter (e : s = 2^b) (x : Bits (b+1)) :
    (OriginalAlphabet.letterIndex e x).val = number x := by sorry

theorem number_rename {m n : ℕ} (h : m = n) (x : Bits n) :
    number (x ∘ finCongr h) = number x := by sorry

theorem letter_wire (e : s = 2^b) (x : Bits (b+1)) (j : Fin (b+1)) :
    code (OriginalAlphabet.letterIndex e x) (finCongr (letter_size e).symm j) = x j := by sorry

def pairWire (k l : ℕ) (e : s = 2^b) :
    Fin (dataSize k l b) ≃ Fin (width (WordPair k l s)) :=
  (dataWires k l b).symm.trans ((Equiv.sigmaEquivProd _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (finCongr (letter_size e).symm)).trans
      ((Equiv.sumProdDistrib _ _ _).trans
        ((Equiv.sumCongr (loc (Fin k) _) (loc (Fin l) _)).trans finSumFinEquiv))))

theorem pair_wire_read (e : s = 2^b) (x : Bits (dataSize k l b)) :
    code (pairIndex k l e x) ∘ pairWire k l e = x := by sorry

theorem joint_transport (e : g*r = 2^b) (v : States k l g r) :
    PulseRoutePlace.transport (pairWire k l e) (pairEncode k l e v.val) = jointData k l g r v := by sorry

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Pulse Grid Chain Trajectory
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent seed trajectory with one clock and an arbitrary external reference -/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseGrid
open Model Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}

set_option maxHeartbeats 2600000

theorem track_reference
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero (g*r) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (hA : 0 < A) (he : Real.exp (A+4*(a+1)) ≤ L) (d : Bool)
    {W : ℕ → Fin g → ℕ} (U : ∀ s j, Circuit (W s j)) {maxPrice : ℝ}
    (hc : ∀ s < h, ∀ j, ((U s j).length:ℝ) ≤ maxPrice)
    (hW : ∀ s < h, ∀ j, basisWidth (2*clockDepth a A L c) k l g r ≤ W s j)
    (hU : let κ := 2*clockDepth a A L c
          let op := chosen r (chosen_count hg) dual
          let v := fun s i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t s
          ∀ s (hs : s < h),
            let y := fun as i z => prefixCells κ k l (capacity r L c) (op (p s)) (t s) as (v s i z)
            ∀ (as : List (Fin g)) (j : Fin g),
              CoherentBound (fun i z => defect (U s j) (hW s hs j) (y as i z) (y (j::as) i z)) ε) :
    let κ := 2*clockDepth a A L c
    let op := chosen r (chosen_count hg) dual
    let v := fun j i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t j
    let Q := track κ k l h (b:=bits L c D - Moments.groupBits K (bits L c D))
      (u:=Moments.groupBits K (bits L c D)) hg hr p d U
    let X := fun j i z => initialGrid κ k l g r d (v j i z)
    let e := fun i => ∑ z, ‖defect Q (trackPad κ k l g r h W) (X 0 i z) (X h i z)‖^2
    Summable e ∧ √(∑' i, e i) ≤ h*(4*Real.exp (-(A*L))+g*ε) := by sorry

end FourierSchur.PulseGrid

end
end

-- Small Uniform Merge Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Proof that the address formula realizes Batcher's full recursive merger -/
set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open Primitives (width Net sorter merger lastLayer width_pow)
variable {α : Type*} [LinearOrder α]

def mergeGrid : ℕ → ℕ → (ℕ → α) → ℕ → α
  | 0, d, x => compareLayer d d x
  | k+1, d, x => compareLayer (width (k+1)*d) d (mergeGrid k (2*d) x)

theorem mergeGrid_lane (k d e : ℕ) (he : e < 2) (x : ℕ → α) (i : ℕ) :
    mergeGrid k (2*d) x (2*i+e) = mergeGrid k d (fun t => x (2*t+e)) i := by sorry

theorem mergeGrid_translate (k d t : ℕ) (h : 2*(width k*d) ∣ t) (x : ℕ → α) (i : ℕ) :
    mergeGrid k d x (t+i) = mergeGrid k d (fun j => x (t+j)) i := by sorry

theorem last_stage (b : ℕ) (hb : 1 < b) {x y : ℕ → α}
    (h : ∀ i, i < 2*b → x i = y i) (i : ℕ) (hi : i < 2*b) :
    compareLayer b 1 x i = lastLayer b y i := by sorry

theorem mergeGrid_exact (k : ℕ) (x y : ℕ → α) (h : ∀ i, i < 2*width k → x i = y i)
    (i : ℕ) (hi : i < 2*width k) :
    mergeGrid k 1 x i = (merger k).run y i := by sorry

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent interleaving of the physical walk, sample register and arbitrary joint data -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open Control (flat pack pack_left pack_right pack_nest nest)
open GridFlagAux (turn pack_turn)
open ShuffleLift (slot slot_ket)
open PulseRoutePlace (transport_ket)
open NandCompiler (ket zeros expand)
variable {a b w m N M : ℕ}

def reorder (L : Layout N b a) (R : Layout M n m) (e : Fin b ≃ Fin n) (f : Fin a ≃ Fin m) :=
  L.symm.trans ((Equiv.sumCongr e f).trans R)

theorem reorder_bits (L : Layout N b a) (R : Layout M n m) (e : Fin b ≃ Fin n) (f : Fin a ≃ Fin m)
    (x : Bits b) (y : Bits a) :
    pack L y x ∘ (reorder L R e f).symm = pack R (y ∘ f.symm) (x ∘ e.symm) := by sorry

def exchanges (a w : ℕ) := (flat a w).symm.trans (turn (flat w a))

theorem exchange_bits (u : Bits a) (v : Bits w) :
    pack (flat a w) v u ∘ (exchanges a w).symm = pack (flat w a) u v := by sorry

def order (e : Fin b ≃ Fin m) (a w : ℕ) : Fin (b+a+w) ≃ Fin (a+(w+m)) :=
  reorder (nest (flat (b+a) w) (flat b a))
    (nest (turn (flat a (w+m))) (turn (flat w m))) e (exchanges a w)

theorem ordered_bits (e : Fin b ≃ Fin m) (u : Bits a) (v : Bits w) (x : Bits b) :
    pack (flat (b+a) w) v (pack (flat b a) u x) ∘ (order e a w).symm =
      pack (turn (flat a (w+m))) u (pack (turn (flat w m)) v (x ∘ e.symm)) := by sorry

theorem ordered_state (e : Fin b ≃ Fin m) (u : Bits a) (v : Bits w) (x : Space b) :
    PulseRoutePlace.transport (order e a w)
      (slot (flat (b+a) w) v (slot (flat b a) u x)) =
    slot (turn (flat a (w+m))) u (slot (turn (flat w m)) v (PulseRoutePlace.transport e x)) := by sorry

theorem prepend_zero (w : ℕ) (x : Space m) :
    withSeed (ket (zeros w)) x = slot (turn (flat w m)) (zeros w) x := by sorry

theorem joined_blank (κ : ℕ) (dual : Bool) (dist : Haar.Design (g*r))
    (e : g*r = 2^b) (key : Fin dist.n → Bits a) (v : States k l g r) :
    PulseRoutePlace.transport (order (pairWire k l e) a (gridBits g r κ))
      (clean _ (gridBits g r κ) (packets e key (seededData dual dist v))) =
      PulseCompact.join key (blank κ k l g r dual dist v) := by sorry

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Original Alphabet Grid Pad
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Zero extension of every original letter in the standard bit encoding -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open GridTensorCore (Wires)
open GridTensor (array merge)
open Control (pack flat)
open NandCompiler (zeros)
open BinaryQFT (number)
variable {j s b : ℕ}

abbrev Words (k l j : ℕ) := Word k j × Word l j
abbrev rawBits (k l j : ℕ) := width (Words k l j)

def rawWires (k l j : ℕ) :
    Wires (fun _ : Site k l => width (Fin j)) (rawBits k l j) :=
  (Equiv.sigmaEquivProd _ _).trans ((Equiv.sumProdDistrib _ _ _).trans
    ((Equiv.sumCongr (loc (Fin k) _) (loc (Fin l) _)).trans finSumFinEquiv))

theorem read_left (x : Words k l j) (i : Fin k) :
    GridTensorCore.read (rawWires k l j) (code x) (.inl i) = code (x.1 i) := by sorry

theorem read_right (x : Words k l j) (i : Fin l) :
    GridTensorCore.read (rawWires k l j) (code x) (.inr i) = code (x.2 i) := by sorry

abbrev extra (j b : ℕ) := b+1-width (Fin j)
abbrev zeroBitsCount (k l j b : ℕ) := width (Site k l → BitVec (extra j b))

theorem extra_eq (e : s = 2^b) (h : j ≤ s) : width (Fin j)+extra j b = b+1 := by sorry

def expandWires (k l : ℕ) (e : s = 2^b) (h : j ≤ s) :
    Fin (rawBits k l j + zeroBitsCount k l j b) ≃ Fin (dataSize k l b) :=
  (merge (rawWires k l j) (array (Site k l) (extra j b))).symm.trans
    ((Equiv.sigmaCongrRight (fun _ => finCongr (extra_eq e h))).trans (dataWires k l b))

theorem expand_read (e : s = 2^b) (h : j ≤ s)
    (x : Bits (rawBits k l j)) (i : Site k l) :
    GridTensorCore.read (dataWires k l b)
      (pack (flat _ _) (zeros _) x ∘ (expandWires k l e h).symm) i =
      pack (flat _ _) (zeros (extra j b)) (GridTensorCore.read (rawWires k l j) x i) ∘
        finCongr (extra_eq e h).symm := by sorry

theorem letter_expand (e : s = 2^b) (h : j ≤ s) (i : Fin j) :
    OriginalAlphabet.letterIndex e
      (pack (flat _ _) (zeros (extra j b)) (code i) ∘ finCongr (extra_eq e h).symm) =
        inside h i := by sorry

theorem expand_word (e : s = 2^b) (h : j ≤ s) (x : Words k l j) :
    pairIndex k l e (pack (flat _ _) (zeros _) (code x) ∘ (expandWires k l e h).symm) =
      pairWords k l (inside h) x := by sorry

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Pulse Grid Chain Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Shared precision covering every coefficient, grid change and guarded group -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseGrid
open Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature PaddedPhysical
open Model (run Circuit)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}
variable {y u : ℝ}

def quality (A a : ℝ) (c : ℕ) := A + c + (a+1) + 1

theorem quality_pos (hA : 0 < A) (ha : (power c:ℝ) ≤ a) : 0 < quality A a c := by sorry

theorem track_budget (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hh : h ≤ cap L c) (A : ℝ) :
    (h:ℝ) * (4*Real.exp (-(quality A a c*L)) + g*Real.exp (-(quality A a c*L))) ≤
      Real.exp (-A*L) := by sorry

end FourierSchur.PulseGrid

end
end

-- Small Uniform Grid Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A flat, stage-indexed sorting schedule with exactly the action of the lookup network -/
set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open Primitives (width Net sorter merger lastLayer width_pow)
variable {α : Type*} [LinearOrder α]

def sortedGrid : ℕ → (ℕ → α) → ℕ → α
  | 0, x => x
  | k+1, x => mergeGrid k 1 (sortedGrid k x)

theorem sortedGrid_translate (k t : ℕ) (h : width k ∣ t) (x : ℕ → α) (i : ℕ) :
    sortedGrid k x (t+i) = sortedGrid k (fun j => x (t+j)) i := by sorry

theorem sortedGrid_exact (k : ℕ) (x : ℕ → α) (i : ℕ) (hi : i < width k) :
    sortedGrid k x i = (sorter k).run x i := by sorry

def singleMerge (k d : ℕ) (x : ℕ → α) :=
  (List.range (k+1)).reverse.foldl
    (fun a j => compareLayer (width k*d) (width j*d) a) x

theorem singleMerge_eq (k d : ℕ) (x : ℕ → α) : singleMerge k d x = mergeGrid k d x := by sorry

def gridSort (k : ℕ) (x : ℕ → α) :=
  (List.range k).foldl (fun a j => singleMerge j 1 a) x

theorem gridSort_eq (k : ℕ) (x : ℕ → α) : gridSort k x = sortedGrid k x := by sorry

theorem gridSort_run (k : ℕ) (x : ℕ → α) (i : ℕ) (hi : i < width k) :
    gridSort k x i = (sorter k).run x i := by sorry

theorem gridSort_ordered (k : ℕ) (x : ℕ → α) (i j : ℕ) (hi : i ≤ j) (hj : j < width k) :
    gridSort k x i ≤ gridSort k x j := by sorry

theorem lookup_sort (m : ℕ) (x : ℕ → α) (i : ℕ) (hi : i < StableRouting.count m) :
    gridSort (SmallValid.bits m) x i = (StableRouting.network m).run x i := by sorry

end FourierSchur.SmallUniform

end
end
