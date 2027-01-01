import Reference.PulseCircuits.Masks
import Reference.AlphabetCircuits.HotControl
import Reference.SparsePulses.Resources
import Reference.SparsePulses.PlaceProgram
import Reference.AlphabetCircuits.BankOuter

-- Pulse Slot Variable Sites
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Apply the one-letter Walsh circuit at precisely the occupied sites.
The list of gates does not depend on the mask. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model NandCompiler BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open Control (place flat split_pack place_run pack)
open GridFlagAux (turn)
open scoped Classical Matrix
variable {p w k K d n : ℕ}

def selected (d : ℕ) (C : Circuit (width (Fin d))) (s : Bits K) (L : List (Fin K)) :=
  siteList d C (L.filter s)

def splitAt (K n : ℕ) := turn (flat (width (Bits K)) n)

def onBit (K : ℕ) (s : Bits (width (Bits K))) (i : Fin K) :=
  s (loc (Fin K) 1 (i,0))

theorem switch (i : Fin K) (C : Circuit n) :
    ∃ E : Circuit (width (Bits K)+n), E.length ≤ 22*C.length ∧
    ∀ (ψ : Space (width (Bits K)+n)) (s : Bits (width (Bits K))),
      Model.split (splitAt K n) (run E ψ) s =
        if onBit K s i then run C (Model.split (splitAt K n) ψ s)
        else Model.split (splitAt K n) ψ s := by sorry

theorem filtered (d : ℕ) (C : Circuit (width (Fin d))) (L : List (Fin K)) :
    let n := width (Tableaux.Word K d)
    ∃ E : Circuit (width (Bits K)+n), E.length ≤ L.length*(22*C.length) ∧
    ∀ (ψ : Space (width (Bits K)+n)) (s : Bits (width (Bits K))),
      Model.split (splitAt K n) (run E ψ) s =
        run (selected d C (onBit K s) L) (Model.split (splitAt K n) ψ s) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Witness
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Distinguishing the nonzero summands on the common wire set. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6900
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open scoped Classical
variable {K k l p w m B : ℕ} {a : Word p}

variable (c : Frame p w K k) (d : Frame p w K l)

def spectator (q : Requests p m) (t : Fin m) (B : ℕ) (i : KeyFor k l w a) :=
  code (d.fill i.1,c.rest q t B (exampleWord i))

theorem spectator_inj (q : Requests p m) (hu : Unique q) (t : Fin m)
    (ht : q t = some a) :
    Set.InjOn (spectator (a:=a) c d q t B) {i | used B i} := by sorry

theorem rest_stable (q : Requests p m) (hu : Unique q) (t : Fin m)
    (ht : q t = some a) (i : KeyFor k l w a) (u : Tableaux.Word i.2.1.card (2*2^w))
    (h : (if i.2.1.card ≤ B then none else some u) = i.2.2.2) :
    c.rest q t B (family a i.2.1 i.2.2.1.val u) = c.rest q t B (exampleWord i) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Matrix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Matrix entries on the complete input register, including inactive sites. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model NandCompiler BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open Control (place flat split_pack place_run pack)
open GridFlagAux (turn)
open scoped Classical Matrix
variable {p w k K d n : ℕ}

open HighestWeight

theorem mask_read (s : Bits K) : onBit K (code s) = s := by sorry

theorem selected_entry (C : Circuit (width (Fin d))) (s : Bits K)
    (x y : Tableaux.Word K d) :
    run (selected d C s (List.finRange K)) (ket (code x)) (code y) =
    ∏ i, (if s i then run C (ket (code (x i))) (code (y i))
          else ket (code (x i)) (code (y i))) := by sorry

def gated (K d : ℕ) (C : Circuit (width (Fin d)))
    (D : Circuit (width (Bits K)+width (Tableaux.Word K d))) :=
  ∀ (ψ : Space (width (Bits K)+width (Tableaux.Word K d))) (s : Bits (width (Bits K))),
    Model.split (splitAt K _) (run D ψ) s =
      run (selected d C (onBit K s) (List.finRange K)) (Model.split (splitAt K _) ψ s)

theorem gate (K d : ℕ) (C : Circuit (width (Fin d))) :
    ∃ D : Circuit (width (Bits K)+width (Tableaux.Word K d)), D.length ≤ K*(22*C.length) ∧ gated K d C D := by sorry

theorem gate_entry {C : Circuit (width (Fin d))} {D} (h : gated K d C D)
    (s t : Bits K) (x y : Tableaux.Word K d) :
    run D (ket (code (s,x))) (code (t,y)) =
      if t = s then ∏ i, (if s i then run C (ket (code (x i))) (code (y i))
        else ket (code (x i)) (code (y i))) else 0 := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
set_option maxRecDepth 7200
set_option maxHeartbeats 2600000
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic
open scoped Classical
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}
variable (c : Frame p w K k) (d : Frame p w K l)

def part (m : ℕ) (hk : k ≤ K) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Axis (2^p) (2^w) → ZMod (2^κ)) (x : Distribution k l (2^w) a)
    (i : KeyFor k l w a) : Slice K (2^widthN (K+m)) (2^w) κ τ :=
  ⟨i.2.1.card,mask_le hk i.2.1,(mask_le hk i.2.1).trans_lt (cap_count K m),
    register a dual y i.2.1.card v z,x i.1 i.2.1 i.2.2.1,i.2.2.2⟩

def routedInput (hk : k ≤ K) (q : Requests p m) (t : Fin m) (b : ℕ)
    (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Axis (2^p) (2^w) → ZMod (2^κ)) (x : Distribution k l (2^w) a) :=
  PulseCompact.join (spectator c d q t (b^2))
    (fun i => (part m hk dual y v z x i).start b (cap_letters w) (by positivity))

abbrev idleWidth (K p w m b : ℕ) (t : Fin m) :=
  width (Initial p w K × (Initial p w K × ((Fin m → Word (p+1+1)) ×
    (Fin K → Word (p+1) × Count (K+m) × Word (w+1)))) ×
    ({j : Fin m // j ≠ t} → Count (K+m) × (Fin (b^2) → Word (w+1))))

theorem routed_error (hk : k ≤ K) (q : Requests p m) (hq : PulseRoute.Unique q)
    (t : Fin m) (ht : q t = some a) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth K m b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Axis (2^p) (2^w) → ZMod (2^κ)) (x x' : Distribution k l (2^w) a) :
    let n := idleWidth K p w m b t
    let f := routedInput (a:=a) c d hk q t b dual y v z
    let L := width (Labels k l (2^p) (2^w))
    let g := assembled hr hb hk (address (k:=k) (l:=l) (r:=2^w) (a:=a)) dual y v z
    ‖defect (beside n V) (Nat.add_le_add_left e n) (f x) (f x')‖^2 =
      ‖defect (beside L U) (Nat.add_le_add_left h L) (g x) (g x')‖^2 := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Transfer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact transition amplitudes. The inactive sites enforce a Kronecker
delta, and the occupied sites give the power matrix in their original order. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model NandCompiler BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open Control (place flat split_pack place_run pack)
open GridFlagAux (turn)
open scoped Classical Matrix
variable {p w k K d n : ℕ}

open HighestWeight SiteWidth
variable {C : Circuit (width (CharAt p w))} {D : Circuit (width (Initial p w K))}
variable {U : Haar.Mat (2*(2^p*2^w))}

def Letter (C : Circuit (width (CharAt p w))) (U : Haar.Mat (2*(2^p*2^w))) :=
  ∀ x y : CharAt p w, run C (ket (code x)) (code y) = U y x

theorem transfer (hc : Letter (p:=p) (w:=w) C U) (h : gated K (2*(2^p*2^w)) C D)
    (s : Bits K) (z : Spare p w s) (u : Source p w (occupied s).card) (y : Source p w K) :
    run D (ket (code (s,live s z u))) (code (s,y)) =
      if (wordEquiv (occupied s) y).1 = z then
        powerMatrix (occupied s).card U (wordEquiv (occupied s) y).2 u else 0 := by sorry

theorem on_frame (c : Frame p w K k) (hc : Letter (p:=p) (w:=w) C U)
    (h : gated K (2*(2^p*2^w)) C D) (x y : Source p w k) :
    run D (ket (code (c.fill x))) (code (c.fill y)) = powerMatrix k U y x := by sorry

theorem in_frame (c : Frame p w K k) (hc : Letter (p:=p) (w:=w) C U)
    (h : gated K (2*(2^p*2^w)) C D) (x : Source p w k) (y : Initial p w K)
    (hy : run D (ket (code (c.fill x))) (code y) ≠ 0) :
    y ∈ Set.range c.fill := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
set_option maxRecDepth 7200
set_option maxHeartbeats 2600000
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail
open PulseRoutePlace
open scoped Classical
variable {K k l p w m b N κ τ M : ℕ}
variable (c : Frame p w K k) (d : Frame p w K l)

abbrev MetaAt (p w K m : ℕ) := Initial p w K × Meta (p+1) w K m
abbrev After (K p w b κ τ : ℕ) :=
  Full (ControlData p w κ τ) (Signals (2^w) κ τ) (Initial p w K)
    (MetaAt p w K (2^p)) (Cell K w (2^p) b) (2^p)

def payload (b : ℕ) (u : PairWords k l (2^p) (2^w)) :
    Payload (Initial p w K) (MetaAt p w K (2^p)) (Cell K w (2^p) b) (2^p) :=
  let o := c.out (allGroups p) (b^2) u.1
  (d.fill u.2,(o.1,o.2.1),o.2.2)

def batch (b : ℕ) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (x : GridAmplitudes k l p w κ) : Space (width (After K p w b κ τ)) :=
  ∑ z, PulseRoutePlace.physical (controls dual y v z) (spread (controls dual y v z)) (payload c d b) (x z)

def callOn (t : Word p) (e : rowWidth K (2^p) b w κ τ ≤ M) (V : Circuit M) :=
  placed (ControlData p w κ τ) (Signals (2^w) κ τ) (Initial p w K) (MetaAt p w K (2^p))
    (Cell K w (2^p) b) t e V

theorem call_length (t : Word p) (e : rowWidth K (2^p) b w κ τ ≤ M)
    (V : Circuit M) : (callOn (K:=K) (w:=w) (κ:=κ) (τ:=τ) (b:=b) t e V).length = V.length := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Arrange
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single reversible loading pass with masks and spare digits on the wires. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6900
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open scoped Classical
variable {K k l p w m B : ℕ} {a : Word p}

open RoutingCircuit NandCompiler

abbrev Pair (p w K : ℕ) := Initial p w K × Initial p w K
abbrev Before (K p w κ τ : ℕ) := ControlData p w κ τ × Pair p w K

variable {b κ τ : ℕ}

def staged (b : ℕ) (x : Before K p w κ τ) :=
  ((x.1,spread x.1),x.2.2,finish (b^2) (allGroups p,x.2.1))

def arrange (b : ℕ) (x : Before K p w κ τ) : After K p w b κ τ :=
  let a := staged b x
  (a.1,a.2.1,(a.2.2.1,a.2.2.2.1),a.2.2.2.2)

def outCost (p w K b : ℕ) :=
  2+(2+(preCost p w K + forwardCost (p+1) w K (2^p) (b^2)))

def inCost (p w K b : ℕ) :=
  reverseCost (p+1) w K (2^p) (b^2) + postCost p w K

def arrangeCost (K p w b κ τ : ℕ) :=
  192*(outCost p w K b + inCost p w K b) +
    3*(width (Before K p w κ τ)+width (After K p w b κ τ))

theorem arrange_forward (K p w b κ τ : ℕ) :
    From (fun x : Before K p w κ τ => x) (arrange b) (outCost p w K b) := by sorry

theorem arrange_backward (K p w b κ τ : ℕ) :
    From (arrange (K:=K) (p:=p) (w:=w) (κ:=κ) (τ:=τ) b) (fun x => x)
      (inCost p w K b) := by sorry

theorem arrange_circuit (K p w b κ τ : ℕ) :
    Reach (fun x : Before K p w κ τ => ket (code x))
      (fun x => ket (code (arrange b x))) (arrangeCost K p w b κ τ) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Loader
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Load a clock generated by the physical gate list. All initial states of
both complete registers use the very same gates. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit NandCompiler PulseCompact PulseRoute RoutingRecord RoutingCircuit
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail
open scoped Classical
variable {K p w b κ τ : ℕ} {Y : Type} [Encoding Y]

def reorder (F : Pair p w K → Y) : Prop :=
  Reach (fun i => ket (code (F i))) (fun i => ket (code i)) (width Y)

theorem ordered (K p w : ℕ) : reorder (fun i : Pair p w K => i) := by sorry

theorem reversed (K p w : ℕ) : reorder (fun i : Pair p w K => i.swap) := by sorry

def loadCost (Y : Type) [Encoding Y] (K p w b κ τ : ℕ) :=
  192*(2+0)+3*(width (Tape p w κ × Y)+width (Before K p w κ τ)) +
    arrangeCost K p w b κ τ

theorem load_ket (F : Pair p w K → Y) (h : reorder F)
    (b : ℕ) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (Q : Circuit (τ+2)) (hQ : Q.length ≤ 2*(τ+2))
    (hr : run Q (ket (zeros (τ+2))) = ket (code v)) :
    Reach (fun i : Cells p w κ × Pair p w K => ket (code (tapeOf i.1,F i.2)))
      (fun i => ket (code (arrange b (controls dual y v i.1,i.2))))
      (loadCost Y K p w b κ τ) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Carrier
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One input type for all positions and lengths. Both orientations
encode their data in exactly the same order before the loader. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

structure Bundle (p w K : ℕ) where
  k : ℕ
  l : ℕ
  c : Frame p w K k
  d : Frame p w K l
  state : W k l (2^p) (2^w)

def paired (c : Frame p w K k) (d : Frame p w K l) (i : Words k l p w) : Pair p w K :=
  (c.fill i.1,d.fill i.2)

def source (κ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (x : Bundle p w K) :=
  bare (paired x.c x.d) (wavesLeft (k:=x.k) (l:=x.l) (w:=w) κ hg dual y x.state)

theorem source_right (κ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (x : Bundle p w K) :
    source κ hg dual y x =
    bare (Prod.swap ∘ paired x.d x.c)
      (wavesRight (k:=x.k) (l:=x.l) (w:=w) κ hg dual y x.state) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every computational basis state of the full physical register can be
decoded. For each sector, the embedding is an isometry. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model NandCompiler BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open Control (place flat split_pack place_run pack)
open GridFlagAux (turn)
open scoped Classical Matrix
variable {p w k K d n : ℕ}

open HaarTail HaarLoops
variable {l : ℕ}

theorem pair_full (p w K : ℕ) : Function.Surjective (code (A:=Pair p w K)) := by sorry

theorem paired_inj (c : Frame p w K k) (f : Frame p w K l) :
    Function.Injective (paired c f) := by sorry

def registerPair (c : Frame p w K k) (f : Frame p w K l) (v : States k l (2^p) (2^w)) :
    Space (width (Pair p w K)) := ∑ i, v.val i • ket (code (paired c f i))

theorem register_at (c : Frame p w K k) (f : Frame p w K l) (v : States k l (2^p) (2^w))
    (i : Words k l p w) :
    registerPair c f v (code (paired c f i)) = v.val i := by sorry

theorem register_off (c : Frame p w K k) (f : Frame p w K l) (v : States k l (2^p) (2^w))
    (y : Pair p w K) (hy : y ∉ Set.range (paired c f)) :
    registerPair c f v (code y) = 0 := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Change
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both mask-controlled tensor powers realize precisely the letter matrices
on the two active words. This includes the zero-length summands. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model NandCompiler BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open Control (place flat split_pack place_run pack)
open GridFlagAux (turn)
open scoped Classical Matrix
variable {p w k K d n : ℕ}

open HighestWeight HaarTail HaarLoops
variable {l : ℕ}
variable {A B : Circuit (width (CharAt p w))}
variable {C D : Circuit (width (Initial p w K))}
variable {U V : Haar.Mat (2*(2^p*2^w))}

def both (C D : Circuit n) : Circuit (n+n) :=
  place (flat n n) C ++ place (turn (flat n n)) D

theorem both_entry (C D : Circuit (width (Initial p w K))) (x y : Pair p w K) :
    run (both C D) (ket (code x)) (code y) =
      run C (ket (code x.1)) (code y.1) * run D (ket (code x.2)) (code y.2) := by sorry

theorem change_pair (c : Frame p w K k) (f : Frame p w K l)
    (ha : Letter (p:=p) (w:=w) A U) (hb : Letter (p:=p) (w:=w) B V)
    (hc : gated K (2*(2^p*2^w)) A C) (hd : gated K (2*(2^p*2^w)) B D)
    (v : States k l (2^p) (2^w)) :
    run (both C D) (registerPair c f v) = registerPair c f (HaarPair.paired U V v) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Walsh
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reuse the same controlled letter gates before every choice of the
occupied sites, including an entirely inactive input. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open PulseGrid

def walshCost (K p : ℕ) (y : PulseChoice) := 22 * K * (if y.2.1 then p else 1)

theorem walsh (K p w : ℕ) (dual : Bool) (y : PulseChoice) :
    ∃ G : Circuit (width (Pair p w K)), G.length ≤ walshCost K p y ∧
      ∀ {k l : ℕ} (c : Frame p w K k) (f : Frame p w K l) (v : States k l (2^p) (2^w)),
        run G (registerPair c f v) =
          registerPair c f (routeBasis k l (chosen (2^w) ⟨p,rfl⟩ dual y) v) := by sorry

end FourierSchur.PulseSlot.Variable

end
end
