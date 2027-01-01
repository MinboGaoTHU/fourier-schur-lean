import Reference.AlphabetCircuits.DensePair
import Reference.RowOperations.RowRecursionPathRead
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.CircuitPrimitives.SmallQFTLog
import Reference.Interactions.NextTracePlan
import Reference.Interactions.WindowMarks
import Reference.AlphabetCircuits.GridRequestTM
import Reference.Gaussian.StatePreparation
import Reference.PulseCircuits.CircuitPrinterCells
import Reference.Encodings.RectCreateRoute
import Reference.PulseCircuits.VisitPayment
import Reference.PulseCircuits.RegisterLoadingCut
import Reference.RowOperations.RowRecursionPrintJoin
import Reference.RowOperations.RowExtensionStop
import Reference.AlphabetCircuits.RankScan
import Reference.ExteriorPowers.WireOperations
import Reference.Uniformity.Program
import Reference.RowOperations.RowExtensionPrinterChain
set_option Elab.async true

-- Main Swap Path
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Keep literal gate intervals when opening basis-call and swap labels.
A route supplies each embedding, conjugation and adjoint in order. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.MainSwap.Direct
open Model QueryPhysical
variable {k n m s b g : ℕ} {U : Circuit n} {lib : Library} {l : List ℕ}

inductive Route (k : ℕ) : ℕ → Type
  | start : Route k k
  | inverse {n : ℕ} (r : Route k n) : Route k n
  | conj {n : ℕ} (r : Route k n) : Route k n
  | push {n m a : ℕ} (r : Route k m) (e : Layout n m a) : Route k n

namespace Route

noncomputable def apply : {n : ℕ} → Route k n → Circuit k → Circuit n
  | _, .start, c => c
  | _, .inverse r, c => dagger (r.apply c)
  | _, .conj r, c => (r.apply c).map QuerySegmentsConjugate.gate
  | _, .push r e, c => Control.place e (r.apply c)

noncomputable def reverse : {n : ℕ} → Route k n → Bool
  | _, .start => false
  | _, .inverse r => !r.reverse
  | _, .conj r => r.reverse
  | _, .push r _ => r.reverse

noncomputable def compose (r : Route k m) : {n : ℕ} → Route m n → Route k n
  | _, .start => r
  | _, .inverse p => .inverse (r.compose p)
  | _, .conj p => .conj (r.compose p)
  | _, .push p e => .push (r.compose p) e

theorem apply_compose (r : Route k m) (p : Route m n) (c : Circuit k) :
    (r.compose p).apply c = p.apply (r.apply c) := by sorry

theorem length (r : Route k n) (c : Circuit k) : (r.apply c).length = c.length := by sorry

theorem append (r : Route k n) (c d : Circuit k) :
    r.apply (c++d) = if r.reverse then r.apply d ++ r.apply c else r.apply c ++ r.apply d := by sorry

theorem inside (r : Route k n) {c d : Circuit k}
    (h : ∃ x y : Circuit k, c = x ++ d ++ y) :
    ∃ x y : Circuit n, r.apply c = x ++ r.apply d ++ y := by sorry

theorem billed (r : Route k n) {c : Circuit k} (hc : lib k b c) :
    Extended lib n b (r.apply c) := by sorry

end Route

theorem locate (h : Extended lib n b U) :
    ∃ k : ℕ, ∃ c : Circuit k, ∃ r : Route k n, lib k b c ∧ U = r.apply c := by sorry

inductive Piece (n : ℕ)
  | plain (c : Circuit n)
  | copy (b : ℕ) {k : ℕ} (c : Circuit k) (r : Route k n)

namespace Piece
def gates : Piece n → Circuit n
  | .plain c => c
  | .copy _ c r => r.apply c

def valid (lib : Library) : Piece n → Prop
  | .plain _ => True
  | .copy b c _ => lib _ b c

def cost : Piece n → ℕ
  | .plain c => c.length
  | .copy _ _ _ => 0

def key : Piece n → List ℕ
  | .plain _ => []
  | .copy b _ _ => [b]

theorem billing {v : Piece n} (h : v.valid lib) :
    Billed (Extended lib) v.gates v.cost v.key := by sorry

end Piece

def Outline (lib : Library) (U : Circuit n) (g : ℕ) (l : List ℕ) (s : List (Piece n)) :=
  U = s.flatMap Piece.gates ∧ g = (s.map Piece.cost).sum ∧
  l = s.flatMap Piece.key ∧ ∀ v ∈ s, v.valid lib

theorem trace (h : Billed (Extended lib) U g l) : ∃ s, Outline lib U g l s := by sorry

theorem Outline.bill {s : List (Piece n)} (h : Outline lib U g l s) :
    Billed (Extended lib) U g l := by sorry

theorem Outline.interval {s : List (Piece n)} (h : Outline lib U g l s) (hb : b ∈ l) :
    ∃ k : ℕ, ∃ c : Circuit k, ∃ r : Route k n, lib k b c ∧
      ∃ x y : Circuit n, U = x ++ r.apply c ++ y := by sorry

theorem physical (h : Billed (Extended lib) U g l) (hb : b ∈ l) :
    ∃ k : ℕ, ∃ c : Circuit k, ∃ r : Route k n, lib k b c ∧
      ∃ x y : Circuit n, U = x ++ r.apply c ++ y := by sorry

end FourierSchur.MainSwap.Direct

end
end

-- Main Swap Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Normalize an arbitrarily nested route to one pair of orientation
bits and one map on the active wires. Inactive wires retain their
literal order inside each Lean gate. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap.Direct.Route
open Model QuerySegmentsConjugate
variable {k n a : ℕ}

noncomputable def index : {n : ℕ} → Route k n → Fin k → Fin n
  | _, .start, i => i
  | _, .inverse r, i => r.index i
  | _, .conj r, i => r.index i
  | _, .push r e, i => e (.inl (r.index i))

noncomputable def idle : {n : ℕ} → Route k n → ℕ → ℕ
  | _, .start, b => b
  | _, .inverse r, b => r.idle b
  | _, .conj r, b => r.idle b
  | _, @Route.push _ _ _ t r _, b => r.idle b + t

noncomputable def weave (b : ℕ) (L : Layout k a b) :
    {n : ℕ} → (r : Route k n) → Layout n a (r.idle b)
  | _, .start => L
  | _, .inverse r => weave b L r
  | _, .conj r => weave b L r
  | _, .push r e => Control.nest e (weave b L r)

theorem active {b : ℕ} (r : Route k n) (L : Layout k a b) (j : Fin a) :
    r.weave b L (.inl j) = r.index (L (.inl j)) := by sorry

def expand (r : Route k n) (g : Gate k) : Gate n :=
  ⟨g.active,g.arity,r.idle g.inactive,r.weave g.inactive g.wires,g.U⟩

noncomputable def mirroredBit : {n : ℕ} → Route k n → Bool
  | _, .start => false
  | _, .inverse r => r.mirroredBit
  | _, .conj r => !r.mirroredBit
  | _, .push r _ => r.mirroredBit

def variant (c : Circuit k) (star rev : Bool) : Circuit k :=
  let f := if star then c.map gate else c
  if rev then dagger f else f

theorem reflection (U : UnitaryOn k) : mirrored (mirrored U) = U := by sorry

theorem gate_twice (g : Gate k) : gate (gate g) = g := by sorry

theorem gate_dagger (g : Gate k) : gate (Gate.dagger g) = Gate.dagger (gate g) := by sorry

theorem inverse_variant (c : Circuit k) (u v : Bool) :
    dagger (variant c u v) = variant c u (!v) := by sorry

theorem variant_conj (c : Circuit k) (u v : Bool) :
    (variant c u v).map gate = variant c (!u) v := by sorry

theorem expand_dagger (r : Route k n) (c : Circuit k) :
    dagger (c.map r.expand) = (dagger c).map r.expand := by sorry

theorem expand_conj (r : Route k n) (c : Circuit k) :
    (c.map r.expand).map gate = (c.map gate).map r.expand := by sorry

theorem normalized (r : Route k n) (c : Circuit k) :
    r.apply c = (variant c r.mirroredBit r.reverse).map r.expand := by sorry

end FourierSchur.MainSwap.Direct.Route

end
end

-- Main Physical Child
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A concrete supplier of the residual encoder of Algorithm 5.2.
Convert both capacities through the exact same row streams.
The additional rectangular Fourier call belongs to the child. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.MainPhysical
open Model NandCompiler RectShift CutWidthProjection
open RowRecursionPath (pack fee Item)
open RowRecursionBoundary (fit path decode_one price)
open RowRecursionChild (cap Encoder)
open AppendPort (label)
open RowRecursionPrice (tolerance)
open GateBounds (narrow)
variable {M d v N L : ℕ}

def transferFee (N d v : ℕ) : ℝ :=
  (fee (d*v) N d : ℝ) + (fee (d*v) (d*v) d : ℝ)

theorem resize_paths (hd : 2 ≤ d) (hv : 1 ≤ v) (hn : N ≤ d*v) :
    Move (fun q : Inputs N d v => ket (RectEncoder.input (label q)))
      (fun q => ket (path q)) (transferFee N d v) 0 := by sorry

def childFee (M d v L : ℕ) (g C : ℝ) (c : ℕ) :=
  transferFee (cap M d v) d v +
    ((price (cap M d v) (d*v) d:ℝ) + (3*g+C*(d*v:ℕ)*(L:ℝ)^c))

theorem child_device (A B : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {M d v L : ℕ} {g : ℝ}, 2 ≤ d → 1 ≤ v →
      1 ≤ (L:ℝ) → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) →
      (narrow Main.data (d*v) v).has g (tolerance A L/80) →
      ∀ hp : 1 ≤ d, Encoder M d v hp (childFee M d v L g C c) (tolerance A L) := by sorry

end FourierSchur.MainPhysical

end
end

-- Main Swap Route Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Print exact, nested layouts with one wire-address pass. Only the
two orientation bits and the final active addresses must be computed.
No description of an exponentially large permutation is requested. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.MainSwap.Direct.Route
open Model Model.Generation
open Computability EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallUniform (binary_k reroute reroute_fast)
open TMPlaceCore (fast_unsigned)
open TMAdjointGate (Entry)
open TMList (Rows)
open SKInput (Slot)
open SmallEraseTM (parameters)
open InteractionLayerNext (Printed)
variable {n N : ℕ}

theorem index_wire (L : Route n N) (f : ℕ → ℕ) (hf : ∀ i : Fin n, (L.index i).val = f i.val)
    (g : Gate n) (a : ℕ) (ha : a < g.active) :
    TMParse.wire (expand L g) a = f (TMParse.wire g a) := by sorry

theorem record_on (L : Route n N) (f : ℕ → ℕ) (hf : ∀ i : Fin n, (L.index i).val = f i.val)
    (s : Slot n) (p : ℕ) :
    Describes p (expand L s.g) (reroute f (TMAdjoint.packet s p)) := by sorry

theorem list_on (L : Route n N) (f : ℕ → ℕ) (hf : ∀ i : Fin n, (L.index i).val = f i.val)
    (S : List (Slot n)) (p : ℕ) :
    List.Forall₂ (Describes p) ((S.map Slot.g).map (expand L))
      ((TMAdjoint.rows S p).2.vals.map (reroute f)) := by sorry

variable {ι α : Type} {params : Encoding ι Bool}
  {w u : ι → ℕ} {C : ∀ i, Circuit (w i)}

theorem uniform_expand [Data α] (hC : Generation.Uniform params w C) (L : ∀ i, Route (w i) (u i))
    (param : ι → α) (f : α → ℕ → ℕ) (hf : Fast (fun z : α × ℕ => f z.1 z.2))
    (he : ∀ i j, ((L i).index j).val = f (param i) j.val)
    (hu : Writes (charge params C) (query params) (fun q => unsigned (u q.1)))
    (hp : Writes (charge params C) (query params) (fun q => code (param q.1))) :
    Generation.Uniform params u (fun i => (C i).map (expand (L i))) := by sorry

theorem variant_printed {U : ℕ → Σ n, Circuit n} {c b : ℕ → Bool}
    (hu : Printed U) (hc : Fast c) (hb : Fast b) :
    Printed (fun i => ⟨(U i).1,variant (U i).2 (c i) (b i)⟩) := by sorry

theorem print {U : ℕ → Σ n, Circuit n} {m : ℕ → ℕ}
    (hu : Printed U) (hm : Fast m)
    (r : ∀ i, Route (U i).1 (m i)) (f : ℕ → ℕ → ℕ)
    (hf : Fast (fun z : ℕ × ℕ => f z.1 z.2))
    (he : ∀ i j, ((r i).index j).val = f i j.val)
    (hc : Fast (fun z => (r z).mirroredBit))
    (hb : Fast (fun z => (r z).reverse)) :
    Printed (fun i => ⟨m i,(r i).apply (U i).2⟩) := by sorry

end FourierSchur.MainSwap.Direct.Route

end
end

-- Recursive Compiler Motion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Composition allowing the middle, width-projected vector to be a
strict contraction. Bounds are on the entire padded state. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RecursiveCompiler
open Model SmallUniform InteractionLayerNext EffectiveLibraryBits
open scoped Classical
variable {n m k N P : ℕ} {x : Space n} {y : Space m} {z : Space k} {ε δ : ℝ}
    {c d : Σ n, Circuit n}

def Maps (c : Σ n, Circuit n) (x : Space n) (y : Space m) (ε : ℝ) : Prop :=
  ∃ h : n ≤ c.1, ∃ h' : m ≤ c.1, ‖run c.2 (ReachPad h x) - ReachPad h' y‖ ≤ ε

theorem Maps.reverse (h : Maps c x y ε) : Maps (Rows.directed c true) y x ε := by sorry

theorem Maps.seq (h : Maps c x y ε) (h' : Maps d y z δ) :
    Maps (chain c d) x z (ε+δ) := by sorry

theorem Maps.weaken (h : Maps c x y ε) (hle : ε ≤ δ) : Maps c x y δ := by sorry

def leave (p : ℕ) (c : Σ n, Circuit n) : Σ n, Circuit n :=
  ⟨p+c.1,SchurControl.carry p c.2⟩

theorem leave_length (p : ℕ) (c : Σ n, Circuit n) :
    (leave p c).2.length = c.2.length := by sorry

theorem leave_printed {U : ℕ → Σ n, Circuit n} {p : ℕ → ℕ} (hp : Fast p) (hc : Printed U) :
    Printed (fun q => leave (p q) (U q)) := by sorry

theorem leave_action {X I : Type} [Fintype I] {f : X → Space n} {g : X → Space m}
    (h : PortAction c.2 f g ε) (he : 0 ≤ ε)
    (a : I → ℂ) (q : I → X) (k : I → Bits P) :
    let u := ∑ i, a i • RectShift.front (k i) (f (q i))
    let v := ∑ i, a i • RectShift.front (k i) (g (q i))
    Maps (leave P c) u v (ε*‖u‖) := by sorry

end FourierSchur.RecursiveCompiler

namespace FourierSchur.RecursiveCompiler.Erase
open Model NandCompiler SmallUniform EffectiveLibraryBits
open RectShift (front front_ket)
open RectMiddle (front_sum front_smul)
open InteractionLayerNext (Printed)
variable {p n : ℕ}

def taps (p n : ℕ) : ℕ → ℕ :=
  joinAt (n+p) (joinAt n (fun i => p+i) id) (fun i => p+n+i)

theorem safe (p n : ℕ) : Accepts (p+n+1+2) (n+p+1) (taps p n) := by sorry

def rule (p n : ℕ) := tapRule (safe p n)
theorem read (z : Bits p) (x : Bits n) (a : Bits 1) :
    (rule p n).Maps (join (join z x) a) (join (join x z) a) := by sorry

def room (p n : ℕ) := p+n+1+(n+p+1)+3
theorem capacity (p n : ℕ) : p+n+1+(n+p+1)+2 < room p n := by sorry

abbrev gate (p n : ℕ) : Σ k, Circuit k := ⟨room p n,
  wireBridge (rule p n) (rule n p) (Nat.succ_pos _) (Nat.succ_pos _) (capacity p n)⟩

theorem fee (p n : ℕ) : (gate p n).2.length+6*(gate p n).1 ≤ 81+15*(p+n) := by sorry

theorem swap (z : Bits p) (x : Bits n) (hi : p+n ≤ room p n) (ho : n+p ≤ room p n) :
    run (gate p n).2 (ReachPad hi (ket (join z x))) = ReachPad ho (ket (join x z)) := by sorry

theorem remove (p : ℕ) (x : Space n) :
    Maps (gate p n) (front (zeros p) x) x 0 := by sorry

section
variable {P N : ℕ → ℕ}
theorem taps_fast (p : Fast P) (n : Fast N) : TableBits (fun q => taps (P q) (N q)) := by sorry

theorem binary (p : Fast P) (n : Fast N) : Printed (fun q => gate (P q) (N q)) := by sorry

end
end FourierSchur.RecursiveCompiler.Erase

end
end

-- Recursive Compiler Head
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An exact transformation of the header in front of an arbitrary
entangled payload. Two explicit generated swaps free its work wires. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler
open Model InteractionLayerNext SmallUniform EffectiveLibraryBits
open NandCompiler (ket join)
open RectShift (front front_ket)
open RectMiddle (front_sum front_smul)
variable {p n m : ℕ} {q : Σ j, Circuit j} {x y : Bits p} {a b : Space n}

theorem Maps.exact_run (h : Maps q a b 0) (i : n ≤ q.1) :
    run q.2 (ReachPad i a) = ReachPad i b := by sorry

theorem stick (x : Bits p) (n : ℕ) :
    PortAction (Erase.gate p n).2 (fun z : Bits n => front x (ket z))
      (fun z => front z (ket x)) 0 := by sorry

def onHead (p n : ℕ) (c : Σ j, Circuit j) :=
  chain (Erase.gate p n) (chain (leave n c) (Erase.gate n p))

theorem onHead_fits (p n : ℕ) (q : Σ j, Circuit j) : p+n ≤ (onHead p n q).1 := by sorry

theorem onHead_run (hq : p ≤ q.1) (e : run q.2 (ReachPad hq (ket x)) = ReachPad hq (ket y))
    (v : Space n) :
    run (onHead p n q).2 (ReachPad (onHead_fits p n q) (front x v)) =
      ReachPad (onHead_fits p n q) (front y v) := by sorry

theorem onHead_fee (p n : ℕ) (q : Σ j, Circuit j) :
    (onHead p n q).2.length+6*(onHead p n q).1 ≤
      q.2.length+6*q.1 + 2*(81+15*(p+n)) + 6*n := by sorry

theorem onHead_printed {P N : ℕ → ℕ} {U : ℕ → Σ j, Circuit j}
    (hp : Fast P) (hn : Fast N) (hu : Printed U) :
    Printed (fun q => onHead (P q) (N q) (U q)) := by sorry

end FourierSchur.RecursiveCompiler

end
end

-- Recursive Compiler Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Split off an entire child of a printed gate sequence, including
its width, arm orientations, physical wire map and ordinary cost.
Both residual gate generators work without reading the child gates. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6300
noncomputable section
namespace FourierSchur.RecursiveCompiler
open Model Model.Generation QueryPhysical EffectiveLibraryBits SmallUniform
open InteractionLayerNext (Printed chain)
open SmallEraseTM (parameters)
open MainSwap.Direct (Route)
abbrev Program := ℕ → Σ n, Circuit n

structure Located (E U : Program) (inv : Bool) where
  pre : ∀ i, Circuit (U i).1
  post : ∀ i, Circuit (U i).1
  route : ∀ i, Route (E i).1 (U i).1
  offset : ℕ → ℕ
  width : Fast (fun i => (U i).1)
  ordinary₁ : Uniform parameters _ pre
  ordinary₂ : Uniform parameters _ post
  addr : Fast offset
  wire : ∀ i j, ((route i).index j).val = offset i+j.val
  real : ∀ i, (route i).mirroredBit = false
  sign : ∀ i, (route i).reverse = inv
  eq : ∀ i, (U i).2 = pre i ++ (route i).apply (E i).2 ++ post i

namespace Located
variable {E U V : Program} {b : Bool} {p f : ℕ → ℕ}

def at_root (h : Fast (fun i => (E i).1)) : Located E E false where
  pre := fun _ => []
  post := fun _ => []
  route := fun _ => Route.start
  offset := fun _ => 0
  width := h
  ordinary₁ := InteractionLayerNext.print_nil h
  ordinary₂ := InteractionLayerNext.print_nil h
  addr := fast_const _
  wire := by intro i j; exact (Nat.zero_add _).symm
  real := fun _ => rfl
  sign := fun _ => rfl
  eq := by intro i; simp [Route.apply]

def after (r : Located E U b) (h : Printed V) :
    Located E (fun i => chain (U i) (V i)) b where
  pre := fun i => widen (le_max_left _ _) (r.pre i)
  post := fun i => widen (le_max_left _ _) (r.post i) ++ widen (le_max_right _ _) (V i).2
  route := fun i => .push (r.route i) (widenLayout (le_max_left _ _))
  offset := r.offset
  width := max_fast r.width h.1
  ordinary₁ := widen_uniform r.ordinary₁ (max_fast r.width h.1) (fun _ => le_max_left _ _)
  ordinary₂ := TMAdjoint.uniform_append
    (widen_uniform r.ordinary₂ (max_fast r.width h.1) (fun _ => le_max_left _ _))
    (widen_uniform h.2.1 (max_fast r.width h.1) (fun _ => le_max_right _ _))
  addr := r.addr
  wire := r.wire
  real := r.real
  sign := r.sign
  eq := by
    intro i
    simp only [chain,r.eq i,widen,Control.place,List.map_append,Route.apply,List.append_assoc]
    exact (List.append_assoc _ _ _).symm

def before (r : Located E U b) (h : Printed V) :
    Located E (fun i => chain (V i) (U i)) b where
  pre := fun i => widen (le_max_left _ _) (V i).2 ++ widen (le_max_right _ _) (r.pre i)
  post := fun i => widen (le_max_right _ _) (r.post i)
  route := fun i => .push (r.route i) (widenLayout (le_max_right _ _))
  offset := r.offset
  width := max_fast h.1 r.width
  ordinary₁ := TMAdjoint.uniform_append
    (widen_uniform h.2.1 (max_fast h.1 r.width) (fun _ => le_max_left _ _))
    (widen_uniform r.ordinary₁ (max_fast h.1 r.width) (fun _ => le_max_right _ _))
  ordinary₂ := widen_uniform r.ordinary₂ (max_fast h.1 r.width) (fun _ => le_max_right _ _)
  addr := r.addr
  wire := r.wire
  real := r.real
  sign := r.sign
  eq := by
    intro i
    simp only [chain,r.eq i,widen,Control.place,List.map_append,Route.apply,List.append_assoc]
    erw [List.append_assoc,List.append_assoc]

def carry (r : Located E U b) (hp : Fast p) : Located E (fun i => leave (p i) (U i)) b where
  pre := fun i => SchurControl.carry (p i) (r.pre i)
  post := fun i => SchurControl.carry (p i) (r.post i)
  route := fun i => .push (r.route i) (GridFlagAux.turn (Control.flat (p i) _))
  offset := fun i => p i+r.offset i
  width := nplus hp r.width
  ordinary₁ := carry_uniform r.ordinary₁ hp
  ordinary₂ := carry_uniform r.ordinary₂ hp
  addr := nplus hp r.addr
  wire := by
    intro i j
    change p i + ((r.route i).index j).val = _
    rw [r.wire,Nat.add_assoc]
  real := r.real
  sign := r.sign
  eq := by
    intro i
    simp only [leave,SchurControl.carry,r.eq i,Control.place,List.map_append,Route.apply]
    rfl

def inverse (r : Located E U b) :
    Located E (fun i => InteractionLayerNext.Rows.directed (U i) true) (!b) where
  pre := fun i => dagger (r.post i)
  post := fun i => dagger (r.pre i)
  route := fun i => .inverse (r.route i)
  offset := r.offset
  width := r.width
  ordinary₁ := TMAdjoint.uniform_dagger r.ordinary₂
  ordinary₂ := TMAdjoint.uniform_dagger r.ordinary₁
  addr := r.addr
  wire := r.wire
  real := r.real
  sign := fun i => congrArg Bool.not (r.sign i)
  eq := by
    intro i
    simp only [InteractionLayerNext.Rows.directed,if_true,r.eq i,dagger,List.reverse_append,List.map_append,
      Route.apply,List.append_assoc]
    exact (List.append_assoc _ _ _).symm

def reindex (r : Located E U b) (hf : Fast f) : Located (E ∘ f) (U ∘ f) b where
  pre := fun i => r.pre (f i)
  post := fun i => r.post (f i)
  route := fun i => r.route (f i)
  offset := r.offset ∘ f
  width := r.width.comp hf
  ordinary₁ := uniform_reindex r.ordinary₁ hf
  ordinary₂ := uniform_reindex r.ordinary₂ hf
  addr := r.addr.comp hf
  wire := fun i => r.wire (f i)
  real := fun i => r.real (f i)
  sign := fun i => r.sign (f i)
  eq := fun i => r.eq (f i)

def plug (r : Located E U b) (i : ℕ) (x : Circuit (E i).1) :=
  r.pre i ++ (r.route i).apply x ++ r.post i

theorem print (r : Located E U b) (hw : Fast (fun i => (E i).1))
    {C : ∀ i, Circuit (E i).1} (hc : Uniform parameters _ C) :
    Printed (fun i => ⟨(U i).1,r.plug i (C i)⟩) := by sorry

theorem length (r : Located E U b) (i : ℕ) :
    (U i).2.length = (r.pre i).length+(E i).2.length+(r.post i).length := by sorry

theorem billed (r : Located E U b) (i k : ℕ) {lib : Library} (h : lib (E i).1 k (E i).2) :
    Billed (Extended lib) (U i).2 ((r.pre i).length+(r.post i).length) [k] := by sorry

end Located
end FourierSchur.RecursiveCompiler

end
end

-- Ordering Circuit Half
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The packed halving circuit takes precisely the same data as the
length-coherent deformation columns. The old layout is compared as a
change of coordinates on vectors. Its permutation is never printed. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Order
open Model PulseRoutePlace
open InitLaunch (Domain)
open CutWidthProjection (Inputs)
open RowHalving (amplitude liftLabel)
open RowHalvingPrint (state shrink room pairBits)
open EffectiveLibraryBits
open scoped Classical Matrix
variable {M d w r j B b P : ℕ} {ε s t A C L : ℝ}

theorem enc_eq (hd : 2 ≤ d) (a : HalfRoute.Ix M d) :
    RowHalvingPrint.enc M hd a = pair (by omega : 1 ≤ d) a.1 a.2.1 a.2.2 := by sorry

theorem half_eq (hd : 2 ≤ d) (hr : r ≤ d) (t : ℝ) (x : Domain M r w) :
    transport (order M d).symm (HalfPhysical.state hd hr t x) = state hd hr t x := by sorry

theorem half_columns (hd : 2 ≤ d) (hr : r ≤ d) (t : ℝ) (x : Domain M r w) :
    state hd hr t x =
      ∑ p : Inputs M r w, amplitude x p •
        column (by omega : 1 ≤ d) t (liftLabel hr p) := by sorry

theorem half_input (hd : 2 ≤ d) (hr : r ≤ d) (x : Domain M r w) :
    state hd hr 1 x =
      ∑ p : Inputs M r w, amplitude x p •
        output (by omega : 1 ≤ d) (AppendPort.label (liftLabel hr p)) := by sorry

theorem half_norm (hd : 2 ≤ d) (hr : r ≤ d) (ht : 0 < t) (x : Domain M r w) :
    ‖state hd hr t x‖ = 1 := by sorry

theorem half_action (hd : 2 ≤ d) (hr : r ≤ d) {c : Circuit P}
    (hc : PortAction c (column (M:=M) (w:=w) (by omega : 1 ≤ d) s)
      (column (by omega : 1 ≤ d) t) ε) :
    PortAction c (fun x : Domain M r w => state hd hr s x) (state hd hr t) ε := by sorry

theorem half_error (hd : 2 ≤ d) (hr : r ≤ d) {c : Circuit P}
    (hc : PortAction c (column (M:=M) (w:=w) (by omega : 1 ≤ d) s)
      (column (by omega : 1 ≤ d) t) ε) (hs : 0 < s)
    (h : pairBits M d ≤ P) (x : Domain M r w) :
    ‖run c (ReachPad h (state hd hr s x)) - ReachPad h (state hd hr t x)‖ ≤ ε := by sorry

def halfGate (hm : 1 ≤ M) (j : ℕ) : Σ n, Circuit n :=
  ⟨room M (2*j) j,shrink hm (2*j) j⟩

theorem halfGate_printed {m J : ℕ → ℕ} (hm : ∀ q, 1 ≤ m q) (hM : Fast m) (hj : Fast J) :
    Printed (fun q => halfGate (hm q) (J q)) := by sorry

theorem halfGate_trace {V : ℕ → Σ n, Circuit n} {lib : QueryPhysical.Library} {N D : ℕ}
    {H : ℝ} (hm : 1 ≤ M) (hj : 2 ≤ j) (hb : 2*j+M ≤ 2^b) :
    Trace V lib N M (2*j) D (48*M*(b+1)) H (halfGate hm j) [] := by sorry

theorem halfGate_both (hm : 1 ≤ M) (hj : 2 ≤ j) (hb : 1 ≤ B)
    (hr : r + Encoding.up r B ≤ j)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : A+C+2 ≤ L) (hM : (M:ℝ) ≤ Real.exp (C*L))
    (x : Domain M r w)
    (hi : pairBits M (2*j) ≤ (halfGate hm j).1) (ho : pairBits M j ≤ (halfGate hm j).1) :
    let u := ReachPad hi (state (by omega : 2 ≤ 2*j) (by omega) (InitDecay.parameter B j L) x)
    let v := ReachPad ho (state hj (by omega) (InitDecay.parameter B j L) x)
    ‖run (halfGate hm j).2 u - v‖ ≤ Real.exp (-A*L) ∧
      ‖run (dagger (halfGate hm j).2) v - u‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.InteractionLayerNext.Order

end
end

-- Recursive Compiler Enc
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The ordered rectangular interface on the actual Fourier packet,
equivalently indexed by all bounded-width tableau pairs. -/
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct
open Model NandCompiler
open InteractionLayerNext (PortAction)
open InteractionLayerNext.Order (output output_label column)
open CutWidthProjection (Inputs)
open AppendPort (label)
open RecursionNodeResize (asInput)

def Enc (E : Σ n, Circuit n) (M d v : ℕ) (hd : 1 ≤ d) (ε : ℝ) : Prop :=
  PortAction E.2 (fun q : RectEncoder.Label M d v => ket (RectEncoder.input q)) (output hd) ε

namespace Enc
variable {M d v : ℕ} {hd : 1 ≤ d} {ε : ℝ} {E : Σ n, Circuit n}

theorem inputs (h : Enc E M d v hd ε) :
    PortAction E.2 (fun q : Inputs M d v => ket (RectEncoder.input (label q)))
      (column hd 1) ε := by sorry

theorem of_inputs (h : PortAction E.2
    (fun q : Inputs M d v => ket (RectEncoder.input (label q))) (column hd 1) ε) :
    Enc E M d v hd ε := by sorry

theorem decode (h : Enc E M d v hd ε) :
    PortAction (dagger E.2) (column hd 1)
      (fun q : Inputs M d v => ket (RectEncoder.input (label q))) ε := by sorry

theorem iff_decoder :
    Enc E M d v hd ε ↔ PortAction (dagger E.2) (column hd 1)
      (fun q : Inputs M d v => ket (RectEncoder.input (label q))) ε := by sorry

end Enc
end FourierSchur.RecursiveCompiler.Direct

end
end

-- Recursive Compiler Supplier
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A finite ordered rectangular supplier. The order change is paid
explicitly; deleting unused ancillas bounds the register on which the
surrounding printed insertion acts. No claim of uniformity for a
classically chosen narrow witness is needed here. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Supplier
open Model SmallUniform
open RectShift (Move exact_move)
open PulseRoutePlace (transport transport_ket)
open InteractionLayerNext (PortAction)
open InteractionLayerNext.Order (pairSize output order)
open NandCompiler (ket)
abbrev Body := Σ n, Circuit n
open RowRecursionChild (Encoder)
open SchurSlice (W)
variable {n m d v M : ℕ} {g δ : ℝ} {X : Type} {x : X → Space n} {y : X → Space m}

def taps (e : Fin n ≃ Fin m) (i : ℕ) : ℕ :=
  if hi : i<m then (e.symm ⟨i,hi⟩).val else 0
theorem safe (e : Fin n ≃ Fin m) : Accepts (n+2) m (taps e) := by sorry

theorem send (e : Fin n ≃ Fin m) (a : Bits n) :
    (tapRule (safe e)).Maps a (a ∘ e.symm) := by sorry

def price (n m : ℕ) := 48+n+2*m
theorem permute (e : Fin n ≃ Fin m) (hn : 0<n) (hm : 0<m) (x : X → Space n) :
    Move x (fun i => transport e (x i)) (price n m) 0 := by sorry

theorem trim (h : Move x y g δ) :
    ∃ p : Body, PortAction p.2 x y δ ∧ (p.2.length : ℝ) ≤ g ∧ p.1 ≤ max n m+2*p.2.length := by sorry

def fee (M d : ℕ) : ℕ := price (RectRegisters.A M d + RectRegisters.A M d) (pairSize M d)
theorem encoder (hm : 1 ≤ M) (hd : 1 ≤ d)
    (he : Move (fun q : RectEncoder.Label M d v => ket (RectEncoder.input q))
      (RectEncoder.output hd) g δ) :
    ∃ q : Body, Enc q M d v hd δ ∧ (q.2.length:ℝ) ≤ g + fee M d ∧
      q.1 ≤ max (W M) (pairSize M d)+2*q.2.length := by sorry

theorem rectangular (A B : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {M d v L : ℕ} {g : ℝ}, 1 ≤ M → M ≤ d*v →
    2 ≤ d → 1 ≤ v → 1 ≤ (L:ℝ) → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    (GateBounds.narrow Main.data (d*v) v).has g (RowRecursionPrice.tolerance A L/80) →
    ∀ hd : 1 ≤ d, ∃ q : Body, Enc q M d v hd (RowRecursionPrice.tolerance A L) ∧
      (q.2.length:ℝ) ≤ MainPhysical.childFee M d v L g C c + fee M d ∧
      q.1 ≤ max (W M) (pairSize M d)+2*q.2.length := by sorry

end FourierSchur.RecursiveCompiler.Direct.Supplier

end
end

-- Recursive Compiler Calls
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The common order-physical supplier is specialized to all four
occurrences of Algorithm 5.2, keeping the width bill on each circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Calls
open Model InteractionLayerNext QueryPhysical
open InteractionLayerNext.Rows (pack execute)
open RowRecursionPrice (Input delta width retained changes deformation tolerance)
open MainPhysical (Ordered)
open MainPhysical.Ports (Flow Entry)
open TransformReduction (Machine)
variable {V T : Machine} {M d u s w L K t e G R N : ℕ} {c : Σ n, Circuit n}
    {A θ ε δ : ℝ} {lib : Library}

theorem four {X Y : Type} {P : X → Y → Prop} {a b c d : X} {i j k l : Y}
    (h : List.Forall₂ P [a,b,c,d] [i,j,k,l]) : P a i ∧ P b j ∧ P c k ∧ P d l := by sorry

theorem positive (h : ∀ hd : 1 ≤ d, Flow c M d w hd θ ε false)
    (n : ℕ) (hn : n=d) (hd : 1 ≤ n) :
    PortAction c.2 (Order.column (M:=M) (w:=w) hd 1) (Order.column hd θ) ε := by sorry

theorem negative (h : ∀ hd : 1 ≤ d, Flow c M d w hd θ ε true)
    (n : ℕ) (hn : n=d) (hd : 1 ≤ n) :
    PortAction c.2 (Order.column (M:=M) (w:=w) hd θ) (Order.column hd 1) ε := by sorry

def price (T : Machine) (i z : ℕ) := (execute T i z).2.length + 6*(execute T i z).1

def Family (x : Input L M u s w) (T : Machine) (N : ℕ) (ε : ℝ) : Prop :=
  let z := pack N L M u s w
  let b := 2*delta L u
  let r := retained L u
  let c := b+(s-u)
  let v := width M u w
  let t := AppendInsert.parameter L (delta L u)
  let hb : 1 ≤ b := by have := (RowRecursionPrice.cut_ok x).2.1; unfold b; omega
  let hc : 1 ≤ c := by unfold c; omega
  let ha : 1 ≤ r+b := by omega
  let hf : 1 ≤ r+c := by omega
  PortAction (execute T 0 z).2 (Order.column (M:=M) (w:=w) ha 1) (Order.column ha t) ε ∧
  PortAction (execute T 1 z).2 (Order.column (M:=M) (w:=v) hb t) (Order.column hb 1) ε ∧
  PortAction (execute T 2 z).2 (Order.column (M:=M) (w:=v) hc 1) (Order.column hc t) ε ∧
  PortAction (execute T 3 z).2 (Order.column (M:=M) (w:=w) hf t) (Order.column hf 1) ε

theorem installed (ht : Printed T) (hT : Ordered V T t K e) (hn : K ≤ N)
    (x : Input L M u s w) (ha : 0 < A) (hA : (A+1)*L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp N) (hs : ((s+w:ℕ):ℝ) ≤ Real.exp N)
    (hg : G ≤ N^t) (hi : Installed V lib N M (s+w) G R δ) :
    let z := pack N L M u s w
    Family x T N (tolerance A L) ∧
    price T 0 z + price T 1 z + price T 2 z + price T 3 z ≤
      4*(M*N^e)*(1+R) + 24*(M*N^e) := by sorry

end FourierSchur.RecursiveCompiler.Calls

end
end

-- Recursive Compiler Resize
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A capacity change on both packed words, including their length
fields and every letter. Inactive positions are regenerated from the
zero tap and are checked during the reverse pass. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RecursiveCompiler.Resize
open Model SmallUniform
open RowRecursionPrint (bits)
open RowRecursionPrint.Heads (span header pair)
open NandCompiler (ket)
open BitCircuit (code)
open Tableaux (Word)
open LabelConversion (Packed)
variable {M N p d k a z : ℕ} {v : ℕ → Bool}

abbrev size (p M d : ℕ) := span p (M*Nat.clog 2 d) (bits M)
def payload (hd : 2 ≤ d) (M : ℕ) (x : Word k d) : Bits (M*Nat.clog 2 d) :=
  code (⟨fun i : Fin M => if h : i.val < k then x ⟨i,h⟩ else ⟨0,by omega⟩⟩ : Packed M (Fin d))
def data (hd : 2 ≤ d) (M : ℕ) (l : Bits p) (x y : Word k d) : Bits (size p M d) :=
  pair (bits M) l k k (payload hd M x) (payload hd M y)

theorem payload_bit (hd : 2 ≤ d) (x : Word k d) (i : Fin M) (b : Fin (Nat.clog 2 d)) :
    payload hd M x (finProdFinEquiv (i,b)) =
      if h : i.val < k then (x ⟨i,h⟩).val.testBit b.val else false := by sorry

theorem read_payload (hd : 2 ≤ d) (x : Word k d) (hk : k ≤ M)
    (hz : FixedPair v z) (hx : AtBits v a (payload hd M x)) (N : ℕ) :
    Reads v (zeroHigh z (M*Nat.clog 2 d) (fun j => a+j)) (payload hd N x) := by sorry

def field (z a M N d : ℕ) :=
  joinAt (bits N) (zeroHigh z (bits M) (fun i => a+i))
    (zeroHigh z (M*Nat.clog 2 d) (fun i => a+bits M+i))

theorem safe (ha : a+bits M+M*Nat.clog 2 d ≤ z) (N : ℕ) :
    Accepts (z+2) (bits N+N*Nat.clog 2 d) (field z a M N d) := by sorry

theorem field_run (hd : 2 ≤ d) (x : Word k d) (hk : k ≤ M)
    (hz : FixedPair v z) (hx : AtBits v a (header (bits M) k (payload hd M x))) (N : ℕ) :
    Reads v (field z a M N d) (header (bits N) k (payload hd N x)) := by sorry

def directed (p M N d : ℕ) : WireRule (size p M d) (size p N d) 2 where
  rows := firstPair
  taps := joinAt p id (joinAt (bits N+N*Nat.clog 2 d) (field (size p M d) p M N d)
    (field (size p M d) (p+(bits M+M*Nat.clog 2 d)) M N d))
  live := firstPair_safe _
  before := join_safe ((seq_safe p).weaken (by unfold size span; omega))
    (join_safe (safe (by unfold size span; omega) _) (safe (by unfold size span; omega) _))

theorem send (hd : 2 ≤ d) (hk : k ≤ M) (N : ℕ) (l : Bits p) (x y : Word k d) :
    (directed p M N d).Maps (data hd M l x y) (data hd N l x y) := by sorry

def bank (p M N d : ℕ) := size p M d + size p N d + 2 + 1
def circuit (hp : 0<p) (M N d : ℕ) : Circuit (bank p M N d) :=
  wireBridge (directed p M N d) (directed p N M d)
    (hp.trans_le (Nat.le_add_right _ _)) (hp.trans_le (Nat.le_add_right _ _)) (Nat.lt_succ_self _)

theorem silent (hp : 0<p) (M N d : ℕ) : quiet (circuit hp M N d) := by sorry

theorem cost (hp : 0<p) (M N d : ℕ) :
    (circuit hp M N d).length ≤ 48+size p M d+2*size p N d := by sorry

theorem left (p M N d : ℕ) : size p M d ≤ bank p M N d := by sorry

theorem right (p M N d : ℕ) : size p N d ≤ bank p M N d := by sorry

theorem action (hp : 0<p) (hd : 2 ≤ d) (hk : k ≤ M) (hj : k ≤ N) (l : Bits p) (x y : Word k d) :
    run (circuit hp M N d) (ReachPad (left p M N d) (ket (data hd M l x y))) =
      ReachPad (right p M N d) (ket (data hd N l x y)) := by sorry

end FourierSchur.RecursiveCompiler.Resize

end
end

-- Recursive Compiler Resize TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Random access to both directions of the packed capacity converter. -/
set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Resize
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursionPrint (bits bits_fast digit_fast)
open RowRecursionPrint.Heads (span_fast)
variable {P M N D Z A : ℕ → ℕ}

theorem size_fast (p : Fast P) (m : Fast M) (d : Fast D) :
    Fast (fun q => size (P q) (M q) (D q)) := by sorry

theorem bank_fast (p : Fast P) (m : Fast M) (n : Fast N) (d : Fast D) :
    Fast (fun q => bank (P q) (M q) (N q) (D q)) := by sorry

theorem field_fast (z : Fast Z) (a : Fast A) (m : Fast M) (n : Fast N) (d : Fast D) :
    TableBits (fun q => field (Z q) (A q) (M q) (N q) (D q)) := by sorry

theorem directed_print (p : Fast P) (m : Fast M) (n : Fast N) (d : Fast D) :
    WireRule.Printed (fun q => directed (P q) (M q) (N q) (D q)) := by sorry

theorem print (p : Fast P) (m : Fast M) (n : Fast N) (d : Fast D) (hp : ∀ q, 0<P q) :
    Uniform parameters (fun q => bank (P q) (M q) (N q) (D q))
      (fun q => circuit (hp q) (M q) (N q) (D q)) := by sorry

end FourierSchur.RecursiveCompiler.Resize

end
end

-- Recursive Compiler Ordinals
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Raw tableau rows and the segmented count. The physical rank scan
recovers exactly the original columns, including repeated visits to a row. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Visits
open Model SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open HeckeEncoding (Labels)
open RowRecursionPath (column_visit path_at path_pad)
open RowExtensionPrinter (packet span)
open RowRecursionPrint (bits bits_fast)
open RowRecursionSplit (Coded Rotate)
open AppendRoute (path)
open OriginalAlphabet
open PulseRoute (earlier rank)
open CutRatioDelete (row)
open BottomSort (rowAt)
open Tableaux (col)
variable {M d k n a : ℕ} {v : ℕ → Bool}

def letters (hk : k≤M) (p : Labels k d) (b : Bool) (i : Fin M) : Fin (M+1) :=
  if h : i.val < k then
    Fin.castLE (hk.trans (Nat.le_succ M))
      (Tableaux.row ((PathMarginals.turn b p).2.1.val.symm ⟨i.val,h⟩))
  else 0

theorem live (hk : k≤M) (p : Labels k d) (b : Bool) (i : Fin M) (hi : i.val<k) :
    (letters hk p b i).val = row p b ⟨i.val,hi⟩ := by sorry

theorem padding (hk : k≤M) (p : Labels k d) (b : Bool) (i : Fin M) (hi : k ≤ i.val) :
    letters hk p b i = 0 := by sorry

theorem coded (hd : d≤2*M) (hk : k≤M) (p : Labels k d) (b : Bool) :
    Coded 0 (M+1) ⟨k,Nat.lt_succ_of_le hk⟩ (letters hk p b) (path M p b) := by sorry

def columns (hk : k≤M) (p : Labels k d) (b : Bool) :=
  rank (fun j => LabelRankBits.widen (letters hk p b j))

theorem visit (hk : k ≤ M) (p : Labels k d)
    (b : Bool) (u : Fin k) :
    (columns hk p b (Fin.castLE hk u)).val =
      (col ((PathMarginals.turn b p).2.1.val.symm u)).val := by sorry

def entry (hk : k≤M) (p : Labels k d) (b : Bool) :=
  packet ⟨k,Nat.lt_succ_of_le hk⟩ (letters hk p b)
def pos (a M : ℕ) := wordAt (a+bits M) (bits M)
def fee (M : ℕ) := RankScan.fee M (bits M)
def list (n a M : ℕ) := RankScan.tape n M (bits M) (pos a M)
def result (n a M : ℕ) := RankScan.ports n M (bits M) (pos a M)

theorem ready (h : a+span M (M+1)≤n) : Available n M (bits M) (pos a M) := by sorry

theorem safe (h : a+span M (M+1)≤n) : Live n (fee M) (list n a M) := by sorry

theorem before (h : a+span M (M+1)≤n) :
    Available (n+fee M) M (bits M) (result n a M) := by sorry

theorem read (hk : k≤M) (p : Labels k d) (b : Bool) (hx : AtBits v a (entry hk p b))
    (h : Runs n (fee M) (list n a M) v) (i : Fin M) :
    Encodes v (bits M) (result n a M i.val) (columns hk p b i).val := by sorry

end FourierSchur.RecursiveCompiler.Visits

end
end

-- Recursive Compiler Cut
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Strict overflow stops before changing either the clock or the word.
All passing branches now carry exactly two capacity-N word registers. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.RecursiveCompiler.Cut
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursionPrint
open RowExtensionPrinter
open Control (flat)
open ShuffleLift (slot)
open NandCompiler (ket)
open Tableaux (Word)
variable {M N d k p : ℕ}

abbrev letters (M d : ℕ) := M*Nat.clog 2 d
abbrev room (p M N d : ℕ) := max (Guard.work M p (letters M d)) (Resize.bank p M N d)
theorem before (p M N d : ℕ) : Resize.size p M d ≤ room p M N d := by sorry

theorem after (p M N d : ℕ) : Resize.size p N d ≤ room p M N d := by sorry

def child (hp : 0<p) (M N d : ℕ) : Circuit (room p M N d) :=
  widen (le_max_right _ _) (Resize.circuit hp M N d)
def gates (hp : 0<p) (M N d : ℕ) : Circuit (room p M N d+3) :=
  Guard.prepare N (le_max_left (Guard.work M p (letters M d)) (Resize.bank p M N d)) ++
    parkCircuit (child hp M N d) ++ finish (room p M N d)
theorem silent (hp : 0<p) (M N d : ℕ) : quiet (child hp M N d) := by sorry

theorem active (hp : 0<p) (hd : 2 ≤ d) (hk : k ≤ M) (hj : k ≤ N) (l : Bits p) (x y : Word k d) :
    run (child hp M N d) (ReachPad (before p M N d) (ket (Resize.data hd M l x y))) =
      ReachPad (after p M N d) (ket (Resize.data hd N l x y)) := by sorry

theorem action (hp : 0<p) (hd : 2 ≤ d) (hk : k ≤ M) (N : ℕ) (l : Bits p) (x y : Word k d) :
    let j : Fin (M+1) := ⟨k,Nat.lt_succ_of_le hk⟩
    let b := RowRecursion.overflow N j j
    let z := ReachPad (before p M N d) (ket (Resize.data hd M l x y))
    let u := ReachPad (after p M N d) (ket (Resize.data hd N l x y))
    let a := ReachPad ((before p M N d).trans (Nat.le_add_right _ 3)) (ket (Resize.data hd M l x y))
    run (gates hp M N d) a = slot (flat (room p M N d+2) 1) (fun _ => b)
      (ReachPad (Nat.le_add_right _ 2) (if b then z else u)) := by sorry

theorem passed (hp : 0<p) (hd : 2 ≤ d) (hk : k ≤ M) (hj : k ≤ N) (l : Bits p) (x y : Word k d) :
    run (gates hp M N d) (ReachPad ((before p M N d).trans (Nat.le_add_right _ 3))
      (ket (Resize.data hd M l x y))) =
      ReachPad ((after p M N d).trans (Nat.le_add_right _ 3)) (ket (Resize.data hd N l x y)) := by sorry

theorem price (hp : 0<p) (M N d : ℕ) :
    (gates hp M N d).length ≤ 12*RowRecursionPrint.count (bits M)+3+
      29*(48+Resize.size p M d+2*Resize.size p N d) := by sorry

section
variable {P L B D : ℕ → ℕ}
theorem room_fast (p : Fast P) (m : Fast L) (n : Fast B) (d : Fast D) :
    Fast (fun q => room (P q) (L q) (B q) (D q)) := by sorry

theorem print (p : Fast P) (m : Fast L) (n : Fast B) (d : Fast D) (hp : ∀ q, 0<P q) :
    Uniform parameters (fun q => room (P q) (L q) (B q) (D q)+3)
      (fun q => gates (hp q) (L q) (B q) (D q)) := by sorry

end

end FourierSchur.RecursiveCompiler.Cut

end
end

-- Recursive Compiler Frames
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both coordinates of the two paths are the same at the terminal
insertion. Repack the actual Fourier register, including its first
length and all 4N coordinates, in a single reversible pass. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6150
noncomputable section
namespace FourierSchur.RecursiveCompiler.Frames
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open SchurSlice (W)
open SmallCycleControl (bits)
open FourierCode (fields)
open NandCompiler (ket)
variable {n m k : ℕ} {p : Fin k → Fin 4 → Fin k} {v : ℕ → Bool}

def data (n i : ℕ) :=
  if i < n*4+1 then zeroHigh (W n) (bits n) (wordAt 0 (bits n) i)
  else fixedWord (W n) 0
def taps (n m : ℕ) := interleave (bits m) (data n)

theorem safe (n m : ℕ) : Accepts (W n+2) (W m) (taps n m) := by sorry

theorem read (hn : k ≤ n) (hx : AtBits v 0 (records hn p)) (hz : FixedPair v (W n))
    (i : Fin (n*4+1)) (m : ℕ) :
    Encodes v (bits m) (data n i.val) (fields (recordFrame hn p) i).val := by sorry

theorem send (hn : k ≤ n) (hm : k ≤ m) (p : Fin k → Fin 4 → Fin k) :
    (tapRule (safe n m)).Maps (records hn p) (records hm p) := by sorry

def room (n m : ℕ) := W n+W m+2+1
theorem source (n m : ℕ) : W n ≤ room n m := by sorry

theorem target (n m : ℕ) : W m ≤ room n m := by sorry

theorem pos (hn : 1≤n) : 0<W n := by sorry

def circuit (hn : 1 ≤ n) (hm : 1 ≤ m) : Circuit (room n m) :=
  wireBridge (tapRule (safe n m)) (tapRule (safe m n)) (pos hn) (pos hm)
    (Nat.lt_succ_self _)
theorem action (hn : 1≤n) (hm : 1≤m) (a : k≤n) (b : k≤m) (p : Fin k → Fin 4 → Fin k) :
    run (circuit hn hm) (ReachPad (source n m) (ket (records a p))) =
      ReachPad (target n m) (ket (records b p)) := by sorry

theorem cost (hn : 1≤n) (hm : 1≤m) :
    (circuit hn hm).length ≤ 48+W n+2*W m := by sorry

section
variable {N M : ℕ → ℕ}
theorem taps_fast (hn : Fast N) (hm : Fast M) : TableBits (fun q => taps (N q) (M q)) := by sorry

theorem room_fast (hn : Fast N) (hm : Fast M) : Fast (fun q => room (N q) (M q)) := by sorry

theorem print (hn : Fast N) (hm : Fast M) (h : ∀ q, 1≤N q) (g : ∀ q, 1≤M q) :
    Uniform parameters (fun q => room (N q) (M q)) (fun q => circuit (h q) (g q)) := by sorry

end
end FourierSchur.RecursiveCompiler.Frames

end
end

-- Recursive Compiler Columns
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A comparison on every position masks the rank scan on inactive
coordinates. The padded Fourier packet stores a zero in every such cell. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Visits
open Model SmallUniform SmallEraseTM EffectiveLibraryBits A2TM OriginalAlphabet
open HeckeEncoding (Labels)
open RowExtensionPrinter (span choose_safe choose_run choose_fast)
open RowRecursionPrint (bits bits_fast)
open RowRecursionPrint.Split (chooseDigit)
open BitCircuit (code)
open Tableaux (col)
variable {M d k n a : ℕ} {v : ℕ → Bool}

def gate (n M i : ℕ) := n+2+fee M+countPair (bits M)*i
def masked (n M i : ℕ) := pairResult (gate n M i) (bits M)
def line (n a M i : ℕ) := chooseDigit (gate n M i) (bits M) (fixedWord n i)
  id (result (n+2) a M i) (fixedWord n 0)
def scan (n a M : ℕ) := concatAt 2 firstPair
  (concatAt (fee M) (list (n+2) a M) (tile (countPair (bits M)) (line n a M)))
def count (M : ℕ) := 2+(fee M+countPair (bits M)*M)

theorem scan_safe (h : a+span M (M+1)≤n) : Live n (count M) (scan n a M) := by sorry

theorem scan_before (n M : ℕ) : Available (n+count M) M (bits M) (masked n M) := by sorry

theorem scan_read (hk : k≤M) (p : Labels k d) (b : Bool) (hx : AtBits v a (entry hk p b))
    (hc : AtBits v 0 (code (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (M+1))))
    (h : Runs n (count M) (scan n a M) v) (i : Fin M) :
    Encodes v (bits M) (masked n M i.val)
      (if hi : i.val < k then (col ((PathMarginals.turn b p).2.1.val.symm ⟨i.val,hi⟩)).val
        else 0) := by sorry

section
variable {N A L I : ℕ → ℕ}

theorem pos_fast (a : Fast A) (m : Fast L) :
    BinaryBank (fun q => pos (A q) (L q)) := by sorry

theorem fee_fast (m : Fast L) : Fast (fun q => fee (L q)) := by sorry

theorem count_fast (m : Fast L) : Fast (fun q => count (L q)) := by sorry

theorem gate_fast (n : Fast N) (m : Fast L) (i : Fast I) :
    Fast (fun q => gate (N q) (L q) (I q)) := by sorry

theorem masked_fast (n : Fast N) (m : Fast L) :
    BinaryBank (fun q => masked (N q) (L q)) := by sorry

theorem scan_fast (n : Fast N) (a : Fast A) (m : Fast L) :
    TableRows (fun q => scan (N q) (A q) (L q)) := by sorry

end
end FourierSchur.RecursiveCompiler.Visits

end
end

-- Recursive Compiler Hodge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Use the coherent Hodge circuit and all three marked Fourier invocations
on arbitrary capacity-M input labels. The word order and the frame size are
part of the bill. The inverse certificate refers to the same gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Hodge
open Model NandCompiler RectShift QueryPhysical
open InteractionLayerNext (PortAction)
open InteractionLayerNext.Order (pairSize output order)
open RowRecursionBoundary (fit columns price path)
open RowRecursionLedger (Fourier triple)
open CutWidthProjection (Inputs)
open AppendPort (label)
open SchurSlice (W)
open RowHalvingScale (TracedMove)
variable {M d v n : ℕ} {g δ : ℝ} {lib : Library} {l : List ℕ}

def input (q : Inputs M d v) := ket (RectEncoder.input (label q))
def shift (M d v : ℕ) := 48+W M+2*W (d*v)
def base (M d v : ℕ) (G : ℝ) :=
  ((shift M d v : ℝ) + G) +
    (price M (d*v) d : ℝ) + (Supplier.fee M d : ℝ)

def cost (M d v : ℕ) (g δ : ℝ) :=
  base M d v (3*g + ↑(RectEncoder.fee (d*v) d v δ))

theorem fit_frame (hm : 1≤M) (hv : 1≤d*v) (q : Inputs M d v) :
    run (Frames.circuit hm hv) (ReachPad (Frames.source M (d*v)) (input q)) =
      ReachPad (Frames.target M (d*v)) (ket (path q)) := by sorry

theorem prepare (hm : 1≤M) (hv : 1≤d*v) :
    Move (input (M:=M) (d:=d) (v:=v)) (fun q => ket (path q)) (shift M d v) 0 := by sorry

theorem ordered (hm : 1≤M) (hd : 1≤d) (v : ℕ) :
    Move (RectEncoder.output (N:=M) (v:=v) hd) (output hd) (Supplier.fee M d) 0 := by sorry

theorem attached (hm : 1≤M) (hd : 2≤d) (hv : 1≤v)
    (h : TracedMove lib (fun q : RectEncoder.Label (d*v) d v => ket (RectEncoder.input q))
      (RectEncoder.output (by omega)) g δ l) :
    TracedMove lib (fun q : RectEncoder.Label M d v => ket (RectEncoder.input q))
      (output (by omega)) (base M d v g) δ l := by sorry

theorem traced (hm : 1≤M) (hd : 2≤d) (hv : 1≤v) (hδ : 0<δ) (hδ' : δ ≤ 1/2)
    (f : Fourier lib (d*v) v g (δ/8) l) :
    TracedMove lib (fun q : RectEncoder.Label M d v => ket (RectEncoder.input q))
      (output (by omega)) (cost M d v g δ) δ (triple l) := by sorry

structure Device (lib : Library) (E : Σ n, Circuit n) (M d v : ℕ) (hd : 1≤d)
    (B δ : ℝ) (l : List ℕ) : Prop where
  enc : Enc E M d v hd δ
  inverse : PortAction (dagger E.2) (InteractionLayerNext.Order.column hd 1)
    (input (M:=M) (v:=v)) δ
  tickets : ∃ k : ℕ, (k:ℝ) ≤ B ∧ Billed (Extended lib) E.2 k l ∧
    Billed (Extended lib) (dagger E.2) k l.reverse

theorem device {B : ℝ} (hd : 1≤d)
    (h : TracedMove lib (fun q : RectEncoder.Label M d v => ket (RectEncoder.input q))
      (output hd) B δ l) :
    ∃ E, Device lib E M d v hd B δ l := by sorry

theorem actual (hm : 1≤M) (hd : 2≤d) (hv : 1≤v) (hδ : 0<δ) (hδ' : δ ≤ 1/2)
    (f : Fourier lib (d*v) v g (δ/8) l) :
    ∃ E, Device lib E M d v (by omega) (cost M d v g δ) δ (triple l) := by sorry

theorem polynomial (B : ℝ) (hB : 0≤B) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {A : ℝ}, 1≤A →
    ∀ {lib : Library} {l : List ℕ} {M d v w : ℕ} {L g : ℝ}, 1≤M → 2≤d → 1≤v → v≤w →
    1≤L → A≤L → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    Fourier lib (d*v) w g (Real.exp (-(A*L))/80) l →
    ∀ hd : 1≤d, ∃ E, Device lib E M d v hd
      (base M d v (3*g+C*(d*v:ℕ)*L^c)) (Real.exp (-(A*L))) (triple l) := by sorry

end FourierSchur.RecursiveCompiler.Direct.Hodge

end
end

-- Recursive Compiler Mark
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! In terminal insertion the zero marks remain zero. Every positive
retained mark changes from d+i+1 to d+h+i+1, with the same clock. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6200
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Mark
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowExtensionPrinter
open RowRecursionPrint (bits bits_fast)
open RowRecursionPrint.Split (digitWidth)
open RowRecursionSplit (marks)
open AppendRoute (Reg digit_val)
open AlphabetMask (Mask)
open NandCompiler (ket)
variable {M r d c h m : ℕ}

def add (M c d : ℕ) :=
  rule M (2*M+1) (2*M+1) le_rfl true 0 (shift (digitWidth M) c d)
    (shift (digitWidth M) 0 0)

theorem add_marks (k : Fin (M+1)) (a : Mask k.val r m) (hd : r+d ≤ 2*M) (hc : r+c ≤ 2*M) :
    (add M c d).Maps (packet k (marks M d a)) (packet k (marks M c a)) := by sorry

def bank (M : ℕ) := space M (2*M+1)
def wire (hm : 1 ≤ M) (d c : ℕ) : Circuit (bank M) :=
  wireBridge (add M c d) (add M d c) (positive hm _) (positive hm _) (Nat.lt_succ_self _)
theorem wire_cost (hm : 1 ≤ M) (d c : ℕ) : (wire hm d c).length ≤ cost M (2*M+1) := by sorry

theorem fits (M : ℕ) : span M (2*M+1) ≤ bank M := by sorry

theorem run_wire (hm : 1 ≤ M) (k : Fin (M+1)) (a : Mask k.val r m)
    (hd : r+d ≤ 2*M) (hc : r+c ≤ 2*M) :
    run (wire hm d c) (ReachPad (fits M) (ket (packet k (marks M d a)))) =
      ReachPad (fits M) (ket (packet k (marks M c a))) := by sorry

section
variable {L D C : ℕ → ℕ}
theorem bank_fast (hl : Fast L) : Fast (fun q => bank (L q)) := by sorry

theorem wire_print (hl : Fast L) (hd : Fast D) (hc : Fast C) (hm : ∀ q, 1 ≤ L q) :
    Uniform parameters (fun q => bank (L q)) (fun q => wire (hm q) (D q) (C q)) := by sorry

end
end FourierSchur.RecursiveCompiler.Mark

end
end

-- Recursive Compiler Insert
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Stable insertion of both streams on their original clocks.
The same printed gate list separates lower path records from the
original tableaux and restores these records in the residual paths. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.RecursiveCompiler.Stream
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursionPrint
open NandCompiler (ket join zeros)
open AppendRoute (Reg Aligned digit digit_val stream sparse path)
open SchurControl (carry)
open InteractionLayerNext (Printed)
variable {M n m k u w t r c d : ℕ} {x y z x' y' z' : Reg M}

abbrev size (M w : ℕ) := w+Split.room M
theorem a (w M : ℕ) : w+0+Split.span M ≤ size M w := by sorry

theorem b (w M : ℕ) : w+Split.span M+Split.span M ≤ size M w := by sorry

def room (M u w m : ℕ) := RowExtensionPrinter.Layout.room u w m (Split.span M) (u+w) (size M w)
def full (M u w : ℕ) := max (room M u w 0) (room M u w (Split.span M))
def space (M u w m : ℕ) := RowExtensionPrinter.Layout.compact u w m (Split.span M)
def work (M u w : ℕ) := RowExtensionPrinter.Layout.work (u+w) (size M w)

theorem left (M u w : ℕ) : space M u w 0 ≤ full M u w := by sorry

theorem right (M u w : ℕ) : space M u w (Split.span M) ≤ full M u w := by sorry

theorem temp (M u w : ℕ) : work M u w ≤ full M u w := by sorry

def openPair (hw : 0<w) (u M : ℕ) : Circuit (room M u w 0) :=
  RowExtensionPrinter.Layout.circuit hw (show u+w ≤ u+w from le_rfl) (a w M)
def closePair (hw : 0<w) (u M : ℕ) : Circuit (room M u w (Split.span M)) :=
  RowExtensionPrinter.Layout.circuit hw (show u+w ≤ u+w from le_rfl) (b w M)
def double (hm : 1≤M) (u w t : ℕ) : Circuit (work M u w) :=
  together [] (together (carry w (Split.gates hm t)) (carry w (Split.gates hm t)))
def split (hm : 1≤M) (hw : 0<w) (u t : ℕ) : Circuit (full M u w) :=
  widen (le_max_left _ _) (dagger (openPair hw u M)) ++
    widen (temp M u w) (double hm u w t) ++ widen (le_max_right _ _) (closePair hw u M)

def fromPair (p : Bits u) (q : Bits w) (z z' : Reg M) :=
  RowExtensionPrinter.Layout.ports p q (zeros 0) (zeros 0) (Split.word z) (Split.word z')
def toPair (p : Bits u) (q : Bits w) (x x' y y' : Reg M) :=
  RowExtensionPrinter.Layout.ports p q (Split.word x) (Split.word x') (Split.word y) (Split.word y')
def init (p : Bits u) (q : Bits w) (z z' : Reg M) :=
  RowExtensionPrinter.Layout.banks (show u+w ≤ u+w from le_rfl) (a w M) p q
    (zeros 0) (zeros 0) (Split.word z) (Split.word z')
def donePair (p : Bits u) (q : Bits w) (x x' y y' : Reg M) :=
  RowExtensionPrinter.Layout.banks (show u+w ≤ u+w from le_rfl) (b w M) p q
    (Split.word x) (Split.word x') (Split.word y) (Split.word y')

theorem widen_id (g : Circuit n) (v : Space n) : run (widen le_rfl g) v = run g v := by sorry

theorem one (hm : 1≤M) (q : Bits w) (ht : t ≤ 2*M) (h : Aligned (digit M t) y x z) :
    run (carry w (Split.gates hm t)) (ket (padBits (a w M) (join (join q (zeros 0)) (Split.word z)))) =
      ket (padBits (b w M) (join (join q (Split.word x)) (Split.word y))) := by sorry

theorem triple {A B C n' m' : ℕ} (hl : n'≤A) (hi : B≤A) (hj : B≤C) (hr : m'≤C)
    (u : Circuit A) (v : Circuit B) (w : Circuit C) (p : Space n') (x y : Space B) (q : Space m')
    (hu : run (dagger u) (ReachPad hl p) = ReachPad hi x)
    (hv : run v x = y)
    (hw : run w (ReachPad hj y) = ReachPad hr q) :
    run (widen (le_max_left A C) (dagger u) ++
      widen (hi.trans (le_max_left A C)) v ++ widen (le_max_right A C) w)
      (ReachPad (hl.trans (le_max_left A C)) p) =
      ReachPad (hr.trans (le_max_right A C)) q := by sorry

theorem action (hm : 1≤M) (hw : 0<w) (p : Bits u) (q : Bits w)
    (ht : t ≤ 2*M) (h : Aligned (digit M t) y x z) (h' : Aligned (digit M t) y' x' z') :
    run (split hm hw u t) (ReachPad (left M u w) (ket (fromPair p q z z'))) =
      ReachPad (right M u w) (ket (toPair p q x x' y y')) := by sorry

theorem insert {P : HeckeEncoding.Labels k (r+c)} {A : HeckeEncoding.Labels m (r+d)}
    {Y : HeckeSplit.Residual k r c} {Z : HeckeSplit.Residual m r d}
    (hm : 1≤M) (hw : 0<w) (p : Bits u) (q : Bits w)
    (hk : k≤M) (hd : d≤c) (hc : r+c≤2*M) (h : CutInsert.Recorded P Y A Z) :
    run (dagger (split hm hw u (r+d)))
      (ReachPad (right M u w) (ket (toPair p q (sparse M (r+d) P false)
        (sparse M (r+d) P true) (stream M Z false) (stream M Z true)))) =
      ReachPad (left M u w) (ket (fromPair p q (stream M Y false) (stream M Y true))) := by sorry

theorem separate {P : HeckeEncoding.Labels k c} {A : HeckeEncoding.Labels m d}
    {e : Bool → Fin m → Fin k} (hm : 1≤M) (hw : 0<w) (p : Bits u) (q : Bits w)
    (hk : k≤M) (hd : d≤c) (hc : c≤2*M) (h : CutInsert.Upper P A e) :
    run (split hm hw u d) (ReachPad (left M u w) (ket (fromPair p q (path M P false) (path M P true)))) =
      ReachPad (right M u w) (ket (toPair p q (sparse M d P false)
        (sparse M d P true) (path M A false) (path M A true))) := by sorry

end FourierSchur.RecursiveCompiler.Stream

end
end
