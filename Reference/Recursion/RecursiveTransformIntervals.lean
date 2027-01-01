import Reference.Workspace.PrintDraw
import Reference.CollectiveSwaps.Paths
import Reference.RowOperations.RowCircuitGeneratorInput
import Reference.AlphabetCircuits.GridRequestTM

-- Recursive Transform Intervals
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Match every chronological occurrence to a single interval in the
physical Fourier transform, with exactly one ordinary circuit in each
gap. This decomposition does not deduplicate repeated keys. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform
open MainSwap.Direct (Piece Route Outline)
open TransformReduction (Machine data widths)
open RowEncoding (Lock)
open RowCircuitGenerator (Address gates)
open Model QueryPhysical
open FourierSchur.Uniform (Instance)
variable {T : Machine} {n g K : ℕ} {U : Circuit n} {x : Instance}

structure Interval (T : Machine) (n : ℕ) where
  before : Circuit n
  code : Address
  route : Route (widths T code.1) n

namespace Interval

def rendered (z : Interval T n) := z.before ++ z.route.apply (gates (data T) z.code)

def ordinary (z : Interval T n) := z.before.length

def times (zs : List (Interval T n)) (v : Circuit n) :=
  (zs.map ordinary).sum + v.length

def fold (zs : List (Interval T n)) (v : Circuit n) :=
  zs.flatMap rendered ++ v

def realizes (zs : List (Interval T n)) (v : Circuit n)
    (c : Circuit n) (k : ℕ) (xs : List Address) :=
  fold zs v = c ∧ times zs v = k ∧ zs.map code = xs

theorem prepend {v c : Circuit n} {k : ℕ} {xs : List Address}
    {zs : List (Interval T n)} (h : realizes zs v c k xs) (u : Circuit n) :
    ∃ (ps : List (Interval T n)) (w : Circuit n),
      realizes ps w (u ++ c) (u.length + k) xs := by sorry

theorem carrier {k b : ℕ} {u : Circuit k}
    (hc : Lock T k b u) (r : Route k n) (a : Address) (ha : a.1 = b.unpair.1) :
    ∃ p : Route (widths T a.1) n,
      p.apply (gates (data T) a) = r.apply u := by sorry

theorem gaps {xs : List Address} (ps : List (Piece n))
    (hv : ∀ q ∈ ps, q.valid (Lock T))
    (hk : xs.map (fun a => a.2.2) = ps.flatMap Piece.key)
    (hs : ∀ a ∈ xs, a.2.2.unpair.1 = a.1) :
    ∃ (zs : List (Interval T n)) (v : Circuit n),
      realizes zs v (ps.flatMap Piece.gates) (ps.map Piece.cost).sum xs := by sorry

theorem align (b : Bool) (h : Billed (Extended (Lock T)) U g (RowEncoding.names K x b)) :
    ∃ (zs : List (Interval T n)) (v : Circuit n),
      realizes zs v U g (schedule K x b) := by sorry

end Interval
end FourierSchur.RecursiveTransform

end
end

-- Recursive Transform Choice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A selector whose two alternatives can have different output widths
and arbitrarily different gate counts. The inactive branch is always
queried at the fixed dummy index 0, so its cost is constant. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime TMList
open SmallEraseTM (parameters)
open TransformReduction (Machine data widths)
open InteractionLayerNext (Printed)
open Polynomial (X eval_X eval_add eval_C)

def select (U T : Machine) (f : ℕ → Bool) : Machine :=
  fun j => if f j then U j else T j

def amountAt (u : TransformReduction.Box) := u.2.length

def report (u : TransformReduction.Box) (p : ℕ) (s : Tape) :=
  ∃ ts : List Tape, List.Forall₂ (Describes p) u.2 ts ∧ s = unsigned u.1 ++ ts.flatten

theorem selector {U T : Machine} (hu : Printed U) (ht : Printed T) {f : ℕ → Bool}
    (hf : Fast f) : Printed (select U T f) := by sorry

def fork (T : Machine) : Machine :=
  let U : Machine := fun j => ⟨SmallUniform.rawWidth j.unpair.2,SmallUniform.rawCapacity j.unpair.2⟩
  select U (fun j => T j.unpair.2) (fun j => decide (j.unpair.1 = 1))

theorem fork_printed {T : Machine} (ht : Printed T) : Printed (fork T) := by sorry

theorem fork_shift (T : Machine) (j : ℕ) : fork T (Nat.pair 0 j) = T j := by sorry

theorem fork_terminal (T : Machine) (j : ℕ) :
    fork T (Nat.pair 1 j) = ⟨SmallUniform.rawWidth j,SmallUniform.rawCapacity j⟩ := by sorry

end FourierSchur.RecursiveTransform

end
end

-- Main Space Print Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Print a routed machine call together with its intervening ordinary
gates. The direction on the address is independent of the direction
of the enclosing layout. The cost label is kept verbatim. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace FourierSchur.MainSpacePrint
open Model QueryPhysical EffectiveLibraryBits
open TransformReduction (Machine widths data)
open RowCircuitGenerator (Address gates)
open InteractionLayerNext (Printed)
open InteractionLayerNext.Rows (printed_signed)
open RecursiveTransform (Interval select selector)
open MainSwap.Direct (Route)
open RowEncoding (Lock)
open SmallEraseTM (parameters)
variable {T : Machine} {n : ℕ}

def intervalBox (r : Interval T n) : Σ k, Circuit k := ⟨n,r.rendered⟩

theorem interval_printed {N : ℕ → ℕ} (z : ∀ j, Interval T (N j))
    (ht : Printed T) (hp : Printed (fun j => ⟨N j,(z j).before⟩))
    (ha : Fast (fun j => (z j).code)) (f : ℕ → ℕ → ℕ)
    (hf : Fast (fun i : ℕ × ℕ => f i.1 i.2))
    (he : ∀ i j, ((z i).route.index j).val = f i j.val)
    (hc : Fast (fun j => (z j).route.mirroredBit))
    (hb : Fast (fun j => (z j).route.reverse)) :
    Printed (fun j => intervalBox (z j)) := by sorry

theorem interval_billed (z : Interval T n) (hz : z.code.2.2.unpair.1 = z.code.1) :
    Billed (Extended (Lock T)) z.rendered z.ordinary [z.code.2.2] := by sorry

structure Atlas (T : Machine) where
  width : ℕ → ℕ
  cell : ∀ i, Interval T (width i)
  plain : Machine
  active : ℕ → Bool
  good : ∀ i, active i → (cell i).code.2.2.unpair.1 = (cell i).code.1

namespace Atlas
variable (p : Atlas T)
def machine := select (fun i => intervalBox (p.cell i)) p.plain p.active
def labels (i : ℕ) := if p.active i then [(p.cell i).code.2.2] else []
def toll (i : ℕ) := if p.active i then (p.cell i).ordinary else (p.plain i).2.length

theorem printed (ht : Printed T)
    (hp : Printed (fun j => ⟨p.width j,(p.cell j).before⟩))
    (ha : Fast (fun j => (p.cell j).code)) (f : ℕ → ℕ → ℕ)
    (hf : Fast (fun i : ℕ × ℕ => f i.1 i.2))
    (he : ∀ i j, ((p.cell i).route.index j).val = f i j.val)
    (hc : Fast (fun j => (p.cell j).route.mirroredBit))
    (hb : Fast (fun j => (p.cell j).route.reverse))
    (hu : Printed p.plain) (hs : Fast p.active) : Printed p.machine := by sorry

theorem billed (i : ℕ) :
    Billed (Extended (Lock T)) (p.machine i).2 (p.toll i) (p.labels i) := by sorry

end Atlas
end FourierSchur.MainSpacePrint

end
end

-- Recursive Transform Serial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveTransform.Terminal
open RecursionNodePrint (sweep first spread mass mass_append mass_single mass_nil empty freeze
  usable usable_iff child_usable)
open RecursionNode (fourierChildren)
open EffectiveLibraryBits A2TM TMList
open RowCircuitGenerator (Ticket)
variable {L m W A d : ℕ}

open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (Address clock cost natural valid)
open TransformReduction (Machine data widths)
open EffectiveLibraryTime
open Model Model.Generation
open SKInput (Slot description)
open Polynomial (X eval_X)

open RowCircuitGenerator (block register padding padding_size block_length fits gates
  output_padding block_stream header header_fast)
open SmallEraseTM (Stream)
variable {T : Machine} {x : Instance}
namespace Serial

def width (T : Machine) (s : Instance → List Address) (x : Instance) :=
  register (widths T) (s x)

theorem fits_pad (T : Machine) (s : Instance → List Address) (x : Instance) :
    SmallCycleControl.registers 0 ≤ width T s x := by sorry

def calls (T : Machine) (s : Instance → List Address) (x : Instance) : Circuit (width T s x) :=
  padding (fits_pad T s x) (natural x) ++ block (data T) (width T s x) (s x)

def volume (T : Machine) (s : Instance → List Address) (x : Instance) :=
  ((s x).map (fun z => (T z.1).2.length)).sum

theorem calls_length (T : Machine) (s : Instance → List Address) (x : Instance) :
    (calls T s x).length = 2*natural x + volume T s x := by sorry

def fee (T : Machine) (s : Instance → List Address) (q : Instance × ℕ) :=
  cost q + volume T s q.1

theorem printed (s : Instance → List Address) (hs : Writes cost (query params) (fun q => code (Rows.mk (s q.1))))
    (hu : InteractionLayerNext.Printed T) :
    ∃ S : ∀ a : Address, List (Slot ((T a.1).1)),
      (∀ a, (S a).map Slot.g = gates (data T) a) ∧
      Writes (fee T s) (query params) (fun q =>
        code (Rows.mk ((s q.1).map fun a => description (S a) q.2))) := by sorry

theorem uniform_calls (s : Instance → List Address) (hs : Writes cost (query params) (fun q => code (Rows.mk (s q.1))))
    (hu : InteractionLayerNext.Printed T) :
    Uniform params (fun x => width T s x) (calls T s) := by sorry

end Serial
end FourierSchur.RecursiveTransform.Terminal

end
end

-- Main Space Print Serial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Flatten the actual intervals with their layouts intact. A row may
hold an arbitrary number of calls. In particular a purely ordinary row
is charged even though its label list is empty. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainSpacePrint
open Model QueryPhysical EffectiveLibraryBits EffectiveLibraryTime TMList
open TransformReduction (Machine widths data)
open RowCircuitGenerator (Address gates block lineGate cost natural valid clock eps)
open InteractionLayerNext (Printed)
open RowEncoding (Lock names count)
open RecursiveTransform.Terminal
open FourierSchur.Uniform (Instance params)
variable {T : Machine}

structure Page (T : Machine) where
  machine : Machine
  toll : ℕ → ℕ
  labels : ℕ → List ℕ
  billed : ∀ i, Billed (Extended (Lock T)) (machine i).2 (toll i) (labels i)

def Atlas.page (p : Atlas T) : Page T := ⟨p.machine,p.toll,p.labels,p.billed⟩

namespace Page
variable (p : Page T)

def trace (a : Address) := if a.2.1 then (p.labels a.1).reverse else p.labels a.1
def logbook (l : List Address) := l.flatMap p.trace
def charge (l : List Address) := (l.map fun a => p.toll a.1).sum

theorem line_bill {N : ℕ} (a : Address) (h : widths p.machine a.1 ≤ N) :
    Billed (Extended (Lock T)) (lineGate (data p.machine) N a) (p.toll a.1) (p.trace a) := by sorry

theorem block_bill {N : ℕ} (l : List Address) (h : ∀ a ∈ l, widths p.machine a.1 ≤ N) :
    Billed (Extended (Lock T)) (block (data p.machine) N l) (p.charge l) (p.logbook l) := by sorry

variable (s : Instance → List Address)
def width := Serial.width p.machine s
def circuit : ∀ x, Circuit (p.width s x) := Serial.calls p.machine s
def raw (x : Instance) := block (data p.machine) (p.width s x) (s x)

theorem uniform (hs : Writes cost (query params) (fun q => code (Rows.mk (s q.1))))
    (hp : Printed p.machine) : Generation.Uniform params (p.width s) (p.circuit s) := by sorry

theorem bill (x : Instance) :
    Billed (Extended (Lock T)) (p.circuit s x)
      (2*natural x + p.charge (s x)) (p.logbook (s x)) := by sorry

theorem forward (x : Instance) : run (p.circuit s x) = run (p.raw s x) := by sorry

theorem lower {x : Instance} (hx : valid x) : x.1 ≤ (p.circuit s x).length := by sorry

def Performs (K e c : ℕ) :=
  ∀ x : Instance, valid x →
    let Q := GateBounds.narrow Main.data x.1 x.2.1
    ∃ h : Q.wires ≤ p.width s x, p.logbook (s x) = names K x true ∧
      (p.charge (s x) : ℝ) ≤ count (clock K x) x.1 e c ∧
      ∀ y z, Q.valid y z → ‖y‖ = 1 →
        ‖run (p.raw s x) (ReachPad h y) - ReachPad h z‖ ≤ eps x

theorem calibrated {K e c : ℕ} (hp : p.Performs s K e c)
    {x : Instance} (hx : valid x) :
    let Q := GateBounds.narrow Main.data x.1 x.2.1
    ∃ h : Q.wires ≤ p.width s x, ∃ k : ℕ,
      Billed (Extended (Lock T)) (p.circuit s x) k (names K x true) ∧
      (k:ℝ) ≤ 2*(x.1:ℝ) + count (clock K x) x.1 e c ∧
      x.1 ≤ (p.circuit s x).length ∧
      ∀ y z, Q.valid y z → ‖y‖ = 1 →
        ‖run (p.circuit s x) (ReachPad h y) - ReachPad h z‖ ≤ eps x := by sorry

end Page
end FourierSchur.MainSpacePrint

end
end

-- Main Space Print Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single binary table for labelled submachine calls and literal
ordinary subcircuits. The first component of a label specifies its
library row. The full label, including occurrence data, stays in the
bill even when that row is reused. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSpacePrint
open Model QueryPhysical EffectiveLibraryBits TMList SmallUniform
open TransformReduction (Machine Box data widths)
open RowCircuitGenerator (Address)
open InteractionLayerNext (Printed)
open RecursiveTransform (select selector)
open RowEncoding (Lock)
open RecursiveCompiler (leave)
variable {T A P : Machine} {l : List Address} {u : Box}

def coded (T P : Machine) : Machine :=
  select (fun i => P i.unpair.2) (fun i => T i.unpair.2.unpair.1)
    (fun i => decide (i.unpair.1 = 1))

def ordinary (i : ℕ) : Address := (Nat.pair 1 i,false,0)
def token (k : ℕ) : Address := (Nat.pair 0 k,false,0)

theorem print_coded (ht : Printed T) (hp : Printed P) : Printed (coded T P) := by sorry

def table (T P : Machine) : Page T where
  machine := coded T P
  toll i := if i.unpair.1 = 1 then (P i.unpair.2).2.length else 0
  labels i := if i.unpair.1 = 1 then [] else [i.unpair.2]
  billed := by
    intro i
    let B (c : Σ n, Circuit n) := Billed (Extended (Lock T)) c.2
      (if i.unpair.1 = 1 then (P i.unpair.2).2.length else 0)
      (if i.unpair.1 = 1 then [] else [i.unpair.2])
    change B (coded T P i)
    by_cases h : i.unpair.1 = 1
    · have e : coded T P i = P i.unpair.2 := by simp [coded,select,h]
      rw [e]
      simp only [B,if_pos h]
      exact .gates _
    · have e : coded T P i = T i.unpair.2.unpair.1 := by simp [coded,select,h]
      rw [e]
      simp only [B,if_neg h]
      exact .call (.seed (Lock.print _))

theorem draw_ordinary (T P : Machine) (i : ℕ) : Draws (coded T P) [ordinary i] (P i) := by sorry

theorem draw_token (T P : Machine) (i : ℕ) : Draws (coded T P) [token i] (T i.unpair.1) := by sorry

namespace Page
variable (p : Page T)

def shifted : Page T where
  machine := positioned p.machine
  toll i := p.toll i.unpair.1
  labels i := p.labels i.unpair.1
  billed i := (p.billed i.unpair.1).place (GridFlagAux.turn (Control.flat i.unpair.2 _))

theorem logbook_issue (q : ℕ) (l : List Address) :
    p.shifted.logbook (l.map (issue q)) = p.logbook l := by sorry

theorem charge_issue (q : ℕ) (l : List Address) :
    p.shifted.charge (l.map (issue q)) = p.charge l := by sorry

theorem logbook_shift (q : ℕ) (l : List Address) :
    p.logbook (l.map (shift q)) = p.logbook l := by sorry

theorem charge_shift (q : ℕ) (l : List Address) : p.charge (l.map (shift q)) = p.charge l := by sorry

theorem logbook_back (l : List Address) :
    p.logbook (backward l) = (p.logbook l).reverse := by sorry

theorem charge_back (l : List Address) : p.charge (backward l) = p.charge l := by sorry

end Page
end FourierSchur.MainSpacePrint

end
end
