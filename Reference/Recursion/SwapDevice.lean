import Reference.Recursion.SwapCore

-- Recursive Compiler Swap Device
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The reversible exchange uses one compute and one uncompute.
Both appear in a single printed circuit, with a definite gate count. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7150
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Exchange
open Model SmallUniform
open RectRegisters (W Item)
open RectReplace (Key withC withQ agree)
open RectCreate (field)
open FourierSchur.RecursiveCompiler.Top (taps route qTaps)
open RowRecursionPrint (bits)
variable {n d v m p a b c k : ℕ} {y : ℕ → Bool}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}
open NandCompiler (join ket)
open InteractionLayerNext.Order (wordSize)
variable {X : Bits (wordSize n d)} {L : Bits (bits n)} {R : Bits (tall n d)}
open Direct.Explicit (Box)
open InteractionLayerNext (Printed)

def device (hn : 1≤n) (d : ℕ) : Box :=
  ⟨bridgeRoom (send hn d) (undo hn d),codec (send hn d) (undo hn d)⟩

theorem printed (hf : Fast f) (hg : Fast g) (hn : ∀ q, 1≤f q) :
    Printed (fun q => device (hn q) (g q)) := by sorry

theorem widths (hn : 1≤n) (d : ℕ) : full n d ≤ (device hn d).1 ∧ size n d ≤ (device hn d).1 := by sorry

theorem step (hn : 1≤n) (h : n=d*v) (hd : d≤n) (hv : v≤n) (x : Key n d v)
    (X : Bits (wordSize n d)) (L : Bits (bits n)) (R : Bits (tall n d)) :
    run (device hn d).2 (ReachPad (widths hn d).1 (ket (fromC x X L R))) =
      ReachPad (widths hn d).2 (ket (toQ x X L R)) := by sorry

theorem dimensions (hn : 1≤n) (hd : d≤n) :
    size n d ≤ 10*Grid.scale n ∧ full n d ≤ 15*Grid.scale n := by sorry

theorem cost (hn : 2≤n) (hd : d≤n) :
    let c := device (n:=n) (by omega) d
    c.1+c.2.length ≤ 16000*Grid.scale n := by sorry

end FourierSchur.RecursiveCompiler.Exchange

end
end

-- Recursive Compiler Swap Columns
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical spectators in a canonical-basis expansion agree
on both sides. Only the last tableau of each packet varies. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7150
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Exchange
open Model SmallUniform
open RectRegisters (W Item)
open RectReplace (Key withC withQ agree)
open RectCreate (field)
open FourierSchur.RecursiveCompiler.Top (taps route qTaps)
open RowRecursionPrint (bits)
variable {n d v m p a b c k : ℕ} {y : ℕ → Bool}
open NandCompiler (ket join)
open Tableaux (SYT)
open RectWalk (Keys amp branch)
open RectShift (front front_ket)
open RectMiddle (front_sum front_smul)
open BitCircuit (code)
open LabelConversion (Packed)
open RecursiveTransform.Front (target packed stack_join)
open PulseRoutePlace (transport_ket)
open Direct.Explicit (Box)
open Direct.Explicit.Lane (badge projection Transfer)
open InteractionLayerNext (PortAction Printed)

def mu (i : Item n d v) (a : Keys i) := (SchurBasis.μ a.2).val
def contents (i : Item n d v) (a : Keys i) :=
  code (Packed.mk (RectRegisters.pad i.l (mu i a)))
def coords (i : Item n d v) (U T : SYT i.r) :=
  (FourierCode.code n).output ⟨i.l,i.r,U,T⟩
def coeff (i : Item n d v) (a : Keys i) (U : SYT i.r) : ℂ :=
  (Canonical.vectors i.r a.2).coeff U

theorem record (i : Item n d v) (a : Keys i) (U T : SYT i.r) :
    RectRegisters.fj i.l (mu i a) U T ∘ target n d =
      join (code i.l) (join (contents i a) (coords i U T)) := by sorry

theorem expand (i : Item n d v) (a : Keys i) (T : SYT i.r) :
    Direct.Explicit.Lane.image (branch i T a) =
      ∑ U : SYT i.r, coeff i a U • ket (join (code i.l) (join (contents i a) (coords i U T))) := by sorry

theorem columns (hd : 2≤d) (i : Item n d v) (T : SYT i.r) :
    projection hd i T =
      ∑ a : Keys i, amp i a • ∑ U : SYT i.r, coeff i a U •
        ket (body n d (badge hd i a) (code i.l) (contents i a) (coords i U T)) := by sorry

end FourierSchur.RecursiveCompiler.Exchange

end
end

-- Recursive Compiler Swap Superpose
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The change of tableau is exact on the whole encoded subspace.
Repeated indices and arbitrary external linear combinations are allowed. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7150
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Exchange
open Model SmallUniform
open RectRegisters (W Item)
open RectReplace (Key withC withQ agree)
open RectCreate (field)
open FourierSchur.RecursiveCompiler.Top (taps route qTaps)
open RowRecursionPrint (bits)
variable {n d v m p a b c k : ℕ} {y : ℕ → Bool}
open NandCompiler (ket join)
open Tableaux (SYT)
open RectWalk (Keys amp branch)
open RectShift (front front_ket)
open RectMiddle (front_sum front_smul)
open BitCircuit (code)
open LabelConversion (Packed)
open RecursiveTransform.Front (target packed stack_join)
open PulseRoutePlace (transport_ket)
open Direct.Explicit (Box)
open Direct.Explicit.Lane (badge projection Transfer)
open InteractionLayerNext (PortAction Printed)

theorem change (hn : 1≤n) (h : n=d*v) (hd : 2≤d) (hd' : d≤n) (hv : v≤n)
    (i : Item n d v) :
    run (device hn d).2 (ReachPad (widths hn d).1
      (RectShift.front i.copyQ (projection hd i i.L.C))) =
    ReachPad (widths hn d).2 (projection hd i i.Q) := by sorry

theorem transfer (hn : 1≤n) (h : n=d*v) (hd : 2≤d) (hd' : d≤n) (hv : v≤n) :
    Transfer (device hn d) n d v hd := by sorry

end FourierSchur.RecursiveCompiler.Exchange

end
end
