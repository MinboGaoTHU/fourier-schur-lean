import Reference.Recursion.PackedLane
import Reference.Uniformity.BranchBchRate

-- Recursive Compiler Packed Supply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Use an integer denominator determined by the shared precision.
Both physical blocks are printed on the same binary key. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 7200
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Lane
open Model SmallUniform A2TM EffectiveLibraryBits
open RecursiveTransform.Front (ordinary ordinary_print ordinary_actual ordinary_fee)
open InteractionLayerNext (Printed PortAction)
open RowRecursionPrice (tolerance)
variable {n d N L v : ℕ} {A : ℝ}

def denominator (N : ℕ) := 2^(2*N+3)
theorem denom_pos (N : ℕ) : 0<denominator N := by sorry

theorem denom_fast {f : ℕ → ℕ} (hf : Small f) :
    Fast (fun z => denominator (f z)) := by sorry

theorem enough (h : (A+1)*L≤N) : 1/(denominator N:ℝ) ≤ tolerance A L/8 := by sorry

def ready (hn : 2≤n) (hd : 2≤d) (N : ℕ) :=
  applyFourier n d (ordinary hn hd (denominator N)) (Binary.callAt N n)

theorem ready_print {f g h : ℕ → ℕ} (hf : Fast f) (hg : Fast g) (hp : Small h)
    (hn : ∀ i, 2≤f i) (hd : ∀ i, 2≤g i) :
    Printed (fun i => ready (hn i) (hd i) (h i)) := by sorry

theorem ready_port (hn : 2≤n) (hd : 2≤d) (h : (A+1)*L≤N) (v : ℕ) :
    PortAction (ready hn hd N).2 (basis (n:=n) (v:=v) hd) image
      (1/(denominator N:ℝ) + tolerance A L/8) := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end

-- Recursive Compiler Packed Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The coset work is linear in capacity with a fifth power of the
precision clock. The Fourier list is counted separately and exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Lane
open Model SmallUniform
open RecursiveTransform.Front (ordinary ordinary_fee)
open InteractionLayerNext (chain_length)
open RowRecursionPrint (bits)
variable {n d N L : ℕ} {A : ℝ}

theorem clock_size (h : (n:ℝ) ≤ Real.exp N) (hd : d ≤ n) :
    bits n ≤ 2*N+1 ∧ bits (d+n) ≤ 2*N+2 ∧ bits (denominator N) ≤ 2*N+4 := by sorry

theorem scale (h : (n:ℝ) ≤ Real.exp N) (hd : d≤n) :
    cosetFrontScale n (d+n) (denominator N) ≤ 4*6^4 * n * (N+1)^5 := by sorry

theorem cost (hn : 2≤n) (hd : 2≤d) (h : (n:ℝ) ≤ Real.exp N) (hs : d≤n) :
    (ready hn hd N).2.length ≤
      163000000*(4*6^4*n*(N+1)^5) + (Binary.callAt N n).2.length := by sorry

theorem defect (h : (A+1)*L≤N) :
    1/(denominator N:ℝ) + RowRecursionPrice.tolerance A L/8 ≤ RowRecursionPrice.tolerance A L/4 := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end

-- Recursive Compiler Packed Stages
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Retain just the Q record between the two column calls. The
canonical tableau can be recovered from the Q record. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Lane
open Model NandCompiler
open RectRegisters (W Item)
open RectShift (front front_ket)
open InteractionLayerNext (PortAction chain chain_action Printed chain_printed)
open InteractionLayerNext.Rows (directed)
open RowRecursionPrice (tolerance)
variable {n d v N L : ℕ} {S R : Box} {ε δ A : ℝ}
open RectWalk (top top_dst)
open RecursiveTransform.Front (target)
open PulseRoutePlace (transport_ket)

def start (i : Item n d v) := ket (NandCompiler.join i.copyQ (i.first ∘ target n d))
def upper (hd : 2≤d) (i : Item n d v) := RectShift.front i.copyQ (basis hd (top i))
def lower (hd : 2≤d) (i : Item n d v) := RectShift.front i.copyQ (pairVector hd i i.L.C)

def unpack (n : ℕ) (S : Box) := leave (W n) (directed S true)
def finish (n d : ℕ) (S R : Box) :=
  chain (chain (leave (W n) (withWord n d S)) R) (directed (withWord n d S) true)

def Transfer (R : Box) (n d v : ℕ) (hd : 2≤d) :=
  PortAction R.2 (fun i : Item n d v => RectShift.front i.copyQ (projection hd i i.L.C))
    (fun i => projection hd i i.Q) 0

theorem unpack_run (hd : 2≤d) (he : 0≤ε)
    (h : PortAction S.2 (basis (n:=n) (v:=v) hd) image ε) :
    PortAction (unpack n S).2 start (upper (n:=n) (v:=v) hd) ε := by sorry

theorem finish_run (hd : 2≤d) (he : 0≤ε)
    (h : PortAction S.2 (basis (n:=n) (v:=v) hd) image ε) (r : Transfer R n d v hd) :
    PortAction (finish n d S R).2 (lower (n:=n) (v:=v) hd)
      (fun i => pairVector hd i i.Q) (ε+ε) := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end

-- Recursive Compiler Packed Three
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same runtime Fourier program is used three times. The sum of
the three coset errors, the three Fourier errors and the exterior-power
error fits in the tolerance of a single boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Lane
open Model NandCompiler
open RectRegisters (W Item)
open RectShift (front front_ket)
open InteractionLayerNext (PortAction chain chain_action Printed chain_printed)
open InteractionLayerNext.Rows (directed)
open RowRecursionPrice (tolerance)
variable {n d v N L : ℕ} {S R : Box} {ε δ A : ℝ}
structure Pieces where
  init : Box
  middle : Box
  swap : Box

def bundle (n d : ℕ) (p : Pieces) (S : Box) :=
  chain (chain (chain p.init (unpack n S)) p.middle) (finish n d S p.swap)

def program (hn : 2≤n) (hd : 2≤d) (N : ℕ) (p : Pieces) :=
  bundle n d p (ready hn hd N)

theorem three (hn : 2≤d*v) (hd : 2≤d) (hv : 1≤v) (h : (A+1)*L≤N) (p : Pieces)
    (a : PortAction p.init.2 (fun i : Item (d*v) d v => ket i.input) start 0)
    (b : PortAction p.middle.2 (upper (n:=d*v) (v:=v) hd) (lower hd) (tolerance A L/8))
    (c : Transfer p.swap (d*v) d v hd) :
    Enc (program hn hd N p) (d*v) d v (by omega) (tolerance A L) := by sorry

def fixed (p : Pieces) := p.init.2.length + p.middle.2.length + p.swap.2.length

theorem exact_bill (n d : ℕ) (p : Pieces) (S : Box) :
    (bundle n d p S).2.length = fixed p + 3*S.2.length := by sorry

theorem total (hn : 2≤n) (hd : 2≤d) (h : (n:ℝ) ≤ Real.exp N) (hs : d≤n) (p : Pieces) :
    (program hn hd N p).2.length ≤ fixed p +
      3*(163000000*(4*6^4*n*(N+1)^5) + (Binary.callAt N n).2.length) := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end
