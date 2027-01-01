import Reference.Recursion.RowBounds
import Reference.Recursion.RecursiveTransformFrontOrder

-- Recursive Compiler Packed Lane
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A packed spectator for the coset call. The chosen enumeration of
function coordinates never appears in the circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Lane
open InteractionLayerNext (chain PortAction)
open Model
open NandCompiler Tableaux GateBounds SchurVariableSlice
open SchurControl SchurVariable RectFJ
open SmallUniform (PacketBoth)
variable {n d v : ℕ} {g η δ : ℝ} {F C : Box}

open LabelConversion (Packed)
open RecursiveTransform.Front (span)
open InteractionLayerNext.Order (wordSize wordOrder)
open PulseRoutePlace (transport transport_ket)
open SchurFront (VariableInput)
open Restricted (Action)

abbrev keySize (n d : ℕ) := n * Nat.clog 2 (d+n)

def useKey (n d : ℕ) (F : Box) := leave (u n) (leave (keySize n d) F)

def key (k : Fin (n+1)) (μ : Sorted k d) : Bits (keySize n d) :=
  BitCircuit.code (Packed.mk (contents n d k μ))

theorem key_injective (k : Fin (n+1)) : Function.Injective (key (d:=d) k) := by sorry

def lanes (a : VariableInput n d)
    (f : ∀ k : Fin (n+1), (Word k.val d → ℂ) → Sorted k d → Space (W n)) :=
  store (fun k : Fin (n+1) => BitCircuit.code k)
    (fun k => store (key k) (f k (a.val k)))

theorem joint (hη : 0≤η) (hw : W n ≤ F.1) (hf : Restricted.Action (F:=F) v hw η) :
    Link (useKey n d F) (fun a : RectFJ.UnitVec n d v => lanes (input a) src)
      (fun a => lanes (input a) dst) η := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end

-- Recursive Compiler Packed Exit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Packed output on the computational label side of the coherent
Fourier transformation. Reindex only in the semantic statement. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Lane
open InteractionLayerNext (chain PortAction)
open Model
open NandCompiler Tableaux GateBounds SchurVariableSlice
open SchurControl SchurVariable RectFJ
open SmallUniform (PacketBoth)
variable {n d v : ℕ} {g η δ : ℝ} {F C : Box}

open LabelConversion (Packed)
open RecursiveTransform.Front (span)
open InteractionLayerNext.Order (wordSize wordOrder)
open PulseRoutePlace (transport transport_ket)
open SchurFront (VariableInput)
open Restricted (Action)

open RecursiveTransform.Front (framed target stack_join packed)
open InteractionLayerNext.Slot (rowOrder)

def basis (hd : 2≤d) (i : RectRegisters.Branch n d v) :=
  PulseRoutePlace.transport (wordOrder n d).symm (RectRegisters.src hd i)
def image (i : RectRegisters.Branch n d v) :=
  PulseRoutePlace.transport (target n d).symm (RectRegisters.dst i)

theorem tags (k : Fin (n+1)) (μ : Sorted k d) (x : Bits (W n)) :
    NandCompiler.join (BitCircuit.code k) (NandCompiler.join (BitCircuit.code (contents n d k μ)) x) ∘ target n d =
      NandCompiler.join (BitCircuit.code k) (NandCompiler.join (key k μ) x) := by sorry

theorem inbound (a : VariableInput n d) : lanes a src = framed a := by sorry

theorem outbound (a : RectFJ.UnitVec n d v) : lanes (input a) dst = ∑ i, a.val i • image i := by sorry

theorem execute (hη : 0≤η) (hw : W n ≤ F.1) (hf : Restricted.Action (F:=F) v hw η) (d : ℕ) :
    Link (useKey n d F) (fun a : RectFJ.UnitVec n d v => framed (input a))
      (fun a => ∑ i, a.val i • image i) η := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end

-- Recursive Compiler Packed Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The coset circuit and the Fourier gate list act directly on
packed words. The endpoint uses the physical output label order. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Lane
open InteractionLayerNext (chain PortAction)
open Model
open NandCompiler Tableaux GateBounds SchurVariableSlice
open SchurControl SchurVariable RectFJ
open SmallUniform (PacketBoth)
variable {n d v : ℕ} {g η δ : ℝ} {F C : Box}

open LabelConversion (Packed)
open RecursiveTransform.Front (span)
open InteractionLayerNext.Order (wordSize wordOrder)
open PulseRoutePlace (transport transport_ket)
open SchurFront (VariableInput)
open Restricted (Action)

open RecursiveTransform.Front (framed target stack_join packed)
open InteractionLayerNext.Slot (rowOrder)

open RecursiveTransform.Front (Physical source source_eq)
open InteractionLayerNext (Printed)
open EffectiveLibraryBits SmallUniform

def applyFourier (n d : ℕ) (C F : Box) := chain C (useKey n d F)

theorem before (hd : 2≤d) (x : RectRegisters.Branch n d v → ℂ) :
    ‖∑ i, x i • basis hd i‖^2 = ∑ i, ‖x i‖^2 := by sorry

theorem after (x : RectRegisters.Branch n d v → ℂ) :
    ‖∑ i, x i • image i‖^2 = ∑ i, ‖x i‖^2 := by sorry

theorem apply_action (hd : 2≤d) (hc : Physical C n d hd δ)
    (hη : 0≤η) (hw : W n ≤ F.1) (hf : Restricted.Action (F:=F) v hw η) :
    PortAction (applyFourier n d C F).2 (basis (n:=n) (v:=v) hd) image (δ+η) := by sorry

theorem apply_print {N D : ℕ → ℕ} {V U : ℕ → Box} (hn : Fast N) (hd : Fast D)
    (hv : Printed V) (hu : Printed U) :
    Printed (fun i => applyFourier (N i) (D i) (V i) (U i)) := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end

-- Recursive Compiler Packed End
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The surviving two columns are already in output order. No final
wire permutation is used or billed. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Lane
open Model NandCompiler Tableaux
open RectRegisters (Item Branch)
open RectWalk (Keys branch amp columns)
open RectMiddle (front_sum front_smul)
open RectShift (front_ket)
open PulseRoutePlace (transport_ket)
open RecursiveTransform.Front (stack_join)
open InteractionLayerNext (PortAction)
open InteractionLayerNext.Order (wordOrder wordSize order pairSize)
open InteractionLayerNext.Slot (stack)
variable {n d v : ℕ} {S : Box} {ε : ℝ}

theorem spectator {a b c e : ℕ} (f : Fin a ≃ Fin b) (g : Fin c ≃ Fin e)
    (x : Bits b) (y : Space e) :
    PulseRoutePlace.transport (stack f g).symm (RectShift.front x y) =
      RectShift.front (x ∘ f) (PulseRoutePlace.transport g.symm y) := by sorry

def pairVector (hd : 2≤d) (i : Item n d v) (T : SYT i.r) :=
  PulseRoutePlace.transport (order n d).symm (columns hd i T)

def badge (hd : 2≤d) (i : Item n d v) (a : Keys i) :=
  SchurFront.variableWord hd i.l a.1 ∘ wordOrder n d

def projection (hd : 2≤d) (i : Item n d v) (T : SYT i.r) :=
  ∑ a : Keys i, amp i a • RectShift.front (badge hd i a) (image (branch i T a))

theorem expand (hd : 2≤d) (i : Item n d v) (T : SYT i.r) :
    ∑ a : Keys i, amp i a • RectShift.front (badge hd i a) (basis hd (branch i T a)) =
      pairVector hd i T := by sorry

def withWord (n d : ℕ) (S : Box) := leave (wordSize n d) S

theorem apply_column (hd : 2≤d) (he : 0≤ε)
    (h : PortAction S.2 (basis (n:=n) (v:=v) hd) image ε)
    (T : ∀ i : Item n d v, SYT i.r) :
    PortAction (withWord n d S).2 (fun i => pairVector hd i (T i)) (fun i => projection hd i (T i)) ε := by sorry

theorem final (hd : 2≤d) (hv : 1≤v)
    (g : PortAction S.2 (fun i : Item (d*v) d v => ket i.input)
      (fun i => pairVector hd i i.Q) ε) :
    Enc S (d*v) d v (by omega) ε := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end
