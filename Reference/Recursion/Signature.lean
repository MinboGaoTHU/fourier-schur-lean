import Reference.Recursion.Direct
import Reference.Recursion.GateReceipt
import Reference.Recursion.TapePrice

-- Recursive Compiler Signature
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A width promise on the Fourier input is sufficient at each coset. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Restricted
open InteractionLayerNext (chain PortAction)
open Model
open NandCompiler Tableaux GateBounds SchurVariableSlice
open SchurControl SchurVariable RectFJ
open SmallUniform (PacketBoth)
variable {n d v : ℕ} {g η δ : ℝ} {F C : Box}

def Action (v : ℕ) (hw : W n ≤ F.1) (η : ℝ) :=
  ∀ x y, (GateBounds.narrow Main.data n v).valid x y → ‖x‖ = 1 →
    ‖run F.2 (ReachPad hw x) - ReachPad hw y‖ ≤ η

theorem joint (hη : 0≤η) (hw : W n ≤ F.1) (hf : Action (F:=F) v hw η) :
    Link (call n d F) (fun a : RectFJ.UnitVec n d v => keep (contents n d) (input a) src)
      (fun a => keep (contents n d) (input a) dst) η := by sorry

theorem execute (hη : 0≤η) (hw : W n ≤ F.1) (hf : Action (F:=F) v hw η) (d : ℕ) :
    Link (call n d F) (fun a : RectFJ.UnitVec n d v => onImages (contents n d) (input a))
      (fun a => ∑ i, a.val i • RectRegisters.dst i) η := by sorry

theorem fj_action (hd : 2≤d) (hη : 0≤η) (hw : W n ≤ F.1)
    (hf : Action (F:=F) v hw η) (hc : Wiring C n d v hd δ) :
    PortAction (fj n d C F).2 (RectRegisters.src (N:=n) (v:=v) hd) RectRegisters.dst (δ+η) := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit.Restricted

end
end

-- Recursive Compiler Complete
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A width-restricted circuit is valid in all three positions. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Restricted
open Model NandCompiler RectRegisters RectShift RectWalk
open SmallUniform (PacketBoth)
open SchurFront (variableWord)
open InteractionLayerNext (PortAction chain chain_action)
open InteractionLayerNext.Rows (directed)
variable {M N d v : ℕ} {ε δ G : ℝ} {F S C : Box}

theorem core_run (hd : 2≤d) (he : 0≤δ) {p : Parts} (h : Ready p N d v hd δ)
    (hw : W N≤F.1) (hf : Action (F:=F) v hw δ) :
    PortAction (core N d v p F).2 (fun i : Item N d v => ket i.input) (fun i => i.final hd) (7*δ) := by sorry

theorem raw (hd : 2≤d) (hv : 1≤v) (he : 0≤δ) {p : Parts} (h : Ready p (d*v) d v hd δ)
    (hw : W (d*v)≤F.1) (hf : Action (F:=F) v hw δ) :
    PortAction (core (d*v) d v p F).2
      (fun q : RectEncoder.Label (d*v) d v => ket (RectEncoder.input q))
      (RectEncoder.output (by omega)) (7*δ) := by sorry

open RowRecursionBoundary (fit path)
open CutWidthProjection (Inputs)
variable {p : Parts}

theorem circuit_enc (hm : 1≤M) (hd : 2≤d) (hv : 1≤v) (hn : 1≤d*v)
    (hδ : 0≤δ) (h : Ready p (d*v) d v hd δ) (he : Output p.change M d v (by omega))
    (hw : W (d*v)≤F.1) (hf : Action (F:=F) v hw δ) :
    Enc (circuit hm hn p F) M d v (by omega) (7*δ) := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit.Restricted

end
end

-- Recursive Compiler Sharp
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Count every ordinary gate independently of the width and cost of the Fourier circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Restricted
open Model NandCompiler RectRegisters RectShift
open InteractionLayerNext (PortAction chain chain_action)
open RowRecursionBoundary (fit price)
open CutWidthProjection (Inputs)
open SmallUniform (PacketBoth)
variable {X : Type} {n m M N d v k : ℕ} {δ g : ℝ}
    {x : X → Space n} {y : X → Space m}

def fixed (hm : 1≤M) (hn : 1≤d*v) (p : Parts) :=
  (front hm hn).2.length + p.create.2.length + 3*p.coset.2.length +
    p.hodge.2.length + p.replace.2.length + p.change.2.length

def ordinary (M d v : ℕ) (ε : ℝ) :=
  48+W M+2*W (d*v) + RectEncoder.fee (d*v) d v ε +
    price M (d*v) d + Supplier.fee M d

theorem direct (h : Move x y k δ) :
    ∃ C : Box, PortAction C.2 x y δ ∧ C.2.length ≤ k := by sorry

theorem change (hm : 1≤M) (hd : 1≤d) (v : ℕ) :
    ∃ C, Output C M d v hd ∧ C.2.length ≤ price M (d*v) d + Supplier.fee M d := by sorry

theorem sharp (hm : 1≤M) (hd : 2≤d) (hv : 1≤v)
    (hδ : 0<δ) (hδ' : δ ≤ 1/10) :
    let hn : 1≤d*v := Nat.mul_pos (by omega) hv
    ∃ p : Parts, Ready p (d*v) d v hd δ ∧ Output p.change M d v (by omega) ∧ fixed hm hn p ≤ ordinary M d v (8*δ) := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit.Restricted

end
end

-- Recursive Compiler Parts Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compose the paid lists through every offset and reverse each inverse occurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
noncomputable section
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Restricted
open Model QueryPhysical RectRegisters SchurControl SchurVariable RectFJ
open Ledger (serial spectator)
open InteractionLayerNext (chain)
open InteractionLayerNext.Rows (directed)
variable {J K N M d v : ℕ} {H : ℝ} {lib : Library} {F : Box}

theorem pay (hm : 1≤M) (hn : 1≤d*v) (p : Parts) (h : RowExtension.Paid lib F.2 J K H) :
    RowExtension.Paid lib (circuit hm hn p F).2 (fixed hm hn p + 3*J) (3*K) H := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit.Restricted

end
end

-- Recursive Compiler Rectangle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Prepare the ordinary gates once. Supply any width-restricted Fourier
circuit afterwards, retaining both its ordinary and tensor cost. -/
set_option autoImplicit false
set_option maxHeartbeats 310000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Restricted
open Model QueryPhysical RectRegisters
variable {M d v w : ℕ} {ε g : ℝ}

def Valid (hm : 1≤M) (hd : 2≤d) (hv : 1≤v) (ε : ℝ) (p : Parts) : Prop :=
  let hn : 1≤d*v := Nat.mul_pos (by omega) hv
  fixed hm hn p ≤ ordinary M d v ε ∧
  ∀ F : Box, ∀ hw : W (d*v) ≤ F.1, Action (F:=F) v hw (ε/8) →
    let E := circuit hm hn p F
    Enc E M d v (by omega) ε ∧ E.2.length = fixed hm hn p + 3*F.2.length ∧
    ∀ lib J K H, RowExtension.Paid lib F.2 J K H →
      RowExtension.Paid lib E.2 (ordinary M d v ε + 3*J) (3*K) H

theorem enc_up {E : Box} {hd : 1≤d} (a : Enc E M d v hd (7*(ε/8))) (h : 0<ε) :
    Enc E M d v hd ε := by sorry

theorem prepare (hm : 1≤M) (hd : 2≤d) (hv : 1≤v) (hε : 0<ε) (he : ε/8≤1/10) :
    ∃ p : Parts, Valid hm hd hv ε p := by sorry

theorem narrow (h : (GateBounds.narrow Main.data (d*v) w).has g (ε/80))
    (hvw : v ≤ w) (he : 0<ε) :
    ∃ F : Box, (F.2.length:ℝ) ≤ g ∧ ∃ hw : W (d*v) ≤ F.1, Action (F:=F) v hw (ε/8) := by sorry

end FourierSchur.RecursiveCompiler.Direct.Explicit.Restricted

end
end
