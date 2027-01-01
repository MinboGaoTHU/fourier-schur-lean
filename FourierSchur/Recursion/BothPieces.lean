import FourierSchur.Recursion.SwapDevice
import FourierSchur.Recursion.PackedAssembly

-- Recursive Compiler Both Pieces
section

/-! Two concrete maps in the packed rectangle. The input preparation
and tableau exchange use no external calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Explicit.Lane
open Model
open RectRegisters (W Item)
open RectShift (front front_ket)
open InteractionLayerNext (PortAction chain chain_action Printed chain_printed)
open InteractionLayerNext.Rows (directed)
open RowRecursionPrice (tolerance)
variable {n d v N L : ℕ} {S R : Box} {ε δ A : ℝ}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}

def fill (hn : 1≤n) (d v : ℕ) (H : Box) : Pieces :=
  ⟨Top.create hn d v,H,Exchange.device hn d⟩

theorem other_cost (hn : 2≤n) (hd : d≤n) (v : ℕ) (H : Box) :
    fixed (fill (n:=n) (by omega) d v H) ≤ 46000*Grid.scale n + H.2.length := by
  have a := Top.create_cost (s:=(⟨∅,rfl,fun _ _ _ hc => (Finset.notMem_empty _ hc).elim⟩ : Tableaux.Shape 0)) hn hd v
  have b := Exchange.cost hn hd
  dsimp only [fixed,fill] at *
  omega

theorem encode (hn : 2≤d*v) (hd : 2≤d) (hv : 1≤v) (h : (A+1)*L≤N)
    (H : Box) (b : PortAction H.2 (upper (n:=d*v) (v:=v) hd) (lower hd) (tolerance A L/8)) :
    Enc (program hn hd N (fill (n:=d*v) (by omega) d v H)) (d*v) d v (by omega) (tolerance A L) := by
  have hs := Nat.le_mul_of_pos_right d hv
  have ht := Nat.le_mul_of_pos_left v (show 0<d by omega)
  exact three hn hd hv h _ (Top.create_run (by omega) rfl hs ht)
    b (Exchange.transfer (by omega) rfl hd hs ht)

theorem machine {N : ℕ → ℕ} (hf : Fast f) (hg : Fast g) (hu : Fast u)
    (hN : Small N) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q)
    {H : ℕ → Box} (hH : Printed H) :
    Printed (fun q => program (hn q) (hd q) (N q)
      (fill (n:=f q) (by have := hn q;omega) (g q) (u q) (H q))) := by
  have ht : ∀ q, 1≤f q := fun q => (by have := hn q;omega)
  exact bundle_print (p:=fun q => fill (ht q) (g q) (u q) (H q)) hf hg
    (Top.create_print hf hg hu ht) hH (Exchange.printed hf hg ht) (ready_print hf hg hN hn hd)

end FourierSchur.RecursiveCompiler.Direct.Explicit.Lane

end
end
