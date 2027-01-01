import FourierSchur.Recursion.RecoverQ
import FourierSchur.Recursion.GridProgram
import FourierSchur.CollectiveSwaps.Paths

-- Recursive Compiler Create
section

/-! A printed reversible preparation, without a tableau oracle or
a supplied circuit. Both the physical width and the length of the
actual list have a uniform near-linear bound. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Top
open RectRegisters (W Item pad)
open Tableaux
open HighestWeight (highest)
open RectLayout (loc loc_bijective)
open RectCreate (initial complete field)
open SmallUniform
open RowRecursionPrint (bits)
variable {n d v m k p : ℕ} {s : Shape k} {y : ℕ → Bool}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}
open Direct.Explicit (Box)
open InteractionLayerNext (Printed PortAction)
open NandCompiler (ket)
open Grid (scale)

def capacity (n d : ℕ) := W n + dest n d + fee n + 1

theorem positive (hn : 1≤n) (d : ℕ) : 0<dest n d :=
  (Frames.pos hn).trans_le (Nat.le_add_right _ _)

def create (hn : 1≤n) (d v : ℕ) : Box :=
  ⟨capacity n d,wireBridge (forward n d v) (inverse n d) (Frames.pos hn)
    (positive hn d) (Nat.lt_succ_self _)⟩

theorem create_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ q, 1≤f q) :
    Printed (fun q => create (hn q) (g q) (u q)) := by
  have w := recordSize_fast.comp hf
  have e := dest_fast hf hg
  have t : Fast (fun q => capacity (f q) (g q)) :=
    nplus (nplus (nplus w e) (fee_fast hf)) (fast_const 1)
  have p := wireBridge_print (r:=fun q => forward (f q) (g q) (u q))
    (s:=fun q => inverse (f q) (g q)) w e (fee_fast hf) t
    (forward_print hf hg hu) (inverse_print hf hg)
    (fun q => Frames.pos (hn q)) (fun q => positive (hn q) (g q))
    (fun _ => Nat.lt_succ_self _)
  exact ⟨t,p,TMAdjoint.uniform_dagger p⟩

theorem create_run (hn : 1≤n) (h : n=d*v) (hd : d≤n) (hv : v≤n) :
    PortAction (create hn d v).2 (fun i : Item n d v => ket i.input) Direct.Explicit.Lane.start 0 := by
  have a : W n ≤ capacity n d := by unfold capacity;omega
  have b : dest n d ≤ capacity n d := by unfold capacity;omega
  exact PortAction.of_exact a b (fun i =>
    wireBridge_run (Frames.pos hn) (positive hn d) (Nat.lt_succ_self _) a b
      (forward_run h hd hv i) (inverse_run i))

theorem dimensions (hn : 1≤n) (hd : d≤n) :
    W n ≤ 5*scale n ∧ dest n d ≤ 12*scale n ∧ cost n ≤ 4*scale n := by
  have a : bits n + 1 ≤ (bits n+1)^3 := Nat.le_self_pow (by decide) _
  have b : n*bits n ≤ scale n := Nat.mul_le_mul_left _ ((Nat.le_succ _).trans a)
  have c : bits n ≤ scale n := (Nat.le_mul_of_pos_left _ hn).trans b
  have w : W n ≤ 5*scale n := by
    apply (FourierCode.wires_le hn).trans
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ b
  have e : stride n d ≤ bits n+1 :=
    (Nat.clog_mono_right 2 (show d+n ≤ n+n+1 by omega)).trans (Grid.twice n)
  have g : n*stride n d ≤ scale n := Nat.mul_le_mul_left _ (e.trans a)
  refine ⟨w,?_,?_⟩
  · change W n+(bits n+(n*stride n d+W n)) ≤ _
    omega
  · unfold cost units
    rw [Nat.mul_assoc,Nat.mul_comm (bits n)]
    exact Nat.mul_le_mul_left _ b

theorem create_cost (hn : 2≤n) (hd : d≤n) (v : ℕ) :
    let c := create (n:=n) (by omega) d v
    c.1 + c.2.length ≤ 30000*scale n := by
  have hn' : 1≤n := by omega
  obtain ⟨a,b,c⟩ := dimensions hn' hd
  have r := (Grid.basics n).1
  have t : fee n ≤ 1168*scale n := by unfold fee;have := Grid.cost hn;omega
  have u := (wireBridge_fee (forward n d v) (inverse n d) (Frames.pos hn')
    (positive hn' d) (Nat.lt_succ_self _)).2
  change W n+dest n d+fee n+1+(create hn' d v).2.length ≤ _
  change (create hn' d v).2.length ≤ _ at u
  omega

end FourierSchur.RecursiveCompiler.Top

end
end
