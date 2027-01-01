import FourierSchur.Recursion.Create
import FourierSchur.SchurTransform.Padding

-- Recursive Compiler Swap Q
section

/-! The spectator may contain an arbitrary standard tableau T.
Recover Q,Q from T,Q by a fixed fanout. In the forward direction
the complementary tracks of T,C are discarded only after uncomputation. -/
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
open Top (taps route qTaps)
open RowRecursionPrint (bits)
variable {n d v m p a b c k : ℕ} {y : ℕ → Bool}
open Top (track source taps_read)

def page (x : Key n d v) (T : Tableaux.SYT x.1.r) : GateBounds.Pairs n :=
  ⟨x.1.l,x.1.r,x.2.2.2,T⟩
def canonical (x : Key n d v) := (FourierCode.code n).output (page x x.1.L.C)
def original (x : Key n d v) := (FourierCode.code n).output (page x x.1.Q)

theorem copy (x : Key n d v) (hx : AtBits y 0 (original x)) : Reads y (qTaps n) x.1.copyQ := by
  have u := track (page x x.1.Q) hx 2
  have w := track (page x x.1.Q) hx 3
  apply taps_read (q:=⟨x.1.l,x.1.r,x.1.Q,x.1.Q⟩) (source (page x x.1.Q) hx 0)
  · intro j
    erw [(agree x j).2.2.2.2.1]
    exact u j
  · intro j
    erw [(agree x j).2.2.2.2.2]
    exact w j
  · intro j
    erw [← (agree x j).2.2.1]
    exact u j
  · intro j
    erw [← (agree x j).2.2.2.1]
    exact w j

theorem active_cells (x : Key n d v) (j : Fin n) :
    (field (withC x) j 2).val =
      (if j.val < x.1.l.val then (RectWire.order x.1 j).2.val else 0) ∧
    (field (withC x) j 3).val =
      (if j.val < x.1.l.val then (RectWire.order x.1 j).1.val else 0) := by
  by_cases t : j.val < x.1.l.val
  · rw [if_pos t,if_pos t]
    exact RectReplace.first_cells x j t
  · simp only [withC,if_neg t,RectCreate.blank _ _ _ _ j (Nat.le_of_not_lt t),Fin.val_zero,and_self]

end FourierSchur.RecursiveCompiler.Exchange

end
end

-- Recursive Compiler Swap Grid
section

/-! The input length alone controls erasure. The ungathered address
tracks of T are left unchanged while rebuilding the canonical packet. -/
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
open Top (taps route qTaps)
open RowRecursionPrint (bits)
variable {n d v m p a b c k : ℕ} {y : ℕ → Bool}
open Top (wire start next flag rowAt colAt)

theorem grid (x : Key n d v) (hx : AtBits y 0 (original x))
    (hr : Runs (W n) (Grid.gateCost n) (Top.prepare n d) y) :
    AtBits (y ∘ wire n) 0 x.1.copyQ ∧
    Runs (W n) (Grid.gateCost n) (Grid.circuit n d) (y ∘ wire n) := by
  constructor
  · intro j
    change y (wire n (0+j.val)) = _
    rw [Nat.zero_add,wire,BinaryMap.wire,if_pos j.isLt]
    exact copy x hx j
  · intro j hj
    rw [Function.comp_apply,Top.fixed (Nat.le_add_right _ _)]
    exact hr j hj

theorem active (x : Key n d v) (hx : AtBits y 0 (original x))
    (hr : Runs (W n) (Grid.gateCost n) (Top.prepare n d) y) :
    FixedPair y (W n) ∧ ∀ j : Fin n, y (flag n j.val) = decide (j.val < x.1.l.val) := by
  obtain ⟨u,t⟩ := grid x hx hr
  have l := (concat_run t).1
  have a := firstPair_run (concat_run l).1
  refine ⟨⟨?_,?_⟩,fun j => Grid.live_run x.1 u a (concat_run (concat_run l).2).1 j⟩
  · simpa only [Function.comp_apply,Top.fixed (le_refl (W n))] using a.1
  · simpa only [Function.comp_apply,Top.fixed (Nat.le_add_right (W n) 1)] using a.2

def nils (n : ℕ) : DataBank := fun _ => fixedWord (W n) 0
def jobs (n d : ℕ) := concatAt (Grid.gateCost n) (Top.prepare n d)
  (concatAt (Top.cost n)
    (Top.choose (start n) n (flag n) (rowAt n d) (nils n))
    (Top.choose (next n) n (flag n) (colAt n d) (nils n)))
def result (n : ℕ) := taps n (Grid.header n)
  (route n 0) (route n 1) (Top.picked (start n) n) (Top.picked (next n) n)

theorem jobs_safe (n d : ℕ) : Live (W n) (Top.fee n) (jobs n d) := by
  obtain ⟨a,b,c⟩ := Top.room n
  obtain ⟨x,z⟩ := Grid.ranges n d false
  have g : Available (start n) n (bits n) (nils n) :=
    fun _ _ => (fixedWord_safe _ _ _).weaken (a.trans b)
  refine concat_safe (Top.prepare_safe n d) (concat_safe ?_ ?_)
  · exact Top.choose_safe (Top.flag_ready n) (fun i hi j hj => Top.wire_ready n _ _ (z i hi j hj)) g
  · exact Top.choose_safe ((Top.flag_ready n).weaken c)
      (fun i hi j hj => (Top.wire_ready n _ _ (x i hi j hj)).trans_le c) (lift_bank g c)

theorem result_safe (n : ℕ) : Accepts (W n+Top.fee n) (W n) (result n) := by
  have h : W n+Top.fee n=next n+Top.cost n := by unfold next start Top.fee;omega
  have u : W n≤next n+Top.cost n := h ▸ Nat.le_add_right _ _
  rw [h]
  exact Top.taps_safe ((Grid.header_ready n).weaken u)
    (lift_bank (Top.route_safe n (by decide : 0<4)) u)
    (lift_bank (Top.route_safe n (by decide : 1<4)) u)
    (lift_bank (Top.picked_ready (start n) n) (Nat.le_add_right _ _))
    (Top.picked_ready _ _)

end FourierSchur.RecursiveCompiler.Exchange

end
end

-- Recursive Compiler Swap Select
section

/-! The canonical replacement map is a concrete Boolean circuit
from a single packet to a single packet. -/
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
open FourierSchur.RecursiveCompiler.Top (start next)

def rebuild (hn : 1≤n) (d : ℕ) : BinaryMap (W n) (W n) :=
  ⟨Top.fee n,jobs n d,result n,Frames.pos hn,jobs_safe n d,result_safe n⟩

theorem selected (h : n=d*v) (hd : d≤n) (hv : v≤n) (x : Key n d v)
    (hx : AtBits y 0 (original x)) (hr : Runs (W n) (Top.fee n) (jobs n d) y) (j : Fin n) :
    Encodes y (bits n) (Top.picked (start n) n j.val) (field (withC x) j 2).val ∧
    Encodes y (bits n) (Top.picked (next n) n j.val) (field (withC x) j 3).val := by
  obtain ⟨a,b⟩ := concat_run hr
  obtain ⟨s,t⟩ := concat_run b
  obtain ⟨u,z⟩ := grid x hx a
  obtain ⟨e,q⟩ := active x hx a
  obtain ⟨r,l⟩ := Grid.coordinates (h.trans (Nat.mul_comm _ _)) hd hv x.1 u z false j
  have f := Top.picked_run s j (m:=(RectWire.order x.1 j).2.val) l (fixedWord_run e 0 _)
  have g := Top.picked_run t j (m:=(RectWire.order x.1 j).1.val) r (fixedWord_run e 0 _)
  simp only [q j,decide_eq_true_eq] at f g
  rw [(active_cells x j).1,(active_cells x j).2]
  exact ⟨f,g⟩

theorem rebuild_run (hn : 1≤n) (h : n=d*v) (hd : d≤n) (hv : v≤n) (x : Key n d v) :
    ComputesBits (rebuild hn d) (original x) (canonical x) := by
  intro y hx hr
  have u := selected h hd hv x hx hr
  exact Top.taps_read (page x x.1.L.C) (Top.source (page x x.1.Q) hx 0)
    (fun j => by erw [← (agree x j).1]; exact Top.track (page x x.1.Q) hx 0 j)
    (fun j => by erw [← (agree x j).2.1]; exact Top.track (page x x.1.Q) hx 1 j)
    (fun j => (u j).1) (fun j => (u j).2)

end FourierSchur.RecursiveCompiler.Exchange

end
end

-- Recursive Compiler Swap Print
section

/-! Both rows and output bits of the canonical replacement map
have direct polynomial time binary access. -/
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

theorem nils_fast (hf : Fast f) : BinaryBank (fun q => nils (f q)) :=
  fun {_} _ {_} hj => fixedWord_fast (recordSize_fast.comp hf) (fast_const 0) hj

theorem jobs_fast (hf : Fast f) (hg : Fast g) : TableRows (fun q => jobs (f q) (g q)) := by
  intro j hj
  exact concat_fast (Grid.gateCost_fast hf) (Top.prepare_fast hf hg)
    (fun {_} hi => concat_fast (Top.cost_fast hf)
      (Top.choose_fast (Top.start_fast hf) hf (Top.flag_fast hf) (Top.rowAt_fast hf hg) (nils_fast hf))
      (Top.choose_fast (Top.next_fast hf) hf (Top.flag_fast hf) (Top.colAt_fast hf hg) (nils_fast hf)) hi) hj

theorem result_fast (hf : Fast f) : TableBits (fun q => result (f q)) :=
  fun {_} hj => Top.taps_fast hf (Top.header_fast hf) (Top.route_fast hf 0) (Top.route_fast hf 1)
    (Top.picked_fast (Top.start_fast hf) hf) (Top.picked_fast (Top.next_fast hf) hf) hj

theorem rebuild_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 1≤f q) :
    BinaryPrinted (fun q => rebuild (hn q) (g q)) :=
  ⟨Top.fee_fast hf,fun {_} hi => jobs_fast (hf.comp TMPair.unpair.fst) (hg.comp TMPair.unpair.fst) hi,
    fun {_} hi => result_fast (hf.comp TMPair.unpair.fst) hi⟩

end FourierSchur.RecursiveCompiler.Exchange

end
end
