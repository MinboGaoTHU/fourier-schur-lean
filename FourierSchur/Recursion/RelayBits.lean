import FourierSchur.Recursion.BrakeBill
import FourierSchur.Recursion.RecursionNodeBatch
import FourierSchur.Gaussian.StatePreparation

-- Recursive Compiler Relay Bits
section

/-! Record a new failure only on the active branch. The three wires are the local test, the running stop bit and a fresh permanent flag. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop.Trigger
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed)
open Toffoli (flipAt perm cx)
variable {N n m p D a b j k i : ℕ} {f g h u : ℕ → ℕ} {x y z : Fin N}
variable {C F : ℕ → Cell} {v : Cell} {δ ε : ℝ}

def post (xy : x≠y) (xz : x≠z) (yz : y≠z) : Circuit N :=
  [bitNot y] ++ triple x y z xy xz yz ++ [bitNot y] ++ [controlNot z y yz.symm]

theorem eight (xy : x≠y) (xz : x≠z) (yz : y≠z) : (post xy xz yz).length = 8 := rfl

def tick (w : Bits N) (x y z : Fin N) : Bits N :=
  let hit := w x && !(w y)
  Function.update (Function.update w z hit) y (w y || hit)

theorem record (xy : x≠y) (xz : x≠z) (yz : y≠z) (w : Bits N) (hz : w z = false) :
    run (post xy xz yz) (ket w) = ket (tick w x y z) := by
  rw [post,run_append,run_append,run_append,not_run,triple_action,not_run,controlledNot_run]
  congr 1
  funext r
  by_cases hr : r=y
  · subst r
    simp only [tick,flipAt,Function.update_self,Function.update_of_ne xy,Function.update_of_ne yz,
      Function.update_of_ne yz.symm,hz]
    cases w x <;> cases w y <;> rfl
  by_cases hs : r=z
  · subst r
    simp [tick,flipAt,xy,yz,yz.symm,hz]
  simp [tick,flipAt,hr,hs]

theorem asleep (xy : x≠y) (xz : x≠z) (yz : y≠z) (w : Bits N)
    (hy : w y = true) (hz : w z = false) : run (post xy xz yz) (ket w) = ket w := by
  rw [record xy xz yz w hz]
  have he : tick w x y z = w := by
    funext r
    by_cases h : r=y
    · subst r; simp [tick,hy]
    by_cases k : r=z
    · subst r; simp [tick,hy,yz.symm,hz]
    simp [tick,h,k]
  rw [he]

theorem inactive (xy : x≠y) (xz : x≠z) (yz : y≠z) (w : Bits N)
    (hx : w x = false) (hz : w z = false) : run (post xy xz yz) (ket w) = ket w := by
  rw [record xy xz yz w hz]
  have he : tick w x y z = w := by
    funext r
    by_cases h : r=y
    · subst r; simp [tick,hx]
    by_cases k : r=z
    · subst r; simp [tick,hx,yz.symm,hz]
    simp [tick,h,k]
  rw [he]

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Run
section

/-! Physical locations. The new history wire is at the end, after the work registers, stop bit and previous history. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop.Trigger
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed)
open Toffoli (flipAt perm cx)
variable {N n m p D a b j k i : ℕ} {f g h u : ℕ → ℕ} {x y z : Fin N}
variable {C F : ℕ → Cell} {v : Cell} {δ ε : ℝ}

abbrev index (D : ℕ) := (D+1)+(D+1)
abbrev room (D i : ℕ) := index D+1+i+1

def sense (D i p : ℕ) : Fin (room D i) := ⟨min p (index D-1),by unfold room index;omega⟩
def stop (D i : ℕ) : Fin (room D i) := ⟨index D,by unfold room;omega⟩
def slot (D i : ℕ) : Fin (room D i) := Fin.last (index D+1+i)

theorem earlier (D i p : ℕ) : sense D i p < stop D i := by
  change min p (index D-1) < index D
  unfold index;omega
theorem later (D i : ℕ) : stop D i < slot D i := by
  change index D < index D+1+i
  omega

def write (D i p : ℕ) : Cell :=
  ⟨_,post (earlier D i p).ne ((earlier D i p).trans (later D i)).ne (later D i).ne⟩

theorem write_fee (D i p : ℕ) : (write D i p).2.length = 8 :=
  eight _ _ _

theorem write_run (w : Bits (room D i)) (hz : w (slot D i) = false) (p : ℕ) :
    run (write D i p).2 (ket w) =
      ket (tick w (sense D i p) (stop D i) (slot D i)) :=
  record _ _ _ w hz

theorem write_off (w : Bits (room D i)) (hz : w (slot D i) = false)
    (hy : w (stop D i) = true) (p : ℕ) : run (write D i p).2 (ket w) = ket w :=
  asleep _ _ _ w hy hz

theorem write_hit (w : Bits (room D i)) (hz : w (slot D i) = false)
    (hy : w (stop D i) = false) (p : ℕ) :
    let b := w (sense D i p)
    run (write D i p).2 (ket w) =
      ket (Function.update (Function.update w (slot D i) b) (stop D i) b) := by
  simp only [write_run w hz,tick,hy,Bool.not_false,Bool.and_true,Bool.false_or]
  rfl

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Test
section

/-! Zero current flag and zero archive make the write operation exactly the identity on arbitrary earlier data. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop.Trigger
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed)
open Toffoli (flipAt perm cx)
variable {N n m p D a b j k i : ℕ} {f g h u : ℕ → ℕ} {x y z : Fin N}
variable {C F : ℕ → Cell} {v : Cell} {δ ε : ℝ}

theorem margin (D i : ℕ) : D ≤ room D i := by unfold room index;omega
theorem sense_at (h : p≤D) (i : ℕ) : (sense D i p).val = p := by
  apply min_eq_left
  unfold index
  omega

theorem write_clean (hn : n ≤ p) (hp : p ≤ D) (i : ℕ) (ψ : Space n) :
    run (write D i p).2 (ReachPad ((hn.trans hp).trans (margin D i)) ψ) =
      ReachPad ((hn.trans hp).trans (margin D i)) ψ := by
  erw [← NandCompiler.expand ψ,map_sum,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  erw [map_smul,map_smul,ReachPad_ket]
  apply congrArg (fun z : Space (room D i) => ψ a • z)
  refine inactive (earlier D i p).ne ((earlier D i p).trans (later D i)).ne
    (later D i).ne _ ?_ ?_
  · simp only [sense_at hp,dif_neg (not_lt.mpr hn)]
  · have hz : n ≤ (slot D i).val := by
      have he := Fin.lt_def.mp ((earlier D i p).trans (later D i))
      rw [sense_at hp] at he
      exact hn.trans he.le
    exact dif_neg (not_lt.mpr hz)

theorem write_map (hn : n ≤ p) (hp : p ≤ D) (i : ℕ) (ψ : Space n) :
    Maps (write D i p) ψ ψ 0 := by
  have he := (hn.trans hp).trans (margin D i)
  refine ⟨he,he,?_⟩
  erw [write_clean hn hp i ψ,sub_self,norm_zero]

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Law
section

/-! For each prefix the stop bit is the disjunction of the flags already written. No subsequent check changes an earlier flag. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop.Trigger
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed)
open Toffoli (flipAt perm cx)
variable {N n m p D a b j k i : ℕ} {f g h u : ℕ → ℕ} {x y z : Fin N}
variable {C F : ℕ → Cell} {v : Cell} {δ ε : ℝ}
open QueryPhysical (Library)
open RowExtension (Paid)
open Strict.UniformStop (echo echo_run echo_print guarded_paid)
open DigitalPulse.Edge.Echo (pad_zero)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (Rest)
variable {lib : Library} {H : ℝ} {J K : ℕ}

def past (D i : ℕ) (q : Fin (i+1)) : Fin (room D i) :=
  ⟨index D+1+q.val,by unfold room;omega⟩

theorem past_last (D i : ℕ) : past D i (Fin.last i) = slot D i := rfl

def ready (w : Bits (room D i)) : Prop :=
  w (slot D i) = false ∧
  (w (stop D i) = true ↔ ∃ q : Fin i, w (past D i q.castSucc) = true)

theorem prior (p : ℕ) (w : Bits (room D i)) (q : Fin i) :
    tick w (sense D i p) (stop D i) (slot D i) (past D i q.castSucc) =
      w (past D i q.castSucc) := by
  have hn : past D i q.castSucc ≠ stop D i := by
    intro h
    have ht : index D+1+q.val = index D := congrArg Fin.val h
    omega
  have hs : past D i q.castSucc ≠ slot D i := by
    intro h
    have ht : index D+1+q.val = index D+1+i := congrArg Fin.val h
    omega
  simp [tick,hn,hs]

theorem prefix_test (p : ℕ) (w : Bits (room D i)) (hw : ready w) :
    let z := tick w (sense D i p) (stop D i) (slot D i)
    run (write D i p).2 (ket w) = ket z ∧
    (∀ q : Fin i, z (past D i q.castSucc) = w (past D i q.castSucc)) ∧
    (z (slot D i) = true ↔ w (sense D i p) = true ∧
      ∀ q : Fin i, w (past D i q.castSucc) = false) ∧
    (z (stop D i) = true ↔ ∃ q : Fin (i+1), z (past D i q) = true) := by
  intro z
  have hh : z (slot D i) = (w (sense D i p) && !w (stop D i)) := by
    simp [z,tick,(later D i).ne.symm]
  have hb : z (stop D i) = (w (stop D i) || z (slot D i)) := by
    rw [hh]
    simp [z,tick]
  refine ⟨write_run w hw.1 p,prior p w,?_,?_⟩
  · rw [hh,Bool.and_eq_true,Bool.not_eq_true']
    have he := not_congr hw.2
    simp only [Bool.not_eq_true,not_exists] at he
    rw [he]
  · rw [hb,Bool.or_eq_true,hw.2]
    constructor
    · rintro (⟨q,hq⟩|he)
      · exact ⟨q.castSucc,(prior p w q).trans hq⟩
      · exact ⟨Fin.last i,he⟩
    · rintro ⟨q,hq⟩
      refine Fin.lastCases ?_ ?_ q hq
      · exact fun h => Or.inr h
      · exact fun k h => Or.inl ⟨k,(prior p w k).symm.trans h⟩

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Print
section

/-! The stop update needs eight ordinary gates, also when the history index is supplied in binary. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop.Trigger
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed)
open Toffoli (flipAt perm cx)
variable {N n m p D a b j k i : ℕ} {f g h u : ℕ → ℕ} {x y z : Fin N}
variable {C F : ℕ → Cell} {v : Cell} {δ ε : ℝ}

theorem index_fast' (hf : Fast f) : Fast (fun q => index (f q)) :=
  nplus (nplus hf (fast_const 1)) (nplus hf (fast_const 1))

theorem write_print (hf : Fast f) (hg : Fast g) (hh : Fast h) :
    Printed (fun q => write (f q) (g q) (h q)) := by
  have hy := index_fast' hf
  have hz := nplus (nplus hy (fast_const 1)) hg
  have hw := nplus hz (fast_const 1)
  have hx := PositiveFixed.min_fast hh (EffectiveLibraryBinary.nat_sub.comp
    (hy.pair (fast_const 1)))
  have flip := uniform_not (i:=fun q => stop (f q) (g q)) hw hy
  have copy := uniform_triple
    (i:=fun q => sense (f q) (g q) (h q)) (j:=fun q => stop (f q) (g q))
    (k:=fun q => slot (f q) (g q)) hw hx hy hz
    (fun _ => (earlier ..).ne) (fun _ => ((earlier ..).trans (later ..)).ne)
    (fun _ => (later ..).ne)
  have add := uniform_two (i:=fun q => slot (f q) (g q)) (j:=fun q => stop (f q) (g q))
    (perm cx) (print_perm cx) hw hz hy (fun _ => (later ..).ne.symm)
  have act := TMAdjoint.uniform_append (TMAdjoint.uniform_append
    (TMAdjoint.uniform_append flip copy) flip) add
  exact ⟨hw,act,TMAdjoint.uniform_dagger act⟩

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end
