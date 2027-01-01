import FourierSchur.RowOperations.AppendLowerRows
import FourierSchur.Permutations.PreparationError
import FourierSchur.Recursion.PermutationCallsBill

-- Recursive Compiler Wheel Table
section

/-! Select one library for each address of the fixed printed device. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Permutation
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed Installed chain)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base calls)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered hardware access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance)
open Direct.Explicit
open Direct.Explicit.Lane (rectangle)
variable {L M r v t K e A i N n d j : ℕ} {V T U E F : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library}

theorem table_of (h : hardware V t K) : ∃ u, access V u t K := by
  have pick (M D N : ℕ) :
      ∃ lib : Library, K≤N → 0<M → 1≤D → (M:ℝ) ≤ Real.exp N → (D:ℝ) ≤ Real.exp N →
        ∃ (G R : ℕ) (δ : ℝ), G ≤ N^t ∧ R ≤ N^t ∧
          Installed V lib N M D G ((M/D+1)^3 * R) δ := by
    by_cases g : K≤N ∧ 0<M ∧ 1≤D ∧ (M:ℝ)≤Real.exp N ∧ (D:ℝ)≤Real.exp N
    · obtain ⟨lib,u⟩ := h N g.1 M D g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2
      exact ⟨lib,fun _ _ _ _ _ => u⟩
    · exact ⟨fun _ _ _ => False,fun a b c d e => (g ⟨a,b,c,d,e⟩).elim⟩
  choose u hu using pick
  exact ⟨u,fun N hn M D => hu M D N hn⟩

theorem ready (h : access V table t K) (hn : K ≤ N) (hr : 1 ≤ r)
    {a : RowHalvingScale.Call} (hc : RowHalvingScale.Valid M r N a) :
    PermutationNetwork.Ready V (joinBank table N) t N M a := by
  obtain ⟨_,hm,hM,hD,_,_,_,_,_,hd,_⟩ := hc
  obtain ⟨g,R,ε,hg,_,hi⟩ := h N hn M a.D hm (hr.trans hD) hM hd
  exact ⟨g,MainPhysical.overhead t N,ε,hg,MainPhysical.joined hi
    (fun _ _ _ hf => ⟨M,a.D,hm,hr.trans hD,hM,hd,hf⟩) (MainPhysical.union_price h hn)⟩

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Ready
section

/-! All halving and terminal tickets use one installed library at the same precision. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Permutation
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed Installed chain)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base calls)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered hardware access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance)
open Direct.Explicit
open Direct.Explicit.Lane (rectangle)
variable {L M r v t K e A i N n d j : ℕ} {V T U E F : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library}

theorem equipped (h : access V table t K) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) :
    PermutationCalls.regular V (joinBank table (L^2)) t L M r v A := by
  have hr := (RowHalvingScale.data x).2.2.1
  intro a y
  exact ready h hn (by omega) ((PermutationNetwork.accuracy x ha hB hb).1 a y)

theorem clock (hB : 0 ≤ B) (hb : 16*(factor A B+1) ≤ (L:ℝ)) :
    ((A:ℝ)+1)*L ≤ ((L^2:ℕ):ℝ) := by
  rw [Nat.cast_pow,pow_two]
  unfold factor at hb
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Bounds
section

/-! Identify both capacities at the terminal cut, including the clamp of the supplied child. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Permutation
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed Installed chain)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base calls)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered hardware access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance)
open Direct.Explicit
open Direct.Explicit.Lane (rectangle)
variable {L M r v t K e A i N n d j : ℕ} {V T U E F : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library}

open RowRecursionPrice (width boundary)
open RowHalvingScale (rect)
def bank (N d w : ℕ) : Cell :=
  rectangle (le_max_left 2 (d*w)) (le_max_left 2 d) w N

theorem bank_eq (hd : 2≤d) (hw : 1≤v) (N : ℕ) :
    bank N d v = rectangle (hd.trans (Nat.le_mul_of_pos_right d hw)) hd v N := by
  unfold bank
  have hn := hd.trans (Nat.le_mul_of_pos_right d hw)
  simp only [max_eq_right hd,max_eq_right hn]

theorem bank_run (hd : 2≤d) (hw : 1≤v) (h : ((A:ℝ)+1)*L ≤ N) :
    Direct.Enc (bank N d v) (d*v) d v (by omega) (tolerance A L) := by
  rw [bank_eq hd hw]
  exact Lane.rectangle_run _ hd hw h

theorem full_cap (x : Input L M r v) :
    PermutationCalls.highRows L r = 3*delta L r ∧
    RowRecursionChild.cap M (3*delta L r) (width M r v) = rect L M r v := by
  have t := (RowHalvingScale.areas x).2.2.2.2.2.1
  constructor
  · unfold PermutationCalls.highRows base;omega
  · exact min_eq_right t

theorem both_children (x : Input L M r v) (h : ((A:ℝ)+1)*L ≤ N) :
    let w := width M r v
    PermutationCalls.Children (bank N (3*delta L r) w) (bank N (2*delta L r) w)
      x (tolerance A L) (tolerance A L) := by
  intro w
  have hs := (RowHalvingScale.data x).2.2.2.2.2.1
  have hw : 1≤w := (RowHalvingScale.cut x).2.2.2.1
  obtain ⟨a,b⟩ := full_cap x
  have u := bank_run (d:=3*delta L r) (by omega) hw h
  have g := bank_run (d:=2*delta L r) (by omega) hw h
  unfold PermutationCalls.Children
  dsimp only
  simp only [a,b]
  exact ⟨u,g⟩

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Middle
section

/-! The two terminal machines read the same binary request as the halving loop. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Permutation
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed Installed chain)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base calls)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered hardware access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance)
open Direct.Explicit
open Direct.Explicit.Lane (rectangle)
variable {L M r v t K e A i N n d j : ℕ} {V T U E F : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library}

def block (b z : ℕ) :=
  let L := Nat.clog 2 z.unpair.1.unpair.1
  let M := z.unpair.2.unpair.1
  let r := z.unpair.2.unpair.2.unpair.1
  let v := z.unpair.2.unpair.2.unpair.2.unpair.1
  bank (L^2) (b*delta L r) (RowRecursionPrice.width M r v)

theorem block_at (b L M r v A i : ℕ) :
    block b (job L M r v A i) = bank (L^2) (b*delta L r) (RowRecursionPrice.width M r v) := by
  simp only [block,job,Nat.unpair_pair,Nat.clog_pow 2 _ (by decide)]

theorem block_print (b : ℕ) : Printed (block b) := by
  have q := TMPair.unpair.comp TMPair.unpair.fst
  have w := TMPair.unpair.comp TMPair.unpair.snd
  have u := TMPair.unpair.comp w.snd
  have y := TMPair.unpair.comp u.snd
  have l := RowHalvingPrint.small_clog.comp q.fst
  have hd := nprod (fast_const b) (RowHalvingPrint.delta_fast l.binary u.fst)
  have hv := RowHalvingPrint.width_fast w.fst u.fst y.fst
  exact Lane.rectangle_print (max_fast (fast_const 2) (nprod hd hv)) (max_fast (fast_const 2) hd)
    hv (l.pow 2) (fun _ => le_max_left _ _) (fun _ => le_max_left _ _)

theorem children (x : Input L M r v) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (i : ℕ) :
    let z := job L M r v A i
    PermutationCalls.Children (block 3 z) (block 2 z) x (tolerance A L) (tolerance A L) := by
  dsimp only
  rw [block_at,block_at]
  exact both_children x (clock hB hb)

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Addresses
section

/-! A single binary enumeration of initialization, the halving loop, and the two terminal rectangles. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Permutation
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed Installed chain)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base calls)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered hardware access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance)
open Direct.Explicit
open Direct.Explicit.Lane (rectangle)
variable {L M r v t K e A i N n d j : ℕ} {V T U E F : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library}

def device (T : Machine) := PermutationCalls.machine PermutationPreparation.machine T (block 3) (block 2)

theorem device_print (ht : Printed T) : Printed (device T) :=
  PermutationCalls.printed PermutationPreparation.machine_printed ht (block_print 3) (block_print 2)

theorem device_maps (ht : Printed T) (ho : Ordered V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (h : access V table t K)
    (hp : 0 < (A:ℝ)) (hL : 840+5*B+((A:ℝ)+1) ≤ (L:ℝ)) (i : ℕ) :
    let u := device T (job L M r v A i)
    ∀ y : InitLaunch.Domain M r v,
      let a := InitWires.src y.val
      let b := permuted (RowHalvingScale.data x).2.2.1 y
      let err := Real.exp (-(A:ℝ)*L)
      Maps u a b err ∧ Maps (Insertion.undo u) b a err := by
  intro u y
  have he : 0 ≤ tolerance A L := (Real.exp_pos _).le
  have q := PermutationCalls.action ht ho hn x ha hB hb (equipped h hn x ha hB hb)
    hp hL he he le_rfl (by rw [two_mul]) i PermutationPreparation.machine (block 3) (block 2)
    (PermutationPreparation.prepared x A i) (children x hB hb i) y
  exact ⟨q,q.reverse⟩

end FourierSchur.RecursiveCompiler.Permutation

end
end
