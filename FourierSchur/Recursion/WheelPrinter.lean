import FourierSchur.Recursion.WheelTable

-- Recursive Compiler Wheel Printer
section

/-! The billed transformations are the same ordered gate lists invoked by the loop. -/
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

open RowExtension (Paid Covers)
open RowHalvingPrint (Token decode callCode)
open RowHalvingScale (Call Valid)
open PermutationNetwork (Ready key recover)
open RowEncoding (Lock label)

theorem paid_call (hT : Ordered V T t K e) (hn : K ≤ N)
    (h : Input L M r v) {a : Call} (ha : a ∈ calls L M r v i)
    (hv : Valid M r N a) (hi : Ready V lib t N M a) :
    Paid lib (T (PermutationNetwork.key N (PermutationNetwork.recover L r v a))).2 (M*N^e) (M*N^e)
      (((M:ℝ)/r)*(N:ℝ)^e) := by
  obtain ⟨hx,he⟩ := PermutationNetwork.recover_call h ha
  let b := PermutationNetwork.recover L r v a
  have hv' : Valid M r N (RowHalvingPrint.decode b) := by rw [show RowHalvingPrint.decode b = a from he]; exact hv
  obtain ⟨hp,hb⟩ := PermutationNetwork.denominator h hx hv'
  have hz : -((b.2.2.1:ℝ)/b.2.2.2) = a.z := congrArg Call.z he
  have hm : b.1.1 = M := (congrArg (fun c : Call => c.change.cap) he).trans hv.1
  have hd : b.1.2.1 = a.change.alphabet := congrArg (fun c : Call => c.change.alphabet) he
  have hw : b.1.2.2.1 = a.change.limit := congrArg (fun c : Call => c.change.limit) he
  have hD : b.2.1 = a.D := congrArg Call.D he
  obtain ⟨G,R,δ,hg,hs⟩ := hi
  have q := hT N hn M a.change.alphabet a.change.limit a.D b.2.2.1 b.2.2.2 lib G R δ
  dsimp only at q
  rw [hz] at q
  obtain ⟨⟨_,ht⟩,_⟩ := q (PermutationNetwork.valid_input h hv) hp hb hg hs
  unfold b at hm hd hw hD
  rw [PermutationNetwork.key,hm,hd,hw,hD]
  obtain ⟨g,hg,l,hl,hs⟩ := (Ledger.traced ht).2
  have high := RowHalvingPaid.peak_le h hv.2.2.2.1 (N^e)
  unfold InteractionLayerPrice.peak at high
  rw [Nat.cast_pow] at high
  exact ⟨g,hg,l,⟨hl.1,fun k hk => (hl.2 k hk).trans high⟩,hs⟩

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Clock
section

/-! Release every labeled occurrence with its own capacity and the common peak bound. -/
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

open RowExtension (Paid Covers)
open RowHalvingPrint (Token decode callCode)
open RowHalvingScale (Call Valid)
open PermutationNetwork (Ready key recover)
open RowEncoding (Lock label)

theorem coverage (hT : Ordered V T t K e) (hn : K ≤ L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : PermutationCalls.regular V lib t L M r v A) :
    Covers (Lock T) lib (fun _ => M*(L^2)^e) (fun _ => M*(L^2)^e)
      (((M:ℝ)/r)*((L^2:ℕ):ℝ)^e) (PermutationCalls.codes L M r v A) := by
  intro b h n c hu
  cases hu
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  have h₁ : decode z ∈ calls L M r v (explicitJ L M r A) := by
    rw [← RowHalvingPrint.callCode_eq]
    exact List.mem_map_of_mem hz
  have ok := (PermutationNetwork.accuracy x ha hB hb).1 _ h₁
  have p := paid_call hT hn x h₁ ok (hs _ h₁)
  rw [PermutationNetwork.recover_token x hz] at p
  rw [(RowEncoding.tag_read L (z,A)).2]
  exact p

theorem label_count (L M r v A : ℕ) :
    (PermutationCalls.codes L M r v A).length = 2*explicitJ L M r A+4 := by
  rw [PermutationCalls.codes,List.length_map,RowHalvingPrint.callCode_length]

theorem flatten {F : Cell} {b : ℕ} {H : ℝ}
    (f : Covers (Lock T) lib (fun _ => N) (fun _ => N) H (PermutationCalls.codes L M r v A))
    (h : PermutationCalls.Budget T F (PermutationCalls.codes L M r v A) b) :
    let j := (2*explicitJ L M r A+4)*N
    Paid lib F.2 (b+j) j H := by
  obtain ⟨g,hg,hh⟩ := h
  have y := f.expand hg
  have eq : ((PermutationCalls.codes L M r v A).map (fun _ => N)).sum = (2*explicitJ L M r A+4)*N := by
    rw [List.map_const',List.sum_replicate,label_count,smul_eq_mul]
  rw [eq] at y
  exact y.relax (Nat.add_le_add_right (by omega) _)

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Ports
section

/-! Both terminal rectangles contribute three calls at their own capacities, with no expansion in the remaining fee. -/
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

open RowExtension (Paid Covers)
open RowHalvingPrint (Token decode callCode)
open RowHalvingScale (Call Valid)
open PermutationNetwork (Ready key recover)
open RowEncoding (Lock label)
open RowHalvingScale (rect)
open RowRecursionPrice (boundary width)
open Strict.UniformStop (rectangle_amount)

def expense (N n : ℕ) := amount (Binary.callAt N n)

theorem bank_bill (hd : 2≤d) (hw : 1≤v) (h : d*v ≤ M) (hm : (M:ℝ)≤Real.exp N) :
    amount (bank N d v) ≤ 7*(Lane.coefficient*M*(N+2)^5) + 3*expense N (d*v) := by
  have a := Nat.le_mul_of_pos_right d hw
  have b := Nat.le_mul_of_pos_left v (by omega : 0<d)
  rw [bank_eq hd hw]
  exact (rectangle_amount (hd.trans a) hd a b ((Nat.cast_le.mpr h).trans hm)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 7
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))) _)

def external (L M r v : ℕ) :=
  3*expense (L^2) (rect L M r v)+3*expense (L^2) (boundary L M r v)

theorem terminal_bill (x : Input L M r v) (hm : (M:ℝ)≤Real.exp (L^2:ℕ)) (A i : ℕ) :
    let z := job L M r v A i
    amount (block 3 z)+amount (block 2 z) ≤
      14*(Lane.coefficient*M*(L^2+2)^5)+external L M r v := by
  have hd := (RowHalvingScale.data x).2.2.2.2.2.1
  have hv := (RowHalvingScale.cut x).2.2.2.1
  obtain ⟨_,_,_,_,a,b,_⟩ := RowHalvingScale.areas x
  have t := bank_bill (d:=3*delta L r) (by omega) hv b hm
  have u := bank_bill (d:=2*delta L r) (by omega) hv a hm
  dsimp only
  rw [block_at,block_at]
  unfold external rect boundary
  omega

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Action
section

/-! The actual composed list dispatches the transformation labels in order and bills all remaining gates. -/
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

open RowExtension (Paid Covers)
open RowHalvingPrint (Token decode callCode)
open RowHalvingScale (Call Valid)
open PermutationNetwork (Ready key recover)
open RowEncoding (Lock label)
def material (L M r A e : ℕ) :=
  M*(L^2)^8 + 14*(Lane.coefficient*M*(L^2+2)^5)+PermutationCalls.overhead L M r A e

def area (L M r A e : ℕ) := (2*explicitJ L M r A+4)*(M*(L^2)^e)

theorem ordered_bill (ht : Printed T) (ho : Ordered V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : PermutationCalls.regular V lib t L M r v A)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    let u := device T (job L M r v A i)
    PermutationCalls.Budget T u (PermutationCalls.codes L M r v A)
      (material L M r A e + external L M r v) := by
  intro u
  let z := job L M r v A i
  have cost := PermutationCalls.ledger ht ho hn x ha hB hb hs hp i PermutationPreparation.machine
    (block 3) (block 2) (PermutationCalls.Budget.gates _) (PermutationCalls.Budget.gates _)
  have eq : PermutationCalls.after L M r v A [] [] = PermutationCalls.codes L M r v A := by
    rw [PermutationCalls.codes_eq];rfl
  rw [eq] at cost
  have hw := (PermutationCalls.closing x ha hB hb hs).1
  have a := terminal_bill x hw A i
  have hr := (RowHalvingScale.data x).2.2.1
  have init : amount (PermutationPreparation.machine z) ≤ M*(L^2)^8 :=
    PermutationPreparation.machine_rate (hr.trans x.site) (by omega) x.site
      ((Nat.cast_le.mpr x.area).trans ha) hB hb v i
  apply cost.weaken
  unfold material
  dsimp only [z] at init a ⊢
  omega

theorem device_bill (ht : Printed T) (ho : Ordered V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (h : access V table t K)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    let u := device T (job L M r v A i)
    let b := area L M r A e
    Strict.UniformStop.bothWays (joinBank table (L^2)) u
      (material L M r A e + external L M r v + b) b (((M:ℝ)/r)*((L^2:ℕ):ℝ)^e) := by
  have p := equipped h hn x ha hB hb
  have q := ordered_bill ht ho hn x ha hB hb p hp i
  exact Strict.UniformStop.dual (flatten (coverage ho hn x ha hB hb p) q)

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Terminal
section

/-! The initial alphabet also bounds every length register at the terminal inverse extension. -/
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

open RowRecursionPrint (bits)
open RowRecursionPrint.Stage (allowance)

theorem audit (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) :
    initialWidth L M r A+1≤L^2 ∧ bits M+1≤L^2 ∧ 2*explicitJ L M r A+4≤L^2 := by
  have a := (PermutationPreparation.initial_bits x.site ((Nat.cast_le.mpr x.area).trans ha) hB hb).2
  obtain ⟨_,_,_,_,g,t,_⟩ := PermutationNetwork.schedule x ha hB hb
  have hr := (RowHalvingScale.data x).2.2.1
  have u : 1 ≤ InitSchedule.size (base L r) (explicitJ L M r A) :=
    (le_trans (by unfold base;omega : 1≤base L r) (RowHalving.base_le ..))
  have h : bits M ≤ initialWidth L M r A :=
    Nat.clog_le_of_le_pow ((show M+1 ≤ InitSchedule.size (base L r) (explicitJ L M r A)+M
      by omega).trans g)
  exact ⟨a,by omega,t⟩

theorem gap_fee (hm : 1≤M) (hr : r≤M) : PermutationCalls.gap M r ≤ 171*allowance M := by
  have a := (Ledger.cheap hm).1
  have b := (Ledger.cheap hm).2
  have u : RowRecursionPrint.Split.span M ≤ allowance M :=
    (Nat.mul_le_mul_left M (AppendRoute.size_le M)).trans b
  have h : Nat.clog 2 r ≤ bits M+1 :=
    (Nat.clog_mono_right _ (hr.trans (Nat.le_succ _))).trans (Nat.le_succ _)
  have hc := (Nat.mul_le_mul_left M h).trans b
  unfold PermutationCalls.gap RowExtensionPrinter.Stage.pairSize RowHalvingPrint.pairBits
    RowHalvingPrint.sideBits RowHalvingPrint.headBits
  unfold bits at a
  omega

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Charge
section

/-! Polynomial overhead for the entire loop at a common clock. -/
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

def scale (M N e : ℕ) := M*N^(e+8)

theorem power (hn : 1≤N) {a : ℕ} (h : a≤e+8) : M*N^a ≤ scale M N e :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn h)

theorem slot (hi : initialWidth L M r A + 1 ≤ L^2) (hn : 1≤L^2) (e : ℕ) :
    PermutationCalls.slotWidth L M r A e ≤ 12*(M*(L^2)^(e+1)) := by
  have u : M*(L^2)^e ≤ M*(L^2)^(e+1) :=
    Nat.mul_le_mul_left M (Nat.pow_le_pow_right hn (by omega))
  have v : M*(initialWidth L M r A+1) ≤ M*(L^2)^(e+1) :=
    Nat.mul_le_mul_left M (hi.trans (Nat.le_self_pow (by omega) _))
  unfold PermutationCalls.slotWidth
  rw [Nat.mul_assoc 12]
  omega

theorem times (hn : 1≤N) (h : j≤N) {a k : ℕ} (ha : a+1≤e+8) :
    j*(k*(M*N^a)) ≤ k*scale M N e := by
  apply (Nat.mul_le_mul_right _ h).trans
  exact le_trans (le_of_eq (show N*(k*(M*N^a))=k*(M*N^(a+1)) by ring))
    (Nat.mul_le_mul_left _ (power hn ha))

theorem loop_fee (hi : initialWidth L M r A+1≤L^2)
    (hj : 2*explicitJ L M r A+4≤L^2) (e : ℕ) :
    PermutationCalls.charge L M r A ≤ 48*scale M (L^2) e ∧
    PermutationCalls.width L M r A e ≤ 12*scale M (L^2) e ∧
    area L M r A e ≤ scale M (L^2) e := by
  have hn : 1≤L^2 := by omega
  constructor
  · unfold PermutationCalls.charge
    rw [Nat.mul_assoc 48]
    have b := times (M:=M) (e:=e) (a:=1) (k:=48) hn (by omega : explicitJ L M r A≤L^2) (by omega)
    rw [pow_one] at b
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hi))).trans b
  constructor
  · exact (Nat.mul_le_mul_left _ (slot hi hn e)).trans (times hn (by omega) (by omega))
  · simpa only [area,one_mul] using times (M:=M) (e:=e) (a:=e) (k:=1) hn hj (by omega)

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Fee
section

/-! Normalize the occurrence and wire expenses to a single polynomial. -/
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

open RowRecursionPrint.Stage (allowance)

def constant := 45000400+14*(Lane.coefficient*3^5)

theorem rectangle_scale (hn : 1≤N) (M e : ℕ) :
    Lane.coefficient*M*(N+2)^5 ≤ (Lane.coefficient*3^5)*scale M N e := by
  have h := Nat.pow_le_pow_left (by omega : N+2 ≤ 3*N) 5
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [mul_pow,show Lane.coefficient*M*(3^5*N^5)=Lane.coefficient*3^5*(M*N^5) by ring]
  exact Nat.mul_le_mul_left _ (power hn (by omega))

theorem budget (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (e : ℕ) :
    material L M r A e + area L M r A e ≤ constant * scale M (L^2) e ∧
    area L M r A e ≤ scale M (L^2) e := by
  obtain ⟨hi,ht,hj⟩ := audit x ha hB hb
  obtain ⟨a,b,c⟩ := loop_fee hi hj e
  have hn : 1≤L^2 := by omega
  have hm : 1≤M := (by have := (RowHalvingScale.data x).2.2.2.1;omega)
  have h₁ : allowance M ≤ scale M (L^2) e := Ledger.block hn ht (by omega)
  have h₂ := gap_fee hm x.site
  have h₃ : AppendRoute.fee M = 15000000*allowance M := Nat.mul_assoc _ _ _
  have h₄ := rectangle_scale hn M e
  have h₅ := power (M:=M) (a:=8) (e:=e) hn (by omega)
  have h₆ := power (M:=M) (a:=e) (e:=e) hn (by omega)
  refine ⟨?_,c⟩
  unfold material PermutationCalls.overhead constant
  rw [Nat.add_mul,Nat.mul_assoc 14 (Lane.coefficient*3^5)]
  omega

end FourierSchur.RecursiveCompiler.Permutation

end
end
