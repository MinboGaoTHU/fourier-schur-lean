import FourierSchur.Recursion.RelaySmall
import FourierSchur.Recursion.RelayGlobal

-- Recursive Compiler Relay Fee
section

/-! Remove the length of both subroutines from the wire estimate without removing their scratch. -/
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
open CutWidthProjection (Inputs)
open InitLaunch (Domain)
open RowHalvingPrint (state pairBits)
open Strict.UniformStop (column_zero)
open RowHalving (amplitude liftLabel)
variable {M r d w t L A B : ℕ} {θ : ℝ}
open InteractionLayerNext.Rows (directed)
open InteractionLayerNext (chain_length chain_width)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base)
open PermutationCalls (axis)
open PermutationNetwork (job runAt)
open RowRecursionPrice (tolerance)
open InitCapacity (factor)
variable {T V : Machine} {e : ℕ} {X : ℝ}
open PermutationCalls (ticks ticks_job ticks_small)
open PermutationCalls.Line (build)
open InteractionLayerNext (Printed)
variable {Z : Machine} {q : ℕ}
open Permutation (block block_print)
open RowHalvingScale (calls)
open PermutationPreparation (alphabet dimension)
open Direct (inverseEnd)
open RowExtension (Covers)
open RowEncoding (Lock)
open PermutationCalls (regular codes transcript)
open Ledger (serial)
open Direct.Explicit.Lane (coefficient)
open Permutation (total material external scale area constant)
open Direct.Explicit
open RowRecursionPrint (bits)
open SmallCycleControl (registers)
open PermutationCalls (Budget tailKeys)
open Permutation (idle)
open Permutation (bank bank_eq block_at)
open RowRecursionPrice (delta boundary width)
open RowHalvingScale (rect)
open QueryPhysical
open QueryPhysical (Billed)

def lastSpace (L M r A e : ℕ) := material L M r A e + 12*memoryFee M (L^2)

theorem end_space (ht : Printed T) (ho : Ordered V T t K e) (hn : K ≤ L^2)
    (x : Input L M r w) (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L)) (hX : 0 ≤ X)
    (hb : 16*(factor A X+1) ≤ (L:ℝ)) (hs : regular V lib t L M r w A)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    (endGate T (job L M r w A i)).1 ≤ lastSpace L M r A e := by
  let z := job L M r w A i
  have a := PermutationCalls.tail_bill (T:=T) (E:=block 3) (F:=block 2) (A:=A) x i
    (Budget.gates _) (Budget.gates _)
  have b := PermutationCalls.tail_bill (T:=T) (E:=idle) (F:=idle) (A:=A) x i
    (Budget.gates _) (Budget.gates _)
  have eq := delta_terminal T z
  rw [Nat.add_assoc] at eq
  refine locked_gap (a.weaken ?_) b.has eq
  have hf := PermutationCalls.four_bound ht ho hn x ha hX hb hs hp
  have hw := rooms x (PermutationCalls.closing x ha hX hb hs).1 (Permutation.audit x ha hX hb).2.1 A i
  dsimp only [z,tiles,amount,lastSpace,material,PermutationCalls.overhead] at hw hf ⊢
  omega

theorem end_paid (ht : Printed T) (ho : Ordered V T t K e) (hn : K ≤ L^2)
    (x : Input L M r w) (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L)) (hX : 0 ≤ X)
    (hb : 16*(factor A X+1) ≤ (L:ℝ)) (hs : regular V lib t L M r w A)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    let u := endGate T (job L M r w A i)
    let b := M*(L^2)^e
    Paid lib u.2 (material L M r A e + total L M r w + 4*b) (4*b)
      (((M:ℝ)/r)*((L^2:ℕ):ℝ)^e) := by
  let z := job L M r w A i
  have a := end_budget ht ho hn x ha hX hb hs hp i
  have b := PermutationCalls.tail_bill (T:=T) (E:=idle) (F:=idle) (A:=A) x i
    (Budget.gates _) (Budget.gates _)
  have eq := delta_terminal T z
  rw [Nat.add_assoc] at eq
  obtain ⟨g,hg,f⟩ := Permutation.actual_goods a.has b eq.le
  have hf := PermutationCalls.four_bound ht ho hn x ha hX hb hs hp
  have hw := Permutation.clipping x (PermutationCalls.closing x ha hX hb hs).1 A i
  have fee : g ≤ material L M r A e + total L M r w := by
    change g ≤ 0+0+_+_+_+_ at hg
    dsimp only [z,material,PermutationCalls.overhead] at hw hg hf ⊢
    omega
  have h := Permutation.coverage ho hn x ha hX hb hs
  have sub : Covers (Lock T) lib (fun _ => M*(L^2)^e) (fun _ => M*(L^2)^e)
      (((M:ℝ)/r)*((L^2:ℕ):ℝ)^e) (tailKeys L M r w A [] []) := by
    intro k hk
    apply h
    rw [PermutationCalls.codes_eq]
    exact List.mem_append.mpr (.inr hk)
  have p := sub.expand f
  have he (b : ℕ) : ((tailKeys L M r w A [] []).map (fun _ => b)).sum = 4*b := by
    change b+(b+(b+(b+0))) = 4*b
    omega
  rw [he] at p
  exact p.relax (Nat.add_le_add_right fee _)

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Price
section

/-! Pay the history writes, both copies of each controlled block and the exact ordered calls. -/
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
open CutWidthProjection (Inputs)
open InitLaunch (Domain)
open RowHalvingPrint (state pairBits)
open Strict.UniformStop (column_zero)
open RowHalving (amplitude liftLabel)
variable {M r d w t L A B : ℕ} {θ : ℝ}
open InteractionLayerNext.Rows (directed)
open InteractionLayerNext (chain_length chain_width)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base)
open PermutationCalls (axis)
open PermutationNetwork (job runAt)
open RowRecursionPrice (tolerance)
open InitCapacity (factor)
variable {T V : Machine} {e : ℕ} {X : ℝ}
open PermutationCalls (ticks ticks_job ticks_small)
open PermutationCalls.Line (build)
open InteractionLayerNext (Printed)
variable {Z : Machine} {q : ℕ}
open Permutation (block block_print)
open RowHalvingScale (calls)
open PermutationPreparation (alphabet dimension)
open Direct (inverseEnd)
open RowExtension (Covers)
open RowEncoding (Lock)
open PermutationCalls (regular codes transcript)
open Ledger (serial)
open Direct.Explicit.Lane (coefficient)
open Permutation (total material external scale area constant)
open RowRecursionPrint (bits)
open SmallCycleControl (registers)
open PermutationCalls (Budget tailKeys)
open Permutation (idle)
open Permutation (bank bank_eq block_at)
open RowRecursionPrice (delta boundary width)
open RowHalvingScale (rect)
open QueryPhysical
open QueryPhysical (Billed)

def registerFee (L M r A e : ℕ) :=
  initial L M r A + spaceFee L M r A e + lastSpace L M r A e

def invoice (D L M r w A e : ℕ) :=
  let b := M*(L^2)^e
  initial L M r A + 8 + (explicitJ L M r A * cycleFee D b (fee L M r A) +
    (2*(material L M r A e + total L M r w + 4*b)+14*(D+1)+2))

theorem wiring (ht : Printed T) (ho : Ordered V T t K e) (hn : K ≤ L^2)
    (x : Input L M r w) (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L)) (hX : 0 ≤ X)
    (hb : 16*(factor A X+1) ≤ (L:ℝ)) (hs : regular V lib t L M r w A)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    let z := job L M r w A i
    let D := rack T (endGate T) z
    D ≤ registerFee L M r A e ∧
    Paid lib (circuit T z).2 (invoice D L M r w A e)
      (2*Permutation.area L M r A e) (((M:ℝ)/r)*((L^2:ℕ):ℝ)^e) := by
  intro z D
  let b := M*(L^2)^e
  let H := ((M:ℝ)/r)*((L^2:ℕ):ℝ)^e
  have h₁ := start_pay x i A
  have h₂ := storage ho hn x ha hX hb hs i
  have h₃ := end_space ht ho hn x ha hX hb hs hp i
  have hf : (endGate T z).1 ≤ D := (le_max_right ..).trans (le_max_right ..)
  constructor
  · unfold D rack z registerFee
    dsimp only at h₁
    exact max_le (by omega) (max_le (by omega) (by omega))
  have u : Paid lib (first T (endGate T) z).2 (initial L M r A+8) 0 H := by
    apply (Paid.gates lib _ H).relax
    rw [first,chain_length,write_fee]
    exact Nat.add_le_add_right ((Nat.le_add_right ..).trans h₁) _
  have f := rounds_paid (Permutation.coverage ho hn x ha hX hb hs) x (endGate T) i
  have p := wrap_paid hf (end_paid ht ho hn x ha hX hb hs hp i)
  have s := serial (x:=first T (endGate T) z) u
    (serial (x:=rounds T (endGate T) z) (y:=wrap D (endGate T z)) f p)
  rw [show 2*Permutation.area L M r A e = 0+(explicitJ L M r A*(4*b)+2*(4*b)) by unfold Permutation.area b;ring]
  exact s

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Bound
section

/-! Absorb the recorded initialization, wire and memory charges into one polynomial. -/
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
open CutWidthProjection (Inputs)
open InitLaunch (Domain)
open RowHalvingPrint (state pairBits)
open Strict.UniformStop (column_zero)
open RowHalving (amplitude liftLabel)
variable {M r d w t L A B : ℕ} {θ : ℝ}
open InteractionLayerNext.Rows (directed)
open InteractionLayerNext (chain_length chain_width)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base)
open PermutationCalls (axis)
open PermutationNetwork (job runAt)
open RowRecursionPrice (tolerance)
open InitCapacity (factor)
variable {T V : Machine} {e : ℕ} {X : ℝ}
open PermutationCalls (ticks ticks_job ticks_small)
open PermutationCalls.Line (build)
open InteractionLayerNext (Printed)
variable {Z : Machine} {q : ℕ}
open Permutation (block block_print)
open RowHalvingScale (calls)
open PermutationPreparation (alphabet dimension)
open Direct (inverseEnd)
open RowExtension (Covers)
open RowEncoding (Lock)
open PermutationCalls (regular codes transcript)
open Ledger (serial)
open Direct.Explicit.Lane (coefficient)
open Permutation (total material external scale area constant)
open RowRecursionPrint (bits)
open SmallCycleControl (registers)
open PermutationCalls (Budget tailKeys)
open Permutation (idle)
open Permutation (bank bank_eq block_at)
open RowRecursionPrice (delta boundary width)
open RowHalvingScale (rect)
open QueryPhysical
open QueryPhysical (Billed)
variable {c : ℕ}
open Permutation (power times)

def allowance (c : ℕ) := 10^10+4012+Permutation.constant+12*(5000000000000*(1+c))

theorem base_scale (hm : 1 ≤ M) (hn : 1 ≤ N) (hc : scratch N ≤ c*N^d) (e : ℕ) :
    memoryFee M N ≤ 5000000000000*(1+c)*scale M N (e+d) := by
  have hu : M*N ≤ scale M N (e+d) := by
    simpa only [pow_one] using power (M:=M) (a:=1) (e:=e+d) hn (by omega)
  have hv : N^d ≤ scale M N (e+d) :=
    (Nat.le_mul_of_pos_left _ hm).trans (power hn (by omega))
  rw [memoryFee,Nat.mul_assoc,Nat.add_mul,one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add hu (hc.trans (Nat.mul_le_mul_left _ hv)))

theorem input_scale (hi : initialWidth L M r A + 1 ≤ L^2)
    (hj : 2*explicitJ L M r A+4 ≤ L^2) (e d : ℕ) :
    let S := scale M (L^2) (e+d)
    initial L M r A ≤ 10^10*S ∧ spaceFee L M r A e ≤ 4012*S ∧
    fee L M r A ≤ 4000*S ∧ M*(L^2)^e ≤ S := by
  intro S
  have hn : 1≤L^2 := by omega
  have hp : M*(initialWidth L M r A + 1)^3 ≤ S :=
    (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hi 3)).trans (power hn (by omega))
  have ht : M*(initialWidth L M r A+1) ≤ M*(L^2)^(e+1) :=
    Nat.mul_le_mul_left M (hi.trans (Nat.le_self_pow (by omega) _))
  have hu : fee L M r A ≤ 4000*(M*(L^2)^(e+1)) := by
    rw [fee,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ht
  have j : explicitJ L M r A + 1 ≤ L^2 := by omega
  refine ⟨?_,?_,hu.trans (Nat.mul_le_mul_left _ (power hn (by omega))),power hn (by omega)⟩
  · rw [initial,Nat.mul_assoc];exact Nat.mul_le_mul_left _ hp
  · have ha := Permutation.slot (M:=M) hi hn e
    exact (Nat.mul_le_mul_left _
      (show PermutationCalls.slotWidth L M r A e + fee L M r A ≤ 4012*(M*(L^2)^(e+1)) by
        omega)).trans (times hn j (by omega))

theorem reg_scale (x : Input L M r w) (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L))
    (hX : 0≤X) (hb : 16*(factor A X+1) ≤ (L:ℝ))
    (hc : scratch (L^2) ≤ c*(L^2)^d) (e : ℕ) :
    let S := scale M (L^2) (e+d)
    registerFee L M r A e ≤ allowance c*S ∧
    material L M r A e ≤ Permutation.constant*S ∧ Permutation.area L M r A e ≤ S := by
  intro S
  obtain ⟨hi,_,hj⟩ := Permutation.audit x ha hX hb
  obtain ⟨h,g,_⟩ := input_scale hi hj e d
  have hM := (RowHalvingScale.data x).2.2.2.1
  have ht := base_scale (M:=M) (by omega) (by omega) hc e
  have hy : scale M (L^2) e ≤ S := power (by omega) (by omega)
  obtain ⟨h₁,h₂⟩ := Permutation.budget x ha hX hb e
  have h₃ := h₁.trans (Nat.mul_le_mul_left _ hy)
  refine ⟨?_,(Nat.le_add_right ..).trans h₃,h₂.trans hy⟩
  rw [registerFee,lastSpace,allowance,Nat.add_mul,Nat.add_mul,Nat.add_mul,
    Nat.mul_assoc 12]
  change memoryFee M (L^2) ≤ _ * S at ht
  omega

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Align
section

/-! Polynomial ordinary gate bound with the Fourier lengths appearing only twice. -/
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
open CutWidthProjection (Inputs)
open InitLaunch (Domain)
open RowHalvingPrint (state pairBits)
open Strict.UniformStop (column_zero)
open RowHalving (amplitude liftLabel)
variable {M r d w t L A B : ℕ} {θ : ℝ}
open InteractionLayerNext.Rows (directed)
open InteractionLayerNext (chain_length chain_width)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base)
open PermutationCalls (axis)
open PermutationNetwork (job runAt)
open RowRecursionPrice (tolerance)
open InitCapacity (factor)
variable {T V : Machine} {e : ℕ} {X : ℝ}
open PermutationCalls (ticks ticks_job ticks_small)
open PermutationCalls.Line (build)
open InteractionLayerNext (Printed)
variable {Z : Machine} {q : ℕ}
open Permutation (block block_print)
open RowHalvingScale (calls)
open PermutationPreparation (alphabet dimension)
open Direct (inverseEnd)
open RowExtension (Covers)
open RowEncoding (Lock)
open PermutationCalls (regular codes transcript)
open Ledger (serial)
open Direct.Explicit.Lane (coefficient)
open Permutation (total material external scale area constant)
open RowRecursionPrint (bits)
open SmallCycleControl (registers)
open PermutationCalls (Budget tailKeys)
open Permutation (idle)
open Permutation (bank bank_eq block_at)
open RowRecursionPrice (delta boundary width)
open RowHalvingScale (rect)
open QueryPhysical
open QueryPhysical (Billed)
variable {c : ℕ}
open Permutation (power times)

def coefficientAll (c : ℕ) :=
  (10^10+8200+2*Permutation.constant+56*allowance c)

theorem wrap_sum {G P F U R Q S : ℕ} (hn : 1≤N) (hs : 1≤S) (hj : J≤N)
    (hg : G≤10^10*S) (hp : P ≤ Permutation.constant*S) (hf : F≤4000*S)
    (hu : U≤S) (hr : R≤allowance c*S) :
    G+8 + (J*cycleFee R U F + (2*(P+Q+4*U)+14*(R+1)+2)) ≤
      coefficientAll c*(S*N)+2*Q := by
  have h : cycleFee R U F ≤ (8060+42*allowance c)*S := by
    rw [cycleFee,Nat.add_mul,Nat.mul_assoc 42]
    omega
  have ht := Nat.mul_le_mul hj h
  rw [mul_left_comm N,mul_comm N S,Nat.add_mul,Nat.mul_assoc 42] at ht
  have h₀ := Nat.le_mul_of_pos_right S hn
  have h₁ := Nat.mul_le_mul_left Permutation.constant h₀
  have h₂ := Nat.mul_le_mul_left (allowance c) h₀
  rw [coefficientAll,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 56,Nat.mul_assoc 2]
  omega

theorem invoice_bound (x : Input L M r w) (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L))
    (hX : 0≤X) (hb : 16*(factor A X+1) ≤ (L:ℝ)) (hc : scratch (L^2) ≤ c*(L^2)^d)
    (hD : D ≤ registerFee L M r A e) :
    invoice D L M r w A e ≤ coefficientAll c*(M*(L^2)^(e+d+9))+2*total L M r w := by
  obtain ⟨hi,_,hj⟩ := Permutation.audit x ha hX hb
  obtain ⟨hg,_,hf,hu⟩ := input_scale hi hj e d
  obtain ⟨hr,hp,_⟩ := reg_scale x ha hX hb hc e
  have hn : 1 ≤ L^2 := by omega
  have hm : 1 ≤ M := by have := (RowHalvingScale.data x).2.2.2.1;omega
  have hs : 1 ≤ scale M (L^2) (e+d) := Nat.mul_pos hm (pow_pos hn _)
  have he : M*(L^2)^(e+d+9) = scale M (L^2) (e+d) * L^2 := by
    rw [show e+d+9=e+d+8+1 by omega,pow_succ,scale,← Nat.mul_assoc]
  rw [he]
  exact wrap_sum hn hs (by omega : explicitJ L M r A ≤ L^2) hg hp hf hu (hD.trans hr)

theorem charge (ht : Printed T) (ho : Ordered V T t K e) (hn : K ≤ L^2)
    (x : Input L M r w) (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L)) (hX : 0 ≤ X)
    (hb : 16*(factor A X+1) ≤ (L:ℝ)) (hs : regular V lib t L M r w A)
    (hp : 0 < (A:ℝ)) (i : ℕ)
    (hc : scratch (L^2) ≤ c*(L^2)^d) :
    Strict.UniformStop.bothWays lib (circuit T (job L M r w A i))
      (coefficientAll c*(M*L^(2*(e+d+9)))+2*total L M r w)
      (2*(M*L^(2*(e+d+8)))) (((M:ℝ)/r)*(L:ℝ)^(2*e)) := by
  obtain ⟨hd,h⟩ := wiring ht ho hn x ha hX hb hs hp i
  have hu := (reg_scale x ha hX hb hc e).2.2
  rw [Nat.cast_pow,← pow_mul] at h
  have he := invoice_bound x ha hX hb hc hd
  rw [← pow_mul] at he
  unfold scale at hu
  rw [← pow_mul] at hu
  exact Permutation.price h he (Nat.mul_le_mul_left _ hu)

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Read
section

/-! Read the flag at its actual offset after padding the reversible outputs. -/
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
open CutWidthProjection (Inputs)
open InitLaunch (Domain)
open RowHalvingPrint (state pairBits)
open Strict.UniformStop (column_zero)
open RowHalving (amplitude liftLabel)
variable {M r d w t L A B : ℕ} {θ : ℝ}
open InteractionLayerNext.Rows (directed)
open InteractionLayerNext (chain_length chain_width)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base)
open PermutationCalls (axis)
open PermutationNetwork (job runAt)
open RowRecursionPrice (tolerance)
open InitCapacity (factor)
variable {T V : Machine} {e : ℕ} {X : ℝ}
open PermutationCalls (ticks ticks_job ticks_small)
open PermutationCalls.Line (build)
open InteractionLayerNext (Printed)
variable {Z : Machine} {q : ℕ}
open Permutation (block block_print)
open RowHalvingScale (calls)
open PermutationPreparation (alphabet dimension)
open Direct (inverseEnd)
open RowExtension (Covers)
open RowEncoding (Lock)
open PermutationCalls (regular codes transcript)
open Ledger (serial)
open Direct.Explicit.Lane (coefficient)
open Permutation (total material external scale area constant)
open RowRecursionPrint (bits)
open SmallCycleControl (registers)
open PermutationCalls (Budget tailKeys)
open Permutation (idle)
open Permutation (bank bank_eq block_at)
open RowRecursionPrice (delta boundary width)
open RowHalvingScale (rect)
open QueryPhysical
open QueryPhysical (Billed)
variable {c : ℕ}
open Permutation (power times)
open VariableBack (bit)
open Tableaux (Word)
open InitLayout (Index)
open BitCircuit (code)
open RowHalvingPrint (packed)
open NandCompiler (left right join_left join_right)

def lane (p : ℕ) (w : Bits n) (D i : ℕ) : Bool :=
  Reach.zeroFill (room D i) w (sense D i p)

theorem read_at (h : p ≤ D) (u : Bits p) (v : Bits n) (b : Bool) (i : ℕ) :
    lane p (join u (join (bit b) v)) D i = b := by
  have ha : (sense D i p).val < p+(1+n) := by rw [sense_at h];omega
  unfold lane Reach.zeroFill
  rw [dif_pos ha]
  have eq : (⟨(sense D i p).val,ha⟩ : Fin (p+(1+n))) =
      right p (1+n) (left 1 n 0) := by
    apply Fin.ext
    change (sense D i p).val = p+0
    exact sense_at h i
  rw [eq,join_right,join_left]
  rfl

theorem read_collision (hd : 2≤d) (z : Index n) (x : Word z.1.val d) (h : pairBits n d≤D) :
    lane (pairBits n d) (tag hd z x) D 0 = true ↔ ¬Function.Injective x := by
  rw [tag,read_at h]
  simp [collision]

theorem read_bad (hj : 2≤j) (h : j≤d) (x : HalfRoute.Layout M d)
    (hp : pairBits M j≤D) (i : ℕ) :
    lane (pairBits M j) (recordBits (HalfRoute.mark hj h x)) D (i+1) = HalfRoute.bad j x := by
  rw [recordBits,read_at hp]
  unfold HalfRoute.mark
  split <;> simp_all

theorem stage_hit {s : ℕ} (u : Bits n) (h : n≤D) (hx : lane p u D s = true)
    (hc : bypass D (s+1) v) :
    let R := room D s
    let W := max R v.1
    let w := Reach.zeroFill R u
    ∃ w' : Bits R, run (write D s p).2 (ket w) = ket w' ∧
      w' (slot D s) = true ∧ (∀ j : Fin R, j.val < index D → w' j = w j) ∧
      run (widen (le_max_right R v.1) v.2) (ket (Reach.zeroFill W w')) =
        ket (Reach.zeroFill W w') := by
  intro R W w
  have hz : w (slot D s) = false := by
    have ha : n ≤ (slot D s).val := by change n ≤ index D+1+s;unfold index;omega
    exact dif_neg (not_lt.mpr ha)
  have hy : w (stop D s) = false := by
    have ha : n ≤ (stop D s).val := by change n ≤ index D;unfold index;omega
    exact dif_neg (not_lt.mpr ha)
  obtain ⟨w',he,hs,ht,hg⟩ := prefix_hit w hz hy hx
  exact ⟨w',he,ht,hg,hc.widened _ _ (stopped_pad w' hs (le_max_left ..)
    (by unfold room;omega))⟩

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end
