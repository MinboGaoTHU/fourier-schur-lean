import Reference.Recursion.MarketByCapInduct

-- Recursive Compiler Market Broad Real
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One actual decoded call simultaneously supplies the physical action and the price. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Broad
open Model QueryPhysical InteractionLayerNext
open TransformReduction (Machine)
open MainPhysical (Ordered PhysicalAction)
open RowHalvingPrint (explicitJ requestAt Token decode callCode state)
open RowHalvingScale (Input Call calls Valid)
open PermutationNetwork (Ready job runAt key recover)
open RecursiveCompiler (Maps)
open RowEncoding (Lock label)
open InitLaunch (Domain)
variable {L M r v t K e N A i d : ℕ} {T V : Machine} {lib : Library}
  {a : Call} {x : Token} {θ ε : ℝ}

open MainSwap.Wide (Pool Raw)

def Ready (V : Machine) (lib : Library) (t N M : ℕ) (a : Call) :=
  ∃ G δ, G ≤ N^t ∧ Pool V lib N M a.D G δ

theorem supplied (hT : Raw V T t K e) (hn : K ≤ N)
    (h : Input L M r v) (ha : a ∈ calls L M r v i)
    (hv : Valid M r N a) (hi : Ready V lib t N M a) :
    let c := T (key N (recover L r v a))
    RowExtension.Paid lib c.2 (M*N^e) (M*N^e) (((M:ℝ)/r)*(N:ℝ)^e) ∧ PhysicalAction c M a.change.alphabet a.change.limit
      (Real.exp (-Real.pi*a.z)) (Real.exp (-(N:ℝ))) := by sorry

end FourierSchur.PermutationCalls.Broad

end
end

-- Recursive Compiler Market Broad Round
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One half step with only the jump charged as ordinary gates. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Broad
open Model QueryPhysical InteractionLayerNext
open TransformReduction (Machine)
open MainPhysical (Ordered PhysicalAction)
open RowHalvingPrint (explicitJ state initialWidth bridgeKey)
open RowHalvingScale (Input Call calls base)
open PermutationNetwork (Ready job runAt jump)
open RecursiveCompiler (Maps)
open RowRecursionPrice (tolerance)
open InitLaunch (Domain)
open InitCapacity (factor)
variable {L M r v t K e A i d d' : ℕ} {T V : Machine} {lib : Library} {B : ℝ}

open MainSwap.Wide (Pool Raw)

def regular (V : Machine) (lib : Library) (t L M r v A : ℕ) :=
  ∀ c ∈ calls L M r v (explicitJ L M r A), Ready V lib t (L^2) M c

theorem round_action (hT : Raw V T t K e) (hn : K ≤ L^2) (h : Input L M r v)
    (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A)
    (hi : i < explicitJ L M r A) :
    let j := axis L M r A i
    let z := step T L M r v A i
    (jump (bridgeKey M j)).2.length ≤ 48*M*(initialWidth L M r A+1) ∧
    ∃ hj : 2 ≤ j, ∃ hr : r ≤ j, ∀ y : Domain M r v,
      Maps z (state (by omega : 2 ≤ 2*j) (by omega) 1 y)
        (state hj hr 1 y) (3*tolerance A L) := by sorry

end FourierSchur.PermutationCalls.Broad

end
end

-- Recursive Compiler Market Broad Loop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Action and transcript of all paired levels in order. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Broad
open Model QueryPhysical
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ state initialWidth requestAt pairBits)
open RowHalvingScale (Input base)
open PermutationNetwork (job)
open RecursiveCompiler (Maps)
open RowRecursionPrice (tolerance)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open RowEncoding (Lock label)
variable {L M r v t K e A i d d' : ℕ} {T V : Machine} {lib : Library} {B : ℝ}

open MainSwap.Wide (Pool Raw)

theorem loop_action (hT : Raw V T t K e) (hn : K ≤ L^2) (h : Input L M r v)
    (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A) (j : ℕ) :
    let z := loop T (job L M r v A j)
    let J := explicitJ L M r A
    let hr : r ≤ base L r := Nat.le_add_right _ _
    let hd : 2 ≤ base L r := (RowHalvingScale.data h).2.2.1.trans hr
    (∃ g ≤ charge L M r A, Billed (Extended (Lock T)) z.2 g (transcript L M r v A)) ∧
    ∀ y : Domain M r v, Maps z
      (state (hd.trans (RowHalving.base_le _ J)) (hr.trans (RowHalving.base_le _ J)) 1 y)
      (state hd hr 1 y) (loss L M r A) := by sorry

end FourierSchur.PermutationCalls.Broad

end
end

-- Recursive Compiler Market Broad End
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Common physical terminal calls for the final four slots. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Broad
open Model QueryPhysical
open InteractionLayerNext (Printed Installed chain chain_printed)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ state pairBits)
open RowHalvingScale (Input base calls undo)
open PermutationNetwork (job)
open RecursiveCompiler (Maps permuted amount)
open RecursiveCompiler.Direct (inverseEnd Enc)
open RowRecursionPrice (tolerance retained delta boundary)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open RowEncoding (Lock label)
variable {L M r v t K e A i : ℕ} {T V E F U : Machine} {lib : Library} {B η ζ ε : ℝ}

open MainSwap.Wide (Pool Raw)

theorem closing (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hB : 0 ≤ B) (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A) :
    let N := L^2
    (M:ℝ) ≤ Real.exp N ∧ ((base L r+v:ℕ):ℝ) ≤ Real.exp N ∧
    ∃ G ε, G ≤ N^t ∧ Pool V lib N M (base L r+v) G ε := by sorry

theorem terminal (ht : Printed T) (hT : Raw V T t K e) (hn : K ≤ L^2)
    (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hB : 0 ≤ B) (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A)
    (hp : 0 < (A:ℝ)) (hL : 840+5*B+((A:ℝ)+1) ≤ (L:ℝ))
    (hη : 0 ≤ η) (hζ : 0 ≤ ζ) (E F : Machine) (i : ℕ) :
    let z := job L M r v A i
    let d := 2*delta L r
    let c := highRows L r
    let w := RowRecursionPrice.width M r v
    let hr := (RowHalvingScale.data h).2.2.1
    let hd : 1 ≤ d := (by have := (RowHalvingScale.data h).2.2.2.2.2.1; unfold d; omega)
    let hc : 1 ≤ c := by unfold c highRows; unfold d at hd; omega
    Enc (E z) (RowRecursionChild.cap M c w) c w hc η →
    Enc (F z) (boundary L M r v) d w hd ζ →
    ∀ y : Domain M r v, Maps (inverseEnd T E F z)
      (state (hr.trans (Nat.le_add_right r (delta L r))) (Nat.le_add_right _ _) 1 y)
      (permuted hr y) (6*tolerance A L + (η+ζ)) := by sorry

end FourierSchur.PermutationCalls.Broad

end
end

-- Recursive Compiler Market Broad Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Action of the actual permutation machine, including both children. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Broad
open Model QueryPhysical
open InteractionLayerNext (Printed Installed chain chain_printed)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ state pairBits)
open RowHalvingScale (Input base calls undo)
open PermutationNetwork (job)
open RecursiveCompiler (Maps permuted amount)
open RecursiveCompiler.Direct (inverseEnd Enc)
open RowRecursionPrice (tolerance retained delta boundary)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open RowEncoding (Lock label)
variable {L M r v t K e A i : ℕ} {T V E F U : Machine} {lib : Library} {B η ζ ε : ℝ}

open MainSwap.Wide (Pool Raw)

theorem action (ht : Printed T) (hT : Raw V T t K e) (hn : K ≤ L^2)
    (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hB : 0 ≤ B) (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A)
    (hp : 0 < (A:ℝ)) (hL : 840+5*B+((A:ℝ)+1) ≤ (L:ℝ))
    (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hε : ε ≤ Real.exp (-(A:ℝ)*L)/2) (hc : η+ζ ≤ 2*tolerance A L)
    (i : ℕ) (U E F : Machine) :
    let z := job L M r v A i
    Prepared (U z) h A ε → Children (E z) (F z) h η ζ →
    ∀ y : Domain M r v, Maps (machine U T E F z) (InitWires.src y.val)
      (permuted (RowHalvingScale.data h).2.2.1 y) (Real.exp (-(A:ℝ)*L)) := by sorry

end FourierSchur.PermutationCalls.Broad

end
end

-- Recursive Compiler Market Broad Meter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bill the exact number of ordinary gates alongside the ordered list of row calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Broad
open Model QueryPhysical
open InteractionLayerNext (Printed Installed chain chain_printed)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ state pairBits)
open RowHalvingScale (Input base calls undo)
open PermutationNetwork (job)
open RecursiveCompiler (Maps permuted amount)
open RecursiveCompiler.Direct (inverseEnd Enc)
open RowRecursionPrice (tolerance retained delta boundary)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open RowEncoding (Lock label)
variable {L M r v t K e A i : ℕ} {T V E F U : Machine} {lib : Library} {B η ζ ε : ℝ}

open InteractionLayerNext.Rows (directed execute pack)
open RecursiveCompiler (Cell leave)
open RowHalvingPrint (rowToken finishCode)

open MainSwap.Wide (Pool Raw)

def Meter (T : Machine) (c : Cell) (xs : List ℕ) (a : ℕ) :=
  ∃ g, Billed (Extended (Lock T)) c.2 g xs ∧ g ≤ a

variable {u w p : Cell} {x y : List ℕ} {b c f : ℕ}

theorem Meter.has (h : Meter T u x b) : Has T u x := by sorry

theorem Meter.gates (u : Cell) : Meter T u [] (amount u) := by sorry

theorem Meter.weaken (h : Meter T u x b) (hc : b ≤ c) : Meter T u x c := by sorry

theorem Meter.seq (h : Meter T u x b) (g : Meter T w y c) :
    Meter T (chain u w) (x++y) (b+c) := by sorry

theorem Meter.rev (h : Meter T u x b) : Meter T (directed u true) x.reverse b := by sorry

theorem Meter.refund (h : Meter T u x b) (g : Meter T w y c)
    (hp : Has T p (x++y)) (hl : p.2.length ≤ u.2.length + w.2.length + f) :
    Meter T p (x++y) (b+c+f) := by sorry

theorem box (T : Machine) (a b : ℕ) (s : Bool) (h : b.unpair.1 = a) :
    Meter T (directed (T a) s) [b] 0 := by sorry

theorem fixed (T : Machine) (L M r v A i : ℕ) (hi : i < 4) :
    let c := execute T i (jobRows L M r v)
    Meter T c [terminalLabel L M r v A (3-i)] 0 := by sorry

end FourierSchur.PermutationCalls.Broad

end
end

-- Recursive Compiler Market Broad Refund
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All uncalled wires are spectators. Only four row cells and the routing gates enter the transcript. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Broad
open Model QueryPhysical
open InteractionLayerNext (Printed Installed chain chain_printed)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ state pairBits)
open RowHalvingScale (Input base calls undo)
open PermutationNetwork (job)
open RecursiveCompiler (Maps permuted amount)
open RecursiveCompiler.Direct (inverseEnd Enc)
open RowRecursionPrice (tolerance retained delta boundary)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open RowEncoding (Lock label)
variable {L M r v t K e A i : ℕ} {T V E F U : Machine} {lib : Library} {B η ζ ε : ℝ}

open RecursiveCompiler
open InteractionLayerNext.Rows (execute directed)
variable {b c : ℕ} {x y : List ℕ} {p q : Cell}

open MainSwap.Wide (Pool Raw)

theorem bill_pass {d N : ℕ} (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (hv : N ≤ M)
    (ha : Meter T p x b) (hz : Meter T q y c) :
    Meter T (pass hm hn N p q) (x++y) (b+c+AppendRoute.fee M) := by sorry

theorem bill_suffix {d : ℕ} (hm : 1 ≤ M) (hs : r+d ≤ 2*M)
    (ha : Meter T p x b) (hz : Meter T q y c) :
    Meter T (Tail.suffix hm hs p q) (x++y) (b+c+AppendRoute.fee M) := by sorry

theorem middle_meter (h : Input L M r v) (A i : ℕ) (E F : Machine) :
    let z := job L M r v A i
    Meter T (Direct.middle E F z) []
      ((E z).2.length+(F z).2.length+AppendRoute.fee M) := by sorry

end FourierSchur.PermutationCalls.Broad

end
end

-- Recursive Compiler Market Broad Count
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The four terminal calls cost no additional work for idle wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Broad
open Model QueryPhysical
open InteractionLayerNext (Printed Installed chain chain_printed)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ state pairBits)
open RowHalvingScale (Input base calls undo)
open PermutationNetwork (job)
open RecursiveCompiler (Maps permuted amount)
open RecursiveCompiler.Direct (inverseEnd Enc)
open RowRecursionPrice (tolerance retained delta boundary)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open RowEncoding (Lock label)
variable {L M r v t K e A i : ℕ} {T V E F U : Machine} {lib : Library} {B η ζ ε : ℝ}

open RecursiveCompiler
open InteractionLayerNext.Rows (execute directed)
variable {b c : ℕ} {x y : List ℕ} {p q : Cell}

open MainSwap.Wide (Pool Raw)

theorem bill_begin (T : Machine) (h : Input L M r v) (A i : ℕ) :
    let f := terminalLabel L M r v A
    Meter T (Tail.beginInverse T (job L M r v A i)) [f 0,f 1]
      (0 + 0 + AppendRoute.fee M) := by sorry

theorem bill_finish (T : Machine) (h : Input L M r v) (A i : ℕ) :
    let f := terminalLabel L M r v A
    Meter T (RecursiveCompiler.recover T (job L M r v A i)) [f 2,f 3]
      (0 + 0 + AppendRoute.fee M + gap M r) := by sorry

theorem terminal_price (h : Input L M r v) (A i : ℕ) (T E F : Machine) :
    let z := job L M r v A i
    Meter T (inverseEnd T E F z) (tailKeys L M r v A [] [])
      ((E z).2.length+(F z).2.length+3*AppendRoute.fee M+gap M r) := by sorry

end FourierSchur.PermutationCalls.Broad

end
end

-- Recursive Compiler Market Broad Ledger
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual machine is billed once per subcall in order, without charging its workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Broad
open Model QueryPhysical
open InteractionLayerNext (Printed Installed chain chain_printed)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ state pairBits)
open RowHalvingScale (Input base calls undo)
open PermutationNetwork (job)
open RecursiveCompiler (Maps permuted amount)
open RecursiveCompiler.Direct (inverseEnd Enc)
open RowRecursionPrice (tolerance retained delta boundary)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open RowEncoding (Lock label)
variable {L M r v t K e A i : ℕ} {T V E F U : Machine} {lib : Library} {B η ζ ε : ℝ}

open RowHalvingPrint (callCode requestAt)
variable {b c : ℕ} {x y : List ℕ}

open MainSwap.Wide (Pool Raw)

theorem ledger (ht : Printed T) (hT : Raw V T t K e) (hn : K ≤ L^2)
    (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hB : 0 ≤ B) (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A)
    (hp : 0 < (A:ℝ)) (i : ℕ) (U E F : Machine) :
    let z := job L M r v A i
    Meter T (machine U T E F z) (codes L M r v A)
      (amount (U z) + (E z).2.length + (F z).2.length + overhead L M r A e) := by sorry

end FourierSchur.PermutationCalls.Broad

end
end

-- Recursive Compiler Market Broad Cover
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Read each occupied entry with its actual order and dimension bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Permutation.Broad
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

open MainSwap.Wide (Pool Raw)

theorem coverage (hT : Raw V T t K e) (hn : K ≤ L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : PermutationCalls.Broad.regular V lib t L M r v A) :
    Covers (Lock T) lib (fun _ => M*(L^2)^e) (fun _ => M*(L^2)^e)
      (((M:ℝ)/r)*((L^2:ℕ):ℝ)^e) (PermutationCalls.codes L M r v A) := by sorry

end FourierSchur.RecursiveCompiler.Permutation.Broad

end
end

-- Recursive Compiler Market Broad Net
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sum the real terminal costs with multiplicity without counting reserved qubits. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed)
open RowHalvingScale (Input rect fourier)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance width boundary)
open Direct.Explicit (Box)
variable {L M r v t K e A i N n d j w : ℕ} {V T : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library} {X : Family}

open Direct.Explicit
open RowEncoding (Lock)
open Permutation (material scale constant area)

open MainSwap.Wide (Pool Raw)

theorem net (X : Family) (ht : Printed T) (ho : Raw V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : PermutationCalls.Broad.regular V lib t L M r v A)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    let z := job L M r v A i
    ∃ g ≤ material L M r A e + total X L M r v,
      Billed (Extended (Lock T)) (device X T z).2 g (PermutationCalls.codes L M r v A) := by sorry

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end

-- Recursive Compiler Market Broad Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Square-constrained row requests to an arbitrary generated bank. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open MainSwap.Wide (Pool Raw)
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Type} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)

open RowRecursionPrint.Stage (allowance)
open RowExtension (Paid)
open Ledger (serial spectator)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}
open MainPhysical (Ordered access joinBank)
open Splice (gap peak)
variable {table : ℕ → ℕ → ℕ → Library}

theorem raise_four {z : ℕ} {P Q : ℝ} (h : P≤Q) (a : Ledger.Broad.four T lib J P z) :
    Ledger.Broad.four T lib J Q z := by sorry

def InstalledAt (V : Machine) (table : ℕ → ℕ → ℕ → Library) (t L M : ℕ) :=
  ∀ D : ℕ, 0<M → 1≤D → M≤D^2 → (D:ℝ)≤Real.exp (L^2:ℕ) →
    ∃ G δ, G≤(L^2)^t ∧ Pool V (joinBank table (L^2)) (L^2) M D G δ

structure Context (V T : Machine) (table : ℕ → ℕ → ℕ → Library) (t K e L m d : ℕ) (α : ℝ) : Prop where
  printed : Printed T
  ordered : Raw V T t K e
  loaded : ∀ {M}, M≤m → InstalledAt V table t L M
  large : 100≤L
  positive : 1≤d
  narrow : d≤m
  finite : m≤4^L
  bounded : (m:ℝ)≤Real.exp L
  accuracy : 0<α
  clock : Permutation.start K ⌈α⌉₊ 2 ≤ L

variable (env : Context V T table t K e L m d α)
include env

theorem area (hu : u≤m) (hw : w≤m) : ((u*w:ℕ):ℝ) ≤ Real.exp (2*L) := by sorry

theorem clocks : K≤L^2 ∧ (α+1)*L ≤ ((L^2:ℕ):ℝ) ∧
    840+5*2+(α+1)≤(L:ℝ) ∧ (m:ℝ)≤Real.exp (L^2:ℕ) := by sorry

theorem dimension (x : Input L M u s w) (h : M≤m) :
    ((s+w:ℕ):ℝ) ≤ Real.exp (L^2:ℕ) := by sorry

open Branch (height)

theorem bank (x : Input L M u s w) (h : M≤m) :
    ∃ G θ, G ≤ (L^2)^t ∧ Pool V (joinBank table (L^2))
      (L^2) M (s+w) G θ := by sorry

theorem ledger (x : Input L M u s w) (h : M≤m) (hw : w≤d) :
    Ledger.Broad.four T (joinBank table (L^2)) (M*(L^2)^e) (peak L m d e)
      (pack (L^2) L M u s w) := by sorry

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end

-- Recursive Compiler Market Broad Values
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Retain the specialized six-call and individual charge statements with the broad API. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed)
open RowHalvingScale (Input rect fourier)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance width boundary)
open Direct.Explicit (Box)
variable {L M r v t K e A i N n d j w : ℕ} {V T : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library} {X : Family}

open Direct.Explicit
open RowEncoding (Lock)
open Permutation (material scale constant area)

open MainSwap.Wide (Pool Raw)

def lengths (X : Family) (p : ℕ × ℕ) := (X p.1 p.2).2.length
def total (X : Family) (L M r v : ℕ) := ((fourier L M r v).map (lengths X)).sum

theorem six (X : Family) (L M r v : ℕ) :
    total X L M r v = 3*(X (rect L M r v) v).2.length+
      3*(X (boundary L M r v) v).2.length := by sorry

theorem named (X : Family) (hd : 2≤d) (hw : 1≤w) (h : d*w ≤ M) (hm : (M:ℝ)≤Real.exp N) (v : ℕ) :
    (endcap X N d w v).2.length ≤ Lane.coefficient*M*(N+2)^5 + 3*(X (d*w) v).2.length := by sorry

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end

-- Recursive Compiler Market Broad Fork
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compose the physical action at an internal request. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open MainSwap.Wide (Pool Raw)
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)

open RowRecursionPrint.Stage (allowance)
open RowExtension (Paid)
open Ledger (serial spectator)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}
open InteractionLayerNext (Installed)
open RowExtension.Integrated (fields_fast)
open RowRecursionChild (cap)
open Direct (guard_pos)
open Branch (branch branch_print Valid encode up_pos prepare prepare_charge ordinaryCost)
open Splice (gap peak)
open MainPhysical (joinBank)
variable {table : ℕ → ℕ → ℕ → Library}

open MainSwap.Wide (Pool Raw)

theorem lower_run (ht : Printed T) (ho : Raw V T t K e) (hk : K≤N)
    (x : Input L M u s w) (hX : complete X (tolerance α L/8)) (ha : 0<α) (hA : (α+1)*L≤N)
    (hm : (M:ℝ)≤Real.exp N) (hs : ((s+w:ℕ):ℝ)≤Real.exp N)
    (hg : G≤N^t) (hi : Pool V lib N M (s+w) G θ)
    (hb : (M:ℝ)≤Real.exp (B*L)) (hL : 840+5*B+(α+1)≤(L:ℝ))
    (hη : 0≤η) :
    let r := retained L u
    let d := 2*delta L u
    let v := width M u w
    let hd : 2≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d;omega)
    Enc F (RowRecursionChild.cap M (d+(s-u)) v) (d+(s-u)) v (by omega) η →
    Valid r d (s-u) w M hd (lower X T (pack N L M u s w) F)
      (6*tolerance α L+tolerance α L+η) := by sorry

theorem node (ht : Printed T) (ho : Raw V T t K e) (hk : K≤N)
    (x : Input L M u s w) (hX : complete X (tolerance α L/8)) (ha : 0<α) (hA : (α+1)*L≤N)
    (hm : (M:ℝ)≤Real.exp N) (hs : ((s+w:ℕ):ℝ)≤Real.exp N)
    (hg : G≤N^t) (hi : Pool V lib N M (s+w) G θ)
    (hb : (M:ℝ)≤Real.exp (B*L)) (hL : 840+5*B+(α+1)≤(L:ℝ))
    (hδ : 0≤δ) (hη : 0≤η) :
    let v := width M u w
    let p := RowRecursionPrice.rows L u s
    let hu : 1≤u := (by obtain ⟨a,b,_⟩ := RowRecursionPrice.scale x;omega)
    let hp : 1≤p := (by have g := (RowRecursionPrice.dimensions x).2.1; have := x.extend; unfold p;omega)
    Enc E (RowRecursionChild.cap M u w) u w hu δ →
    Enc F (RowRecursionChild.cap M p v) p v hp η →
    Enc (fork X T M u w (pack N L M u s w) E F) M s w (by have := x.extend;omega)
      (δ+(6*tolerance α L+tolerance α L+η)) := by sorry

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end

-- Recursive Compiler Market Broad Branch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Add both row routes and the three child visits. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open MainSwap.Wide (Pool Raw)
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)

open RowRecursionPrint.Stage (allowance)
open RowExtension (Paid)
open Ledger (serial spectator)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}
open InteractionLayerNext (Installed)
open RowExtension.Integrated (fields_fast)
open RowRecursionChild (cap)
open Direct (guard_pos)
open Branch (branch branch_print Valid encode up_pos prepare prepare_charge ordinaryCost)
open Splice (gap peak)
open MainPhysical (joinBank)
variable {table : ℕ → ℕ → ℕ → Library}

open MainSwap.Wide (Pool Raw)

theorem fork_charge (x : Input L M u s w) (hm : (M:ℝ)≤Real.exp N)
    (q : Ledger.Broad.four T lib b₀ H (pack N L M u s w))
    (he : Paid lib E.2 J X₀ H) (hf : Paid lib F.2 j Y H)
    (hg : Paid lib (X (2*delta L u*width M u w) (width M u w)).2 l Z H) :
    let z := pack N L M u s w
    Strict.UniformStop.bothWays lib (fork X T M u w z E F)
      (J+j+ordinaryCost M N b₀+3*l) (X₀+Y+4*b₀+3*Z) H := by sorry

open Branch (Setup clocks ledger bank dimension unitCost base ordinary_bound)
variable (env : Setup V T table t K e L m d α)
include env

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end

-- Recursive Compiler Market Broad Rotor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Full-space swap implementation of the rotor step of recursive substitution. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open MainSwap.Wide (Pool Raw)
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed)
open RowHalvingScale (Input rect fourier)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance width boundary)
open Direct.Explicit (Box)
variable {L M r v t K e A i N n d j w : ℕ} {V T : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library} {X : Family}

theorem equipped (h : InstalledAt V table t L M)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) :
    PermutationCalls.Broad.regular V (joinBank table (L^2)) t L M r v A := by sorry

theorem device_maps (ht : Printed T) (ho : Raw V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (h : InstalledAt V table t L M)
    (hp : 0 < (A:ℝ)) (hL : 840+5*B+((A:ℝ)+1) ≤ (L:ℝ)) (i : ℕ)
    (hf : complete X (tolerance A L/8)) :
    let u := device X T (job L M r v A i)
    ∀ y : InitLaunch.Domain M r v,
      let a := InitWires.src y.val
      let b := permuted (RowHalvingScale.data x).2.2.1 y
      let err := Real.exp (-(A:ℝ)*L)
      Maps u a b err ∧ Maps (Insertion.undo u) b a err := by sorry

open Direct.Explicit
open RowEncoding (Lock)
open Permutation (material scale constant area)

theorem tariff (X : Family) (ht : Printed T) (ho : Raw V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (h : InstalledAt V table t L M)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    let u := device X T (job L M r v A i)
    let b := constant * scale M (L^2) e
    Strict.UniformStop.bothWays (joinBank table (L^2)) u
      (b + total X L M r v) (scale M (L^2) e) (((M:ℝ)/r)*((L^2:ℕ):ℝ)^e) := by sorry

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end

-- Recursive Compiler Market Broad Orient
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Full-space swap implementation of the orient step of recursive substitution. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open MainSwap.Wide (Pool Raw)
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed)
open RowHalvingScale (Input rect fourier)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance width boundary)
open Direct.Explicit (Box)
variable {L M r v t K e A i N n d j w : ℕ} {V T : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library} {X : Family}

open RowExtension (Paid)
open Ledger (serial)
open Direct (Enc)
open InteractionLayerNext (chain_printed)
open InteractionLayerNext.Rows (directed)
open SignedTransposition (exchanged exchanged_fast exchanged_job steps)
open Strict.UniformStop (bothWays dual)
open Splice (peak raise_peak peak_bound steps_paid gap terminal terminal_action)
open Permutation (start)
variable {E : Cell} {U : Machine} {a δ : ℝ} {J k : ℕ}

theorem site_port (ht : Printed T) (ho : Raw V T t K e) (h : InstalledAt V table t L M)
    (hX : complete X (tolerance ⌈a⌉₊ L/8)) (ha : 0<a) (hB : 0≤B) (hx : ((r*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L)
    (x : Input L M r w) (hw : w ≤ d) (i : ℕ) :
    let z := job L M r w ⌈a⌉₊ i
    Permutation.exact_output x (device X T z) a ∧
    Paid (joinBank table (L^2)) (device X T z).2
      (portFee X L M r w e) (M*L^(2*(e+8))) (peak L M d e) := by sorry

theorem closing (ht : Printed T) (ho : Raw V T t K e) (h : InstalledAt V table t L M)
    (hX : complete X (tolerance ⌈a⌉₊ L/8)) (ha : 0<a) (hB : 0≤B) (hx : ((M*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L) (x : Input L M M w) (i : ℕ)
    (he : Enc E M M w (by have := (RowHalvingScale.data x).2.2.1;omega) δ)
    (hp : Paid (joinBank table (L^2)) E.2 J k (peak L M w e)) :
    let z := close X T (job L M M w ⌈a⌉₊ i) E
    (∃ hw : RectRegisters.W M ≤ z.1,
      Direct.Explicit.Restricted.Action (F:=directed z true) w hw (δ+gap a L)) ∧
    bothWays (joinBank table (L^2)) z (J+portFee X L M M w e)
      (k+M*L^(2*(e+8))) (peak L M w e) := by sorry

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end
