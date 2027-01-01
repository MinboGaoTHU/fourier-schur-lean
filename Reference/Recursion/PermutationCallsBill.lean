import Reference.Recursion.PermutationCallsCall
import Reference.Recursion.RecursiveTransformIntervals

-- Permutation Calls Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact ordered tickets for the terminal circuits. Ordinary costs
exclude the literal lengths of the placed calls. Width is charged once
on the shared register. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls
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

def Has (T : Machine) (c : Cell) (xs : List ℕ) :=
  ∃ g, Billed (Extended (Lock T)) c.2 g xs

def Budget (T : Machine) (c : Cell) (xs : List ℕ) (a : ℕ) :=
  ∃ g, Billed (Extended (Lock T)) c.2 g xs ∧ g+6*c.1 ≤ a

variable {u w p : Cell} {x y : List ℕ} {b c f : ℕ}

theorem Has.gates (u : Cell) : Has T u [] := by sorry

theorem Has.seq (h : Has T u x) (g : Has T w y) : Has T (chain u w) (x++y) := by sorry

theorem Has.carry (h : Has T u x) (n : ℕ) : Has T (leave n u) x := by sorry

theorem Has.rev (h : Has T u x) : Has T (directed u true) x.reverse := by sorry

theorem Budget.has (h : Budget T u x b) : Has T u x := by sorry

theorem Budget.gates (u : Cell) : Budget T u [] (amount u) := by sorry

theorem Budget.weaken (h : Budget T u x b) (hc : b ≤ c) : Budget T u x c := by sorry

theorem Budget.seq (h : Budget T u x b) (g : Budget T w y c) :
    Budget T (chain u w) (x++y) (b+c) := by sorry

theorem Budget.rev (h : Budget T u x b) : Budget T (directed u true) x.reverse b := by sorry

theorem Budget.refund (h : Budget T u x b) (g : Budget T w y c)
    (hp : Has T p (x++y)) (hl : amount p ≤ amount u + amount w + f) :
    Budget T p (x++y) (b+c+f) := by sorry

def terminalLabel (L M r v A j : ℕ) :=
  label L (rowToken L r (base L r) v (finishCode L M r v j),A)

def jobRows (L M r v : ℕ) := pack (L^2) L M r (base L r) v

theorem box (T : Machine) (a b : ℕ) (s : Bool) (h : b.unpair.1 = a) :
    Budget T (directed (T a) s) [b] (6*(T a).1) := by sorry

theorem fixed (T : Machine) (L M r v A i : ℕ) (hi : i < 4) :
    let c := execute T i (jobRows L M r v)
    Budget T c [terminalLabel L M r v A (3-i)] (6*c.1) := by sorry

end FourierSchur.PermutationCalls

end
end

-- Permutation Calls Draw
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Flatten a batch onto its exact physical register. A zero-gate
instruction declares the common width, also in the empty case. -/
set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls.Line
open Model Control SmallUniform
open MainSpacePrint (Draws cells nested)
open TransformReduction (Machine Box)
open RowCircuitGenerator (Address block)
variable {P U : Machine} {l r : List Address} {n : ℕ} {v : Box} {q i : ℕ}

theorem next {c : Circuit n} (hw : v.1 ≤ n) (hl : Draws P l ⟨n,c⟩)
    (hr : Draws P r v) : Draws P (l++r) ⟨n,c ++ widen hw v.2⟩ := by sorry

theorem series {k : ℕ → ℕ} {ls : ℕ → List Address}
    (hl : Draws P l ⟨room k U q,[]⟩)
    (hr : ∀ i < k q, Draws P (ls i) (U (Nat.pair q i))) :
    Draws P (l ++ (List.range (k q)).flatMap ls) (build k U q) := by sorry

end FourierSchur.PermutationCalls.Line

end
end

-- Permutation Calls Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Combine the large-letter initializer, the ordered halving loop and
the inverse extension. The same list is used for all promised vectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls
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

theorem accumulated (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hB : 0 ≤ B) (hb : 16*(factor A B+1) ≤ (L:ℝ))
    (hε : ε ≤ Real.exp (-(A:ℝ)*L)/2) (hη : η+ζ ≤ 2*tolerance A L) :
    ε + (loss L M r A + (6*tolerance A L + (η+ζ))) ≤ Real.exp (-(A:ℝ)*L) := by sorry

def Prepared (u : Line.UnitGate) (h : Input L M r v) (A : ℕ) (ε : ℝ) : Prop :=
  let J := explicitJ L M r A
  let hr : r ≤ size (base L r) J := (Nat.le_add_right _ _).trans (RowHalving.base_le ..)
  let hd := (RowHalvingScale.data h).2.2.1.trans hr
  ∀ y : Domain M r v, Maps u (InitWires.src y.val) (state hd hr 1 y) ε

def Children (p q : Line.UnitGate) (h : Input L M r v) (η ζ : ℝ) : Prop :=
  let d := 2*delta L r
  let c := highRows L r
  let w := RowRecursionPrice.width M r v
  let hd : 1 ≤ d := by have := (RowHalvingScale.data h).2.2.2.2.2.1; unfold d; omega
  let hc : 1 ≤ c := by unfold c highRows; unfold d at hd; omega
  Enc p (RowRecursionChild.cap M c w) c w hc η ∧
  Enc q (boundary L M r v) d w hd ζ

theorem action (ht : Printed T) (hT : Ordered V T t K e) (hn : K ≤ L^2)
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

end FourierSchur.PermutationCalls

end
end

-- Permutation Calls Terminal Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Charge all four ordered changes, the two child encoders and the
ordinary terminal wiring. A dagger reverses the complete ticket list. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls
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

theorem bill_pass {d N : ℕ} (hm : 1 ≤ M) (hn : r+d ≤ 2*M) (hv : N ≤ M)
    (ha : Budget T p x b) (hz : Budget T q y c) :
    Budget T (pass hm hn N p q) (x++y) (b+c+AppendRoute.fee M) := by sorry

theorem bill_suffix {d : ℕ} (hm : 1 ≤ M) (hs : r+d ≤ 2*M)
    (ha : Budget T p x b) (hz : Budget T q y c) :
    Budget T (Tail.suffix hm hs p q) (x++y) (b+c+AppendRoute.fee M) := by sorry

theorem bill_steps {d n a : ℕ} (hm : 1 ≤ M) (hn : 1 ≤ RowRecursionChild.cap M n a)
    (hd : 1 ≤ d*a) (he : Has T p x) (hf : Has T q y) :
    Has T (Direct.steps hm d n a hn hd p q) (x.reverse++y) := by sorry

theorem bill_middle (h : Input L M r v) (i : ℕ)
    (he : Budget T (E (job L M r v A i)) x b)
    (hf : Budget T (F (job L M r v A i)) y c) :
    Budget T (Direct.middle E F (job L M r v A i)) (x.reverse++y) (b+c+AppendRoute.fee M) := by sorry

def tailKeys (L M r v A : ℕ) (x y : List ℕ) :=
  let f := terminalLabel L M r v A
  [f 0,f 1] ++ ((x.reverse++y) ++ [f 2,f 3])

def gap (M r : ℕ) :=
  81+15*(RowExtensionPrinter.Stage.pairSize M+pairBits M r)

def boxFee (L M r v : ℕ) (T : Machine) (j : ℕ) :=
  6*(execute T j (jobRows L M r v)).1

theorem bill_begin (T : Machine) (h : Input L M r v) (A i : ℕ) :
    let f := terminalLabel L M r v A
    Budget T (Tail.beginInverse T (job L M r v A i)) [f 0,f 1]
      (boxFee L M r v T 2 + boxFee L M r v T 3 + AppendRoute.fee M) := by sorry

theorem bill_finish (T : Machine) (h : Input L M r v) (A i : ℕ) :
    let f := terminalLabel L M r v A
    Budget T (RecursiveCompiler.recover T (job L M r v A i)) [f 2,f 3]
      (boxFee L M r v T 0 + boxFee L M r v T 1 + AppendRoute.fee M + gap M r) := by sorry

theorem tail_bill (h : Input L M r v) (i : ℕ)
    (he : Budget T (E (job L M r v A i)) x b)
    (hf : Budget T (F (job L M r v A i)) y c) :
    let W := boxFee L M r v T
    Budget T (inverseEnd T E F (job L M r v A i)) (tailKeys L M r v A x y)
      (b+c+3*AppendRoute.fee M+gap M r+(W 0+W 1+W 2+W 3)) := by sorry

end FourierSchur.PermutationCalls

end
end

-- Permutation Calls Ledger
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Complete receipt for V. Both child bills stay interleaved between
the first and second pairs of terminal changes. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationCalls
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

theorem four_bound (ht : Printed T) (hT : Ordered V T t K e) (hn : K ≤ L^2)
    (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hB : 0 ≤ B) (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A)
    (hp : 0 < (A:ℝ)) :
    let W := boxFee L M r v T
    W 0 + W 1 + W 2 + W 3 ≤ 24*(M*(L^2)^e) := by sorry

def after (L M r v A : ℕ) (x y : List ℕ) :=
  transcript L M r v A ++ tailKeys L M r v A x y

def overhead (L M r A e : ℕ) :=
  charge L M r A + 6*width L M r A e + 3*AppendRoute.fee M + gap M r + 24*(M*(L^2)^e)

theorem ledger (ht : Printed T) (hT : Ordered V T t K e) (hn : K ≤ L^2)
    (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L))
    (hB : 0 ≤ B) (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : regular V lib t L M r v A)
    (hp : 0 < (A:ℝ)) (i : ℕ) (U E F : Machine) :
    let z := job L M r v A i
    Budget T (E z) x b → Budget T (F z) y c →
    Budget T (machine U T E F z) (after L M r v A x y)
      (amount (U z) + b + c + overhead L M r A e) := by sorry

def codes (L M r v A : ℕ) :=
  (callCode L M r v (explicitJ L M r A)).map (fun p => label L (p,A))

theorem codes_eq (L M r v A : ℕ) :
    let f := terminalLabel L M r v A
    codes L M r v A = transcript L M r v A ++ [f 0,f 1,f 2,f 3] := by sorry

theorem inserted (L M r v A : ℕ) (x y : List ℕ) :
    let cs := codes L M r v A
    after L M r v A x y =
      cs.take (cs.length-2) ++ x.reverse ++ y ++ cs.drop (cs.length-2) := by sorry

end FourierSchur.PermutationCalls

end
end
