import Reference.Recursion.RecursiveTransformResources

-- Recursive Compiler Splice Entry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The full-height inverse and its adjoint on all valid Fourier packets, with the same occurrence ledger. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Splice
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_width chain_length)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open QueryPhysical (Library)
open RowExtension (Paid)
open Ledger (serial)
open Direct (Enc)
open InitLaunch (Domain)
open RowHalvingScale (Input)
open PermutationNetwork (job)
open SignedTransposition (steps tableaux images)
open Permutation (device total start)
open MainPhysical (Ordered access joinBank)
variable {L M r w d A i m N n K e t J j k X Y Z : ℕ} {H δ ε a B : ℝ}
variable {U T V : Machine} {lib : Library} {table : ℕ → ℕ → ℕ → Library}
open Strict.UniformStop (bothWays dual)
open RecursionNode (Site convertPair)
open SignedTransposition (exchanged exchanged_fast exchanged_job)
open RowRecursionChild (cap)
variable {E : Cell} {s u : ℕ}

def close (T : Machine) (q : ℕ) (E : Cell) := terminal E (Permutation.device T q)

theorem close_print (ht : Printed T) (hu : Printed U) :
    Printed (fun q => close T q (U q)) := by sorry

theorem closing (ht : Printed T) (ho : Ordered V T t K e) (h : access V table t K)
    (ha : 0<a) (hB : 0≤B) (hx : ((M*w:ℕ):ℝ) ≤ Real.exp (B*L))
    (hL : start K ⌈a⌉₊ B ≤ L) (x : Input L M M w) (i : ℕ)
    (he : Enc E M M w (by have := (RowHalvingScale.data x).2.2.1;omega) δ)
    (hp : Paid (joinBank table (L^2)) E.2 J X (peak L M w e)) :
    let z := close T (job L M M w ⌈a⌉₊ i) E
    (∃ hw : RectRegisters.W M ≤ z.1,
      Direct.Explicit.Restricted.Action (F:=directed z true) w hw (δ+gap a L)) ∧
    bothWays (joinBank table (L^2)) z (J+portFee L M M w e)
      (X+M*L^(2*(e+8))) (peak L M w e) := by sorry

end FourierSchur.RecursiveCompiler.Splice

end
end

-- Recursive Compiler Splice Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A dyadic precision with an exact exponent for the actual small Fourier gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Splice
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_width chain_length)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open QueryPhysical (Library)
open RowExtension (Paid)
open Ledger (serial)
open Direct (Enc)
open InitLaunch (Domain)
open RowHalvingScale (Input)
open PermutationNetwork (job)
open SignedTransposition (steps tableaux images)
open Permutation (device total start)
open MainPhysical (Ordered access joinBank)
variable {L M r w d A i m N n K e t J j k X Y Z : ℕ} {H δ ε a B : ℝ}
variable {U T V : Machine} {lib : Library} {table : ℕ → ℕ → ℕ → Library}
open Strict.UniformStop (bothWays dual)
open RecursionNode (Site convertPair)
open SignedTransposition (exchanged exchanged_fast exchanged_job)
open RowRecursionChild (cap)
variable {E : Cell} {s u : ℕ}
open RowRecursionPrint (bits)
open RowRecursionPrice (tolerance)
open Direct.Explicit
open RecursionNodePrint (usable usable_iff)

def dyadic (n N : ℕ) : ℝ := ((n:ℝ)+1)/(2:ℝ)^Binary.precision N n

theorem dyadic_ok (hn : 1≤N) (n : ℕ) :
    0 < dyadic n N ∧ dyadic n N ≤ 1/10 ∧
    capExponent n (dyadic n N) = Binary.precision N n := by sorry

theorem log_cost (n N : ℕ) :
    Real.log (n/dyadic n N) ≤ Binary.precision N n := by sorry

theorem exact_rate (ha : 0<a) (hr : RawRate a s) (hn : 2≤n) (hN : 1≤N) :
    ((Binary.callAt N n).2.length:ℝ) ≤
      baseConstant a s*(n:ℝ)^4*(Binary.precision N n:ℝ)^(s+3) := by sorry

end FourierSchur.RecursiveCompiler.Splice

end
end

-- Recursive Compiler Splice Fee
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One polynomial for small root calls and all rectangular leaves, on the binary printer's exact precision. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Splice
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_width chain_length)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open QueryPhysical (Library)
open RowExtension (Paid)
open Ledger (serial)
open Direct (Enc)
open InitLaunch (Domain)
open RowHalvingScale (Input)
open PermutationNetwork (job)
open SignedTransposition (steps tableaux images)
open Permutation (device total start)
open MainPhysical (Ordered access joinBank)
variable {L M r w d A i m N n K e t J j k X Y Z : ℕ} {H δ ε a B : ℝ}
variable {U T V : Machine} {lib : Library} {table : ℕ → ℕ → ℕ → Library}
open Strict.UniformStop (bothWays dual)
open RecursionNode (Site convertPair)
open SignedTransposition (exchanged exchanged_fast exchanged_job)
open RowRecursionChild (cap)
variable {E : Cell} {s u : ℕ}
open RowRecursionPrint (bits)
open RowRecursionPrice (tolerance)
open Direct.Explicit
open RecursionNodePrint (usable usable_iff)

theorem small_fee : ∃ C e : ℕ, 1 ≤ C ∧ 10 ≤ e ∧
    ∀ {L n : ℕ}, 1 ≤ L → 2≤n → n ≤ (L^5)^4 →
    (Binary.callAt (L^2) n).2.length ≤ C*n*L^e := by sorry

def baseFee (C : ℕ) := Lane.coefficient*3^5+3*C

theorem leaf_fee {C : ℕ} (hd : 2≤d) (hw : 1≤w) (hl : 1≤L) (he : 10≤e)
    (hm : ((d*w:ℕ):ℝ)≤Real.exp (L^2:ℕ))
    (h : (Binary.callAt (L^2) (d*w)).2.length ≤ C*(d*w)*L^e) :
    (Permutation.bank (L^2) d w).2.length ≤ baseFee C*(d*w)*L^e := by sorry

end FourierSchur.RecursiveCompiler.Splice

end
end

-- Recursive Compiler Splice Leaf
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual direct circuits used for the base case and for oriented rectangular leaves. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Splice
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_width chain_length)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open QueryPhysical (Library)
open RowExtension (Paid)
open Ledger (serial)
open Direct (Enc)
open InitLaunch (Domain)
open RowHalvingScale (Input)
open PermutationNetwork (job)
open SignedTransposition (steps tableaux images)
open Permutation (device total start)
open MainPhysical (Ordered access joinBank)
variable {L M r w d A i m N n K e t J j k X Y Z : ℕ} {H δ ε a B : ℝ}
variable {U T V : Machine} {lib : Library} {table : ℕ → ℕ → ℕ → Library}
open Strict.UniformStop (bothWays dual)
open RecursionNode (Site convertPair)
open SignedTransposition (exchanged exchanged_fast exchanged_job)
open RowRecursionChild (cap)
variable {E : Cell} {s u : ℕ}
open RowRecursionPrint (bits)
open RowRecursionPrice (tolerance)
open Direct.Explicit
open RecursionNodePrint (usable usable_iff)

def leaf (z : ℕ) :=
  let L := Nat.clog 2 z.unpair.1.unpair.1
  let d := z.unpair.2.unpair.2.unpair.1
  let w := z.unpair.2.unpair.2.unpair.2.unpair.1
  Permutation.bank (L^2) d w

def small (z : ℕ) :=
  let L := Nat.clog 2 z.unpair.1.unpair.1
  Binary.callAt (L^2) z.unpair.2.unpair.1

theorem leaf_print : Printed leaf := by sorry

theorem small_print : Printed small := by sorry

theorem leaf_at (L M d w A i : ℕ) :
    leaf (job L M d w A i) = Permutation.bank (L^2) d w := by sorry

theorem small_at (L M d w A i : ℕ) :
    small (job L M d w A i) = Binary.callAt (L^2) M := by sorry

def cheap (C e : ℕ) := ∀ {L n : ℕ}, 1≤L → 2≤n → n ≤ (L^5)^4 →
    (Binary.callAt (L^2) n).2.length ≤ C*n*L^e

theorem tiny_length (hn : n<2) (N : ℕ) :
    (Binary.callAt N n).2.length = 0 := by sorry

theorem direct_case {C : ℕ} (hc : cheap C e) (hl : 1≤L) (hm : M≤(L^5)^4)
    (ha : (a+1)*L ≤ ((L^2:ℕ):ℝ)) (w A i : ℕ) :
    let u := small (job L M M w A i)
    u.2.length ≤ C*M*L^e ∧
    ∃ h : RectRegisters.W M ≤ u.1, Restricted.Action (F:=u) w h (tolerance a L/8) := by sorry

end FourierSchur.RecursiveCompiler.Splice

end
end

-- Recursive Compiler Splice Act
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All direct leaves on the actual traversal, including capacities zero and one of the small branch. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Splice
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_width chain_length)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open QueryPhysical (Library)
open RowExtension (Paid)
open Ledger (serial)
open Direct (Enc)
open InitLaunch (Domain)
open RowHalvingScale (Input)
open PermutationNetwork (job)
open SignedTransposition (steps tableaux images)
open Permutation (device total start)
open MainPhysical (Ordered access joinBank)
variable {L M r w d A i m N n K e t J j k X Y Z : ℕ} {H δ ε a B : ℝ}
variable {U T V : Machine} {lib : Library} {table : ℕ → ℕ → ℕ → Library}
open Strict.UniformStop (bothWays dual)
open RecursionNode (Site convertPair)
open SignedTransposition (exchanged exchanged_fast exchanged_job)
open RowRecursionChild (cap)
variable {E : Cell} {s u : ℕ}
open RowRecursionPrint (bits)
open RowRecursionPrice (tolerance)
open Direct.Explicit
open RecursionNodePrint (usable usable_iff)

theorem bank_result {C : ℕ} (hc : cheap C e) (he : 10≤e) (hl : 1≤L)
    (hd : 2≤d) (hv : 1≤w) (hg : d*w ≤ (L^5)^4) (hx : ((d*w:ℕ):ℝ) ≤ Real.exp (L^2:ℕ))
    (ha : (a+1)*L ≤ ((L^2:ℕ):ℝ)) (A i : ℕ) (h : M=d*w) :
    let u := leaf (job L M d w A i)
    ∃ hd : 2≤d,
      Enc u M d w (by omega) (tolerance a L) ∧
      u.2.length ≤ baseFee C * M * L^e := by sorry

theorem leaf_case {C : ℕ} (hc : cheap C e) (he : 10≤e) (hu : usable L m r)
    (hm : (m:ℝ)≤Real.exp L) (ha : (a+1)*L ≤ ((L^2:ℕ):ℝ))
    (hq : Site.leaf d w ∈ RecursionNode.program L m r) (A i : ℕ) :
    let u := leaf (job L (RowRecursionChild.cap m d w) d w A i)
    ∃ hd : 2≤d,
      Enc u (RowRecursionChild.cap m d w) d w (by omega) (tolerance a L) ∧
      u.2.length ≤ baseFee C * RowRecursionChild.cap m d w * L^e := by sorry

theorem direct_programs :
    Printed small ∧ Printed leaf ∧ ∃ C e : ℕ, 0<C ∧ 10≤e ∧
    ∀ {L m r : ℕ}, usable L m r → (m:ℝ)≤Real.exp L →
    ∀ a : ℝ, (a+1)*L ≤ ((L^2:ℕ):ℝ) → ∀ A i : ℕ,
    (m ≤ (L^5)^4 →
      let u := small (job L m m r A i)
      u.2.length ≤ C*m*L^e ∧
      ∃ h : RectRegisters.W m ≤ u.1, Restricted.Action (F:=u) r h (tolerance a L/8)) ∧
    ∀ d w : ℕ, Site.leaf d w ∈ RecursionNode.program L m r →
      let u := leaf (job L (RowRecursionChild.cap m d w) d w A i)
      ∃ hd : 2≤d, Enc u (RowRecursionChild.cap m d w) d w (by omega) (tolerance a L) ∧
        u.2.length ≤ baseFee C * RowRecursionChild.cap m d w * L^e := by sorry

end FourierSchur.RecursiveCompiler.Splice

end
end
