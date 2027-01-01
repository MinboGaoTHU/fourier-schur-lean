import Reference.Uniformity.PositiveScanSweepTM
import Reference.CircuitPrimitives.PermutationNetworkPair
import Reference.Uniformity.CosetMiddleCircuit
import Reference.Uniformity.PositiveMatrixSign
import Reference.Uniformity.PositiveMatchNorm
import Reference.Uniformity.GridOffset
import Reference.Uniformity.StageIOBounds
import Reference.Uniformity.PositiveOracleStable
import Reference.Uniformity.CosetBack
import Reference.SchurTransform.MultisetShuffles
import Reference.Arithmetic.ModularOperations
import Reference.CircuitAssembly.StablePrint

-- Small Uniform Chronology Refinement Amplify
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Norm-one target and quantitative error of the full physical amplification -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {N' e : ℕ → ℕ}
variable {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)} {coin : Bool}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

variable {v₀ v₁ : Bits (rfControl n a p)}

def rfError (a p : ℕ) : ℝ := 8*(2:ℝ)^a * ((2:ℝ)^a * (2*((2:ℝ)^p)⁻¹))
theorem rfError_pos (a p : ℕ) : 0<rfError a p := by sorry

theorem rfGoal_grow (hs : rfTagWidth n a p ≤ N) (t : ℕ) (V : ℕ → ℕ) :
    rfGoal n a p (N+t) V = clean N t (rfGoal n a p N V) := by sorry

theorem rfAmplified (hv : StripColumn n a V) (p : ℕ) :
    ‖run (rfChannel n a p) (rfPoint n a p _ V 0) - rfGoal n a p _ V‖ ≤ rfError a p := by sorry

theorem rfGoal_norm (hv : StripColumn n a V) (hp : rfTagWidth n a p ≤ N) :
    ‖rfGoal n a p N V‖ = 1 := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Header
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact routing with an untouched header of arbitrary binary width -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open SmallValid (bits)
open SchurCode (pack)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
variable {l a b w d z p i j r c : ℕ} {f g h e s : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x y : TensorBundle.Data l a} {u₀ : TensorBundle.RowWord l a}

def mbWith (b : ℕ) (hl : 0<l) (ha : 2≤a) : Circuit (b+mbRouteWidth l a) :=
  widen le_rfl (carry b (mbRoute hl ha))

theorem mbWith_print (hb : Fast h) (hf : Fast f) (hg : Fast g)
    (hl : ∀ i, 0<f i) (ha : ∀ i, 2≤g i) :
    Uniform parameters (fun i => h i + mbRouteWidth (f i) (g i))
      (fun i => mbWith (h i) (hl i) (ha i)) := by sorry

theorem mbWith_length (b : ℕ) (hl : 0<l) (ha : 2≤a) :
    (mbWith b hl ha).length = (mbRoute hl ha).length := by sorry

theorem mbWith_run (hl : 0<l) (ha : 2≤a) (x : Bits b)
    (y : TensorBundle.Data l a) (w : TensorBundle.RowWord l a) :
    run (mbWith b hl ha) (basisPad _ (join x (join (code (Packed.mk y)) (code (Packed.mk w))))) =
      basisPad _ (join x (code (Packed.mk (TensorBundle.scatter y w)))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Readout Pass TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The dyadic words and both arithmetic passes use one common binary printer. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainReadout
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open scoped Classical
variable {q b n w k m : ℕ}
variable {f g l : ℕ → ℕ}
open MainHorner
open NandCompiler (join ket)
open BitCircuit (code)
open CountGate (lift expand)
open ShearGatesWords (Block)
open MainShear (table)

theorem budget_fast (hf : Small f) : Fast (fun i => budget (f i)) := by sorry

theorem attach_print (hf : Small f) (hg : Small g) {j : ∀ i, Fin (g i)}
    (hj : Fast (fun i => (j i).val)) (hq : ∀ i, 0<f i) :
    WordPrinted (fun i => attach (hq i) (j i)) := by sorry

theorem detach_print (hf : Small f) (hq : ∀ i, 0<f i) :
    WordPrinted (fun i => detach (hq i)) := by sorry

theorem maps_print (hf : Small f) (hg : Small g) {j : ∀ i, Fin (g i)}
    (hj : Fast (fun i => (j i).val)) (hq : ∀ i, 0<f i) (rev : Bool) :
    WordPrinted (fun i => maps (hq i) (j i) rev) := by sorry

theorem pass_print (hf : Small f) (hg : Small g) {j : ∀ i, Fin (g i)}
    (hj : Fast (fun i => (j i).val)) (hq : ∀ i, 0<f i) (rev : Bool) :
    BinaryPrinted (fun i => pass (hq i) (j i) rev) := by sorry

end FourierSchur.MainReadout

end
end

-- Small Uniform Chronology Positive Scan Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Factoring the gate count into a linear pass and a polynomial site cost -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open NandCompiler (ket join)
open BitCircuit (code width)
open CBuildBase (Tick Time Power Powers SlotState SiteInfo RawInput)
open CBuildLists (Half Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
variable {n d w k m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

namespace PS

def model {R : Type} [CommSemiring R] (l E : R) : R :=
  let P := 500*l^2+2
  let D := 100*l+1
  let S := (l+1)*3+1
  let M := l+2+D*P
  let A := 1+M
  let H := M+S*A+S*S
  let T := (2+(2+(4*P+(1+9*P))*(P+1)+4*P)*D)*D
  let R₀ := E+6+(2+(1+9*P)*D+4*A)
  let C := 4+(R₀+4*A)*S
  let F := (2+(2+C)+4*A)*S
  let G := (2+(2+4)+4*A)*S
  T+(F+E*S+(G+2)+4*H)+4*H

theorem tickRate (L : ℕ) :
    (site L).count =
      (2+(2+mulFee (positivePowerWidth L)+4*positivePowerWidth L)*positiveDegrees L)*
        positiveDegrees L := by sorry

theorem rate_eq (L : ℕ) (b : Bool) : rate L b = (site L).count+(advance L).count := by sorry

theorem fee_eq (L : ℕ) (b : Bool) :
    BinaryMap.foldFee (rate L b) (positiveHalfWidth L) = model L (positiveCellFee L true) := by sorry

theorem fee_bound (L : ℕ) (b : Bool) :
    BinaryMap.foldFee (rate L b) (positiveHalfWidth L) ≤ model L (positiveCellBound L) := by sorry

theorem zip_count (hm : 0<m) (L : ℕ) : (zip hm L).count=0 := by sorry

theorem scan_count (hm : 0<m) (L : ℕ) :
    (positiveScan m L hm).count ≤ m*(4+2*model L (positiveCellBound L)) := by sorry

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Definition 2.1 binary printer for the prefix-to-strip NAND map -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT Cell Refines letters content row col)
open NandCompiler (ket join)
open SchurCode (rowMajor)
open BitCircuit (code width)
open LabelConversion (Packed Tableau)
variable {n d w k m z i j r s t u N : ℕ} {v : ℕ → Bool}
variable {μ : Shape n} {G : SSYT μ d} {J : Tableau n d} {T : SYT μ} {l : Fin n}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

theorem stripLookupRows_fast (hn : Fast f) (hd : Fast g) (hw : Fast e) (hk : Fast h) :
    TableRows (fun q => stripLookupRows (f q) (g q) (e q) (h q)) := by sorry

theorem stripLookupOut_fast (hn : Fast f) (hd : Fast g) (hw : Fast e) :
    TableBits (fun q => stripLookupOut (f q) (g q) (e q)) := by sorry

theorem stripLookup_print (hf : Fast f) (hg : Fast g) (he : Fast e) (hi : Fast h)
    (hn : ∀ q, 0<f q) (hw : ∀ q, 0<e q) :
    BinaryPrinted (fun q => stripLookup (f q) (g q) (e q) (h q) (hn q) (hw q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Wrap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit overhead of retained-label decoding with clean work registers -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM
open SmallCycleControl (bits)
open LabelConversion (Tableau tableau)
open NandCompiler (ket join zeros)
open SchurCode (wires output)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open Tableaux (SchurLabel Shape SSYT SYT Refines)
open scoped Classical
variable {n m N k t u w d a b : ℕ}
variable {R : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {l f g : ℕ → ℕ}

theorem rfDecoder_length (hn : rfPrefixSpan n d ≤ N) (C : Circuit N) :
    (rfDecoder hn C).length =
      (decodeBack n d).length + C.length + ((rfTerminal n d).length + (decodeFront n d).length) := by sorry

theorem rfDecoder_bound (hn : rfPrefixSpan n d ≤ N) (hn₂ : 2≤n) (hd₂ : 2≤d) (C : Circuit N) :
    (rfDecoder hn C).length ≤ C.length + 34000*n*(bits d+bits n+1)^3 ∧
    rfDecoderWidth n d N ≤ N + 34000*n*(bits d+bits n+1)^3 := by sorry

theorem rfDecoder_reverse_bound (hn : rfPrefixSpan n d ≤ N) (hn₂ : 2≤n) (hd₂ : 2≤d)
    (C : Circuit N) :
    (dagger (rfDecoder hn C)).length ≤ C.length + 34000*n*(bits d+bits n+1)^3 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Axis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A coherent column in each orthogonal spectator sector -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {N' e : ℕ → ℕ}
variable {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)} {coin : Bool}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

variable {v₀ v₁ : Bits (rfControl n a p)}

namespace BlockFlow
variable {x y : Space N} {C : Circuit N}

def axis (hx : ‖x‖=1) (hy : ‖y‖=1) : BlockFlow N where
  step u v := ∃ z : ℂ, u=z • x ∧ v=z • y
  zero := ⟨0,(zero_smul ℂ _).symm,(zero_smul ℂ _).symm⟩
  add := by
    rintro _ _ _ _ ⟨s,rfl,rfl⟩ ⟨t,rfl,rfl⟩
    exact ⟨s+t,(add_smul _ _ _).symm,(add_smul _ _ _).symm⟩
  scale := by
    rintro s _ _ ⟨t,rfl,rfl⟩
    exact ⟨s*t,smul_smul _ _ _,smul_smul _ _ _⟩
  norm := by
    rintro _ _ ⟨s,rfl,rfl⟩
    rw [norm_smul,hy,norm_smul,hx]

theorem axis_step (hx : ‖x‖=1) (hy : ‖y‖=1) : (axis hx hy).step x y := by sorry

theorem axis_ok (hx : ‖x‖=1) (hy : ‖y‖=1) (hc : ‖run C x-y‖≤δ) :
    (axis hx hy).Implements C δ := by sorry

end BlockFlow

theorem rfAxis (hv : StripColumn n a V) (p : ℕ) :
    ∃ R : BlockFlow (rfChannelRoom n a p), R.Implements (rfChannel n a p) (rfError a p) ∧
    R.step (rfPoint n a p _ V 0) (rfGoal n a p _ V) := by sorry

theorem rfSector (p : ℕ) (P : Bits b → (ℕ → ℕ) → Prop) (h : ∀ x V, P x V → StripColumn n a V)
    (hu : ∀ x V W, P x V → P x W → V=W) :
    ∃ R : Bits b → BlockFlow (rfChannelRoom n a p),
      (∀ x, (R x).Implements (rfChannel n a p) (rfError a p)) ∧
      ∀ x V, P x V → (R x).step (rfPoint n a p _ V 0) (rfGoal n a p _ V) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Log
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Bit lengths and a uniform cubic bound for the stable routing passes -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open SmallValid (bits)
open SchurCode (pack)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
variable {l a b w d z p i j r c : ℕ} {f g h e s : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x y : TensorBundle.Data l a} {u₀ : TensorBundle.RowWord l a}

theorem mbBits_tag (a : ℕ) : bits (a+1) ≤ bits a + 1 := by sorry

theorem mbBits_pair (a : ℕ) : bits ((a+1)*a) ≤ 2*(bits a + 1) := by sorry

theorem mbBits_length (h : l≤a^2) : bits (l+1) ≤ 2*(bits a + 1) := by sorry

theorem mbWidth_bound (a : ℕ) : mbWidth a+1 ≤ 8*(bits a+1) := by sorry

theorem mbSquare (a : ℕ) : (mbWidth a+1)^2 ≤ 64*(bits a+1)^3 := by sorry

theorem mbStable_bound (hl : 0<l) (h : l≤a^2) (hc : c≤2*(bits a+1)) (hd : d≤bits a+1) :
    stableCost l c d ≤ 600*l*(bits a+1)^3 := by sorry

theorem mbLetter_bound (a : ℕ) :
    mbJoinFee a + mbLetterFee a + mbTagFee a ≤ 10000*(bits a+1)^3 := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Readout Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical readout layout has the same active prefix as the clean codec. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainReadout
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open scoped Classical
variable {q b n w k m : ℕ}
variable {f g l : ℕ → ℕ}

open NandCompiler (ket zeros quantum)
open CountLayout (append embed)
open Control (flat pack_left pack_right)
theorem left_address (n k b : ℕ) (i : Fin (n+k)) :
    ((CountLayout.append n k b) (Sum.inl i)).val = i.val := by sorry

theorem right_address (n k b : ℕ) (i : Fin b) :
    ((CountLayout.append n k b) (Sum.inr i)).val = n+(k+i.val) := by sorry

theorem ket_prefix (h : n+k ≤ n+(k+b)) (x : Bits (n+k)) :
    embed (CountLayout.append n k b) (ket x) = ReachPad h (ket x) := by sorry

theorem cast_run {N W : ℕ} {n : ℕ} (e : N=W) (C : Circuit N) (hn : n≤N) (hw : n≤W)
    {x y : Space n} (hc : run C (ReachPad hn x) = ReachPad hn y) :
    run (cast (congrArg Circuit e) C) (ReachPad hw x) = ReachPad hw y := by sorry

theorem routed {N : ℕ} (e : N=n+(k+b)) (C : Circuit N) (hn : n+k≤N)
    (p : Equiv.Perm (Bits (n+k)))
    (h : ∀ x, run C (ReachPad hn (ket x)) = ReachPad hn (ket (p x))) :
    ∀ v, run (cast (congrArg Circuit e) C) (embed (CountLayout.append n k b) v) =
      embed (CountLayout.append n k b) (quantum p v) := by sorry

theorem cast_print {U : ∀ i, Circuit (f i)} (h : Uniform parameters f U)
    (e : ∀ i, f i = g i) :
    Uniform parameters g (fun i => cast (congrArg Circuit (e i)) (U i)) := by sorry

theorem cast_quiet (e : n=m) {C : Circuit n} (h : quiet C) :
    quiet (cast (congrArg Circuit e) C) := by sorry

theorem cast_length (e : n=m) (C : Circuit n) :
    (cast (congrArg Circuit e) C).length = C.length := by sorry

end FourierSchur.MainReadout

end
end

-- Small Uniform Chronology Positive Scan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform linear scans for the positive-transform generator -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open NandCompiler (ket join)
open BitCircuit (code width)
open CBuildBase (Tick Time Power Powers SlotState SiteInfo RawInput)
open CBuildLists (Half Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
variable {n d w k m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e h a b c : ℕ → ℕ}  {B : ℕ → ℕ → ℕ}

open Polynomial

def positiveScanCost : Polynomial ℕ :=
  let E := 2+C (exprCap positiveHotExpr+10)*(X+7)^2*((X+1)*3+1)
  4+2*PS.model X E

theorem positiveScanCost_eval (L : ℕ) :
    positiveScanCost.eval L = 4+2*PS.model L (positiveCellBound L) := by sorry

theorem positiveScan_bound (hm : 0<m) (L : ℕ) :
    (positiveScan m L hm).count ≤ m*positiveScanCost.eval L := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Quadratic cost in both the number of cells and the working word width -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open SmallCycleControl (bits)
open Tableaux (Shape SYT SSYT Cell Refines letters content row col)
open NandCompiler (ket join)
open SchurCode (rowMajor)
open BitCircuit (code width)
open LabelConversion (Packed Tableau)
variable {n d w k m z i j r s t u N : ℕ} {v : ℕ → Bool}
variable {μ : Shape n} {G : SSYT μ d} {J : Tableau n d} {T : SYT μ} {l : Fin n}
variable {f g e h a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

def stripLookupCost := 2810

theorem stripPlan_bound (hn : 0<n) (hw : 0<w) :
    2+stripPlanFee n w ≤ stripLookupCost*n^2*w^2 := by sorry

theorem stripLookup_bound (hn : 0<n) (d w : ℕ) :
    stripLookupFee n d w ≤ stripLookupCost*n^2*(bits d+bits n+w+1)^2 := by sorry

theorem stripLookup_count (hn : 0<n) (hw : 0<w) (d k : ℕ) :
    (stripLookup n d w k hn hw).count = stripLookupFee n d w := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Decoder Cost Terminal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Linear dependence on alphabet bit length in the terminal decoder -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model
open SmallCycleControl (bits)
open scoped Classical
variable {n m N d w p q k a b c t L i j r z : ℕ}

theorem pdKernel_price (n d : ℕ) :
    n*(bits n+1)^3 ≤ packetInScale n d := by sorry

theorem pdTerminal_kernel (hn : 0<n) (d : ℕ) (ha : a+b≤bits n+rawStride n) :
    rtCost n a b ≤ 1302*packetInScale n d := by sorry

theorem pdTerminal_registers (hn : 0<n) (d : ℕ) :
    rtFirst n d ≤ 7*packetInScale n d ∧ rtLast n d ≤ 6*packetInScale n d := by sorry

theorem rfTerminal_sharp (hn : 0<n) (d : ℕ) :
    rfTerminalWidth n d + (rfTerminal n d).length ≤ 34000*packetInScale n d := by sorry

theorem rfDecoder_packet (hn : rfPrefixSpan n d ≤ N) (hn₂ : 2≤n) (hd₂ : 2≤d) (C : Circuit N) :
    rfDecoderWidth n d N + (rfDecoder hn C).length ≤ N+C.length + 36000*packetInScale n d := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Pickup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Clean interfaces before and after a binary-addressed coin -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

def psNot : BinaryMap 1 1 where
  count := 1
  rows := fun _ => nand 0 0
  out := fun _ => 1
  pos := by decide
  safe := fun i _ _ => ⟨by change 0<1+i;omega,by change 0<1+i;omega⟩
  ready := fun _ _ => Nat.lt_succ_self 1

theorem psNot_print : BinaryPrinted (fun _ : ℕ => psNot) := by sorry

abbrev psFlag (f : Bool) : Bits 1 := fun _ => f

theorem psNot_run (f : Bool) : ComputesBits psNot (psFlag f) (psFlag (!f)) := by sorry

def psSame (hn : 0<n) : BinaryMap n n := BinaryMap.wiring hn id (fun _ hi => hi)

theorem psSame_print (hn : ∀ q, 0<n' q) :
    BinaryPrinted (fun q => psSame (hn q)) := by sorry

theorem psSame_run (hn : 0<n) (x : Bits n) : ComputesBits (psSame hn) x x := by sorry

def psPre (hn : 0<n) (F : BinaryMap n w) := (psSame hn).pair F

def psPost (hn : 0<n) (F : BinaryMap n w) :=
  (BinaryMap.fst hn 1).pair
    ((F.comp (BinaryMap.fst hn 1)).pair (psNot.comp (BinaryMap.snd n Nat.one_pos)))

def psReverse (hn : 0<n) (w : ℕ) :=
  (BinaryMap.fst hn (w+1)).pair
    (psNot.comp ((BinaryMap.snd w Nat.one_pos).comp (BinaryMap.snd n (Nat.succ_pos w))))

variable {F : BinaryMap n w} {x : Bits n} {y : BitVec w}

theorem psPost_run (hn : 0<n) (h : ComputesBits F x (code y)) (f : Bool) :
    ComputesBits (psPost hn F) (join x (psFlag f)) (join x (pcLabel y (!f))) := by sorry

theorem psReverse_run (hn : 0<n) (x : Bits n) (y : BitVec w) (f : Bool) :
    ComputesBits (psReverse hn w) (join x (pcLabel y (!f))) (join x (psFlag f)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Per-query workspace accounting, linear in the tableau length -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {N' e : ℕ → ℕ}
variable {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)} {coin : Bool}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

variable {v₀ v₁ : Bits (rfControl n a p)}

def rfPriceConstant := ((exprCap rfLook+10) + ((exprCap rfPop+10)+rfUnitCost)) + exprCap rfFlag
def rfScale (n a p : ℕ) := n*(rfPrecision a p+1)^4

theorem rfPrice_bound (hn : 0<n) (w : ℕ) :
    rfTestPrice n w ≤ rfPriceConstant*(n*(w+1)^4) := by sorry

theorem rfScale_bounds (hn : 0<n) (a p : ℕ) :
    1 ≤ rfScale n a p ∧ a ≤ rfScale n a p ∧
      (drawWidth a p)^2 + drawWidth a p ≤ 6*rfScale n a p ∧
      rfLoad n a p ≤ 4*rfScale n a p := by sorry

theorem rfSignalRoom_cost (hn : 0<n) (a p : ℕ) :
    rfSignalRoom n a p ≤ (rfPriceConstant+40)*rfScale n a p := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Joint wire and gate bounds for the complete routing stage -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code width Encoding)
open LabelConversion (Packed)
open SmallValid (bits)
open SchurCode (pack)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
variable {l a b w d z p i j r c : ℕ} {f g h e s : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : DataBank} {F G H : ℕ → DataBank}
variable {x y : TensorBundle.Data l a} {u₀ : TensorBundle.RowWord l a}

theorem mbPass_bound (hl : 0<l) (h : l≤a^2) :
    mbForwardFee l a + mbBackwardFee l a ≤ 11800*l*(bits a+1)^3 := by sorry

theorem mbSizes (l a : ℕ) :
    mbInput l a + mbOutput l a ≤ 4*l*(bits a+1)^3 := by sorry

theorem mbRoute_tight (hl : 0<l) (ha : 2≤a) (h : l≤a^2) :
    mbRouteWidth l a + (mbRoute hl ha).length ≤ 160000*l*(bits a+1)^3 := by sorry

theorem mbRoute_bound (hl : 0<l) (ha : 2≤a) (h : l≤a^2) :
    mbRouteWidth l a + (mbRoute hl ha).length ≤ 22000000*l*(bits a+1)^3 := by sorry

theorem mbWith_bound (b : ℕ) (hl : 0<l) (ha : 2≤a) (h : l≤a^2) :
    b + mbRouteWidth l a + (mbWith b hl ha).length ≤ b + 160000*l*(bits a+1)^3 := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Readout Execute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform, reversible implementation of the single-coordinate count phase. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainReadout
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open scoped Classical
variable {q b n w k m : ℕ}
variable {f g l : ℕ → ℕ}

open CountGate (perm)
open NandCompiler (ket quantum)
def aux (q : ℕ) := CountGate.size q + budget q + budget q + 3
abbrev total (q : ℕ) := q+q+(q+q+aux q)
def raw (h : 0<q) (j : Fin b) := codec (pass h j false) (pass h j true)
theorem align (h : 0<q) (j : Fin b) :
    bridgeRoom (pass h j false) (pass h j true) = total q := by sorry

def execute (q : ℕ) (j : Fin b) : Circuit (total q) :=
  if h : 0<q then cast (congrArg Circuit (align h j)) (raw h j) else []

theorem raw_run (h : 0<q) (j : Fin b)
    (hw : CountGate.size q ≤ bridgeRoom (pass h j false) (pass h j true))
    (x : Bits (CountGate.size q)) :
    run (raw h j) (ReachPad hw (ket x)) = ReachPad hw (ket (perm (rounded q j) q x)) := by sorry

theorem execute_run (q : ℕ) (hq : 1 ≤ q) (j : Fin b) :
    let U := quantum (perm (rounded q j) q)
    let e := CountLayout.append (q+q) (q+q) (aux q)
    ∀ v, run (execute q j) (CountLayout.embed e v) = CountLayout.embed e (U v) := by sorry

theorem execute_quiet (q : ℕ) (j : Fin b) : quiet (execute q j) := by sorry

theorem aux_fast (hf : Small f) : Fast (fun i => aux (f i)) := by sorry

theorem execute_print (hq : Small f) (hb : Small g) {j : ∀ i, Fin (g i)}
    (hj : Fast (fun i => (j i).val)) (hq' : ∀ i, 1≤f i) :
    Uniform parameters (fun i => total (f i)) (fun i => execute (f i) (j i)) := by sorry

theorem execute_reverse_print (hq : Small f) (hb : Small g) {j : ∀ i, Fin (g i)}
    (hj : Fast (fun i => (j i).val)) (hq' : ∀ i, 1≤f i) :
    Uniform parameters (fun i => total (f i)) (fun i => dagger (execute (f i) (j i))) := by sorry

end FourierSchur.MainReadout

end
end

-- Small Uniform Chronology Positive Oracle Loaded
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Decoding and stability of the individually addressed slot scan -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 1024
noncomputable section
namespace FourierSchur.SmallUniform
open scoped Classical
namespace PositiveLoaded
open PositiveFixed (pack weights home_eq upper_eq lower_eq)

open COneLaw CBuildBase CBuildLists CBuildBand
open CBuildBlank
open CBuild (band_ext change_bounds)
open Finset Interpolation
variable {m n L : ℕ} (s : Lists m n)

def slice (L : ℕ) (b : Fin s.count) (j : Fin (s.len b)) : Context L :=
  positiveContexts (CBuildLists.encoded s L) (s.ix ⟨b,j⟩)

def systems (hN : 32*n ≤ 2^L) : Bands s (Lane L) :=
  fun b => band (sites s hN b) (weights (slice s L b))

theorem decoded (hN : 32*n ≤ 2^L) :
    CTwoBase.band (pack (positiveContexts (CBuildLists.encoded s L))) = fuse s (systems s hN) := by sorry

theorem list_valid (hN : 32*n ≤ 2^L) (b : Fin s.count) :
    CBuildModel.Valid (sites s hN b) (weights (slice s L b)) := by sorry

theorem list_bounds (hN : 32*n ≤ 2^L) (b : Fin s.count) (p : Bits (s.len b))
    (U J : Finset (Fin (s.len b))) (hJ : CFourRoute.Interval J) :
    CBuildBlank.Bounds (CTwoSystem.full (systems s hN b) p U J) (CTwoSystem.scale L) := by sorry

theorem list_stable (hN : 32*n ≤ 2^L) (b : Fin s.count) :
    CTwoSystem.Stable (systems s hN b) L := by sorry

theorem list_accurate (hN : 32*n ≤ 2^L) (b : Fin s.count)
    (p : Bits (s.len b)) (i : Fin (s.len b)) :
    |CTwoSystem.output (systems s hN b) p i (u false) v -
      estimate (s.nodes b) ((2^L:ℕ):ℝ) p (Ioi i) i| ≤ 1/((2^L:ℕ):ℝ)^20 := by sorry

theorem correct (hN : 32*n ≤ 2^L) :
    let A := CTwoBase.band (pack (positiveContexts (CBuildLists.encoded s L)))
    CTwoSystem.Stable A L ∧ ∀ p i,
      |CTwoSystem.output A p i (u false) v - COneLaw.cond s (2^L) p i| ≤ 1/(2^L:ℝ)^20 := by sorry

theorem interval (hN : 32*n ≤ 2^L) (p : Bits m) (U J : Finset (Fin m))
    (hJ : CFourRoute.Interval J) :
    CBuildBlank.Bounds (CTwoSystem.full (CTwoBase.band (pack (positiveContexts (CBuildLists.encoded s L)))) p U J)
      (CTwoSystem.scale L) := by sorry

end PositiveLoaded

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Order Types
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Common input and addressed data layout for the two refinement sorts -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open scoped Classical
open NandCompiler (ket join)
open BitCircuit (code width)
open CBuildBase (Tick Time Power Powers SlotState SiteInfo RawInput)
open CBuildLists (Half Context)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
variable {n d w k h m z i j r s t u N L : ℕ} {v : ℕ → Bool}
variable {f g e a b c : ℕ → ℕ} {X Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
open SmallValid (bits)
open LabelConversion (Packed Tableau symbols)
open RefineCode (Sites Keys)
open RoutingRecord (Word)
variable {J : Tableau n d} {K : Keys n h} {Z : Bits n} {A : DataBank} {S : ℕ → DataBank}

def psOrderSites (c : Bool) (J : Tableau n d) : Sites n d :=
  if c then RefineCode.consecutive J else RefineCode.sites J

def psRow (c : Bool) (J : Tableau n d) (i : Fin n) : Fin n :=
  if c then ⟨0,Nat.zero_lt_of_lt i.isLt⟩ else (RefineCode.data J i).1.1

theorem psOrderSites_pos (c : Bool) (J : Tableau n d) (i : Fin n) :
    (psOrderSites c J).pos i = (↑((psOrderSites c J).col i).val : ℤ)-(psRow c J i).val := by sorry

abbrev psSpan (n d h : ℕ) := compactCellsSize n d + n*h
def psSource (J : Tableau n d) (K : Keys n h) := join (decodeData J) (psKeys K)
abbrev psBlockWidth (d h : ℕ) := h+bits d
abbrev psKeyWidth (n d h : ℕ) := bits n+psBlockWidth d h
abbrev psPayloadWidth (n : ℕ) := 1+bits n
abbrev psOrderWidth (n d h : ℕ) := packedSize (psKeyWidth n d h) (psPayloadWidth n) n

def psOrderEntry (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n) (i : Fin n) :
    Bits (psOrderWidth n d h) :=
  let P := psOrderSites c J
  let j := RefineCode.order P K i
  join (join (positiveBool (Z j)) (code (psRow c J j)))
    (join (code (BitVec.ofNat (bits (n+1)) j.val))
      (join (code (P.col j)) (join (code (BitVec.ofFin (K j))) (code (P.letter j)))))

def psOrderBits (c : Bool) (J : Tableau n d) (K : Keys n h) (Z : Bits n) :=
  pack (psOrderEntry c J K Z)

end FourierSchur.SmallUniform

end
end
