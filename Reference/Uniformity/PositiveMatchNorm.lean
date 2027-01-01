import Reference.MatrixMultiplication.Restore
import Reference.Uniformity.BranchSignTM
import Reference.Uniformity.RefineSlotCircuit

-- Small Uniform Chronology Positive Match Norm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Unit norms for padded key, sorted and consecutive reference states -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model RefineCode RefineMatch RefineKeys
open LabelConversion (Packed Tableau)
open NandCompiler (join)
open SmallCycleControl (bits)
open Tableaux (SYT Refines)
open scoped Classical
variable {n d h N : ℕ}

open Finset

theorem psKeys_sum_sq (A : Sites n d) (h : ℕ) :
    ∑ K : Keys n h, Real.sqrt (weight A K) ^ 2 = 1 := by sorry

theorem psReference_sum_sq (J : Tableau n d) (h : ℕ) :
    ∑ p : SYT J.1 × Keys n h,
      ((Canonical.vectors J.1 J.2).coeff p.1 * Real.sqrt (weight (consecutive J) p.2)) ^ 2 = 1 := by sorry

theorem psReference_injective (J : Tableau n d) (h : ℕ) :
    Function.Injective (fun p : SYT J.1 × Keys n h =>
      join (join (decodeData J) (psKeys p.2)) (rfWord n (bits n) (rfHistory n p.1))) := by sorry

theorem psVec_norm {α : Type} [Fintype α] {m : ℕ} (x : α → Bits m) (a : α → ℝ)
    (hx : Function.Injective x) (ha : ∑ i, a i^2 = 1) (hN : m ≤ N) :
    ‖∑ i, (a i : ℂ) • basisPad N (x i)‖ = 1 := by sorry

theorem psKeys_norm (J : Tableau n d) (A : Sites n d) (h : ℕ)
    (hN : compactCellsSize n d + n*h ≤ N) :
    ‖∑ K : Keys n h, (Real.sqrt (weight A K):ℂ) •
      basisPad N (join (decodeData J) (psKeys K))‖ = 1 := by sorry

theorem psSorted_norm (J : Tableau n d) (h : ℕ)
    (hN : compactCellsSize n d + n*h + n * bits n ≤ N) :
    ‖∑ K : Keys n h, (Real.sqrt (weight (sites J) K):ℂ) •
      basisPad N (psSorted J K)‖ = 1 := by sorry

theorem psReference_norm (J : Tableau n d) (h : ℕ)
    (hN : compactCellsSize n d + n*h + n * bits n ≤ N) :
    ‖∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T:ℂ) •
      ∑ K : Keys n h, (Real.sqrt (weight (consecutive J) K):ℂ) •
        basisPad N (join (join (decodeData J) (psKeys K))
          (rfWord n (bits n) (rfHistory n T)))‖ = 1 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Expr
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Arithmetic expressions for marked sites, smaller letters and retained contents -/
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

def stripHit : WordExpr RfArg := eEq (.var .value) (.var .probe)
def stripEarlier : WordExpr RfArg :=
  eAnd (eEq (.var .value) 0) (eLess (.var .probe) (.var .prior))

theorem stripHit_val (hw : 0<w) (hi : i<2^(w-1)) (hj : j<2^(w-1)) :
    ExprFlag (rfInputs i j j w) stripHit (i=j) := by sorry

theorem stripEarlier_val (hw : 0<w) (hu : u<2^(w-1)) (hi : i<2^(w-1)) (hj : j<2^(w-1)) :
    ExprFlag (rfInputs u i j w) stripEarlier (u=0 ∧ i<j) := by sorry

inductive StripField where
  | used | lower | row | col | size

def stripFields {α : Type} (A C R S D : α) : StripField → α
  | .used => A
  | .lower => C
  | .row => R
  | .col => S
  | .size => D

def stripWrite : WordExpr StripField :=
  ePick (eAnd (eEq (.var .used) 0) (eEq (.var .lower) 0))
    (.var .col - .var .row + .var .size) 0

def stripInputs (n w : ℕ) (A C R S : ℕ → ℕ) (j : ℕ) :=
  stripFields (BitVec.ofNat w (A j)) (BitVec.ofNat w (C j))
    (BitVec.ofNat w (R j)) (BitVec.ofNat w (S j)) (BitVec.ofNat w n)

theorem stripWrite_val {A C R S : ℕ → ℕ} (hw : 0<w)
    (ha : A j<2^(w-1)) (hc : C j<2^(w-1)) (n : ℕ) :
    ExprVal (stripInputs n w A C R S j) stripWrite (stripValue n A C R S j) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Slot TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform binary generation of the refinement transposition -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open LabelConversion (Packed Tableau)
variable {d i j z r : ℕ} {n' d' k' w' : ℕ → ℕ}
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

theorem rfSwapSpan_fast (hn : Fast n') (hd : Fast d') (hw : Fast w') :
    Fast (fun q => rfSwapSpan (n' q) (d' q) (w' q)) := by sorry

theorem rfSwapWidth_fast (hn : Fast n') (hd : Fast d') (hw : Fast w') :
    Fast (fun q => rfSwapWidth (n' q) (d' q) (w' q)) := by sorry

theorem rfSlotBase_fast (hn : Fast n') (hd : Fast d') (hk : Fast k') :
    Fast (fun q => rfSlotBase (n' q) (d' q) (k' q)) := by sorry

theorem rfSwapPickup_fast (hn : Fast n') (hd : Fast d') (hw : Fast w') (hk : Fast k') :
    TableBits (fun q => rfSwapPickup (n' q) (d' q) (w' q) (k' q)) := by sorry

theorem rfSwapTaps_fast (hn : Fast n') (hd : Fast d') (hw : Fast w') (hk : Fast k') :
    TableBits (fun q => rfSwapTaps (n' q) (d' q) (w' q) (k' q)) := by sorry

theorem rfSwapWord_print (hn : Fast n') (hd : Fast d') (hw : Fast w') (hk : Fast k')
    (h : ∀ q, k' q < n' q) :
    Uniform parameters (fun q => rfSwapWidth (n' q) (d' q) (w' q))
      (fun q => rfSwapWord (n' q) (d' q) (w' q) (k' q) (h q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Terminal Maps
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Two binary maps between retained refinement histories and standard tableaux -/
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open SmallCycleControl (bits)
open RoutingRecord (Word)
open LabelConversion (Updates Queries Packed Tableau)
open BitCircuit (width code)
open NandCompiler (ket join zeros)
open Tableaux (Shape SSYT SYT Cell)
open SchurCode (rowMajor)
open scoped Classical
variable {n m N k t u w z i j d a b c : ℕ}
variable {X Y A B : DataBank} {v : ℕ → Bool}
variable {l f g e r : ℕ → ℕ} {S R : ℕ → DataBank}

def rtFinishSpan (n d : ℕ) := compactCellsSize n d + pathSpan n
def rtFirst (n d : ℕ) := rtLen (compactCellsSize n d) n (bits n)
def rtLast (n d : ℕ) := rtLen (compactCellsSize n d) n (rawStride n)

theorem rtSource (n d a : ℕ) :
    Available (rtLen (compactCellsSize n d) n a+2) n (rawStride n) (cellPorts n d) := by sorry

theorem rtForward_layout (n d : ℕ) :
    ReadyRows (rtFirst n d+2) (bits n) (rawStride n) n
      (fixedWord (rtFirst n d)) (cellPorts n d) := by sorry

theorem rtInverse_layout (n d : ℕ) :
    ReadyRows (rtLast n d+2) (rawStride n) (bits n) n
      (cellPorts n d) (fixedWord (rtLast n d)) := by sorry

def rtForward (n d : ℕ) : BinaryMap (rtFirst n d) (rtLast n d) :=
  rtMap (c:=compactCellsSize n d) (rtForward_layout n d)

def rtInverse (n d : ℕ) : BinaryMap (rtLast n d) (rtFirst n d) :=
  rtMap (c:=compactCellsSize n d) (rtInverse_layout n d)

theorem rtForward_run (J : Tableau n d) (T : SYT J.1) :
    ComputesBits (rtForward n d)
      (join (rfPrefixBits J n T) (zeros 1)) (join (join (decodeData J) (decodeTab T)) (zeros 1)) := by sorry

theorem rtInverse_run (J : Tableau n d) (T : SYT J.1) :
    ComputesBits (rtInverse n d)
      (join (join (decodeData J) (decodeTab T)) (zeros 1)) (join (rfPrefixBits J n T) (zeros 1)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Map TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One algorithm for all phase decisions across size and precision -/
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

variable {l g f : ℕ → ℕ}

theorem rfBus_fast (hz : Fast l) (ha : Fast a') (hf : Fast f) :
    TableBits (fun q => rfBus (l q) (a' q) (f q)) := by sorry

theorem rfWidth_fast (ha : Fast a') (hg : Fast g) (hp : Fast p') :
    Fast (fun q => rfWidth (a' q) (g q) (p' q)) := by sorry

theorem rfMapRows_fast (hn : Fast n') (he : Fast e) (ha : Fast a') (hp : Fast p') (hg : Fast g) :
    TableRows (fun q => rfMapRows (n' q) (e q) (a' q) (p' q) (g q)) := by sorry

theorem rfMapOut_fast (hn : Fast n') (he : Fast e) (ha : Fast a') (hp : Fast p') (hg : Fast g) :
    Fast (fun q => rfMapOut (n' q) (e q) (a' q) (p' q) (g q)) := by sorry

theorem rfMap_print (hn : Fast n') (he : Fast e) (ha : Fast a') (hp : Fast p') (hg : Fast g)
    (hw : ∀ q, 0<e q) :
    BinaryPrinted (fun q => rfMap (n' q) (a' q) (p' q) (g q) (hw q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Unzip
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Quotient and remainder on the paired alphabet -/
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

theorem mbLetter_pos (ha : 2≤a) : 0<bits a := by sorry

theorem mbTag_pos (ha : 2≤a) : 0<bits (a+1) := by sorry

theorem mbSymbol_pos (ha : 2≤a) : 0<bits ((a+1)*a) := by sorry

theorem mbRadix_width (a : ℕ) : mbRadix a ≤ 2^mbWidth a := by sorry

theorem mbWide (x : Fin ((a+1)*a)) : x.val < 2^mbWidth a := by sorry

theorem mbWide_left (ha : 2≤a) (x : Fin (a+1)) : x.val < 2^mbWidth a := by sorry

theorem mbWide_right (x : Fin a) : x.val < 2^mbWidth a := by sorry

def mbHigh (a : ℕ) : BinaryMap (bits ((a+1)*a)) (mbWidth a) :=
  let hw := mbWidth_pos a
  let d := bits ((a+1)*a)
  (mbTap (mbWidth a) hw (mbShift a)).comp ((mbOp .times hw).comp
    ((mbTap d hw 0).pair (positiveConst d hw (mbScale a))))

theorem mbHigh_run (ha : 2≤a) (i : Fin (a+1)) (j : Fin a) :
    ComputesBits (mbHigh a) (code (finProdFinEquiv (i,j))) (code (BitVec.ofNat (mbWidth a) i.val)) := by sorry

def mbTag (ha : 2≤a) : BinaryMap (bits ((a+1)*a)) (bits (a+1)) :=
  (mbTap (mbWidth a) (mbTag_pos ha) 0).comp (mbHigh a)

theorem mbTag_run (ha : 2≤a) (i : Fin (a+1)) (j : Fin a) :
    ComputesBits (mbTag ha) (code (finProdFinEquiv (i,j))) (code i) := by sorry

def mbLetter (ha : 2≤a) : BinaryMap (bits ((a+1)*a)) (bits a) :=
  let d := bits ((a+1)*a)
  let hw := mbWidth_pos a
  let row := (mbOp .times hw).comp ((positiveConst d hw a).pair (mbHigh a))
  (mbTap (mbWidth a) (mbLetter_pos ha) 0).comp ((mbOp .diff hw).comp ((mbTap d hw 0).pair row))

theorem mbLetter_run (ha : 2≤a) (i : Fin (a+1)) (j : Fin a) :
    ComputesBits (mbLetter ha) (code (finProdFinEquiv (i,j))) (code j) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coin
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Quadratic width and gate bounds for the positive-amplitude controlled coin -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open RoutingRecord (Word)
open Control GridFlagAux ShuffleLift
open SchurControl (carry)
open scoped Classical InnerProductSpace
variable {n m N w p q k a b : ℕ}
variable {L W P Q : ℕ → ℕ}

open UniformDigitCoin (join_eq)
variable {x u : BitVec w} {t : Word p} {f c : Bool} {v : ℕ → Bool}

theorem pcDraw_fee (w p : ℕ) :
    (pcDraw w p).length ≤ (p+1)^2+(p+1) := by sorry

theorem pcWave_fee (w p : ℕ) :
    (pcWave w p).length ≤ 2+2*((p+1)^2+(p+1)) + 24*(pcMap w p).count+5 := by sorry

theorem pcScale_fee (w p : ℕ) :
    (pcScale w p).length ≤
      3*(2+2*((p+1)^2+(p+1)) + 24*(pcMap w p).count+5) +
      4*(28*pcRoom w p+39)+2 := by sorry

theorem pcMap_bound (w p : ℕ) :
    (pcMap w (p+4)).count ≤ 2+169*exprCap pcExpr*(w+p+1)^2 := by sorry

theorem positiveCoin_bound (w p : ℕ) :
    positiveCoinWidth w p + (positiveCoin w p).length ≤
      (4000+33000*exprCap pcExpr)*(w+p+1)^2 := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Shear End Placement
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Active wires of the actual placed shear program -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainShearEnd

open Model Control GridFlagAux GridTensor GridTensorCore
open ShearGatesFactors
open MainShear (span)
open ShearEndLayout
open scoped Classical

variable {n p q κ t a r w s m : ℕ}

theorem promote_left (L : Layout m w s) (P : Layout s a t) (i : Fin w) :
    promote L P (.inl (flat w a (.inl i))) = L (.inl i) := by sorry

theorem promote_right (L : Layout m w s) (P : Layout s a t) (i : Fin a) :
    promote L P (.inl (flat w a (.inr i))) = L (.inr (P (.inl i))) := by sorry

theorem combined_left (d : ℕ) (i : Fin d) :
    (combined d t a w (.inl (flat d w (.inl i)))).val = i.val := by sorry

theorem combined_right (d : ℕ) (i : Fin w) :
    (combined d t a w (.inl (flat d w (.inr i)))).val = d+t+a+i.val := by sorry

def regAddress (n p q b j : ℕ) :=
  if j < controlWidth n p then b+j else planeAddress n q (j-controlWidth n p)

theorem active_address (j : Fin (regSize n p (2*κ))) :
    (activeLayout n p κ t a (.inl j)).val =
      regAddress n p (2*κ) (SumWidth n κ t) j.val := by sorry

def address (n p q b j : ℕ) :=
  if j < regSize n p q then regAddress n p q b j
  else b+controlWidth n p+(j-regSize n p q)

theorem wire (e : regSize n p (2*κ)+a=r) (j : Fin r) :
    (programLayout n p κ t a e (.inl j)).val =
      address n p (2*κ) (SumWidth n κ t) j.val := by sorry

end FourierSchur.MainShearEnd

end
end

-- Main Shear Outlet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Cropping normalized entries to the requested matrix shape -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.MainShear
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open SchurCode (pack)
open Rank (ZMat)
open scoped Classical
variable {v R d n w p m k t i j : ℕ} {τ : ℝ}
variable {f g h l e u z : ℕ → ℕ}
open OriginalAlphabet.WalkPrinter (power_fast)
variable {I : Type} {M : ℕ} {F : ℕ → ℕ} {a : ℕ → ℤ}

theorem outCell_bound (D : Divisor d) (k N : ℕ) (hp : 0<p) (hM : 0<M) (i j : ℕ) :
    (outCell D k N hp hM i j).count ≤ (restore D k hp).count := by sorry

def outRow (D : Divisor d) (k N : ℕ) (hn : 0<n) (hp : 0<p) (hM : 0<M) (i : ℕ) :
    BinaryMap (M*work d k p) (n*p) :=
  BinaryMap.tab (outCell D k N hp hM i) (restore D k hp).count
    (outCell_bound D k N hp hM i) hn

def outlet (D : Divisor d) (k N : ℕ) (hn : 0<n) (hp : 0<p) (hM : 0<M) :
    BinaryMap (M*work d k p) (span n p) :=
  BinaryMap.tab (outRow D k N hn hp hM) ((restore D k hp).count*n) (fun _ => le_rfl) hn

theorem outlet_run (D : Divisor d) (k N : ℕ) (hn : 0<n) (hp : 0<p) (hM : 0<M)
    (X : Bank M (work d k p)) (Z : ZMat n)
    (h : ∀ i j : Fin n, X (clip hM (addr N 0 i.val j.val)) =
      BitVec.ofInt (work d k p) ((d:ℤ)^k * Z i j)) :
    ComputesBits (outlet D k N hn hp hM) (frame X) (table (ModularProduct.bits p Z)) := by sorry

theorem outlet_print (D : Divisor d) (hl : Small l) (he : Small e) (hp : ∀ q, 0<e q)
    (hf : Fast f) (hg : Fast g) (hM : ∀ q, 0<g q) (hu : Fast u) (hn : ∀ q, 0<u q) :
    BinaryPrinted (fun q => outlet D (l q) (f q) (hn q) (hp q) (hM q)) := by sorry

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Scan Local
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reading either tick and reset lane in a single raw record -/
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

theorem advance_print (hf : Fast f) : BinaryPrinted (fun q => advance (f q)) := by sorry

abbrev Local (L : ℕ) := (Bool → Tick L) × (Bool → Bool)
def lane (b : Bool) (hn : 0<n) :=
  if b then BinaryMap.snd n hn else BinaryMap.fst hn n

theorem lane_run (b : Bool) (hn : 0<n) (x : Bool → Bits n) :
    ComputesBits (lane b hn) (join (x false) (x true)) (x b) := by sorry

theorem lane_print (b : Bool) (hf : Fast f) (hn : ∀ q, 0<f q) :
    BinaryPrinted (fun q => lane b (hn q)) := by sorry

def localSite (L : ℕ) (b : Bool) :=
  (site L).comp ((lane b (tick_pos L)).comp
    (BinaryMap.fst (Nat.add_pos_left (tick_pos L) (tick L)) 2))

def localFlag (L : ℕ) (b : Bool) :=
  (lane b (Nat.succ_pos 0)).comp (BinaryMap.snd (positiveTimeWidth L) (show 0<1+1 by decide))

theorem localSite_run (x : Local L) (b : Bool) :
    ComputesBits (localSite L b) (positiveRawBits x) (positiveSiteBits (CBuildPower.site L (x.1 b))) := by sorry

theorem localFlag_run (x : Local L) (b : Bool) :
    ComputesBits (localFlag L b) (positiveRawBits x) (positiveBool (x.2 b)) := by sorry

theorem localSite_print (hf : Fast f) (b : Bool) :
    BinaryPrinted (fun q => localSite (f q) b) := by sorry

theorem localFlag_print (hf : Fast f) (b : Bool) :
    BinaryPrinted (fun q => localFlag (f q) b) := by sorry

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Forward Store
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Assemble all site records, including the padded last cell -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join)
open CTwoDet (Words)
open scoped Classical
variable {n m N k t s r w z i j d a b c p L : ℕ} {v : ℕ → Bool}
variable {X Y Z : ℕ → ℕ} {x y : BitVec w} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
variable {D E F : PMat} {M U : Words (Fin r) w} {D' E' F' : ℕ → PMat}

open CTwoBase (diag side)
variable {Q : psBand m r w} {j₀ : Fin m} {V : psM r w} {b₀ : Bool}

def psBackEnd (m r w : ℕ) := psDeckWidth m r w + 2 + psBackFee m r w
def psNextLo (m r w i : ℕ) :=
  if i+1<m then psPort r w (i+1) 3 else (fun _ _ _ : ℕ => psDeckWidth m r w)
def psBackOut (m r w i : ℕ) :=
  let p := pmWidth r w
  let write := pmWrite r w
  joinAt p (write (psPort r w i 0))
    (joinAt p (write (psHistory m r w (psBackwardReverse m i)))
      (joinAt p (write (psPort r w i 1))
        (joinAt p (write (psPort r w i 2))
          (joinAt p (write (psNextLo m r w i)) (write (psPort r w i 4))))))

theorem psDeck_lt (m r w : ℕ) : psDeckWidth m r w < psBackEnd m r w := by sorry

theorem psNextLo_safe (m r w i : ℕ) :
    PMReady (psBackEnd m r w) r (2*w+4) (psNextLo m r w i) := by sorry

theorem psNextLo_read (hv : AtBits v 0 (psDeck Q)) (hz : FixedPair v (psDeckWidth m r w))
    (i : Fin m) :
    PMRead v (psNextLo m r w i.val) (psAhead Q i) := by sorry

theorem psRight_safe (hi : i<m) (r w : ℕ) :
    PMReady (psBackEnd m r w) r (2*w+4) (psHistory m r w (psBackwardReverse m i)) := by sorry

theorem psBackOut_safe (m r w : ℕ) :
    Available (psBackEnd m r w) m (psSiteWidth r w) (psBackOut m r w) := by sorry

theorem psBackOut_read (hr : 0<r) (hv : AtBits v 0 (psDeck Q))
    (hz : FixedPair v (psDeckWidth m r w))
    (hh : Runs (psDeckWidth m r w+2) (psBackFee m r w) (psBackRows m r w) v)
    (i : Fin m) :
    Reads v (psBackOut m r w i.val) (psSite Q i) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Match
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2. Overlap and distance after sorting on padded physical registers

The route recorded by the sorter is exactly the complete history of the refinement.
The strictly ordered records account for all but the collision bound. The remaining
amplitudes are nonnegative and therefore cannot decrease the real overlap. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model RefineCode RefineMatch RefineKeys
open LabelConversion (Packed Tableau)
open NandCompiler (join)
open SmallCycleControl (bits)
open Tableaux (SYT Refines)
open scoped Classical
variable {n d h N : ℕ}

open Finset
open scoped InnerProductSpace

theorem psMatch_overlap (J : Tableau n d) (h N : ℕ) :
    1 - (n:ℝ)^2 / (2 * (2:ℝ)^h) ≤
      (⟪∑ K : Keys n h, (Real.sqrt (weight (sites J) K):ℂ) • basisPad N (psSorted J K),
        ∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T:ℂ) •
          ∑ K : Keys n h, (Real.sqrt (weight (consecutive J) K):ℂ) •
            basisPad N (join (join (decodeData J) (psKeys K))
              (rfWord n (bits n) (rfHistory n T)))⟫_ℂ).re := by sorry

theorem psMatch_distance_sq (J : Tableau n d) (h : ℕ)
    (hN : compactCellsSize n d + n*h + n * bits n ≤ N) :
    ‖(∑ K : Keys n h, (Real.sqrt (weight (sites J) K):ℂ) • basisPad N (psSorted J K)) -
      (∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T:ℂ) •
        ∑ K : Keys n h, (Real.sqrt (weight (consecutive J) K):ℂ) •
          basisPad N (join (join (decodeData J) (psKeys K))
            (rfWord n (bits n) (rfHistory n T))))‖ ^ 2 ≤ (n:ℝ)^2 / (2:ℝ)^h := by sorry

theorem psMatch_distance (J : Tableau n d) (L : ℕ)
    (hN : compactCellsSize n d + n*(4*L) + n * bits n ≤ N) :
    ‖(∑ K : Keys n (4*L), (Real.sqrt (weight (sites J) K):ℂ) • basisPad N (psSorted J K)) -
      (∑ T : SYT J.1, ((Canonical.vectors J.1 J.2).coeff T:ℂ) •
        ∑ K : Keys n (4*L), (Real.sqrt (weight (consecutive J) K):ℂ) •
          basisPad N (join (join (decodeData J) (psKeys K))
            (rfWord n (bits n) (rfHistory n T))))‖ ≤ (n:ℝ) / ((2:ℝ)^L)^2 := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Matrix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Independent count scans for all candidate cells -/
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

abbrev StripMatrix := ℕ → ℕ → RfArg → ℕ → ℕ

def stripRate (n w : ℕ) (p : WordExpr RfArg) := eUnit w p*n
def stripMatrixFee (n w : ℕ) (p : WordExpr RfArg) := stripRate n w p*n
def stripMatrixRows (N z n w : ℕ) (p : WordExpr RfArg) (D : StripMatrix) :=
  tile (stripRate n w p) (fun j => eRows (N+stripRate n w p*j) z w p (D j))
def stripMatrixPort (N z n w : ℕ) (p : WordExpr RfArg) (j : ℕ) :=
  ePort (N+stripRate n w p*j) z w p n

def stripStores (v : ℕ → Bool) (n w : ℕ) (B : DataBank) (X : ℕ → ℕ) :=
  ∀ j<n, Stores v (B j) (BitVec.ofNat w (X j))

variable {D : StripMatrix} {p : WordExpr RfArg}

theorem stripMatrix_safe (hz : z+2≤N) (hw : 0<w)
    (hb : ∀ j<n, ∀ i<n, ∀ x, Accepts N w (D j i x)) (p : WordExpr RfArg) :
    Live N (stripMatrixFee n w p) (stripMatrixRows N z n w p D) := by sorry

theorem stripMatrix_before (hz : z+2≤N) (n w : ℕ) (p : WordExpr RfArg) :
    Available (N+stripMatrixFee n w p) n w (stripMatrixPort N z n w p) := by sorry

theorem stripMatrix_run {H : ℕ → ℕ → RfArg → BitVec w} {P : ℕ → ℕ → Prop}
    [∀ j, DecidablePred (P j)] (hz : FixedPair v z) (hw : 0<w)
    (hb : ∀ j<n, ∀ i<n, ∀ x, Stores v (D j i x) (H j i x))
    (hp : ∀ j<n, ∀ i<n, ExprFlag (H j i) p (P j i))
    (hr : Runs N (stripMatrixFee n w p) (stripMatrixRows N z n w p D) v) :
    stripStores v n w (stripMatrixPort N z n w p) (fun j => stripCount n (P j)) := by sorry

theorem stripRate_fast (hn : Fast f) (hw : Fast g) (p : WordExpr RfArg) :
    Fast (fun q => stripRate (f q) (g q) p) := by sorry

theorem stripMatrixFee_fast (hn : Fast f) (hw : Fast g) (p : WordExpr RfArg) :
    Fast (fun q => stripMatrixFee (f q) (g q) p) := by sorry

theorem stripMatrixPort_fast (hN : Fast a) (hz : Fast b) (hn : Fast f) (hw : Fast g)
    (p : WordExpr RfArg) :
    BinaryBank (fun q => stripMatrixPort (a q) (b q) (f q) (g q) p) := by sorry

theorem stripMatrixRows_fast {Q : ℕ → StripMatrix} (hN : Fast a) (hz : Fast b)
    (hn : Fast f) (hw : Fast g) (p : WordExpr RfArg)
    (hq : ∀ {j i}, Fast j → Fast i → ∀ x, TableBits (fun q => Q q (j q) (i q) x)) :
    TableRows (fun q => stripMatrixRows (a q) (b q) (f q) (g q) p (Q q)) := by sorry

end FourierSchur.SmallUniform

end
end
