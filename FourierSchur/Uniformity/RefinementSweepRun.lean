import FourierSchur.Uniformity.PositiveScanIter
import FourierSchur.Uniformity.CosetMiddleCircuit
import FourierSchur.Uniformity.BranchLevelProduct
import FourierSchur.SchurTransform.RefinementCircuit
import FourierSchur.Uniformity.PositiveVariableMiddleDecode
import FourierSchur.Hecke.InitialState

-- Small Uniform Chronology Refinement Sweep Run
section

/-! # The compiled sweep returns the prescribed floor at every step -/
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

variable {B : ℕ → ℕ → ℕ}

theorem rfRows_run (hv : StripTape n V) (hz : FixedPair v z) (hw : StripWidth n b w)
    (hy : r≤2*n) (hB : ∀ j<n, Stores v (B j) (BitVec.ofNat w (V j)))
    (hY : Stores v Y (BitVec.ofNat w r)) (hr : Runs N (rfUnit w*n) (rfRows N z w b B Y) v) :
    Stores v (rfPort N z w b n) (BitVec.ofNat w (rfAcc V r b n)) := by
  suffices ∀ j≤n, Stores v (rfPort N z w b j) (BitVec.ofNat w (rfAcc V r b j)) from
    this n le_rfl
  intro j hj
  induction j with
  | zero =>
    rw [rfPort,if_pos rfl,rfAcc]
    exact power_stores hz _ _
  | succ j ih =>
    let U := rfFields (B j) Y (rfPort N z w b j)
    have he (i : RfArg) : Stores v (U i) (rfInputs (V j) r (rfAcc V r b j) w i) := by
      cases i
      · exact hB j hj
      · exact hY
      · exact ih (by omega)
    have hw' : 0<w := by have := hw.size;omega
    obtain ⟨hp,hq⟩ := concat_run (tile_run hr j hj)
    obtain ⟨hu,ht⟩ := concat_run hq
    have h₁ := expr_run rfTop hw' hz he hp
    have h₂ := expr_run rfBottom hw' hz he hu
    obtain ⟨hx,hy'⟩ := rfTopBottom_value hw (V j) r (rfAcc V r b j) (hv.small j hj) hy
    rw [hx] at h₁
    rw [hy'] at h₂
    have hh := rfLow_stores (quotient_run hw' hz h₁ h₂ ht) (show w≤w+0+1 by omega)
    rw [rfDivide_step hw hv hy hj] at hh
    rw [rfPort,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
    exact hh

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Table TM
section

/-! # Binary generator for every block with varying size and indices -/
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
open CBuildBase (Lane Scalar Power SiteInfo SlotState)
open CBuildLists (Context Half)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
open scoped Classical
variable {n m N w p q k a b t L i j r : ℕ}
variable {l e h f g u z : ℕ → ℕ}
variable {v : ℕ → Bool}

variable {i' j' : ℕ → ℕ}

namespace PositiveWeights
variable (B : PositiveWeights) (b₀ : PositiveBlock)

theorem entry_print (hl : Small l) (hi : Fast i') (hj : Fast j') :
    BinaryPrinted (fun q => B.entry b₀ (l q) (i' q) (j' q)) := by
  have he := hl.binary
  cases b₀ with
  | diagonal h =>
    exact (poPromote_print he).comp (B.home_print hl h hi hj)
      (poContextWidth_fast he) (poWidth_fast he)
  | edge d =>
    exact (poPromote_print he).comp (poAdjacent_print he d hi hj)
      (poContextWidth_fast he) (poWidth_fast he)

theorem row_print (hl : Small l) (hi : Fast i') :
    BinaryPrinted (fun q => B.row b₀ (l q) (i' q)) := by
  have he := hl.binary
  exact BinaryPrinted.tab (D:=fun q => B.entry b₀ (l q) (i' q))
    (poContextWidth_fast he) (poOutputWidth_fast he) (nplus (B.cap_fast hl) (fast_const 2))
    (positiveLanes_fast he) (fun q => B.entry_cap b₀ (l q) (i' q))
    (fun _ => positiveLanes_pos _) (B.entry_print b₀ (hl.comp TMPair.unpair.fst)
      (hi.comp TMPair.unpair.fst) TMPair.unpair.snd)

theorem matrix_print (hl : Small l) :
    BinaryPrinted (fun q => B.matrix b₀ (l q)) := by
  have he := hl.binary
  have hu := positiveLanes_fast he
  exact BinaryPrinted.tab (D:=fun q => B.row b₀ (l q))
    (poContextWidth_fast he) (nprod hu (poOutputWidth_fast he))
    (nprod (nplus (B.cap_fast hl) (fast_const 2)) hu)
    hu (fun _ _ => le_rfl) (fun _ => positiveLanes_pos _)
    (B.row_print b₀ (hl.comp TMPair.unpair.fst) TMPair.unpair.snd)
end PositiveWeights

end FourierSchur.SmallUniform

end
end

-- Main Dag Complex
section

/-! Complex arithmetic on the two little-endian fixed-point fields. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6700
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.SmallUniform
open Model EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt)
open BitCircuit (code width)
open NandCompiler (join)
open ElementaryFixed (W C quant mul cmul ofNatWord)
open ElementarySize (IsPolynomial const index)
open LinearOccupationOracle (precision depth evaluator)
open LinearOccupationDAG (Aux Input)
open scoped Classical
namespace MainDag
variable {n m p k l i b κ : ℕ} {N M P K L B J : ℕ → ℕ}

def subC (p : ℕ) : BinaryMap (span p+span p) (span p) :=
  let a := BinaryMap.fst (span_pos p) (span p)
  let b := BinaryMap.snd (span p) (span_pos p)
  let l := realMap p
  let r := imagMap p
  let d := subMap p
  (d.comp ((l.comp a).pair (l.comp b))).pair (d.comp ((r.comp a).pair (r.comp b)))

def timesC (p : ℕ) : BinaryMap (span p+span p) (span p) :=
  let a := BinaryMap.fst (span_pos p) (span p)
  let b := BinaryMap.snd (span p) (span_pos p)
  let l := realMap p
  let r := imagMap p
  let d := wordMul p
  let ac := d.comp ((l.comp a).pair (l.comp b))
  let bd := d.comp ((r.comp a).pair (r.comp b))
  let ad := d.comp ((l.comp a).pair (r.comp b))
  let bc := d.comp ((r.comp a).pair (l.comp b))
  ((subMap p).comp (ac.pair bd)).pair ((addMap p).comp (ad.pair bc))

def starC (p : ℕ) : BinaryMap (span p) (span p) :=
  (realMap p).pair ((subMap p).comp ((constant (span p) p 0).pair (imagMap p)))

theorem subC_run (x y : C p) :
    ComputesBits (subC p) (join (code x) (code y)) (code (LinearOccupationError.csub x y)) := by
  have ha := ComputesBits.fst (span_pos p) (code x) (code y)
  have hb := ComputesBits.snd (span_pos p) (code x) (code y)
  exact assemble (p:=p)
    ((subMap_run x.1 y.1).comp (((realMap_run x).comp ha).pair ((realMap_run y).comp hb)))
    ((subMap_run x.2 y.2).comp (((imagMap_run x).comp ha).pair ((imagMap_run y).comp hb)))

theorem timesC_run (x y : C p) :
    ComputesBits (timesC p) (join (code x) (code y)) (code (cmul x y)) := by
  have ha := ComputesBits.fst (span_pos p) (code x) (code y)
  have hb := ComputesBits.snd (span_pos p) (code x) (code y)
  have ac := (wordMul_run p x.1 y.1).comp (((realMap_run x).comp ha).pair ((realMap_run y).comp hb))
  have bd := (wordMul_run p x.2 y.2).comp (((imagMap_run x).comp ha).pair ((imagMap_run y).comp hb))
  have ad := (wordMul_run p x.1 y.2).comp (((realMap_run x).comp ha).pair ((imagMap_run y).comp hb))
  have bc := (wordMul_run p x.2 y.1).comp (((imagMap_run x).comp ha).pair ((realMap_run y).comp hb))
  exact assemble (p:=p) ((subMap_run (mul x.1 y.1) (mul x.2 y.2)).comp (ac.pair bd))
    ((addMap_run (mul x.1 y.2) (mul x.2 y.1)).comp (ad.pair bc))

theorem starC_run (x : C p) :
    ComputesBits (starC p) (code x) (code (LinearOccupationError.starWord x)) :=
  assemble (p:=p) (realMap_run x)
    ((subMap_run (0 : W p) x.2).comp ((constant_run (code x) (0 : W p)).pair (imagMap_run x)))

end MainDag

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Summand
section

/-! # Selecting moment registers and multiplying by the reciprocal degree -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)
variable {n m N w a b j k t u z : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {F : ∀ q, BinaryMap (f q) (g q)} {G : ∀ q, BinaryMap (g q) (h q)}
variable {H : ∀ q, BinaryMap (f q) (h q)}
variable {P : BinaryMap n m} {Q : BinaryMap m k} {R : BinaryMap n k}
variable {x : Bits n} {y : Bits m} {z' : Bits k}

open CBuildFixed (p Word evalInput rawInput powerWord monomial expansion summand invWord raw)
open CFourNumeric (degree)
open CFourCoeff (Deg)
open CFourSlots (Code)
open ElementaryFixed (quant mul ofNatWord)
open ElementarySize (IsPolynomial const)
open CBuildLists (Context)
open SchurCode (pack)
variable {L : ℕ} {L' K' A' : ℕ → ℕ} {c' b' : ℕ → Bool}
variable {s' : ∀ q, Code (L' q)} {a' : ∀ q, Deg (L' q)}

namespace PositiveFixed

def argPair (L : ℕ) : BinaryMap (evalWidth L) (doubleWidth L) :=
  (BinaryMap.fst (width_pos L) (tailWidth L)).pair
    ((BinaryMap.fst (width_pos L) (unitsWidth L)).comp
      (BinaryMap.snd (widthOf L) (tailWidth_pos L)))

def unitMap (L a : ℕ) : BinaryMap (evalWidth L) (widthOf L) :=
  (BinaryMap.entry (width_pos L) (CBuildFixed.index L a)).comp
    ((BinaryMap.snd (widthOf L) (unitsWidth_pos L)).comp
      (BinaryMap.snd (widthOf L) (tailWidth_pos L)))

theorem argPair_run (x : evalInput L) :
    ComputesBits (argPair L) (evalBits x) (join (code x.1) (code x.2.1)) :=
  (ComputesBits.fst (width_pos L) _ _).pair ((ComputesBits.fst (width_pos L) _ _).comp
    (ComputesBits.snd (tailWidth_pos L) _ _))

theorem unitMap_run (x : evalInput L) (a : ℕ) :
    ComputesBits (unitMap L a) (evalBits x) (code (x.2.2 (CBuildFixed.index L a))) :=
  (ComputesBits.entry (width_pos L) (CBuildFixed.index L a) (fun i => code (x.2.2 i))).comp
    ((ComputesBits.snd (unitsWidth_pos L) _ _).comp (ComputesBits.snd (tailWidth_pos L) _ _))

theorem argPair_print (hL : Small L') : WordPrinted (fun q => argPair (L' q)) := by
  have hw := (width_small hL).binary
  have ht := tailWidth_fast hL
  exact (WordPrinted.fst hw ht (fun _ => width_pos _)).pair
    ((WordPrinted.fst hw (unitsWidth_fast hL) (fun _ => width_pos _)).comp
      (WordPrinted.snd hw ht (fun _ => tailWidth_pos _)))

theorem unitMap_print (hL : Small L') (ha : Fast A') :
    WordPrinted (fun q => unitMap (L' q) (A' q)) := by
  have hw := (width_small hL).binary
  exact (WordPrinted.entry (i:=fun q => CBuildFixed.index (L' q) (A' q))
    (degrees_small hL).binary hw (fun _ => width_pos _) (min_fast ha (degree_small hL).binary)).comp
    ((WordPrinted.snd hw (unitsWidth_fast hL) (fun _ => unitsWidth_pos _)).comp
      (WordPrinted.snd hw (tailWidth_fast hL) (fun _ => tailWidth_pos _)))

def summandMap (L k a : ℕ) : BinaryMap (evalWidth L) (widthOf L) :=
  let m := (monoMap L (k+1) a).comp (argPair L)
  let r := constant (evalWidth L) L (quant (p L) (1/((k:ℝ)+1)))
  let u := (positiveMul L).comp ((unitMap L a).pair r)
  (positiveMul L).comp (m.pair u)

theorem summandMap_run (x : evalInput L) (k a : ℕ) :
    ComputesBits (summandMap L k a) (evalBits x) (code (summand L x k a)) := by
  have m := (monoMap_run x.1 x.2.1 (k+1) a).comp (argPair_run x)
  have r := constant_run (L:=L) (evalBits x) (quant (p L) (1/((k:ℝ)+1)))
  have u := (positiveMul_run L _ _).comp ((unitMap_run x a).pair r)
  exact (positiveMul_run L _ _).comp (m.pair u)

theorem summandMap_print (hL : Small L') (hk : Small K') (ha : Small A') :
    WordPrinted (fun q => summandMap (L' q) (K' q) (A' q)) := by
  have m := (monoMap_print hL (hk.add (Small.const 1)) ha).comp (argPair_print hL)
  have r := quant_print (evalWidth_fast hL) hL (Exact.one.div (hk.exact.add Exact.one))
  have u := (mul_print hL).comp ((unitMap_print hL ha.binary).pair r)
  exact (mul_print hL).comp (m.pair u)

def summandFee (L : ℕ) := (0+monoFee L)+(0+2+(positiveMul L).count)+(positiveMul L).count

theorem summandMap_bound (hk : k < CFourNumeric.degree L) (a : ℕ) :
    (summandMap L k a).count ≤ summandFee L :=
  Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_left (monoMap_bound (k:=k+1) hk a) _) _) _

theorem summandFee_cost : IsPolynomial summandFee :=
  (((const 0).add monoFee_cost).add ((const 2).add positiveMul_cost)).add positiveMul_cost

theorem summandFee_fast (hL : Small L') : Fast (fun q => summandFee (L' q)) :=
  let m := (mul_print hL).printed.count
  nplus (nplus (nplus (fast_const 0) (monoFee_fast hL)) (nplus (fast_const 2) m)) m

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Main Shear Atom
section

/-! # Uniform arithmetic on arbitrary nonempty binary words -/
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

def atom (op : WordOp) (hw : 0<w) : BinaryMap (w+w) w where
  count := 2 + wordOpFee op w
  rows := concatAt 2 firstPair (wordOpRows op (w+w+2) (w+w) w id (fun i => w+i))
  out := wordOpPort op (w+w+2) (w+w) w
  pos := hw
  safe := concat_safe (firstPair_safe _) (wordOp_safe op hw le_rfl
    (fun i hi => hi.trans_le ((Nat.le_add_right w w).trans (Nat.le_add_right ..)))
    ((seq_at w w).weaken (Nat.le_add_right ..)))
  ready := by rw [← Nat.add_assoc]; exact wordOp_before op w le_rfl

theorem atom_run (op : WordOp) (hw : 0<w) (x y : BitVec w) :
    ComputesBits (atom op hw) (join (code x) (code y)) (code (wordOpEval op x y)) := by
  intro a hv hs
  obtain ⟨hx,hy⟩ := at_join.mp hv
  obtain ⟨hp,ht⟩ := concat_run hs
  rw [Nat.zero_add] at hy
  exact stores_code.mp (wordOp_run op hw (firstPair_run hp) (stores_code.mpr (reads_seq hx))
    (stores_code.mpr hy) ht)

theorem atom_print (op : WordOp) (hg : Fast g) (hw : ∀ q, 0<g q) :
    BinaryPrinted (fun q => atom op (hw q)) := by
  have h := hg.comp TMPair.unpair.fst
  have hn := nplus h h
  have hx : TableBits (fun _ : ℕ => id) := fun {_} hi => hi
  have hy : TableBits (fun q : ℕ => fun i => g q.unpair.1+i) := fun {_} hi => nplus h hi
  exact ⟨nplus (fast_const 2) (wordOpFee_fast op hg),
    concat_fast (fast_const 2) firstPair_fast
      (wordOpRows_fast op (nplus hn (fast_const 2)) hn h hx hy),
    wordOpPort_fast op (nplus hn (fast_const 2)) hn h⟩

theorem atom_bound (op : WordOp) (hw : 0<w) :
    (atom op hw).count ≤ 26*(w+1)^2 := by
  change 2+wordOpFee op w ≤ _
  nlinarith [wordOp_fee op w]

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Scan Widths
section

/-! # Register sizes and arithmetic for the two scan directions -/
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

abbrev tick (L : ℕ) := L+2
abbrev powers (L : ℕ) := positiveDegrees L*positivePowerWidth L
abbrev feed (L : ℕ) := positiveSiteWidth L + (1+positiveStateWidth L)
abbrev frame (L : ℕ) := positiveSiteWidth L+positiveStateWidth L
abbrev joinSize (L : ℕ) := positiveStateWidth L+positiveSiteWidth L

theorem tick_pos (L : ℕ) : 0<tick L := Nat.succ_pos _
theorem degree_pos (L : ℕ) : 0<positiveDegrees L := Nat.succ_pos _
theorem pow_pos (L : ℕ) : 0<positivePowerWidth L := Nat.succ_pos _
theorem codes_pos (L : ℕ) : 0<positiveCodes L := Nat.succ_pos _
theorem powers_pos (L : ℕ) : 0<powers L := Nat.mul_pos (degree_pos L) (pow_pos L)
theorem site_pos (L : ℕ) : 0<positiveSiteWidth L := Nat.add_pos_left (tick_pos L) _
theorem slot_pos (L : ℕ) : 0<positiveSlotWidth L := Nat.add_pos_left (Nat.succ_pos _) _
theorem state_pos (L : ℕ) : 0<positiveStateWidth L := Nat.mul_pos (codes_pos L) (slot_pos L)
theorem route_pos (L : ℕ) : 0<positiveRouteWidth L := Nat.mul_pos (codes_pos L) (codes_pos L)
theorem half_pos (L : ℕ) : 0<positiveHalfWidth L := Nat.add_pos_right _ (route_pos L)
theorem raw_pos (L : ℕ) : 0<positiveRawWidth L := Nat.succ_pos _
theorem frame_pos (L : ℕ) : 0<frame L := Nat.add_pos_left (site_pos L) _

theorem tick_fast (hf : Fast f) : Fast (fun q => tick (f q)) := nplus hf (fast_const 2)
theorem degree_fast (hf : Fast f) : Fast (fun q => positiveDegrees (f q)) :=
  nplus (nprod (fast_const 100) hf) (fast_const 1)
theorem pow_fast (hf : Fast f) : Fast (fun q => positivePowerWidth (f q)) := by
  simp only [positivePowerWidth,sq]
  exact nplus (nprod (fast_const 500) (nprod hf hf)) (fast_const 2)
theorem powers_fast (hf : Fast f) : Fast (fun q => powers (f q)) :=
  nprod (degree_fast hf) (pow_fast hf)
theorem site_fast (hf : Fast f) : Fast (fun q => positiveSiteWidth (f q)) :=
  nplus (tick_fast hf) (powers_fast hf)
theorem slot_fast (hf : Fast f) : Fast (fun q => positiveSlotWidth (f q)) :=
  nplus (fast_const 1) (site_fast hf)
theorem state_fast (hf : Fast f) : Fast (fun q => positiveStateWidth (f q)) :=
  nprod (positiveCodes_fast hf) (slot_fast hf)
theorem route_fast (hf : Fast f) : Fast (fun q => positiveRouteWidth (f q)) :=
  nprod (positiveCodes_fast hf) (positiveCodes_fast hf)
theorem frame_fast (hf : Fast f) : Fast (fun q => frame (f q)) :=
  nplus (site_fast hf) (state_fast hf)
theorem feed_fast (hf : Fast f) : Fast (fun q => feed (f q)) :=
  nplus (site_fast hf) (nplus (fast_const 1) (state_fast hf))
theorem half_fast (hf : Fast f) : Fast (fun q => positiveHalfWidth (f q)) :=
  nplus (frame_fast hf) (route_fast hf)
theorem raw_fast (hf : Fast f) : Fast (fun q => positiveRawWidth (f q)) :=
  nplus (positiveTimeWidth_fast hf) (fast_const 2)
theorem context_fast (hf : Fast f) : Fast (fun q => positiveContextWidth (f q)) :=
  nplus (half_fast hf) (half_fast hf)

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Matrix Programs
section

/-! # BinaryMap implementations on the precise right-associated register layout -/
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

def pmThreeWidth (r w : ℕ) := pmWidth r w+(pmWidth r w+pmWidth r w)
def pmFourWidth (r w : ℕ) := pmWidth r w+pmThreeWidth r w
noncomputable def pmBase (r w : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => pmBase r w i + pmWidth r w

def pmInput (r w i : ℕ) := pmPorts (pmBase r w i) r w

theorem pmBase_eq (r w i : ℕ) : pmBase r w i = i*pmWidth r w := by
  induction i with
  | zero => rw [pmBase,Nat.zero_mul]
  | succ i ih => rw [pmBase,ih,Nat.succ_mul]

theorem pmInput_safe (hh : pmBase r w i + pmWidth r w ≤ n) :
    PMReady n r (2*w+4) (pmInput r w i) :=
  (pmPorts_before _ _ _).lift hh

theorem pmThree_safe (hi : i<3) (r w : ℕ) :
    PMReady (pmThreeWidth r w+2) r (2*w+4) (pmInput r w i) := by
  apply pmInput_safe
  rw [pmBase_eq,← Nat.succ_mul]
  exact (Nat.mul_le_mul_right (pmWidth r w) hi).trans (by unfold pmThreeWidth;omega)

theorem pmFour_safe (hi : i<4) (r w : ℕ) :
    PMReady (pmFourWidth r w+2) r (2*w+4) (pmInput r w i) := by
  apply pmInput_safe
  rw [pmBase_eq,← Nat.succ_mul]
  exact (Nat.mul_le_mul_right (pmWidth r w) hi).trans (by unfold pmFourWidth pmThreeWidth;omega)

def pmProduct (hr : 0<r) (w : ℕ) : BinaryMap (pmFourWidth r w) (pmWidth r w) where
  count := 2+pmCFee r w
  rows := concatAt 2 firstPair
    (pmCombine (pmFourWidth r w+2) (pmFourWidth r w) r w
      (pmInput r w 0) (pmInput r w 1) (pmInput r w 2) (pmInput r w 3))
  out := pmWrite r w (pmCBank (pmFourWidth r w+2) r w)
  pos := pmWidth_pos hr _
  safe := concat_safe (firstPair_safe _) (pmCombine_safe le_rfl
    (pmFour_safe (by decide) _ _) (pmFour_safe (by decide) _ _)
    (pmFour_safe (by decide) _ _) (pmFour_safe (by decide) _ _))
  ready := by
    rw [← Nat.add_assoc]
    exact pmWrite_safe (pmCombine_before _ _ _)

def pmFinish (w L : ℕ) (a b : Fin r) : BinaryMap (pmThreeWidth r w) (12*L+2) where
  count := 2+pmAFee r w L
  rows := concatAt 2 firstPair
    (pmAnswer (pmThreeWidth r w+2) (pmThreeWidth r w) r w L a.val b.val
      (pmInput r w 0) (pmInput r w 1) (pmInput r w 2))
  out := pmAWord (pmThreeWidth r w+2) r w L
  pos := Nat.succ_pos _
  safe := concat_safe (firstPair_safe _) (pmAnswer_safe le_rfl
    (pmThree_safe (by decide) _ _) (pmThree_safe (by decide) _ _)
    (pmThree_safe (by decide) _ _) _ a b)
  ready := by
    rw [← Nat.add_assoc]
    exact pmAnswer_before _ _ _ _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Sweep TM
section

/-! # The sweep is printable with linear dependence on the number of cells -/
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

variable {l f e g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {B : ℕ → ℕ → ℕ → ℕ}

theorem rfUnit_fast (he : Fast e) : Fast (fun q => rfUnit (e q)) :=
  nplus (exprFee_fast rfTop he) (nplus (exprFee_fast rfBottom he)
    (quotientFee_fast he (fast_const 0)))

theorem rfBase_fast (hl : Fast l) (he : Fast e) (hi : Fast i) :
    Fast (fun q => rfBase (l q) (e q) (i q)) :=
  nplus hl (nprod (rfUnit_fast he) hi)

theorem rfPart_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => rfPart (l q) (f q) (e q) (i q)) :=
  quotientWord_fast (nplus (nplus (rfBase_fast hl he hi) (exprFee_fast rfTop he))
    (exprFee_fast rfBottom he)) hf he (fast_const 0)

theorem rfPort_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hi : Fast i) : TableBits (fun q => rfPort (l q) (f q) (e q) (g q) (i q)) := by
  intro j hj
  simp only [rfPort,ite_apply]
  exact fast_if_eq (z:=0) hi (powerWord_fast hf hg hj)
    (rfPart_fast hl hf he (nat_sub.comp (hi.pair (fast_const 1))) hj)

theorem rfRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hg : Fast g)
    (hb : ∀ {i}, Fast i → TableBits (fun q => B q (i q))) (hs : TableBits S) :
    TableRows (fun q => rfRows (l q) (f q) (e q) (g q) (B q) (S q)) := by
  intro j hj
  apply tile_fast (rfUnit_fast he) hj
  intro i k hi hk
  have h₁ := rfBase_fast hl he hi
  have h₂ := exprFee_fast rfTop he
  have h₃ := exprFee_fast rfBottom he
  have hu (r : RfArg) : TableBits (fun q => rfFields (B q (i q)) (S q)
      (rfPort (l q) (f q) (e q) (g q) (i q)) r) := by
    cases r
    · exact hb hi
    · exact hs
    · exact rfPort_fast hl hf he hg hi
  exact concat_fast h₂ (exprRows_fast rfTop h₁ hf he hu)
    (concat_fast h₃ (exprRows_fast rfBottom (nplus h₁ h₂) hf he hu)
      (quotientRows_fast (nplus (nplus h₁ h₂) h₃) hf he (fast_const 0)
        (exprPort_fast rfTop h₁ hf he hu)
        (exprPort_fast rfBottom (nplus h₁ h₂) hf he hu))) hk

def rfUnitCost := exprCap rfTop+exprCap rfBottom+1000000

theorem rfQuotient_bound (w : ℕ) : quotientFee w 0 ≤ 1000000*(w+1)^4 := by
  apply (quotient_bound w 0).trans
  simp only [ElementaryRatio.divCharge,ElementarySearch.charge,ElementaryRatio.cmpCost,
    ElementaryRatio.wide,ElementaryRatio.divWidth]
  ring_nf
  omega

theorem rfUnit_bound (w : ℕ) : rfUnit w ≤ rfUnitCost*(w+1)^4 := by
  have hx : (w+1)^2≤(w+1)^4 := Nat.pow_le_pow_right (Nat.succ_pos w) (by decide)
  have ht (p : WordExpr RfArg) := (expr_bound p w).trans (Nat.mul_le_mul_left _ hx)
  have he := Nat.add_le_add (ht rfTop) (Nat.add_le_add (ht rfBottom) (rfQuotient_bound w))
  have eq (a b c t : ℕ) : a*t+(b*t+c*t)=(a+b+c)*t := by ring
  exact he.trans_eq (eq (exprCap rfTop) (exprCap rfBottom) 1000000 ((w+1)^4))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Site
section

/-! # Retaining all five matrices in the sweep data layout -/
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
open CBuildBase (Lane Scalar Power SiteInfo SlotState)
open CBuildLists (Context Half)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
open scoped Classical
variable {n m N w p q k a b t L i j r : ℕ}
variable {l e h f g u z : ℕ → ℕ}
variable {v : ℕ → Bool}

def positiveBandData (x : Fin m → Context L) :
    psBand m (positiveLanes L) (CTwoSystem.precision L) :=
  fun i => PositiveFixed.encoded (x i)

def positiveOracleBits (x : Context L) : Bits (positiveOracleWidth L) :=
  join (pmBits (PositiveFixed.encoded x).1) (pmFour (PositiveFixed.encoded x).2)

theorem positiveOracleBits_eq (x : Fin m → Context L) (i : Fin m) :
    positiveOracleBits (x i) = psData (positiveBandData x) i := rfl

theorem positiveOracleWidth_fast (hl : Fast l) :
    Fast (fun q => positiveOracleWidth (l q)) :=
  psDataWidth_fast (positiveLanes_fast hl) (poPrecision_fast hl)

theorem positiveOracleWidth_eq (L : ℕ) :
    positiveOracleWidth L = 5 * pmWidth (positiveLanes L) (CTwoSystem.precision L) := by
  unfold positiveOracleWidth psDataWidth;omega

namespace PositiveWeights
variable (B : PositiveWeights)

def oracle (L : ℕ) : BinaryMap (positiveContextWidth L) (positiveOracleWidth L) :=
  (B.matrix (.diagonal none) L).pair
    ((B.matrix (.diagonal (some false)) L).pair
      ((B.matrix (.diagonal (some true)) L).pair
        ((B.matrix (.edge true) L).pair (B.matrix (.edge false) L))))

theorem oracle_run (x : Context L) :
    ComputesBits (B.oracle L) (positiveContextBits x) (positiveOracleBits x) :=
  (B.matrix_run (.diagonal none) x).pair
    ((B.matrix_run (.diagonal (some false)) x).pair
      ((B.matrix_run (.diagonal (some true)) x).pair
        ((B.matrix_run (.edge true) x).pair (B.matrix_run (.edge false) x))))

theorem oracle_print (hl : Small l) :
    BinaryPrinted (fun q => B.oracle (l q)) := by
  have he := hl.binary
  have hm := pmWidth_fast (positiveLanes_fast he) (poPrecision_fast he)
  have ht := poContextWidth_fast he
  exact (B.matrix_print (.diagonal none) hl).pair
    ((B.matrix_print (.diagonal (some false)) hl).pair
      ((B.matrix_print (.diagonal (some true)) hl).pair
        ((B.matrix_print (.edge true) hl).pair (B.matrix_print (.edge false) hl) ht hm)
        ht hm) ht hm) ht hm

def fee (L : ℕ) := 5*((B.cap L+2)*positiveLanes L*positiveLanes L)

theorem oracle_count (L : ℕ) : (B.oracle L).count = B.fee L := by
  let m := (B.cap L+2)*positiveLanes L*positiveLanes L
  change m+(m+(m+(m+m)))=5*m
  omega

theorem fee_fast (hl : Small l) : Fast (fun q => B.fee (l q)) := by
  have hu := positiveLanes_fast hl.binary
  exact nprod (fast_const 5) (nprod (nprod (nplus (B.cap_fast hl) (fast_const 2)) hu) hu)

open ElementarySize (IsPolynomial const index)

theorem fee_poly : IsPolynomial B.fee := by
  have hu : IsPolynomial positiveLanes :=
    (const 3).add (((const 2).mul (((index.add (const 1)).mul (const 3)).add (const 1))).mul
      (((const 100).mul index).add (const 1)))
  exact (const 5).mul (((B.cap_poly.add (const 2)).mul hu).mul hu)

end PositiveWeights

end FourierSchur.SmallUniform

end
end

-- Main Dag Complex Print
section

/-! Address machines and exact resource polynomials for the complex arithmetic blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6700
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.SmallUniform
open Model EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt)
open BitCircuit (code width)
open NandCompiler (join)
open ElementaryFixed (W C quant mul cmul ofNatWord)
open ElementarySize (IsPolynomial const index)
open LinearOccupationOracle (precision depth evaluator)
open LinearOccupationDAG (Aux Input)
open scoped Classical
namespace MainDag
variable {n m p k l i b κ : ℕ} {N M P K L B J : ℕ → ℕ}

theorem subC_print (hp : Small P) : WordPrinted (fun q => subC (P q)) := by
  have hx := WordPrinted.fst (span_fast hp) (span_fast hp) (fun _ => span_pos _)
  have hy := WordPrinted.snd (span_fast hp) (span_fast hp) (fun _ => span_pos _)
  have l := realMap_print hp
  have r := imagMap_print hp
  exact ((subMap_print hp).comp ((l.comp hx).pair (l.comp hy))).pair
    ((subMap_print hp).comp ((r.comp hx).pair (r.comp hy)))

theorem timesC_print (hp : Small P) : WordPrinted (fun q => timesC (P q)) := by
  have hx := WordPrinted.fst (span_fast hp) (span_fast hp) (fun _ => span_pos _)
  have hy := WordPrinted.snd (span_fast hp) (span_fast hp) (fun _ => span_pos _)
  have l := realMap_print hp
  have r := imagMap_print hp
  have d := wordMul_word hp
  have ac := d.comp ((l.comp hx).pair (l.comp hy))
  have bd := d.comp ((r.comp hx).pair (r.comp hy))
  have ad := d.comp ((l.comp hx).pair (r.comp hy))
  have bc := d.comp ((r.comp hx).pair (l.comp hy))
  exact ((subMap_print hp).comp (ac.pair bd)).pair ((addMap_print hp).comp (ad.pair bc))

theorem starC_print (hp : Small P) : WordPrinted (fun q => starC (P q)) :=
  (realMap_print hp).pair ((subMap_print hp).comp
    ((zero_print (span_fast hp) hp).pair (imagMap_print hp)))

theorem span_cost : IsPolynomial span := width_cost.add width_cost

theorem subC_cost : IsPolynomial (fun p => (subC p).count) :=
  ((const 0).add subMap_cost).add ((const 0).add subMap_cost)

theorem timesC_cost : IsPolynomial (fun p => (timesC p).count) := by
  have hv := (const 0).add wordMul_cost
  exact ((hv.add hv).add subMap_cost).add ((hv.add hv).add addMap_cost)

theorem starC_cost : IsPolynomial (fun p => (starC p).count) :=
  (const 0).add ((const 2).add subMap_cost)

theorem substitute {f g : ℕ → ℕ} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (fun n => f (g n)) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p.comp q,fun n => by rw [Polynomial.eval_comp,hq,hp]⟩

end MainDag

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Fixed Rows
section

/-! # Rows of the triangular coefficient array -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open BitCircuit (code width Encoding)
variable {n m N w a b j k t u z : ℕ} {f g h l e : ℕ → ℕ}
variable {v : ℕ → Bool} {A B X Y : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {F : ∀ q, BinaryMap (f q) (g q)} {G : ∀ q, BinaryMap (g q) (h q)}
variable {H : ∀ q, BinaryMap (f q) (h q)}
variable {P : BinaryMap n m} {Q : BinaryMap m k} {R : BinaryMap n k}
variable {x : Bits n} {y : Bits m} {z' : Bits k}

open CBuildFixed (p Word evalInput rawInput powerWord monomial expansion summand invWord raw)
open CFourNumeric (degree)
open CFourCoeff (Deg)
open CFourSlots (Code)
open ElementaryFixed (quant mul ofNatWord)
open ElementarySize (IsPolynomial const)
open CBuildLists (Context)
open SchurCode (pack)
variable {L : ℕ} {L' K' A' : ℕ → ℕ} {c' b' : ℕ → Bool}
variable {s' : ∀ q, Code (L' q)} {a' : ∀ q, Deg (L' q)}

namespace PositiveFixed

def rowCell (L k a : ℕ) : BinaryMap (evalWidth L) (widthOf L) :=
  if k < CFourNumeric.degree L then summandMap L k (min a (CFourNumeric.degree L))
  else constant (evalWidth L) L 0

def rowCellFee (L : ℕ) := 2+summandFee L

theorem rowCell_bound (L k a : ℕ) : (rowCell L k a).count ≤ rowCellFee L := by
  unfold rowCell
  split
  · exact (summandMap_bound ‹_› _).trans (Nat.le_add_left ..)
  · exact Nat.le_add_right ..

theorem rowCell_print (hL : Small L') (hk : Small K') (ha : Fast A') :
    WordPrinted (fun q => rowCell (L' q) (K' q) (A' q)) :=
  ⟨evalWidth_fast hL,(width_small hL).binary,
    BinaryPrinted.choose (hk.lt (degree_small hL))
      (summandMap_print hL hk (min_small ha (degree_small hL))).printed
      (zero_print (evalWidth_fast hL) hL).printed⟩

def rowMap (L k : ℕ) : BinaryMap (evalWidth L) (widthOf L) :=
  sumMap (evalWidth_pos L) (rowCell L k) (rowCellFee L) (k+2) (rowCell_bound L k)

theorem rowMap_run (x : evalInput L) (hk : k < CFourNumeric.degree L) :
    ComputesBits (rowMap L k) (evalBits x)
      (code (∑ a ∈ Finset.range (k+2), summand L x k a)) := by
  apply sumMap_run (u:=fun a => summand L x k a)
  intro a ha
  rw [rowCell,if_pos hk,min_eq_left (show a ≤ CFourNumeric.degree L by omega)]
  exact summandMap_run _ _ _

theorem rowMap_print (hL : Small L') (hk : Small K') :
    WordPrinted (fun q => rowMap (L' q) (K' q)) := by
  apply sumMap_print (D:=fun q => rowCell (L' q) (K' q)) hL (evalWidth_fast hL)
    (fun _ => evalWidth_pos _) (nplus (fast_const 2) (summandFee_fast hL))
    (nplus hk.binary (fast_const 2))
  exact rowCell_print (hL.comp TMPair.unpair.fst) (hk.comp TMPair.unpair.fst) TMPair.unpair.snd

def rowFee (L : ℕ) := sumCost L (rowCellFee L) (CFourNumeric.degree L+2)

theorem rowMap_bound (L k : ℕ) :
    (rowMap L (min k (CFourNumeric.degree L))).count ≤ rowFee L :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (min_le_right ..) 2)) 2

theorem rowFee_cost : IsPolynomial rowFee :=
  sumCost_poly ((const 2).add summandFee_cost) (degree_cost.add (const 2))

theorem rowFee_fast (hL : Small L') : Fast (fun q => rowFee (L' q)) :=
  (rowMap_print hL (degree_small hL)).printed.count

def rowsMap (L : ℕ) : BinaryMap (evalWidth L) (widthOf L) :=
  sumMap (evalWidth_pos L) (fun k => rowMap L (min k (CFourNumeric.degree L)))
    (rowFee L) (CFourNumeric.degree L) (rowMap_bound L)

theorem rowsMap_run (x : evalInput L) :
    ComputesBits (rowsMap L) (evalBits x)
      (code (∑ k ∈ Finset.range (CFourNumeric.degree L),
        ∑ a ∈ Finset.range (k+2), summand L x k a)) := by
  apply sumMap_run (u:=fun k => ∑ a ∈ Finset.range (k+2), summand L x k a)
  intro k hk
  rw [min_eq_left hk.le]
  exact rowMap_run x hk

theorem rowsMap_print (hL : Small L') : WordPrinted (fun q => rowsMap (L' q)) := by
  apply sumMap_print (D:=fun q k => rowMap (L' q) (min k (CFourNumeric.degree (L' q))))
    hL (evalWidth_fast hL) (fun _ => evalWidth_pos _) (rowFee_fast hL) (degree_small hL).binary
  exact rowMap_print (hL.comp TMPair.unpair.fst)
    (min_small TMPair.unpair.snd ((degree_small hL).comp TMPair.unpair.fst))

theorem rowsMap_cost : IsPolynomial (fun L => (rowsMap L).count) :=
  sumCost_poly rowFee_cost degree_cost

end PositiveFixed

end FourierSchur.SmallUniform

end
end

-- Main Horner Grid
section

/-! # Uniform row-major tables of word maps -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform MainShear
open NandCompiler (ket join)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open ShearGatesWords ShearGatesHorner ShearGatesTaylor ShearGatesNumbers
open scoped Classical
variable {n w p q b d κ m k t : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}

abbrev size (n w : ℕ) := span n w + span n w
def block (x : Block n w) : Bits (size n w) := join (table x.1) (table x.2)

theorem sp (hn : 0<n) (hw : 0<w) : 0<span n w := Nat.mul_pos hn (Nat.mul_pos hn hw)
theorem sz (hn : 0<n) (hw : 0<w) : 0<size n w := Nat.add_pos_left (sp hn hw) _
theorem sf (hf : Fast f) (hg : Fast g) : Fast (fun a => span (f a) (g a)) :=
  nprod hf (nprod hf hg)
theorem zf (hf : Fast f) (hg : Fast g) : Fast (fun a => size (f a) (g a)) :=
  nplus (sf hf hg) (sf hf hg)

def cell (hw : 0<w) (i j : Fin n) : BinaryMap (span n w) w :=
  (BinaryMap.entry hw j).comp (BinaryMap.entry (Nat.mul_pos (Nat.zero_lt_of_lt i.isLt) hw) i)

theorem cell_run (hw : 0<w) (i j : Fin n) (x : Words n w) :
    ComputesBits (cell hw i j) (table x) (code (x i j)) :=
  (ComputesBits.entry hw j (fun k => code (x i k))).comp
    (ComputesBits.entry (Nat.mul_pos (Nat.zero_lt_of_lt i.isLt) hw) i
      (fun k => SchurCode.pack (fun a => code (x k a))))

theorem cell_print (hf : Fast f) (hg : Fast g) (hw : ∀ a, 0<g a)
    {i j : ∀ a, Fin (f a)} (hi : Fast (fun a => (i a).val)) (hj : Fast (fun a => (j a).val)) :
    WordPrinted (fun a => cell (hw a) (i a) (j a)) :=
  (WordPrinted.entry hf hg hw hj).comp
    (WordPrinted.entry hf (nprod hf hg) (fun a => Nat.mul_pos (Nat.zero_lt_of_lt (i a).isLt) (hw a)) hi)

def tab (hn : 0<n) (D : Fin n → BinaryMap m w) (k : ℕ) (hk : ∀ i, (D i).count ≤ k) :=
  BinaryMap.tab (fun i => D ⟨i%n,Nat.mod_lt i hn⟩) k (fun _ => hk _) hn

theorem tab_run {D : Fin n → BinaryMap m w} (hn : 0<n) (hk : ∀ i, (D i).count ≤ k)
    {x : Bits m} {Z : Fin n → Bits w} (hp : ∀ i, ComputesBits (D i) x (Z i)) :
    ComputesBits (tab hn D k hk) x (SchurCode.pack Z) := by
  apply ComputesBits.tab
  intro i
  rw [show (⟨i.val%n,_⟩:Fin n) = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]
  exact hp i

theorem tab_print {D : ∀ a, Fin (f a) → BinaryMap (h a) (g a)}
    (hf : Fast f) (hg : Fast g) (hh : Fast h) (hl : Fast l) (hn : ∀ a, 0<f a)
    (hk : ∀ a i, (D a i).count ≤ l a)
    (hp : ∀ {a : ℕ → ℕ} {i : ∀ x, Fin (f (a x))}, Fast a →
      Fast (fun x => (i x).val) → WordPrinted (fun x => D (a x) (i x))) :
    WordPrinted (fun a => tab (hn a) (D a) (l a) (hk a)) := by
  refine ⟨hh,nprod hf hg,BinaryPrinted.tab hh hg hl hf _ hn ?_⟩
  exact (hp TMPair.unpair.fst (TMDiv.nat_mod.comp
    (TMPair.unpair.snd.pair (hf.comp TMPair.unpair.fst)))).printed

def grid (hn : 0<n) (D : Fin n → Fin n → BinaryMap m w) (k : ℕ)
    (hk : ∀ i j, (D i j).count ≤ k) : BinaryMap m (span n w) :=
  tab hn (fun i => tab hn (D i) k (hk i)) (k*n) (fun _ => le_rfl)

theorem grid_run {D : Fin n → Fin n → BinaryMap m w} (hn : 0<n)
    (hk : ∀ i j, (D i j).count ≤ k) {x : Bits m} {Y : Words n w}
    (hp : ∀ i j, ComputesBits (D i j) x (code (Y i j))) :
    ComputesBits (grid hn D k hk) x (table Y) :=
  tab_run hn _ (fun i => tab_run hn (hk i) (hp i))

theorem grid_print {D : ∀ a, Fin (f a) → Fin (f a) → BinaryMap (h a) (g a)}
    (hf : Fast f) (hg : Fast g) (hh : Fast h) (hl : Fast l) (hn : ∀ a, 0<f a)
    (hk : ∀ a i j, (D a i j).count ≤ l a)
    (hp : ∀ {a : ℕ → ℕ} {i j : ∀ x, Fin (f (a x))}, Fast a →
      Fast (fun x => (i x).val) → Fast (fun x => (j x).val) → WordPrinted (fun x => D (a x) (i x) (j x))) :
    WordPrinted (fun a => grid (hn a) (D a) (l a) (hk a)) := by
  apply tab_print hf (nprod hf hg) hh (nprod hl hf)
  intro a i ha hi
  apply tab_print (hf.comp ha) (hg.comp ha) (hh.comp ha) (hl.comp ha)
  intro b j hb hj
  exact hp (ha.comp hb) (hi.comp hb) hj

end FourierSchur.MainHorner

end
end

-- Main Shear Linear
section

/-! # Uniform linear forms on a packed array of arbitrary size -/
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

abbrev Bank (m w : ℕ) := Fin m → BitVec w
def frame (X : Bank m w) : Bits (m*w) := pack (fun i => code (X i))
def clip (hm : 0<m) (i : ℕ) : Fin m := ⟨i%m,Nat.mod_lt _ hm⟩

@[simp] theorem clip_val (hm : 0<m) (i : Fin m) : clip hm i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem dispatch {n : ℕ} {x : ℕ → Fin n} {α : Type} [Data α]
    (hx : Fast (fun q => (x q).val)) (D : Fin n → ℕ → α) (hd : ∀ i, Fast (D i)) :
    Fast (fun q => D (x q) q) := by
  cases n with
  | zero => exact Fin.elim0 (x 0)
  | succ n => exact OriginalAlphabet.WalkPrinter.dispatch hx D hd

theorem clip_fast (hf : Fast f) (he : Fast e) (hm : ∀ q, 0<f q) :
    Fast (fun q => (clip (hm q) (e q)).val) := TMDiv.nat_mod.comp (he.pair hf)

def residue (w : ℕ) (x : ℤ) := (BitVec.ofInt w x).toNat

theorem residue_fast (hg : Small g) (ha : Fast a) :
    Fast (fun q => residue (g q) (a q)) := by
  have h := EffectiveLibraryBinary.magnitude.comp
    (TMDiv.int_mod.comp (ha.pair (EffectiveLibraryBinary.nat_cast.comp (A2TMSqrt.power hg))))
  have he : (fun q => residue (g q) (a q)) =
      (fun q => (a q % (↑(2^(g q):ℕ):ℤ)).natAbs) := by
    funext q
    rw [residue,BitVec.toNat_ofInt]
    have h₀ := Int.emod_nonneg (a q) (show (↑(2^(g q):ℕ):ℤ) ≠ 0 by positivity)
    omega
  rw [he]
  exact h

noncomputable def combine (hm : 0<m) (hw : 0<w) (a : I → ℤ) (s : I → ℕ) :
    List I → BinaryMap (m*w) w
  | [] => positiveConst _ hw 0
  | i::l =>
    let prod := (atom .times hw).comp
      ((positiveConst _ hw (residue w (a i))).pair (BinaryMap.entry hw (clip hm (s i))))
    (atom .plus hw).comp (prod.pair (combine hm hw a s l))

theorem combine_run (hm : 0<m) (hw : 0<w) (a : I → ℤ) (s : I → ℕ)
    (X : Bank m w) (l : List I) :
    ComputesBits (combine hm hw a s l) (frame X)
      (code ((l.map fun i => (a i : BitVec w) * X (clip hm (s i))).sum)) := by
  induction l with
  | nil => exact positiveConst_run _ hw 0
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons]
    have ha : ComputesBits (positiveConst (m*w) hw (residue w (a i))) (frame X)
        (code (a i : BitVec w)) := by
      have hh := positiveConst_run (frame X) hw (residue w (a i))
      rw [residue,BitVec.ofNat_toNat,BitVec.setWidth_eq] at hh
      exact hh
    have h := (atom_run .times hw _ _).comp
      (ha.pair (ComputesBits.entry hw (clip hm (s i)) (fun j => code (X j))))
    exact (atom_run .plus hw _ _).comp (h.pair ih)

def lin [Fintype I] (hm : 0<m) (hw : 0<w) (a : I → ℤ) (s : I → ℕ) :=
  combine hm hw a s Finset.univ.toList

theorem lin_run [Fintype I] (hm : 0<m) (hw : 0<w) (a : I → ℤ) (s : I → ℕ)
    (X : Bank m w) :
    ComputesBits (lin hm hw a s) (frame X)
      (code (ModularProduct.linear a (fun i => X (clip hm (s i))))) := by
  have h := combine_run hm hw a s X Finset.univ.toList
  rw [← List.sum_toFinset _ Finset.univ.nodup_toList,Finset.toList_toFinset] at h
  exact h

theorem combine_print {A : ℕ → I → ℤ} {S : ℕ → I → ℕ}
    (hf : Fast f) (hg : Small g) (hm : ∀ q, 0<f q) (hw : ∀ q, 0<g q)
    (ha : ∀ i, Fast (fun q => A q i)) (hs : ∀ i, Fast (fun q => S q i)) (l : List I) :
    BinaryPrinted (fun q => combine (hm q) (hw q) (A q) (S q) l) := by
  have hn := nprod hf hg.binary
  induction l with
  | nil => exact positiveConst_print hn hw (fast_const 0)
  | cons i l ih =>
    have hu := (positiveConst_print hn hw (residue_fast hg (ha i))).pair
      (BinaryPrinted.entry (i:=fun q => clip (hm q) (S q i)) hw hg.binary
        (clip_fast hf (hs i) hm)) hn hg.binary
    have hww := nplus hg.binary hg.binary
    have ht := (atom_print .times hg.binary hw).comp hu hn hww
    exact (atom_print .plus hg.binary hw).comp (ht.pair ih hn hg.binary) hn hww

def linearFee (d w : ℕ) := 2 + d*(2+52*(w+1)^2)

theorem combine_bound (hm : 0<m) (hw : 0<w) (a : I → ℤ) (s : I → ℕ)
    (l : List I) :
    (combine hm hw a s l).count ≤ linearFee l.length w := by
  induction l with
  | nil => simp only [linearFee,List.length_nil,Nat.zero_mul,Nat.add_zero]; exact le_rfl
  | cons i l ih =>
    change (2+0+(atom .times hw).count+(combine hm hw a s l).count)+(atom .plus hw).count ≤ _
    rw [List.length_cons]
    unfold linearFee at *
    rw [Nat.succ_mul]
    have hu := atom_bound .times hw
    have ht := atom_bound .plus hw
    omega

theorem lin_bound [Fintype I] (hm : 0<m) (hw : 0<w) (a : I → ℤ) (s : I → ℕ) :
    (lin hm hw a s).count ≤ linearFee (Fintype.card I) w := by
  simpa only [lin,Finset.length_toList,Finset.card_univ] using
    combine_bound hm hw a s (Finset.univ.toList)

theorem linearFee_fast (d : ℕ) (hg : Fast g) :
    Fast (fun q => linearFee d (g q)) :=
  nplus (fast_const 2) (nprod (fast_const d) (nplus (fast_const 2)
    (nprod (fast_const 52) (npow (nplus hg (fast_const 1)) 2))))

end FourierSchur.MainShear

end
end
