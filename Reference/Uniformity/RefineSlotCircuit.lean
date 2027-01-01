import Reference.CircuitAssembly.StablePrint
import Reference.Uniformity.RefinementMap
import Reference.Uniformity.PositiveScanIter
import Reference.RowOperations.RowHalvingPaidAssembly
import Reference.Uniformity.PositiveForwardSite
import Reference.MatrixMultiplication.Restore

-- Small Uniform Chronology Refine Slot Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform-width reversible relocation of the next refinement index -/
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

theorem rfSwap_pos (hn : 0<n) (d w : ℕ) : 0 < rfSwapSpan n d w := by sorry

def rfSwapWidth (n d w : ℕ) := rfSwapSpan n d w + rfSwapSpan n d w + 3

theorem rfSwap_room (n d w : ℕ) :
    rfSwapSpan n d w + rfSwapSpan n d w + 2 < rfSwapWidth n d w := by sorry

theorem rfSwap_fit (n d w : ℕ) : rfPrefixSpan n d + (n*w+bits n) ≤ rfSwapWidth n d w := by sorry

def rfSwapWord (n d w k : ℕ) (hk : k<n) : Circuit (rfSwapWidth n d w) :=
  let h := rfSwap_pos (Nat.zero_lt_of_lt hk) d w
  wireBridge (tapRule (rfSwap_safe n d w k hk)) (tapRule (rfSwap_safe n d w k hk))
    h h (rfSwap_room n d w)

theorem rfSwapWord_run (hk : k<n) (x : Bits (rfPrefixSpan n d)) (y : Bits (n*w)) :
    run (rfSwapWord n d w k hk) (basisPad (rfSwapWidth n d w) (join x y)) =
    basisPad (rfSwapWidth n d w) (join (rfMasked n d k x) (join y (rfSelected n d k x))) := by sorry

theorem rfSwapWord_dagger (hk : k<n) (x : Bits (rfPrefixSpan n d)) (y : Bits (n*w)) :
    run (dagger (rfSwapWord n d w k hk))
      (basisPad (rfSwapWidth n d w) (join (rfMasked n d k x) (join y (rfSelected n d k x)))) =
    basisPad (rfSwapWidth n d w) (join x y) := by sorry

theorem rfSwapWord_fee (n d w k : ℕ) (hk : k<n) :
    (rfSwapWord n d w k hk).length ≤ 24*2+rfSwapSpan n d w+2*rfSwapSpan n d w := by sorry

theorem rfSwapWord_bound (n d w k : ℕ) (hk : k<n) :
    rfSwapWidth n d w + (rfSwapWord n d w k hk).length ≤ 64*n*(bits d+bits n+w+1) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Terminal Keys
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Matching row-major cell coordinates against the completed index history -/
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

theorem rtBound (i : Fin n) : i.val < 2^SmallValid.bits n := by sorry

def rtPoint (x : Fin n × Fin n) : Word (rawStride n) :=
  ⟨field (SmallValid.bits n) x.2.val x.1.val,field_bound (rtBound _) (rtBound _)⟩

theorem rtPoint_numbered (x : Fin n × Fin n) : Numbered x (rtPoint x).val := by sorry

theorem rtPoint_inj : Function.Injective (rtPoint (n:=n)) := by sorry

def rtIndex (i : Fin n) : Word (bits n) :=
  ⟨i.val,i.isLt.trans_le ((Nat.le_succ n).trans (Nat.le_pow_clog (by decide) (n+1)))⟩

theorem rtIndex_inj : Function.Injective (rtIndex (n:=n)) := by sorry

variable {μ : Shape n} {T : SYT μ} {J : Tableau n d}

def rtTab (T : SYT μ) : Queries (rawStride n) n := fun i => rtPoint (RefineCode.tab T i)

def rtRank (T : SYT μ) : Queries (bits n) n :=
  fun i => rtIndex ((rowMajor μ).symm (T.val.symm i))

def rtCells (μ : Shape n) : Queries (rawStride n) n :=
  fun i => rtPoint (rowMajor μ i).val

theorem rtCells_inj : Function.Injective (rtCells μ) := by sorry

theorem rtHits (T : SYT μ) (i : Fin n) :
    ∃ j, rtIndex j = rtRank T i ∧ rtCells μ j = rtTab T i := by sorry

theorem rtIndex_read (h : FixedPair v z) :
    WordBank v (fixedWord z) (rtIndex (n:=n)) := by sorry

theorem rtCells_read (h : AtBits v 0 (decodeData J)) :
    WordBank v (cellPorts n d) (rtCells J.1) := by sorry

theorem rtTab_read (h : AtBits v c (decodeTab T)) :
    WordBank v (wordAt c (rawStride n)) (rtTab T) := by sorry

theorem rtTab_write (h : WordBank v X (rtTab T)) :
    Reads v (interleave (rawStride n) X) (decodeTab T) := by sorry

theorem rtRank_num (T : SYT μ) (i : Fin n) :
    (BitVec.ofNat (bits n) (rfHistory n T i.val)).toNat = (rtRank T i).val := by sorry

theorem rtRank_read (h : AtBits v c (rfWord n (bits n) (rfHistory n T))) :
    WordBank v (wordAt c (bits n)) (rtRank T) := by sorry

theorem rtRank_write (h : WordBank v X (rtRank T)) :
    Reads v (interleave (bits n) X) (rfWord n (bits n) (rfHistory n T)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Map Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Computing the actual phase bit from each complete sampler word -/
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

theorem rfWord_store (h : AtBits v z (rfWord n w V)) (hr : r<n) :
    Stores v (wordAt z w r) (BitVec.ofNat w (V r)) := by sorry

theorem rfCoin_store {l : ℕ} (hz : FixedPair v z) (hw : 0<w)
    (hx : AtBits v l (fun _ : Fin 1 => coin)) :
    Stores v (rfBus z 1 l) (BitVec.ofNat w (if coin then 1 else 0)) := by sorry

theorem rfMap_run (hw : 0<rfWidth a b p) (hv : StripColumn n a V) :
    ComputesBits (rfMap n a p b hw) (sampleBits (rfWord n (rfWidth a b p) V) j₁ i₁ s₁ coin)
      (fun _ => rfBit V n b p i₁.val j₁.val s₁.val coin) := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Bundle Words
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Printed sliced-word arithmetic and Fin registers -/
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

def mbOp (op : WordOp) (hw : 0<w) : BinaryMap (w+w) w where
  count := 2+wordOpFee op w
  rows := concatAt 2 firstPair (wordOpRows op (w+w+2) (w+w) w id (fun i => w+i))
  out := wordOpPort op (w+w+2) (w+w) w
  pos := hw
  safe := concat_safe (firstPair_safe _) (wordOp_safe op hw le_rfl
    (fun _ hi => hi.trans_le ((Nat.le_add_right w w).trans (Nat.le_add_right ..)))
    ((seq_at w w).weaken (Nat.le_add_right ..)))
  ready := by rw [←Nat.add_assoc]; exact wordOp_before op w le_rfl

theorem mbOp_run (op : WordOp) (hw : 0<w) (i j : BitVec w) :
    ComputesBits (mbOp op hw) (join (code i) (code j)) (code (wordOpEval op i j)) := by sorry

theorem mbOp_print (op : WordOp) (hf : Fast f) (hw : ∀ q, 0<f q) :
    BinaryPrinted (fun q => mbOp op (hw q)) := by sorry

def mbTap (n : ℕ) (hw : 0<w) (p : ℕ) : BinaryMap n w :=
  ⟨2,firstPair,positiveShift n n id p,hw,firstPair_safe n,
    positiveShift_safe (by omega) (fun _ hi => hi.trans_le (Nat.le_add_right ..)) _ _⟩

theorem mbTap_run (x : BitVec n) (hw : 0<w) (p : ℕ) :
    ComputesBits (mbTap n hw p) (code x) (code (BitVec.ofNat w (x.toNat / 2^p))) := by sorry

theorem mbTap_print (hf : Fast f) (hw : ∀ q, 0<g q) (hp : Fast h) :
    BinaryPrinted (fun q => mbTap (f q) (hw q) (h q)) := by sorry

theorem mbFin_code (x : Fin a) :
    code x = code (BitVec.ofNat (bits a) x.val) := by sorry

theorem mbLoad (x : Fin a) (hw : 0<w) :
    ComputesBits (mbTap (bits a) hw 0) (code x) (code (BitVec.ofNat w x.val)) := by sorry

theorem mbCrop (x : Fin a) (hw : x.val<2^w) (ha : 0<bits a) :
    ComputesBits (mbTap w ha 0) (code (BitVec.ofNat w x.val)) (code x) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Connect
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniformity for fixed-length joins without an auxiliary-width hypothesis -/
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

open NandCompiler (zeros)
open SchurCode (pack)

open SchurSlice (W)
open Control GridFlagAux ShuffleLift
variable {n d m N w b a j k t u z q p : ℕ} {f g h l e : ℕ → ℕ}
variable {n' d' q' a' N' : ℕ → ℕ}

open PositiveConnect

/-- The middle oracle and the back end supply their own widths. The common width
is assembled from their headers in time charged to the full output listing. -/
theorem psJoiner_print {F : ∀ i, Circuit (W (n' i)+a' i)} {C : ∀ i, Circuit (N' i)}
    (hn : Fast n') (hd : Fast d') (hq : Fast q')
    (hn' : ∀ i, 2≤n' i) (hd' : ∀ i, 2≤d' i)
    (hF : Uniform parameters (fun i => W (n' i)+a' i) F)
    (hC : Uniform parameters N' C) :
    Uniform parameters (fun i => joinerWidth (n' i) (d' i) (q' i) (a' i) (N' i))
      (fun i => joiner (n' i) (d' i) (q' i) (F i) (C i)) := by sorry

theorem psJoiner_reverse_print {F : ∀ i, Circuit (W (n' i)+a' i)} {C : ∀ i, Circuit (N' i)}
    (hn : Fast n') (hd : Fast d') (hq : Fast q')
    (hn' : ∀ i, 2≤n' i) (hd' : ∀ i, 2≤d' i)
    (hF : Uniform parameters (fun i => W (n' i)+a' i) F)
    (hC : Uniform parameters N' C) :
    Uniform parameters (fun i => joinerWidth (n' i) (d' i) (q' i) (a' i) (N' i))
      (fun i => dagger (joiner (n' i) (d' i) (q' i) (F i) (C i))) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Coin Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Amplification and complete column error for the coherent positive coin -/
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

theorem pcWalk (x : BitVec w) (p : ℕ) :
    let N := pcRoom w p
    PointWalk (run (pcWave w p)) (SmallReflection.phase (vacancy (w+1) N) true)
      (SmallReflection.phase (vacancy w N) false)
      (basisPad N (code x)) (pcTarget N x) 1 (2*((2:ℝ)^p)⁻¹) := by sorry

theorem pcTarget_grow (h : w+1 ≤ N) (x : BitVec w) (k : ℕ) :
    pcTarget (N+k) x = clean N k (pcTarget N x) := by sorry

theorem pcScale_run (x : BitVec w) (p : ℕ) :
    ‖run (pcScale w p) (basisPad (pcWidth w p) (code x)) -
      pcTarget (pcWidth w p) x‖ ≤ 8 * (2 * ((2:ℝ)^p)⁻¹) := by sorry

theorem positiveCoin_error (x : BitVec w) (p : ℕ) :
    ‖run (positiveCoin w p) (basisPad (positiveCoinWidth w p) (code x)) -
      pcTarget (positiveCoinWidth w p) x‖ ≤ ((2:ℝ)^p)⁻¹ := by sorry

theorem positiveCoin_run (x : BitVec w) (p : ℕ) :
    let u := min (1:ℝ) (x.toNat/(2:ℝ)^(w-1))
    ‖run (positiveCoin w p) (basisPad (positiveCoinWidth w p) (code x)) -
      ∑ f : Bool, (Real.sqrt (if f then u else 1-u):ℂ) •
        basisPad (positiveCoinWidth w p) (join (code x) (fun _ : Fin 1 => f))‖ ≤
      ((2:ℝ)^p)⁻¹ := by sorry

theorem positiveCoin_dagger (x : BitVec w) (p : ℕ) :
    ‖run (dagger (positiveCoin w p)) (pcTarget (positiveCoinWidth w p) x) -
      basisPad (positiveCoinWidth w p) (code x)‖ ≤ ((2:ℝ)^p)⁻¹ := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Dag Eval
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform evaluator for the sampled occupation wave. The same padded row count works for every label width up to κ+1. -/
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
open MainDag
variable {n m p k l i b κ : ℕ} {N M P K L B J : ℕ → ℕ}

def mgEvalFee (κ : ℕ) := fee (precision κ) (depth κ) (κ+1)

def mgEval (κ b : ℕ) : BinaryMap (width (Input (2*κ) b (precision κ))) (width (C (precision κ))) :=
  (MainDag.program (2*κ) b (precision κ) (depth κ)).pad
    (fee (precision κ) (depth κ) (max b (κ+1)))
    ((program_count _ _ _ _).trans_le (fee_mono _ _ (le_max_left ..)))

theorem mgEval_run (κ b : ℕ) (x : Input (2*κ) b (precision κ)) :
    ComputesBits (mgEval κ b) (code x) (code (evaluator κ b x)) := by sorry

theorem mgEval_print_fast (hκ : Small K) (hb : Fast B) :
    BinaryPrinted (fun q => mgEval (K q) (B q)) := by sorry

theorem mgEval_print (hκ : Small K) (hb : Small B) :
    BinaryPrinted (fun q => mgEval (K q) (B q)) := by sorry

theorem mgEval_count (κ b : ℕ) (hb : b ≤ κ+1) : (mgEval κ b).count = mgEvalFee κ := by sorry

theorem mgEvalFee_fast (hk : Small K) : Fast (fun q => mgEvalFee (K q)) := by sorry

theorem mgEvalFee_cost : IsPolynomial mgEvalFee := by sorry

theorem mgEval_bound : ∃ P, IsPolynomial P ∧ ∀ κ b, b ≤ κ+1 → (mgEval κ b).count ≤ P κ := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Shear End Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit address arithmetic for the shear on the four packed matrix planes -/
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

/-- An offset within one real matrix becomes a bit of an interleaved complex coordinate. -/
def scalarAddress (q j : ℕ) := j%q + (q+q)*(j/q)

theorem scalarAddress_eq (i : Coordinate n) (j : Fin q) :
    scalarAddress q (words n q ⟨i,j⟩).val =
      j.val + (q+q)*(i.1.val+n*i.2.val) := by sorry

def blockAddress (n q j : ℕ) :=
  if j < span n q then scalarAddress q j else q + scalarAddress q (j - span n q)

theorem blockAddress_eq (i : Coordinate n) (j : Fin (q+q)) :
    blockAddress n q (blocks n q ⟨i,j⟩).val =
      j.val + (q+q)*(i.1.val+n*i.2.val) := by sorry

def planeAddress (n q j : ℕ) :=
  if j < controlWidth n q then blockAddress n q j
  else (q+q)*(n*n) + blockAddress n q (j - controlWidth n q)

theorem planeAddress_eq (i : FiniteShears.Signals (Fin n)) (j : Fin (q+q)) :
    planeAddress n q (planes n q ⟨i,j⟩).val =
      j.val + (q+q)*((order n).symm i).val := by sorry

theorem route_address (j : Fin (planeSize n q)) :
    ((route n q).symm j).val = planeAddress n q j.val := by sorry

end FourierSchur.MainShearEnd

end
end

-- Main Shear End Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Packed-array action on an arbitrary entangled input and finite reference -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.MainShearEnd

open Model Finset Matrix Control
open ShearGatesWords (Block)
open ShearGatesNumbers
open ShearGatesDecode (lift sandwich)
open ShearEndAction ShearEndUnitary
open ShearEndCircuit (output transfer)
open ShearEndJoint (State operator weights normalized restore conditional_norm weight_norm weight_ne)
open ShearEndEncoder (threshold)
open ShearGatesBudget (work)
open ShearGatesHorner (control)
open ShearGatesAccuracy (control_error)
open MainShear (Family)
open scoped Classical ShearGatesPhysical Matrix.Norms.L2Operator

variable {R : Type} [Fintype R] {n p l κ t a : ℕ} {A c L τ : ℝ}

omit [Fintype R] in
theorem assemble {v : State R n p l} {μ : R → Block n p → ℂ}
    {x : R → Block n p → Coeff n}
    (h : ∀ r z, μ r z • collect l (x r z) = v r z) :
    registered κ t a (cutoff n l) μ x = encode κ t a v := by sorry

theorem assembled_output (v : State R n p l) (U : Block n p → Mat n) :
    registered κ t a (cutoff n l) (weights v) (output l U (normalized v)) =
      encode κ t a (operator U v) := by sorry

theorem encode_norm (hn : 1 ≤ n) (hl : l ≤ n^2) (v : State R n p l) :
    ‖encode κ t a v‖ = ‖v‖ := by sorry

def sweep (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ)
    (J : Circuit (SumWidth n κ t)) : Circuit (widthAll n p κ t+extra F hn hp hk d) :=
  sandwich (prepareGate n p κ t _ J) (gate F hn hp hk d t)

theorem sweep_length (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ)
    (J : Circuit (SumWidth n κ t)) :
    (sweep F hn hp hk d J).length =
      2*J.length+(MainHorner.program F hn hp hk d).length := by sorry

theorem promised (hn : 0<n) (d κ : ℕ) (h : Block n p) (V : Mat n)
    (hv : ShearGates.Hamiltonian d h V) :
    V ∈ unitaryGroup (Fin n) ℂ ∧
    ‖control κ d (work p κ d) h - V‖ ≤ Grid.spacing (2^(2*κ)) ^ 2 := by sorry

theorem sweep_run (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ)
    (hl : l ≤ n^2) (hL : 1 ≤ L) (ha : (n:ℝ) ≤ Real.exp (c*L))
    (hκ : threshold A c * L ≤ (κ:ℝ))
    (J : Circuit (SumWidth n κ t))
    (hJ : Tested (κ:=κ) (t:=t) (cutoff n l) (Real.exp (-A*L)/5) J)
    (U : Block n p → Mat n) (v : State R n p l) (hv : ‖v‖ = 1)
    (hU : ∀ r h, v r h ≠ 0 → ShearGates.Hamiltonian d h (U h)) :
    ‖lift (sweep F hn hp hk d J) (encode κ t (extra F hn hp hk d) v) -
      encode κ t (extra F hn hp hk d) (operator U v)‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.MainShearEnd

end
end

-- Main Shear Route TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform forward and adjoint routing with the Hamiltonian control, labels and tableau -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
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
variable {v R d n w p m k t i j L A Z N M a κ b s r : ℕ} {τ : ℝ}
variable {f g h l e u z : ℕ → ℕ}
open OriginalAlphabet.WalkPrinter (power_fast)
variable {I : Type} {F : ℕ → ℕ} {V : ℕ → Bool}
open MainShearEnd (modes widthAll)
open LinearOccupationParallel (Labels)
open LinearOccupationSort (bits)
open BitCircuit (width)
open ShearGatesWords (Block)
open ShearEndAction (cutoff)
open TensorPad (T)
open TensorCall (Header header)
open scoped ShearGatesPhysical
variable {A' B' C' D' E' : ℕ → ℕ}
open DigitalPulse.Edge.Binary (result matrix)
open ShearEndJoint (State operator)
open SchurControl (carry)
open TensorShear (embed)
open SchurFront (VariableInput)
open TensorCall (controlled state Sample)
variable [NeZero L]

theorem extra_fast (ha : Fast f) (hk : Fast h) (ht : Fast z) :
    Fast (fun q => extra (f q) (h q) (z q)) := by sorry

theorem visible_fast (hL : Fast l) (ha : Fast f) (hp : Fast g) :
    Fast (fun q => visible (l q) (f q) (g q)) := by sorry

theorem innerSpan_fast (hL : Fast l) (ha : Fast f) (hp : Fast g) (hk : Fast h)
    (ht : Fast z) (hb : Fast u) :
    Fast (fun q => innerSpan (l q) (f q) (g q) (h q) (z q) (u q)) := by sorry

theorem layoutSpan_fast (hL : Fast l) (ha : Fast f) (hp : Fast g) (hk : Fast h)
    (ht : Fast z) (hb : Fast u) :
    Fast (fun q => layoutSpan (l q) (f q) (g q) (h q) (z q) (u q)) := by sorry

theorem layout_print (hL : Fast l) (ha : Fast f) (hp : Fast g) (hk : Fast h)
    (ht : Fast z) (hb : Fast u) (ha₂ : ∀ q, 2≤f q) :
    Uniform parameters (fun q => layoutSpan (l q) (f q) (g q) (h q) (z q) (u q))
      (fun q => layout (ha₂ q) (l q) (g q) (h q) (z q) (u q)) := by sorry

theorem layout_inverse_print (hL : Fast l) (ha : Fast f) (hp : Fast g) (hk : Fast h)
    (ht : Fast z) (hb : Fast u) (ha₂ : ∀ q, 2≤f q) :
    Uniform parameters (fun q => layoutSpan (l q) (f q) (g q) (h q) (z q) (u q))
      (fun q => dagger (layout (ha₂ q) (l q) (g q) (h q) (z q) (u q))) := by sorry

end FourierSchur.MainShear

end
end

-- Main Shear Output
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Physical multiplier and output slice for exact normalization -/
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

theorem work_pos (d k : ℕ) (hp : 0<p) : 0<work d k p := by sorry

theorem work_small (d : ℕ) (hl : Small l) (he : Small e) :
    Small (fun q => work d (l q) (e q)) := by sorry

def restore (D : Divisor d) (k : ℕ) (hp : 0<p) : BinaryMap (work d k p) p :=
  let hw := work_pos d k hp
  let x := positiveConst (work d k p) hw (unit D.base (work d k p)^k)
  let y := (atom .times hw).comp (x.pair (positiveId hw))
  (BinaryMap.slice hp (D.s*k) (room D k p)).comp y

theorem restore_run (D : Divisor d) (k : ℕ) (hp : 0<p) (z : ℤ) :
    ComputesBits (restore D k hp)
      (code (BitVec.ofInt (work d k p) ((d:ℤ)^k * z))) (code (BitVec.ofInt p z)) := by sorry

theorem restore_print (D : Divisor d) (hl : Small l) (he : Small e) (hp : ∀ q, 0<e q) :
    BinaryPrinted (fun q => restore D (l q) (hp q)) := by sorry

def outCell (D : Divisor d) (k N : ℕ) (hp : 0<p) (hM : 0<M) (i j : ℕ) :
    BinaryMap (M*work d k p) p :=
  (restore D k hp).comp (BinaryMap.entry (work_pos d k hp) (clip hM (addr N 0 i j)))

theorem outCell_print (D : Divisor d) (hl : Small l) (he : Small e) (hp : ∀ q, 0<e q)
    (hf : Fast f) (hg : Fast g) (hM : ∀ q, 0<g q) (hi : Fast h) (hj : Fast u) :
    BinaryPrinted (fun q => outCell D (l q) (f q) (hp q) (hM q) (h q) (u q)) := by sorry

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Scan Advance
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Preparing a complete half-record and resetting at flagged boundaries -/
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

def advanceBits (z : SiteInfo L) (b : Bool) (q : SlotState L) := join (positiveBool b) (inputBits z q)

def fullRecord (L : ℕ) :=
  ((current L).pair (state L true)).pair (routeAll L)

def resetRecord (L : ℕ) :=
  ((current L).pair (state L false)).pair (positiveZeros (frame L) (route_pos L))

theorem zeroPack {Z : Fin n → Bits w} (hz : ∀ i j, Z i j=false) :
    ∀ i, pack Z i=false := by sorry

theorem zeroJoin {x : Bits n} {y : Bits w} (hx : ∀ i, x i=false) (hy : ∀ i, y i=false) :
    ∀ i, join x y i=false := by sorry

theorem zeroSite (L : ℕ) :
    ∀ i, positiveSiteBits (L:=L) (0,fun _ => 0) i=false := by sorry

theorem zeroHalf (L : ℕ) :
    ∀ i, positiveHalfBits (positiveZero L) i=false := by sorry

theorem fullRecord_run (z : SiteInfo L) (q : SlotState L) :
    ComputesBits (fullRecord L) (inputBits z q) (positiveHalfBits (positiveAdvance z true q)) := by sorry

theorem resetRecord_run (z : SiteInfo L) (q : SlotState L) :
    ComputesBits (resetRecord L) (inputBits z q) (positiveHalfBits (positiveAdvance z false q)) := by sorry

def advance (L : ℕ) :=
  let U := BinaryMap.snd 1 (frame_pos L)
  positiveChoose (BinaryMap.fst (Nat.succ_pos 0) (frame L))
    ((fullRecord L).comp U) ((resetRecord L).comp U)

theorem advance_run (z : SiteInfo L) (b : Bool) (q : SlotState L) :
    ComputesBits (advance L) (advanceBits z b q) (positiveHalfBits (positiveAdvance z b q)) := by sorry

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Forward Right
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Single-pass sharing of all right-hand Schur complement corrections -/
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

open NandCompiler (zeros)
open CTwoBase (pos)
def psBackwardReverse (m i : ℕ) := m-(i+1)
def psBackFee (m r w : ℕ) := pmCFee r w*(m-1)
def psBackAt (m r w i : ℕ) := psDeckWidth m r w+2+pmCFee r w*i
def psHistory (m r w i : ℕ) :=
  if i=0 then (fun _ _ _ : ℕ => psDeckWidth m r w) else pmCBank (psBackAt m r w (i-1)) r w

def psBackRows (m r w : ℕ) :=
  tile (pmCFee r w) (fun i =>
    pmCombine (psBackAt m r w i) (psDeckWidth m r w) r w
      (psPort r w (psBackwardReverse m i) 0) (psHistory m r w i)
      (psPort r w (psBackwardReverse m (i+1)) 4) (psPort r w (psBackwardReverse m i) 3))

theorem psBackwardReverse_lt (hi : i<m) : psBackwardReverse m i < m := by sorry

theorem psHistory_next (m r w i : ℕ) :
    psHistory m r w (i+1) = pmCBank (psBackAt m r w i) r w := by sorry

theorem psHistory_before (m r w i : ℕ) :
    PMReady (psBackAt m r w i) r (2*w+4) (psHistory m r w i) := by sorry

theorem psBackRows_safe (m r w : ℕ) :
    Live (psDeckWidth m r w+2) (psBackFee m r w) (psBackRows m r w) := by sorry

theorem psBackRows_run (hr : 0<r) (hv : AtBits v 0 (psDeck Q))
    (hz : FixedPair v (psDeckWidth m r w))
    (hh : Runs (psDeckWidth m r w+2) (psBackFee m r w) (psBackRows m r w) v)
    (i : ℕ) (hi : i<m) :
    PMRead v (psHistory m r w i)
      (CTwoBase.run (CTwoRound.kernel (Fin r) w) Q (zeros m) true i) := by sorry

theorem psRight_run (hr : 0<r) (hv : AtBits v 0 (psDeck Q))
    (hz : FixedPair v (psDeckWidth m r w))
    (hh : Runs (psDeckWidth m r w+2) (psBackFee m r w) (psBackRows m r w) v)
    (i : Fin m) :
    PMRead v (psHistory m r w (psBackwardReverse m i.val)) (psRight Q i) := by sorry

end FourierSchur.SmallUniform

end
end
