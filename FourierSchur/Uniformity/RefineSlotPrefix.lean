import FourierSchur.Uniformity.PositiveMatchNorm
import FourierSchur.Uniformity.RefineSlotCircuit
import FourierSchur.MatrixMultiplication.Cost
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.CircuitAssembly.CountRates

-- Small Uniform Chronology Refine Slot Prefix
section

/-! # Exact action of the slot addresses on a padded refinement prefix -/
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

def rfSlotBit (n d : ℕ) (l : Fin n) (i : Fin (bits n)) : Fin (rfPrefixSpan n d) :=
  right (compactCellsSize n d) (n*bits n) (finProdFinEquiv (l,i))

theorem rfSlotBit_val (n d : ℕ) (l : Fin n) (i : Fin (bits n)) :
    (rfSlotBit n d l i).val = rfSlotBase n d l.val+i.val := by
  change compactCellsSize n d + (i.val + bits n*l.val) = _
  unfold rfSlotBase
  rw [Nat.mul_comm (bits n)]
  omega

theorem rfSlotBit_mem (n d : ℕ) (l j : Fin n) (i : Fin (bits n)) :
    (rfSlotBase n d l.val ≤ (rfSlotBit n d j i).val ∧
      (rfSlotBit n d j i).val < rfSlotBase n d l.val+bits n) ↔ j=l := by
  rw [rfSlotBit_val]
  constructor
  · intro h
    rcases lt_trichotomy j.val l.val with hj|hj|hj
    · have he := Nat.mul_le_mul_right (bits n) (show j.val+1 ≤ l.val from hj)
      rw [Nat.succ_mul] at he
      unfold rfSlotBase at h
      omega
    · exact Fin.ext hj
    · have he := Nat.mul_le_mul_right (bits n) (show l.val+1 ≤ j.val from hj)
      rw [Nat.succ_mul] at he
      unfold rfSlotBase at h
      omega
  · rintro rfl
    omega

theorem rfPrefixBits_bit (J : Tableau n d) (k : ℕ) (T : SYT J.1)
    (l : Fin n) (i : Fin (bits n)) :
    rfPrefixBits J k T (rfSlotBit n d l i) =
      code (BitVec.ofNat (bits n) (rfHistory k T l.val)) i := by
  rw [rfPrefixBits,rfSlotBit,join_right]
  exact SchurCode.pack_bit
    (fun j : Fin n => code (BitVec.ofNat (bits n) (rfHistory k T j.val))) l i

theorem rfHistory_prior (l : Fin n) {μ : Shape n} (T : SYT μ) :
    rfHistory l.val T l.val = 0 := by simp [rfHistory]

theorem rfHistory_next (l : Fin n) {μ : Shape n} (T : SYT μ) :
    rfHistory (l.val+1) T l.val = rfIndex (T.val.symm l) := by
  simp [rfHistory,l.isLt]

theorem rfHistory_other (l j : Fin n) (h : j≠l) {μ : Shape n} (T : SYT μ) :
    rfHistory (l.val+1) T j.val = rfHistory l.val T j.val := by
  have hj : j.val < l.val+1 ↔ j.val < l.val := by omega
  simp [rfHistory,j.isLt,hj]

theorem rfSelected_read (J : Tableau n d) (l : Fin n) (k : ℕ) (T : SYT J.1) :
    rfSelected n d l.val (rfPrefixBits J k T) =
      code (BitVec.ofNat (bits n) (rfHistory k T l.val)) := by
  funext i
  rw [rfSelected_bit l.isLt,← rfPrefixBits_bit]
  apply congrArg (rfPrefixBits J k T)
  exact Fin.ext (rfSlotBit_val n d l i).symm

theorem rfSelected_prefix (J : Tableau n d) (l : Fin n) (T : SYT J.1) :
    rfSelected n d l.val (rfPrefixBits J l.val T) = zeros (bits n) := by
  rw [rfSelected_read,rfHistory_prior]
  funext i
  change (0:ℕ).testBit i.val = false
  simp

theorem rfSelected_next (J : Tableau n d) (l : Fin n) (T : SYT J.1) :
    rfSelected n d l.val (rfPrefixBits J (l.val+1) T) =
      code (BitVec.ofNat (bits n) (rfIndex (T.val.symm l))) := by
  rw [rfSelected_read,rfHistory_next]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Terminal Gate
section

/-! # Physical reversible conversion of a completed refinement to the decoder register -/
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

def rfTerminalWidth (n d : ℕ) :=
  rtFirst n d + rtLast n d + rtCost n (bits n) (rawStride n) + rtCost n (rawStride n) (bits n) + 3

def rfTerminal (n d : ℕ) : Circuit (rfTerminalWidth n d) :=
  codec (rtForward n d) (rtInverse n d)

theorem rfTerminal_fit (n d : ℕ) :
    rfPrefixSpan n d ≤ rfTerminalWidth n d ∧
    compactCellsSize n d + pathSpan n ≤ rfTerminalWidth n d := by
  unfold rfTerminalWidth rtFirst rtLast rtLen rfPrefixSpan pathSpan
  omega

theorem rfTerminal_run (J : Tableau n d) (T : SYT J.1) :
    run (rfTerminal n d) (basisPad (rfTerminalWidth n d) (rfPrefixBits J n T)) =
      basisPad (rfTerminalWidth n d) (join (decodeData J) (decodeTab T)) := by
  have h₁ : rfPrefixSpan n d + 1 ≤ rfTerminalWidth n d :=
    (Nat.le_add_right ..).trans (bridgeSpan (rtForward n d) (rtInverse n d))
  have h₂ : compactCellsSize n d + pathSpan n + 1 ≤ rfTerminalWidth n d :=
    (Nat.le_add_left ..).trans (bridgeSpan (rtForward n d) (rtInverse n d))
  rw [← basisPad_trailing (rfPrefixBits J n T) 1,← basisPad_trailing (join (decodeData J) (decodeTab T)) 1,
    basisPad_eq h₁,basisPad_eq h₂]
  exact codec_run (rtForward_run J T) (rtInverse_run J T)

theorem rfTerminal_reverse (J : Tableau n d) (T : SYT J.1) :
    run (dagger (rfTerminal n d))
      (basisPad (rfTerminalWidth n d) (join (decodeData J) (decodeTab T))) =
    basisPad (rfTerminalWidth n d) (rfPrefixBits J n T) :=
  undo_action (rfTerminal_run J T)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Phase
section

/-! # Guarded precision and exact kickback on legal and illegal rows -/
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

def rfPrecision (a p : ℕ) := rfWidth a (rfGuard a p) p
def rfControl (n a p : ℕ) := n*rfPrecision a p
def rfKey (n a p : ℕ) (V : ℕ → ℕ) : Bits (rfControl n a p) :=
  rfWord n (rfPrecision a p) V
theorem rfPrecision_pos (a p : ℕ) : 0<rfPrecision a p :=
  lt_trans (by decide : 0<3) (rfWidth_large _ _ _).1

def rfTest (n a p : ℕ) : BinaryMap (sampleWidth (rfControl n a p) a p) 2 :=
  rfMap n a p (rfGuard a p) (rfPrecision_pos a p)

theorem rfGuard_fast (ha : Fast a') (hp : Fast p') :
    Fast (fun q => rfGuard (a' q) (p' q)) :=
  nplus (nplus (nprod (fast_const 2) hp) (nprod (fast_const 2) ha)) (fast_const 2)
theorem rfPrecision_fast (ha : Fast a') (hp : Fast p') :
    Fast (fun q => rfPrecision (a' q) (p' q)) :=
  rfWidth_fast ha (rfGuard_fast ha hp) hp
theorem rfControl_fast (hn : Fast n') (ha : Fast a') (hp : Fast p') :
    Fast (fun q => rfControl (n' q) (a' q) (p' q)) :=
  nprod hn (rfPrecision_fast ha hp)
theorem rfTest_print (hn : Fast n') (ha : Fast a') (hp : Fast p') :
    BinaryPrinted (fun q => rfTest (n' q) (a' q) (p' q)) :=
  rfMap_print hn (rfPrecision_fast ha hp) ha hp (rfGuard_fast ha hp) (fun _ => rfPrecision_pos _ _)

def rfPhase (x : Bits (sampleWidth (rfControl n a p) a p)) : Bool :=
  let F := rfTest n a p
  sampleTape x F.rows F.count (F.out 0)
theorem rfPhase_result (x : Bits (sampleWidth (rfControl n a p) a p)) :
    ComputesBits (rfTest n a p) x (fun _ => rfPhase x) := by
  intro v hx hr j
  let F := rfTest n a p
  exact sampleTape_eq x F.safe hx hr _ (F.ready 0 (by decide))

theorem rfPhase_exact (hv : StripColumn n a V) :
    rfPhase (sampleBits (rfKey n a p V) j₁ i₁ s₁ coin) =
      rfBit V n (rfGuard a p) p i₁.val j₁.val s₁.val coin := by
  obtain ⟨hx,hr⟩ := sampleTape_run (sampleBits (rfKey n a p V) j₁ i₁ s₁ coin) (rfTest n a p).safe
  exact rfMap_run (s₁:=s₁) (j₁:=j₁) (i₁:=i₁) (coin:=coin) (b:=rfGuard a p)
    (rfPrecision_pos _ _) hv _ hx hr 0

theorem rfPhase_run (x : Bits (sampleWidth (rfControl n a p) a p))
    (h : kickRoom (rfTest n a p) ≤ N) :
    run (widen h (kick (rfTest n a p))) (basisPad N x) =
      (boolPhase (rfPhase x):ℂ) • basisPad N x := by
  let F := rfTest n a p
  have hs : sampleWidth (rfControl n a p) a p ≤ kickRoom F := Nat.le_add_right _ _
  have hr : run (kick F) (ReachPad hs (ket x)) =
      ReachPad hs ((boolPhase (rfPhase x):ℂ) • ket x) := by
    rw [map_smul,ReachPad_add,NandCompiler.clean_ket]
    exact kick_run (rfPhase_result x)
  rw [basisPad_eq (hs.trans h),← map_smul]
  exact widen_action h hs hs _ _ hr
end FourierSchur.SmallUniform

end
end

-- Main Bundle Join
section

/-! # Pairing two ordinary binary digits and generating the division multiplier -/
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

def mbJoin (ha : 2≤a) : BinaryMap (bits a + bits (a+1)) (bits ((a+1)*a)) :=
  let hw := mbWidth_pos a
  let d := bits a + bits (a+1)
  let fst := (mbTap (bits a) hw 0).comp (BinaryMap.fst (mbLetter_pos ha) (bits (a+1)))
  let snd := (mbTap (bits (a+1)) hw 0).comp (BinaryMap.snd (bits a) (mbTag_pos ha))
  let row := (mbOp .times hw).comp ((positiveConst d hw a).pair snd)
  (mbTap (mbWidth a) (mbSymbol_pos ha) 0).comp ((mbOp .plus hw).comp (fst.pair row))

theorem mbJoin_run (ha : 2≤a) (i : Fin (a+1)) (j : Fin a) :
    ComputesBits (mbJoin ha) (join (code j) (code i)) (code (finProdFinEquiv (i,j))) := by
  have hw := mbWidth_pos a
  have hx := (mbLoad j hw).comp (ComputesBits.fst (mbLetter_pos ha) (code j) (code i))
  have hy := (mbLoad i hw).comp (ComputesBits.snd (mbTag_pos ha) (code j) (code i))
  have ht := (mbOp_run .times hw (BitVec.ofNat _ a) (BitVec.ofNat _ i.val)).comp
    ((positiveConst_run (join (code j) (code i)) hw a).pair hy)
  rw [wordOpEval,←BitVec.ofNat_mul] at ht
  have hb := (mbOp_run .plus hw (BitVec.ofNat _ j.val) (BitVec.ofNat _ (a*i.val))).comp
    (hx.pair ht)
  let z := finProdFinEquiv (i,j)
  rw [wordOpEval,←BitVec.ofNat_add,←show z.val = j.val + a*i.val from finProdFinEquiv_apply_val _] at hb
  exact (mbCrop z (mbWide z) (mbSymbol_pos ha)).comp hb

theorem mbShift_fast (hg : Fast g) : Fast (fun i => mbShift (g i)) :=
  nprod (bits_small.binary.comp hg) (fast_const 3)

theorem mbRadix_fast (hg : Fast g) : Fast (fun i => mbRadix (g i)) := by
  simp only [mbRadix,mbShift,pow_mul]
  exact (fast_power 3).comp (next_power_fast.comp (nplus hg (fast_const 1)))

theorem mbWidth_fast (hg : Fast g) : Fast (fun i => mbWidth (g i)) :=
  nplus (nplus (mbShift_fast hg) (mbShift_fast hg)) (fast_const 1)

theorem mbScale_fast (hg : Fast g) : Fast (fun i => mbScale (g i)) :=
  nplus (TMDiv.nat_div.comp ((mbRadix_fast hg).pair hg)) (fast_const 1)

theorem mbHigh_print (hg : Fast g) : BinaryPrinted (fun i => mbHigh (g i)) := by
  have hw := mbWidth_fast hg
  have hd := index_fast.comp (mbPair_fast hg)
  have h₁ (i) := mbWidth_pos (g i)
  have hm := mbOp_print .times hw h₁
  have hu := (mbTap_print hd h₁ (fast_const 0)).pair
    (positiveConst_print hd h₁ (mbScale_fast hg)) hd hw
  exact (mbTap_print hw h₁ (mbShift_fast hg)).comp (hm.comp hu hd (nplus hw hw)) hd hw

end FourierSchur.SmallUniform

end
end

-- Main Shear End Budget
section

/-! # A polynomial bound covering every active bit, scratch bit and elementary gate -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.MainShearEnd

open Model ElementarySize
open MainShear (Family)
open MainHorner (room program program_cost programFee)
open ShearGatesBudget (parameter)
open LinearOccupationSort (bits)

variable {n p d κ t : ℕ} {τ : ℝ} {P : ℕ → ℕ}

def toll (F : Family τ) (P : ℕ → ℕ) (z : ℕ) :=
  2*(z+2*P z)+⌈programFee F⌉₊*z^22

theorem toll_poly (F : Family τ) (hP : IsPolynomial P) : IsPolynomial (toll F P) :=
  ((const 2).mul (ElementarySize.index.add ((const 2).mul hP))).add
    ((const ⌈programFee F⌉₊).mul (ElementarySize.index.pow 22))

theorem width_eq (n p κ : ℕ) :
    N (modes n) κ + controlWidth n p = regSize n p (2*κ) := by
  unfold N modes MainCount.planeWidth regSize controlWidth planeSize MainHorner.size MainShear.span
  ring

theorem sweep_eq (F : Family τ) (hn : 0<n) (hp : 0<p) (hk : 2≤κ)
    (d : ℕ) (J : Circuit (SumWidth n κ t)) :
    widthAll n p κ t + extra F hn hp hk d + (sweep F hn hp hk d J).length =
      B (modes n) + (t+2*J.length) + (room F hn hp hk d + (program F hn hp hk d).length) := by
  rw [sweep_length]
  conv_rhs =>
    arg 2
    arg 1
    rw [← total F hn hp hk d,← width_eq]
  unfold widthAll SumWidth
  ring

theorem charge (hP : IsPolynomial P) {j : ℕ} (hv : bits (modes n) ≤ κ+1)
    (hc : t+j ≤ modes n*P κ) :
    B (modes n)+(t+2*j) ≤ modes n*(parameter n p κ+2*P (parameter n p κ)) := by
  have hm : P κ ≤ P (parameter n p κ) := by
    obtain ⟨Q,hQ⟩ := hP
    rw [← hQ,← hQ]
    exact SmallCost.eval_mono Q (by unfold parameter; omega)
  rw [mul_add,mul_left_comm (modes n) 2]
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_left _ (hv.trans (by unfold parameter; omega))
  · have h := hc.trans (Nat.mul_le_mul_left (modes n) hm)
    omega

theorem sweep_cost (F : Family τ) (hτ : Rank.omega<τ) (hP : IsPolynomial P)
    (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (hd : d≤p) (hv : bits (modes n) ≤ κ+1)
    (J : Circuit (SumWidth n κ t)) (hc : t+J.length ≤ modes n*P κ) :
    ((widthAll n p κ t + extra F hn hp hk d + (sweep F hn hp hk d J).length:ℕ):ℝ) ≤
      (n:ℝ)^τ * (toll F P (parameter n p κ):ℝ) := by
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have h₂ : (n:ℝ)^2 ≤ (n:ℝ)^τ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num; linarith [Rank.two_le_omega])
  rw [sweep_eq,Nat.cast_add]
  apply (add_le_add (Nat.cast_le.mpr (charge (p:=p) hP hv hc))
    (program_cost F hτ hn hp hk hd)).trans
  unfold toll modes ShearEndBudget.bound
  push_cast
  calc
    _ ≤ 2*(n:ℝ)^τ * ((parameter n p κ:ℝ)+2*P (parameter n p κ)) +
        (⌈programFee F⌉₊:ℝ)*(n:ℝ)^τ*(parameter n p κ:ℝ)^22 := by
      have he := Nat.le_ceil (programFee F)
      gcongr
    _ = _ := by ring

end FourierSchur.MainShearEnd

end
end

-- Main Shear End Address TM
section

/-! # A binary Turing machine for all gate wire addresses -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainShearEnd

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_sub nat_lt)
open SmallEraseTM SmallUniform
open MainShear (span Family)

abbrev Bundle := ℕ × ℕ × ℕ × ℕ
abbrev Request := Bundle × ℕ

variable {f g j : Request → ℕ}

theorem scalar_fast (hg : Fast g) (hj : Fast j) :
    Fast (fun z => scalarAddress (g z) (j z)) :=
  nplus (TMDiv.nat_mod.comp (hj.pair hg))
    (nprod (nplus hg hg) (TMDiv.nat_div.comp (hj.pair hg)))

theorem block_fast (hf : Fast f) (hg : Fast g) (hj : Fast j) :
    Fast (fun z => blockAddress (f z) (g z) (j z)) := by
  have hs := nprod hf (nprod hf hg)
  exact A2TM.choose (nat_lt.comp (hj.pair hs)) (scalar_fast hg hj)
    (nplus hg (scalar_fast hg (nat_sub.comp (hj.pair hs))))

theorem plane_fast (hf : Fast f) (hg : Fast g) (hj : Fast j) :
    Fast (fun z => planeAddress (f z) (g z) (j z)) := by
  have hs := nprod hf (nprod hf hg)
  have hw := nplus hs hs
  exact A2TM.choose (nat_lt.comp (hj.pair hw)) (block_fast hf hg hj)
    (nplus (nprod (nplus hg hg) (nprod hf hf))
      (block_fast hf hg (nat_sub.comp (hj.pair hw))))

def position (s : Bundle) (j : ℕ) := address s.1 s.2.1 s.2.2.1 s.2.2.2 j

variable {u b : Request → ℕ}

theorem control_fast (hf : Fast f) (hu : Fast u) :
    Fast (fun z => controlWidth (f z) (u z)) := by
  have ht := nprod hf (nprod hf hu)
  exact nplus ht ht

theorem reg_fast (hf : Fast f) (hu : Fast u) (hg : Fast g) (hb : Fast b) (hj : Fast j) :
    Fast (fun z => regAddress (f z) (u z) (g z) (b z) (j z)) := by
  have hc := control_fast hf hu
  exact A2TM.choose (nat_lt.comp (hj.pair hc)) (nplus hb hj)
    (plane_fast hf hg (nat_sub.comp (hj.pair hc)))

theorem address_fast (hf : Fast f) (hu : Fast u) (hg : Fast g) (hb : Fast b) (hj : Fast j) :
    Fast (fun z => address (f z) (u z) (g z) (b z) (j z)) := by
  have hc := control_fast hf hu
  have hw := control_fast hf hg
  have hr : Fast (fun z => regSize (f z) (u z) (g z)) := nplus hc (nplus hw hw)
  exact A2TM.choose (nat_lt.comp (hj.pair hr)) (reg_fast hf hu hg hb hj)
    (nplus (nplus hb hc) (nat_sub.comp (hj.pair hr)))

theorem position_fast : Fast (fun z : Request => position z.1 z.2) := by
  have hz := fast_id (α:=Request)
  exact address_fast hz.fst.fst hz.fst.snd.fst hz.fst.snd.snd.fst hz.fst.snd.snd.snd hz.snd

end FourierSchur.MainShearEnd

end
end

-- Main Shear Scheme
section

/-! # A single fixed rank decomposition multiplies all matrix sizes and word widths -/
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

structure Scheme where
  v : ℕ
  R : ℕ
  d : ℕ
  rad : 2 ≤ v
  capacity : v^2 ≤ R
  D : Divisor d
  a : Fin R → ZMat v
  b : Fin R → ZMat v
  c : Fin R → ZMat v
  exact_mul : Rank.ZIdentity d a b c

namespace Scheme
variable (S : Scheme)

theorem hv : 0<S.v := Nat.lt_of_lt_of_le (by decide) S.rad
theorem hR : 0<S.R := (pow_pos S.hv 2).trans_le S.capacity

abbrev depth (n : ℕ) := Nat.clog S.v n
abbrev size (n : ℕ) := S.v ^ S.depth n
abbrev volume (n : ℕ) := S.R ^ S.depth n
abbrev width (n p : ℕ) := work S.d (S.depth n) p

theorem big (n : ℕ) : (S.size n)^2 ≤ S.volume n := by
  rw [size,pow_right_comm]
  exact Nat.pow_le_pow_left S.capacity _

theorem fits (n : ℕ) : n^2 ≤ S.volume n :=
  (Nat.pow_le_pow_left (Nat.le_pow_clog S.rad n) 2).trans (S.big n)

def low (hn : 0<n) (hp : 0<p) : BinaryMap (span n p+span n p) (span n p) :=
  let k := S.depth n
  let hw := work_pos S.d k hp
  let raw := scaledMap S.hR S.hv S.a S.b S.c k hn hp hw
  (outlet S.D k (S.size n) hn hp (lanes S.hR k)).comp raw

theorem scaled (x : Inputs n p) (i j : Fin n) :
    scaledResult S.hR S.hv S.a S.b S.c (S.depth n) (S.width n p) x
      (clip (lanes S.hR (S.depth n)) (addr (S.size n) 0 i.val j.val)) =
      BitVec.ofInt (S.width n p) ((S.d:ℤ)^(S.depth n) *
        (ModularProduct.signed x.1 * ModularProduct.signed x.2) i j) := by

  let emb := Fin.castLE (Nat.le_pow_clog S.rad n)
  change view (lanes S.hR (S.depth n)) (S.size n) 0
    (scaledResult S.hR S.hv S.a S.b S.c (S.depth n) (S.width n p) x) (emb i) (emb j) = _
  rw [scaledResult,evaluation S.capacity S.hR S.hv,start_view _ (S.big n),start_view _ (S.big n)]
  exact ModularProduct.scaled_correct S.exact_mul S.rad (S.width n p) x i j

theorem run (hn : 0<n) (hp : 0<p) (x : Inputs n p) :
    ComputesBits (S.low hn hp) (join (table x.1) (table x.2)) (table (ShearGatesWords.lowProduct x)) := by
  rw [ShearGatesWords.lowProduct_signed]
  have ht := scaledMap_run S.hR S.hv S.a S.b S.c (S.depth n) hn hp (work_pos S.d (S.depth n) hp) x
  exact (outlet_run S.D (S.depth n) (S.size n) hn hp (lanes S.hR (S.depth n))
    _ _ (S.scaled x)).comp ht

theorem print (hf : Fast f) (hg : Small g) (hn : ∀ q, 0<f q) (hp : ∀ q, 0<g q) :
    BinaryPrinted (fun q => S.low (hn q) (hp q)) := by
  have hl := (log_small S.rad).comp hf
  have hw := work_small S.d hl hg
  have hi := power_fast (fast_const S.R) hl
  have hz := power_fast (fast_const S.v) hl
  have hk := fun q => lanes S.hR (S.depth (f q))
  have ha := scaledMap_print S.hR S.hv S.a S.b S.c hl hf hg.binary hw hn hp
    (fun q => work_pos S.d _ (hp q))
  have hb := outlet_print S.D hl hg hp hz hi hk hf hn
  have ht := span_fast hf hg.binary
  exact hb.comp ha (nplus ht ht) (nprod hi hw.binary)

end Scheme

end FourierSchur.MainShear

end
end

-- Small Uniform Chronology Positive Scan Cursor
section

/-! # One exact transition of a shared left or right pass -/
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

open CBuildScan (position)
abbrev widthIn (m L : ℕ) := m*positiveRawWidth L
def stateIn (L : ℕ) :=
  (BinaryMap.snd (positiveSiteWidth L) (state_pos L)).comp
    (BinaryMap.fst (frame_pos L) (positiveRouteWidth L))

theorem stateIn_run (x : Half L) :
    ComputesBits (stateIn L) (positiveHalfBits x) (positiveStateBits x.1.2) :=
  (ComputesBits.snd (state_pos L) (positiveSiteBits x.1.1) (positiveStateBits x.1.2)).comp
    (ComputesBits.fst _ _ _)

def cursor (hm : 0<m) (L : ℕ) (b : Bool) (i : ℕ) :=
  (BinaryMap.entry (raw_pos L) (CBuildScan.position b (positiveClamp hm i))).comp
    (BinaryMap.fst (Nat.mul_pos hm (raw_pos L)) (positiveHalfWidth L))

theorem cursor_run (hm : 0<m) (x : RawInput m L) (b : Bool) (y : Half L) (hi : i<m) :
    ComputesBits (cursor hm L b i) (join (positiveInputBits x) (positiveHalfBits y))
      (positiveRawBits (x (CBuildScan.position b ⟨i,hi⟩))) := by
  have he := positiveClamp_eq hm ⟨i,hi⟩
  change positiveClamp hm i = _ at he
  rw [cursor,he]
  exact (ComputesBits.entry (raw_pos L) _ (fun i => positiveRawBits (x i))).comp
    (ComputesBits.fst _ _ _)

def iteration (hm : 0<m) (L : ℕ) (b : Bool) (i : ℕ) :=
  let c := cursor hm L b i
  let s := (stateIn L).comp (BinaryMap.snd (widthIn m L) (half_pos L))
  (advance L).comp (((localFlag L b).comp c).pair (((localSite L b).comp c).pair s))

theorem iteration_run (hm : 0<m) (x : RawInput m L) (b : Bool) (hi : i<m) :
    ComputesBits (iteration hm L b i)
      (join (positiveInputBits x) (positiveHalfBits (positiveHistory x b i)))
      (positiveHalfBits (positiveHistory x b (i+1))) := by
  rw [positiveHistory,CBuildScan.feed,dif_pos hi]
  let j := CBuildScan.position b ⟨i,hi⟩
  have he := cursor_run hm x b (positiveHistory x b i) hi
  have hh := (stateIn_run (positiveHistory x b i)).comp
    (ComputesBits.snd (half_pos L) (positiveInputBits x) (positiveHalfBits (positiveHistory x b i)))
  exact (advance_run (CBuildPower.site L ((x j).1 b)) ((x j).2 b) _).comp
    (((localFlag_run (x j) b).comp he).pair (((localSite_run (x j) b).comp he).pair hh))

def rate (L : ℕ) (b : Bool) :=
  (0+(localFlag L b).count+(0+(localSite L b).count+0))+(advance L).count

theorem iteration_count (hm : 0<m) (L : ℕ) (b : Bool) (i : ℕ) :
    (iteration hm L b i).count = rate L b := by
  simp only [iteration,count_comp,count_pair]
  rfl

end PS

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Forward Back TM
section

/-! # Binary generation in reverse chronological order -/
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

theorem psBackwardReverse_fast (hl : Fast l) (hu : Fast u) :
    Fast (fun q => psBackwardReverse (l q) (u q)) :=
  nat_sub.comp (hl.pair (nplus hu (fast_const 1)))

theorem psBackFee_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    Fast (fun q => psBackFee (l q) (f q) (e q)) :=
  nprod (pmCFee_fast hf he) (nat_sub.comp (hl.pair (fast_const 1)))

theorem psBackAt_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hu : Fast u) :
    Fast (fun q => psBackAt (l q) (f q) (e q) (u q)) :=
  nplus (nplus (psDeckWidth_fast hl hf he) (fast_const 2)) (nprod (pmCFee_fast hf he) hu)

theorem psHistory_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hu : Fast u) :
    PMFast (fun q => psHistory (l q) (f q) (e q) (u q)) := by
  intro i hi j hj b hb
  simp only [psHistory,ite_apply]
  exact fast_if_eq (z:=0) hu (psDeckWidth_fast hl hf he)
    (pmCBank_fast (psBackAt_fast hl hf he (nat_sub.comp (hu.pair (fast_const 1)))) hf he hi hj hb)

theorem psBackRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    TableRows (fun q => psBackRows (l q) (f q) (e q)) := by
  intro i hi
  apply tile_fast (pmCFee_fast hf he) hi
  intro j k hj hk
  have ht := psBackwardReverse_fast hl hj
  have hn := psBackwardReverse_fast hl (nplus hj (fast_const 1))
  exact pmCombine_fast (psBackAt_fast hl hf he hj) (psDeckWidth_fast hl hf he) hf he
    (psPort_fast hf he ht 0) (psHistory_fast hl hf he hj) (psPort_fast hf he hn 4)
      (psPort_fast hf he ht 3) hk

theorem psNextLo_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hu : Fast u) :
    PMFast (fun q => psNextLo (l q) (f q) (e q) (u q)) := by
  intro i hi j hj b hb
  simp only [psNextLo,ite_apply]
  have ht := nplus hu (fast_const 1)
  exact A2TM.choose (p:=fun q => u q+1<l q) (nat_lt.comp (ht.pair hl))
    (psPort_fast hf he ht 3 hi hj hb) (psDeckWidth_fast hl hf he)

theorem psBackOut_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    BinaryBank (fun q => psBackOut (l q) (f q) (e q)) := by
  intro i hi j hj
  have hp := pmWidth_fast hf he
  exact joinAt_fast hp (pmWrite_fast hf he (psPort_fast hf he hi 0))
    (joinAt_fast hp (pmWrite_fast hf he (psHistory_fast hl hf he (psBackwardReverse_fast hl hi)))
      (joinAt_fast hp (pmWrite_fast hf he (psPort_fast hf he hi 1))
        (joinAt_fast hp (pmWrite_fast hf he (psPort_fast hf he hi 2))
          (joinAt_fast hp (pmWrite_fast hf he (psNextLo_fast hl hf he hi))
            (pmWrite_fast hf he (psPort_fast hf he hi 4)))))) hj

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Lookup Ports
section

/-! # Explicit letter, coordinate and history ports with masked tail -/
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

def stripDigits (n d : ℕ) :=
  highBank (rfPrefixSpan n d) (SmallValid.bits d) (symbolPorts n d)
def stripRows (n d : ℕ) :=
  highBank (rfPrefixSpan n d) (SmallValid.bits n) (cellPorts n d)
def stripCols (n d : ℕ) :=
  highBank (rfPrefixSpan n d) (SmallValid.bits n)
    (placeBank (SmallValid.bits n) (cellPorts n d))
def stripPrior (n d k i : ℕ) :=
  if i<k then zeroHigh (rfPrefixSpan n d) (bits n)
    (wordAt (compactCellsSize n d) (bits n) i)
  else fixedWord (rfPrefixSpan n d) n

theorem stripPorts_safe (n d k w : ℕ) :
    Available (rfPrefixSpan n d+2) n w (stripPrior n d k) ∧
    Available (rfPrefixSpan n d+2) n w (stripDigits n d) ∧
    Available (rfPrefixSpan n d+2) n w (stripRows n d) ∧
    Available (rfPrefixSpan n d+2) n w (stripCols n d) := by
  have hz : rfPrefixSpan n d < rfPrefixSpan n d+2 := by omega
  have hu : compactCellsSize n d ≤ rfPrefixSpan n d+2 :=
    (Nat.le_add_right _ (n*bits n)).trans hz.le
  have hh := lift_bank (cellPorts_available n d) hu
  refine ⟨?_,highBank_safe hz (lift_bank (symbolPorts_available n d) hu) _,
    highBank_safe hz (fun i hi => (split_safe (split_safe (hh i hi)).1).1) _,
    highBank_safe hz (fun i hi => (split_safe (split_safe (hh i hi)).1).2) _⟩
  intro i hi
  rw [stripPrior]
  split
  · exact zeroHigh_safe hz ((wordAt_before _ _ _ _ hi).weaken hz.le) _
  exact fixedWord_safe _ _ _

theorem stripExtend {x : ℕ} (hx : x<2^m) (hz : FixedPair v z) (he : Encodes v m X x) (w : ℕ) :
    Stores v (zeroHigh z m X) (BitVec.ofNat w x) := by
  intro i hi
  rw [BitVec.getLsbD_ofNat,decide_eq_true hi,Bool.true_and]
  exact zeroHigh_nat hx hz he w i hi

theorem stripData_read (h : AtBits v 0 (decodeData J)) (hz : FixedPair v (rfPrefixSpan n d))
    (w : ℕ) :
    stripStores v n w (stripDigits n d) (stripDigit J.2) ∧
    stripStores v n w (stripRows n d) (stripRow J.1) ∧
    stripStores v n w (stripCols n d) (stripCol J.1) := by
  have hx : AtBits v 0 (code (LabelConversion.cellInput J)) := h
  have he (i : Fin n) := read_parts (read_parts (packed_at hx i)).1
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [stripDigit,stripField,dif_pos hi]
    exact stripExtend (decodeCoord_fits _) hz (symbolPorts_read hx ⟨i,hi⟩) _
  · intro i hi
    rw [stripRow,stripField,dif_pos hi]
    have ha := (reads_word (fin_numbered (LabelConversion.raw J ⟨i,hi⟩).1.1)).mp (he ⟨i,hi⟩).1
    exact stripExtend (decodeCoord_fits _) hz ha _
  intro i hi
  rw [stripCol,stripField,dif_pos hi]
  have ha := (reads_word (fin_numbered (LabelConversion.raw J ⟨i,hi⟩).1.2)).mp (he ⟨i,hi⟩).2
  exact stripExtend (decodeCoord_fits _) hz ha _

theorem stripPrior_read (T : SYT μ) (k w : ℕ)
    (h : AtBits v (compactCellsSize n d) (rfWord n (bits n) (rfHistory t T)))
    (hz : FixedPair v (rfPrefixSpan n d)) :
    stripStores v n w (stripPrior n d k) (stripPast n k (rfHistory t T)) := by
  intro i hi
  rw [stripPrior,stripPast]
  split
  · have he : Stores v (wordAt (compactCellsSize n d) (bits n) i)
        (BitVec.ofNat (bits n) (rfHistory t T i)) :=
      stores_code.mpr (packed_at (P:=Packed.mk (fun r : Fin n =>
        BitVec.ofNat (bits n) (rfHistory t T r.val))) h ⟨i,hi⟩)
    have ha : rfHistory t T i ≤ n := by
      unfold rfHistory
      split
      · exact (rfIndex_lt _).le
      exact Nat.zero_le _
    apply stripExtend (ha.trans_lt (show n<2^bits n from Nat.le_pow_clog (by decide) (n+1))) hz
    intro r hr
    rw [he r hr,BitVec.getLsbD_ofNat,decide_eq_true hr,Bool.true_and]
  exact const_stores hz _ _

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Slot Mask
section

/-! # Resetting the slot erases exactly the last stored index -/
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

theorem rfMasked_read (J : Tableau n d) (l : Fin n) (k : ℕ) (T : SYT J.1)
    (hk : k=l.val ∨ k=l.val+1) :
    rfMasked n d l.val (rfPrefixBits J k T) = rfPrefixBits J l.val T := by
  funext i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin (compactCellsSize n d) ⊕ Fin (n*bits n) ≃
    Fin (compactCellsSize n d+n*bits n)).surjective i
  cases j with
  | inl j =>
    let i : Fin (rfPrefixSpan n d) := left (compactCellsSize n d) (n*bits n) j
    have hi : i.val < rfSlotBase n d l.val := j.isLt.trans_le (Nat.le_add_right _ _)
    change rfMasked n d l.val (rfPrefixBits J k T) i = rfPrefixBits J l.val T i
    unfold rfMasked
    rw [if_neg (fun h => hi.not_ge h.1)]
    unfold i rfPrefixBits
    rw [join_left,join_left]
  | inr j =>
    obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin (bits n) ≃ Fin (n*bits n)).surjective j
    change rfMasked _ _ _ _ (rfSlotBit n d a b) = rfPrefixBits _ _ _ (rfSlotBit n d a b)
    simp only [rfMasked,rfSlotBit_mem,rfPrefixBits_bit]
    by_cases h : a=l
    · subst a
      rw [if_pos rfl,rfHistory_prior]
      change false = (0:ℕ).testBit b.val
      simp
    rw [if_neg h]
    rcases hk with rfl|rfl
    · rfl
    · rw [rfHistory_other l a h]

theorem rfMasked_prefix (J : Tableau n d) (l : Fin n) (T : SYT J.1) :
    rfMasked n d l.val (rfPrefixBits J l.val T) = rfPrefixBits J l.val T :=
  rfMasked_read J l _ T (Or.inl rfl)

theorem rfMasked_next (J : Tableau n d) (l : Fin n) (T : SYT J.1) :
    rfMasked n d l.val (rfPrefixBits J (l.val+1) T) = rfPrefixBits J l.val T :=
  rfMasked_read J l _ T (Or.inr rfl)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refine Terminal Print
section

/-! # Definition 2.1 printers for both orientations of the terminal conversion -/
set_option autoImplicit false
set_option maxHeartbeats 120000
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

theorem rtLen_fast (hl : Fast l) (hf : Fast f) (hg : Fast g) :
    Fast (fun q => rtLen (l q) (f q) (g q)) :=
  nplus (nplus hl (nprod hf hg)) (fast_const 1)

theorem rtMap_print (hl : Fast l) (hf : Fast f) (hg : Fast g) (he : Fast e)
    (hs : BinaryBank (fun q : ℕ => S q.unpair.1))
    (hr : BinaryBank (fun q : ℕ => R q.unpair.1))
    (hh : ∀ q, ReadyRows (rtLen (l q) (f q) (g q)+2) (g q) (e q) (f q) (S q) (R q)) :
    BinaryPrinted (fun q => rtMap (hh q)) := by
  have hc := hl.comp TMPair.unpair.fst
  have hn := hf.comp TMPair.unpair.fst
  have ha := hg.comp TMPair.unpair.fst
  have hb := he.comp TMPair.unpair.fst
  have hz := rtLen_fast hc hn ha
  have hp := nplus hz (fast_const 2)
  refine ⟨nplus (fast_const 2) (ledgerExactSize_fast hf hf hg he),?_,?_⟩
  · intro i hi
    exact concat_fast (fast_const 2) firstPair_fast
      (ledgerExactRows_fast hp hn hn ha hb hs hr (wordAt_fast hc ha)) hi
  · intro i hi
    exact joinAt_fast (nplus hc (nprod hn hb))
      (joinAt_fast hc (fun {_} hj => hj)
        (interleave_fast hb (ledgerExactBank_fast hp hn hn ha hb)))
      (fixedWord_fast hz (fast_const 0)) hi

theorem rtFirst_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => rtFirst (f q) (g q)) :=
  rtLen_fast (compactCellsSize_fast hf hg) hf (bits_small.binary.comp hf)

theorem rtLast_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => rtLast (f q) (g q)) :=
  rtLen_fast (compactCellsSize_fast hf hg) hf (rawStride_fast.comp hf)

theorem rtForward_print (hf : Fast f) (hg : Fast g) :
    BinaryPrinted (fun q => rtForward (f q) (g q)) :=
  rtMap_print (S:=fun q => fixedWord (rtFirst (f q) (g q))) (R:=fun q => cellPorts (f q) (g q))
    (g:=fun q => bits (f q)) (compactCellsSize_fast hf hg) hf
    (bits_small.binary.comp hf) (rawStride_fast.comp hf)
    (fun {_} hi => fixedWord_fast ((rtFirst_fast hf hg).comp TMPair.unpair.fst) hi)
    (cellPorts_fast (hf.comp TMPair.unpair.fst) (hg.comp TMPair.unpair.fst))
    (fun q => rtForward_layout (f q) (g q))

theorem rtInverse_print (hf : Fast f) (hg : Fast g) :
    BinaryPrinted (fun q => rtInverse (f q) (g q)) :=
  rtMap_print (S:=fun q => cellPorts (f q) (g q)) (R:=fun q => fixedWord (rtLast (f q) (g q)))
    (e:=fun q => bits (f q)) (compactCellsSize_fast hf hg) hf
    (rawStride_fast.comp hf) (bits_small.binary.comp hf)
    (cellPorts_fast (hf.comp TMPair.unpair.fst) (hg.comp TMPair.unpair.fst))
    (fun {_} hi => fixedWord_fast ((rtLast_fast hf hg).comp TMPair.unpair.fst) hi)
    (fun q => rtInverse_layout (f q) (g q))

theorem rfTerminalWidth_fast (hf : Fast f) (hg : Fast g) :
    Fast (fun q => rfTerminalWidth (f q) (g q)) :=
  nplus (nplus (nplus (nplus (rtFirst_fast hf hg) (rtLast_fast hf hg))
    (nplus (fast_const 2) (ledgerExactSize_fast hf hf (bits_small.binary.comp hf) (rawStride_fast.comp hf))))
    (nplus (fast_const 2) (ledgerExactSize_fast hf hf (rawStride_fast.comp hf) (bits_small.binary.comp hf))))
    (fast_const 3)

theorem rfTerminal_print (hf : Fast f) (hg : Fast g) :
    Uniform parameters (fun q => rfTerminalWidth (f q) (g q)) (fun q => rfTerminal (f q) (g q)) :=
  codec_print (rtFirst_fast hf hg) (rtLast_fast hf hg)
    (rtForward_print hf hg) (rtInverse_print hf hg)

theorem rfTerminal_reverse_print (hf : Fast f) (hg : Fast g) :
    Uniform parameters (fun q => rfTerminalWidth (f q) (g q)) (fun q => dagger (rfTerminal (f q) (g q))) :=
  TMAdjoint.uniform_dagger (rfTerminal_print hf hg)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Sampler
section

/-! # Physical zero-work entries including every off-control sector -/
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
def rfWeight (v : Bits (rfControl n a p)) (j i : Fin (2^a))
    (t : Fin (2^p)) (coin : Bool) : ℂ :=
  boolPhase (rfPhase (sampleBits v j i t coin))

def rfSignedMirror (hu : kickRoom (rfTest n a p) ≤ N)
    (hm : mirrorBound (rfControl n a p) a p N) :=
  widen hu (kick (rfTest n a p)) ++ mirrorPair hm

theorem rfSignedMirror_run (hu : kickRoom (rfTest n a p) ≤ N)
    (hm : mirrorBound (rfControl n a p) a p N) :
    run (rfSignedMirror hu hm) (basisPad N (sampleBits v₀ j₁ i₁ s₁ coin)) =
      rfWeight v₀ j₁ i₁ s₁ coin • basisPad N (sampleBits v₀ i₁ j₁ s₁ coin) := by
  rw [rfSignedMirror,run_append]
  erw [rfPhase_run (sampleBits v₀ j₁ i₁ s₁ coin) hu,map_smul,rfWeight]
  congr 1
  rw [sampleBits_eq,sampleBits_eq]
  exact mirrorPair_run hm v₀ _ _ _

def rfSampled (hu : kickRoom (rfTest n a p) ≤ N)
    (hm : mirrorBound (rfControl n a p) a p N) :=
  let c := widen (draw_room hm) (draw (rfControl n a p) a p)
  c ++ rfSignedMirror hu hm ++ dagger c

theorem rfSampled_state (hu : kickRoom (rfTest n a p) ≤ N)
    (hm : mirrorBound (rfControl n a p) a p N) :
    run (widen (draw_room hm) (draw (rfControl n a p) a p))
        (run (rfSampled hu hm) (sampleTag N v₀ j₁)) =
      drawScale (drawWidth a p) • ∑ i : Fin (2^a), ∑ t : Fin (2^p), ∑ coin : Bool,
        rfWeight v₀ j₁ i t coin • basisPad N (sampleBits v₀ i j₁ t coin) := by
  rw [rfSampled,run_append,run_dagger,LinearIsometryEquiv.apply_symm_apply,run_append,draw_pad_run]
  simp only [map_smul,map_sum,rfSignedMirror_run]

theorem rfSampled_entry (hu : kickRoom (rfTest n a p) ≤ N)
    (hm : mirrorBound (rfControl n a p) a p N) :
    ⟪sampleTag N v₁ i₁,run (rfSampled hu hm) (sampleTag N v₀ j₁)⟫_ℂ =
      if v₁=v₀ then ((2:ℂ)^drawWidth a p)⁻¹ *
        ∑ t : Fin (2^p), ∑ coin : Bool, rfWeight v₀ j₁ i₁ t coin else 0 := by
  let c := widen (draw_room hm) (draw (rfControl n a p) a p)
  rw [← (run c).inner_map_map,rfSampled_state hu hm,inner_smul_right]
  simp only [c,inner_sum,inner_smul_right,draw_pad_inner]
  by_cases hv : v₁=v₀
  · rw [if_pos hv,← drawScale_sq]
    simp only [hv,true_and,mul_ite,mul_zero,← Finset.ite_sum_zero,Finset.sum_ite_eq,
      Finset.mem_univ,if_true]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro u _
    ring
  · simp [hv]

def rfCalibrated (hu : kickRoom (rfTest n a p) ≤ N)
    (hm : mirrorBound (rfControl n a p) a p N) : Circuit (N+(2*a+1)) :=
  widen (Nat.le_add_right _ _) (rfSampled hu hm) ++ carry N [tilt (2*a)]

theorem rfCalibrated_entry (hu : kickRoom (rfTest n a p) ≤ N)
    (hm : mirrorBound (rfControl n a p) a p N) :
    ⟪sampleTag (N+(2*a+1)) v₁ i₁,
      run (rfCalibrated hu hm) (sampleTag (N+(2*a+1)) v₀ j₁)⟫_ℂ =
      if v₁=v₀ then (sin (angle (2^a)):ℂ) *
        (∑ t : Fin (2^p), ∑ coin : Bool, rfWeight v₀ j₁ i₁ t coin) / ((2:ℂ)^p * 2)
        else 0 := by
  have h : rfControl n a p + a ≤ N := by
    have ht := draw_room hm
    unfold sampleWidth at ht
    omega
  have ht (v : Bits (rfControl n a p)) (j : Fin (2^a)) :
      sampleTag (N+(2*a+1)) v j = clean N (2*a+1) (sampleTag N v j) :=
    basisPad_grow h _ _
  rw [ht,ht,rfCalibrated,run_append,← ReachPad_add,widen_run,ReachPad_add]
  have he (x : Space N) :
      ⟪clean N (2*a+1) (sampleTag N v₁ i₁),
        run (carry N [tilt (2*a)]) (clean N (2*a+1) x)⟫_ℂ =
        (amplitude (2*a):ℂ) * ⟪sampleTag N v₁ i₁,x⟫_ℂ := by
    unfold sampleTag basisPad
    rw [carried_entry,attenuate_entry]
  rw [he,rfSampled_entry hu hm,pairedAmplitude]
  split
  · rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,drawWidth,pow_add,pow_succ]
    field_simp
  · rw [mul_zero]

end FourierSchur.SmallUniform

end
end

-- Main Bundle Join Print
section

/-! # Uniform printed NAND circuits on the row, data and paired alphabets -/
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

theorem mbTag_print (hg : Fast g) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbTag (ha i)) :=
  (mbTap_print (mbWidth_fast hg) (fun i => mbTag_pos (ha i)) (fast_const 0)).comp
    (mbHigh_print hg) (index_fast.comp (mbPair_fast hg)) (mbWidth_fast hg)

theorem mbLetter_print (hg : Fast g) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbLetter (ha i)) := by
  have hw := mbWidth_fast hg
  have hd := index_fast.comp (mbPair_fast hg)
  have h₁ (i) := mbWidth_pos (g i)
  have hm := mbOp_print .times hw h₁
  have hu := (positiveConst_print hd h₁ hg).pair (mbHigh_print hg) hd hw
  have ht := (mbTap_print hd h₁ (fast_const 0)).pair (hm.comp hu hd (nplus hw hw)) hd hw
  exact (mbTap_print hw (fun i => mbLetter_pos (ha i)) (fast_const 0)).comp
    ((mbOp_print .diff hw h₁).comp ht hd (nplus hw hw)) hd hw

theorem mbJoin_print (hg : Fast g) (ha : ∀ i, 2≤g i) :
    BinaryPrinted (fun i => mbJoin (ha i)) := by
  have hw := mbWidth_fast hg
  have hz := index_fast.comp hg
  have hf := bits_small.binary.comp hg
  have hd := nplus hz hf
  have h₁ (i) := mbWidth_pos (g i)
  have hx := (mbTap_print hz h₁ (fast_const 0)).comp
    (BinaryPrinted.fst (fun i => mbLetter_pos (ha i)) (fun i => bits (g i+1))) hd hz
  have hy := (mbTap_print hf h₁ (fast_const 0)).comp
    (BinaryPrinted.snd hz (fun i => mbTag_pos (ha i))) hd hf
  have ht := (mbOp_print .times hw h₁).comp
    ((positiveConst_print hd h₁ hg).pair hy hd hw) hd (nplus hw hw)
  exact (mbTap_print hw (fun i => mbSymbol_pos (ha i)) (fast_const 0)).comp
    ((mbOp_print .plus hw h₁).comp (hx.pair ht hd hw) hd (nplus hw hw)) hd hw

end FourierSchur.SmallUniform

end
end

-- Main Shear End Gate TM
section

/-! # Uniform generation of the relabeled Horner gates and the enclosing circuit -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainShearEnd

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_sub nat_lt)
open SmallEraseTM SmallUniform
open MainShear (span Family)

open Control (place)
open MainHorner (room program)
open ShearGatesDecode (sandwich)
variable {τ : ℝ} {f u e l b : ℕ → ℕ}

theorem modes_fast (hf : Fast f) : Fast (fun z => modes (f z)) := by
  simp only [modes,sq]
  exact nprod (fast_const 2) (nprod hf hf)

theorem sum_fast (hf : Fast f) (he : Fast e) (hb : Fast b) :
    Fast (fun z => SumWidth (f z) (e z) (b z)) := by
  have hm := modes_fast hf
  have hq := nprod (fast_const 2) he
  exact nplus (nplus (nprod hm (nplus hq hq)) hb) (nprod hm (MainCount.bits_compute hm).binary)

theorem width_fast (hf : Fast f) (hu : Fast u) (he : Fast e) (hb : Fast b) :
    Fast (fun z => widthAll (f z) (u z) (e z) (b z)) :=
  nplus (sum_fast hf he hb) (MainHorner.zf hf hu)

theorem difference_fast {x y : ℕ → ℕ} (hx : Fast x) (hy : Fast y) :
    Fast (fun z => x z - y z) := nat_sub.comp (hx.pair hy)

theorem regSize_fast (hf : Fast f) (hp : Fast u) (hκ : Fast e) :
    Fast (fun z => regSize (f z) (u z) (2*e z)) := by
  have hq := MainHorner.zf hf (nprod (fast_const 2) hκ)
  exact nplus (MainHorner.zf hf hp) (nplus hq hq)

theorem extra_fast (F : Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ z, 0<f z) (h₁ : ∀ z, 0<u z) (hk : ∀ z, 2≤e z) :
    Fast (fun z => extra F (hn z) (h₁ z) (hk z) (l z)) := by
  exact difference_fast (MainHorner.room_fast F hf hp hκ hd hn h₁ hk)
    (regSize_fast hf hp.binary hκ.binary)

theorem gate_print (F : Family τ) (hf : Fast f) (hp : Small u) (hκ : Small e) (hd : Small l)
    (hn : ∀ z, 0<f z) (h₁ : ∀ z, 0<u z) (hk : ∀ z, 2≤e z) (hb : Fast b) :
    Uniform parameters (fun z => widthAll (f z) (u z) (e z) (b z)+extra F (hn z) (h₁ z) (hk z) (l z))
      (fun z => gate F (hn z) (h₁ z) (hk z) (l z) (b z)) := by
  have hc := MainHorner.program_print F hf hp hκ hd hn h₁ hk
  have hj := binary_k (fun z => program F (hn z) (h₁ z) (hk z) (l z))
  have hw := nplus (width_fast hf hp.binary hκ.binary hb) (extra_fast F hf hp hκ hd hn h₁ hk)
  have hu := (TMPlaceCore.fast_unsigned.comp hw).apply (u:=Prod.fst) hj
  have hq := nprod (fast_const 2) hκ.binary
  have hs := (hf.pair (hp.binary.pair (hq.pair (sum_fast hf hκ.binary hb)))).apply (u:=Prod.fst) hj
  exact uniform_place (u:=fun z => widthAll (f z) (u z) (e z) (b z)+extra F (hn z) (h₁ z) (hk z) (l z))
    (a:=fun z => b z+B (modes (f z))) hc
    (fun z => programLayout (f z) (u z) (e z) (b z) _ (total F (hn z) (h₁ z) (hk z) (l z)))
    (fun z => (f z,u z,2*e z,SumWidth (f z) (e z) (b z))) position position_fast
    (fun z i => wire _ _) hu hs

end FourierSchur.MainShearEnd

end
end
