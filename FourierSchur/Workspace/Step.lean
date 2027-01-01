import FourierSchur.CircuitAssembly.Budget
import FourierSchur.Workspace.Ledger
import FourierSchur.Uniformity.RefineSlotPrefix
import FourierSchur.Workspace.Core
import FourierSchur.Uniformity.PositiveMatchSortCost
import FourierSchur.CircuitAssembly.GroverBundle
import FourierSchur.Uniformity.RefineLookup
import FourierSchur.Uniformity.CosetBack
import FourierSchur.MatrixMultiplication.Bill
import FourierSchur.Gaussian.StatePreparation
import FourierSchur.RowOperations.RowHalvingPaidAssembly
import FourierSchur.AlphabetCircuits.FanRequest
import FourierSchur.AlphabetCircuits.ScheduleTM
import FourierSchur.PulseCircuits.WireRows
import FourierSchur.PulseCircuits.PortIntro

-- Main Space Step
section

/-! # Physical XOR product with mutually reused work banks -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.MainSpace
open MainShear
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

variable (S : Scheme)

theorem start_fee (hw : 0<w) (k : ℕ) :
    (beginLayer S.hv S.hR S.a S.b hw k).count ≤ prep S.v S.R w (cap S.v k) := by
  let L := linearFee (Fintype.card (Fin S.v × Fin S.v)) w * (S.R*cap S.v k)
  change 0+(L+0)+(0+(L+0)) ≤ _
  rw [Nat.add_zero,Nat.zero_add,← two_mul]
  unfold L
  rw [Fintype.card_prod,Fintype.card_fin,←pow_two]
  exact prep_bound S.rad S.capacity w _

theorem end_fee (hw : 0<w) (k : ℕ) :
    (endLayer S.hv S.hR S.c hw k).count ≤ room S.R w (cap S.v k) := by
  change 0 + linearFee (Fintype.card (Fin S.R)) w * cells S.v (k+1) ≤ _
  rw [Nat.zero_add,Fintype.card_fin,cells_succ]
  exact post_bound S.capacity w _

theorem leaf_fee (hw : 0<w) :
    (point (pos S.hv 0) hw).count ≤ room S.R w 1 := by
  change (atom .times hw).count*1 ≤ _
  rw [Nat.mul_one]
  exact (atom_bound .times hw).trans (base_bound _ _)

open MainXor (Map)

def base (hw : 0<w) : Map (size S.v w 0 + size S.v w 0) (size S.v w 0) :=
  Map.lift ((point (pos S.hv 0) hw).pad (room S.R w 1) (leaf_fee S hw))

def pre (hw : 0<w) (k : ℕ) :
    Map (size S.v w (k+1) + size S.v w (k+1)) (S.R*size S.v w k + S.R*size S.v w k) :=
  Map.lift ((beginLayer S.hv S.hR S.a S.b hw k).pad (prep S.v S.R w (cap S.v k))
    (start_fee S hw k))

def post (hw : 0<w) (k : ℕ) : Map (S.R*size S.v w k) (size S.v w (k+1)) :=
  Map.lift (endLayer S.hv S.hR S.c hw k)

def pick (hw : 0<w) (k : ℕ) (r : Fin S.R) :
    Map (S.R*size S.v w k + S.R*size S.v w k) (size S.v w k + size S.v w k) :=
  Map.lift (slice S.hR (Nat.mul_pos (pos S.hv k) hw) r)

def block (hw : 0<w) (k : ℕ) :
    Map (size S.v w k + size S.v w k) (size S.v w k) :=
  MainXor.Stack.step S.hR (size S.v) (base S) (pre S) (post S) (pick S) hw k

theorem block_succ (hw : 0<w) (k : ℕ) :
    block S hw (k+1) =
      ((post S hw k).comp
        (Map.repeatPair S.hR (fun i => (block S hw k).comp (pick S hw k i)))).comp
          (pre S hw k) := rfl

theorem block_run (hw : 0<w) (X Y : Bank (cap S.v k) w) :
    MainXor.Computes (block S hw k) (join (frame X) (frame Y))
      (frame (product S.hv S.hR S.a S.b S.c w k X Y)) := by
  induction k with
  | zero =>
    rw [product_zero]
    exact MainXor.Computes.lift ((point_run (pos S.hv 0) hw X Y).pad (leaf_fee S hw))
  | succ k ih =>
    rw [block_succ,product_succ]
    refine MainXor.Computes.comp ?_ (MainXor.Computes.lift
      ((begin_run S.hv S.hR S.a S.b hw X Y).pad (start_fee S hw k)))
    refine MainXor.Computes.comp (MainXor.Computes.lift (end_run S.hv S.hR S.c hw
      (fun r => product S.hv S.hR S.a S.b S.c w k
        (split S.hv S.hR S.a X r) (split S.hv S.hR S.b Y r)))) ?_
    apply MainXor.Computes.repeatPair
    intro r
    exact MainXor.Computes.comp (ih _ _) (MainXor.Computes.lift (slice_run S.hR (Nat.mul_pos (pos S.hv k) hw)
      r (fun j => frame (split S.hv S.hR S.a X j)) (fun j => frame (split S.hv S.hR S.b Y j))))

theorem base_nonempty (hw : 0<w) {N a b c : ℕ}
    (h : Windows N a (size S.v w 0 + size S.v w 0) b (size S.v w 0) c (base S hw).scratch) :
    0 < ((base S hw).gates h).length := by
  let P := (point (pos S.hv 0) hw).pad (room S.R w 1) (leaf_fee S hw)
  exact P.pos.trans_le (window_cost h P.safe P.ready).1

theorem block_room (hw : 0<w) (k : ℕ) :
    (block S hw k).scratch = room S.R w (cap S.v k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let F := fun r => (block S hw k).comp (pick S hw k r)
    have hp : (Map.repeatPair S.hR F).scratch =
        size S.v w k + size S.v w k + max 0 (room S.R w (cap S.v k)) := by
      apply MainXor.repeat_scratch
      intro i
      rw [← ih]
      rfl
    rw [block_succ]
    change S.R*size S.v w k + S.R*size S.v w k +
      max (prep S.v S.R w (cap S.v k)) (S.R*size S.v w k +
      max (Map.repeatPair S.hR F).scratch (endLayer S.hv S.hR S.c hw k).count) =
      room S.R w (cells S.v (k+1))
    rw [hp,cells_succ]
    exact reusable S.rad (end_fee S hw k)

theorem block_bound (hw : 0<w) (k : ℕ) :
    MainXor.Bound (block S hw k) (gate S.v S.R w k) := by
  induction k with
  | zero =>
    refine MainXor.Bound.mono (MainXor.Bound.lift
      ((point (pos S.hv 0) hw).pad (room S.R w 1) (leaf_fee S hw))) ?_
    change 12*room S.R w 1 + 1*w ≤ _
    rw [Nat.one_mul]
    exact gate_zero _ _ _
  | succ k ih =>
    rw [block_succ]
    refine MainXor.Bound.mono (MainXor.Bound.comp (MainXor.Bound.comp
      (MainXor.Bound.lift (endLayer S.hv S.hR S.c hw k))
      (MainXor.Bound.repeatPair (F:=fun i => (block S hw k).comp (pick S hw k i))
        (u:=2*(12*0+(size S.v w k+size S.v w k))+gate S.v S.R w k)
        S.hR (fun i => MainXor.Bound.comp ih
          (MainXor.Bound.lift (slice S.hR (Nat.mul_pos (pos S.hv k) hw) i)))))
        (MainXor.Bound.lift ((beginLayer S.hv S.hR S.a S.b hw k).pad
          (prep S.v S.R w (cap S.v k)) (start_fee S hw k)))) ?_
    exact gate_step (k:=k) (end_fee S hw k)

end FourierSchur.MainSpace

end
end

-- Main Grover
section

/-! # The uniform, retained-label occupation preparation circuit -/
set_option autoImplicit false
set_option maxHeartbeats 83000
set_option maxRecDepth 1160
noncomputable section
namespace FourierSchur.SmallUniform.MainGrover
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt nat_eq)
open Control (flat)
open NandCompiler (join zeros ket left right join_left join_right separate bits_ext)
open BitCircuit (code width)
open GridFlagAux (branch branch_ket turn pack_turn pack_zero pack_surj)
open scoped Classical
variable {n m a b d k t p q u w N r z : ℕ} {ε δ : ℝ}
variable {f g h l e s j : ℕ → ℕ}

open Control (place pack)
open GridFlagAux (scratch bitvec)
open ElementaryFixed (C cv)
open LinearOccupationDAG (Aux)
open LinearOccupationOracle (precision evaluator accuracy)
open LinearOccupationRetained (tableBits)
open OccupationPreparation (family Fits)
open OccupationSigned (signedFamily)
open MainConstant (mgTableWork mgTable)
open MainCount (mgInit)
open LinearOccupationSampling (count)
variable {κ : ℕ}

open ExactThree (zeroBits)
open GridGroverAssemble (decode code_decode key key_code)
open MainConstant (constants)

def tone (κ b : ℕ) (i : Bits b) (x : Bits (planeSize κ)) : ℂ :=
  cv (evaluator κ b (GridGroverAssemble.decode x,bitvec b i,constants κ b i))/2

attribute [local irreducible] mgEval mgInit mgTable core stitch
theorem output_direct (κ b : ℕ) (i : Bits b) (x : Bits (planeSize κ)) :
    output (n:=planeSize κ+(b+width (Aux (precision κ)))) (m:=width (C (precision κ)))
      (mgEval κ b) (join x (key (constants κ b) i)) =
      code (evaluator κ b (GridGroverAssemble.decode x,bitvec b i,constants κ b i)) := by
  have h := output_eq (mgEval_run κ b (GridGroverAssemble.decode x,bitvec b i,constants κ b i))
  refine Eq.trans (congrArg (output (mgEval κ b)) ?_) h
  have e := GridFlagAux.code_pair (GridGroverAssemble.decode x) (bitvec b i,constants κ b i)
  rw [GridGroverAssemble.code_decode,key_code] at e
  exact e.symm

theorem core_run (hκ : 2≤κ) (fit : Fits κ (2^b)) :
    ∃ U : Bits (b+tableBits κ) → UnitaryOn (planeSize κ+work κ b),
      run (core κ b) = multiplex (flat (planeSize κ+work κ b) (b+tableBits κ)) U ∧
      ∀ i : Bits b, split (flat (planeSize κ) (work κ b))
        (U (key (constants κ b) i) (ket (zeroBits _))) (zeroBits _) =
          (Real.sin (GridAmplification.angle (LinearOccupationSampling.count κ b)):ℂ) •
            MainConstant.image κ b i := by

  have hs (i : Bits b) (x : Bits (planeSize κ)) :
      MainConstant.initial κ b x * (cv (evaluator κ b (GridGroverAssemble.decode x,
        bitvec b i,constants κ b i))/2) =
      (Real.sin (GridAmplification.angle (LinearOccupationSampling.count κ b)):ℂ) *
        MainConstant.image κ b i x := by
    have h := MainConstant.success hκ fit i (GridGroverAssemble.decode x)
    rw [GridGroverAssemble.code_decode] at h
    exact h
  unfold core work resultSize tableBits
  exact bundled (n:=planeSize κ) (a:=b+width (Aux (precision κ))) (b:=b) (d:=precision κ)
    (mgEval κ b) (addr_pos κ b) (mgInit κ b) (MainConstant.initial κ b)
    (MainCount.mgInit_run hκ fit) (MainConstant.image κ b)
    (Real.sin (GridAmplification.angle (LinearOccupationSampling.count κ b)):ℂ)
    (key (constants κ b)) (fun i x => evaluator κ b
      (GridGroverAssemble.decode x,bitvec b i,constants κ b i))
    (output_direct κ b) (fun i x => (MainConstant.estimate hκ fit i
      (GridGroverAssemble.decode x)).2) hs

theorem prep_run (hκ : 2≤κ) (fit : Fits κ (2^b)) (i : Bits b) (h : b≤κ+1) :
    ‖run (prep κ b h) (branch i (ket (zeros _))) -
      branch i (clean (planeSize κ) (reserve κ+tableBits κ) (signedFamily κ b i))‖ ≤
        accuracy κ b := by
  let U := (core_run hκ fit).choose
  have hU := (core_run hκ fit).choose_spec.1
  have hs := (core_run hκ fit).choose_spec.2
  have hz : run (mgFlip (2*κ)) (family κ b i) = signedFamily κ b i :=
    mgFlip_run (2*κ) (by omega) (BinaryQFT.number i)
  have hh : run (mgTable κ b) (ket (join (join i (zeros (tableBits κ))) (zeros (mgTableWork κ b)))) =
      ket (join (key (constants κ b) i) (zeros (mgTableWork κ b))) := MainConstant.mgTable_run κ b i
  have he := stitch_error (n:=planeSize κ) (t:=work κ b) (r:=share κ b)
    (w:=reserve κ+tableBits κ) (u:=mgTableWork κ b) (b:=b) (a:=tableBits κ)
    (p:=LinearOccupationSampling.count κ b) (core κ b) (mgTable κ b) (mgFlip (2*κ)) (work_pos κ b)
    (share_signal h) (share_table h) (share_eq h) U hU
    i (key (constants κ b) i) hh
    (LinearOccupationSampling.count_pos hκ b) (MainConstant.image κ b i) (family κ b i)
    (signedFamily κ b i) (LinearOccupationSampling.error κ b) hz (hs i)
    (MainConstant.image_error hκ fit i)
  have endpt := he.trans (LinearOccupationOracle.amplification_error hκ fit i)
  have same : prep κ b h =
    stitch (n:=planeSize κ) (t:=work κ b) (r:=share κ b) (w:=reserve κ+tableBits κ)
      (u:=mgTableWork κ b) (b:=b) (a:=tableBits κ)
      (core κ b) (mgTable κ b) (mgFlip (2*κ)) (work_pos κ b)
      (share_signal h) (share_table h) (share_eq h) (LinearOccupationSampling.count κ b) := by
    delta prep
    rfl
  rw [same]
  exact endpt

open ElementarySize (IsPolynomial)

theorem compose_size (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (fun i => f (g i)) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  refine ⟨P.comp Q, fun x => ?_⟩
  rw [Polynomial.eval_comp,hQ,hP]

theorem core_length (h : b≤κ+1) :
    (core κ b).length ≤ (mgInit κ b).length +
      (2*(κ+1+tableBits κ+(12*mgEvalFee κ+resultSize κ)) + (mgDyad (precision κ)).length) := by
  rw [core,List.length_append,Control.place_length,Control.place_length]
  have he := signal_length (n:=planeSize κ) (m:=resultSize κ) (u:=(mgEval κ b).count+3)
    (q:=mgDyadWork (precision κ)) (addr_pos κ b) (binary (mgEval κ b)) (mgDyad (precision κ))
  refine (Nat.add_le_add_left he.le _).trans ?_
  have hc : (binary (mgEval κ b)).length ≤ 12*mgEvalFee κ+resultSize κ := by
    rw [← mgEval_count κ b h]
    exact binary_length _
  exact Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_left _
    (Nat.add_le_add (Nat.add_le_add h le_rfl) hc)) le_rfl)

def maxWork (P : ℕ → ℕ) (κ : ℕ) :=
  κ+1+tableBits κ+(resultSize κ+(mgEvalFee κ+3+P (precision κ)))

def maxCore (I P : ℕ → ℕ) (κ : ℕ) :=
  I κ+(2*(κ+1+tableBits κ+(12*mgEvalFee κ+resultSize κ))+P (precision κ))

def limit (I P T : ℕ → ℕ) (κ : ℕ) :=
  maxWork P κ + (planeSize κ + maxWork P κ + 6) + T κ + tableBits κ +
  (T κ + ((128*κ+1)*maxCore I P κ + 64*κ*(112*(planeSize κ+maxWork P κ)+46)) + T κ + 2)

theorem limit_poly {I P T : ℕ → ℕ} (hI : IsPolynomial I) (hP : IsPolynomial P)
    (hT : IsPolynomial T) : IsPolynomial (limit I P T) := by
  have c := ElementarySize.const
  have i := ElementarySize.index
  have hn := ((c 2).mul i).add ((c 2).mul i)
  have hd : IsPolynomial precision := (c 1024).mul (i.add (c 1))
  have hp := compose_size hP hd
  have hv := ((c 2).mul hd).add (c 4)
  have hm : IsPolynomial resultSize := hv.add hv
  have ha : IsPolynomial tableBits := hv.add hm
  have hw : IsPolynomial (maxWork P) := ((i.add (c 1)).add ha).add
    (hm.add ((mgEvalFee_cost.add (c 3)).add hp))
  have hc : IsPolynomial (maxCore I P) := hI.add (((c 2).mul
    (((i.add (c 1)).add ha).add (((c 12).mul mgEvalFee_cost).add hm))).add hp)
  exact (((hw.add ((hn.add hw).add (c 6))).add hT).add ha).add
    (((hT.add (((((c 128).mul i).add (c 1)).mul hc).add
      (((c 64).mul i).mul (((c 112).mul (hn.add hw)).add (c 46))))).add hT).add (c 2))

theorem generic_bill {A L X : ℕ} (κ b : ℕ) (ha : A ≤ 2^b * L) (hpos : 1≤2^b)
    (Y Z : ℕ) :
    A + ((2*(64*κ*2^b)+1)*Y + 64*κ*2^b*Z) + A + 2 ≤
      2^b*(X+(L+((128*κ+1)*Y + 64*κ*Z)+L+2)) := by
  have hh : 2*(64*κ*2^b)+1 ≤ 2^b*(128*κ+1) := by
    rw [Nat.mul_add,mul_one,show 2^b*(128*κ) = 2*(64*κ*2^b) by ring]
    omega
  calc
    _ ≤ (2^b*L)+(2^b*(128*κ+1)*Y+64*κ*2^b*Z)+2^b*L+2^b*2 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha
        (Nat.add_le_add (Nat.mul_le_mul_right _ hh) le_rfl)) ha) (by omega)
    _ = 2^b*(L+((128*κ+1)*Y + 64*κ*Z)+L+2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem prep_bound :
    ∃ P, IsPolynomial P ∧ ∀ κ b, 2≤κ → ∀ h : b≤κ+1,
      reserve κ+tableBits κ ≤ P κ ∧ (prep κ b h).length ≤ 2^b*P κ := by
  obtain ⟨I,hI,hi⟩ := MainCount.mgInit_bound
  obtain ⟨P,hP,hp⟩ := mgDyad_bound
  obtain ⟨T,hT,ht⟩ := MainConstant.mgTable_bound
  refine ⟨limit I P T,limit_poly hI hP hT,?_⟩
  intro κ b hκ h

  have hq : cap κ ≤ maxWork P κ := Nat.add_le_add le_rfl
    (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl ((Nat.le_add_right _ _).trans (hp (precision κ)))))
  have hr := (work_le κ b h).trans hq
  have hx := (ht κ (κ+1) le_rfl).1
  have hy := (ht κ b h).2
  have hc : (core κ b).length ≤ maxCore I P κ :=
    (core_length h).trans (Nat.add_le_add (hi κ b hκ h)
      (Nat.add_le_add le_rfl ((Nat.le_add_left _ _).trans (hp (precision κ)))))
  constructor
  · unfold reserve limit
    exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hq
      (Nat.add_le_add (Nat.add_le_add le_rfl hq) le_rfl)) hx) le_rfl)
      (Nat.le_add_right _ _)
  · unfold prep
    refine (stitch_length (n:=planeSize κ) (t:=work κ b) (r:=share κ b)
      (w:=reserve κ+tableBits κ) (u:=mgTableWork κ b) (b:=b) (a:=tableBits κ)
      (core κ b) (mgTable κ b) (mgFlip (2*κ))
      (work_pos κ b) (share_signal h) (share_table h) (share_eq h)
      (LinearOccupationSampling.count κ b)).trans ?_
    refine le_trans ?_ (generic_bill (X:=maxWork P κ+(planeSize κ+maxWork P κ+6)+T κ+tableBits κ)
      κ b hy (Nat.one_le_pow b 2 (by decide)) (maxCore I P κ) (112*(planeSize κ+maxWork P κ)+46))
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add
      (Nat.mul_le_mul_left _ hc) (Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl hr)) le_rfl)))) le_rfl)
        (mgFlip_length _)

end FourierSchur.SmallUniform.MainGrover

namespace FourierSchur.SmallUniform
open Model Model.Generation A2TM EffectiveLibraryBits
open LinearOccupationRetained (tableBits)
open OccupationPreparation (Fits scale_bound)
open OccupationSigned (signedFamily)
open GridFlagAux (branch)
open ExactThree (ket zeroBits)
open MainGrover (reserve prep)
variable {κ b : ℕ} {K B : ℕ → ℕ}

theorem mcPrep_run (hκ : 2≤κ) (fit : Fits κ (2^b)) (i : Bits b) :
    ‖run (mcPrep κ b) (branch i (ket (zeroBits (2*κ+2*κ+mcPrepScratch κ)))) -
      branch i (clean (2*κ+2*κ) (mcPrepScratch κ) (signedFamily κ b i))‖ ≤
        LinearOccupationOracle.accuracy κ b := by
  have hb := (scale_bound κ b hκ fit).2
  have lift {n a : ℕ} (G F : Circuit (n+a+b)) (y : Space n) (e : ℝ)
      (hf : ‖run F (branch i (NandCompiler.ket (NandCompiler.zeros (n+a)))) -
        branch i (clean n a y)‖ ≤ e) (h : G=F) :
      ‖run G (branch i (ExactThree.ket (zeroBits (n+a)))) - branch i (clean n a y)‖ ≤ e := by
    subst G
    exact hf
  exact lift (n:=MainGrover.planeSize κ) (a:=reserve κ+tableBits κ) (mcPrep κ b) (prep κ b hb) (signedFamily κ b i)
    _ (MainGrover.prep_run hκ fit i hb) (mcPrep_eq _ _ hb)

theorem mcPrep_bound :
    ∃ P, ElementarySize.IsPolynomial P ∧ ∀ κ b, 2≤κ → b≤κ+1 →
      mcPrepScratch κ ≤ P κ ∧ (mcPrep κ b).length ≤ 2^b*P κ := by
  obtain ⟨P,hP,hb⟩ := MainGrover.prep_bound
  refine ⟨P,hP,fun κ b hκ h => ?_⟩
  rw [mcPrep_eq _ _ h]
  exact hb κ b hκ h

end FourierSchur.SmallUniform

end
end

-- Main Bundle Count Fee
section

/-! # A common polynomial for preparation and erasure -/
set_option autoImplicit false
set_option maxHeartbeats 85000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open TMAdjoint (uniform_append uniform_dagger)
open Control GridFlagAux CountErase CountPhase
open ExactThree (zeroBits ket_norm)
open BinaryQFT (number label transform)
variable {a b κ : ℕ} {f g r s : Circuit n} {δ : ℝ}
variable {B W K : ℕ → ℕ} {F G : ∀ q, Circuit (W q)} {J : ∀ q, Fin (B q)}

open CountReadout (width)
open OccupationPreparation (Fits)
open OccupationSigned (signedFamily signedState)
open LinearOccupationOracle (accuracy)
open MainCount (eraseErr phaseErr)

open ElementarySize (IsPolynomial)
variable {P Q : ℕ → ℕ}

def mdFee (P Q : ℕ → ℕ) (κ : ℕ) :=
  width κ + Q (2*κ) + P κ + 3 +
    ((κ+1) * (2*P κ + 29*Q (2*κ) + 4) + 2*((κ+1)^2+(κ+1)))

theorem mdPolynomial (hp : IsPolynomial P) (hq : IsPolynomial Q) :
    IsPolynomial (mdFee P Q) := by
  have hk := ElementarySize.index
  have hc := ElementarySize.const
  have hv := (hc 2).mul hk
  have hu := hk.add (hc 1)
  have hs : IsPolynomial (fun i => Q (2*i)) := by
    obtain ⟨p,hp⟩ := hq
    obtain ⟨r,hr⟩ := hv
    exact ⟨p.comp r,fun i => by rw [Polynomial.eval_comp,hr,hp]⟩
  exact ((((hv.add hv).add hs).add hp).add (hc 3)).add
    ((hu.mul ((((hc 2).mul hp).add ((hc 29).mul hs)).add (hc 4))).add
      ((hc 2).mul ((hu.pow 2).add hu)))

theorem mdSupply_length (κ : ℕ) : (mdSupply κ).length = (mcPrep κ 0).length := by
  have h {u : ℕ} (a : Circuit (u+0)) : (mdTrim (u:=u) a).length = a.length := rfl
  rw [mdSupply,mdVacuum,high,place_length,widen_length]
  exact h (u:=width κ+mcPrepScratch κ) (mcPrep κ 0)

theorem mdBeam_length (κ : ℕ) (j : Fin b) :
    (mdBeam κ j).length = (MainReadout.execute (2*κ) j).length := by
  rw [mdBeam,mdExecute,widen_length]

theorem mdReadout_fee (κ b : ℕ) (hb : b≤κ+1)
    (hp : (mcPrep κ 0).length ≤ P κ)
    (hq : ∀ j : Fin b, (MainReadout.execute (2*κ) j).length ≤ Q (2*κ)) :
    (mdReadout κ b).length ≤ mdFee P Q κ := by
  have hh (j : Fin b) : (mdBeam κ j).length ≤ Q (2*κ) := (mdBeam_length κ j).trans_le (hq j)
  have hu := mdErase_fee (mdSupply κ) (fun j : Fin b => mdBeam κ j) hh
  rw [mdReadout,mdWrap_length]
  unfold mdFee
  refine le_trans hu (le_trans ?_ (Nat.le_add_left _ _))
  rw [mdSupply_length]
  exact Nat.add_le_add (Nat.mul_le_mul hb (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hp) _) _))
    (Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.pow_le_pow_left hb 2) hb))

end FourierSchur.SmallUniform

end
end

-- Main Shear End
section

/-! # Physical count encoding and decoding around a retained matrix control -/
set_option autoImplicit false
set_option maxHeartbeats 94000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainShearEnd

open Model
open MainCount (Driver)
open MainShear (Family)
open ShearGatesWords (Block)
open ShearGatesNumbers (Mat)
open ShearGatesDecode (lift)
open ShearEndAction
open ShearEndJoint (State operator)
open ShearEndEncoder (threshold threshold_bound)
open LinearOccupationParallel (valid)
open scoped Classical ShearGatesPhysical

variable {R : Type} [Fintype R] {n p l κ : ℕ} {τ A c L : ℝ}

attribute [local irreducible] MainCount.Driver.encode MainCount.Driver.shuffled MainCount.Driver.prepared MainCount.Driver.dump
theorem tested (D : Driver) (hn : 0<n) (hk : 2≤κ) (hl : l ≤ n^2)
    (hA : 0 ≤ A) (hL : 1 ≤ L) (ha : (n:ℝ) ≤ Real.exp (c*L))
    (hκ : threshold A c * L ≤ (κ:ℝ)) :
    Tested (κ:=κ) (t:=scratch D n κ) (cutoff n l) (Real.exp (-A*L)/5)
      (D.encode (size_pos hn) hk) := by
  have hs : ∀ u ∈ cutoff n l, ∑ i, u i ≤ n^2 := fun u hu => (degree u hu).trans hl
  have hv : ∀ z ∈ (cutoff n l).image label, valid z := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    exact label_valid hn u (hs u hu)
  refine tested_of_run (A:=A) (κ:=κ) (t:=D.scratch (modes n) κ) hn hL _ hs (D.encode (size_pos hn) hk) ?_
  exact D.physical (size_pos hn) hk (by linarith : 0 ≤ A+2) hL (ShearEndEncoder.room hL ha)
    (threshold_bound hL hκ).2.1 _ hv

theorem lemma_E_3 (F : Family τ) (D : Driver) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ)
    (hl : l ≤ n^2) (hA : 0 ≤ A) (hL : 1 ≤ L) (ha : (n:ℝ) ≤ Real.exp (c*L))
    (hκ : threshold A c * L ≤ (κ:ℝ))
    (U : Block n p → Mat n) (v : State R n p l) (hv : ‖v‖ = 1)
    (hU : ∀ r h, v r h ≠ 0 → ShearGates.Hamiltonian d h (U h)) :
    ‖lift (circuit F D hn hp hk d) (encode κ (scratch D n κ) (extra F hn hp hk d) v) -
      encode κ (scratch D n κ) (extra F hn hp hk d) (operator U v)‖ ≤ Real.exp (-A*L) :=
  sweep_run (t:=scratch D n κ) F hn hp hk d hl hL ha hκ (D.encode (size_pos hn) hk) (tested D hn hk hl hA hL ha hκ) U v hv hU

theorem inverse_E_3 (F : Family τ) (D : Driver) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ)
    (hl : l ≤ n^2) (hA : 0 ≤ A) (hL : 1 ≤ L) (ha : (n:ℝ) ≤ Real.exp (c*L))
    (hκ : threshold A c * L ≤ (κ:ℝ))
    (U : Block n p → Mat n) (v : State R n p l) (hv : ‖v‖ = 1)
    (hU : ∀ r h, v r h ≠ 0 → ShearGates.Hamiltonian d h (U h)) :
    ‖lift (dagger (circuit F D hn hp hk d)) (encode κ (scratch D n κ) (extra F hn hp hk d) (operator U v)) -
      encode κ (scratch D n κ) (extra F hn hp hk d) v‖ ≤ Real.exp (-A*L) :=
  (ShearEnd.reverse (circuit F D hn hp hk d)
    (encode κ (scratch D n κ) (extra F hn hp hk d) v)
    (encode κ (scratch D n κ) (extra F hn hp hk d) (operator U v))).trans_le
      (lemma_E_3 F D hn hp hk d hl hA hL ha hκ U v hv hU)

theorem coherent (F : Family τ) (D : Driver) (hn : 0<n) (hp : 0<p) (hk : 2≤κ) (d : ℕ)
    (hl : l ≤ n^2) (hA : 0 ≤ A) (hL : 1 ≤ L) (ha : (n:ℝ) ≤ Real.exp (c*L))
    (hκ : threshold A c * L ≤ (κ:ℝ))
    (U : Block n p → Mat n) (v : State R n p l) (hv : ‖v‖ = 1)
    (hU : ∀ r h, v r h ≠ 0 → ShearGates.Hamiltonian d h (U h)) :
    let C := circuit F D hn hp hk d
    let x := encode κ (scratch D n κ) (extra F hn hp hk d) v
    let y := encode κ (scratch D n κ) (extra F hn hp hk d) (operator U v)
    ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖lift C x - y‖ ≤ Real.exp (-A*L) ∧
      ‖lift (dagger C) y - x‖ ≤ Real.exp (-A*L) := by
  exact ⟨(encode_norm (κ:=κ) (t:=scratch D n κ) (a:=extra F hn hp hk d) hn hl v).trans hv,
    (encode_norm (κ:=κ) (t:=scratch D n κ) (a:=extra F hn hp hk d) hn hl (operator U v)).trans
      (((operator (R:=R) (l:=l) U).norm_map v).trans hv),
    lemma_E_3 F D hn hp hk d hl hA hL ha hκ U v hv hU,
    inverse_E_3 F D hn hp hk d hl hA hL ha hκ U v hv hU⟩

end FourierSchur.MainShearEnd
end

/-! # Uniform generation and full wire-plus-gate charge for the packed shear -/
set_option autoImplicit false
set_option maxHeartbeats 96000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.MainShearEnd
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
open MainShear (Family)
open MainCount (Driver)
open ShearGatesBudget (parameter)
open LinearOccupationSort (bits)
open ElementarySize (IsPolynomial)

variable {τ : ℝ} {f u e l : ℕ → ℕ}

attribute [local irreducible] MainCount.Driver.encode MainCount.Driver.shuffled MainCount.Driver.prepared MainCount.Driver.dump
theorem scratch_fast (D : Driver) (hf : Fast f) (he : Small e) :
    Fast (fun z => scratch D (f z) (e z)) :=
  D.scratch_fast (modes_fast hf) he

theorem circuit_print (F : Family τ) (D : Driver) (hf : Fast f) (hp : Small u)
    (hκ : Small e) (hd : Small l) (hn : ∀ z, 0<f z) (h₁ : ∀ z, 0<u z)
    (hk : ∀ z, 2≤e z) (hv : ∀ z, bits (modes (f z)) ≤ e z+1) :
    Uniform parameters
      (fun z => widthAll (f z) (u z) (e z) (scratch D (f z) (e z)) + extra F (hn z) (h₁ z) (hk z) (l z))
      (fun z => circuit F D (hn z) (h₁ z) (hk z) (l z)) :=
  sweep_print F hf hp hκ hd hn h₁ hk (scratch_fast D hf hκ)
    (J:=fun z => D.encode (size_pos (hn z)) (hk z))
    (D.encode_print (modes_fast hf) hκ (fun z => size_pos (hn z)) hk hv)

theorem circuit_cost (F : Family τ) (D : Driver) (hτ : Rank.omega < τ) :
    ∃ P, IsPolynomial P ∧ ∀ n p κ d (hn : 0<n) (hp : 0<p) (hk : 2≤κ),
      d ≤ p → bits (modes n) ≤ κ+1 →
      ((widthAll n p κ (scratch D n κ)+extra F hn hp hk d+
        (circuit F D hn hp hk d).length : ℕ):ℝ) ≤ (n:ℝ)^τ * (P (parameter n p κ):ℝ) := by
  obtain ⟨P,hP,hc⟩ := D.encode_bound
  refine ⟨toll F P,toll_poly F hP,?_⟩
  intro n p κ d hn hp hk hd hv
  exact sweep_cost (t:=scratch D n κ) F hτ hP hn hp hk hd hv (D.encode (size_pos hn) hk)
    (hc (modes n) κ (size_pos hn) hk hv)

end FourierSchur.MainShearEnd

end
end

-- Main Install Meter
section

/-! A binary depth d need not be small compared with the length of its encoding.
The reversible prefix costs exactly 2(d+1) gates. This pays for computing the
expanded key inside the printer, even when the input circuit is empty. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.MainInstall.Meter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet OriginalAlphabet.ClockLift
open SmallUniform (bitNot widen widen_run widen_uniform widen_length uniform_not max_fast)
open SmallAmplifyTM (copies copies_length uniform_copies)
open GridPrinter (fadd)
open A2TM (Ix Small)
open SmallEraseTM (parameters)
variable {m n k a l p j : ℕ} {ε : ℝ} {T : Circuit n}

def span (n r : ℕ) := max n r + 1
theorem room (n r : ℕ) : n ≤ span n r := (le_max_left n r).trans (Nat.le_succ _)

def counter (n d : ℕ) : Circuit (n+1) :=
  copies [bitNot (⟨0, Nat.succ_pos n⟩ : Fin (n+1))] (d+1)

def pad (r d : ℕ) (T : Circuit n) : Circuit (span n r) :=
  counter (max n r) d ++ dagger (counter (max n r) d) ++ (show Circuit (max n r + 1) from widen (room n r) T)

theorem pad_length (r d : ℕ) (T : Circuit n) :
    (pad r d T).length = 2*(d+1) + T.length := by
  erw [pad,List.length_append,List.length_append,dagger_cost,widen_length,counter,SmallAmplifyTM.copies_length]
  change (d+1)*1+(d+1)*1+T.length = _
  rw [mul_one,two_mul]

theorem pad_run (r d : ℕ) (T : Circuit n) (x : Space n) :
    run (pad r d T) (ReachPad (room n r) x) = ReachPad (room n r) (run T x) := by
  erw [pad,run_append,run_append,run_dagger,LinearIsometryEquiv.symm_apply_apply,widen_run]

theorem pad_error (r d : ℕ) (T : Circuit n) (h : m ≤ n) (x y : Space m) :
    ‖run (pad r d T) (ReachPad (h.trans (room n r)) x) -
      ReachPad (h.trans (room n r)) y‖ = ‖run T (ReachPad h x) - ReachPad h y‖ := by
  rw [← ReachPad_comp h (room n r),pad_run,← ReachPad_comp h (room n r),← map_sub,
    LinearIsometry.norm_map]

theorem pad_acts (r d : ℕ) {ha : 2 ≤ a} (h : MainTensor.acts l p j ha T ε) :
    MainTensor.acts l p j ha (pad r d T) ε := by
  obtain ⟨hi,hs⟩ := h
  refine ⟨hi.trans (room n r), fun x => ?_⟩
  have hv := (pad_error r d T hi _ _).trans_le (hs x).1
  exact ⟨hv,MainTensor.reverse_error _ hv⟩

variable {N R D : ℕ → ℕ} {C : ∀ z, Circuit (N z)}

theorem counter_uniform (hn : Fast N) (hd : Fast D) :
    Uniform parameters (fun z => N z+1) (fun z => counter (N z) (D z)) :=
  uniform_copies
    (uniform_not (i:=fun z => ⟨0,Nat.succ_pos (N z)⟩) (fadd hn (fast_const 1)) (fast_const 0))
    (fadd hd (fast_const 1)) (fun _ => Nat.succ_pos _)

theorem pad_uniform (hn : Fast N) (hr : Fast R) (hd : Fast D) (hc : Uniform parameters N C) :
    Uniform parameters (fun z => span (N z) (R z)) (fun z => pad (R z) (D z) (C z)) := by
  have hm := max_fast hn hr
  have hp := counter_uniform hm hd
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hp (TMAdjoint.uniform_dagger hp))
    (widen_uniform hc (fadd hm (fast_const 1)) (fun z => room (N z) (R z)))

def pack (z d : ℕ) := Nat.pair z (2^d)
def base (y : ℕ) := y.unpair.1
def count (y : ℕ) := Nat.clog 2 y.unpair.2

theorem base_fast : Fast base := TMPair.unpair.fst
theorem count_small : Small count := PulseAddress.small_clog.comp TMPair.unpair.snd

theorem base_pack (z d : ℕ) : base (pack z d) = z := by
  rw [base,pack,Nat.unpair_pair]

theorem count_pack (z d : ℕ) : count (pack z d) = d := by
  rw [count,pack,Nat.unpair_pair,Nat.clog_pow _ _ (by decide : 1 < 2)]

theorem read_key (hd : Fast D) (hl : ∀ z, D z ≤ (C z).length) :
    Writes (charge parameters C) (query parameters) (fun t => code (pack t.1 (D t.1))) := by
  have h := fast_id (α:=ℕ × Ix)
  have hp : Fast (fun y : ℕ × Ix => pack y.1 y.2.val) :=
    Hot.Actual.pair_nat h.fst (A2TMSqrt.power (Small.of_fast h.snd))
  exact hp.apply (u:=fun t : ℕ × ℕ => (t.1,Ix.mk (D t.1)))
    (EffectiveLibraryInteger.tuple (SmallUniform.binary_k C) (SmallUniform.unary_budget C hd hl))

variable {w : ℕ → ℕ → ℕ} {u : ∀ z d, Circuit (w z d)}

theorem pull (hd : Fast D) (hu : Uniform parameters _ (fun y => u (base y) (count y)))
    (hl : ∀ z, D z ≤ (u z (D z)).length) :
    Uniform parameters (fun z => w z (D z)) (fun z => u z (D z)) := by
  let V := fun y => u (base y) (count y)
  let f := fun z => pack z (D z)
  have he (z : ℕ) : D z ≤ (V (f z)).length := by
    dsimp only [V,f]
    rw [base_pack,count_pack]
    exact hl z
  have hi := Device.remap hu f (read_key (C:=fun z => V (f z)) hd he)
  have lift (x y : ℕ → ℕ) (hx : x = id) (hy : y = D)
      (hh : Uniform parameters (fun z => w (x z) (y z)) (fun z => u (x z) (y z))) :
      Uniform parameters (fun z => w z (D z)) (fun z => u z (D z)) := by
    subst x y
    exact hh
  exact lift (fun z => base (f z)) (fun z => count (f z))
    (funext fun z => base_pack z _) (funext fun z => count_pack z _) hi

theorem print (hr : Fast R) (hd : Fast D)
    (hw : Fast (fun y => w (base y) (count y)))
    (hu : Uniform parameters _ (fun y => u (base y) (count y))) :
    Uniform parameters (fun z => span (w z (D z)) (R z))
      (fun z => pad (R z) (D z) (u z (D z))) := by
  refine pull (w:=fun z d => span (w z d) (R z)) (u:=fun z d => pad (R z) d (u z d))
    hd (pad_uniform hw (hr.comp base_fast) count_small.binary hu) ?_
  intro z
  rw [pad_length]
  omega

end FourierSchur.MainInstall.Meter

end
end

-- Main Install Source
section

/-! A replaceable two-way tablet for dense groups. The reserve polynomial is evaluated
at the physical register budget, once per row. The printer is on binary requests. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.MainInstall
open Model Model.Generation EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open Dispatch.Coordinate.Inline (Valid)
open Binary.Order (ordered physical_room logical)
open Device (cap)
open Fan.Request (depth level)
open ClockLift.Request (capacity allowance accurate)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open SmallEraseTM (parameters)
variable {A a ε : ℝ} {z N : ℕ} {T : Circuit N}

open PulseSlot.Variable.Physical.Vacua.Print (deviceFee device_cost)
open PulseSlot.Variable.Physical.Digit.Unified (select select_fast select_uniform)

class Source where
  reserve : Polynomial ℕ
  cols : ℝ → ℝ → ℕ → ℕ
  word : ∀ A a z, Circuit (cols A a z)
  print : ∀ A a, Uniform parameters _ (word A a)
  ok : ∀ {A a : ℝ}, (power countPower:ℝ) ≤ a → 0 < A →
    ∀ z, ∀ hL : 240 ≤ level z, accurate A a z hL (word A a z)

class FastWidth (s : Source) : Prop where
  size : ∀ A a, Fast (s.cols A a)

class Fits (s : Source) : Prop where
  fit : ∀ A a z R, 0 < OriginalAlphabet.Fan.Request.depth A a z → capacity z ≤ 2^OriginalAlphabet.Fan.Request.depth A a z → OriginalAlphabet.Fan.Request.depth A a z ≤ R →
    s.cols A a z + s.cols A a z ≤ (capacity z)^2 * (deviceFee R + s.reserve.eval R)

theorem direct_fit (A a : ℝ) (z R p : ℕ)
    (hd : 0 < OriginalAlphabet.Fan.Request.depth A a z) (hb : OriginalAlphabet.ClockLift.Request.capacity z ≤ 2^OriginalAlphabet.Fan.Request.depth A a z) (hr : OriginalAlphabet.Fan.Request.depth A a z ≤ R) :
    Device.tapeWidth A a z + Device.tapeWidth A a z ≤ (capacity z)^2 * (deviceFee R + p) :=
  (device_cost (cap z) hd hb hr).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

def direct : Source where
  reserve := 0
  cols := Device.tapeWidth
  word := Device.gates
  print := Device.printed
  ok := Device.solved

instance direct_size : FastWidth direct where
  size := Device.size_fast

instance direct_fits : Fits direct where
  fit := fun A a z R => direct_fit A a z R ((0 : Polynomial ℕ).eval R)

variable {W : ℝ → ℝ → ℕ → ℕ} {U : ∀ A a z, Circuit (W A a z)}
variable {test : ℝ → ℝ → ℕ → Bool} {p : ℕ}

def choose (test : ℝ → ℝ → ℕ → Bool) (U : ∀ A a z, Circuit (W A a z)) (A a : ℝ) (z : ℕ) :=
  select (test A a z) (U A a z) (Device.gates A a z)

attribute [local irreducible] OriginalAlphabet.ClockLift.Request.accurate Device.tapeWidth Device.gates
theorem choose_ok (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (hL : 240 ≤ level z)
    (h : test A a z = true → accurate A a z hL (U A a z)) :
    accurate A a z hL (choose test U A a z).2 := by
  have aux (t : Bool) {n m : ℕ} (u : Circuit n) (v : Circuit m)
      (ht : t=true → accurate A a z hL u) (hv : accurate A a z hL v) :
      accurate A a z hL (select t u v).2 := by
    cases t
    · exact hv
    · exact ht rfl
  exact aux (test A a z) (U A a z) (Device.gates A a z) h (Device.solved ha hA z hL)

theorem choose_fit (A a : ℝ) (z R : ℕ)
    (hd : 0 < OriginalAlphabet.Fan.Request.depth A a z) (hb : OriginalAlphabet.ClockLift.Request.capacity z ≤ 2^OriginalAlphabet.Fan.Request.depth A a z) (hr : OriginalAlphabet.Fan.Request.depth A a z ≤ R)
    (h : test A a z = true → W A a z + W A a z ≤ (capacity z)^2 * (deviceFee R + p)) :
    (choose test U A a z).1 + (choose test U A a z).1 ≤ (capacity z)^2 * (deviceFee R + p) := by
  by_cases ht : test A a z = true
  · simpa only [choose,select,ht,if_true] using h ht
  · simpa only [choose,select,if_neg ht] using direct_fit A a z R p hd hb hr

def install (p : Polynomial ℕ) (test : ℝ → ℝ → ℕ → Bool) (U : ∀ A a z, Circuit (W A a z))
    (ht : ∀ A a, Fast (test A a)) (hw : ∀ A a, Fast (W A a)) (hu : ∀ A a, Uniform parameters _ (U A a))
    (hok : ∀ {A a : ℝ}, (power countPower:ℝ) ≤ a → 0 < A →
      ∀ z, ∀ hL : 240 ≤ level z, test A a z = true → accurate A a z hL (U A a z)) : Source where
  reserve := p
  cols A a z := (choose test U A a z).1
  word A a z := (choose test U A a z).2
  print A a := select_uniform (ht A a) (hw A a) (Device.size_fast A a) (hu A a) (Device.printed A a)
  ok ha hA z hL := choose_ok ha hA hL (hok ha hA z hL)

theorem install_size (p : Polynomial ℕ) (test : ℝ → ℝ → ℕ → Bool) (U : ∀ A a z, Circuit (W A a z))
    (ht : ∀ A a, Fast (test A a)) (hw : ∀ A a, Fast (W A a)) (hu : ∀ A a, Uniform parameters _ (U A a))
    (hok : ∀ {A a : ℝ}, (power countPower:ℝ) ≤ a → 0 < A →
      ∀ z, ∀ hL : 240 ≤ level z, test A a z = true → accurate A a z hL (U A a z)) :
    FastWidth (install p test U ht hw hu hok) where
  size A a := select_fast (ht A a) (hw A a) (Device.size_fast A a) (U A a) (Device.gates A a)

theorem install_fits (p : Polynomial ℕ) (test : ℝ → ℝ → ℕ → Bool) (U : ∀ A a z, Circuit (W A a z))
    (ht : ∀ A a, Fast (test A a)) (hw : ∀ A a, Fast (W A a)) (hu : ∀ A a, Uniform parameters _ (U A a))
    (hok : ∀ {A a : ℝ}, (power countPower:ℝ) ≤ a → 0 < A →
      ∀ z, ∀ hL : 240 ≤ level z, test A a z = true → accurate A a z hL (U A a z))
    (hfit : ∀ A a z R, 0 < OriginalAlphabet.Fan.Request.depth A a z → capacity z ≤ 2^OriginalAlphabet.Fan.Request.depth A a z → OriginalAlphabet.Fan.Request.depth A a z ≤ R →
      test A a z = true → W A a z + W A a z ≤ (capacity z)^2 * (deviceFee R + p.eval R)) :
    Fits (install p test U ht hw hu hok) where
  fit A a z R hd hb hr := choose_fit A a z R hd hb hr (hfit A a z R hd hb hr)

end FourierSchur.MainInstall

namespace FourierSchur.OriginalAlphabet.ClockLift.Device
open MainInstall Model Model.Generation EffectiveLibraryBits
open SmallEraseTM (parameters)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Fan.Request (level)
variable [src : Source] {A a : ℝ}

def tapeWidthWith (A a : ℝ) := src.cols A a
def gatesWith (A a : ℝ) (z : ℕ) : Circuit (tapeWidthWith A a z) := src.word A a z

theorem size_fastWith [h : FastWidth src] (A a : ℝ) : Fast (tapeWidthWith A a) := h.size A a
theorem printedWith (A a : ℝ) : Uniform parameters _ (gatesWith A a) := src.print A a
theorem solvedWith (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (z : ℕ) (hL : 240 ≤ level z) : Request.accurate A a z hL (gatesWith A a z) :=
  src.ok ha hA z hL

end FourierSchur.OriginalAlphabet.ClockLift.Device

namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open OriginalAlphabet
open OriginalAlphabet.ClockLift.Device (tapeWidthWith)
open OriginalAlphabet.ClockLift.Request (capacity)
variable [engine : MainInstall.Source]

def deviceFeeWith {X : Type} [CommSemiring X] (R : X) :=
  deviceFee R + engine.reserve.eval₂ (Nat.castRingHom X) R

theorem deviceFeeWith_nat (R : ℕ) :
    deviceFeeWith R = deviceFee R + engine.reserve.eval R := by
  rw [deviceFeeWith,Nat.castRingHom_nat,Polynomial.eval₂_id]

theorem deviceFeeWith_poly (R : Polynomial ℕ) :
    deviceFeeWith R = deviceFee R + engine.reserve.comp R := by
  simp only [deviceFeeWith,Polynomial.comp,
    show Nat.castRingHom (Polynomial ℕ) = Polynomial.C from Subsingleton.elim _ _]

theorem device_costWith [h : MainInstall.Fits engine] (A a : ℝ) (z : ℕ) {R : ℕ}
    (hd : 0 < OriginalAlphabet.Fan.Request.depth A a z) (hb : OriginalAlphabet.ClockLift.Request.capacity z ≤ 2^OriginalAlphabet.Fan.Request.depth A a z) (hr : OriginalAlphabet.Fan.Request.depth A a z ≤ R) :
    tapeWidthWith A a z + tapeWidthWith A a z ≤ (OriginalAlphabet.ClockLift.Request.capacity z)^2*deviceFeeWith R := by
  rw [deviceFeeWith_nat]
  exact h.fit A a z R hd hb hr

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end
