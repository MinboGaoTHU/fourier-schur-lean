import FourierSchur.Uniformity.PositiveVariableMiddleFigureOrder
import FourierSchur.Uniformity.RefinementMap
import FourierSchur.Uniformity.PositiveElementaryValues
import FourierSchur.SchurTransform.SmallAlphabet
import FourierSchur.Uniformity.PositiveLoad
import FourierSchur.PulseGeneration.BookPromisePrice
import FourierSchur.MatrixMultiplication.Device
import FourierSchur.MatrixMultiplication.Supplied
import FourierSchur.Workspace.Rate

-- Small Uniform Chronology Positive Prefix Print
section

/-! # Binary generation of the two prefix actions and the full initialization -/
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
open COneLaw (Lists)
open COneFlow (Prob val)
open CTwoSystem (precision)
open CBuildLists (encoded)
open ElementarySize (IsPolynomial const index)
variable {i' : ∀ q, Fin (f q)}

attribute [local irreducible] EffectiveLibraryBits.Fast
theorem ppPick_print (hl : Fast l) (hi : Fast (fun q => (i' q).val)) :
    BinaryPrinted (fun q => ppPick (i' q) (l q)) :=
  BinaryPrinted.entry (i:=i') (fun q => ppLoaded_pos (l q)) (positiveLoadedWidth_fast hl) hi

theorem ppJoint_print (hf : Fast f) (hl : Fast l) (hi : Fast (fun q => (i' q).val)) :
    BinaryPrinted (fun q => ppJoint (i' q) (l q)) := by
  have hb := ppBase_fast hf hl
  have hw := ppWidth_fast hl
  have hr := ppRegister_fast hf hl
  have ha := fun q => ppBase_pos (Nat.zero_lt_of_lt (i' q).isLt) (l q)
  have hv := fun q => ppWidth_pos (l q)
  exact (BinaryPrinted.snd hb hv).pair
    ((ppPick_print (i':=i') hl hi).comp (BinaryPrinted.fst ha _) hr hb) hr hw

theorem ppJudge_print (hf : Fast f) (hl : Fast l) (hi : Fast (fun q => (i' q).val)) :
    BinaryPrinted (fun q => ppJudge (i' q) (l q)) := by
  have hp := psCurrentMap_print (positiveLanes_fast hl) (poPrecision_fast hl) hl
    (a:=fun q => positiveA (l q)) (b:=fun q => positiveB (l q)) (fast_const 1) (fast_const 0)
  exact hp.comp (ppJoint_print (i':=i') hf hl hi) (ppRegister_fast hf hl)
    (nplus (ppWidth_fast hl) (positiveLoadedWidth_fast hl))

theorem ppExtend_print (hf : Fast f) (hl : Fast l) (hi : Fast (fun q => (i' q).val)) :
    BinaryPrinted (fun q => ppExtend (i' q) (l q)) := by
  have hb := ppBase_fast hf hl
  have hw := ppWidth_fast hl
  have hw' := nplus hw (fast_const 1)
  have hr := ppFrame_fast hf hl
  have ha := fun q => ppBase_pos (Nat.zero_lt_of_lt (i' q).isLt) (l q)
  have hv := fun q => ppWidth_pos (l q)
  have ht := BinaryPrinted.snd hb (fun q => Nat.succ_pos (ppWidth (l q)))
  have hs := (BinaryPrinted.fst hv (fun _ => 1)).comp ht hr hw'
  have hm := (ppPick_print (i':=i') hl hi).comp (BinaryPrinted.fst ha _) hr hb
  have hu := (BinaryPrinted.snd hw (fun _ => Nat.succ_pos 0)).comp ht hr hw'
  exact (hs.pair hm hr hw).pair hu hr (nplus hw (positiveLoadedWidth_fast hl))

theorem ppNext_print (hf : Fast f) (hl : Fast l) (hi : Fast (fun q => (i' q).val)) :
    BinaryPrinted (fun q => ppNext (i' q) (l q)) := by
  have hp := psAdvanceMap_print (positiveLanes_fast hl) (poPrecision_fast hl)
    (fun q => positiveLanes_pos (l q))
  exact hp.comp (ppExtend_print (i':=i') hf hl hi) (ppFrame_fast hf hl)
    (nplus (nplus (ppWidth_fast hl) (positiveLoadedWidth_fast hl)) (fast_const 1))

def ppFee (L : ℕ) :=
  170000000*(positiveLanes L+precision L+L+1)^8 +
    170000024*(positiveLanes L+precision L+1)^8

def ppBudget (L : ℕ) :=
  100*(ppFee L+positiveLoadFee L+positiveLoadedWidth L+ppWidth L+positiveRawWidth L+12*L+10)

theorem ppFee_cost : IsPolynomial ppFee :=
  ((const 170000000).mul
    ((((positiveLanes_poly.add poPrecision_poly).add index).add (const 1)).pow 8)).add
    ((const 170000024).mul (((positiveLanes_poly.add poPrecision_poly).add (const 1)).pow 8))

theorem ppBudget_cost : IsPolynomial ppBudget := by
  have hx : IsPolynomial positiveRawWidth :=
    ((index.add (const 2)).add (index.add (const 2))).add (const (1+1))
  have hy := (((ppFee_cost.add positiveLoad_cost).add positiveLoadedWidth_poly).add
    positiveMatrixWidth_poly).add hx
  exact (const 100).mul ((hy.add ((const 12).mul index)).add (const 10))

theorem ppJudge_count (i : Fin m) (L : ℕ) : (ppJudge i L).count ≤ ppFee L := by
  change 0+(psJudge L).count ≤ _
  rw [Nat.zero_add]
  exact (psCurrentMap_bound ..).trans (Nat.le_add_right ..)

theorem ppNext_count (i : Fin m) (L : ℕ) : (ppNext i L).count ≤ ppFee L := by
  change 0+(psStore L).count ≤ _
  rw [Nat.zero_add]
  exact (psAdvanceMap_bound (positiveLanes_pos L) (precision L)).trans (Nat.le_add_left ..)

theorem ppPrepare_count (hm : 0<m) (L : ℕ) :
    (ppPrepare hm L).count ≤ m*positiveLoadFee L+2 :=
  Nat.add_le_add_right (positiveLoad_bound hm L) 2

structure PPTable where
  input : ℕ
  output : ℕ
  map : BinaryMap input output

def ppTable (F : BinaryMap n m) : PPTable := ⟨n,m,F⟩

structure PPFast (P : ℕ → PPTable) : Prop where
  input : Fast (fun q => (P q).input)
  output : Fast (fun q => (P q).output)
  printed : BinaryPrinted (fun q => (P q).map)

variable {P Q : ℕ → PPTable}

theorem PPFast.branch (hv : Fast v) (hP : PPFast P) (hQ : PPFast Q) :
    PPFast (fun q => if v q then P q else Q q) := by
  have hx := hv.comp TMPair.unpair.fst
  constructor
  · simpa only [apply_ite PPTable.input] using hv.branch hP.input hQ.input
  · simpa only [apply_ite PPTable.output] using hv.branch hP.output hQ.output
  · constructor
    · have h := hv.branch hP.printed.count hQ.printed.count
      have he (q : ℕ) : (if v q then P q else Q q).map.count =
          if v q then (P q).map.count else (Q q).map.count := apply_ite (fun a : PPTable => a.map.count) _ _ _
      simp only [he]
      exact h
    · intro i hi
      have h := hx.branch (hP.printed.rows hi) (hQ.printed.rows hi)
      have he (q : ℕ) :
          (if v q.unpair.1 then P q.unpair.1 else Q q.unpair.1).map.rows (i q) =
            if v q.unpair.1 then (P q.unpair.1).map.rows (i q) else (Q q.unpair.1).map.rows (i q) := apply_ite (fun a : PPTable => a.map.rows (i q)) _ _ _
      simp only [he]
      exact h

    · intro i hi
      have h := hx.branch (hP.printed.ports hi) (hQ.printed.ports hi)
      have he (q : ℕ) :
          (if v q.unpair.1 then P q.unpair.1 else Q q.unpair.1).map.out (i q) =
            if v q.unpair.1 then (P q.unpair.1).map.out (i q) else (Q q.unpair.1).map.out (i q) := apply_ite (fun a : PPTable => a.map.out (i q)) _ _ _
      simp only [he]
      exact h

def PPTable.width (P : PPTable) := P.input+P.output+P.map.count+3
def PPTable.emit (P : PPTable) : Circuit P.width := mapEmit P.map le_rfl

theorem PPFast.width (hp : PPFast P) :
    Fast (fun q => (P q).width) :=
  nplus (nplus (nplus hp.input hp.output) hp.printed.count) (fast_const 3)

theorem PPFast.emit (hp : PPFast P) :
    Uniform parameters (fun q => (P q).width) (fun q => (P q).emit) :=
  mapEmit_print hp.input hp.output hp.width hp.printed (fun _ => le_rfl)

def ppZero (L : ℕ) : BinaryMap (0*positiveRawWidth L) (ppRegister 0 L) :=
  positiveZeros _ (Nat.add_pos_right _ (ppWidth_pos L))

theorem ppZero_run (s : Lists 0 n) (L : ℕ) (z : Bits 0) :
    ComputesBits (ppZero L) (positiveInputBits (encoded s L))
      (join (psLoaded s L) (ppLeft s L z 0)) := by
  rw [ppLeft_initial]
  apply positiveZeros_run
  intro i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin (0*positiveLoadedWidth L) ⊕ Fin (ppWidth L) ≃ Fin _).surjective i
  cases j with
  | inl j => exact Fin.elim0 (Fin.cast (Nat.zero_mul _) j)
  | inr j => exact join_right (psLoaded s L) (zeros _) j

def ppSlot (m j : ℕ) : Fin (m+1) := ⟨j%(m+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

@[simp] theorem ppSlot_val (i : Fin (m+1)) : ppSlot m i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

def ppPositive (m L phase j : ℕ) :=
  if decide (phase=0) then ppTable (ppPrepare (Nat.succ_pos m) L)
  else if decide (phase=1) then ppTable (ppJudge (ppSlot m j) L)
  else ppTable (ppNext (ppSlot m j) L)

def ppCommand (m L phase j : ℕ) :=
  if decide (m=0) then ppTable (ppZero L) else ppPositive (m-1) L phase j

theorem ppPositive_print (hf : Fast f) (hl : A2TM.Small l) (he : Fast e) (hg : Fast g) :
    PPFast (fun q => ppPositive (f q) (l q) (e q) (g q)) := by
  have hm := nplus hf (fast_const 1)
  have hw := ppWidth_fast hl.binary
  let J := fun q => ppSlot (f q) (g q)
  have hi : Fast (fun q => (J q).val) := TMDiv.nat_mod.comp (hg.pair hm)
  have hp : PPFast (fun q => ppTable (ppPrepare (Nat.succ_pos (f q)) (l q))) :=
    ⟨positiveInputWidth_fast hm hl.binary,ppRegister_fast hm hl.binary,
      ppPrepare_print hm hl (fun q => Nat.succ_pos (f q))⟩
  have hj : PPFast (fun q => ppTable (ppJudge (J q) (l q))) :=
    ⟨ppRegister_fast hm hl.binary,nplus (nprod (fast_const 12) hl.binary) (fast_const 2),
      ppJudge_print (i':=J) hm hl.binary hi⟩
  have hn : PPFast (fun q => ppTable (ppNext (J q) (l q))) :=
    ⟨ppFrame_fast hm hl.binary,hw,ppNext_print (i':=J) hm hl.binary hi⟩
  exact PPFast.branch (nat_eq.comp (he.pair (fast_const 0))) hp
    (PPFast.branch (nat_eq.comp (he.pair (fast_const 1))) hj hn)

theorem ppCommand_print (hf : Fast f) (hl : A2TM.Small l) (he : Fast e) (hg : Fast g) :
    PPFast (fun q => ppCommand (f q) (l q) (e q) (g q)) := by
  have hi := positiveInputWidth_fast (fast_const 0) hl.binary
  have hz : PPFast (fun q => ppTable (ppZero (l q))) :=
    ⟨hi,ppRegister_fast (fast_const 0) hl.binary,
      positiveZeros_print hi (fun q => Nat.add_pos_right _ (ppWidth_pos (l q)))⟩
  exact PPFast.branch (nat_eq.comp (hf.pair (fast_const 0))) hz
    (ppPositive_print (nat_sub.comp (hf.pair (fast_const 1))) hl he hg)

def ppKey (m L phase j : ℕ) :=
  Nat.pair (Nat.pair m (2^L)) (Nat.pair phase j)

def ppLookup (q : ℕ) :=
  ppCommand q.unpair.1.unpair.1 (Nat.clog 2 q.unpair.1.unpair.2)
    q.unpair.2.unpair.1 q.unpair.2.unpair.2

theorem ppClog : A2TM.Small (Nat.clog 2) := by
  have hs := SmallEraseTM.bits_small.comp
    (nat_sub.comp ((fast_id (α:=ℕ)).pair (fast_const 1)))
  have he : (fun x : ℕ => SmallCycleControl.bits (x-1)) = Nat.clog 2 := by
    funext x
    change Nat.clog 2 (x-1+1) = _
    cases x
    · simp
    · rw [Nat.succ_sub_one]
  rwa [he] at hs

@[simp] theorem ppLookup_key (m L phase j : ℕ) :
    ppLookup (ppKey m L phase j) = ppCommand m L phase j := by
  simp [ppLookup,ppKey,Nat.clog_pow _ _ (by decide : 1<2)]

theorem ppLookup_print : PPFast ppLookup :=
  ppCommand_print (TMPair.unpair.fst.comp TMPair.unpair.fst)
    (ppClog.comp (TMPair.unpair.snd.comp TMPair.unpair.fst))
    (TMPair.unpair.fst.comp TMPair.unpair.snd) (TMPair.unpair.snd.comp TMPair.unpair.snd)

theorem ppGenerator : Uniform parameters (fun q => (ppLookup q).width)
    (fun q => (ppLookup q).emit) := ppLookup_print.emit

structure PPAction (P : PPTable) (x : Bits n) (y : Bits m) (fee capacity : ℕ) : Prop where
  spec : ∃ F : BinaryMap n m, ppTable F = P ∧ ComputesBits F x y
  rows : P.map.count ≤ fee
  gates : P.emit.length ≤ fee
  fit : n+m ≤ P.width
  room : P.width ≤ capacity
  forward : run P.emit (basisPad P.width x) = basisPad P.width (join x y)
  inverse : run (dagger P.emit) (basisPad P.width (join x y)) = basisPad P.width x

theorem ppAction_of {F : BinaryMap n m} {x : Bits n} {y : Bits m} {s W : ℕ}
    (hf : ComputesBits F x y) (hs : 12*F.count+m≤s)
    (hw : n+m+F.count+3≤W) : PPAction (ppTable F) x y s W := by
  have ht : (ppTable F).emit.length ≤ 12*F.count+m :=
    (window_cost (bridgeSlot F le_rfl) F.safe F.ready).2
  have hr : run (ppTable F).emit (basisPad (ppTable F).width x) =
      basisPad (ppTable F).width (join x y) := psMap_emit le_rfl hf
  exact ⟨⟨F,rfl,hf⟩,show F.count≤s by omega,ht.trans hs,by
    change n+m≤n+m+F.count+3
    omega,hw,hr,undo_action hr⟩

theorem ppInit_fee (m L c : ℕ) (hc : c≤m*positiveLoadFee L+2) :
    12*c + ppRegister m L ≤ (m+1)*ppBudget L ∧
    m*positiveRawWidth L + ppRegister m L+c+3 ≤ (m+1)*ppBudget L := by
  unfold ppBudget ppRegister ppBase
  constructor <;> nlinarith

theorem ppJudge_fee (m L c : ℕ) (hc : c≤ppFee L) :
    12*c + (12*L+2) ≤ ppBudget L ∧
    ppRegister m L + (12*L+2)+c+3 ≤ (m+1)*ppBudget L := by
  unfold ppBudget ppRegister ppBase
  constructor <;> nlinarith

theorem ppNext_fee (m L c : ℕ) (hc : c≤ppFee L) :
    12*c + ppWidth L ≤ ppBudget L ∧
    ppFrame m L + ppWidth L+c+3 ≤ (m+1)*ppBudget L := by
  unfold ppBudget ppFrame ppBase
  constructor <;> nlinarith

theorem ppLookup_init (s : Lists m n) (L : ℕ) (z : Bits m) :
    PPAction (ppLookup (ppKey m L 0 0)) (positiveInputBits (encoded s L))
      (join (psLoaded s L) (ppLeft s L z 0)) ((m+1)*ppBudget L) ((m+1)*ppBudget L) := by
  rw [ppLookup_key]
  cases m with
  | zero =>
    rw [show ppCommand 0 L 0 0 = ppTable (ppZero L) by simp [ppCommand]]
    have hh := ppInit_fee 0 L 2 (by omega)
    exact ppAction_of (ppZero_run s L z) hh.1 hh.2
  | succ m =>
    have he : ppCommand (m+1) L 0 0 = ppTable (ppPrepare (Nat.succ_pos m) L) := by
      simp [ppCommand,ppPositive]
    rw [he]
    have hh := ppInit_fee (m+1) L _ (ppPrepare_count (Nat.succ_pos m) L)
    exact ppAction_of (ppPrepare_run (Nat.succ_pos m) s L z) hh.1 hh.2

theorem ppLookup_current (s : Lists m n) (L : ℕ) (z : Bits m) (i : Fin m) :
    PPAction (ppLookup (ppKey m L 1 i.val)) (join (psLoaded s L) (ppLeft s L z i.val))
      (code (positiveLoadedProbability L s z i)) (ppBudget L) ((m+1)*ppBudget L) := by
  have he : ppCommand m L 1 i.val = ppTable (ppJudge i L) := by
    cases m with
    | zero => exact Fin.elim0 i
    | succ m => simp [ppCommand,ppPositive]
  rw [ppLookup_key,he]
  have hh := ppJudge_fee m L _ (ppJudge_count i L)
  exact ppAction_of (ppJudge_run s L z i) hh.1 hh.2

theorem ppLookup_next (s : Lists m n) (L : ℕ) (z : Bits m) (i : Fin m) :
    PPAction (ppLookup (ppKey m L 2 i.val))
      (join (psLoaded s L) (join (ppLeft s L z i.val) (code (z i))))
      (ppLeft s L z (i.val+1)) (ppBudget L) ((m+1)*ppBudget L) := by
  have he : ppCommand m L 2 i.val = ppTable (ppNext i L) := by
    cases m with
    | zero => exact Fin.elim0 i
    | succ m => simp [ppCommand,ppPositive]
  rw [ppLookup_key,he]
  have hh := ppNext_fee m L _ (ppNext_count i L)
  exact ppAction_of (ppNext_run s L z i) hh.1 hh.2

/-- The three operation codes are 0 for initialization, 1 for predicting bit i,
and 2 for incorporating bit i. The record and prefix state are explicit data.
The initialization accepts the input of C.2 in row-major bit order. -/
structure PrefixAlgorithm (lookup : ℕ → PPTable) (G : ℕ → ℕ) : Prop where
  polynomial : IsPolynomial G
  table : PPFast lookup
  printer : Uniform parameters (fun q => (lookup q).width) (fun q => (lookup q).emit)
  adjoint : Uniform parameters (fun q => (lookup q).width) (fun q => dagger (lookup q).emit)
  base_width : ∀ m L, ppBase m L ≤ (m+1)*G L
  state_width : ∀ L, ppWidth L ≤ G L
  init : ∀ {m n : ℕ} (s : Lists m n) (L : ℕ) (z : Bits m),
    PPAction (lookup (ppKey m L 0 0)) (positiveInputBits (encoded s L))
      (join (psLoaded s L) (ppLeft s L z 0)) ((m+1)*G L) ((m+1)*G L)
  current : ∀ {m n : ℕ} (s : Lists m n) (L : ℕ) (z : Bits m) (i : Fin m),
    PPAction (lookup (ppKey m L 1 i.val)) (join (psLoaded s L) (ppLeft s L z i.val))
      (code (positiveLoadedProbability L s z i)) (G L) ((m+1)*G L)
  next : ∀ {m n : ℕ} (s : Lists m n) (L : ℕ) (z : Bits m) (i : Fin m),
    PPAction (lookup (ppKey m L 2 i.val))
      (join (psLoaded s L) (join (ppLeft s L z i.val) (code (z i))))
      (ppLeft s L z (i.val+1)) (G L) ((m+1)*G L)

  previous : ∀ {m n : ℕ} (s : Lists m n) (L : ℕ) (x y : Bits m) (i : Fin m),
    (∀ j : Fin m, j.val < i.val → x j=y j) →
      positiveLoadedProbability L s x i = positiveLoadedProbability L s y i
  error : ∀ {m n L : ℕ} (s : Lists m n), 32*n≤2^L → ∀ (z : Bits m) (i : Fin m),
    |val (positiveLoadedProbability L s z i) - COneLaw.cond s (2^L) z i| ≤ ((2:ℝ)^L)⁻¹^12
  accurate : ∀ {m n L : ℕ} (s : Lists m n), 32*n≤2^L →
    COneError.Accurate (COneLaw.Q s (2^L)) (positiveLoadedProbability L s)
  total : ∀ {m n L : ℕ} (s : Lists m n), 32*n≤2^L →
    ∑ z, ‖COneTree.branch (fun y i => COneRotation.ideal (positiveLoadedProbability L s y i)) m z -
      (Real.sqrt (COneLaw.P s z) : ℂ)‖^2 ≤ (5*(n:ℝ)*COneError.scale L)^2

theorem uniform_C_2 : PrefixAlgorithm ppLookup ppBudget := {
  polynomial := ppBudget_cost
  table := ppLookup_print
  printer := ppGenerator
  adjoint := TMAdjoint.uniform_dagger ppGenerator
  base_width := by
    intro m L
    unfold ppBase ppBudget
    nlinarith
  state_width := by
    intro L
    unfold ppBudget
    omega
  init := ppLookup_init
  current := ppLookup_current
  next := ppLookup_next
  previous := ppProbability_prefix
  error := positiveLoadedProbability_bound
  accurate := positiveLoadedProbability_accurate
  total := positiveLoadedProbability_total
}

/-! A single binary circuit for all predictions. Its step t uses the bit at t to
advance the state, while the reported probability reads the incoming state only.
All the outgoing states are already on the Boolean tape. Exposing their first
bits avoids a second sweep, and avoids copying the long list at each step. -/
set_option maxHeartbeats 780000
namespace PrefixSweep

open BinaryMap (foldFee)
variable {F : ∀ q, BinaryMap (f q) (g q)} {P : BinaryMap n m} {x : Bits n}

def history (P : BinaryMap n m) (D : ℕ → BinaryMap (n+m) m)
    (hk : ∀ j, (D j).count ≤ k) (ht : 0<t) (ha : 0<a) (hw : a≤m) :
    BinaryMap n (t*a) where
  count := (P.fold D k t hk).count
  rows := (P.fold D k t hk).rows
  safe := (P.fold D k t hk).safe
  out := interleave a (fun i => P.foldOut k (i+1))
  pos := Nat.mul_pos ht ha
  ready := by
    apply interleave_safe
    intro i hi j hj
    have hl := P.foldOut_ready k (i+1) j (hj.trans_le hw)
    change _ < n+(P.count+foldFee k m*t)
    rw [← Nat.add_assoc]
    exact hl.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _)

theorem history_run {D : ℕ → BinaryMap (n+m) m} {u : ℕ → Bits m} {y : Fin t → Bits a}
    (hk : ∀ j, (D j).count ≤ k) (ht : 0<t) (ha : 0<a) (hw : a≤m)
    (hp : ComputesBits P x (u 0))
    (hd : ∀ i<t, ComputesBits (D i) (join x (u i)) (u (i+1)))
    (hy : ∀ (i : Fin t) (j : Fin a), u (i.val+1) ⟨j.val,j.isLt.trans_le hw⟩ = y i j) :
    ComputesBits (history P D hk ht ha hw) x (pack y) := by
  intro v hv hs i
  obtain ⟨⟨j,r⟩,rfl⟩ := (finProdFinEquiv : Fin t × Fin a ≃ Fin _).surjective i
  have hh := BinaryMap.fold_run hk hp hd hv hs (j.val+1) j.isLt
  change v (interleave a (fun i => P.foldOut k (i+1)) (r.val+a*j.val)) = _
  rw [Nat.add_comm,interleave_position _ _ _ r.isLt,SchurCode.pack_bit]
  exact (hh ⟨r.val,r.isLt.trans_le hw⟩).trans (hy j r)

theorem history_print {D : ∀ q, ℕ → BinaryMap (f q+g q) (g q)}
    (hp : BinaryPrinted F) (hn : Fast f) (hm : Fast g) (hk : Fast l) (ht : Fast h) (ha : Fast e)
    (hb : ∀ q i, (D q i).count ≤ l q) (hu : ∀ q, 0<h q) (hv : ∀ q, 0<e q)
    (hw : ∀ q, e q ≤ g q) (hd : BinaryPrinted (fun q : ℕ => D q.unpair.1 q.unpair.2)) :
    BinaryPrinted (fun q => history (F q) (D q) (hb q) (hu q) (hv q) (hw q)) := by
  have hs := BinaryPrinted.fold (D:=D) hp hn hm hk ht hb hd
  refine ⟨hs.count,hs.rows,?_⟩
  have hq := TMPair.unpair.fst
  apply interleave_fast (B:=fun q i => (F q.unpair.1).foldOut (l q.unpair.1) (i+1)) (ha.comp hq)
  intro i hi
  exact BinaryMap.foldOut_fast (hp.reindex hq) (hn.comp hq) (hm.comp hq) (hk.comp hq)
    (nplus hi (fast_const 1))

abbrev prob (L : ℕ) := 12*L+2
abbrev state (L : ℕ) := prob L+ppWidth L
abbrev feed (m L : ℕ) := ppBase m L+m
abbrev raw (m L : ℕ) := m*positiveRawWidth L+m

theorem state_pos (L : ℕ) : 0<state L := Nat.add_pos_right _ (ppWidth_pos L)
theorem raw_pos (hm : 0<m) (L : ℕ) : 0<m*positiveRawWidth L := Nat.mul_pos hm (by
  unfold positiveRawWidth; omega)

def load (hm : 0<m) (L : ℕ) : BinaryMap (raw m L) (feed m L) :=
  ((positiveLoad hm L).comp (BinaryMap.fst (raw_pos hm L) m)).pair
    (BinaryMap.snd _ hm)

def bitAt (i : Fin m) : BinaryMap m 1 :=
  BinaryMap.slice (Nat.succ_pos 0) i.val i.isLt

theorem bitAt_run (i : Fin m) (z : Bits m) : ComputesBits (bitAt i) z (code (z i)) := by
  apply ComputesBits.wiring
  intro j
  have he : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
  exact congrArg z (Fin.ext (show i.val+j.val=i.val by rw [he,Nat.add_zero]))

def step (i : Fin m) (L : ℕ) : BinaryMap (feed m L+state L) (state L) :=
  let hm := Nat.zero_lt_of_lt i.isLt
  let left := BinaryMap.fst (Nat.add_pos_right (ppBase m L) hm) (state L)
  let base := (BinaryMap.fst (ppBase_pos hm L) m).comp left
  let clock := (BinaryMap.snd (prob L) (ppWidth_pos L)).comp
    (BinaryMap.snd (feed m L) (state_pos L))
  let bit := (bitAt i).comp ((BinaryMap.snd (ppBase m L) hm).comp left)
  ((ppJudge i L).comp (base.pair clock)).pair ((ppNext i L).comp (base.pair (clock.pair bit)))

def predictions (s : Lists m n) (L : ℕ) (z : Bits m) (i : Fin m) :=
  code (positiveLoadedProbability L s z i)

def record (s : Lists m n) (L : ℕ) (z : Bits m) : ℕ → Bits (state L)
  | 0 => join (zeros (prob L)) (ppLeft s L z 0)
  | i+1 => join (if h : i<m then predictions s L z ⟨i,h⟩ else zeros (prob L))
      (ppLeft s L z (i+1))

theorem step_run (s : Lists m n) (L : ℕ) (z : Bits m) (i : Fin m) :
    ComputesBits (step i L) (join (join (psLoaded s L) z) (record s L z i.val))
      (record s L z (i.val+1)) := by
  have hm := Nat.zero_lt_of_lt i.isLt
  have hr := ComputesBits.fst (Nat.add_pos_right (ppBase m L) hm) (join (psLoaded s L) z)
    (record s L z i.val)
  have hb := (ComputesBits.fst (ppBase_pos hm L) (psLoaded s L) z).comp hr
  have hc : ComputesBits (BinaryMap.snd (prob L) (ppWidth_pos L)) (record s L z i.val)
      (ppLeft s L z i.val) := by
    cases i.val <;> exact ComputesBits.snd (ppWidth_pos L) _ _
  have ht := hc.comp (ComputesBits.snd (state_pos L) (join (psLoaded s L) z) _)
  have hi := (bitAt_run i z).comp ((ComputesBits.snd hm (psLoaded s L) z).comp hr)
  rw [record,dif_pos i.isLt]
  exact ((ppJudge_run s L z i).comp (hb.pair ht)).pair
    ((ppNext_run s L z i).comp (hb.pair (ht.pair hi)))

theorem step_count (i : Fin m) (L : ℕ) : (step i L).count ≤ 2*ppFee L := by
  change 0+(ppJudge i L).count+(0+(ppNext i L).count) ≤ _
  rw [Nat.zero_add,Nat.zero_add,two_mul]
  exact Nat.add_le_add (ppJudge_count i L) (ppNext_count i L)

def indexAt (hm : 0<m) (j : ℕ) : Fin m := ⟨j%m,Nat.mod_lt j hm⟩

theorem indexAt_val (hm : 0<m) (i : Fin m) : indexAt hm i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

def machine (hm : 0<m) (L : ℕ) : BinaryMap (raw m L) (m*prob L) :=
  let P := positiveZeros (feed m L) (state_pos L)
  let D := fun j => step (indexAt hm j) L
  (history P D (fun j => step_count (indexAt hm j) L) hm
    (Nat.succ_pos (12*L+1)) (Nat.le_add_right _ _)).comp (load hm L)

theorem machine_run (hm : 0<m) (s : Lists m n) (L : ℕ) (z : Bits m) :
    ComputesBits (machine hm L) (join (positiveInputBits (encoded s L)) z)
      (pack (predictions s L z)) := by
  have ha := (positiveLoad_run hm L s).comp
    (ComputesBits.fst (raw_pos hm L) (positiveInputBits (encoded s L)) z)
  have hb := ha.pair (ComputesBits.snd hm (positiveInputBits (encoded s L)) z)
  have h₀ : record s L z 0 = zeros (state L) := by
    rw [record,ppLeft_initial]
    funext i
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin (prob L) ⊕ Fin (ppWidth L) ≃ Fin _).surjective i
    cases j with
    | inl j => exact join_left (zeros (prob L)) (zeros (ppWidth L)) j
    | inr j => exact join_right (zeros (prob L)) (zeros (ppWidth L)) j
  have hp : ComputesBits (positiveZeros (feed m L) (state_pos L))
      (join (psLoaded s L) z) (record s L z 0) := by
    rw [h₀]
    exact positiveZeros_run _ _ (fun _ => rfl)
  refine (history_run (u:=record s L z) (y:=predictions s L z)
    (D:=fun j => step (indexAt hm j) L) (fun j => step_count (indexAt hm j) L)
    hm (Nat.succ_pos (12*L+1)) (Nat.le_add_right _ _) hp ?_ ?_).comp hb
  · intro i hi
    rw [show indexAt hm i = (⟨i,hi⟩ : Fin m) from indexAt_val hm ⟨i,hi⟩]
    exact step_run s L z ⟨i,hi⟩
  · intro i j
    rw [record,dif_pos i.isLt]
    exact join_left (predictions s L z i) (ppLeft s L z (i.val+1)) j

theorem fee_fast (hl : Fast l) : Fast (fun q => ppFee (l q)) := by
  have h := nplus (positiveLanes_fast hl) (poPrecision_fast hl)
  exact nplus (nprod (fast_const 170000000) (npow (nplus (nplus h hl) (fast_const 1)) 8))
    (nprod (fast_const 170000024) (npow (nplus h (fast_const 1)) 8))

theorem prob_fast (hl : Fast l) : Fast (fun q => prob (l q)) :=
  nplus (nprod (fast_const 12) hl) (fast_const 2)

theorem state_fast (hl : Fast l) : Fast (fun q => state (l q)) :=
  nplus (prob_fast hl) (ppWidth_fast hl)

theorem feed_fast (hf : Fast f) (hl : Fast l) : Fast (fun q => feed (f q) (l q)) :=
  nplus (ppBase_fast hf hl) hf

theorem raw_fast (hf : Fast f) (hl : Fast l) : Fast (fun q => raw (f q) (l q)) :=
  nplus (positiveInputWidth_fast hf hl) hf

theorem load_print (hf : Fast f) (hl : A2TM.Small l) (hm : ∀ q, 0<f q) :
    BinaryPrinted (fun q => load (hm q) (l q)) := by
  have hi := positiveInputWidth_fast hf hl.binary
  have hr := nplus hi hf
  have hb := BinaryPrinted.fst (fun q => raw_pos (hm q) (l q)) f
  exact ((positiveLoad_print hf hl hm).comp hb hr hi).pair
    (BinaryPrinted.snd hi hm) hr (ppBase_fast hf hl.binary)

theorem step_print (hf : Fast f) (hl : Fast l) (hg : Fast g) (hm : ∀ q, 0<f q) :
    BinaryPrinted (fun q => step (indexAt (hm q) (g q)) (l q)) := by
  let J := fun q => indexAt (hm q) (g q)
  have hj : Fast (fun q => (J q).val) := TMDiv.nat_mod.comp (hg.pair hf)
  have hb := ppBase_fast hf hl
  have hw := ppWidth_fast hl
  have hx := feed_fast hf hl
  have hs := state_fast hl
  have ht := nplus hx hs
  have hleft := BinaryPrinted.fst (fun q => Nat.add_pos_right (ppBase (f q) (l q)) (hm q))
    (fun q => state (l q))
  have hbase := (BinaryPrinted.fst (fun q => ppBase_pos (hm q) (l q)) f).comp hleft ht hx
  have hclock := (BinaryPrinted.snd (prob_fast hl) (fun q => ppWidth_pos (l q))).comp
    (BinaryPrinted.snd hx (fun q => state_pos (l q))) ht hs
  have hbit : BinaryPrinted (fun q => bitAt (J q)) :=
    BinaryPrinted.slice (fun _ => Nat.succ_pos 0) (fun q => (J q).isLt) hj
  have hread := hbit.comp ((BinaryPrinted.snd hb hm).comp hleft ht hx) ht hf
  have hcur := (ppJudge_print (i':=J) hf hl hj).comp (hbase.pair hclock ht hb) ht
    (ppRegister_fast hf hl)
  have hnext := (ppNext_print (i':=J) hf hl hj).comp
    (hbase.pair (hclock.pair hread ht hw) ht hb) ht (ppFrame_fast hf hl)
  exact hcur.pair hnext ht (prob_fast hl)

theorem machine_print (hf : Fast f) (hl : A2TM.Small l) (hm : ∀ q, 0<f q) :
    BinaryPrinted (fun q => machine (hm q) (l q)) := by
  have hq := TMPair.unpair.fst
  have he := feed_fast hf hl.binary
  have hp := positiveZeros_print he (fun q => state_pos (l q))
  have hd := step_print (hf.comp hq) (hl.binary.comp hq) TMPair.unpair.snd (fun q => hm q.unpair.1)
  have ht := history_print (D:=fun q j => step (indexAt (hm q) j) (l q))
    hp he (state_fast hl.binary) (nprod (fast_const 2) (fee_fast hl.binary))
    hf (prob_fast hl.binary) (fun q j => step_count (indexAt (hm q) j) (l q))
    hm (fun q => Nat.succ_pos (12*l q+1)) (fun _ => Nat.le_add_right _ _) hd
  exact ht.comp (load_print hf hl hm) (raw_fast hf hl.binary) he

theorem machine_fast (hf : Fast f) (hl : A2TM.Small l) (hm : ∀ q, 0<f q) :
    PPFast (fun q => ppTable (machine (hm q) (l q))) :=
  ⟨raw_fast hf hl.binary,nprod hf (prob_fast hl.binary),machine_print hf hl hm⟩

theorem machine_resource (hm : 0<m) (L : ℕ) :
    12*(machine hm L).count + m*prob L ≤ m*ppBudget L ∧
    raw m L + m*prob L + (machine hm L).count + 3 ≤ m*ppBudget L := by
  have hn : (machine hm L).count = (positiveLoad hm L).count + 0 +
      (2+foldFee (2*ppFee L) (state L)*m) := by
    exact congrArg (fun b => b+0+(2+foldFee (2*ppFee L) (state L)*m))
      (Nat.zero_add (positiveLoad hm L).count)
  have hh := positiveLoad_bound hm L
  rw [hn]
  unfold foldFee state prob raw ppBudget
  constructor <;> nlinarith

theorem action (hm : 0<m) (s : Lists m n) (L : ℕ) (z : Bits m) :
    PPAction (ppTable (machine hm L)) (join (positiveInputBits (encoded s L)) z)
      (pack (predictions s L z)) (m*ppBudget L) (m*ppBudget L) :=
  ppAction_of (machine_run hm s L z) (machine_resource hm L).1 (machine_resource hm L).2

def bank (m L : ℕ) : Σ w, Circuit w :=
  pvChoice (decide (m=0)) ([] : Circuit 0) (ppTable (machine (le_max_left 1 m) L)).emit

def printer (q : ℕ) := bank q.unpair.1 (Nat.clog 2 q.unpair.2)

theorem printer_uniform :
    Uniform parameters (fun q => (printer q).1) (fun q => (printer q).2) := by
  have hf := TMPair.unpair.fst
  have hg := max_fast (fast_const 1) hf
  have hh := machine_fast hg (ppClog.comp TMPair.unpair.snd) (fun q => le_max_left 1 q.unpair.1)
  exact pvChoice_uniform (nat_eq.comp (hf.pair (fast_const 0)))
    (PositiveConnect.empty_print (fast_const 0)) hh.emit

theorem bank_positive (hm : 0<m) (L : ℕ) :
    bank m L = ⟨(ppTable (machine hm L)).width,(ppTable (machine hm L)).emit⟩ := by
  rw [bank,pvChoice,if_neg (by simp [hm.ne'])]
  have he (a : ℕ) (ha : 0<a) (e : a=m) :
      (⟨(ppTable (machine ha L)).width,(ppTable (machine ha L)).emit⟩ : Σ w, Circuit w) =
        ⟨(ppTable (machine hm L)).width,(ppTable (machine hm L)).emit⟩ := by
    subst a
    rfl
  exact he _ _ (max_eq_right hm)

def Executes (s : Lists m n) (L : ℕ) (z : Bits m) (v : Σ w, Circuit w) : Prop :=
  let x := join (positiveInputBits (encoded s L)) z
  let y := pack (predictions s L z)
  raw m L + m*prob L ≤ v.1 ∧ v.1 ≤ m*ppBudget L ∧
  v.2.length ≤ m*ppBudget L ∧ (dagger v.2).length ≤ m*ppBudget L ∧
  run v.2 (basisPad v.1 x) = basisPad v.1 (join x y) ∧
  run (dagger v.2) (basisPad v.1 (join x y)) = basisPad v.1 x

theorem executes_of (s : Lists m n) (L : ℕ) (z : Bits m) {P : PPTable}
    (hp : PPAction P (join (positiveInputBits (encoded s L)) z)
      (pack (predictions s L z)) (m*ppBudget L) (m*ppBudget L)) :
    Executes s L z ⟨P.width,P.emit⟩ := by
  exact ⟨hp.fit,hp.room,hp.gates,by rw [dagger_cost]; exact hp.gates,hp.forward,hp.inverse⟩

theorem executes (s : Lists m n) (L : ℕ) (z : Bits m) :
    Executes s L z (printer (Nat.pair m (2^L))) := by
  rw [printer,Nat.unpair_pair,Nat.clog_pow _ _ (by decide : 1<2)]
  by_cases hm : 0<m
  · rw [bank_positive hm]
    exact executes_of s L z (action hm s L z)
  · obtain rfl := Nat.eq_zero_of_not_pos hm
    have hz (a b : ℕ) (x : Bits a) (y : Bits b) : basisPad 0 x = basisPad 0 y :=
      congrArg ket (Subsingleton.elim _ _)
    change Executes s L z ⟨0,[]⟩
    refine ⟨by simp [raw], by simp, by simp, by rw [dagger_cost]; simp, ?_, ?_⟩
    · exact hz _ _ _ _
    · exact hz _ _ _ _

/-- The binary arguments are the actual slot count and N = 2^L. One gate
list computes all m probabilities and restores the Boolean tape. Inputs,
prediction bits, output, and the inverse are accounted for together. -/
theorem all_predictions :
    IsPolynomial ppBudget ∧
    Uniform parameters (fun q => (printer q).1) (fun q => (printer q).2) ∧
    Uniform parameters (fun q => (printer q).1) (fun q => dagger (printer q).2) ∧
    ∀ {m n L : ℕ} (s : Lists m n), 32*n≤2^L → ∀ z : Bits m,
      Executes s L z (printer (Nat.pair m (2^L))) ∧
      (printer (Nat.pair m (2^L))).2.length ≤ n*ppBudget L ∧
      ∀ i : Fin m, (∀ y : Bits m, (∀ j : Fin m, j.val < i.val → z j=y j) →
        predictions s L z i = predictions s L y i) ∧
        |val (positiveLoadedProbability L s z i) - COneLaw.cond s (2^L) z i| ≤ ((2:ℝ)^L)⁻¹^12 := by
  refine ⟨ppBudget_cost,printer_uniform,TMAdjoint.uniform_dagger printer_uniform,?_⟩
  intro m n L s hN z
  have h := executes s L z
  refine ⟨h,h.2.2.1.trans (Nat.mul_le_mul_right _ s.le),?_⟩
  intro i
  exact ⟨fun y hy => congrArg BitCircuit.code (ppProbability_prefix s L z y i hy),
    positiveLoadedProbability_bound s hN z i⟩

theorem coherent {X : Type} [Fintype X]
    (s : X → Lists m n) (z : X → Bits m) (c : X → ℂ) (L : ℕ) :
    let u := printer (Nat.pair m (2^L))
    let x (i : X) := join (positiveInputBits (encoded (s i) L)) (z i)
    let y (i : X) := pack (predictions (s i) L (z i))
    let src := ∑ i, c i • basisPad u.1 (x i)
    let dst := ∑ i, c i • basisPad u.1 (join (x i) (y i))
    run u.2 src = dst ∧ run (dagger u.2) dst = src := by
  intro u x y src dst
  suffices h : run u.2 src = dst from ⟨h,undo_action h⟩
  dsimp only [src,dst,u,x,y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,(executes (s i) L (z i)).2.2.2.2.1]

end PrefixSweep

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Multiset Lemma
section

/-! # Lemma 4.4 for all capacities and all errors, with binary triple printers -/
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open LabelConversion (Packed)
open BitCircuit (width code)
open NandCompiler (join ket zeros)
open SchurVariableSlice (Sorted W src dst)
open SchurFront (VariableInput)
open GateBounds hiding bits
open Tableaux (FourierLabel Perm Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open Control GridFlagAux ShuffleLift
open SmallValid (bits)
open SchurControl (carry)
open SchurVariable (R padKey)
open scoped Classical InnerProductSpace
variable {n m N w k t p q a b d i j z : ℕ} {v : ℕ → Bool} {δ : ℝ}
variable {X Y Z : ℕ → ℕ} {A B : DataBank}
variable {l f g e h u o : ℕ → ℕ} {S T : ℕ → ℕ → ℕ} {H G : ℕ → DataBank}
open LabelConversion (digits)
open SchurPad (Digit raw full state)
open DecodeWiring (Slot)
variable {D E : ℕ → ℕ} {J U : ℕ → ℕ → ℕ} {rev : Bool} {P : Pairs n}
open SchurTrim (Label)
open SchurPadBack (amp padded reg plain)
open SchurPadLabel (extend)
variable {F : BlockFlow N} {C : Circuit N} {η : ℝ}
variable {ε : ℝ}

open ShuffleRow (Row Contents)
open Coset (amp symmetric fullJ)
open SchurBack (UnitInput)
variable {ψ : Row n d}

theorem msRetain_nil (hd : 2≤d) (q : ℕ) : msRetain 0 hd q = [] := rfl

theorem msRetain_one_length (hd : 2≤d) (q : ℕ) : (msRetain 1 hd q).length = bits d := by
  change (msPositive (msWord_pos (show 0<1 by decide) hd) q).length = _
  unfold msPositive
  erw [pvTie_length,msCopy_length,SchurControl.length]
  change 1*bits d+0 = bits d
  rw [one_mul,add_zero]

def msSym (μ : Contents n d) : Space (msPairWidth n d) :=
  amp (Coset.Orbit μ) • ∑ x : Coset.Orbit μ, ket (join (msRaw μ.val) (msRaw x.val))

theorem msSaved_eq (ψ : Row n d) :
    msSaved ψ = ∑ μ, ψ μ • msSym μ := by
  simp only [msSaved,SchurControl.store,msFinish,map_sum,map_smul,slot_ket,pack_turn]
  rw [Finset.sum_comm]
  have hx (x : Word n d) :
      (∑ μ : Contents n d, symmetric n (Fin d) (msPacket ψ μ) x •
        ket (Control.pack (flat (digitLength n d) (digitLength n d)) (msRaw x) (msKeys n d μ))) =
      (amp (Coset.Orbit (Coset.sort x))*ψ (Coset.sort x)) •
        ket (join (msRaw (Coset.sort x).val) (msRaw x)) := by
    rw [Finset.sum_eq_single_of_mem (Coset.sort x) (Finset.mem_univ _)]
    · rw [Coset.symmetric_apply,msPacket_val,if_pos rfl]
      rfl
    · intro μ _ hμ
      rw [Coset.symmetric_apply,msPacket_val,if_neg (Ne.symm hμ),mul_zero,zero_smul]
  simp_rw [hx]
  rw [← Fintype.sum_fiberwise Coset.sort]
  simp only [msSym,Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun x _ => ?_
  rw [x.property,mul_comm]

theorem msSaved_single (μ : Contents n d) :
    msSaved (EuclideanSpace.single μ 1) = msSym μ := by
  rw [msSaved_eq,Finset.sum_eq_single_of_mem μ (Finset.mem_univ _)]
  · rw [PiLp.single_apply,if_pos rfl,one_smul]
  · intro ν _ hν
    rw [PiLp.single_apply,if_neg hν,zero_smul]

theorem msStart_single (μ : Contents n d) :
    msStart (EuclideanSpace.single μ 1) = ket (msRaw μ.val) := by
  rw [msStart,Finset.sum_eq_single_of_mem μ (Finset.mem_univ _)]
  · rw [PiLp.single_apply,if_pos rfl,one_smul]
  · intro ν _ hν
    rw [PiLp.single_apply,if_neg hν,zero_smul]

def msCharge (n d q : ℕ) := 10000000004*cosetFrontScale n d (2*q)

theorem msCharge_le (n d q : ℕ) :
    msCharge n d q ≤
      20000000008*(n+2)*(digits d+1)*(digits (n+2)+digits (6*q)+1)^5 := by
  have hm : n≤n+2 := by omega
  have hn : digits n ≤ digits (n+2) := Nat.clog_mono_right 2 (Nat.succ_le_succ hm)
  have hh : digits (2*q) ≤ digits (6*q) := Nat.clog_mono_right 2
    (Nat.succ_le_succ (by omega : 2*q≤6*q))
  have ht := (msCharge_mono n (2*q) (Nat.le_add_right d n)).trans (pvFront_rate n d (2*q))
  have hx : digits n+digits (2*q)+1 ≤ digits (n+2)+digits (6*q)+1 := by omega
  exact (Nat.mul_le_mul_left 10000000004
    (ht.trans (Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hm)) (Nat.pow_le_pow_left hx 5)))).trans_eq
    (by ring)

set_option maxHeartbeats 100000 in
theorem msCharge_rate_of (C : ℕ) (f : ℕ → ℕ → ℕ → ℕ)
    (hz0 : ∀ d q, f 0 d q = 0)
    (hf : ∀ n d q, f n d q ≤ C*(n+2)*(digits d+1)*(digits (n+2)+digits (6*q)+1)^5) :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n d q : ℕ, ∀ δ : ℝ, 2≤d → 0<δ → δ≤1/10 →
      q=⌈1/δ⌉₊ → (f n d q:ℝ) ≤
        K*(n:ℝ)*GateBounds.bits d*Real.log (((n:ℝ)+2)/δ)^s := by
  obtain ⟨s,K,hK,h⟩ := psClock_combined_rate (ElementarySize.const 0) C 5
  refine ⟨s,3*K,by positivity,?_⟩
  intro n d q ε hd he hu hq
  by_cases hz : n=0
  · subst n
    simp [hz0]
  have h₁ := h (n+2) d q ε (by omega) hd he hu hq
  have hb (a : ℕ) : SmallCycleControl.bits a = LabelConversion.digits a := rfl
  simp only [Nat.mul_zero,Nat.add_zero,hb] at h₁
  have h₂ := (Nat.cast_le (α:=ℝ) |>.mpr (hf n d q)).trans h₁
  rw [Nat.cast_add,Nat.cast_ofNat] at h₂
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (Nat.pos_of_ne_zero hz)
  have hh : 1≤((n:ℝ)+2)/ε := (le_div_iff₀ he).mpr (by linarith)
  have h₃ : K*((n:ℝ)+2) ≤ (3*K)*n :=
    (mul_le_mul_of_nonneg_left (by linarith : (n:ℝ)+2 ≤ 3*n) hK.le).trans_eq (by ring)
  exact h₂.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg _)) (pow_nonneg (Real.log_nonneg hh) _))

set_option maxHeartbeats 85000 in
theorem msCharge_rate :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n d q : ℕ, ∀ δ : ℝ, 2≤d → 0<δ → δ≤1/10 →
      q=⌈1/δ⌉₊ → (msCharge n d q:ℝ) ≤
        K*(n:ℝ)*GateBounds.bits d*Real.log (((n:ℝ)+2)/δ)^s := by
  exact msCharge_rate_of 20000000008 msCharge
    (by intro d q; simp [msCharge,cosetFrontScale]) msCharge_le

open FourierSchur.Uniform (params)

def msMachineWidth (x : pvParameter) := msRetainWidth x.1 (max 2 x.2.1) x.2.2

def msMachine (x : pvParameter) : Circuit (msMachineWidth x) :=
  msRetain x.1 (le_max_left 2 x.2.1) x.2.2

theorem msMachine_uniform : Uniform params msMachineWidth msMachine := by
  apply pvRepack
  exact msRetain_print TMPair.unpair.fst pvD_fast
    (TMPair.unpair.snd.comp TMPair.unpair.snd) pvD_pos

def msRowWidth (x : pvParameter) := msShuffleWidth x.1 (max 2 x.2.1) x.2.2

def msRow (x : pvParameter) : Circuit (msRowWidth x) :=
  msAll x.1 (max 2 x.2.1) x.2.2

theorem msRow_uniform : Uniform params msRowWidth msRow := by
  apply pvRepack
  exact msAll_print TMPair.unpair.fst pvD_fast
    (TMPair.unpair.snd.comp TMPair.unpair.snd) pvD_pos

def msRetained (n d : ℕ) (δ cost : ℝ) (C : Circuit N) :=
  (N:ℝ)+C.length ≤ cost ∧
    ∃ (hi : digitLength n d ≤ N) (ho : msPairWidth n d ≤ N),
      (∀ ψ : Row n d,
        ‖run C (ReachPad hi (msStart ψ)) -
          ReachPad ho (∑ μ, ψ μ • msSym μ)‖ ≤ δ*‖ψ‖ ∧
        ‖run (dagger C) (ReachPad ho (∑ μ, ψ μ • msSym μ)) -
          ReachPad hi (msStart ψ)‖ ≤ δ*‖ψ‖) ∧
      ∀ μ : Contents n d,
        ‖run C (ReachPad hi (ket (msRaw μ.val))) - ReachPad ho (msSym μ)‖ ≤ δ ∧
        ‖run (dagger C) (ReachPad ho (msSym μ)) - ReachPad hi (ket (msRaw μ.val))‖ ≤ δ

def msUnretained (n d : ℕ) (δ cost : ℝ) (C : Circuit N) :=
  (N:ℝ)+C.length ≤ cost ∧
    ∃ hi : digitLength n d ≤ N, ∀ ψ : Row n d,
      ‖run C (ReachPad hi (msStart ψ)) - ReachPad hi (msFinish ψ)‖ ≤ δ*‖ψ‖ ∧
      ‖run (dagger C) (ReachPad hi (msFinish ψ)) - ReachPad hi (msStart ψ)‖ ≤ δ*‖ψ‖

theorem msAt (hd : 2≤d) (hq : 0<q) (he : 1/(q:ℝ)≤δ)
    {cost : ℝ} (hc : (msCharge n d q : ℝ) ≤ cost) :
    msRetained n d δ cost (msMachine (n,d,q)) ∧
      msUnretained n d δ cost (msRow (n,d,q)) := by
  have h : ∀ a (ha : 2≤a), a=d →
      msRetained n d δ cost (msRetain n ha q) ∧
      msUnretained n d δ cost (msAll n a q) := by
    intro a ha heq
    subst a
    have hr (ψ : Row n d) := And.intro
      ((msRetain_run ha hq ψ).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)))
      ((msRetain_reverse ha hq ψ).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)))
    refine ⟨⟨?_,msRetainIn n d q,msRetainOut n d q,?_,?_⟩,
      ⟨?_,msAll_fit n d q,?_⟩⟩
    · rw [← Nat.cast_add]
      exact (Nat.cast_le.mpr (msRetain_bound n ha q)).trans hc
    · intro ψ
      rw [← msSaved_eq]
      exact hr ψ
    · intro μ
      have hh := hr (EuclideanSpace.single μ 1)
      rw [msStart_single,msSaved_single,PiLp.norm_single,norm_one,mul_one] at hh
      exact hh
    · rw [← Nat.cast_add]
      have hh : msShuffleWidth n d q + (msAll n d q).length ≤ msCharge n d q :=
        (msAll_bound n ha q).trans (Nat.mul_le_mul_right _ (by decide))
      exact (Nat.cast_le.mpr hh).trans hc
    · intro ψ
      exact ⟨(msAll_run ha hq ψ).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)),
        (msAll_reverse ha hq ψ).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩
  exact h _ (le_max_left 2 d) (max_eq_right hd)

theorem msLemma44 :
    Uniform params msMachineWidth msMachine ∧
    Uniform params msMachineWidth (fun x => dagger (msMachine x)) ∧
    Uniform params msRowWidth msRow ∧
    Uniform params msRowWidth (fun x => dagger (msRow x)) ∧
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n d : ℕ, ∀ δ : ℝ, 2≤d → 0<δ → δ≤1/10 →
      let cost := K*(n:ℝ)*GateBounds.bits d*Real.log (((n:ℝ)+2)/δ)^s
      msRetained n d δ cost (msMachine (n,d,⌈1/δ⌉₊)) ∧
      msUnretained n d δ cost (msRow (n,d,⌈1/δ⌉₊)) := by
  obtain ⟨s,K,hK,h⟩ := msCharge_rate
  refine ⟨msMachine_uniform,TMAdjoint.uniform_dagger msMachine_uniform,
    msRow_uniform,TMAdjoint.uniform_dagger msRow_uniform,s,K,hK,?_⟩
  intro n d ε hd he hu
  obtain ⟨hq,hq'⟩ := pvAccuracy he hu
  exact msAt hd (by omega) hq' (h n d _ ε hd he hu rfl)

/-- The retained register is itself a norm-preserving image of arbitrary
superpositions of sorted inputs, including the empty word. -/
theorem msSaved_norm (ψ : Row n d) : ‖msSaved ψ‖ = ‖ψ‖ := by
  let E := fun x : Word n d => join (msRaw (Coset.sort x).val) (msRaw x)
  have hE : Function.Injective E := by
    intro x y e
    have he : msRaw x = msRaw y := by
      funext j
      exact (NandCompiler.join_right (msRaw (Coset.sort x).val) (msRaw x) j).symm.trans ((congrFun e
        (NandCompiler.right (digitLength n d) (digitLength n d) j)).trans
        (NandCompiler.join_right (msRaw (Coset.sort y).val) (msRaw y) j))
    exact congrArg Packed.data (BitCircuit.Encoding.inj he)
  have hh : msSaved ψ = ∑ x, symmetric n (Fin d) ψ x • ket (E x) := by
    rw [msSaved_eq,← Fintype.sum_fiberwise Coset.sort
      (fun x => symmetric n (Fin d) ψ x • ket (E x))]
    simp only [msSym,Finset.smul_sum,smul_smul]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [E,Coset.symmetric_apply,x.property,mul_comm]
    have eh := congrArg (fun μ : Coset.Sorted n (Fin d) => Coset.amp (Coset.Orbit μ)) x.property
    rw [show Coset.amp (Coset.Orbit (Coset.sort x.val)) = Coset.amp (Coset.Orbit μ) from eh]
  rw [hh]
  exact (ShuffleLift.norm_basis E hE (fun x => symmetric n (Fin d) ψ x)).trans
    ((symmetric n (Fin d)).norm_map ψ)

theorem msSym_norm (μ : Contents n d) : ‖msSym μ‖ = 1 := by
  rw [← msSaved_single,msSaved_norm,PiLp.norm_single,norm_one]

end FourierSchur.SmallUniform

end
end

-- Main Horner Compact Device
section

/-! Binary-keyed clean compact shear and adjoint for every exponent above ω. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.MainHorner.Device.Compact

open Model Model.Generation EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
open ElementarySize (IsPolynomial)
open ShearGatesBudget (parameter)
open MainTensor (scale_one scale_dim cutoff cutoff_large cutoff_two cutoff_small scale_accuracy
  counts countSpan reverse_error)
open TensorCall (Sample controlled)
open DigitalPulse.Edge
open DigitalPulse.Edge.Binary (matrix result)
open OriginalAlphabet.Hot.Actual (pair_nat)
open scoped Classical ShearGatesPhysical

variable {L a p d q N : ℕ} {τ : ℝ} {l f u r g : ℕ → ℕ}

def product (hτ : Rank.omega < τ) : MainSpace.Family τ :=
  Classical.choice (MainSpace.uniform_product hτ)

variable (F : MainSpace.Family τ)

def wires (x : ℕ) :=
  MainHorner.Compact.shearWidth F mdDriver (dim_pos x) (bits_pos x)
    (cutoff_two (dim x) (goal x)) (len x) (frac x)

def gates (x : ℕ) : Circuit (wires F x) :=
  MainHorner.Compact.shear F mdDriver (dim_pos x) (bits_pos x)
    (cutoff_two (dim x) (goal x)) (len x) (frac x)

theorem generated :
    Uniform parameters (wires F) (gates F) ∧
    Uniform parameters (wires F) (fun x => dagger (gates F x)) := by
  have hs := TMPair.unpair.snd
  have ht := TMPair.unpair.comp hs
  have hu := TMPair.unpair.comp ht.snd
  have hv := TMPair.unpair.comp hu.snd
  have ha : Fast dim := max_fast (fast_const 2) ht.fst
  have hp : Fast bits := max_fast (fast_const 1) hu.fst
  have hd : Fast frac := PositiveFixed.min_fast hv.fst hp
  have hq : Fast goal := hv.snd
  have H : Uniform parameters (wires F) (gates F) :=
    MainHorner.Compact.shear_binary F mdDriver (l:=len) TMPair.unpair.fst ha hp
      (cutoff_small ha hq) hd dim_pos bits_pos (fun x => cutoff_two (dim x) (goal x))
      (fun x => fit (dim_pos x) (goal x)) frac_le
  exact ⟨H,TMAdjoint.uniform_dagger H⟩

theorem controlled_print :
    Uniform parameters (fun x => wires F x + wires F x) (fun x => Echo.twin (gates F x)) ∧
    Uniform parameters (fun x => wires F x + wires F x+1)
      (fun x => Echo.Local.trigger (gates F x)) ∧
    Uniform parameters (fun x => wires F x + wires F x+1)
      (fun x => dagger (Echo.Local.trigger (gates F x))) ∧
    ∀ x, PulseSparsePlace.Controls (Echo.twin (gates F x)) (Echo.Local.trigger (gates F x)) ∧
      (Echo.twin (gates F x)).length = 2*(gates F x).length ∧
      (Echo.Local.trigger (gates F x)).length ≤ 30*(gates F x).length :=
  Echo.Local.compiler (generated F).1

attribute [local irreducible] len dim bits frac goal cutoff mdDriver
theorem exact_request (x : ℕ) (hl : len x ≤ (dim x)^2)
    (hq : 0 < goal x) :
    Correct (len x) (dim x) (bits x) (frac x) (goal x) (gates F x) := by
  refine MainHorner.Device.correct_of_action (gates F x) _ ?_ (scale_accuracy (dim x) hq)
  intro hL ha
  unfold gates
  exact MainHorner.Compact.shear_ok F mdDriver ha (bits_pos x)
    (cutoff_two (dim x) (goal x)) (frac x) hl (by norm_num : (0:ℝ) ≤ 1)
    (scale_one (dim x) (goal x)) (scale_dim (dim x) (goal x))
    (cutoff_large (dim x) (goal x))

theorem charge (hτ : Rank.omega < τ) :
    ∃ P, IsPolynomial P ∧ ∀ x, len x ≤ (dim x)^2 →
      Charged τ P (dim x) (bits x) (goal x) (gates F x) := by
  obtain ⟨P,hP,h⟩ := MainHorner.Compact.shear_cost F mdDriver hτ
  refine ⟨P,hP,fun x hl => ?_⟩
  have hc := h (dim x) (bits x) (cutoff (dim x) (goal x)) (len x) (frac x)
    (dim_pos x) (bits_pos x) (cutoff_two (dim x) (goal x)) hl
    (frac_le x) (fit (dim_pos x) (goal x))
  unfold Charged
  rw [dagger_cost]
  exact ⟨hc,hc⟩

theorem wire_bound :
    ∃ Q, IsPolynomial Q ∧ ∀ x, len x ≤ (dim x)^2 →
      wires F x ≤ (dim x)^2 * Q (parameter (dim x) (bits x) (cutoff (dim x) (goal x))) := by
  obtain ⟨Q,hQ,h⟩ := MainHorner.Compact.shear_width_cost F mdDriver
  refine ⟨Q,hQ,fun x hl => ?_⟩
  exact h (dim x) (bits x) (cutoff (dim x) (goal x)) (len x) (frac x)
    (dim_pos x) (bits_pos x) (cutoff_two (dim x) (goal x)) hl
    (frac_le x) (fit (dim_pos x) (goal x))

theorem physical_for (hτ : Rank.omega < τ) :
    ∃ P Q, IsPolynomial P ∧ IsPolynomial Q ∧ Uniform parameters (wires F) (gates F) ∧
      Uniform parameters (wires F) (fun x => dagger (gates F x)) ∧
      ∀ L a p d q, 0 < L → L ≤ a^2 → 2 ≤ a → 0 < p → d ≤ p → 0 < q →
        let C := gates F (key L a p d q)
        Correct L a p d q C ∧ Charged τ P a p q C ∧
        wires F (key L a p d q) ≤ a^2 * Q (parameter a p (cutoff a q)) := by
  obtain ⟨P,hP,h⟩ := charge F hτ
  obtain ⟨Q,hQ,hw⟩ := wire_bound F
  obtain ⟨hf,hr⟩ := generated F
  refine ⟨P,Q,hP,hQ,hf,hr,?_⟩
  intro L a p d q _ hl ha hp hd hq
  obtain ⟨e₁,e₂,e₃,e₄,e₅⟩ := unpack L ha hp hd q
  have deliver (x : ℕ) (j : len x = L) (i : dim x = a) (b : bits x = p)
      (k : frac x = d) (m : goal x = q) :
      Correct L a p d q (gates F x) ∧ Charged τ P a p q (gates F x) ∧
      wires F x ≤ a^2 * Q (parameter a p (cutoff a q)) := by
    subst L a p d q
    exact ⟨exact_request F x hl hq,h x hl,hw x hl⟩
  exact deliver _ e₁ e₂ e₃ e₄ e₅

theorem physical_shear (hτ : Rank.omega < τ) :
    ∃ P Q, IsPolynomial P ∧ IsPolynomial Q ∧
      Uniform parameters (wires (product hτ)) (gates (product hτ)) ∧
      Uniform parameters (wires (product hτ)) (fun x => dagger (gates (product hτ) x)) ∧
      ∀ L a p d q, 0 < L → L ≤ a^2 → 2 ≤ a → 0 < p → d ≤ p → 0 < q →
        let C := gates (product hτ) (key L a p d q)
        Correct L a p d q C ∧ Charged τ P a p q C ∧
        wires (product hτ) (key L a p d q) ≤ a^2 * Q (parameter a p (cutoff a q)) :=
  physical_for (product hτ) hτ

end FourierSchur.MainHorner.Device.Compact

end
end
