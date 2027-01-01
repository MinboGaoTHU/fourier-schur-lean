import Reference.Uniformity.PositiveVariableMiddleFigureOrder
import Reference.Uniformity.RefinementMap
import Reference.Uniformity.PositiveElementaryValues
import Reference.SchurTransform.SmallAlphabet
import Reference.Uniformity.PositiveLoad
import Reference.PulseGeneration.BookPromisePrice
import Reference.MatrixMultiplication.Device
import Reference.MatrixMultiplication.Supplied
import Reference.Workspace.Rate

-- Small Uniform Chronology Positive Prefix Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    BinaryPrinted (fun q => ppPick (i' q) (l q)) := by sorry

theorem ppJoint_print (hf : Fast f) (hl : Fast l) (hi : Fast (fun q => (i' q).val)) :
    BinaryPrinted (fun q => ppJoint (i' q) (l q)) := by sorry

theorem ppJudge_print (hf : Fast f) (hl : Fast l) (hi : Fast (fun q => (i' q).val)) :
    BinaryPrinted (fun q => ppJudge (i' q) (l q)) := by sorry

theorem ppExtend_print (hf : Fast f) (hl : Fast l) (hi : Fast (fun q => (i' q).val)) :
    BinaryPrinted (fun q => ppExtend (i' q) (l q)) := by sorry

theorem ppNext_print (hf : Fast f) (hl : Fast l) (hi : Fast (fun q => (i' q).val)) :
    BinaryPrinted (fun q => ppNext (i' q) (l q)) := by sorry

def ppFee (L : ℕ) :=
  170000000*(positiveLanes L+precision L+L+1)^8 +
    170000024*(positiveLanes L+precision L+1)^8

def ppBudget (L : ℕ) :=
  100*(ppFee L+positiveLoadFee L+positiveLoadedWidth L+ppWidth L+positiveRawWidth L+12*L+10)

theorem ppFee_cost : IsPolynomial ppFee := by sorry

theorem ppBudget_cost : IsPolynomial ppBudget := by sorry

theorem ppJudge_count (i : Fin m) (L : ℕ) : (ppJudge i L).count ≤ ppFee L := by sorry

theorem ppNext_count (i : Fin m) (L : ℕ) : (ppNext i L).count ≤ ppFee L := by sorry

theorem ppPrepare_count (hm : 0<m) (L : ℕ) :
    (ppPrepare hm L).count ≤ m*positiveLoadFee L+2 := by sorry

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
    PPFast (fun q => if v q then P q else Q q) := by sorry

def PPTable.width (P : PPTable) := P.input+P.output+P.map.count+3
def PPTable.emit (P : PPTable) : Circuit P.width := mapEmit P.map le_rfl

theorem PPFast.width (hp : PPFast P) :
    Fast (fun q => (P q).width) := by sorry

theorem PPFast.emit (hp : PPFast P) :
    Uniform parameters (fun q => (P q).width) (fun q => (P q).emit) := by sorry

def ppZero (L : ℕ) : BinaryMap (0*positiveRawWidth L) (ppRegister 0 L) :=
  positiveZeros _ (Nat.add_pos_right _ (ppWidth_pos L))

theorem ppZero_run (s : Lists 0 n) (L : ℕ) (z : Bits 0) :
    ComputesBits (ppZero L) (positiveInputBits (encoded s L))
      (join (psLoaded s L) (ppLeft s L z 0)) := by sorry

def ppSlot (m j : ℕ) : Fin (m+1) := ⟨j%(m+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

@[simp] theorem ppSlot_val (i : Fin (m+1)) : ppSlot m i.val = i := by sorry

def ppPositive (m L phase j : ℕ) :=
  if decide (phase=0) then ppTable (ppPrepare (Nat.succ_pos m) L)
  else if decide (phase=1) then ppTable (ppJudge (ppSlot m j) L)
  else ppTable (ppNext (ppSlot m j) L)

def ppCommand (m L phase j : ℕ) :=
  if decide (m=0) then ppTable (ppZero L) else ppPositive (m-1) L phase j

theorem ppPositive_print (hf : Fast f) (hl : A2TM.Small l) (he : Fast e) (hg : Fast g) :
    PPFast (fun q => ppPositive (f q) (l q) (e q) (g q)) := by sorry

theorem ppCommand_print (hf : Fast f) (hl : A2TM.Small l) (he : Fast e) (hg : Fast g) :
    PPFast (fun q => ppCommand (f q) (l q) (e q) (g q)) := by sorry

def ppKey (m L phase j : ℕ) :=
  Nat.pair (Nat.pair m (2^L)) (Nat.pair phase j)

def ppLookup (q : ℕ) :=
  ppCommand q.unpair.1.unpair.1 (Nat.clog 2 q.unpair.1.unpair.2)
    q.unpair.2.unpair.1 q.unpair.2.unpair.2

theorem ppClog : A2TM.Small (Nat.clog 2) := by sorry

@[simp] theorem ppLookup_key (m L phase j : ℕ) :
    ppLookup (ppKey m L phase j) = ppCommand m L phase j := by sorry

theorem ppLookup_print : PPFast ppLookup := by sorry

theorem ppGenerator : Uniform parameters (fun q => (ppLookup q).width)
    (fun q => (ppLookup q).emit) := by sorry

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
    (hw : n+m+F.count+3≤W) : PPAction (ppTable F) x y s W := by sorry

theorem ppInit_fee (m L c : ℕ) (hc : c≤m*positiveLoadFee L+2) :
    12*c + ppRegister m L ≤ (m+1)*ppBudget L ∧
    m*positiveRawWidth L + ppRegister m L+c+3 ≤ (m+1)*ppBudget L := by sorry

theorem ppJudge_fee (m L c : ℕ) (hc : c≤ppFee L) :
    12*c + (12*L+2) ≤ ppBudget L ∧
    ppRegister m L + (12*L+2)+c+3 ≤ (m+1)*ppBudget L := by sorry

theorem ppNext_fee (m L c : ℕ) (hc : c≤ppFee L) :
    12*c + ppWidth L ≤ ppBudget L ∧
    ppFrame m L + ppWidth L+c+3 ≤ (m+1)*ppBudget L := by sorry

theorem ppLookup_init (s : Lists m n) (L : ℕ) (z : Bits m) :
    PPAction (ppLookup (ppKey m L 0 0)) (positiveInputBits (encoded s L))
      (join (psLoaded s L) (ppLeft s L z 0)) ((m+1)*ppBudget L) ((m+1)*ppBudget L) := by sorry

theorem ppLookup_current (s : Lists m n) (L : ℕ) (z : Bits m) (i : Fin m) :
    PPAction (ppLookup (ppKey m L 1 i.val)) (join (psLoaded s L) (ppLeft s L z i.val))
      (code (positiveLoadedProbability L s z i)) (ppBudget L) ((m+1)*ppBudget L) := by sorry

theorem ppLookup_next (s : Lists m n) (L : ℕ) (z : Bits m) (i : Fin m) :
    PPAction (ppLookup (ppKey m L 2 i.val))
      (join (psLoaded s L) (join (ppLeft s L z i.val) (code (z i))))
      (ppLeft s L z (i.val+1)) (ppBudget L) ((m+1)*ppBudget L) := by sorry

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

theorem uniform_C_2 : PrefixAlgorithm ppLookup ppBudget := by sorry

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
    ComputesBits (history P D hk ht ha hw) x (pack y) := by sorry

theorem history_print {D : ∀ q, ℕ → BinaryMap (f q+g q) (g q)}
    (hp : BinaryPrinted F) (hn : Fast f) (hm : Fast g) (hk : Fast l) (ht : Fast h) (ha : Fast e)
    (hb : ∀ q i, (D q i).count ≤ l q) (hu : ∀ q, 0<h q) (hv : ∀ q, 0<e q)
    (hw : ∀ q, e q ≤ g q) (hd : BinaryPrinted (fun q : ℕ => D q.unpair.1 q.unpair.2)) :
    BinaryPrinted (fun q => history (F q) (D q) (hb q) (hu q) (hv q) (hw q)) := by sorry

abbrev prob (L : ℕ) := 12*L+2
abbrev state (L : ℕ) := prob L+ppWidth L
abbrev feed (m L : ℕ) := ppBase m L+m
abbrev raw (m L : ℕ) := m*positiveRawWidth L+m

theorem state_pos (L : ℕ) : 0<state L := by sorry

theorem raw_pos (hm : 0<m) (L : ℕ) : 0<m*positiveRawWidth L := by sorry

def load (hm : 0<m) (L : ℕ) : BinaryMap (raw m L) (feed m L) :=
  ((positiveLoad hm L).comp (BinaryMap.fst (raw_pos hm L) m)).pair
    (BinaryMap.snd _ hm)

def bitAt (i : Fin m) : BinaryMap m 1 :=
  BinaryMap.slice (Nat.succ_pos 0) i.val i.isLt

theorem bitAt_run (i : Fin m) (z : Bits m) : ComputesBits (bitAt i) z (code (z i)) := by sorry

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
      (record s L z (i.val+1)) := by sorry

theorem step_count (i : Fin m) (L : ℕ) : (step i L).count ≤ 2*ppFee L := by sorry

def indexAt (hm : 0<m) (j : ℕ) : Fin m := ⟨j%m,Nat.mod_lt j hm⟩

theorem indexAt_val (hm : 0<m) (i : Fin m) : indexAt hm i.val = i := by sorry

def machine (hm : 0<m) (L : ℕ) : BinaryMap (raw m L) (m*prob L) :=
  let P := positiveZeros (feed m L) (state_pos L)
  let D := fun j => step (indexAt hm j) L
  (history P D (fun j => step_count (indexAt hm j) L) hm
    (Nat.succ_pos (12*L+1)) (Nat.le_add_right _ _)).comp (load hm L)

theorem machine_run (hm : 0<m) (s : Lists m n) (L : ℕ) (z : Bits m) :
    ComputesBits (machine hm L) (join (positiveInputBits (encoded s L)) z)
      (pack (predictions s L z)) := by sorry

theorem fee_fast (hl : Fast l) : Fast (fun q => ppFee (l q)) := by sorry

theorem prob_fast (hl : Fast l) : Fast (fun q => prob (l q)) := by sorry

theorem state_fast (hl : Fast l) : Fast (fun q => state (l q)) := by sorry

theorem feed_fast (hf : Fast f) (hl : Fast l) : Fast (fun q => feed (f q) (l q)) := by sorry

theorem raw_fast (hf : Fast f) (hl : Fast l) : Fast (fun q => raw (f q) (l q)) := by sorry

theorem load_print (hf : Fast f) (hl : A2TM.Small l) (hm : ∀ q, 0<f q) :
    BinaryPrinted (fun q => load (hm q) (l q)) := by sorry

theorem step_print (hf : Fast f) (hl : Fast l) (hg : Fast g) (hm : ∀ q, 0<f q) :
    BinaryPrinted (fun q => step (indexAt (hm q) (g q)) (l q)) := by sorry

theorem machine_print (hf : Fast f) (hl : A2TM.Small l) (hm : ∀ q, 0<f q) :
    BinaryPrinted (fun q => machine (hm q) (l q)) := by sorry

theorem machine_fast (hf : Fast f) (hl : A2TM.Small l) (hm : ∀ q, 0<f q) :
    PPFast (fun q => ppTable (machine (hm q) (l q))) := by sorry

theorem machine_resource (hm : 0<m) (L : ℕ) :
    12*(machine hm L).count + m*prob L ≤ m*ppBudget L ∧
    raw m L + m*prob L + (machine hm L).count + 3 ≤ m*ppBudget L := by sorry

theorem action (hm : 0<m) (s : Lists m n) (L : ℕ) (z : Bits m) :
    PPAction (ppTable (machine hm L)) (join (positiveInputBits (encoded s L)) z)
      (pack (predictions s L z)) (m*ppBudget L) (m*ppBudget L) := by sorry

def bank (m L : ℕ) : Σ w, Circuit w :=
  pvChoice (decide (m=0)) ([] : Circuit 0) (ppTable (machine (le_max_left 1 m) L)).emit

def printer (q : ℕ) := bank q.unpair.1 (Nat.clog 2 q.unpair.2)

theorem printer_uniform :
    Uniform parameters (fun q => (printer q).1) (fun q => (printer q).2) := by sorry

theorem bank_positive (hm : 0<m) (L : ℕ) :
    bank m L = ⟨(ppTable (machine hm L)).width,(ppTable (machine hm L)).emit⟩ := by sorry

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
    Executes s L z ⟨P.width,P.emit⟩ := by sorry

theorem executes (s : Lists m n) (L : ℕ) (z : Bits m) :
    Executes s L z (printer (Nat.pair m (2^L))) := by sorry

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
        |val (positiveLoadedProbability L s z i) - COneLaw.cond s (2^L) z i| ≤ ((2:ℝ)^L)⁻¹^12 := by sorry

theorem coherent {X : Type} [Fintype X]
    (s : X → Lists m n) (z : X → Bits m) (c : X → ℂ) (L : ℕ) :
    let u := printer (Nat.pair m (2^L))
    let x (i : X) := join (positiveInputBits (encoded (s i) L)) (z i)
    let y (i : X) := pack (predictions (s i) L (z i))
    let src := ∑ i, c i • basisPad u.1 (x i)
    let dst := ∑ i, c i • basisPad u.1 (join (x i) (y i))
    run u.2 src = dst ∧ run (dagger u.2) dst = src := by sorry

end PrefixSweep

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Multiset Lemma
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem msRetain_nil (hd : 2≤d) (q : ℕ) : msRetain 0 hd q = [] := by sorry

theorem msRetain_one_length (hd : 2≤d) (q : ℕ) : (msRetain 1 hd q).length = bits d := by sorry

def msSym (μ : Contents n d) : Space (msPairWidth n d) :=
  amp (Coset.Orbit μ) • ∑ x : Coset.Orbit μ, ket (join (msRaw μ.val) (msRaw x.val))

theorem msSaved_eq (ψ : Row n d) :
    msSaved ψ = ∑ μ, ψ μ • msSym μ := by sorry

theorem msSaved_single (μ : Contents n d) :
    msSaved (EuclideanSpace.single μ 1) = msSym μ := by sorry

theorem msStart_single (μ : Contents n d) :
    msStart (EuclideanSpace.single μ 1) = ket (msRaw μ.val) := by sorry

def msCharge (n d q : ℕ) := 10000000004*cosetFrontScale n d (2*q)

theorem msCharge_le (n d q : ℕ) :
    msCharge n d q ≤
      20000000008*(n+2)*(digits d+1)*(digits (n+2)+digits (6*q)+1)^5 := by sorry

set_option maxHeartbeats 100000 in
theorem msCharge_rate_of (C : ℕ) (f : ℕ → ℕ → ℕ → ℕ)
    (hz0 : ∀ d q, f 0 d q = 0)
    (hf : ∀ n d q, f n d q ≤ C*(n+2)*(digits d+1)*(digits (n+2)+digits (6*q)+1)^5) :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n d q : ℕ, ∀ δ : ℝ, 2≤d → 0<δ → δ≤1/10 →
      q=⌈1/δ⌉₊ → (f n d q:ℝ) ≤
        K*(n:ℝ)*GateBounds.bits d*Real.log (((n:ℝ)+2)/δ)^s := by sorry

set_option maxHeartbeats 85000 in
theorem msCharge_rate :
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n d q : ℕ, ∀ δ : ℝ, 2≤d → 0<δ → δ≤1/10 →
      q=⌈1/δ⌉₊ → (msCharge n d q:ℝ) ≤
        K*(n:ℝ)*GateBounds.bits d*Real.log (((n:ℝ)+2)/δ)^s := by sorry

open FourierSchur.Uniform (params)

def msMachineWidth (x : pvParameter) := msRetainWidth x.1 (max 2 x.2.1) x.2.2

def msMachine (x : pvParameter) : Circuit (msMachineWidth x) :=
  msRetain x.1 (le_max_left 2 x.2.1) x.2.2

theorem msMachine_uniform : Uniform params msMachineWidth msMachine := by sorry

def msRowWidth (x : pvParameter) := msShuffleWidth x.1 (max 2 x.2.1) x.2.2

def msRow (x : pvParameter) : Circuit (msRowWidth x) :=
  msAll x.1 (max 2 x.2.1) x.2.2

theorem msRow_uniform : Uniform params msRowWidth msRow := by sorry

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
      msUnretained n d δ cost (msRow (n,d,q)) := by sorry

theorem msLemma44 :
    Uniform params msMachineWidth msMachine ∧
    Uniform params msMachineWidth (fun x => dagger (msMachine x)) ∧
    Uniform params msRowWidth msRow ∧
    Uniform params msRowWidth (fun x => dagger (msRow x)) ∧
    ∃ s : ℕ, ∃ K : ℝ, 0<K ∧ ∀ n d : ℕ, ∀ δ : ℝ, 2≤d → 0<δ → δ≤1/10 →
      let cost := K*(n:ℝ)*GateBounds.bits d*Real.log (((n:ℝ)+2)/δ)^s
      msRetained n d δ cost (msMachine (n,d,⌈1/δ⌉₊)) ∧
      msUnretained n d δ cost (msRow (n,d,⌈1/δ⌉₊)) := by sorry

/-- The retained register is itself a norm-preserving image of arbitrary
superpositions of sorted inputs, including the empty word. -/
theorem msSaved_norm (ψ : Row n d) : ‖msSaved ψ‖ = ‖ψ‖ := by sorry

theorem msSym_norm (μ : Contents n d) : ‖msSym μ‖ = 1 := by sorry

end FourierSchur.SmallUniform

end
end

-- Main Horner Compact Device
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Uniform parameters (wires F) (fun x => dagger (gates F x)) := by sorry

theorem controlled_print :
    Uniform parameters (fun x => wires F x + wires F x) (fun x => Echo.twin (gates F x)) ∧
    Uniform parameters (fun x => wires F x + wires F x+1)
      (fun x => Echo.Local.trigger (gates F x)) ∧
    Uniform parameters (fun x => wires F x + wires F x+1)
      (fun x => dagger (Echo.Local.trigger (gates F x))) ∧
    ∀ x, PulseSparsePlace.Controls (Echo.twin (gates F x)) (Echo.Local.trigger (gates F x)) ∧
      (Echo.twin (gates F x)).length = 2*(gates F x).length ∧
      (Echo.Local.trigger (gates F x)).length ≤ 30*(gates F x).length := by sorry

attribute [local irreducible] len dim bits frac goal cutoff mdDriver
theorem exact_request (x : ℕ) (hl : len x ≤ (dim x)^2)
    (hq : 0 < goal x) :
    Correct (len x) (dim x) (bits x) (frac x) (goal x) (gates F x) := by sorry

theorem charge (hτ : Rank.omega < τ) :
    ∃ P, IsPolynomial P ∧ ∀ x, len x ≤ (dim x)^2 →
      Charged τ P (dim x) (bits x) (goal x) (gates F x) := by sorry

theorem wire_bound :
    ∃ Q, IsPolynomial Q ∧ ∀ x, len x ≤ (dim x)^2 →
      wires F x ≤ (dim x)^2 * Q (parameter (dim x) (bits x) (cutoff (dim x) (goal x))) := by sorry

theorem physical_for (hτ : Rank.omega < τ) :
    ∃ P Q, IsPolynomial P ∧ IsPolynomial Q ∧ Uniform parameters (wires F) (gates F) ∧
      Uniform parameters (wires F) (fun x => dagger (gates F x)) ∧
      ∀ L a p d q, 0 < L → L ≤ a^2 → 2 ≤ a → 0 < p → d ≤ p → 0 < q →
        let C := gates F (key L a p d q)
        Correct L a p d q C ∧ Charged τ P a p q C ∧
        wires F (key L a p d q) ≤ a^2 * Q (parameter a p (cutoff a q)) := by sorry

theorem physical_shear (hτ : Rank.omega < τ) :
    ∃ P Q, IsPolynomial P ∧ IsPolynomial Q ∧
      Uniform parameters (wires (product hτ)) (gates (product hτ)) ∧
      Uniform parameters (wires (product hτ)) (fun x => dagger (gates (product hτ) x)) ∧
      ∀ L a p d q, 0 < L → L ≤ a^2 → 2 ≤ a → 0 < p → d ≤ p → 0 < q →
        let C := gates (product hτ) (key L a p d q)
        Correct L a p d q C ∧ Charged τ P a p q C ∧
        wires (product hτ) (key L a p d q) ≤ a^2 * Q (parameter a p (cutoff a q)) := by sorry

end FourierSchur.MainHorner.Device.Compact

end
end
