import FourierSchur.Hecke.PhaseCorrection
import FourierSchur.RowOperations.LastRow
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.Hecke.InitialState
import FourierSchur.Fourier.RestrictedTransform
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.CircuitPrimitives.UniformDigitPhase
import FourierSchur.RowOperations.RowsRealize
import FourierSchur.SchurTransform.Padding
import FourierSchur.Encodings.RectCreateRoute
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.QueryCircuits.QueryKeyBase
import FourierSchur.QueryCircuits.QueryScanSort
import FourierSchur.Interactions.CommutatorIdentity
import FourierSchur.Foundations.CircuitModel
import FourierSchur.Interactions.QueryCapacity
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

-- C Build Padding
section

/-! C.4. Place independent lists at fixed positions on a larger
register. Identity blanks between, before or after lists cost at most
six extra Boolean gates per destination site. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.CBuildPadding
open CBuildBase CBuild CBuildLists CBuildBlank CBuildCoherent COneLaw BitCircuit
open CTwoSystem (precision)
open CTwoRound (decode)
open Matrix Finset
variable {m n k L : ℕ} (e : Fin m → Fin k)

def unity (L : ℕ) : Block L :=
  fun x y => if x = y then BitVec.ofInt _ (2^precision L) else 0

theorem unity_eq (L : ℕ) : decode (unity L) = 1 := by
  have hh : (((2^precision L:ℤ):ℝ) / 2^precision L) = 1 := by
    push_cast
    exact div_self (by positivity)
  ext x y
  simp only [decode,of_apply,unity,Matrix.one_apply]
  split
  · rw [ElementaryFixed.val_int,hh]
    rw [hh,abs_one]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := precision L)]
  · simp [ElementaryFixed.val]

def activeBlock (z : Output m L) (i j : Fin m) : Block L :=
  if i = j then (z i).1 else if j.val+1 = i.val then (z i).2.1 else
    if i.val+1 = j.val then (z i).2.2 else 0

def paddedBlock (z : Output m L) (i j : Fin k) : Block L :=
  match locate e i,locate e j with
  | some a,some b => activeBlock z a b
  | none,none => if i = j then unity L else 0
  | _,_ => 0

def place (L : ℕ) (z : Output m L) : Output k L :=
  fun i => (paddedBlock e z i i,
    if h : 0 < i.val then paddedBlock e z i ⟨i.val - 1,by omega⟩ else 0,
    if h : i.val+1 < k then paddedBlock e z i ⟨i.val+1,h⟩ else 0)

theorem active_cost (m L : ℕ) (i j : Fin m) :
    HasCost (fun z : Output m L => activeBlock z i j) 2 := by
  have h := (HasCost.id (Output m L)).get i
  have hf := (HasCost.fst (Block L) (Block L × Block L)).comp h
  have hs := (HasCost.snd (Block L) (Block L × Block L)).comp h
  have hl := (HasCost.fst (Block L) (Block L)).comp hs
  have hr := (HasCost.snd (Block L) (Block L)).comp hs
  simp only [activeBlock]
  split_ifs
  · exact hf.mono (by decide)
  · exact hl.mono (by decide)
  · exact hr.mono (by decide)
  · exact HasCost.const _ _

theorem padded_cost (L : ℕ) (i j : Fin k) :
    HasCost (fun z : Output m L => paddedBlock e z i j) 2 := by
  cases hi : locate e i <;> cases hj : locate e j <;>
    simp only [paddedBlock,hi,hj]
  · exact HasCost.const _ _
  · exact HasCost.const _ _
  · exact HasCost.const _ _
  · exact active_cost _ _ _ _

theorem place_cost (L : ℕ) : HasCost (place e L) (k*6) := by
  have h (i : Fin k) : HasCost (fun z => place e L z i) 6 := by
    have hl : HasCost (fun z => (place e L z i).2.1) 2 := by
      by_cases hi : 0 < i.val
      · simp only [place,dif_pos hi]; exact padded_cost e L _ _
      · simp only [place,dif_neg hi]; exact HasCost.const _ _
    have hr : HasCost (fun z => (place e L z i).2.2) 2 := by
      by_cases hi : i.val+1 < k
      · simp only [place,dif_pos hi]; exact padded_cost e L _ _
      · simp only [place,dif_neg hi]; exact HasCost.const _ _
    exact (padded_cost e L i i).pair (hl.pair hr)
  simpa only [Fintype.card_fin] using HasCost.tabulate (f := fun i z => place e L z i) h

def program (L : ℕ) (x : Input m L) : Output k L :=
  place e L (generate m L x)

theorem program_cost (L : ℕ) :
    HasCost (program e L) (m*CBuildCoherent.budget.eval L + k*6) :=
  (place_cost e L).comp (generate_cost m L)

theorem zero_eq (L : ℕ) : decode (0 : Block L) = 0 := by
  ext i j
  simp [decode,ElementaryFixed.val]

def read (z : Output m L) : Matrix (Fin m × Lane L) (Fin m × Lane L) ℝ :=
  of fun i j => decode (activeBlock z i.1 j.1) i.2 j.2

theorem padded_eq (z : Output m L) (i j : Fin k) (a b : Lane L) :
    decode (paddedBlock e z i j) a b = enlarged e (read z) (i,a) (j,b) := by
  cases hi : locate e i <;> cases hj : locate e j <;>
    simp only [paddedBlock,hi,hj,enlarged,of_apply,zero_eq,read,Matrix.zero_apply]
  split
  · rename_i he
    subst j
    simp [unity_eq,Matrix.one_apply]
  · rename_i he
    simp only [zero_eq,Matrix.zero_apply,Prod.mk.injEq,he,false_and,if_false]

theorem place_eq (z : Output m L) (h : Tridiagonal (enlarged e (read z))) :
    read (place e L z) = enlarged e (read z) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [read,of_apply,activeBlock]
  split
  · subst j
    exact padded_eq e z i i a b
  split
  · have hi : 0 < i.val := by omega
    have hj : (⟨i.val-1,by omega⟩ : Fin k) = j := Fin.ext (by simp; omega)
    simp only [place,dif_pos hi,hj]
    exact padded_eq e z i j a b
  split
  · have hi : i.val+1 < k := by omega
    have hj : (⟨i.val+1,hi⟩ : Fin k) = j := Fin.ext (by simp; omega)
    simp only [place,dif_pos hi,hj]
    exact padded_eq e z i j a b
  rw [zero_eq,Matrix.zero_apply]
  exact (h (i,a) (j,b) (by simp only; omega)).symm

end FourierSchur.CBuildPadding

end
end

-- C One
section

/-! # Lemma C.1. Coherent binary partition for all retained lists -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.COne
open COneLaw
open CBuildLists (encoded)

theorem polynomial :
    ElementarySize.IsPolynomial (fun L => overhead (CTwo.budget.eval L) L) :=
  overhead_poly (g:=fun L => CTwo.budget.eval L) ⟨CTwo.budget,fun _ => rfl⟩

def fee : Polynomial ℕ := polynomial.choose

theorem fee_eq (L : ℕ) : fee.eval L = overhead (CTwo.budget.eval L) L :=
  polynomial.choose_spec L

theorem lemma_C_1 {m n L : ℕ} (hm : m ≤ n) (hN : 32*n ≤ 2^L) :
    Prepared (fun x : Lists m n => encoded x L) P (fun _ _ => true)
      (epsilon n L) (n*fee.eval L) := by
  rw [fee_eq]
  exact from_CTwo (input:=fun x : Lists m n => encoded x L) (G:=CTwo.budget.eval L) hm hN (CTwo.lemma_C_2 (m:=m) hN)

theorem lemma_C_1_masked {m n L : ℕ} (hm : m ≤ n) (hN : 32*n ≤ 2^L) :
    Prepared (fun x : Packed m n => (encoded x.1 L,sites x))
      (fun x => COneMaskLaw.P x.1 x.2) sites (epsilon n L) (n*fee.eval L) := by
  rw [fee_eq]
  exact from_CTwo_masked (input:=fun x : Lists m n => encoded x L) (G:=CTwo.budget.eval L) hm hN (CTwo.lemma_C_2 (m:=m) hN)

end FourierSchur.COne

end
end

-- C Two Algorithm
section

/-! # Algorithm C.1 on the actual site data
This version keeps the full final precision requested on line 6. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace FourierSchur.CTwoAlgorithm
open Model COneFlow COneLaw CBuildBase BitCircuit RoutingCircuit
open CTwoSystem CTwoBase CTwoAssemble CTwoComplexity
open Interpolation (EuclideanLE)
open CBuildBand (u v)
variable {m n L : ℕ}

def data (L : ℕ) (x : Lists m n) := CBuild.packed m L (CBuildLists.encoded x L)

def answers (L : ℕ) (x : Lists m n) (p : Bits m) :=
  guess (Kernel L) (data L x) p (CTwoHigh.digits L) (u false) v

def charge : Polynomial ℕ := CTwo.budget + CTwoHigh.step_polynomial.choose

theorem plan (m n L : ℕ) :
    ∃ s t, s ≤ (m+1)*charge.eval L ∧ t ≤ charge.eval L ∧ Nonempty
      (Plan (fun x : Lists m n => CBuildLists.encoded x L) (answers L) s t
        (CTwoFlow.Base m (Lane L) (precision L)) (CTwoRound.M (Lane L) (precision L))) := by
  have hd : From (fun x : Lists m n => CBuildLists.encoded x L) (data L)
      (m * CBuild.packedBudget.eval L) := ⟨_,CBuild.packed_cost m L,fun _ => rfl⟩
  refine ⟨_,_,?_,?_,⟨CTwoFlow.plan (Kernel L) (data L) (CTwoHigh.digits L) (u false) v hd⟩⟩
  · refine (init_le m L _).trans ?_
    rw [charge,Polynomial.eval_add,CTwo.budget,Polynomial.eval_add,Nat.mul_add (m+1),
      Nat.mul_add (m+1),Nat.add_mul m 1 (CBuild.packedBudget.eval L),one_mul]
    omega
  · rw [charge,Polynomial.eval_add,CTwoPack.card_lane,CTwoHigh.step_polynomial.choose_spec]
    exact Nat.le_add_left _ _

theorem algorithm_C_1 (hN : 32*n ≤ 2^L) (x : Lists m n) (p : Bits m) (i : Fin m) :
    let T := data L x
    let K := Kernel L
    let B := scale L ^ 2
    let a := u false
    let y := val (answers L x p i)
    let q := COneLaw.cond x (2^L) p i
    (∀ d, EuclideanLE (CTwoSweep.debt K T p d i) (1/B^6) ∧
      EuclideanLE (CTwoRound.decode (corr K T p d i)) (2*B^3+1)) ∧
    (∀ p' : Bits m, (∀ j, j < i → p j = p' j) → answers L x p i = answers L x p' i) ∧
    |(CTwoExact.center T p i)⁻¹ a v / 2 - q| ≤ 1/((2:ℝ)^L)^20 ∧
    |y - min 1 (max 0 ((CTwoOutput.center K T p i)⁻¹ a v / 2))| ≤ 1/B^6 ∧
    |y - q| ≤ ((2:ℝ)^L)⁻¹ ^ 12 := by
  dsimp only
  have hn : 0 < n := (Nat.zero_lt_of_lt i.isLt).trans_le x.le
  have hs := CTwoSize.size hn x.le hN
  have h : Stable (band (data L x)) L := (CBuild.correct x hN).1
  have he := (CBuild.correct x hN).2 p i
  obtain ⟨hq,hq'⟩ := conditional_bounds x hN p i
  refine ⟨fun d => ⟨CTwoStorage.round _ _ _ h hs d i,
    CTwoStorage.storage _ _ _ h hs (CTwoStorage.lanes hn hN) d i⟩,?_,?_,?_,?_⟩
  · intro p' h'
    have hx := CTwoAccuracy.causal (Kernel L) (data L x) false p p' (pos false i).val
      (fun j hj _ => h' j hj)
    have hy := CTwoAccuracy.causal (Kernel L) (data L x) true p p' (pos true i).val
      (fun _ _ ht => by contradiction)
    rw [answers,answers,guess,guess,corr,corr,corr,corr,hx,hy]
  · rw [(CTwoExact.inverse (data L x) p h i).2]
    exact he
  · exact CTwoHigh.rounding (Kernel L) (data L x) h hs p i (u false) v
  · exact CTwoHigh.correct (Kernel L) (data L x) h hs p i (u false) v hq.le hq'.le he

end FourierSchur.CTwoAlgorithm

end
end

-- C Two Fixed
section

/-! # The all-outputs Boolean circuit in Lemma C.2 -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CTwoFixed
open Model COneLaw COneFlow CBuildBase BitCircuit CTwo

theorem fixed {m n L : ℕ} (hn : 0 < n) (hm : m ≤ n) (hN : 32*n ≤ 2^L) :
    ∃ f : (RawInput m L × Bits m) → Fin m → Prob L,
      HasCost f (n*(6*budget.eval L)) ∧
      (∀ x : Lists m n, ∀ (z z' : Bits m) (i : Fin m), (∀ j, j < i → z j = z' j) →
        f (CBuildLists.encoded x L,z) i = f (CBuildLists.encoded x L,z') i) ∧
      ∀ x : Lists m n, ∀ z i,
        |val (f (CBuildLists.encoded x L,z) i) - COneLaw.cond x (2^L) z i| ≤ ((2:ℝ)^L)⁻¹ ^ 12 := by
  obtain ⟨f,hf,hc,ha⟩ := CTwoCircuit.fixed (lemma_C_2 (m:=m) hN)
  refine ⟨f,hf.mono ?_,hc,ha⟩
  calc
    (m+1) * (3*budget.eval L) ≤ (2*n)*(3*budget.eval L) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end FourierSchur.CTwoFixed

end
end

-- Small Column
section

/-! A.7. Implement a conditional column after a clean computation of its
input. The temporary output of that computation shares space with other
layers and is erased even for a superposition of control indices. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section
namespace FourierSchur.SmallColumn
open Model Control NandCompiler GridFlagAux BitCircuit ShuffleLift COneCost
open scoped Classical
variable {m n b w t G : ℕ} {A B X : Type} [Encoding A] [Encoding B]

def order (n m b w : ℕ) : Layout (n+m+(b+w)) (b+m+w) n :=
  let e := turn (promote (flat (n+m) (b+w)) (turn (flat b w)))
  let h := turn (promote (turn (flat (n+m) w)) (flat n m))
  promote (promote e h) (flat w n)

theorem order_pack (x : Bits n) (y : Bits m) (z : Bits b) (v : Bits w) :
    pack (order n m b w) x (join (join z y) v) = join (join x y) (join z v) := by
  change pack (order n m b w) x (pack (flat (b+m) w) v (pack (flat b m) y z)) = _
  unfold order
  dsimp only
  rw [pack_promote,pack_promote,pack_turn,pack_turn,pack_promote,pack_turn,
    pack_promote,pack_turn]
  rfl

theorem lift (a : X → A) (d : X → B) (f : X → Bits m → ℂ)
    (c : Circuit (width B+m+w)) (hc : Column d f w c) :
    let C := place (order (width A) m (width B) w) c
    ∀ j, run C (ket (join (join (code (a j)) (zeros m)) (join (code (d j)) (zeros w)))) =
      ∑ y, f j y • ket (join (join (code (a j)) y) (join (code (d j)) (zeros w))) := by
  intro C j
  unfold C
  rw [← order_pack,← slot_ket,slot_run,hc]
  simp only [map_sum,map_smul,slot_ket,order_pack]

theorem pad (d : X → B) (f : X → Bits m → ℂ)
    (c : Circuit (width B+m+t)) (hc : Column d f t c) (ht : t ≤ w) :
    ∃ C : Circuit (width B+m+w), C.length = c.length ∧ Column d f w C := by
  let h := Nat.add_le_add_left ht (width B+m)
  obtain ⟨C,e,he⟩ := ReachPad_place h c
  have hs (x : Bits (width B+m)) :
      ReachPad h (ket (join x (zeros t))) = ket (join x (zeros w)) := by
    rw [← clean_ket,← ReachPad_add,ReachPad_comp,ReachPad_add,clean_ket]
  refine ⟨C,e,fun i => ?_⟩
  rw [← hs,he,hc]
  simp only [map_sum,map_smul,hs]

end FourierSchur.SmallColumn

end
end

-- Rect FJ
section

/-! # Lemma 5.2. FJ in the compressed rectangular encoding

One coset embedding and one width-v Fourier call suffice. No further
workspace or gates are charged for either the length or content control. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.RectFJ
open Model NandCompiler Tableaux GateBounds RectRegisters
open SchurFront (variableSource wiringBudget)
variable {n d v : ℕ} {g δ η : ℝ}

theorem coset (hn : 2 ≤ n) (hd : 2 ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) (v : ℕ) :
    Routed (fun a : UnitVec n d v => ∑ i, a.val i • src hd i)
      (fun a => SchurVariable.onImages (contents n d) (input a)) (wiringBudget n d δ) δ := by
  obtain ⟨N,hx,hy,c,hc,he⟩ := (SchurFront.wiring n d hn hd δ hδ hδ').routed
  refine ⟨N,hx,hy,c,hc,fun a => ?_⟩
  have hr := he (input a)
  rw [source_amplitudes hd a] at hr
  exact hr

theorem implementation (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/10) (hη : 0 ≤ η) (hf : (narrow Main.data n v).has g η) :
    Routed (fun a : UnitVec n d v => ∑ i, a.val i • src hd i)
      (fun a => ∑ i, a.val i • dst i) ((wiringBudget n d δ : ℝ)+g) (δ+η) :=
  (coset hn hd hδ hδ' v).trans (execute hη hf d)

open scoped InnerProductSpace

def columns {I : Type} [Fintype I] {m : ℕ} (b : I → Space m)
    (h : ∀ α : I → ℂ, ‖∑ i, α i • b i‖^2 = ∑ i, ‖α i‖^2) :
    EuclideanSpace ℂ I →ₗᵢ[ℂ] Space m where
  toFun β := ∑ i, β i • b i
  map_add' x y := by simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' z x := by
    simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,smul_smul]
  norm_map' β := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖∑ i, β i • b i‖^2 = _
    exact (h β).trans (by rw [PiLp.norm_sq_eq_of_L2])

theorem cols_inner {I : Type} [Fintype I] [DecidableEq I] {m : ℕ} (b : I → Space m)
    (h : ∀ α : I → ℂ, ‖∑ i, α i • b i‖^2 = ∑ i, ‖α i‖^2) (i j : I) :
    ⟪b i,b j⟫_ℂ = if i = j then 1 else 0 := by
  let k (x : I) : EuclideanSpace ℂ I := EuclideanSpace.single x 1
  have he (x : I) : columns b h (k x) = b x := by
    change (∑ y, k x y • b y) = b x
    simp [k]
  rw [← he i,← he j,LinearIsometry.inner_map_map]
  simp [k,EuclideanSpace.inner_single_left]

theorem inner_src (hd : 2 ≤ d) (i j : Branch n d v) :
    ⟪src hd i,src hd j⟫_ℂ = if i=j then 1 else 0 := by
    have h := cols_inner (src hd) (norm_src hd) i j
    by_cases e : i = j
    · rw [if_pos e] at h ⊢
      exact h
    · rw [if_neg e] at h ⊢
      exact h

theorem inner_dst (i j : Branch n d v) :
    ⟪dst i,dst j⟫_ℂ = if i=j then 1 else 0 := by
    have h := cols_inner dst norm_dst i j
    by_cases e : i = j
    · rw [if_pos e] at h ⊢
      exact h
    · rw [if_neg e] at h ⊢
      exact h

end FourierSchur.RectFJ

end
end

-- Small Layer Range
section

/-! A.7. Characterize both code spaces exactly as spans of physical
basis words, after padding to any common ambient width. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace FourierSchur.SmallLayer
open Tableaux SmallFourier SmallYoung SmallCycleControl Model Control BitCircuit
open SmallValid (label Label)
open SmallReflection NandCompiler GridFlagAux
open scoped Classical InnerProductSpace
variable {n N k : ℕ}

def extend (_h : n ≤ N) (x : Bits n) : Bits N :=
  fun i => if hi : i.val < n then x ⟨i,hi⟩ else false

def isWord {I : Type} (r : I → Bits n) (x : Bits n) : Bool := decide (∃ i, r i = x)

theorem range_of_span {I E : Type} [Fintype I] (h : n ≤ N)
    (r : I → Bits n) (X : E → Space n) (f : E → I → ℂ)
    (hf : Function.Surjective f) (hs : ∀ x, X x = ∑ i, f x i • ket (r i)) :
    Range (fun x => ReachPad h (X x)) (isWord (extend h ∘ r)) := by
  constructor
  · intro x i hi
    simp only [isWord,Function.comp_apply,decide_eq_false_iff_not,not_exists] at hi
    rw [← ExactThree.ket_inner,hs,map_sum,inner_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul,inner_smul_right,ExactThree.ket_inner,ReachPad_ket]
    have e : i ≠ extend h (r j) := fun e => hi j e.symm
    change _ * ket (extend h (r j)) i = _
    simp [ket,e]
  · intro i hi
    simp only [isWord,decide_eq_true_eq] at hi
    obtain ⟨j,rfl⟩ := hi
    obtain ⟨x,hx⟩ := hf (fun l => if j = l then (1 : ℂ) else 0)
    refine ⟨x,?_⟩
    rw [hs,hx]
    simp only [ite_smul,zero_smul,one_smul,Finset.sum_ite_eq,Finset.mem_univ,
      if_true,ReachPad_ket]
    rfl

def pair (p : Digit k × FourierLabel k) : Bits (before k) :=
  pack (turn (flat (registers k) (width (Label k)))) (off p.1) (code (label p.2))

theorem first_range (h : before k ≤ N) :
    Range (fun x => ReachPad h (first k x)) (isWord (extend h ∘ pair)) := by
  apply range_of_span h pair (first k) (fun x p => source x p.1 p.2)
  · intro z
    obtain ⟨x,hx⟩ := source_onto (k:=k) (fun d L => z (d,L))
    exact ⟨x,funext fun p => congrFun (congrFun hx p.1) p.2⟩
  · intro x
    rw [first_eq,Fintype.sum_prod_type]
    simp only [tagged,input,map_sum,map_smul,ShuffleLift.slot_ket,pair]

theorem fourier_range (h : width (Label k) ≤ N) :
    Range (fun x => ReachPad h (fourier k x)) (isWord (extend h ∘ code ∘ label)) := by
  apply range_of_span h (code ∘ label) (fourier k) (fun x => transform x)
  · intro z
    obtain ⟨x,hx⟩ := transform_surjective k z
    exact ⟨WithLp.toLp 2 x,hx⟩
  · intro x
    rfl

end FourierSchur.SmallLayer

end
end

-- Schur Pad Back
section

/-! Section 3.1, coherent decoder. The exact wire changes before and
after the decoder are shared by all lengths, and the only error comes
from the capacity-n refinement preparation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.SchurPadBack
open Model NandCompiler BitCircuit GateBounds Control
open Tableaux hiding width
open SchurFront (VariableInput)
open SchurTrim (Label)
open ShuffleLift (slot slot_ket)
open GridFlagAux (pack_turn turn)
open SchurPadLabel (extend)
variable {n k d B K : ℕ} {δ : ℝ}

def src (a : VariableInput n d) :=
  ∑ k : Fin (n+1), ∑ μ : Sorted k.val d, ∑ L : FourierLabel k.val,
    CosetJoint.image (a.val k) μ L.1 L.2.1 L.2.2 • ket
      (join (code k) (join (code (CosetPad.sorted (Nat.le_of_lt_succ k.isLt) μ).val)
        ((FourierCode.code n).output ⟨k,L⟩)))

theorem convert (n d : ℕ) :
    Reach (@src n d) (controlled DecodePhysical.src) (SchurPad.routePrice n d) := by
  obtain ⟨N,hx,hy,h₁,h₂,c,hc,he⟩ := SchurPad.route n d
  have hj (k : Fin (n+1)) (μ : Sorted k.val d) (L : FourierLabel k.val) :
      run c (ReachPad hx (ket
        (join (code k) (join (code (CosetPad.sorted (Nat.le_of_lt_succ k.isLt) μ).val)
          ((FourierCode.code n).output ⟨k,L⟩))))) =
        ReachPad hy (ket (record k μ L)) :=
    he (⟨k,L⟩,(CosetPad.sorted (Nat.le_of_lt_succ k.isLt) μ).val)
  refine ⟨N,hx,hy,h₁,h₂,c,hc,fun a => ?_⟩
  rw [← image_all]
  simp only [src,map_sum,map_smul,hj]
  rfl

variable [NeZero n] [NeZero d]

def dst (a : VariableInput n d) :=
  ∑ k : Fin (n+1), ∑ l : SchurLabel k.val d,
    Canonical.transform (a.val k) l • ket (code (SchurTrim.out (n:=n) ⟨k,l⟩))

theorem finish (hn : 2 ≤ n) (hd : 2 ≤ d) :
    Reach (@plain n d) dst (SchurTrim.budget n d) := by
  obtain ⟨N,hx,hy,h₁,h₂,c,hc,he⟩ := SchurTrim.trim hn hd
  refine ⟨N,hx,hy,h₁,h₂,c,hc,fun a => ?_⟩
  rw [plain,Fintype.sum_sigma,dst]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  exact congrArg (Canonical.transform (a.val k) l • ·) (he ⟨k,l⟩)

theorem back (hn : 2 ≤ n) (hd : 2 ≤ d) (hδ : 0 ≤ δ)
    (hp : RefineCode.Prepared n (d+n) K δ) :
    Close (@src n d) dst (budget n d K) δ := by
  have h := decoded hδ (DecodePhysical.decode hn (show 2 ≤ d+n by omega) hδ hp)
  have hu := h.trans (drop n d).close
  have hf := ((convert n d).close.trans hu).trans (finish hn hd).close
  simpa only [budget,SchurBack.budget,zero_add,add_zero] using hf

end FourierSchur.SchurPadBack

end
end

-- TM Piece
section

/-! # Decoding a tagged target gate without changing its physical tape -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.TMPiece
open Model Generation Library TMIndex TMNet TMList TMStage EffectiveLibraryBits
open SKCompiler SKInput

structure Piece where
  k : ℕ
  valid : k=1 ∨ k=2
  a : ℕ
  b : ℕ
  nums : Input k

def large (x : Piece) := decide (x.k = 2)
def raw (x : Piece) := (large x,x.a,x.b,code x.nums)

instance : EffectiveLibraryBits.Data Piece := ⟨fun x => code (raw x)⟩

def one (x : Piece) : Input 1 := if h : x.k = 1 then h ▸ x.nums else ⟨[]⟩
def two (x : Piece) : Input 2 := if h : x.k = 2 then h ▸ x.nums else ⟨[]⟩

theorem raw_fast : Fast raw := fast_id (α := Piece)

theorem one_fast : Fast one := by
  have he (x : Piece) : code (one x) = if large x then [] else code x.nums := by
    rcases x with ⟨k,h,a,b,m⟩
    rcases h with rfl | rfl <;> rfl
  have ha := raw_fast.fst.branch (fast_const ([] : Tape)) raw_fast.snd.snd.snd
  unfold Fast
  simp only [he]
  exact ha

theorem two_fast : Fast two := by
  have he (x : Piece) : code (two x) = if large x then code x.nums else [] := by
    rcases x with ⟨k,h,a,b,m⟩
    rcases h with rfl | rfl <;> rfl
  have ha := raw_fast.fst.branch raw_fast.snd.snd.snd (fast_const ([] : Tape))
  unfold Fast
  simp only [he]
  exact ha

def piece {n : ℕ} (j : ℕ) (s : Slot n) : Piece :=
  ⟨s.g.active,s.g.arity,TMParse.wire s.g 0,TMParse.wire s.g 1,TMRun.input s.read j⟩

theorem code_eq {n : ℕ} (j : ℕ) (s : Slot n) :
    code (piece j s) = code (TMTranspose.entry j s) := by
  have he : code (TMRun.input s.read j) =
      code (Rows.mk ((List.range (j+33)).map (fun p => code (s.read p)))) := by
    change store code ((List.range (j+33)).map s.read) =
      store id ((List.range (j+33)).map (fun p => code (s.read p)))
    rw [store_map,store_map]
    rfl
  change code (decide (s.g.active = 2),TMParse.wire s.g 0,TMParse.wire s.g 1,
    code (TMRun.input s.read j)) = _
  rw [he]
  rfl

theorem collection {n : ℕ} (j : ℕ) (L : List (Slot n)) :
    code (Rows.mk (L.map (piece j))) = code (Rows.mk (L.map (TMTranspose.entry j))) := by
  change store code (L.map _) = store code (L.map _)
  rw [store_map,store_map]
  simp only [code_eq]

abbrev Args := ℕ × List Bool × List Bool
variable {G : Alphabet}

/-- The two books are constants of the machine. -/
structure Books (B : SKCompiler.Data G) where
  table : ∀ k, k=1 ∨ k=2 → Book G (k+1)
  eq : ∀ k h, view (table k h) = B.sets k h

theorem books (B : SKCompiler.Data G) : Nonempty (Books B) := by
  have h (k : ℕ) (hk : k=1 ∨ k=2) : ∃ T : Book G (k+1), view T = B.sets k hk :=
    book _ fun c hc => ((B.seed k hk).1 c hc).1
  choose T hT using h
  exact ⟨⟨T,hT⟩⟩

end FourierSchur.TMPiece

end
end

-- A2 TM Table
section

/-! # A.2. One polynomial-time machine printing all five coefficient tables

The tape indices are unary width, fractional precision, requested accuracy
and radius. Numerators are signed binary. Every logarithm branch is
printed, including branches not reached by a given input.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.A2TM
open EffectiveLibraryBits TMList Finset Polynomial
open ElementarySeries (expPoly expTerms arcPoly arcLength)
open ElementaryFunctions (rescale)
open ElementaryPolynomial (integerPoly evaluate precision)
open A2TMLog (logPoly two)

variable {α : Type} [Data α] {w n p d k q R : α → ℕ} {P : α → ℝ[X]}

theorem Small.two (hn : Small n) : Exact (fun a => two (n a)) := by
  apply Exact.sum hn (fun _ i => ((2:ℝ)⁻¹)^(i+1) / ((i:ℝ)+1))
  have hi := Small.of_fast (fast_id (α:=α × Ix)).snd
  exact (Exact.two.inv.pow (hi.add (Small.const 1))).div (hi.exact.add Exact.one)

theorem logarithm (hp : Small p) (hd : Small d) (hk : Small k) :
    Coeffs (fun a => logPoly (p a) (d a) (k a)) := by
  have hv := (((hp.add hk).add hd).add (Small.const 5)).two
  refine Coeffs.sub (Coeffs.const (((hk.exact.add Exact.one).sub hd.exact).mul hv)) ?_
  apply Coeffs.sum (hp.add (Small.const 2))
    (fun a i => C (((i:ℝ)+1)⁻¹) * (1 - C ((2:ℝ)^(k a+1)/2^(d a))⁻¹ * X)^(i+1))
  have h := fast_id (α:=α × Ix)
  have hi := Small.of_fast h.snd
  have hL := ((Exact.two.pow (hk.add (Small.const 1))).div (Exact.two.pow hd)).inv
  apply Coeffs.scale (hi.exact.add Exact.one).inv
  have he (x : ℝ) : (1 - C x * X : ℝ[X]) = C (-x) * X^1 + C (1:ℝ) := by
    rw [map_neg,map_one,pow_one]
    ring
  simp only [he]
  exact Coeffs.binomial (hi.add (Small.const 1)) (Small.const 1) (hL.comp h.fst).neg Exact.one

def table (w n p q : ℕ) (P : ℝ[X]) : Rows ℤ :=
  Rows.mk ((List.range n).map (fun i => ⌊P.coeff i * 2^(precision w n p q)⌋))

def lookup (t : Rows ℤ) (i : ℕ) : ℤ := (t.vals[i]?).getD 0

theorem entry (w n p q : ℕ) (P : ℝ[X]) (i : ℕ) (hi : i < n) :
    lookup (table w n p q P) i = ⌊P.coeff i * 2^(precision w n p q)⌋ := by
  simp [lookup,table,hi]

theorem table_value (w n p q : ℕ) (P : ℝ[X]) (x : BitVec w) :
    BitVec.ofInt _ (∑ i ∈ range n, lookup (table w n p q P) i * x.toInt^i) =
      evaluate w n p q P x := by
  unfold evaluate integerPoly
  congr 1
  exact sum_congr rfl fun i hi => by rw [entry _ _ _ _ _ _ (mem_range.mp hi)]

theorem Small.precision (hw : Small w) (hn : Small n) (hp : Small p) (hq : Small q) :
    Small (fun a => ElementaryPolynomial.precision (w a) (n a) (p a) (q a)) :=
  ((((hw.mul hn).add hn).add hp).add hq).add (Small.const 2)

theorem Coeffs.print (hP : Coeffs P) (hw : Small w) (hn : Small n) (hp : Small p) (hq : Small q) :
    Fast (fun a => table (w a) (n a) (p a) (q a) (P a)) := by
  have hb := hw.precision hn hp hq
  apply hn.tabulate (f:=fun a i => ⌊(P a).coeff i * 2^(precision (w a) (n a) (p a) (q a))⌋)
  have h := fast_id (α:=α × Ix)
  exact ((hP.get h.fst (Small.of_fast h.snd)).mul
    (Exact.two.pow (hb.comp h.fst))).floor

def logarithms (w d p : ℕ) : Rows (Rows ℤ) :=
  Rows.mk ((List.range w).map (fun k =>
    table w (p+3) p (w+d) (rescale d (logPoly p d k))))

theorem print_log (hw : Small w) (hd : Small d) (hp : Small p) :
    Fast (fun a => logarithms (w a) (d a) (p a)) := by
  apply hw.tabulate (f:=fun a k => table (w a) (p a+3) (p a) (w a+d a)
    (rescale (d a) (logPoly (p a) (d a) k)))
  have h := fast_id (α:=α × Ix)
  have h₁ := hw.comp h.fst
  have h₂ := hd.comp h.fst
  have h₃ := hp.comp h.fst
  have ht := logarithm h₃ h₂ (Small.of_fast h.snd)
  exact (ht.rescaled h₂).print h₁ (h₃.add (Small.const 3)) h₃ (h₁.add h₂)

def logRead (t : Rows (Rows ℤ)) (w d p : ℕ) : ℕ → BitVec w →
    ElementaryFixed.W (precision w (p+3) p (w+d))
  | 0, _ => 0
  | k+1, x => if x.toInt < 2^k then logRead t w d p k x else
      BitVec.ofInt _ (∑ i ∈ range (p+3),
        lookup ((t.vals[k]?).getD (Rows.mk [])) i * x.toInt^i)

theorem log_value (w d p k : ℕ) (hk : k ≤ w) (x : BitVec w) :
    logRead (logarithms w d p) w d p k x = A2TMLog.logTable w d p k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [logRead,A2TMLog.logTable,ih (by omega)]
    have ht : ((logarithms w d p).vals[k]?).getD (Rows.mk []) =
        table w (p+3) p (w+d) (rescale d (logPoly p d k)) := by
      simp [logarithms,(show k < w by omega)]
    rw [ht,table_value]

abbrev Params := Ix × Ix × Ix × Ix

def tables (w d p R : ℕ) :=
  let n := expTerms p R
  (table w n p (2*R) (rescale d (expPoly n 1 Complex.reLm)),
   table w n p 0 (rescale d (expPoly n Complex.I Complex.imLm)),
   table w n p 0 (rescale d (expPoly n Complex.I Complex.reLm)),
   table w (arcLength p R*2+2) p 1 (rescale d (arcPoly p R)),
   logarithms w d p)

theorem generate (hw : Small w) (hd : Small d) (hp : Small p) (hR : Small R) :
    Fast (fun a => tables (w a) (d a) (p a) (R a)) := by
  have hn := hp.exp_terms hR
  have ha := ((hp.arc_length hR).mul (Small.const 2)).add (Small.const 2)
  have he := ((exponential hn).rescaled hd).print hw hn hp ((Small.const 2).mul hR)
  have hs := ((sine hn).rescaled hd).print hw hn hp (Small.const 0)
  have hc := ((cosine hn).rescaled hd).print hw hn hp (Small.const 0)
  have ht := ((arctangent hp hR).rescaled hd).print hw ha hp (Small.const 1)
  exact he.pair (hs.pair (hc.pair (ht.pair (print_log hw hd hp))))

/-- Tables for output precision p use the same extra bit as the
shortening step in Elementary. The four parameters are all inputs. -/
theorem uniform_tables :
    Fast (fun a : Params => tables a.1.val a.2.1.val (a.2.2.1.val+1) a.2.2.2.val) := by
  have h := fast_id (α:=Params)
  exact generate (Small.of_fast h.fst) (Small.of_fast h.snd.fst)
    ((Small.of_fast h.snd.snd.fst).add (Small.const 1)) (Small.of_fast h.snd.snd.snd)

end FourierSchur.A2TM

end
end

-- Interaction Layer Ledger Shape
section

/-! The two rotation combs have a deterministic list of pairs. Each row
is computed solely from the current sequence of adjacent site chunks,
independently of the accuracy and of the real deformation parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.InteractionLayerLedger.Comb
open Finset TwistTree TwistSites PrefixCoordinates HilbertConnection MixedConnection
open QueryCapacity

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {E : Finset S}

def shape (b : Bool) : List (Site S) → Row S
  | [] => ⟨0,b,Fin.elim0,Fin.elim0⟩
  | [_] => ⟨0,b,Fin.elim0,Fin.elim0⟩
  | x::y::xs => (shape b xs).prepend b x.support y.support

def balance (b : Bool) (xs : List (Site S)) : ℕ → List (Row S)
  | 0 => []
  | n+1 => shape b xs :: balance b (pairSites b xs) n

def root (b : Bool) (xs : List (Site S)) : ℕ → Site S
  | 0 => stem b xs .empty
  | n+1 => root b (pairSites b xs) n

def branch (k : ℕ) (b : Bool) := root b ((word k b).map Site.leaf) (Nat.clog 2 k)

def tree (k : ℕ) := (branch k false).node (branch k true)

def armRows (k : ℕ) (b : Bool) :=
  balance b ((word k b).map Site.leaf) (Nat.clog 2 k)

def rotations (k : ℕ) := armRows k false ++ armRows k true

variable [Nonempty α] (d : S → Bool) (I : Finset α)

theorem generate (b : Bool) (xs : List (Site S)) (p : Site S) (hv : (stem b xs p).Valid)
    (he : (stem b xs p).support ⊆ E) :
    ∃ r : Row S, r = shape b xs ∧ r.n = xs.length / 2 ∧ r.b = b ∧
      ∀ h : ℝ, ∃ fs : List (Op (Space S α)),
      Move d I h (stem b xs p) (stem b (pairSites b xs) p) fs.reverse.prod ∧
      Layer d I h fs ∧ Recorded d I h b E p.support r fs ∧
      ∀ F ∈ fs, ∀ Y, Motion d I h p.support Y → Commute Y F := by
  induction xs using List.twoStepInduction generalizing p with
  | nil | singleton =>
    rw [pairSites]
    refine ⟨⟨0,b,Fin.elim0,Fin.elim0⟩,rfl,by simp,rfl,fun h => ⟨[],.refl _,
      by simp [Layer],?_,by simp⟩⟩
    exact ⟨Fin.elim0,Fin.elim0,rfl,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun ⦃i⦄ => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | cons_cons x y xs ih _ =>
    let u := joinSide b (joinSide b p x) y
    let v := joinSide b p (joinSide b x y)
    have hu : u.Valid := stem_valid b xs u hv
    obtain ⟨_,_,_,hf₀,_⟩ := step_one d I 0 b p x y hu
    have hm₀ := hf₀.stem b xs
    have ht : (stem b xs v).support ⊆ E := hm₀.support.symm.subset.trans he
    obtain ⟨r,rfl,hn,_,hr⟩ := ih v (hm₀.valid hv) ht
    refine ⟨(shape b xs).prepend b x.support y.support,rfl,?_,rfl,?_⟩
    · simp only [Row.prepend,List.length_cons,hn]
      omega
    intro h
    obtain ⟨hd,hj,F,hf,hR,hr',hc⟩ := step_one d I h b p x y hu
    have hm := hf.stem b xs
    obtain ⟨fs,hfs,⟨hl,hpw⟩,hts,hp⟩ := hr h
    refine ⟨F :: fs,?_,⟨?_,?_⟩,?_,?_⟩
    · rw [pairSites,List.reverse_cons,List.prod_append,List.prod_singleton]
      exact hm.trans hfs
    · intro Z hz
      exact (List.mem_cons.mp hz).elim (fun e => e.symm ▸ hR) (hl Z)
    · rw [List.pairwise_cons]
      exact ⟨fun Z hz => hp Z hz F ((hf.motion hu).mono hf.support.subset),hpw⟩
    · have hs : v.support ⊆ E := (stem_cover b xs v).trans ht
      have hv' : v.support = p.support ∪ (x.support ∪ y.support) := by
        unfold v
        rw [join_union,join_union]
      rw [hv'] at hs hts
      exact Recorded.cons hd hj (subset_union_right.trans hs) hr' hts
    · intro Z hz Y hy
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hc Y hy
      · exact hp Z hz Y (hy.mono (join_support b p (joinSide b x y)))

theorem fixed_path (b : Bool) (n : ℕ) (E : Finset S) {xs : List (Site S)} {u : ℕ}
    (hl : xs.length ≤ 2^n) (hx : ∀ x ∈ xs, height x ≤ u)
    (hv : (stem b xs .empty).Valid) (he : (stem b xs .empty).support ⊆ E) :
    ∃ (s : Site S) (rows : List (Row S)), rows = balance b xs n ∧ s = root b xs n ∧ height s ≤ u+n+1 ∧ rows.length ≤ n ∧
      (∀ r ∈ rows, r.n ≤ 2^n ∧ r.b = b ∧ r.Valid E) ∧
      ∀ h, ∃ ls, List.Forall₂ (Row.matches d I h) rows ls ∧
        Move d I h (stem b xs .empty) s ls.flatten.reverse.prod := by
  induction n generalizing xs u with
  | zero =>
    refine ⟨_,[],rfl,rfl,?_,le_rfl,by simp,fun _ => ⟨[],.nil,.refl _⟩⟩
    rw [pow_zero] at hl
    match xs with
    | [] => exact Nat.zero_le _
    | [x] =>
      change height (joinSide b .empty x) ≤ _
      rw [join_height,height]
      have := hx x (by simp)
      omega
    | _ :: _ :: _ => simp at hl
  | succ n ih =>
    obtain ⟨r,heq,hr,hb,hh⟩ := generate d I b xs .empty hv he
    obtain ⟨_,hm₀,_,hr₀,_⟩ := hh 0
    have hp : (pairSites b xs).length ≤ 2^n := by
      rw [pow_succ] at hl
      rw [pair_count]
      omega
    obtain ⟨s,rows,hrows,heqs,hs,hn,hs',ht⟩ := ih hp (pair_height b hx) (hm₀.valid hv)
      (hm₀.support.symm.subset.trans he)
    refine ⟨s,r::rows,by rw [balance,heq,hrows],heqs,by omega,by simpa using hn,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨by omega,hb,hr₀.valid⟩
      · obtain ⟨h₁,h₂,h₃⟩ := hs' z hz
        exact ⟨h₁.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)),h₂,h₃⟩
    · intro h
      obtain ⟨fs,hm,hL,hg,_⟩ := hh h
      obtain ⟨ls,hl',hv'⟩ := ht h
      refine ⟨fs::ls,.cons (hg.matches hL) hl',?_⟩
      rw [List.flatten_cons,List.reverse_append,List.prod_append]
      exact hm.trans hv'

theorem fixed_half (I : Finset α) (b : Bool) (k : ℕ) :
    ∃ (s : Site (Sites k)) (rows : List (Row (Sites k))),
      rows = armRows k b ∧ s = branch k b ∧ height s ≤ Nat.clog 2 k + 1 ∧ rows.length ≤ Nat.clog 2 k ∧
      (∀ r ∈ rows, r.n ≤ 2^Nat.clog 2 k ∧ r.Valid (zone k r.b)) ∧
      ∀ h, ∃ ls, List.Forall₂ (Row.matches Prod.fst I h) rows ls ∧
        Move Prod.fst I h (half b (word k b)) s ls.flatten.reverse.prod := by
  have hs := stem_leaves b (word k b) .empty
  change stem b ((word k b).map Site.leaf) .empty = half b (word k b) at hs
  have hl : ((word k b).map Site.leaf).length ≤ 2^Nat.clog 2 k := by
    simpa [word] using Nat.le_pow_clog (by decide : 1 < 2) k
  have hx : ∀ x ∈ (word k b).map Site.leaf, height x ≤ 0 := by
    intro x h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact le_rfl
  obtain ⟨s,rs,hrows,heqs,h₁,h₂,h₃,h₄⟩ :=
    fixed_path Prod.fst I b _ (zone k b) hl hx (hs.symm ▸ half_valid b (word_nodup k b))
      (hs.symm ▸ in_zone b k)
  rw [hs] at h₄
  rw [zero_add] at h₁
  refine ⟨s,rs,hrows,heqs,h₁,h₂,?_,h₄⟩
  intro r hr
  obtain ⟨hn,hb,hv⟩ := h₃ r hr
  rw [hb]
  exact ⟨hn,hv⟩

theorem template (k : ℕ) (I : Finset α) :
    ∃ (s : Site (Sites k)) (rows : List (Row (Sites k))),
      rows = rotations k ∧ s = tree k ∧ s.Valid ∧ QueryCut.Arms Prod.fst s ∧ s.leaves = (comb k).leaves ∧
      height s ≤ Nat.clog 2 k + 2 ∧ rows.length ≤ 2*Nat.clog 2 k ∧
      (∀ r ∈ rows, r.n ≤ 2^Nat.clog 2 k ∧ r.Valid (zone k r.b)) ∧
      ∀ h, ∃ ls, List.Forall₂ (Row.matches Prod.fst I h) rows ls ∧
        Move Prod.fst I h (comb k) s ls.flatten.reverse.prod := by
  obtain ⟨s,rs,hr,heqs,hs,hn,hg,ht⟩ := fixed_half I false k
  obtain ⟨s',rs',hr',heqs',hs',hn',hg',ht'⟩ := fixed_half I true k
  have hm (h : ℝ) : ∃ ls, List.Forall₂ (Row.matches Prod.fst I h) (rs ++ rs') ls ∧
      Move Prod.fst I h (comb k) (s.node s') ls.flatten.reverse.prod := by
    obtain ⟨ls,he,hu⟩ := ht h
    obtain ⟨ls',he',hu'⟩ := ht' h
    refine ⟨ls ++ ls',List.rel_append he he',?_⟩
    rw [List.flatten_append,List.reverse_append,List.prod_append]
    exact (hu.left _).trans (hu'.right _)
  obtain ⟨_,_,hu⟩ := hm 0
  refine ⟨s.node s',rs ++ rs',by rw [rotations,hr,hr'],by rw [tree,heqs,heqs'],hu.valid (comb_valid k),?_,hu.leaves.symm,?_,?_,?_,hm⟩
  · obtain ⟨_,_,h₁⟩ := ht 0
    obtain ⟨_,_,h₂⟩ := ht' 0
    have hh (b : Bool) : QueryCut.Solid Prod.fst (half b (word k b)).support := by
      intro i hi j hj
      exact (mem_filter.mp (in_zone b k hi)).2.trans (mem_filter.mp (in_zone b k hj)).2.symm
    rw [QueryCut.Arms,← h₁.support,← h₂.support]
    exact ⟨hh _,hh _⟩
  · rw [height]
    exact Nat.succ_le_succ (max_le hs hs')
  · rw [List.length_append]
    omega
  · intro r hr
    exact (List.mem_append.mp hr).elim (hg r) (hg' r)

end FourierSchur.InteractionLayerLedger.Comb

end
end

-- Query Cut Level Base
section

/-! # Lemma 6.1. Alphabet intervals in a simultaneous row of cuts

The index is a *depth*. All nontrivial intervals at that depth occur for
each participating site. Right masks are the actual upper halves, so their
offsets and lengths can be read off from the endpoints.
-/
set_option autoImplicit false
namespace FourierSchur.QueryCutLevel
open Finset TwistSites QueryKey
open QueryCapacity (Rect)
variable {S : Type*} [DecidableEq S] {d k : ℕ}

abbrev Entry (S : Type*) (d : ℕ) := Rect S (Fin d) × Finset (Fin d)
abbrev Row (S : Type*) (d : ℕ) := List (Entry S d)

structure Level (k : ℕ) (row : Row S d) : Prop where
  cells : ∀ r ∈ row, 2 ≤ r.1.I.card ∧ ∀ j ∈ r.1.I, r.1.I = interval k j
  masks : ∀ r ∈ row, r.2 ⊆ r.1.I ∧ (left r.1.I r.2).card = r.1.I.card / 2 ∧
    r.2.card = (r.1.I.card+1)/2
  split : ∀ r ∈ row, ∀ j ∈ r.1.I, j ∈ r.2 ↔ (window k j).1 + r.1.I.card / 2 ≤ j.val
  cover : ∀ r ∈ row, ∀ s ∈ r.1.sites, ∀ j : Fin d, 2 ≤ (interval k j).card →
    ∃ w ∈ row, s ∈ w.1.sites ∧ j ∈ w.1.I

theorem Level.empty (k : ℕ) : Level (S:=S) (d:=d) k [] := by
  constructor <;> simp

theorem Level.append {xs ys : Row S d} (hx : Level k xs) (hy : Level k ys) :
    Level k (xs ++ ys) := by
  refine ⟨fun r hr => (List.mem_append.mp hr).elim (hx.cells r) (hy.cells r),
    fun r hr => (List.mem_append.mp hr).elim (hx.masks r) (hy.masks r),
    fun r hr => (List.mem_append.mp hr).elim (hx.split r) (hy.split r),?_⟩
  intro r hr s hs j hj
  rcases List.mem_append.mp hr with hx' | hy'
  · obtain ⟨w,hw,hws,hwj⟩ := hx.cover r hx' s hs j hj
    exact ⟨w,List.mem_append_left _ hw,hws,hwj⟩
  · obtain ⟨w,hw,hws,hwj⟩ := hy.cover r hy' s hs j hj
    exact ⟨w,List.mem_append_right _ hw,hws,hwj⟩

/-- The stronger local invariant used while zipping sibling subtrees. -/
structure Local (A Z : Finset S) (I : Finset (Fin d)) (k : ℕ) (row : Row S d) : Prop where
  cells : ∀ r ∈ row, 2 ≤ r.1.I.card ∧ ∀ j ∈ r.1.I, r.1.I = interval k j
  masks : ∀ r ∈ row, r.2 ⊆ r.1.I ∧ (left r.1.I r.2).card = r.1.I.card / 2 ∧
    r.2.card = (r.1.I.card+1)/2
  split : ∀ r ∈ row, ∀ j ∈ r.1.I, j ∈ r.2 ↔ (window k j).1 + r.1.I.card / 2 ≤ j.val
  sites : ∀ r ∈ row, r.1.sites = A ∪ Z ∧ A.Nonempty ∧ Z.Nonempty
  cover : A.Nonempty → Z.Nonempty → ∀ j ∈ I, 2 ≤ (interval k j).card →
    ∃ w ∈ row, j ∈ w.1.I

variable {A Z : Finset S} {I J : Finset (Fin d)}

theorem Local.empty (h : A.Nonempty → Z.Nonempty → ∀ j ∈ I, (interval k j).card < 2) :
    Local A Z I k [] := by
  refine ⟨by simp,by simp,by simp,by simp,?_⟩
  intro ha hz j hj hj'
  exact ((h ha hz j hj).not_ge hj').elim

theorem Local.level {xs : Row S d} (hx : Local A Z univ k xs) :
    Level k xs := by
  refine ⟨hx.cells,hx.masks,hx.split,?_⟩
  intro r hr s hs j hj
  obtain ⟨he,ha,hz⟩ := hx.sites r hr
  obtain ⟨w,hw,hwj⟩ := hx.cover ha hz j (mem_univ _) hj
  rw [he] at hs
  exact ⟨w,hw,by rwa [(hx.sites w hw).1],hwj⟩

theorem Local.combine {xs ys : Row S d} (hx : Local A Z (right I J) k xs)
    (hy : Local A Z (left I J) k ys) : Local A Z I k (xs ++ ys) := by
  refine ⟨fun r hr => (List.mem_append.mp hr).elim (hx.cells r) (hy.cells r),
    fun r hr => (List.mem_append.mp hr).elim (hx.masks r) (hy.masks r),
    fun r hr => (List.mem_append.mp hr).elim (hx.split r) (hy.split r),
    fun r hr => (List.mem_append.mp hr).elim (hx.sites r) (hy.sites r),?_⟩
  intro ha hz j hj hj'
  by_cases h : j ∈ J
  · obtain ⟨w,hw,hwj⟩ := hx.cover ha hz j (mem_filter.mpr ⟨hj,h⟩) hj'
    exact ⟨w,List.mem_append_left _ hw,hwj⟩
  · obtain ⟨w,hw,hwj⟩ := hy.cover ha hz j (mem_filter.mpr ⟨hj,h⟩) hj'
    exact ⟨w,List.mem_append_right _ hw,hwj⟩

end FourierSchur.QueryCutLevel

end

-- Query Cut Level Track
section

/-! # Lemma 6.1. Tracking a depth-dependent invariant under parallel cuts -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.QueryCutLevel
open QueryCutTemplate (Matches)
open Finset TwistTree TwistSites HilbertConnection MixedConnection
open QueryCapacity (Rect Wire InBox agenda plan)
open QueryCut (Fixed Solid Arms Aligned Batch)
variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [LinearOrder α]
  {d : S → Bool} {E F T : Finset S} {I J K : Finset α} {B : Finset ℕ}

abbrev Rule (S α : Type*) := ℕ → List (Rect S α × Finset α) → Prop

def Track (Q : Rule S α) (P : Rect S α → Prop) (d : S → Bool) (E : Finset S) (I : Finset α) :
    ℕ → List (Finset ℕ) → (ℝ → Op (Space S α)) → Prop
  | _, [], X => ∀ h, X h = 1
  | n, B :: bs, X => ∃ (rs : List (Rect S α × Finset α)) (zs : ℝ → List (Wire S α))
      (Y : ℝ → Op (Space S α)),
      (∀ h, List.Forall₂ (Matches d h) rs (zs h) ∧ Batch d h E I B (zs h) ∧
        (∀ g ∈ zs h, P g.1)) ∧
      Q n rs ∧ Track Q P d E I (n+1) bs Y ∧ ∀ h, X h = Y h * ((zs h).map Prod.snd).prod

variable {n m : ℕ} {Q R W : Rule S α} {P : Rect S α → Prop} {bs cs : List (Finset ℕ)} {X Y : ℝ → Op (Space S α)}

theorem Track.at_time (hx : Track Q P d E I n bs X) (h : ℝ) :
    QueryCut.TrackFor P d h E I bs (X h) := by
  induction bs generalizing X n with
  | nil =>
    rw [Track] at hx
    rw [QueryCut.TrackFor]
    exact hx h
  | cons b bs ih =>
    rw [Track] at hx
    obtain ⟨rs,zs,Y,hz,_,hy,he⟩ := hx
    rw [QueryCut.TrackFor]
    exact ⟨zs h,Y h,(hz h).2.1,(hz h).2.2,ih hy,he h⟩

theorem Track.rows (hx : Track Q P d E I n bs X) :
    ∃ rows : List (List (Rect S α × Finset α)), (∀ i (hi : i < rows.length), Q (n+i) rows[i]) ∧
      ∀ h : ℝ, ∃ zs : List (List (Wire S α)),
      List.Forall₂ (List.Forall₂ (Matches d h)) rows zs ∧
      List.Forall₂ (Batch d h E I) bs zs ∧
      (zs.map fun row => (row.map Prod.snd).prod).reverse.prod = X h := by
  induction bs generalizing X n with
  | nil =>
    rw [Track] at hx
    exact ⟨[],by simp,fun h => ⟨[],.nil,.nil,(hx h).symm⟩⟩
  | cons b bs ih =>
    rw [Track] at hx
    obtain ⟨rs,zs,Y,hz,hq,hy,he⟩ := hx
    obtain ⟨rows,hqs,hr⟩ := ih hy
    refine ⟨rs :: rows,?_,fun h => ?_⟩
    · intro i hi
      cases i with
      | zero => exact hq
      | succ i =>
        rw [List.getElem_cons_succ,show n+i.succ = n+1+i by omega]
        exact hqs i (by simpa using hi)
    obtain ⟨ts,hm,hb,hp⟩ := hr h
    exact ⟨zs h :: ts,.cons (hz h).1 hm,.cons (hz h).2.1 hb,by
      rw [List.map_cons,List.reverse_cons,List.prod_append,hp,List.prod_singleton,he h]⟩

theorem idle (Q : Rule S α) (P : Rect S α → Prop) (d : S → Bool) (E : Finset S) (I : Finset α)
    (n : ℕ) (bs : List (Finset ℕ)) (hq : ∀ m ≥ n, Q m []) :
    Track Q P d E I n bs (fun _ => 1) := by
  induction bs generalizing n with
  | nil => rw [Track]; exact fun _ => rfl
  | cons b bs ih =>
    rw [Track]
    exact ⟨[],fun _ => [],fun _ => 1,fun _ => ⟨.nil,
      by constructor <;> simp [QueryCapacity.Batch],by simp⟩,hq n le_rfl,ih (n+1) (fun m hm => hq m (by omega)),by simp⟩

theorem Track.erase (hx : Track Q P d E I n bs X) : Track Q (fun _ => True) d E I n bs X := by
  induction bs generalizing X n with
  | nil => rw [Track] at hx ⊢; exact hx
  | cons b bs ih =>
    rw [Track] at hx ⊢
    obtain ⟨rs,zs,Y,hz,hq,hy,he⟩ := hx
    exact ⟨rs,zs,Y,fun h => ⟨(hz h).1,(hz h).2.1,fun _ _ => trivial⟩,hq,ih hy,he⟩

theorem Track.shift (hx : Track Q P d E I n bs X)
    (hq : ∀ i, i < bs.length → ∀ xs, Q (n+i) xs → W (m+i) xs) :
    Track W P d E I m bs X := by
  induction bs generalizing X n m with
  | nil => rw [Track] at hx ⊢; exact hx
  | cons b bs ih =>
    rw [Track] at hx ⊢
    obtain ⟨rs,zs,Y,hz,hr,hy,he⟩ := hx
    refine ⟨rs,zs,Y,hz,hq 0 (by simp) rs hr,ih hy ?_,he⟩
    intro i hi xs hs
    rw [show n+1+i = n+(i+1) by omega] at hs
    rw [show m+1+i = m+(i+1) by omega]
    exact hq (i+1) (by simpa using hi) xs hs

theorem Track.par (hx : Track Q P d E I n bs X) (hy : Track R P d F J n bs Y)
    (hq : ∀ i xs ys, Q i xs → R i ys → W i (xs ++ ys))
    (hd : Disjoint E F ∨ Disjoint I J)
    (ha : ∀ h g z, InBox d h E I g → InBox d h F J z → P g.1 → P z.1 → Aligned g.1 z.1)
    (he : E ⊆ T) (hf : F ⊆ T) (hi : I ⊆ K) (hj : J ⊆ K) :
    Track W P d T K n bs (fun h => X h * Y h) := by
  induction bs generalizing X Y n with
  | nil =>
    rw [Track] at hx hy ⊢
    intro h
    rw [hx h,hy h,one_mul]
  | cons b bs ih =>
    rw [Track] at hx hy ⊢
    obtain ⟨rs,xs,U,hxs,hr,hU,hX⟩ := hx
    obtain ⟨ts,ys,V,hys,ht,hV,hY⟩ := hy
    refine ⟨rs ++ ts,fun h => xs h ++ ys h,fun h => U h * V h,?_,hq n rs ts hr ht,ih hU hV,?_⟩
    · intro h
      obtain ⟨hm,hb,hp⟩ := hxs h
      obtain ⟨hm',hb',hp'⟩ := hys h
      have hsep (g) (hg : g ∈ xs h) (z) (hz : z ∈ ys h) : Aligned g.1 z.1 :=
        ha h g z (hb.base.1 _ hg).1 (hb'.base.1 _ hz).1 (hp _ hg) (hp' _ hz)
      exact ⟨List.rel_append hm hm',hb.combine hb' hd hsep he hf hi hj,
        fun g hg => (List.mem_append.mp hg).elim (hp g) (hp' g)⟩
    · intro h
      have hc : Commute ((xs h).map Prod.snd).prod (V h) := by
        apply Commute.list_prod_left
        intro g hg
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hg
        exact ((hV.at_time h).base.commutes ((hxs h).2.1.base.1 _ hw).1
          (hd.imp (fun h => h.symm) (fun h => h.symm))).symm
      rw [hX h,hY h,List.map_append,List.prod_append]
      simp only [mul_assoc,hc.left_comm]

theorem Track.seq (hx : Track Q P d E I n bs X) (hy : Track Q P d E I (n+bs.length) cs Y) :
    Track Q P d E I n (bs ++ cs) (fun h => Y h * X h) := by
  induction bs generalizing X n with
  | nil =>
    rw [Track] at hx
    simpa only [List.nil_append,hx,mul_one,List.length_nil,Nat.add_zero] using hy
  | cons b bs ih =>
    rw [Track] at hx
    obtain ⟨rs,zs,Z,hz,hq,hZ,hX⟩ := hx
    rw [List.cons_append,Track]
    rw [List.length_cons,show n+(bs.length+1) = n+1+bs.length by omega] at hy
    exact ⟨rs,zs,fun h => Y h * Z h,hz,hq,ih hZ hy,fun h => by rw [hX h,mul_assoc]⟩

end FourierSchur.QueryCutLevel

end
end

-- Query Key Static
section

/-! # Lemma 6.1. Static site-pair names and side bits in the cut schedule -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.QueryKey
open Finset QueryCapacity
open scoped Classical
variable {n d : ℕ} {S : Type} [Fintype S] [DecidableEq S]
  {row : Layer S d} {r t : Item S d} {s : S}

structure Static (row : Layer S d) : Prop where
  sep : ∀ r ∈ row, Disjoint r.1.A r.1.B
  tied : ∀ r ∈ row, ∀ t ∈ row, ∀ s ∈ r.1.sites, s ∈ t.1.sites →
    r.1.A = t.1.A ∧ r.1.B = t.1.B
  nonempty : ∀ r ∈ row, r.1.sites.Nonempty

variable {m : S → Bool} {h : ℝ} {zs : List (Wire S (Fin d))}

theorem link (hm : List.Forall₂ (QueryCutTemplate.Matches m h) row zs) (hr : r ∈ row) :
    ∃ g ∈ zs, g.1 = r.1 := by
  induction hm with
  | nil => simp at hr
  | @cons a b as bs hab _ ih =>
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨b,List.mem_cons_self,hab.1⟩
    obtain ⟨g,hg,he⟩ := ih hr
    exact ⟨g,List.mem_cons_of_mem _ hg,he⟩

theorem tied_of_pairwise (hs : zs.Pairwise (fun g t => QueryCut.Aligned g.1 t.1))
    {g w : Wire S (Fin d)} (hg : g ∈ zs) (hw : w ∈ zs)
    (hs₁ : s ∈ g.1.sites) (hs₂ : s ∈ w.1.sites) :
    g.1.A = w.1.A ∧ g.1.B = w.1.B := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hg
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hw
  rcases lt_trichotomy i j with h|rfl|h
  · exact (List.pairwise_iff_get.mp hs i j h).resolve_left
      (fun he => disjoint_left.mp he hs₁ hs₂)
  · exact ⟨rfl,rfl⟩
  · have he := (List.pairwise_iff_get.mp hs j i h).resolve_left
      (fun he => disjoint_left.mp he hs₂ hs₁)
    exact ⟨he.1.symm,he.2.symm⟩

theorem of_batch {E : Finset S} {I : Finset (Fin d)} {B : Finset ℕ}
    (hm : List.Forall₂ (QueryCutTemplate.Matches m h) row zs)
    (hb : QueryCut.Batch m h E I B zs) : Static row := by
  constructor
  · intro r hr
    obtain ⟨g,hg,he⟩ := link hm hr
    rw [← he]
    exact (hb.base.1 g hg).1.1
  · intro r hr t ht s h₁ h₂
    obtain ⟨g,hg,he⟩ := link hm hr
    obtain ⟨w,hw,hf⟩ := link hm ht
    rw [← he] at h₁
    rw [← hf] at h₂
    rw [← he,← hf]
    exact tied_of_pairwise hb.aligned hg hw h₁ h₂
  · intro r hr
    obtain ⟨g,hg,he⟩ := link hm hr
    rw [← he]
    exact (hb.live g hg).1

theorem Static.arms_eq (hs : Static row) (hr : r ∈ row) (he : s ∈ r.1.sites) :
    arms row s = r.1.sites := by
  ext x
  rw [arms,mem_filter]
  constructor
  · rintro ⟨_,w,hw,h₁,h₂⟩
    obtain ⟨ha,hb⟩ := hs.tied _ hr _ hw s he h₁
    rw [Rect.sites,ha,hb]
    exact h₂
  · exact fun hx => ⟨mem_univ _,r,hr,he,hx⟩

omit [Fintype S] in
theorem Static.side_left (hs : Static row) (hr : r ∈ row) (he : s ∈ r.1.A) :
    side row s = false := by
  apply decide_eq_false
  rintro ⟨w,hw,hb⟩
  have heq := (hs.tied _ hr _ hw s (mem_union_left _ he) (mem_union_right _ hb)).2
  rw [← heq] at hb
  exact disjoint_left.mp (hs.sep r hr) he hb

omit [Fintype S] in
theorem side_right (hr : r ∈ row) (he : s ∈ r.1.B) : side row s = true := by
  exact decide_eq_true ⟨r,hr,he⟩

omit [Fintype S] [DecidableEq S] in
theorem index_common (e : Fin n ≃ S) {A Z : Finset S} (ha : A.Nonempty) (hz : Z.Nonempty)
    (h : index e A = index e Z) : ∃ s ∈ A, s ∈ Z := by
  rw [index,index,dif_pos ha,dif_pos hz] at h
  have he := Fin.castSucc_injective _ h
  refine ⟨e ((A.image e.symm).min' (ha.image _)),?_,?_⟩
  · have hm := min'_mem (A.image e.symm) (ha.image _)
    obtain ⟨s,hs,heq⟩ := mem_image.mp hm
    rw [← heq,e.apply_symm_apply]
    exact hs
  · rw [he]
    have hm := min'_mem (Z.image e.symm) (hz.image _)
    obtain ⟨s,hs,heq⟩ := mem_image.mp hm
    rw [← heq,e.apply_symm_apply]
    exact hs

omit [Fintype S] in
theorem Static.index_eq (hs : Static row) (e : Fin n ≃ S) (hr : r ∈ row) (ht : t ∈ row)
    (he : index e r.1.sites = index e t.1.sites) : r.1.A = t.1.A ∧ r.1.B = t.1.B := by
  obtain ⟨s,h₁,h₂⟩ := index_common e (hs.nonempty r hr) (hs.nonempty t ht) he
  exact hs.tied r hr t ht s h₁ h₂

end FourierSchur.QueryKey

end
end

-- Query Segments Static
section

/-!
# A common three-frequency field for all control branches

The right letter masks are read from the template before any parameter
is chosen. The matrices of the individual connections can vary with it.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.QuerySegmentsStatic
open Finset TwistSites TwistData TwistSignal MixedConnection
open HilbertConnection QueryCapacity Connection QuerySegmentsWire
open QueryCutTemplate (Matches)
open QueryCut (Solid Aligned)

variable {S α : Type} [Fintype S] [Fintype α] [DecidableEq S] [LinearOrder α]
  {o : S → Bool} {E : Finset S} {h : ℝ} {I : Finset α} {sizes : Finset ℕ}
  {rs : List (Rect S α × Finset α)} {xs : List (Wire S α)}

def drive (o : S → Bool) (h t : ℝ) (r : Rect S α × Finset α) :=
  residue h (weighted o r.1.A r.1.B r.1.I r.2 t)

theorem commute (o : S → Bool) (h s t : ℝ) {r : Rect S α × Finset α}
    (hc : ∀ z ∈ rs, Apart r.1 z.1) :
    Commute (drive o h s r) (rs.map (drive o h t)).sum := by
  induction rs with
  | nil => simp
  | cons z zs ih =>
    rw [List.map_cons,List.sum_cons]
    refine Commute.add_right ?_ (ih (fun z hz => hc z (List.mem_cons_of_mem _ hz)))
    unfold drive residue weighted
    apply Commute.smul_left
    apply Commute.smul_left
    apply Commute.smul_right
    apply Commute.smul_right
    refine Commute.sum_left _ _ _ fun i hi => Commute.sum_left _ _ _ fun j hj =>
      Commute.sum_right _ _ _ fun u hu => Commute.sum_right _ _ _ fun v hv => ?_
    exact ((TwistTree.separate o (Or.symm (hc z (by simp))) hi hj hu hv).smul_left _).smul_right _

theorem supports (hm : List.Forall₂ (Matches o h) rs xs) :
    rs.map Prod.fst = xs.map Prod.fst := by
  induction hm with
  | nil => rfl
  | cons hz _ ih => rw [List.map_cons,List.map_cons,hz.1,ih]

theorem signal (hm : List.Forall₂ (Matches o h) rs xs)
    (hx : QueryCapacity.Batch o h E I sizes xs) :
    ∃ X : Signal (Op (Space S α)), X.limit (xs.map Prod.snd).prod ∧
      ∀ t, X.wave t = (rs.map (drive o h t)).sum := by
  induction hm with
  | nil =>
    refine ⟨QuerySegmentsWire.idle _,idle_limit _,fun t => ?_⟩
    simp [Signal.wave,QuerySegmentsWire.idle,Infinity.field]
  | cons hg hm ih =>
    rename_i r g rs gs
    have hd := (hx.1 g (by simp)).1.1
    obtain ⟨X,hX⟩ := models_exist o hd g.1.I r.2 h
    have he (t : ℝ) : X.wave t = drive o h t r := by
      rw [drive,← hg.1]
      exact (hX.rotated t).trans (field o hd _ _ _ _)
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hx.2
    obtain ⟨Y,hY,hey⟩ := ih ⟨fun z hz => hx.1 z (List.mem_cons_of_mem _ hz),hb⟩
    refine ⟨combine X Y,QuerySegmentsProduct.product (hX.limit_iff.mpr hg.2) hY ?_,fun t => ?_⟩
    · intro s t
      rw [he,hey]
      apply commute
      intro z hz
      have hz' : z.1 ∈ gs.map Prod.fst := by
        rw [← supports hm]
        exact List.mem_map_of_mem hz
      obtain ⟨u,hu,heq⟩ := List.mem_map.mp hz'
      rw [← hg.1,← heq]
      exact ha u hu
    · rw [wave_add,he,hey,List.map_cons,List.sum_cons]

def item (rs : List (Rect S α × Finset α)) (i : Fin rs.length) := (rs.get i).1

structure Regular (o : S → Bool) (rs : List (Rect S α × Finset α)) : Prop where
  pulse : Pulse (item rs)
  aligned : ∀ i j, Aligned (item rs i) (item rs j)
  live : ∀ i, (item rs i).sites.Nonempty ∧ (item rs i).I.Nonempty
  sides : ∀ i, (item rs i).A.Nonempty ∧ (item rs i).B.Nonempty
  solid : ∀ i, Solid o (item rs i).A ∧ Solid o (item rs i).B

theorem regular (hm : List.Forall₂ (Matches o h) rs xs) (hx : QueryCut.Batch o h E I sizes xs) :
    Regular o rs := by
  let f := finCongr hm.length_eq
  have hf (i) : item rs i = (xs.get (f i)).1 :=
    ((List.forall₂_iff_get.mp hm).2 i.val i.isLt (f i).isLt).1.symm
  refine ⟨⟨fun i => ?_,?_⟩,?_,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · rw [hf]; exact hx.base.pulse.1 (f i)
  · intro i j hij
    rw [hf,hf]
    exact hx.base.pulse.2 (f.injective.ne hij)
  · intro i j
    rw [hf,hf]
    rcases lt_trichotomy (f i) (f j) with h|h|h
    · exact List.pairwise_iff_get.mp hx.aligned _ _ h
    · rw [h]; exact .inr ⟨rfl,rfl⟩
    · rcases List.pairwise_iff_get.mp hx.aligned _ _ h with h|⟨h,k⟩
      · exact .inl h.symm
      · exact .inr ⟨h.symm,k.symm⟩
  · rw [hf]; exact hx.live _ (List.get_mem _ _)
  · rw [hf]; exact hx.sides _ (List.get_mem _ _)
  · rw [hf]; exact hx.solid _ (List.get_mem _ _)

end FourierSchur.QuerySegmentsStatic

end
end

-- Two Groups Coherent
section

/-!
# Concrete Hecke realization, uniform parameters and variable lengths

One balanced alphabet tree is chosen per dimension. The phase schedule
depends only on the precision and the common logarithmic size bound.
All amplitudes of the length, parameter and reference registers are
retained in the direct-sum error estimate.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.TwoGroupsCoherent
open Matrix Set PrefixCoordinates HeckeEncoding PhaseLogCoherent
open PhaseLogCalls PhaseLogInverse PhaseLogResult PhaseLogRetained
open TwoGroupsConclusion TwoGroupsSibling TwistTree

def canonical (d : ℕ) := (balanced_tree (Finset.univ : Finset (Fin d))).choose

theorem tree (d : ℕ) : Ordered (canonical d) ∧ Balanced (canonical d) ∧
    depth (canonical d) = Nat.clog 2 d := by
  simpa only [canonical,Finset.card_univ,Fintype.card_fin] using
    (balanced_tree (Finset.univ : Finset (Fin d))).choose_spec

def family (k d : ℕ) [Nonempty (Fin d)] := S k (canonical d)

theorem phases (k d : ℕ) [Nonempty (Fin d)] :
    family k d 0 = 1 ∧ ∀ x : Labels k d, ∃ φ : ℝ → ℝ,
      φ 0 = 0 ∧ ContinuousOn φ (Icc (-1:ℝ) 0) ∧
      ∀ h ∈ Icc (-1:ℝ) 0, family k d h *ᵥ (fun i => Wref k d 0 i x) =
        Transport.cis (φ h) • (fun i => Wref k d h i x) :=
  phase_path (HeckeCharacter.realization k d) (tree d).1 (tree d).2.1

theorem levels (k d : ℕ) [Nonempty (Fin d)] (h : ℝ) :
    ∃ (s : Site (Sites k)) (ls : List (List (O k d))),
      s.Valid ∧ s.leaves = (comb k).leaves ∧ height s ≤ Nat.clog 2 k + 2 ∧
      ls.length ≤ 2 * Nat.clog 2 k ∧ (∀ l ∈ ls, Layer Prod.fst Finset.univ h l) ∧
      Rounds (Slice Prod.fst h Finset.univ Finset.univ) ((Nat.clog 2 k+2) * Nat.clog 2 d)
        (eval Prod.fst h (canonical d) s) ∧
      eval Prod.fst h (canonical d) s * ls.flatten.reverse.prod = op k d (family k d h) :=
  TwoGroupsLevels.levels k (tree d).2.2 h

def act (k d : ℕ) [Nonempty (Fin d)] (n p : ℕ) (h : ℝ) :=
  run (family k d) (program n p h)

theorem coherent {A : ℝ} (ha : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ p n : ℕ, Odd p ∧ (p:ℝ) ≤ B*L ∧
        (∀ h ∈ Icc (-1:ℝ) 0, program n p h = (program n p (-1)).map (scale (-h)) ∧
          Inside h (program n p h) ∧ ((program n p h).length : ℝ) ≤ B*L^2) ∧
        ∀ (Γ : Type) [Fintype Γ] (k d : Γ → ℕ) [∀ j, Nonempty (Fin (d j))]
          (h : Γ → ℝ), (∀ j, h j ∈ Icc (-1:ℝ) 0) →
          (∀ j, (k j:ℝ) ≤ Real.exp L) → (∀ j, (d j:ℝ) ≤ Real.exp L) →
          (∀ j, ‖(Matrix.toEuclideanLin (run (family (k j) (d j)) (backwards (program n p (h j))) *
            Wref (k j) (d j) (h j) - Wref (k j) (d j) 0)).toContinuousLinearMap‖ ≤
              Real.exp (-A*L)) ∧
          ∀ x : ∀ j, Labels (k j) (d j) → ℂ,
            (∑ j, ∑ i, ‖(act (k j) (d j) n p (h j) *ᵥ (Wref (k j) (d j) 0 *ᵥ x j) -
              Wref (k j) (d j) (h j) *ᵥ x j) i‖ ^ 2) ≤
              Real.exp (-A*L)^2 * ∑ j, ∑ a, ‖x j a‖^2 := by
  obtain ⟨B,hB,hs⟩ := TwoGroupsClean.uniform ha
  refine ⟨B,hB,fun L hl => ?_⟩
  obtain ⟨p,n,hp,hp',hn⟩ := hs L hl
  refine ⟨p,n,hp,hp',?_,?_⟩
  · intro a ha
    obtain ⟨hr,hi,he,_⟩ := hn a ha
    exact ⟨hr,hi,he⟩
  intro Γ _ k d _ h hh hk hd
  have hm (j : Γ) := (hn _ (hh j)).2.2.2 (k j) (d j) (hk j) (hd j)
    (HeckeCharacter.realization (k j) (d j)) (canonical _) (tree _).1 (tree _).2.1
  constructor
  · intro j
    rw [run_reverse]
    exact (clm_reverse _ (hm j).1 (Wref (k j) (d j) 0) (Wref (k j) (d j) (h j))).trans_le
      (op_error (Real.exp_pos _).le (hm j).2)
  intro x
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (hm j).2 (x j)

end FourierSchur.TwoGroupsCoherent

end
end

-- Rect Create Assemble
section

/-! # Lemma 5.2. Reversible preparation of the controlled rectangular register -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RectCreate
open RectRegisters RectWire BitCircuit RoutingCircuit NandCompiler Model
open GridFlagAux (code_pair)
variable {N d v b : ℕ}

def output (i : Item N d v) :=
  ((copy i,i.metaData),i.last,pad i.last (SchurBasis.μ i.top).val,complete i)

theorem input_code (i : Item N d v) : code (initial i) = i.input := pkt_code _

theorem output_code (i : Item N d v) : code (output i) = join i.tag i.first := by
  rw [output,code_pair,code_pair,code_pair,code_pair,copy_code]
  have h : code (complete i) = (FourierCode.code N).output
      ⟨i.last,i.L.R,Tableaux.standardize i.top,i.L.S⟩ := pkt_code _
  rw [h]
  rfl

theorem forward (he : N = d*v) (hd : d ≤ N+1) (hv : v ≤ N+1)
    (ho : From (copy (N:=N) (d:=d) (v:=v)) order b)
    (hm : From (copy (N:=N) (d:=d) (v:=v)) Item.metaData b) :
    From initial (output (N:=N) (d:=d) (v:=v)) (2*b+2+(N*4+1)*per N) := by
  let x := fun i : Item N d v => (initial i,copy i,i.metaData,order i,header i)
  have hc := copy_cost (N:=N) (d:=d) (v:=v)
  have hw : From initial x (2*b+2) := by
    have h := (From.self initial).pair (hc.pair ((hc.trans hm).pair
      ((hc.trans ho).pair (header_cost he))))
    exact h.weaken (by omega)
  have hx := From.self x
  have hq := complete_cost hd hv hx.fst hx.snd.snd.snd.fst hx.snd.snd.snd.snd.snd.snd
  refine hw.trans ?_
  refine ((hx.snd.fst.pair hx.snd.snd.fst).pair
    (hx.snd.snd.snd.snd.fst.pair (hx.snd.snd.snd.snd.snd.fst.pair hq))).weaken ?_
  omega

theorem inverse :
    From (output (N:=N) (d:=d) (v:=v)) initial ((N*4+1)*per N) := by
  have h := From.self (output (N:=N) (d:=d) (v:=v))
  exact restore_cost h.fst.fst h.snd.snd.snd

end FourierSchur.RectCreate

end
end

-- Rect Replace
section

/-! # Lemma 5.2. A clean reversible replacement on the actual FJ registers -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.RectReplace
open RectRegisters RectWire BitCircuit
open Tableaux (Word)
variable {N d v : ℕ}

abbrev Tags (N d v : ℕ) :=
  Packet N × Fin (N+1) × Word N (v+N) × Word N (v+N) × Word N (d+N) × Word N (d+N)

abbrev Body (N d : ℕ) :=
  (Fin (N+1) × Word N d) × Fin (N+1) × Word N (d+N) × Packet N

def allowance (N : ℕ) := 40*N*(Nat.clog 2 (N+1)+1)

def budget (N : ℕ) :=
  192*(2*RectWire.budget N + (N*4+1)*RectCreate.per N) + 3*allowance N

theorem wide (m N : ℕ) (h : m ≤ N) : Nat.clog 2 (m+N) ≤ Nat.clog 2 (N+1)+1 := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2),pow_succ]
  have := Nat.le_pow_clog (by decide : 1 < 2) (N+1)
  omega

theorem fin_width (m : ℕ) : width (Fin m) = Nat.clog 2 m := rfl

theorem registers (hN : 2 ≤ N) (hd : d ≤ N) (hv : v ≤ N) :
    width (Tags N d v × Body N d) + width (Body N d) ≤ allowance N := by
  simp only [Tags,Body,Word,Packet,LabelConversion.packed_width,
    width_product,width_function,fin_width,Fintype.card_fin]
  let L := Nat.clog 2 (N+1)
  have hl : L+1 ≤ N*(L+1) := Nat.le_mul_of_pos_left _ (by omega)
  have hb : Nat.clog 2 d ≤ L+1 := (Nat.clog_mono_right 2 (by omega : d ≤ N+1)).trans
    (Nat.le_succ _)
  unfold allowance
  nlinarith only [hl,hN,Nat.mul_le_mul_left N (wide d N hd),
    Nat.mul_le_mul_left N (wide v N hv),Nat.mul_le_mul_left N hb,Nat.zero_le L,
    Nat.zero_le (N*L)]

theorem budget_bound : ∃ C : ℕ, ∀ N, 2 ≤ N →
    budget N ≤ C*N*(Nat.clog 2 (N+1)+1)^3 := by
  obtain ⟨C,h⟩ := RectWire.budget_bound
  refine ⟨384*C+100000,fun N hN => ?_⟩
  let L := Nat.clog 2 (N+1)
  have hl : L+1 ≤ N*(L+1) := Nat.le_mul_of_pos_left _ (by omega)
  have hc : L+1 ≤ (L+1)^3 := Nat.le_self_pow (by decide) _
  unfold budget RectCreate.per allowance
  nlinarith only [h N hN,hl,Nat.mul_le_mul_left N hc,hN,Nat.zero_le L,Nat.zero_le (N*L)]

theorem physical (he : N = d*v) (hd : 2 ≤ d) (hv : 1 ≤ v) :
    Reach (source (N:=N) (v:=v) hd) (target hd) (budget N) := by
  have hd' : d ≤ N := (Nat.le_mul_of_pos_right d hv).trans_eq he.symm
  have hv' : v ≤ N := (Nat.le_mul_of_pos_left v (by omega : 0 < d)).trans_eq he.symm
  have hb := backward hd (Nat.le_succ_of_le hd') (Nat.le_succ_of_le hv')
    (RectWire.ordered he hd hv) (RectWire.metadata he hd hv)
  have h := Reach.of_from (forward hd) hb
  simp only [source_eq,target_eq] at h
  apply h.mono
  rw [zero_add]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left 3 (registers (hd.trans hd') hd' hv'))

end FourierSchur.RectReplace

end
end

-- Hodge Middle
section

/-! # D.3. Coherent complementary map on the two ordered halves -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HodgeMiddle
open HodgeCode RectSpec Model NandCompiler BitCircuit

def cost (N d v : ℕ) := bill N d v (HodgeComplement.cost N d v)

theorem reach (N d v : ℕ) (hN : N = d*v) (hd : 2 ≤ d) (hv : 1 ≤ v) :
    Reach (fun p : Pair N d v => ket (code (p.C,p.Z)))
      (fun p => kernel p.m p.u p.a p.b p.y p.z • ket (code (p.C,p.Y))) (cost N d v) :=
  assemble (N:=N) (d:=d) (v:=v) (s:=HodgeComplement.cost N d v)
    (HodgeComplement.from_prefix N d v hN hd hv)
    (HodgeComplement.from_suffix N d v hN hd hv)

theorem cost_le (N d v : ℕ) (hN : N = d*v) (hd : 2 ≤ d) (hv : 1 ≤ v) :
    cost N d v ≤ 10000000000000*(N+1)*(Nat.clog 2 (N+1)+1)^3 :=
  bill_le hN hd hv (HodgeComplement.cost_bound N d v hN hd hv)

end FourierSchur.HodgeMiddle

end
end

-- Cut Insert Exists
section

/-! Legal insertion on the interlacing support. Retained letters have
no effect on the residual tableau. Only the inequality immediately above
the inserted row needs the interlacing hypothesis. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.CutInsert
open HeckeEncoding HeckeSplit AlphabetMask CutRatioDelete CutLaw
open HeckeFactor (U)
open ThresholdProject (chosenMask)
open AlphabetRestriction (lengths)
open Finset
variable {k m n r d : ℕ} {t : ℝ}

open CutRatioUnique

variable {p : Labels k (r+d+1)} {a : Labels m (r+d)} {z : Residual m r d}
  {e : Bool → Fin m → Fin k}

def Interlaces (a : Labels m (r+d)) (z : Residual m r d) : Prop :=
  ∀ f b i, i < d → input f b a (r+i) ≤ output f b z i

def expanded (e : Bool → Fin m → Fin k) (z : Residual m r d)
    (b : Bool) (i : Fin k) : Fin r ⊕ ℕ :=
  if h : i ∈ Set.range (e b) then flat z b h.choose else Sum.inr d

theorem expanded_kept (ha : Deletes (r+d) p a e) (z : Residual m r d)
    (b : Bool) (i : Fin m) : expanded e z b (e b i) = flat z b i := by
  have h : e b i ∈ Set.range (e b) := Set.mem_range_self _
  rw [expanded,dif_pos h,(ha.mono b).injective h.choose_spec]

theorem expanded_lt (e : Bool → Fin m → Fin k) (z : Residual m r d)
    (b : Bool) (i : Fin k) (j : ℕ) (h : expanded e z b i = Sum.inr j) : j < d+1 := by
  unfold expanded at h
  split at h
  · exact (flat_lt z b _ _ h).trans (Nat.lt_succ_self d)
  · exact (Sum.inr.inj h) ▸ Nat.lt_succ_self d

theorem expanded_last (ha : Deletes (r+d) p a e) (z : Residual m r d)
    (b : Bool) (i : Fin k) : row p b i = r+d ↔ expanded e z b i = Sum.inr d := by
  by_cases h : i ∈ Set.range (e b)
  · rw [expanded,dif_pos h]
    exact iff_of_false ((ha.kept b i).mp h) (fun hh => lt_irrefl d (flat_lt z b _ _ hh))
  · rw [expanded,dif_neg h]
    exact iff_of_true (by by_contra hn; exact h ((ha.kept b i).mpr hn)) rfl

theorem tally_last (ha : Deletes (r+d) p a e) (z : Residual m r d)
    (b : Bool) (f : ℕ) : tally (expanded e z b) f d = input f b p (r+d) := by
  rw [tally,input_card]
  exact congrArg card (filter_congr fun i _ => and_congr_right' (expanded_last ha z b i).symm)

theorem tally_upper (ha : Deletes (r+d) p a e) (z : Residual m r d)
    (b : Bool) (f : ℕ) (i : ℕ) (hi : i < d) :
    tally (expanded e z b) f i = output (trim f b p) b z i :=
  tally_trim ha _ (expanded_kept ha z) (fun b i => (expanded_last ha z b i).mp) f b i hi

theorem tally_zero (e : Bool → Fin m → Fin k) (z : Residual m r d)
    (b : Bool) (f : ℕ) (i : ℕ) (hi : d < i) : tally (expanded e z b) f i = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro a ha
  exact not_lt.mpr hi (expanded_lt e z b a i (mem_filter.mp ha).2.2)

theorem expanded_order (ha : Deletes (r+d) p a e) (hz : Interlaces a z)
    (b : Bool) (f : ℕ) : Antitone (tally (expanded e z b) f) := by
  intro i j hij
  rcases lt_trichotomy j d with hj|rfl|hj
  · rw [tally_upper ha z b f j hj,tally_upper ha z b f i (hij.trans_lt hj)]
    exact input_mono _ _ _ hij
  · rcases hij.eq_or_lt with rfl|hi
    · exact le_rfl
    rw [tally_last ha,tally_upper ha z b f i hi]
    calc
      _ ≤ input f b p (r+i) := input_mono f b p (Nat.add_le_add_left hi.le _)
      _ = input (trim f b p) b a (r+i) := (input_trim ha f b _ (Nat.add_lt_add_left hi _)).symm
      _ ≤ _ := hz _ _ _ hi
  · rw [tally_zero e z b f j hj]
    exact Nat.zero_le _

theorem trim_final (ha : Deletes (r+d) p a e) (b : Bool) : trim k b p = m := by
  rw [trim,input_total _ le_rfl]
  have h := delete_size ha
  omega

theorem expanded_final (ha : Deletes (r+d) p a e) (z : Residual m r d) :
    tally (expanded e z false) k = tally (expanded e z true) k := by
  funext i
  rcases lt_trichotomy i d with hi|rfl|hi
  · rw [tally_upper ha z false k i hi,tally_upper ha z true k i hi,
      trim_final ha,trim_final ha,output_total _ le_rfl,output_total _ le_rfl]
  · rw [tally_last ha,tally_last ha,input_total _ le_rfl,input_total _ le_rfl]
  · rw [tally_zero e z false k i hi,tally_zero e z true k i hi]

theorem inserts_exists (ht : 1 < t) (ha : Deletes (r+d) p a e) (hz : Interlaces a z) :
    ∃ y : Residual k r (d+1), Inserts p y a z := by
  obtain ⟨y,hy⟩ := realize_flat _ (expanded_lt e z) (expanded_order ha hz) (expanded_final ha z)
  refine ⟨y, of_flat ht ha ?_ ?_⟩
  · rw [hy]
    exact expanded_kept ha z
  · rw [hy]
    exact fun b i => (expanded_last ha z b i).mp

theorem inserts_unique (ht : 1 < t) (ha : Deletes (r+d) p a e) (hz : Interlaces a z) :
    ∃! y : Residual k r (d+1), Inserts p y a z := by
  obtain ⟨y,h⟩ := inserts_exists ht ha hz
  exact ⟨y,h,fun _ h' => long_unique h' h⟩

end FourierSchur.CutInsert

end
end

-- Cut Insert Recorded
section

/-! The lower steps are reinserted at their original times even after
several successive deletions. Both masks are read on the original clock. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.CutInsert
open HeckeEncoding HeckeSplit AlphabetMask CutRatioDelete CutLaw
open HeckeFactor (U)
open ThresholdProject (chosenMask)
open AlphabetRestriction (lengths)
open Finset
variable {k m n r d : ℕ} {t : ℝ}

variable {c u : ℕ}

structure Upper (p : Labels k c) (a : Labels m u)
    (e : Bool → Fin m → Fin k) : Prop where
  mono : ∀ b, StrictMono (e b)
  kept : ∀ b i, i ∈ Set.range (e b) ↔ row p b i < u
  rows : ∀ b i, row p b (e b i) = row a b i

def Recorded (p : Labels k (r+c)) (y : Residual k r c)
    (a : Labels m (r+d)) (z : Residual m r d) : Prop :=
  ∃ e, Upper p a e ∧
    (∀ b i, flat y b (e b i) = flat z b i) ∧
    (∀ b i, r+d ≤ row p b i → flat y b i = Sum.inr (row p b i - r))

theorem Upper.card {p : Labels k c} {a : Labels m u} {e : Bool → Fin m → Fin k}
    (h : Upper p a e) (b : Bool) :
    m = (univ.filter fun i => row p b i < u).card := by
  rw [← Fintype.card_fin m,← card_univ]
  refine card_bij (fun j _ => e b j) ?_ (fun _ _ _ _ he => (h.mono b).injective he) ?_
  · exact fun j _ => mem_filter.mpr ⟨mem_univ _,(h.kept b _).mp (Set.mem_range_self _)⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := (h.kept b i).mpr (mem_filter.mp hi).2
    exact ⟨j,mem_univ _,rfl⟩

theorem Upper.unique {p : Labels k c} {a a' : Labels m u} {e e' : Bool → Fin m → Fin k}
    (h : Upper p a e) (h' : Upper p a' e') : a = a' ∧ e = e' := by
  have he : e = e' := by
    funext b
    apply ((h.mono b).range_inj (h'.mono b)).mp
    ext i
    rw [h.kept,h'.kept]
  subst e'
  exact ⟨CutRatioUnique.row_ext fun b i => (h.rows b i).symm.trans (h'.rows b i),rfl⟩

theorem Upper.lift {p : Labels k (c+1)} {q : Labels n c} {a : Labels m u}
    {f : Bool → Fin n → Fin k} {e : Bool → Fin m → Fin n}
    (h : Upper q a e) (hu : u ≤ c) (hq : Deletes c p q f) :
    Upper p a (fun b => f b ∘ e b) := by
  refine ⟨fun b => (hq.mono b).comp (h.mono b),?_,fun b i => (hq.rows b _).trans (h.rows b i)⟩
  intro b i
  constructor
  · rintro ⟨j,rfl⟩
    rw [Function.comp_apply,hq.rows,h.rows]
    exact row_lt a b j
  · intro hi
    obtain ⟨j,rfl⟩ := (hq.kept b i).mpr (hi.trans_le hu).ne
    rw [hq.rows] at hi
    obtain ⟨l,rfl⟩ := (h.kept b j).mpr hi
    exact ⟨l,rfl⟩

theorem Recorded.refl (p : Labels k (r+d)) (y : Residual k r d) : Recorded p y p y :=
  ⟨fun _ => id,⟨fun _ => strictMono_id,
    fun b i => iff_of_true ⟨i,rfl⟩ (row_lt p b i),fun _ _ => rfl⟩,fun _ _ => rfl,
    fun b i h => (not_lt.mpr h (row_lt p b i)).elim⟩

theorem Recorded.lift {p : Labels k (r+c+1)} {y : Residual k r (c+1)}
    {q : Labels n (r+c)} {x : Residual n r c} {a : Labels m (r+d)} {z : Residual m r d}
    (h : Recorded q x a z) (hd : d ≤ c) (hy : Inserts p y q x) :
    Recorded (c := c+1) (r := r) p y a z := by
  obtain ⟨e,hq,hk,hl⟩ := h
  have hf := hy.choose_spec.choose_spec.1
  have hm := hy.choose_spec.choose_spec.2.2.2
  refine ⟨_,hq.lift (by omega) hf,fun b i => (flat_short hf hy b _).trans (hk b i),?_⟩
  intro b i hi
  by_cases hh : row p b i = r+c
  · rw [hh,Nat.add_sub_cancel_left]
    exact (aligned_iff.mp hm b i).mp hh
  obtain ⟨j,rfl⟩ := (hf.kept b i).mpr hh
  rw [hf.rows] at hi
  rw [flat_short hf hy,hf.rows]
  exact hl _ _ hi

theorem Recorded.output_unique {p : Labels k (r+c)} {y y' : Residual k r c}
    {a : Labels m (r+d)} {z : Residual m r d}
    (h : Recorded p y a z) (h' : Recorded p y' a z) : y = y' := by
  obtain ⟨e,hq,hk,hl⟩ := h
  obtain ⟨f,hq',hk',hl'⟩ := h'
  obtain rfl := (hq.unique hq').2
  apply flat_ext
  intro b i
  rcases lt_or_ge (row p b i) (r+d) with hi|hi
  · obtain ⟨j,rfl⟩ := (hq.kept b i).mpr hi
    exact (hk b j).trans (hk' b j).symm
  · exact (hl b i hi).trans (hl' b i hi).symm

theorem Recorded.input_unique {p : Labels k (r+c)} {y : Residual k r c}
    {a a' : Labels m (r+d)} {z z' : Residual m r d}
    (h : Recorded p y a z) (h' : Recorded p y a' z') : a = a' ∧ z = z' := by
  obtain ⟨e,hq,hk,_⟩ := h
  obtain ⟨f,hq',hk',_⟩ := h'
  obtain ⟨rfl,rfl⟩ := hq.unique hq'
  exact ⟨rfl,flat_ext fun b i => (hk b i).symm.trans (hk' b i)⟩

end FourierSchur.CutInsert

end
end

-- Cut Ratio
section

/-! Lemma 5.6, amplitude comparison for a single appended row. The
residual row numbers and the threshold are zero-based. The identities
are for the actual alphabet split and the delete/split/insert matrix. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutRatio
open HeckeEncoding HeckeFactor HeckeSplit
open CutRatioDelete CutRatioSmall CutRatioPrefix CutRatioProjection
open AlphabetMask (low)
open CutLaw (input output)
open ThresholdProject (chosenMask)

variable {k r d m Δ M : ℕ} {t : ℝ}

theorem residual_dominates (ht : 1 < t)
    {p : Labels k (r+d+1)} {y : Residual k r (d+1)} (hal : Aligned p y)
    (u : Labels y.1.1.val (d+1)) (hu : U (low r (d+1)) k t ⟨y.1,u⟩ p ≠ 0) :
    Dominates d y.2 u := by
  intro b g hg
  obtain ⟨f,_,he⟩ := time_surj (chosenMask b y.1) hg
  rw [← he]
  change output f b y d ≤ output f b (⟨y.1,u⟩ : Residual k r (d+1)) d
  rw [← align_prefix hal]
  exact CutLaw.support ht f b d (Nat.lt_succ_self _) p ⟨y.1,u⟩ hu

theorem inserted_ratio (ht : 1 < t) {p : Labels k (r+d+1)} {y : Residual k r (d+1)}
    {a : Labels m (r+d)} {z : Residual m r d} (h : Inserts p y a z) :
    gamma t d y.2 • U (low r (d+1)) k t y p =
      gamma t (r+d) p • U (low r d) m t z a := by
  apply CutRatioProjection.ratio ht h
  obtain ⟨_,_,_,_,_,hal⟩ := h
  exact residual_dominates ht hal

theorem aligned_ratio (ht : 1 < t) {p : Labels k (r+d+1)} {y : Residual k r (d+1)}
    (h : Aligned p y) :
    gamma t d y.2 • U (low r (d+1)) k t y p =
      gamma t (r+d) p • CutInsert.V k r d t y p := by
  obtain ⟨m,a,z,hins⟩ := CutInsert.aligned_exists ht h
  rw [CutInsert.V_apply t hins]
  exact inserted_ratio ht hins

theorem matched (ht : 1 < t) (_hd : 0 < d) (hΔ : Δ ≤ d)
    (p : Labels k (r+d+1)) (y : Residual k r (d+1)) (h : Matches Δ p y) :
    small t Δ d y.2 • U (low r (d+1)) k t y p =
      small t (r+Δ) (r+d) p • CutInsert.V k r d t y p :=
  CutRatioPair.cancel_matched ht hΔ h (aligned_ratio ht (aligned_of_matches hΔ h))

theorem input_bound (ht : 1 < t) (hΔ : 0 < Δ) (hle : 2*Δ ≤ d)
    (hd : r+d ≤ 2*M) (hk : k ≤ M) (p : Labels k (r+d+1)) :
    RowCut.DiagonalEntry (t⁻¹^2) Δ (4*M+4*M*M) (small t (r+Δ) (r+d) p) :=
  small_bound ht hΔ (by omega) (by omega) hd hk p

theorem output_bound (ht : 1 < t) (hΔ : 0 < Δ) (hle : 2*Δ ≤ d)
    (hd : r+d ≤ 2*M) (hk : k ≤ M) (y : Residual k r (d+1)) :
    RowCut.DiagonalEntry (t⁻¹^2) Δ (4*M+4*M*M) (small t Δ d y.2) :=
  small_bound ht hΔ (by omega) (by omega) (by omega) ((Nat.le_of_lt_succ y.1.1.isLt).trans hk) y.2

theorem diagonal_positive (ht : 1 < t) (hΔ : Δ ≤ d)
    (p : Labels k (r+d+1)) (y : Residual k r (d+1)) :
    0 < small t (r+Δ) (r+d) p ∧ 0 < small t Δ d y.2 := by
  have h {m n a : ℕ} (z : Labels m (n+1)) (ha : a ≤ n) : 0 < small t a n z :=
    Real.sqrt_pos.mpr (Finset.prod_pos fun _ hi => term_pos ht z
      (lt_of_lt_of_le (Finset.mem_range.mp hi) ha))
  exact ⟨h p (Nat.add_le_add_left hΔ _),h y.2 hΔ⟩

theorem diagonal_close (ht : 1 < t) (hΔ : 0 < Δ) (hle : 2*Δ ≤ d)
    (hd : r+d ≤ 2*M) (hk : k ≤ M)
    (hsmall : ((4*M+4*M*M : ℕ) : ℝ)*(t⁻¹^2)^Δ ≤ 1/2)
    (p : Labels k (r+d+1)) (y : Residual k r (d+1)) :
    |small t (r+Δ) (r+d) p - 1| + |small t Δ d y.2 - 1| ≤
      4*(((4*M+4*M*M : ℕ) : ℝ)*(t⁻¹^2)^Δ) := by
  have hq : t⁻¹^2 < 1 := pow_lt_one₀ (inv_pos.mpr (zero_lt_one.trans ht)).le
    (inv_lt_one_of_one_lt₀ ht) (by decide)
  have hi := RowCut.entry_close (sq_nonneg _) hq hsmall (input_bound ht hΔ hle hd hk p)
  have ho := RowCut.entry_close (sq_nonneg _) hq hsmall (output_bound ht hΔ hle hd hk y)
  exact (add_le_add hi ho).trans_eq (by ring)

end FourierSchur.CutRatio

end
end

-- Init Exact
section

/-! # Appendix D.4. The sharp operator norm on the worst Fourier shape -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical
namespace FourierSchur.InitExact
open Matrix Tableaux HeckePermutation InitFlag InitOverlap
variable {k d : ℕ}

theorem single {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (D : Matrix Y X ℂ) (p : X → ℝ)
    (h : Dᴴ * D = diagonal (fun i => (p i : ℂ))) (i : X) :
    0 ≤ p i ∧ p i ≤ ‖D.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
  let ψ := EuclideanSpace.single i (1 : ℂ)
  have he : ‖D.toEuclideanLin.toContinuousLinearMap ψ‖ ^ 2 = p i := by
    rw [CutWidthProjection.norm_diagonal D p h]
    rw [Finset.sum_eq_single i]
    · simp [ψ]
    · intro j _ hji
      simp [ψ,hji]
    · simp
  have hl := D.toEuclideanLin.toContinuousLinearMap.le_opNorm ψ
  rw [show ‖ψ‖ = 1 by simp [ψ],mul_one] at hl
  rw [← he]
  exact ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) hl _⟩

theorem mode {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [Fintype Z] [DecidableEq Z] {A B : Matrix Y X ℂ} (ha : Aᴴ * A = 1)
    (hb : Bᴴ * B = 1) (U : Matrix Z X ℂ) (hv : U * Uᴴ = 1) (c : Z → ℝ)
    (h : Aᴴ * B = Uᴴ * Matrix.diagonal (fun i => (c i : ℂ)) * U) (l : Z) :
    0 ≤ 2 * (1 - c l) ∧
      2 * (1 - c l) ≤ ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
  have h1 : (A * Uᴴ)ᴴ * (A * Uᴴ) = 1 := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ A,ha,Matrix.one_mul,hv]
  have h2 : (B * Uᴴ)ᴴ * (B * Uᴴ) = 1 := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc Bᴴ B,hb,Matrix.one_mul,hv]
  have h3 : (A * Uᴴ)ᴴ * (B * Uᴴ) = diagonal (fun i => (c i : ℂ)) := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ B,h,Matrix.mul_assoc _ U Uᴴ,
      hv,Matrix.mul_one,← Matrix.mul_assoc,hv,Matrix.one_mul]
  have hs := single (A * Uᴴ - B * Uᴴ) (fun i => 2*(1-c i)) (InitNorm.gram (c:=c) h1 h2 h3) l
  have he := InitNorm.right_isometry (A - B) Uᴴ
    (by rw [Matrix.conjTranspose_conjTranspose,hv])
  rw [Matrix.sub_mul] at he
  exact ⟨hs.1,hs.2.trans (pow_le_pow_left₀ (norm_nonneg _) he 2)⟩

theorem entry (hd : 0 < d) (hk : k ≤ d) (l : FourierLabel k) :
    0 ≤ 2 * (1 - factor d l.1) ∧
      2 * (1 - factor d l.1) ≤
        ‖(J k d - clean (V k d)).toEuclideanLin.toContinuousLinearMap‖ ^ 2 :=
  mode (J_iso k hd) (clean_iso hk) (F k) (F_iso k).2 (fun p => factor d p.1)
    (equation_D_4 hk) l

theorem worst_shape (hd : 0 < d) (hk : k ≤ d) :
    IsGreatest (Set.range (fun a : Shape k => 2 * (1 - factor d a)))
      (‖(J k d - clean (V k d)).toEuclideanLin.toContinuousLinearMap‖ ^ 2) := by
  have : Nonempty (FourierLabel k) :=
    Fintype.card_pos_iff.mp ((YoungComplete.label_count k).symm ▸ Fintype.card_pos (α:=Perm k))
  obtain ⟨l,_,hl⟩ := Finset.exists_max_image Finset.univ
    (fun l : FourierLabel k => 2 * (1 - factor d l.1)) Finset.univ_nonempty
  have h := entry hd hk l
  constructor
  · refine ⟨l.1,le_antisymm h.2 ?_⟩
    refine InitEstimate.conjugate (J_iso k hd) (clean_iso hk)
      (δ:=1 - factor d l.1) (by linarith only [h.1]) (F k)
      (F_iso k).1 (F_iso k).2 (fun i => factor d i.1) ?_ (equation_D_4 hk)
    intro i
    linarith only [hl i (Finset.mem_univ i)]
  · rintro _ ⟨a,rfl⟩
    obtain ⟨P⟩ := YoungIrrep.nonempty_syt a
    exact (entry hd hk ⟨a,P,P⟩).2

end FourierSchur.InitExact

end
end

-- Init Coherent
section

/-! # Algorithm 5.3. The two flag estimates uniformly over all lengths -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical
namespace FourierSchur.InitCoherent
open Matrix Tableaux HeckePermutation InitFlag InitOverlap InitHalving InitStep InitDecay
open HeckeEncoding (Labels principal)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X Y Z : ι → Type}
variable [∀ i, Fintype (Y i)] [∀ i, DecidableEq (X i)]

theorem iso (A : ∀ i, Matrix (Y i) (X i) ℂ) (h : ∀ i, (A i)ᴴ * A i = 1) :
    (blockDiagonal' A)ᴴ * blockDiagonal' A = 1 := by
  rw [blockDiagonal'_conjTranspose,← blockDiagonal'_mul]
  simp_rw [h]
  exact blockDiagonal'_one

theorem gram (A B : ∀ i, Matrix (Y i) (X i) ℂ)
    (c : ∀ i, X i → ℂ) (h : ∀ i, (A i)ᴴ * B i = diagonal (c i)) :
    (blockDiagonal' A)ᴴ * blockDiagonal' B = diagonal (fun p => c p.1 p.2) := by
  rw [blockDiagonal'_conjTranspose,← blockDiagonal'_mul]
  simp_rw [h]
  exact blockDiagonal'_diagonal c

end

variable {M d b j r : ℕ} {L : ℝ}
abbrev Length (M : ℕ) := Fin (M+1)

def start (M d : ℕ) :
    Matrix (Σ i : Length M, Register i.val d) (Σ i : Length M, Perm i.val) ℂ :=
  blockDiagonal' (fun i : Length M => J i.val d)

def target (M d : ℕ) :
    Matrix (Σ i : Length M, Register i.val d) (Σ i : Length M, Perm i.val) ℂ :=
  blockDiagonal' (fun i : Length M => clean (V i.val d))

def full (M : ℕ) :
    Matrix (Σ i : Length M, FourierLabel i.val) (Σ i : Length M, Perm i.val) ℂ :=
  blockDiagonal' (fun i : Length M => F i.val)

theorem full_rows (M : ℕ) : full M * (full M)ᴴ = 1 := by
  rw [full,blockDiagonal'_conjTranspose,← blockDiagonal'_mul]
  simp_rw [fun i => (F_iso i).2]
  exact blockDiagonal'_one

theorem initial_gram (hm : M ≤ d) :
    (start M d)ᴴ * target M d = (full M)ᴴ *
      diagonal (fun p => (factor d p.2.1 : ℂ)) * full M := by
  rw [start,target,full,blockDiagonal'_conjTranspose,blockDiagonal'_conjTranspose,
    ← blockDiagonal'_mul]
  have he := blockDiagonal'_diagonal
    (fun i : Length M => fun p : FourierLabel i.val => (factor d p.1 : ℂ))
  rw [← he,← blockDiagonal'_mul,← blockDiagonal'_mul]
  exact congrArg blockDiagonal' (funext fun i : Length M =>
    equation_D_4 (show i.val ≤ d by omega))

theorem initialization (hd : 0 < d) (hm : M ≤ d) :
    ‖(start M d - target M d).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
      4*(M:ℝ)^2/d := by
  have h1 : (start M d)ᴴ * start M d = 1 :=
    iso (fun i : Length M => J i.val d) (fun i => J_iso i.val hd)
  have h2 : (target M d)ᴴ * target M d = 1 :=
    iso (fun i : Length M => clean (V i.val d)) (fun i => clean_iso (show i.val ≤ d by omega))
  have h3 : (full M)ᴴ * full M = 1 := iso (fun i : Length M => F i.val) (fun i => (F_iso i.val).1)
  rw [show 4*(M:ℝ)^2/d = 2*(2*(M:ℝ)^2/d) by ring]
  refine InitEstimate.conjugate h1 h2 (by positivity) (full M) h3 (full_rows M)
    (fun p => factor d p.2.1) ?_ (initial_gram hm)
  rintro ⟨i,l⟩
  apply le_trans _ (InitEstimate.lower l.1 hd (by omega))
  apply sub_le_sub_left
  have hi : i.val ≤ M := by omega
  gcongr

abbrev Output (M j : ℕ) := Σ i : Length M,
  AlphabetMask.Pair i.val j ⊕ AlphabetMask.Pair i.val (2*j)

abbrev Inputs (M r : ℕ) := Σ i : Length M, Labels i.val r

def halve (M : ℕ) (h : r ≤ j) (t : ℝ) :
    Matrix (Output M j) (Inputs M r) ℂ :=
  blockDiagonal' fun i : Length M =>
    step (k:=i.val) h (show j ≤ 2*j by omega) t

def nextStage (M : ℕ) (h : r ≤ j) :
    Matrix (Output M j) (Inputs M r) ℂ :=
  blockDiagonal' fun i : Length M => ideal (k:=i.val) h (2*j)

theorem next_iso (M : ℕ) (h : r ≤ j) :
    (nextStage M h)ᴴ * nextStage M h = 1 :=
  iso (fun i : Length M => ideal (k:=i.val) h (2*j)) (fun i => ideal_iso i.val (2*j) h)

theorem halve_iso (M : ℕ) (h : r ≤ j) {t : ℝ} (ht : 0 < t) :
    (halve M h t)ᴴ * halve M h t = 1 :=
  iso (fun i : Length M => step (k:=i.val) h (show j ≤ 2*j by omega) t)
    (fun i => step_iso i.val h (by omega) ht)

def amplitude (M r j : ℕ) (t : ℝ) (p : Inputs M r) : ℝ :=
  AlphabetRestriction.coefficient p.2.1.val (principal t (2*j))
    (Fin.castLE (show j ≤ 2*j by omega))

theorem halve_gram (M : ℕ) (h : r ≤ j) {t : ℝ} (ht : 0 < t) :
    (nextStage M h)ᴴ * halve M h t =
      Matrix.diagonal (fun p => (amplitude M r j t p : ℂ)) := by
  have hc : j ≤ 2*j := by omega
  exact gram (fun i : Length M => ideal (k:=i.val) h (2*j))
    (fun i => step (k:=i.val) h hc t) (fun i => scale (k:=i.val) r hc t)
    (fun i => step_overlap i.val h hc ht)

theorem amplitude_lower (M : ℕ) (hb : 1 ≤ b) (hj : 0 < j)
    (hr : r + Encoding.up r b ≤ j) (hl : 0 < L) (p : Inputs M r) :
    1 - M * Real.exp (-2*Real.pi*L^2) ≤ amplitude M r j (parameter b j L) p := by
  have hi : (p.1.val:ℝ) ≤ M := by exact_mod_cast (show p.1.val ≤ M by omega)
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hi
    (Real.exp_pos (-2*Real.pi*L^2)).le) 1) (InitDecay.lower hb hj hr hl p.2)

theorem halving (M : ℕ) (hb : 1 ≤ b) (hj : 0 < j)
    (hr : r + Encoding.up r b ≤ j) (hl : 0 < L) :
    ‖(nextStage M (show r ≤ j by omega) -
      halve M (show r ≤ j by omega) (parameter b j L)).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
      2 * (M * Real.exp (-2*Real.pi*L^2)) := by
  have ht := zero_lt_one.trans (greater hb hj hl)
  have h : r ≤ j := by omega
  exact InitNorm.estimate (next_iso M h) (halve_iso M h ht)
    (c:=amplitude M r j (parameter b j L)) (halve_gram M h ht)
    (δ:=M * Real.exp (-2*Real.pi*L^2)) (by positivity)
    (amplitude_lower M hb hj hr hl)

end FourierSchur.InitCoherent

end
end

-- Shear End Joint
section

/-! # E.3 on an arbitrary joint input

The input space consists of a reference, a retained encoded matrix,
and the finite degree cutoff. This file derives the conditional
normalizations used in the blockwise proofs, including all zero fibers.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.ShearEndJoint

open Model Finset Matrix Control
open ShearGatesWords (Block)
open ShearGatesReference ShearGatesNumbers ShearGatesPhysical
open ShearGatesDecode (lift)
open ShearGatesTensor (Joint)
open ShearEndAction ShearEndAggregate ShearEndRegister ShearEndCircuit ShearEndUnitary
open scoped Classical

variable {R : Type} [Fintype R] {n p l κ t a : ℕ}

abbrev Fibers (n p l : ℕ) := PiLp 2 (fun _ : Block n p => Occupation n l)
abbrev State (R : Type) (n p l : ℕ) := PiLp 2 (fun _ : R => Fibers n p l)

def operator (U : Block n p → Mat n) : State R n p l ≃ₗᵢ[ℂ] State R n p l :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ : R =>
    LinearIsometryEquiv.piLpCongrRight 2 fun h => extended l (U h)

def encode (κ t a : ℕ) (v : State R n p l) : Joint R (widthAll n p κ t + a) :=
  registered κ t a (cutoff n l) (fun _ _ => (1:ℂ)) (fun r h => coefs n l (v r h))

def weights (v : State R n p l) (r : R) (h : Block n p) : ℂ := ‖v r h‖

def normalized (v : State R n p l) (r : R) (h : Block n p) : Coeff n :=
  (weights v r h)⁻¹ • coefs n l (v r h)

theorem weight_norm (v : State R n p l) (hv : ‖v‖ = 1) :
    ∑ r, ∑ h, ‖weights v r h‖^2 = 1 := by
  have he : ‖v‖^2 = 1 := by rw [hv,one_pow]
  rw [PiLp.norm_sq_eq_of_L2] at he
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [weights, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

omit [Fintype R] in
theorem weight_ne (v : State R n p l) (r : R) (h : Block n p) :
    weights v r h ≠ 0 ↔ v r h ≠ 0 := by
  simp only [weights, ne_eq, Complex.ofReal_eq_zero, norm_eq_zero]

omit [Fintype R] in
theorem conditional_norm (v : State R n p l) (r : R) (h : Block n p)
    (hz : weights v r h ≠ 0) : ∑ j ∈ cutoff n l, ‖normalized v r h j‖^2 = 1 := by
  rw [← collect_norm, normalized, map_smul, collect_left, norm_smul, norm_inv,
    weights, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr ((weight_ne v r h).mp hz)), one_pow]

omit [Fintype R] in
theorem restore (v : State R n p l) (r : R) (h : Block n p) :
    weights v r h • collect l (normalized v r h) = v r h := by
  by_cases hz : weights v r h = 0
  · have hh : v r h = 0 := by
      by_contra hh
      exact ((weight_ne v r h).mpr hh) hz
    rw [hz,zero_smul,hh]
  · rw [normalized, map_smul, collect_left, smul_inv_smul₀ hz]

omit [Fintype R] in
theorem assemble {v : State R n p l} {μ : R → Block n p → ℂ}
    {x : R → Block n p → Coeff n}
    (h : ∀ r z, μ r z • collect l (x r z) = v r z) :
    registered κ t a (cutoff n l) μ x = encode κ t a v := by
  apply PiLp.ext
  intro r
  change clean _ a (register κ t (cutoff n l) (μ r) (x r)) =
    clean _ a (register κ t (cutoff n l) (fun _ => 1) (fun z => coefs n l (v r z)))
  apply congrArg (clean _ _)
  unfold register
  apply congrArg (split (flat _ _)).symm
  apply PiLp.ext
  intro i
  let z := (controls n p).symm i
  change μ r z • start κ t (cutoff n l) (x r z) =
    (1:ℂ) • start κ t (cutoff n l) (coefs n l (v r z))
  rw [one_smul,start,start,Finset.smul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [smul_smul]
  have ht : μ r z * x r z u = coefs n l (v r z) u :=
    (congrArg (fun f : Occupation n l => f ⟨u,hu⟩) (h r z)).trans
      (coefs_on (v r z) ⟨u,hu⟩).symm
  rw [ht]

theorem transformed (v : State R n p l) (U : Block n p → Mat n) :
    registered κ t a (cutoff n l) (weights v) (output l U (normalized v)) =
      encode κ t a (operator U v) := by
  apply assemble
  intro r h
  change weights v r h • collect l (transfer l (U h) (normalized v r h)) =
    extended l (U h) (v r h)
  rw [← apply_extended, ← map_smul, restore]

open ShearGatesFactors ShearEndWires

/-- Removing the auxiliary labels identifies exactly the paper's count basis. -/
def signal (n l : ℕ) : ↥(cutoff n l) ≃ {u : Coordinate n → ℕ // ∑ j, u j ≤ l} where
  toFun u := ⟨u.val ∘ Sum.inl,by
    have h := degree u.val u.property
    rw [Fintype.sum_sum_type] at h
    exact le_trans (Nat.le_add_right _ _) h⟩
  invFun v := ⟨Sum.elim v.val 0,ShearEndAction.mem.mpr ⟨by
    rw [Fintype.sum_sum_type]
    simpa using v.property,fun _ => rfl⟩⟩
  left_inv u := by
    apply Subtype.ext
    funext j
    cases j with
    | inl i => rfl
    | inr i => exact (aux n l u.val u.property i).symm
  right_inv _ := rfl

theorem vacuum_label (u : ↥(cutoff n l)) (i : Coordinate n) :
    ShearEndWires.label u.val ((order n).symm (Sum.inr i)) = 0 := by
  simp [ShearEndWires.label, aux n l u.val u.property]

/-- The ideal block is the rowwise transpose substitution on the active modes. -/
theorem substitution {U : Mat n} (hU : U ∈ unitaryGroup (Fin n) ℂ)
    (x : Occupation n l) (z : Field n) :
    occupied (cutoff n l) (coefs n l (extended l U x)) z =
      occupied (cutoff n l) (coefs n l x) (FiniteShears.rows Uᵀ z) := by
  have hv : Shears.vacuum (0 : Field n) ≠ 0 := by
    rw [Shears.vacuum_formula]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'))
  apply mul_right_cancel₀ hv
  have he := congrFun (formula (l:=l) hU (coefs n l x)) (z,0)
  rw [input_factor (aux n l),ideal_factor (aux n l) _ hU] at he
  refine Eq.trans ?_ he
  apply congrArg (· * Shears.vacuum (0 : Field n))
  unfold occupied
  refine Finset.sum_congr rfl fun u hu => ?_
  have hc : coefs n l (extended l U x) u = transfer l U (coefs n l x) u := by
    have ht := apply_extended (l:=l) U (coefs n l x)
    rw [collect_left] at ht
    exact (coefs_on _ ⟨u,hu⟩).trans
      (congrArg (fun f : Occupation n l => f ⟨u,hu⟩) ht)
  rw [hc]

theorem encode_norm (hn : 1 ≤ n) (hl : l ≤ n^2) (v : State R n p l) :
    ‖encode κ t a v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine sum_congr rfl fun r _ => ?_
  let x := fun z => coefs n l (v r z)
  change ‖clean _ a (register κ t (cutoff n l) (fun _ => 1) x)‖^2 = ‖v r‖^2
  rw [LinearIsometry.norm_map,← (split (flat (SumWidth n κ t) (controlWidth n p))).norm_map,
    PiLp.norm_sq_eq_of_L2, ← (controls n p).sum_comp, PiLp.norm_sq_eq_of_L2]
  refine sum_congr rfl fun h _ => ?_
  change ‖split (flat (SumWidth n κ t) (controlWidth n p)) (register κ t (cutoff n l) (fun _ => 1) x) (BitCircuit.code h)‖^2 = _
  rw [read_register,one_smul,start_norm hn _ (fun u hu => (degree u hu).trans hl)]
  exact coefs_norm _

def Realizes (κ l : ℕ) (promise : Block n p → Mat n → Prop)
    (cost ε : ℝ) : Prop :=
  ∃ t a : ℕ, ((widthAll n p κ t + a : ℕ):ℝ) ≤ cost ∧
    ∃ C : Circuit (widthAll n p κ t + a),
      (C.length:ℝ) ≤ cost ∧ ((dagger C).length:ℝ) ≤ cost ∧
    ∀ (U : Block n p → Mat n) (R : Type) [Fintype R] (v : State R n p l),
      ‖v‖ = 1 → (∀ r h, v r h ≠ 0 → promise h (U h)) →
      ‖encode κ t a v‖ = 1 ∧ ‖encode κ t a (operator U v)‖ = 1 ∧
      ‖lift C (encode κ t a v) - encode κ t a (operator U v)‖ ≤ ε ∧
      ‖lift (dagger C) (encode κ t a (operator U v)) - encode κ t a v‖ ≤ ε

theorem direct {promise : Block n p → Mat n → Prop} {cost ε : ℝ}
    (hi : ShearEnd.Implements κ l promise cost ε) : Realizes κ l promise cost ε := by
  obtain ⟨t,a,hw,C,hc,hr,h⟩ := hi
  refine ⟨t,a,hw,C,hc,hr,?_⟩
  intro U R _ v hv hp
  have h1 := h U R (weights v) (weight_norm v hv)
    (fun r z hz => hp r z ((weight_ne v r z).mp hz)) (normalized v) (conditional_norm v)
  dsimp only at h1
  rw [assemble (restore v), transformed v U] at h1
  exact h1

open ShearEndEncoder ShearEndBudget
variable {τ : ℝ}

theorem supplied (hτ : Rank.omega < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n p l κ d : ℕ) (A c L : ℝ),
    1 ≤ n → 1 ≤ p → l ≤ n^2 → d ≤ p → 0 ≤ A → 1 ≤ L →
    (n:ℝ) ≤ Real.exp (c*L) → threshold A c * L ≤ (κ:ℝ) →
    Realizes (n:=n) (p:=p) κ l (ShearGates.Supplied κ d)
      (bound K τ n p κ) (Real.exp (-A*L)) := by
  obtain ⟨K,hK,h⟩ := ShearEnd.supplied hτ
  exact ⟨K,hK,fun n p l κ d A c L hn hp hl hd hA hL ha hk =>
    direct (h n p l κ d A c L hn hp hl hd hA hL ha hk)⟩

theorem lemma_E_3 (hτ : Rank.omega < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n p l κ d : ℕ) (A c L : ℝ),
    1 ≤ n → 1 ≤ p → l ≤ n^2 → d ≤ p → 0 ≤ A → 1 ≤ L →
    (n:ℝ) ≤ Real.exp (c*L) → threshold A c * L ≤ (κ:ℝ) →
    Realizes (n:=n) (p:=p) κ l (ShearGates.Hamiltonian d)
      (bound K τ n p κ) (Real.exp (-A*L)) := by
  obtain ⟨K,hK,h⟩ := ShearEnd.lemma_E_3 hτ
  exact ⟨K,hK,fun n p l κ d A c L hn hp hl hd hA hL ha hk =>
    direct (h n p l κ d A c L hn hp hl hd hA hL ha hk)⟩

end FourierSchur.ShearEndJoint

end
end

-- Query Pulse Circuit
section

/-! # Lemma 6.1. One circuit for every retained branch

The gate library is needed only on the actual parameter tables of the
successive calls. The common list of generator labels makes their
composition well defined.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.QueryPulse
open Model ElementaryFixed

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] {κ : Type} [Fintype κ]
  {q k N G : ℕ} (P : PiLp 2 (fun _ : κ => K) →ₗᵢ[ℂ] Space N)
  (call : Fin q → W k → K → K)

def pack (x : κ → K) : Space N := P (WithLp.toLp 2 x)

def Tables (z : κ → RegisterWord q k) (i : Fin q) (t : κ → W k) : Prop :=
  ∃ n : ℕ, ∀ a, (z a)[n]? = some (i,t a)

def Priced (z : κ → RegisterWord q k) (G : ℕ) : Prop :=
  ∀ i t, Tables z i t → (∀ a, |val (t a)| ≤ 1) →
    ∃ c : Circuit N, c.length ≤ G ∧
      ∀ v : κ → K, run c (pack P v) = pack P (fun a => call i (t a) (v a))

theorem schedule_circuit (l : List (Fin q)) (z : κ → RegisterWord q k)
    (hs : ∀ a, (z a).map Prod.fst = l) (ha : ∀ a, ∀ x ∈ z a, |val x.2| ≤ 1)
    (hc : Priced P call z G) :
    ∃ c : Circuit N, c.length ≤ l.length * G ∧
      ∀ v : κ → K, run c (pack P v) = pack P (fun a => runRegisters call (z a) (v a)) := by
  induction l generalizing z with
  | nil =>
    have hz (a : κ) : z a = [] := by simpa using hs a
    refine ⟨[],by simp,fun v => ?_⟩
    simp only [hz]
    rfl
  | cons i l ih =>
    have hd (a : κ) : ∃ t : W k, ∃ y : RegisterWord q k,
        z a = (i,t)::y ∧ y.map Prod.fst = l := by
      have h := hs a
      cases hx : z a with
      | nil => simp [hx] at h
      | cons x y =>
        obtain ⟨u,t⟩ := x
        simp only [hx,List.map_cons,List.cons.injEq] at h
        exact ⟨t,y,by rw [h.1],h.2⟩
    choose t y he hy using hd
    have ht : Tables z i t := ⟨0,fun a => by rw [he]; rfl⟩
    have hb (a : κ) : |val (t a)| ≤ 1 := ha a (i,t a) (by rw [he]; simp)
    obtain ⟨c,hc',rc⟩ := hc i t ht hb
    have hy' : Priced P call y G := by
      intro j s h
      obtain ⟨m,hm⟩ := h
      exact hc j s ⟨m+1,fun a => by rw [he]; simpa using hm a⟩
    have ha' (a : κ) (x) (hx : x ∈ y a) : |val x.2| ≤ 1 :=
      ha a x (by rw [he]; exact List.mem_cons_of_mem _ hx)
    obtain ⟨d,hd',rd⟩ := ih y hy ha' hy'
    refine ⟨c++d,?_,fun v => ?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]
      omega
    · rw [run_append,rc,rd]
      simp only [he]
      rfl

theorem pack_error (x y : κ → K) :
    ‖pack P x - pack P y‖ = Real.sqrt (square (fun a => x a - y a)) := by
  rw [pack, pack, ← map_sub, P.norm_map, ← Real.sqrt_sq (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2, square, tsum_fintype]
  rfl

end FourierSchur.QueryPulse

end
end

-- Query Segments Bank
section

/-! # Charging a fixed digital pulse list at the routed Proposition 7.1 interface -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegmentsBank
open Model QueryPhysical QueryCapacity

variable {M r D b n f p G R : ℕ} {X : Type} {lib : Library} {δ : ℝ}

/-- Both layout changes, including retained time words, are charged. -/
def Layout (p M r D b f : ℕ) (x y : X → Space n) : Prop :=
  ∃ (I : Type) (_inst : Fintype I) (t : ℕ) (sizes : Finset ℕ)
    (v w : X → I → RecordSet (2*M) b t) (β γ : X → I → ℂ),
    sizes.card ≤ 2 ∧ (∀ j ∈ sizes, 0 < j ∧ j ≤ r) ∧
    Reach x (packedState v β) f ∧ Reach y (packedState w γ) f ∧
    Schedule p D (requests M sizes) (sortedState v β) (sortedState w γ)

theorem reach_norm {m : ℕ} {x : X → Space n} {y : X → Space m}
    (h : Reach x y f) (i : X) : ‖y i‖ = ‖x i‖ := by
  obtain ⟨N,hn,hm,_,_,c,_,hc⟩ := h
  rw [← (ReachPad hm).norm_map,← hc,(run c).norm_map,(ReachPad hn).norm_map]

theorem two_way {x y : X → Space n} (h : TwoWay x y f δ) : Close x y f δ := by
  obtain ⟨a,ha,c,hc,_,he⟩ := h
  exact Close.of_circuit c ha hc (fun i => (he i).1)

def price (M b G R f : ℕ) := 2*f + fee M b G R

structure Bank (lib : Library) (p M r D G R : ℕ) (δ : ℝ) : Prop where
  compiles : Proposition71 lib p M r D G δ
  prices : Priced lib R
  tolerance : 0 ≤ δ
  sites : 0 < M
  letters : 0 < r
  scale : r ≤ D

theorem Layout.run (hB : Bank lib p M r D G R δ) {x y : X → Space n}
    (h : Layout p M r D b f x y) (hx : ∀ i, ‖x i‖ ≤ 1) :
    Close x y (price M b G R f) (accuracy p M r D δ) := by
  obtain ⟨I,inst,t,sizes,v,w,β,γ,hs,hj,hv,hw,hc⟩ := h
  obtain ⟨_,_,_,_,_,_,ht⟩ := physical hB.compiles hB.prices hB.tolerance hB.sites
    hB.letters hB.scale hs hj hc (fun i => (reach_norm hv i).trans_le (hx i))
  have he := (hv.close.trans (two_way ht)).trans hw.close.symm
  exact he.mono (by unfold price; omega) (by rw [zero_add,add_zero])

open Duhamel QueryPulse ElementaryFixed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {q k : ℕ} {Y : Fin q → End E} (F : Flow Y) {J : Type}

def apply (z : J → RegisterWord q k) (v : J → E) : J → E :=
  fun j => evolve F (decode (z j)) 1 (v j)

/-- A physically routed sequence, in execution order. The generator index
is common to all branches. The retained digital angle is branch dependent. -/
inductive Trace (p M r D b f : ℕ) (enc : (J → E) → Space n) :
    ℕ → (J → RegisterWord q k) → (X → J → E) → Prop
| nil (v) : Trace p M r D b f enc 0 (fun _ => []) v
| cons {a : ℕ} (i : Fin q) (t : J → W k) (z : J → RegisterWord q k)
    (v : X → J → E) (ht : ∀ j, |val (t j)| ≤ 1)
    (layout : Layout p M r D b f (fun x => enc (v x))
      (fun x => enc (fun j => F.P i (val (t j)) (v x j))))
    (rest : Trace p M r D b f enc a z (fun x j => F.P i (val (t j)) (v x j))) :
    Trace p M r D b f enc (a+1) (fun j => (i,t j)::z j) v

theorem chain (hB : Bank lib p M r D G R δ) {a : ℕ}
    {enc : (J → E) → Space n} (hn : ∀ v w, (∀ j, ‖v j‖ = ‖w j‖) → ‖enc v‖ = ‖enc w‖)
    {z : J → RegisterWord q k} {v : X → J → E}
    (h : Trace F p M r D b f enc a z v) (hx : ∀ i, ‖enc (v i)‖ ≤ 1) :
    Close (fun x => enc (v x)) (fun x => enc (apply F z (v x)))
      (a * price M b G R f) (a * accuracy p M r D δ) := by
  induction h with
  | nil v =>
    simpa [apply,decode,evolve] using! (Reach.refl (fun x => enc (v x))).close
  | @cons a i t z v _ step _ ih =>
    have hm := ih (fun x => (hn _ _ (fun j => F.norm i _ _)).trans_le (hx x))
    have h' := (step.run hB hx).trans hm
    have he (x : X) : apply F (fun j => (i,t j)::z j) (v x) =
        apply F z (fun j => F.P i (val (t j)) (v x j)) := by
      funext j
      simp only [apply,decode,List.map_cons,evolve,mul_one,Module.End.mul_apply]
    simp only [he,Nat.cast_succ,add_mul,one_mul]
    rw [Nat.add_comm,add_comm ((a:ℝ)*_)]
    exact h'

end FourierSchur.QuerySegmentsBank

end
end

-- Query Pulse Retained
section

/-!
# Lemma 6.1. Retained parameter and reference after pulse implementation

The branch index i selects an encoded connection parameter. The reference
coordinate j is arbitrary. The generator order is independent of i.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.QueryPulse
open QuerySegments Duhamel Pulse

variable {E U K κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup K] [NormedSpace ℂ K] {q L p m r n : ℕ}
  {Y : Fin q → End E} {A Z : ℝ}
  (e : E →ₗᵢ[ℂ] U) (j : U →ₗᵢ[ℂ] K) (call : Fin q → ℝ → K → K)

omit [CompleteSpace U] in
theorem implementation (F : Flow Y) (d : ℕ) (hL : 4 ≤ L)
    (hc : ∀ i t, |t| ≤ 1 → ∀ x y, ‖call i t x - call i t y‖ ≤ ‖x-y‖)
    (hε : ∀ i t, |t| ≤ 1 → ∀ v, ‖call i t (j (e v)) - j (e (F.P i t v))‖ ≤
      Real.exp (-(A+1+d)*L) * ‖v‖)
    (w : Pulse.Word (Fin q)) (hw : ∀ a ∈ w, |a.2| ≤ 1) (hl : w.length ≤ L^d)
    (v : E) (y : U) (hp : ‖e (evolve F w 1 v) - y‖ ≤ 2 * Real.exp (-(A+1)*L) * ‖v‖) :
    ‖execute call w (j (e v)) - j y‖ ≤ Real.exp (-A*L) * ‖v‖ := by
  have h₁ := execute_error e j call F hc hε w hw v
  rw [← mul_assoc] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (call_tolerance hl (A+1)) (norm_nonneg _))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (j (e (evolve F w 1 v))) _).trans ?_
  rw [← map_sub, j.norm_map]
  refine (add_le_add h₂ hp).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (three_errors hL A) (norm_nonneg _))
  exact le_of_eq (by ring)

def segmentBits (L p m r : ℕ) (A Z : ℝ) :=
  angleBits L (lengthExponent p m r A Z) m (A+1) Z

universe u

def Retained (L p m r n : ℕ) (A Z : ℝ) (W : κ → U →L[ℂ] U) : Prop :=
    ∃ w : κ → Pulse.Word (Fin q), ∀ b : Bool,
      let z := fun i => orient b (quantize (segmentBits L p m r (A+1) Z) (w i))
      (∀ i, (z i).map Prod.fst =
          orientedPattern b L p q (n * meshSize L p m r (A+1) Z) ∧
        (z i).length ≤ L^lengthExponent p m r (A+1) Z ∧ (∀ a ∈ z i, |a.2| ≤ 1)) ∧
      ∀ {J : Type u} (c : J → κ) (v : J → E), Summable (fun a => ‖v a‖^2) →
        let err := fun a => execute call (z (c a)) (j (e (v a))) -
          j (target b (W (c a)) (e (v a)))
        (Summable fun a => ‖err a‖^2) ∧
          Real.sqrt (square err) ≤ Real.exp (-A*L) * Real.sqrt (square v)

theorem retained (F : Flow Y) (hL : 4 ≤ L)
    (hc : ∀ i t, |t| ≤ 1 → ∀ x y, ‖call i t x - call i t y‖ ≤ ‖x-y‖)
    (hε : ∀ i t, |t| ≤ 1 → ∀ v, ‖call i t (j (e v)) - j (e (F.P i t v))‖ ≤
      Real.exp (-(A+1+lengthExponent p m r (A+1) Z)*L) * ‖v‖)
    (W : κ → U →L[ℂ] U) (hu : ∀ i, Compiled e F L p m r n (A+1) Z (W i)) :
    Retained.{u} e j call L p m r n A Z W := by
  unfold Compiled at hu
  choose w hw using hu
  let z (b : Bool) (i : κ) := orient b (quantize (segmentBits L p m r (A+1) Z) (w i))
  have hl (b : Bool) (i : κ) : (z b i).length ≤ L^lengthExponent p m r (A+1) Z := by
    cases b <;> simpa [z,orient,reverseWord,quantize] using (hw i).2.1
  have ha (b : Bool) (i : κ) : ∀ a ∈ z b i, |a.2| ≤ 1 := by
    cases b
    · exact (hw i).2.2.2.1
    · exact (hw i).2.2.2.2.1
  refine ⟨w,fun b => ⟨fun i => ⟨shared b _ _ (hw i).1,hl b i,ha b i⟩,?_⟩⟩
  intro J c v hv
  apply amplify hv (Real.exp_pos _).le
  intro a
  apply implementation e j call F _ hL hc hε (z b (c a)) (ha b _) (hl b _)
  cases b
  · exact ((hw (c a)).2.2.2.2.2 (v a)).1
  · exact ((hw (c a)).2.2.2.2.2 (v a)).2

open Connection ConnectionCommute
variable [CompleteSpace E] {C : ℝ}

theorem retained_finite {G : Fin (q+1) → End E} {D : Fin (q+1) → U →L[ℂ] U}
    (call : Fin (q+1) → ℝ → K → K) (F : Flow G)
    (hl : Parameters L p m r (A+1) Z C)
    (hc : ∀ i t, |t| ≤ 1 → ∀ x y, ‖call i t x - call i t y‖ ≤ ‖x-y‖)
    (hε : ∀ i t, |t| ≤ 1 → ∀ v, ‖call i t (j (e v)) - j (e (F.P i t v))‖ ≤
      Real.exp (-(A+1+lengthExponent p m r (A+1) Z)*L) * ‖v‖)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (Z*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e D G)
    (W X Y : κ → U →L[ℂ] U) (b : κ → ℝ)
    (hb : ∀ i, |b i| ≤ (L:ℝ)^r)
    (ht : ∀ i, 2*‖Y i‖+2*‖X i‖ ≤ Real.exp (C*L))
    (hX : ∀ i, X i = b i • ∑ a : Fin q, D a.succ) (hY : ∀ i, Y i = b i • D 0)
    (hw : ∀ i, Phi (X i) (Y i) (W i)) :
    Retained.{u} e j call L p m r 3 A Z W := by
  exact retained e j call F hl.long hc hε W fun i =>
    compile_finite F hl hq hg hr (hb i) (ht i) (hX i) (hY i) (hw i)

theorem retained_split {G : Fin 3 → End E} {D : Fin 3 → U →L[ℂ] U}
    (call : Fin 3 → ℝ → K → K) (F : Flow G)
    (hl : Parameters L p m r (A+1) Z C)
    (hc : ∀ i t, |t| ≤ 1 → ∀ x y, ‖call i t x - call i t y‖ ≤ ‖x-y‖)
    (hε : ∀ i t, |t| ≤ 1 → ∀ v, ‖call i t (j (e v)) - j (e (F.P i t v))‖ ≤
      Real.exp (-(A+1+lengthExponent p m r (A+1) Z)*L) * ‖v‖)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (Z*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e D G)
    (W B P Q : κ → U →L[ℂ] U) (b : κ → ℝ)
    (hb : ∀ i, |b i| ≤ (L:ℝ)^r)
    (ht : ∀ i, twistCost (B i) (P i) (Q i) ≤ Real.exp (C*L))
    (hD : ∀ i a, Infinity.field (B i) (P i) (Q i) (sample a) = b i • D a)
    (hw : ∀ i, Split (B i) (P i) (Q i) (W i)) :
    Retained.{u} e j call L p m r 4 A Z W := by
  exact retained e j call F hl.long hc hε W fun i =>
    compile_split F hl hq hg hr (hb i) (ht i) (hD i) (hw i)

end FourierSchur.QueryPulse

end
end

-- C Build Full
section

/-! C.4. All lists, with any fixed number of identity sites before,
after and between them, in one banded Boolean output. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.CBuildFull
open CBuildBase CBuild CBuildLists CBuildBlank CBuildCoherent COneLaw BitCircuit CBuildPadding
open CBuildTheorem (system)
open CTwoRound (decode)
open Matrix Finset
variable {m n k L : ℕ} (s : Lists m n)

def input (L : ℕ) (p : Fin m → Bool) (U : Finset (Fin m)) : Input m L :=
  (encoded s L,p,fun j => decide (j ∈ U))

theorem read_eq (L : ℕ) (p : Fin m → Bool) (U : Finset (Fin m)) :
    read (generate m L (input s L p U)) = original (system s L) p U := by
  ext ⟨i,a⟩ ⟨j,b⟩
  have hh := CBuildCoherent.generated s L p U i
  simp only [CBuildPadding.read,of_apply,activeBlock,original,CTwoSystem.entry]
  split_ifs
  · exact congrFun (congrFun hh.1 a) b
  · exact congrFun (congrFun hh.2.1 a) b
  · exact congrFun (congrFun hh.2.2 a) b
  · rw [CBuildPadding.zero_eq]

variable (e : Fin m → Fin k)

/-- The occupied sites of each individual list stay consecutive. -/
def Aligned : Prop :=
  ∀ b : Fin s.count, ∃ r, ∀ j : Fin (s.len b), (e (s.ix ⟨b,j⟩)).val = r + j.val

theorem active_tri (hN : 32*n ≤ 2^L) (ha : Aligned s e)
    (p : Fin m → Bool) (U : Finset (Fin m)) (i j : Fin m) (a b : Lane L)
    (h : (e i).val + 1 < (e j).val ∨ (e j).val + 1 < (e i).val) :
    original (system s L) p U (i,a) (j,b) = 0 := by
  obtain ⟨⟨c,i⟩,rfl⟩ := s.ix.surjective i
  obtain ⟨⟨d,j⟩,rfl⟩ := s.ix.surjective j
  rw [system,decoded s hN,original,of_apply]
  by_cases hd : c = d
  · subst d
    obtain ⟨r,hr⟩ := ha c
    rw [hr,hr] at h
    rw [entry_same]
    exact original_tri (systems s hN c) (s.read p c) (cut s U c) (i,a) (j,b)
      (by simp only; omega)
  rw [entry_diff s _ p U hd,Matrix.zero_apply]

theorem triangular (hN : 32*n ≤ 2^L) (he : StrictMono e) (ha : Aligned s e)
    (p : Fin m → Bool) (U : Finset (Fin m)) :
    Tridiagonal (enlarged e (original (system s L) p U)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ hij
  have hn : (i,a) ≠ (j,b) := by
    intro heq
    obtain rfl := (Prod.mk.inj heq).1
    simp at hij
  by_cases hi : i ∈ Set.range e
  · by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hi
      obtain ⟨j,rfl⟩ := hj
      rw [active_entry e _ he.injective]
      exact active_tri s e hN ha p U i j a b hij
    · rw [blank_entry e _ _ _ (Or.inr hj),if_neg hn]
  · rw [blank_entry e _ _ _ (Or.inl hi),if_neg hn]

theorem realized (hN : 32*n ≤ 2^L) (he : StrictMono e) (ha : Aligned s e)
    (p : Fin m → Bool) (U : Finset (Fin m)) :
    read (program e L (input s L p U)) = enlarged e (original (system s L) p U) := by
  rw [program,place_eq,read_eq]
  rw [read_eq]
  exact triangular s e hN he ha p U

theorem full_bounds (hN : 32*n ≤ 2^L) (he : StrictMono e) (ha : Aligned s e)
    (p : Fin m → Bool) (U : Finset (Fin m)) (J : Finset (Fin k)) (hJ : CFourRoute.Interval J) :
    Bounds (restrict (read (program e L (input s L p U))) J) ((2:ℝ)^(7500*L^2)) := by
  rw [realized s e hN he ha]
  exact CBuildTheorem.pad s hN e he p U J hJ

theorem padded_accuracy (hN : 32*n ≤ 2^L) (he : StrictMono e) (ha : Aligned s e)
    (p : Fin m → Bool) (i : Fin m) :
    let M := read (program e L (input s L p (Ici i)))
    |(restrict M univ)⁻¹ (CTwoSystem.idx (e i) (CBuildBand.u false))
      (CTwoSystem.idx (e i) CBuildBand.v) / 2 - COneLaw.cond s (2^L) p i| ≤ 1/(2^L:ℝ)^20 := by
  obtain ⟨⟨b,j⟩,rfl⟩ := s.ix.surjective i
  have hh := padded_output s (systems s hN) (list_stable s hN) e he p b j
    (CBuildBand.u false) CBuildBand.v
  have h := list_accurate s hN b (s.read p b) j
  have hc := COneLaw.conditional s hN p b j
  rw [realized s e hN he ha,system,decoded s hN]
  dsimp only at hh ⊢
  rw [hh,hc]
  push_cast at h ⊢
  exact h

end FourierSchur.CBuildFull

end
end

-- C One All
section

/-! C.1. A single input Hilbert space containing every legal choice
of retained controls, including simultaneously varying boundaries. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.COne
open Model BitCircuit COneLaw COneCoherent
open CBuildLists (encoded)

variable {m n L : ℕ}

def BothWays {X I : Type} [Encoding I] {input : X → I} (hj : Function.Injective input)
    {d : X → Bits m → ℝ} (hd : ∀ i z, 0 ≤ d i z) (hs : ∀ i, ∑ z, d i z = 1)
    (δ : ℝ) (K : ℕ) : Prop :=
  letI := Fintype.ofInjective _ (Encoding.inj.comp hj)
  ∃ a, a ≤ K ∧ ∃ c : Circuit (width I+m+a), c.length ≤ K ∧
    Implements c ((clean _ a).comp (source hj m)) ((clean _ a).comp (target hj d hd hs)) δ ∧
    Implements (dagger c) ((clean _ a).comp (target hj d hd hs)) ((clean _ a).comp (source hj m)) δ

theorem Prepared.both {X I : Type} [Encoding I] {input : X → I}
    {d : X → Bits m → ℝ} {active : X → Bits m} {δ : ℝ} {K : ℕ}
    (h : Prepared input d active δ K) (hj : Function.Injective input)
    (hd : ∀ i z, 0 ≤ d i z) (hs : ∀ i, ∑ z, d i z = 1) :
    BothWays (d:=d) hj hd hs δ K := by
  let _ := Fintype.ofInjective _ (Encoding.inj.comp hj)
  obtain ⟨a,ha,c,hc,_,_,_,_,h⟩ := h
  have he := h (id : X → X) hj hd hs
  exact ⟨a,ha,c,hc,he,he.reverse⟩

theorem all_lists (hm : m ≤ n) (hN : 32*n ≤ 2^L) :
    BothWays (encoded_injective (m:=m) hN) (d:=P) P_nonneg P_sum
      (5*(n:ℝ)/((↑(2^L : ℕ) : ℝ)^6)) (n*fee.eval L) := by
  rw [← epsilon_eq]
  exact (lemma_C_1 hm hN).both _ _ _

theorem all_masks (hm : m ≤ n) (hN : 32*n ≤ 2^L) :
    BothWays (packed_injective (m:=m) hN)
      (d:=fun x => COneMaskLaw.P x.1 x.2)
      (fun x => COneMaskLaw.P_nonneg x.1 x.2) (fun x => COneMaskLaw.P_sum x.1 x.2)
      (5*(n:ℝ)/((↑(2^L : ℕ) : ℝ)^6)) (n*fee.eval L) := by
  rw [← epsilon_eq]
  exact (lemma_C_1_masked hm hN).both _ _ _

end FourierSchur.COne

end
end
