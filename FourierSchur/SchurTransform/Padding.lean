import FourierSchur.Encodings.RectCreateRoute
import FourierSchur.SchurTransform.MultisetShuffles
import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.MainResults.TransformDefinitions
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.QueryCircuits.QueryScanSort
import FourierSchur.Interactions.QueryCapacity
import FourierSchur.Hecke.SuccessiveMeasurements
import Mathlib.Data.List.Forall2
import FourierSchur.Hecke.PhaseCorrection
import FourierSchur.Interactions.AlphabetTransport
import FourierSchur.RowOperations.LastRow
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.RowOperations.RowsRealize
import FourierSchur.Fourier.BinaryTransform
import Mathlib.Analysis.CStarAlgebra.Matrix
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.CircuitPrimitives.CFourBlocks
import FourierSchur.CircuitPrimitives.CapacityInput
import Mathlib.Data.Matrix.ColumnRowPartitioned

-- Schur Pad Image
section

/-! Section 3.1. For each length the joint Fourier transform is a
linear combination of positively oriented columns. Extending both
tableaux maps them to exactly the capacity-n decoder columns. -/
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

abbrev Sorted (k d : ℕ) := Coset.Sorted k (Fin d)

def imageKet (h : k ≤ n) (μ : Sorted k d) (L : FourierLabel k) : Space (D n d) :=
  SchurBack.physical (CosetPad.sorted h μ) (SchurPadLabel.pair h L)

def image (d : ℕ) (h : k ≤ n) : SchurBack.Spectra k d →ₗ[ℂ] Space (D n d) where
  toFun x := ∑ μ : Sorted k d, ∑ L : FourierLabel k,
    x μ L.1 L.2.1 L.2.2 • imageKet h μ L
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro μ _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun L _ => add_smul _ _ _
  map_smul' z x := by
    rw [RingHom.id_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro μ _
    rw [Finset.smul_sum]
    simp only [Pi.smul_apply,smul_assoc]

theorem image_column (h : k ≤ n) (l : SchurLabel k d) :
    image d h (CosetJoint.joint l) = DecodePhysical.src (extend h l) := by
  rw [RefinementPad.src_eq]
  change (∑ μ : Sorted k d, ∑ L : FourierLabel k,
    CosetJoint.joint l μ L.1 L.2.1 L.2.2 • imageKet h μ L) = _
  rw [Finset.sum_eq_single (SchurBasis.μ l.2.1)]
  · simp only [CosetJoint.joint,if_true,Fintype.sum_sigma]
    rw [Finset.sum_eq_single l.1]
    · rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.sum_eq_single l.2.2]
      · simp [Coset.column,SchurBasis.coeff,imageKet]
      · intro Y _ hy
        simp [Coset.column,hy]
      · simp
    · intro t _ ht
      simp [Coset.column,ht]
    · simp
  · intro μ _ hμ
    simp [CosetJoint.joint,hμ]
  · simp

theorem image_expansion (h : k ≤ n) (x : Word k d → ℂ) :
    image d h (CosetJoint.image x) =
      ∑ l, Canonical.transform x l • DecodePhysical.src (extend h l) := by
  rw [CosetJoint.equation_2_6,map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul,image_column]

def record (k : Fin (n+1)) (μ : Sorted k.val d) (L : FourierLabel k.val) :
    Bits (T n + D n d) :=
  join (code k) (join (code (CosetPad.sorted (Nat.le_of_lt_succ k.isLt) μ).val)
    ((FourierCode.code n).output
      ⟨Fin.last n,SchurPadLabel.pair (Nat.le_of_lt_succ k.isLt) L⟩))

theorem image_row (k : Fin (n+1)) (x : Word k.val d → ℂ) :
    (∑ μ : Sorted k.val d, ∑ L : FourierLabel k.val,
      CosetJoint.image x μ L.1 L.2.1 L.2.2 • ket (record k μ L)) =
    ∑ l, Canonical.transform x l •
      slot (turn (flat (T n) (D n d))) (code k)
        (DecodePhysical.src (extend (Nat.le_of_lt_succ k.isLt) l)) := by
  have e := congrArg (slot (turn (flat (T n) (D n d))) (code k))
    (image_expansion (Nat.le_of_lt_succ k.isLt) x)
  change slot _ _ (∑ μ : Sorted k.val d, ∑ L : FourierLabel k.val,
      CosetJoint.image x μ L.1 L.2.1 L.2.2 • imageKet (Nat.le_of_lt_succ k.isLt) μ L) = _ at e
  simp only [imageKet,SchurBack.physical,map_sum,map_smul,slot_ket,pack_turn] at e
  exact e

theorem image_all (a : VariableInput n d) :
    (∑ k : Fin (n+1), ∑ μ : Sorted k.val d, ∑ L : FourierLabel k.val,
      CosetJoint.image (a.val k) μ L.1 L.2.1 L.2.2 • ket (record k μ L)) =
      controlled DecodePhysical.src a := by
  rw [controlled,Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun k _ => image_row k (a.val k)

end FourierSchur.SchurPadBack

end
end

-- TM Full
section

/-! # A single compiler from the width-bounded to the unrestricted transform -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMFull
open Computability Model Model.Generation GateBounds Recursion
open EffectiveLibraryTime EffectiveLibraryBits TMParse TMPlaceCore
open FourierSchur.Uniform (Instance params generated problem)

def index (t : Instance) := Nat.pair t.1 (Nat.pair t.2.1 t.2.2)

def lift (t : Instance) : Instance := (t.1,t.1,t.2.2)

def rewriteIndex (n : ℕ) : ℕ :=
  Nat.pair (Nat.unpair n).1 (Nat.pair (Nat.unpair n).1 (Nat.unpair (Nat.unpair n).2).2)

set_option maxHeartbeats 700000 in
theorem fast_index : Fast rewriteIndex := by
  have h := TMPair.pair.comp (TMPair.unpair.fst.pair (TMPair.pair.comp
    (TMPair.unpair.fst.pair (TMPair.unpair.comp TMPair.unpair.snd).snd)))
  exact h

def rewriteTape (t : Tape) : Tape := unsigned (rewriteIndex (number t)) ++ rest t

theorem fast_tape : Poly rewriteTape :=
  cat (fast_unsigned.comp (fast_index.comp number_fast)) rest_fast

theorem request (t : Instance) (p : ℕ) :
    query params (t,p) = unsigned (index t) ++ unsigned p := by
  simp only [query,params,index,EffectiveLibraryOutput.request,unsigned,List.append_assoc]

theorem tape (t : Instance) (p : ℕ) :
    rewriteTape (query params (t,p)) = query params (lift t,p) := by
  rw [rewriteTape,request,request,number_unsigned,rest_unsigned]
  simp [rewriteIndex,index,lift]

theorem unrestricted {p C c : ℝ} (hp : 0 < p)
    (hw : generated (narrow Main.data) (fun n v => 2 ≤ n ∧ 1 ≤ v) (weight p) C c) :
    generated (fun n _ => full Main.data n) (fun n v => 2 ≤ n ∧ v = 0)
      (fun n _ => (n:ℝ) ^ ((2+p)/2)) C c := by
  obtain ⟨a,f,hf,_,h⟩ := hw
  have hU := uniform_pullback hf lift params _ fast_tape tape
  refine ⟨fun x => a (lift x),fun x => f (lift x),hU,TMAdjoint.uniform_dagger hU,?_⟩
  intro x hx hr
  obtain ⟨h₁,h₂⟩ := h (lift x) ⟨hx.1,le_trans (by decide : 1 ≤ 2) hx.1⟩ hr
  simp only [lift,weight_full hp] at h₁
  refine ⟨h₁,?_⟩
  rintro u v ⟨z,_,hu,hv⟩
  exact h₂ u v ⟨z,fun l hl => (hl (all_width l)).elim,hu,hv⟩

end FourierSchur.TMFull

end
end

-- TM Part
section

/-! # One- and two-qubit target streams with a shared physical encoding -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMPart
open Model Generation Library EffectiveLibraryBits TMStage TMList TMNet SKCompiler TMIndex
variable {n k : ℕ} {G : Alphabet}

theorem flag (k : ℕ) : Fast (fun A : Numerators k => SKFlagged.table A) := by
  apply TMMatrix.assemble
  intro i j
  unfold SKFlagged.table
  dsimp only
  split_ifs
  · unfold adjoint
    exact (TMMatrix.coordinate (id : Numerators k → _) fast_id _ _).fst.pair
      (EffectiveLibraryBinary.int_neg.comp (TMMatrix.coordinate (id : Numerators k → _) fast_id _ _).snd)
  · exact TMMatrix.coordinate (id : Numerators k → _) fast_id _ _
  · exact fast_const _

def extendInput (A : Input k) : Input (k+1) := ⟨A.vals.map SKFlagged.table⟩

theorem extend_fast (k : ℕ) : Fast (extendInput (k := k)) := by
  have h := fast_id (α := Bool × Numerators k)
  exact (TMList.fast_map ((flag k).comp h.snd)).comp
    ((fast_const false).pair (fast_id (α := Input k)))

def word (hc : Closed G) (Y : Access) (T : Book G (k+1)) (z : List Bool × Input k) :=
  TMRun.word hc (source Y (k+1)) T (z.1,extendInput z.2)

theorem fast_word (hc : Closed G) (Y : Access) (hy : Reliable G Y)
    (hp : SKInput.Supplied G Y) (T : Book G (k+1))
    {b : ℕ} (hd : SKBuild.Seed G (view T) b) (hn : k+1 ≤ 3) :
    Fast (word hc Y T) := by
  have hm : TMAdvance.Checks G (source Y (k+1)) :=
    ⟨TMSearch.fast_find _ hn Y hy hp,TMSearch.fast_squeeze _ hn Y hy hp⟩
  have hs : SKSelect.Sound G (source Y (k+1)) :=
    SKRefine.sound hn _ fun g hg p => hy g.active g.U hg p
  obtain ⟨P,hP⟩ := TMStageSize.bounded hc _ T hn hd hs
  have hid := fast_id (α := List Bool × Input k)
  exact (TMRun.fast_word hc hm T P hP).comp (hid.fst.pair ((extend_fast k).comp hid.snd))

theorem word_eq (hc : Closed G) (Y : Access) (T : Book G (k+1))
    (a : ℕ → Numerators k) (j : ℕ) :
    out (word hc Y T (u j,TMRun.input a j)) =
    SKProgram.program (source Y (k+1)) (view T) (fun p => SKFlagged.table (a p)) j := by
  have e : extendInput (TMRun.input a j) =
      TMRun.input (fun p => SKFlagged.table (a p)) j := by
    simp only [extendInput,TMRun.input,List.map_map,Function.comp_def]
  change out (TMRun.word hc (source Y (k+1)) T (u j, extendInput (TMRun.input a j))) = _
  rw [e, TMRun.word_eq]

end FourierSchur.TMPart

end
end

-- A2 TM Series
section

/-! # A.2. Uniform coefficient machines for exp, sin, cos and arctan -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.A2TM
open EffectiveLibraryBits EffectiveLibraryBinary Finset Polynomial
open ElementarySeries

variable {α : Type} [Data α] {n m p R : α → ℕ}

theorem Exact.floor {f : α → ℝ} (hf : Exact f) : Fast (fun a => ⌊f a⌋) := by
  obtain ⟨r,hr,he⟩ := hf
  have h (a : α) : ⌊f a⌋ = (r a).1 / (r a).2 := by
    rw [(he a).2,Int.floor_div_cast_of_nonneg (he a).1.le,Int.floor_intCast]
  simp only [h]
  exact TMDiv.int_div.comp hr

theorem Small.mod_eq (hn : Small n) (k l : ℕ) :
    Fast (fun a => decide (n a % k = l)) :=
  nat_eq.comp ((TMDiv.nat_mod.comp (hn.binary.pair (fast_const k))).pair (fast_const l))

theorem real_power (hn : Small n) :
    Exact (fun a => Complex.reLm (Complex.I^(n a))) := by
  have h (i : ℕ) : Complex.reLm (Complex.I^i) =
      if i%4=0 then 1 else if i%4=2 then -1 else 0 := by
    rw [Complex.I_pow_eq_pow_mod]
    have h : i%4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases i%4 <;> norm_num [Complex.reLm,Complex.I_sq,show Complex.I^3 = -Complex.I by
      rw [pow_succ,Complex.I_sq,neg_one_mul]]
  simp only [h]
  exact Exact.branch (hn.mod_eq 4 0) Exact.one
    (Exact.branch (hn.mod_eq 4 2) Exact.one.neg Exact.zero)

theorem imag_power (hn : Small n) :
    Exact (fun a => Complex.imLm (Complex.I^(n a))) := by
  have h (i : ℕ) : Complex.imLm (Complex.I^i) =
      if i%4=1 then 1 else if i%4=3 then -1 else 0 := by
    rw [Complex.I_pow_eq_pow_mod]
    have h : i%4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases i%4 <;> norm_num [Complex.imLm,Complex.I_sq,show Complex.I^3 = -Complex.I by
      rw [pow_succ,Complex.I_sq,neg_one_mul]]
  simp only [h]
  exact Exact.branch (hn.mod_eq 4 1) Exact.one
    (Exact.branch (hn.mod_eq 4 3) Exact.one.neg Exact.zero)

theorem project_div (L : ℂ →ₗ[ℝ] ℝ) (z : ℂ) (k : ℕ) :
    L (z / (k:ℂ)) = L z / k := by
  rw [div_eq_inv_mul,← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.real_smul,
    map_smul,smul_eq_mul,div_eq_inv_mul]

theorem expansion (hn : Small n) (z : ℂ) (L : ℂ →ₗ[ℝ] ℝ)
    (hz : Exact (fun i : Ix => L (z^i.val))) : Coeffs (fun a => expPoly (n a) z L) := by
  apply Coeffs.sum hn (fun _ i => C (L (z^i / (i.factorial:ℂ))) * X^i)
  have h := fast_id (α:=α × Ix)
  have hi := Small.of_fast h.snd
  simp only [project_div]
  exact Coeffs.mono ((hz.comp h.snd).div hi.factorial) hi

theorem exponential (hn : Small n) :
    Coeffs (fun a => expPoly (n a) 1 Complex.reLm) := by
  apply expansion hn
  simpa [Complex.reLm] using (Exact.one (α:=Ix))

theorem sine (hn : Small n) :
    Coeffs (fun a => expPoly (n a) Complex.I Complex.imLm) := by
  exact expansion hn _ _ (imag_power (Small.of_fast fast_id))

theorem cosine (hn : Small n) :
    Coeffs (fun a => expPoly (n a) Complex.I Complex.reLm) := by
  exact expansion hn _ _ (real_power (Small.of_fast fast_id))

theorem Small.exp_terms (hp : Small p) (hr : Small R) :
    Small (fun a => expTerms (p a) (R a)) :=
  (((Small.const 4).mul hr).add hp).add (Small.const 2)

theorem Small.arc_length (hp : Small p) (hr : Small R) :
    Small (fun a => arcLength (p a) (R a)) :=
  ((Small.const 1).add (hr.pow 2)).mul ((hp.add (Small.const 1)).add hr)

theorem slope_coeffs (hn : Small n) (hm : Small m) :
    Coeffs (fun a => slope (n a) (m a)) := by
  apply Coeffs.scale hm.exact.inv
  apply Coeffs.sum hn (fun a i => (1 - C (m a:ℝ)⁻¹ * (1 + X^2))^i)
  have h := fast_id (α:=α × Ix)
  have hi := Small.of_fast h.snd
  have hv := hm.exact.inv.comp h.fst
  have he (x : ℝ) : (1 - C x * (1 + X^2) : ℝ[X]) = C (-x) * X^2 + C (1-x) := by
    rw [map_neg,map_sub,map_one]
    ring
  simp only [he]
  exact Coeffs.binomial hi (Small.const 2) hv.neg (Exact.one.sub hv)

theorem arctangent (hp : Small p) (hr : Small R) :
    Coeffs (fun a => arcPoly (p a) (R a)) := by
  have h := hp.arc_length hr
  have h' := (Small.const 1).add (hr.pow 2)
  exact Coeffs.integrate (h.mul (Small.const 2)) (slope_coeffs h h') (fun _ => slope_degree _ _)

end FourierSchur.A2TM

end
end

-- Query Capacity Template
section

/-! # Lemma 6.1. One comb level with supports independent of the parameter

A row stores only its two sequences of sets and their orientation. It is
chosen before the real control parameter. Its actual operators are then
recovered for any parameter, with their exact combined residues.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.QueryCapacity
open Finset TwistTree TwistSites HilbertConnection MixedConnection ConnectionCommute

structure Row (S : Type*) where
  n : ℕ
  b : Bool
  A : Fin n → Finset S
  B : Fin n → Finset S

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {d : S → Bool} {I : Finset α} {h : ℝ} {b : Bool} {E P : Finset S}

def Row.Valid (r : Row S) (E : Finset S) : Prop :=
  (∀ i, Disjoint (r.A i) (r.B i)) ∧ (∀ i, r.A i ∪ r.B i ⊆ E) ∧
  Pairwise (fun i j => Disjoint (r.A i ∪ r.B i) (r.A j ∪ r.B j))

def Row.matches (d : S → Bool) (I : Finset α) (h : ℝ) (r : Row S)
    (fs : List (Op (Space S α))) : Prop :=
  fs.length = r.n ∧ Layer d I h fs ∧
  Phi (∑ i, pole d (before ∅ r.A r.B i) (r.A i) I h)
    (∑ i, pole d (r.A i) (r.B i) I h) fs.reverse.prod

def Recorded (d : S → Bool) (I : Finset α) (h : ℝ) (b : Bool) (E P : Finset S)
    (r : Row S) (fs : List (Op (Space S α))) : Prop :=
  ∃ A B : Fin fs.length → Finset S, r = ⟨fs.length,b,A,B⟩ ∧
    (∀ i, Disjoint (A i) (B i)) ∧ (∀ i, Disjoint P (A i ∪ B i)) ∧
    (∀ i, A i ∪ B i ⊆ E) ∧ Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j)) ∧
    ∀ i, Rot d I h b (before P A B i) (A i) (B i) (fs.get i)

variable {r : Row S} {fs : List (Op (Space S α))}

theorem Recorded.valid (hr : Recorded d I h b E P r fs) : r.Valid E := by
  obtain ⟨A,B,rfl,hd,_,he,hp,_⟩ := hr
  exact ⟨hd,he,hp⟩

theorem Recorded.matches (hr : Recorded d I h b E ∅ r fs) (hc : Layer d I h fs) :
    Row.matches d I h r fs := by
  obtain ⟨A,B,rfl,hd,hP,_,hp,hg⟩ := hr
  exact ⟨rfl,hc,Steps.phi hd hP hp hg⟩

def Row.prepend (r : Row S) (b : Bool) (U V : Finset S) : Row S :=
  ⟨r.n+1,b,Fin.cons U r.A,Fin.cons V r.B⟩

theorem Recorded.cons {U V : Finset S} {F : Op (Space S α)}
    (hd : Disjoint U V) (hp : Disjoint P (U ∪ V)) (he : U ∪ V ⊆ E)
    (hf : Rot d I h b P U V F) (hs : Recorded d I h b E (P ∪ (U ∪ V)) r fs) :
    Recorded d I h b E P (r.prepend b U V) (F :: fs) := by
  obtain ⟨A,B,rfl,hab,hp',he',hs',hr⟩ := hs
  refine ⟨Fin.cons U A,Fin.cons V B,rfl,?_,?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hd
    | succ i => exact hab i
  · intro i
    cases i using Fin.cases with
    | zero => exact hp
    | succ i => exact (disjoint_union_left.mp (hp' i)).1
  · intro i
    cases i using Fin.cases with
    | zero => exact he
    | succ i => exact he' i
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · exact (disjoint_union_left.mp (hp' _)).2
    · exact (disjoint_union_left.mp (hp' _)).2.symm
    · exact hs' (fun e => hij (congrArg Fin.succ e))
  · intro i
    cases i using Fin.cases with
    | zero => rw [before_zero]; exact hf
    | succ i => rw [before_succ]; exact hr i

variable [Nonempty α] (d : S → Bool) (I : Finset α)

theorem generate (b : Bool) (xs : List (Site S)) (p : Site S) (hv : (stem b xs p).Valid)
    (he : (stem b xs p).support ⊆ E) :
    ∃ r : Row S, r.n = xs.length / 2 ∧ r.b = b ∧
      ∀ h : ℝ, ∃ fs : List (Op (Space S α)),
      Move d I h (stem b xs p) (stem b (pairSites b xs) p) fs.reverse.prod ∧
      Layer d I h fs ∧ Recorded d I h b E p.support r fs ∧
      ∀ F ∈ fs, ∀ Y, Motion d I h p.support Y → Commute Y F := by
  induction xs using List.twoStepInduction generalizing p with
  | nil | singleton =>
    rw [pairSites]
    refine ⟨⟨0,b,Fin.elim0,Fin.elim0⟩,by simp,rfl,fun h => ⟨[],.refl _,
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
    obtain ⟨r,hn,_,hr⟩ := ih v (hm₀.valid hv) ht
    refine ⟨r.prepend b x.support y.support,?_,rfl,?_⟩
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

end FourierSchur.QueryCapacity
end

/-! # A fixed list of rows balancing both combs -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacity
open Finset TwistTree PrefixCoordinates HilbertConnection MixedConnection

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  [Nonempty α] (d : S → Bool) (I : Finset α)

theorem fixed_path (b : Bool) (n : ℕ) (E : Finset S) {xs : List (Site S)} {u : ℕ}
    (hl : xs.length ≤ 2^n) (hx : ∀ x ∈ xs, height x ≤ u)
    (hv : (stem b xs .empty).Valid) (he : (stem b xs .empty).support ⊆ E) :
    ∃ (s : Site S) (rows : List (Row S)), height s ≤ u+n+1 ∧ rows.length ≤ n ∧
      (∀ r ∈ rows, r.n ≤ 2^n ∧ r.b = b ∧ r.Valid E) ∧
      ∀ h, ∃ ls, List.Forall₂ (Row.matches d I h) rows ls ∧
        Move d I h (stem b xs .empty) s ls.flatten.reverse.prod := by
  induction n generalizing xs u with
  | zero =>
    refine ⟨_,[],?_,le_rfl,by simp,fun _ => ⟨[],.nil,.refl _⟩⟩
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
    obtain ⟨r,hr,hb,hh⟩ := generate d I b xs .empty hv he
    obtain ⟨_,hm₀,_,hr₀,_⟩ := hh 0
    have hp : (pairSites b xs).length ≤ 2^n := by
      rw [pow_succ] at hl
      rw [pair_count]
      omega
    obtain ⟨s,rows,hs,hn,hs',ht⟩ := ih hp (pair_height b hx) (hm₀.valid hv)
      (hm₀.support.symm.subset.trans he)
    refine ⟨s,r::rows,by omega,by simpa using hn,?_,?_⟩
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

theorem in_zone (b : Bool) (k : ℕ) : (half b (word k b)).support ⊆ zone k b := by
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [Site.support,List.mem_toFinset,half_leaves] at hz
  have hj : z ∈ word k b := by split at hz <;> simpa using hz
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
  rfl

theorem fixed_half (I : Finset α) (b : Bool) (k : ℕ) :
    ∃ (s : Site (Sites k)) (rows : List (Row (Sites k))),
      height s ≤ Nat.clog 2 k + 1 ∧ rows.length ≤ Nat.clog 2 k ∧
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
  obtain ⟨s,rs,h₁,h₂,h₃,h₄⟩ :=
    fixed_path Prod.fst I b _ (zone k b) hl hx (hs.symm ▸ half_valid b (word_nodup k b))
      (hs.symm ▸ in_zone b k)
  rw [hs] at h₄
  rw [zero_add] at h₁
  refine ⟨s,rs,h₁,h₂,?_,h₄⟩
  intro r hr
  obtain ⟨hn,hb,hv⟩ := h₃ r hr
  rw [hb]
  exact ⟨hn,hv⟩

theorem template (k : ℕ) (I : Finset α) :
    ∃ (s : Site (Sites k)) (rows : List (Row (Sites k))),
      s.Valid ∧ QueryCut.Arms Prod.fst s ∧ s.leaves = (comb k).leaves ∧
      height s ≤ Nat.clog 2 k + 2 ∧ rows.length ≤ 2*Nat.clog 2 k ∧
      (∀ r ∈ rows, r.n ≤ 2^Nat.clog 2 k ∧ r.Valid (zone k r.b)) ∧
      ∀ h, ∃ ls, List.Forall₂ (Row.matches Prod.fst I h) rows ls ∧
        Move Prod.fst I h (comb k) s ls.flatten.reverse.prod := by
  obtain ⟨s,rs,hs,hn,hg,ht⟩ := fixed_half I false k
  obtain ⟨s',rs',hs',hn',hg',ht'⟩ := fixed_half I true k
  have hm (h : ℝ) : ∃ ls, List.Forall₂ (Row.matches Prod.fst I h) (rs ++ rs') ls ∧
      Move Prod.fst I h (comb k) (s.node s') ls.flatten.reverse.prod := by
    obtain ⟨ls,he,hu⟩ := ht h
    obtain ⟨ls',he',hu'⟩ := ht' h
    refine ⟨ls ++ ls',List.rel_append he he',?_⟩
    rw [List.flatten_append,List.reverse_append,List.prod_append]
    exact (hu.left _).trans (hu'.right _)
  obtain ⟨_,_,hu⟩ := hm 0
  refine ⟨s.node s',rs ++ rs',hu.valid (comb_valid k),?_,hu.leaves.symm,?_,?_,?_,hm⟩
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

end FourierSchur.QueryCapacity

end
end

-- Query Cut Factor
section

/-! # Lemma 6.1. The synchronized schedule for the actual two-word comb -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QueryCut
open PrefixCoordinates Finset TwistTree HilbertConnection MixedConnection
open QueryCapacity (Wire Round arm_path plan plan_length)
variable {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]

theorem arm_solid (b : Bool) (k : ℕ) :
    Solid Prod.fst (half b (word k b)).support := by
  have he (z : Sites k) (hz : z ∈ (half b (word k b)).support) : z.1 = b := by
    rw [Site.support,List.mem_toFinset,half_leaves] at hz
    have hj : z ∈ word k b := by split at hz <;> simpa using hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    rfl
  exact fun i hi j hj => (he i hi).trans (he j hj).symm

theorem comb_path (I : Finset α) (h : ℝ) (k : ℕ) :
    ∃ (s : Site (Sites k)) (ls : List (List (Op (Space (Sites k) α)))),
      Move Prod.fst I h (comb k) s ls.flatten.reverse.prod ∧ Arms Prod.fst s ∧
      height s ≤ Nat.clog 2 k + 2 ∧ ls.length ≤ 2*Nat.clog 2 k ∧
      ∀ l ∈ ls, Round I h l := by
  obtain ⟨s,ls,hs,hh,hn,hg⟩ := arm_path I h false k
  obtain ⟨s',ls',hs',hh',hn',hg'⟩ := arm_path I h true k
  refine ⟨s.node s',ls ++ ls',?_,?_,?_,?_,?_⟩
  · rw [List.flatten_append,List.reverse_append,List.prod_append]
    exact (hs.left _).trans (hs'.right _)
  · rw [Arms,← hs.support,← hs'.support]
    exact ⟨arm_solid _ _,arm_solid _ _⟩
  · rw [height]
    exact Nat.succ_le_succ (max_le hh hh')
  · rw [List.length_append]; omega
  · intro l hl
    rcases List.mem_append.mp hl with h|h
    · exact ⟨(hg l h).1,(hg l h).2.2,false,(hg l h).2.1⟩
    · exact ⟨(hg' l h).1,(hg' l h).2.2,true,(hg' l h).2.1⟩

theorem factor (k : ℕ) (I : Finset α) (h : ℝ) :
    ∃ (t : TwistTree.Tree I) (s : Site (Sites k))
      (ls : List (List (Op (Space (Sites k) α)))) (xs : List (List (Wire (Sites k) α))),
      TwoGroupsSibling.Ordered t ∧ Balanced t ∧ depth t = Nat.clog 2 I.card ∧
      s.Valid ∧ Arms Prod.fst s ∧ s.leaves = (comb k).leaves ∧ height s ≤ Nat.clog 2 k + 2 ∧
      ls.length ≤ 2 * Nat.clog 2 k ∧ (∀ l ∈ ls, Round I h l) ∧
      xs.length = (Nat.clog 2 k + 2) * Nat.clog 2 I.card ∧
      List.Forall₂ (Batch Prod.fst h univ I) (plan t (Nat.clog 2 k+2)) xs ∧
      (xs.map fun row => (row.map Prod.snd).prod).reverse.prod * ls.flatten.reverse.prod =
        eval Prod.fst h t (comb k) := by
  obtain ⟨t,ho,hb,hd⟩ := balanced_tree I
  obtain ⟨s,ls,hm,ha,hs,hn,hr⟩ := comb_path I h k
  have hv := hm.valid (comb_valid k)
  have he := sites Prod.fst h t hv ha (Nat.clog 2 k + 2) hs
  rw [← hm.support,comb_support] at he
  obtain ⟨xs,hxs,hx⟩ := he.rows
  refine ⟨t,s,ls,xs,ho,hb,hd,hv,ha,hm.leaves.symm,hs,hn,hr,?_,hxs,?_⟩
  · rw [← hxs.length_eq,plan_length,hd]
  · rw [hx]
    exact hm.correct t (comb_valid k)

end FourierSchur.QueryCut

end
end

-- Query Cut Template
section

/-! # Lemma 6.1. A common alphabet-cut schedule for every value of the coupling

A template records the two site blocks, the alphabet interval and the
chosen right mask. The connection matrices vary with the real parameter
but all four sets and their positions in the circuit remain fixed.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.QueryCutTemplate
open Finset TwistTree TwistSites HilbertConnection MixedConnection
open QueryCapacity (Rect Wire InBox agenda plan)
open QueryCut (Fixed Solid Arms Aligned Batch)
variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [LinearOrder α]
  {d : S → Bool} {E F T : Finset S} {I J K : Finset α} {B : Finset ℕ}

def Matches (d : S → Bool) (h : ℝ) (r : Rect S α × Finset α) (w : Wire S α) : Prop :=
  w.1 = r.1 ∧ C d w.1.A w.1.B w.1.I r.2 h w.2

def Track (P : Rect S α → Prop) (d : S → Bool) (E : Finset S) (I : Finset α) :
    List (Finset ℕ) → (ℝ → Op (Space S α)) → Prop
  | [], X => ∀ h, X h = 1
  | B :: bs, X => ∃ (rs : List (Rect S α × Finset α)) (zs : ℝ → List (Wire S α))
      (Y : ℝ → Op (Space S α)),
      (∀ h, List.Forall₂ (Matches d h) rs (zs h) ∧ Batch d h E I B (zs h) ∧
        (∀ g ∈ zs h, P g.1)) ∧
      Track P d E I bs Y ∧ ∀ h, X h = Y h * ((zs h).map Prod.snd).prod

variable {P : Rect S α → Prop} {bs cs : List (Finset ℕ)} {X Y : ℝ → Op (Space S α)}

theorem Track.at_time (hx : Track P d E I bs X) (h : ℝ) :
    QueryCut.TrackFor P d h E I bs (X h) := by
  induction bs generalizing X with
  | nil =>
    rw [Track] at hx
    rw [QueryCut.TrackFor]
    exact hx h
  | cons b bs ih =>
    rw [Track] at hx
    obtain ⟨rs,zs,Y,hz,hy,he⟩ := hx
    rw [QueryCut.TrackFor]
    exact ⟨zs h,Y h,(hz h).2.1,(hz h).2.2,ih hy,he h⟩

theorem Track.rows (hx : Track P d E I bs X) :
    ∃ rows : List (List (Rect S α × Finset α)), ∀ h : ℝ, ∃ zs : List (List (Wire S α)),
      List.Forall₂ (List.Forall₂ (Matches d h)) rows zs ∧
      List.Forall₂ (Batch d h E I) bs zs ∧
      (zs.map fun row => (row.map Prod.snd).prod).reverse.prod = X h := by
  induction bs generalizing X with
  | nil =>
    rw [Track] at hx
    exact ⟨[],fun h => ⟨[],.nil,.nil,(hx h).symm⟩⟩
  | cons b bs ih =>
    rw [Track] at hx
    obtain ⟨rs,zs,Y,hz,hy,he⟩ := hx
    obtain ⟨rows,hr⟩ := ih hy
    refine ⟨rs :: rows,fun h => ?_⟩
    obtain ⟨ts,hm,hb,hp⟩ := hr h
    exact ⟨zs h :: ts,.cons (hz h).1 hm,.cons (hz h).2.1 hb,by
      rw [List.map_cons,List.reverse_cons,List.prod_append,hp,List.prod_singleton,he h]⟩

theorem idle (P : Rect S α → Prop) (d : S → Bool) (E : Finset S) (I : Finset α)
    (bs : List (Finset ℕ)) : Track P d E I bs (fun _ => 1) := by
  induction bs with
  | nil => rw [Track]; exact fun _ => rfl
  | cons b bs ih =>
    rw [Track]
    exact ⟨[],fun _ => [],fun _ => 1,fun _ => ⟨.nil,
      by constructor <;> simp [QueryCapacity.Batch],by simp⟩,ih,by simp⟩

theorem Track.erase (hx : Track P d E I bs X) : Track (fun _ => True) d E I bs X := by
  induction bs generalizing X with
  | nil => rw [Track] at hx ⊢; exact hx
  | cons b bs ih =>
    rw [Track] at hx ⊢
    obtain ⟨rs,zs,Y,hz,hy,he⟩ := hx
    exact ⟨rs,zs,Y,fun h => ⟨(hz h).1,(hz h).2.1,fun _ _ => trivial⟩,ih hy,he⟩

theorem Track.par (hx : Track P d E I bs X) (hy : Track P d F J bs Y)
    (hd : Disjoint E F ∨ Disjoint I J)
    (ha : ∀ h g z, InBox d h E I g → InBox d h F J z → P g.1 → P z.1 → Aligned g.1 z.1)
    (he : E ⊆ T) (hf : F ⊆ T) (hi : I ⊆ K) (hj : J ⊆ K) :
    Track P d T K bs (fun h => X h * Y h) := by
  induction bs generalizing X Y with
  | nil =>
    rw [Track] at hx hy ⊢
    intro h
    rw [hx h,hy h,one_mul]
  | cons b bs ih =>
    rw [Track] at hx hy ⊢
    obtain ⟨rs,xs,U,hxs,hU,hX⟩ := hx
    obtain ⟨ts,ys,V,hys,hV,hY⟩ := hy
    refine ⟨rs ++ ts,fun h => xs h ++ ys h,fun h => U h * V h,?_,ih hU hV,?_⟩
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

theorem Track.seq (hx : Track P d E I bs X) (hy : Track P d E I cs Y) :
    Track P d E I (bs ++ cs) (fun h => Y h * X h) := by
  induction bs generalizing X with
  | nil =>
    rw [Track] at hx
    simpa only [List.nil_append,hx,mul_one] using hy
  | cons b bs ih =>
    rw [Track] at hx
    obtain ⟨rs,zs,Z,hz,hZ,hX⟩ := hx
    rw [List.cons_append,Track]
    exact ⟨rs,zs,fun h => Y h * Z h,hz,ih hZ,fun h => by rw [hX h,mul_assoc]⟩

variable {A Z : Finset S}

theorem single (hab : Disjoint A Z) (ha : Solid d A) (hz : Solid d Z)
    (hw : ∀ h, C d A Z I J h (X h)) (hb : I.card ∈ B) :
    Track (Fixed A Z) d (A ∪ Z) I [B] X := by
  by_cases live : A.Nonempty ∧ Z.Nonempty ∧ I.Nonempty
  · let r : Rect S α := ⟨A,Z,I⟩
    rw [Track]
    refine ⟨[(r,J)],fun h => [(r,X h)],fun _ => 1,?_,?_,by simp⟩
    · intro h
      refine ⟨.cons ⟨rfl,hw h⟩ .nil,?_,?_⟩
      · refine ⟨⟨?_,by simp⟩,?_,by simp,?_,?_⟩
        · intro g hg
          obtain rfl := List.mem_singleton.mp hg
          exact ⟨⟨hab,Subset.refl _,Subset.refl _,J,hw h⟩,hb⟩
        · intro g hg
          obtain rfl := List.mem_singleton.mp hg
          exact ⟨ha,hz⟩
        · intro g hg
          obtain rfl := List.mem_singleton.mp hg
          exact ⟨live.1.mono subset_union_left,live.2.2⟩
        · intro g hg
          obtain rfl := List.mem_singleton.mp hg
          exact ⟨live.1,live.2.1⟩
      · intro g hg
        obtain rfl := List.mem_singleton.mp hg
        exact ⟨rfl,rfl⟩
    · rw [Track]; exact fun _ => rfl
  · have he : X = fun _ => 1 := by
      funext h
      by_cases hh : I.Nonempty
      · apply empty_C _ (hw h)
        by_contra! h'
        exact live ⟨h'.1,h'.2,hh⟩
      · have h' := hw h
        rw [not_nonempty_iff_eq_empty.mp hh] at h'
        exact QueryCut.empty_letters hab h'
    rw [he]
    exact idle _ _ _ _ _

theorem alphabet {t : TwistTree.Tree I} (hab : Disjoint A Z) (ha : Solid d A) (hz : Solid d Z)
    (hu : ∀ h, Product d A Z h t (X h)) (bs : List (Finset ℕ))
    (hn : depth t ≤ bs.length) (hb : ∀ i (hi : i < bs.length), widths t i ⊆ bs[i]) :
    Track (Fixed A Z) d (A ∪ Z) I bs X := by
  induction t generalizing bs X with
  | leaf =>
    have he : X = fun _ => 1 := by
      funext h
      have hx := hu h
      rwa [Product] at hx
    rw [he]
    exact idle _ _ _ _ _
  | @branch I J l r il ir =>
    rw [depth] at hn
    simp only [Product] at hu
    choose R L W hR hL hW he using hu
    cases bs with
    | nil => simp at hn
    | cons b bs =>
      rw [List.length_cons,Nat.succ_le_succ_iff,max_le_iff] at hn
      have hw : I.card ∈ b := hb 0 (by simp) (by simp [widths])
      have hb' (i : ℕ) (hi : i < bs.length) : widths l i ∪ widths r i ⊆ bs[i] := by
        have ht := hb (i+1) (by simpa using hi)
        rw [widths] at ht
        exact ht
      have hr := ir hR bs hn.2 (fun i hi => subset_union_right.trans (hb' i hi))
      have hl := il hL bs hn.1 (fun i hi => subset_union_left.trans (hb' i hi))
      have hp : Track (Fixed A Z) d (A ∪ Z) I bs (fun h => R h * L h) :=
        hr.par hl (.inr (disjoint_children I J).symm)
          (fun _ _ _ _ _ p q => .inr ⟨p.1.trans q.1.symm,p.2.trans q.2.symm⟩)
          (Subset.refl _) (Subset.refl _) (filter_subset _ _) (filter_subset _ _)
      rw [show X = fun h => R h * L h * W h from funext he]
      exact (single hab ha hz hW hw).seq hp

theorem schedule [Nonempty α] (d : S → Bool) (t : TwistTree.Tree I) {s : Site S}
    (hs : s.Valid) (hArms : Arms d s) (n : ℕ) (hn : height s ≤ n) :
    Track (fun _ => True) d s.support I (plan t n) (fun h => eval d h t s) := by
  induction s generalizing n with
  | empty | leaf => exact idle _ _ _ _ _
  | node l r il ir =>
    obtain ⟨hl,hr,hd⟩ := Site.valid_node.mp hs
    rw [Arms] at hArms
    rw [height] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.succ_le_succ_iff,max_le_iff] at hn
      have hcut := (alphabet hd hArms.1 hArms.2 (fun h => cut_product d h t hd) (agenda t)
        (by simp [agenda]) (by intro i hi; simp [agenda])).erase
      have hpar : Track (fun _ => True) d (l.support ∪ r.support) I (plan t n)
          (fun h => eval d h t r * eval d h t l) :=
        (ir hr (QueryCut.arms_of_solid hArms.2) n hn.2).par
          (il hl (QueryCut.arms_of_solid hArms.1) n hn.1) (.inl hd.symm)
          (fun _ _ _ x y _ _ => .inl (hd.symm.mono x.2.1 y.2.1))
          subset_union_right subset_union_left (Subset.refl _) (Subset.refl _)
      rw [Site.support_node,plan,List.replicate_succ,List.flatten_cons]
      exact hcut.seq hpar

theorem sites [Nonempty α] (d : S → Bool) (t : TwistTree.Tree I) {s : Site S}
    (hs : s.Valid) (hArms : Arms d s) (n : ℕ) (hn : height s ≤ n) :
    ∃ rows : List (List (Rect S α × Finset α)), ∀ h : ℝ, ∃ zs : List (List (Wire S α)),
      List.Forall₂ (List.Forall₂ (Matches d h)) rows zs ∧
      List.Forall₂ (Batch d h s.support I) (plan t n) zs ∧
      (zs.map fun row => (row.map Prod.snd).prod).reverse.prod = eval d h t s :=
  (schedule d t hs hArms n hn).rows

end FourierSchur.QueryCutTemplate

end
end

-- Query Segments Cuts
section

/-! # Pole estimates and disjoint supports of aligned alphabet cuts -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QuerySegmentsCuts
open QueryCapacity QuerySegmentsWire QuerySegmentsTail QuerySegmentsParents
open Finset TwistSites MixedConnection ModeDecomposition QueryCut

variable {S : Type} [Fintype S] [DecidableEq S] {k d : ℕ} {o : S → Bool} {h : ℝ}
    {E : Finset S} {I : Finset (Fin d)} {sizes : Finset ℕ}

variable (xs : List (Wire S (Fin d)))

def lhs (i : Fin xs.length) := (xs.get i).1.A
def rhs (i : Fin xs.length) := (xs.get i).1.B
def interval (i : Fin xs.length) := (xs.get i).1.I
def child (o : S → Bool) (h : ℝ) (i : Fin xs.length) := cut o h (xs.get i)

theorem map_current (o : S → Bool) (h t : ℝ) :
    (xs.map (current o h t)).sum =
    ∑ i, Connection.residue h (weighted o (lhs xs i) (rhs xs i) (interval xs i) (child xs o h i) t) := by
  have hh := congrArg (fun l => (l.map (current o h t)).sum) (List.ofFn_get xs)
  simpa only [List.map_ofFn,List.sum_ofFn] using! hh.symm

variable {xs}

theorem separated (e : Fin k ≃ S) (hx : QueryCut.Batch o h E I sizes xs) :
    TransportBlocks.Separate (blocks (lhs xs) (rhs xs) e) := by
  refine QuerySegmentsParents.unique _ _ _ hx.base.pulse.1 ?_
  intro i j
  rcases lt_trichotomy i j with h|h|h
  · exact List.pairwise_iff_get.mp hx.aligned i j h
  · subst j; exact .inr ⟨rfl,rfl⟩
  · rcases List.pairwise_iff_get.mp hx.aligned j i h with h|⟨h,k⟩
    · exact .inl h.symm
    · exact .inr ⟨h.symm,k.symm⟩

theorem field_estimate (hx : QueryCut.Batch o h E I sizes xs)
    (hh : |h| ≤ 1) {p : ℝ} (hp : volume S (Fin d) ≤ p) (t : ℝ) :
    ‖(xs.map (current o h t)).sum‖ ≤ p^3 := by
  have hv := nonnegative S (Fin d)
  have hc : (Fintype.card (Fin xs.length):ℝ) ≤ volume S (Fin d) := by
    unfold volume
    exact_mod_cast pulse_card _ hx.base.pulse (fun i => hx.live _ (List.get_mem _ i))
  rw [map_current]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin xs.length, volume S (Fin d)^2 := by
      refine sum_le_sum fun i _ => ?_
      have hd : Disjoint (lhs xs i) (rhs xs i) := (hx.base.pulse.1 i)
      have hn : IsSelfAdjoint (numberOp o (rhs xs i) (child xs o h i)) := (HilbertConnection.count_self (block_star o (rhs xs i)) (child xs o h i))
      rw [← QuerySegmentsWire.field o hd,turn,Infinity.sandwich_norm
        (rotation_unitary _ hn _) (rotation_unitary _ hn _),pole,Connection.residue_norm]
      exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans (TwoGroupsBounds.coupling_le _ _ _ _)
    _ = (Fintype.card (Fin xs.length):ℝ)*volume S (Fin d)^2 := by simp [nsmul_eq_mul]
    _ ≤ volume S (Fin d) * volume S (Fin d)^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = volume S (Fin d)^3 := by ring
    _ ≤ _ := pow_le_pow_left₀ hv hp _

end FourierSchur.QuerySegmentsCuts

end
end

-- Two Groups Clean
section

/-!
# The clean forward and inverse in the coordinates of the actual comb

Only the compilation accuracy of the real connection queries on their
reachable inputs is needed here. The phase, starting value, analytic
bound and prefix geometry are supplied by the preceding proofs.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.TwoGroupsClean
open Set Matrix HeckeTensor PhaseLogHecke PhaseLogCalls PhaseLogClean PhaseLogInverse
open TwoGroupsConclusion TwoGroupsCount TwoGroupsSibling TwistTree

variable {k d : ℕ} [Nonempty (Fin d)] {T : Realization k d}
  {t : TwistTree.Tree (Finset.univ : Finset (Fin d))}
  {A L h : ℝ} {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem basis {J : Matrix κ (Register k d) ℂ} {V : Query → Matrix κ κ ℂ}
    (ht : Ordered t) (hb : Balanced t) (ha : 0 ≤ A) (hl : 1 ≤ L)
    (hk : (k:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hh : h ∈ Icc (-1:ℝ) 0) (hj : Jᴴ * J = 1)
    (hp : Local (S k t) J V (Real.exp (-(A+countFactor A (3000+8) 3+3)*L))
      (schedule A (3000+8) 3 L h) (atParameter T 0)) :
    let l := schedule A (3000+8) 3 L h
    let X := J * atParameter T 0
    let Y := J * atParameter T h
    ‖(Matrix.toEuclideanLin (circuit V l * X - Y)).toContinuousLinearMap‖ ≤ Real.exp (-A*L) ∧
    ‖(Matrix.toEuclideanLin (circuit (reverseGate V) (backwards l) * Y - X)
      ).toContinuousLinearMap‖ ≤ Real.exp (-A*L) := by
  obtain ⟨P,_,hn,hf,he,hc⟩ := compiled T ht hb
  rw [← he] at hp
  exact HolomorphicClean.basis ha (by norm_num : (0:ℝ) ≤ 8) hl (budget_ge k d)
    (exponential hl hk hd) hh hn hf hc hj hp

open HolomorphicProduct PhaseLogRetained PhaseLogComplete

theorem enlarge {R : Type*} [CStarAlgebra R] {F : ℝ → R} {K M : ℝ}
    (hf : Factor K F) (hk : K ≤ M) : Factor M F := by
  induction hf with
  | phi hs hd h1 h2 he => exact .phi hs hd (h1.trans hk) (h2.trans hk) he
  | twist hE hlog hH hnH hnN hnB he =>
    exact .twist hE (hlog.trans hk) hH (hnH.trans hk) (hnN.trans hk) (hnB.trans hk) he
  | adjoint _ ih => exact .adjoint ih

/-- The same list of query parameters works simultaneously on every
size and alphabet in the stated range. -/
theorem uniform {A : ℝ} (ha : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ p n : ℕ, Odd p ∧ (p:ℝ) ≤ B*L ∧ ∀ h ∈ Icc (-1:ℝ) 0,
        PhaseLogResult.program n p h = (PhaseLogResult.program n p (-1)).map (scale (-h)) ∧
        Inside h (PhaseLogResult.program n p h) ∧ ((PhaseLogResult.program n p h).length : ℝ) ≤ B*L^2 ∧
        ∀ k d : ℕ, ∀ [Nonempty (Fin d)], (k:ℝ) ≤ Real.exp L → (d:ℝ) ≤ Real.exp L →
        ∀ T : Realization k d, ∀ t : TwistTree.Tree (Finset.univ : Finset (Fin d)),
          Ordered t → Balanced t →
          (run (S k t) (PhaseLogResult.program n p h))ᴴ * run (S k t) (PhaseLogResult.program n p h) = 1 ∧
          Accurate T (run (S k t) (PhaseLogResult.program n p h)) h (Real.exp (-A*L)) := by
  obtain ⟨B,hb,hs⟩ := HolomorphicPhase.lemma_6_4 ha (by norm_num : (0:ℝ) ≤ 8)
  refine ⟨B,hb,fun L hl => ?_⟩
  obtain ⟨p,hp,hp',hc⟩ := hs L hl
  have hx : 2 ≤ Real.exp (8*L) := by linarith [Real.add_one_le_exp (8*L)]
  obtain ⟨n,hn⟩ := hc _ hx le_rfl
  refine ⟨p,n,hp,hp',fun h hh => ?_⟩
  obtain ⟨hr,hi,hw,hf⟩ := hn h hh
  refine ⟨hr,hi,hw,fun k d _ hk hd T t ht hb => ?_⟩
  obtain ⟨P,_,hsize,hf',he,hm⟩ := compiled T ht hb
  have hb' := exponential hl hk hd
  rw [← he]
  exact hf k d T P (hsize.trans hb') (fun F hF => enlarge (hf' F hF) hb') hm

end FourierSchur.TwoGroupsClean

end
end

-- Two Groups Levels
section

/-!
# Lemma 6.3 with the explicit parallel schedule

The phased family is fixed for the entire interval. At each real
parameter the schedule realizes the same matrix in paired-word
coordinates, with all level counts independent of the letters.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsLevels
open Finset Matrix TwistTree PrefixCoordinates TwoGroupsSibling TwoGroupsConclusion
open HeckeTensor HeckeEncoding PhaseLogHecke

variable {k d : ℕ} [Nonempty (Fin d)]

theorem levels (k : ℕ) {t : TwistTree.Tree (univ : Finset (Fin d))}
    (hd : depth t = Nat.clog 2 d) (h : ℝ) :
    ∃ (s : Site (Sites k)) (ls : List (List (O k d))),
      s.Valid ∧ s.leaves = (comb k).leaves ∧ height s ≤ Nat.clog 2 k + 2 ∧
      ls.length ≤ 2 * Nat.clog 2 k ∧ (∀ l ∈ ls, Layer Prod.fst univ h l) ∧
      Rounds (Slice Prod.fst h univ univ) ((Nat.clog 2 k+2) * Nat.clog 2 d)
        (eval Prod.fst h t s) ∧
      eval Prod.fst h t s * ls.flatten.reverse.prod = op k d (S k t h) := by
  obtain ⟨s,ls,hv,he,hs,hn,hl,ha⟩ := balanced_action k (univ : Finset (Fin d)) h
  refine ⟨s,ls,hv,he,hs,hn,hl,?_,?_⟩
  · have hu : s.support = univ := (congrArg List.toFinset he).trans (comb_support k)
    have hm := site_rounds Prod.fst h t hv
    rw [hu,hd] at hm
    exact hm.mono (Nat.mul_le_mul_right _ hs)
  · rw [S,(op k d).apply_symm_apply]
    exact ha t

theorem lemma_6_3 (T : Realization k d) :
    ∃ t : TwistTree.Tree (univ : Finset (Fin d)),
      Ordered t ∧ Balanced t ∧ depth t = Nat.clog 2 d ∧
      (∀ n, (widths t n).card ≤ 2) ∧ S k t 0 = 1 ∧
      (∀ x : Labels k d, ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ ContinuousOn φ (Set.Icc (-1:ℝ) 0) ∧
        ∀ h ∈ Set.Icc (-1:ℝ) 0, S k t h *ᵥ (fun i => atParameter T 0 i x) =
          Transport.cis (φ h) • (fun i => atParameter T h i x)) ∧
      ∀ h : ℝ, ∃ (s : Site (Sites k)) (ls : List (List (O k d))),
        s.Valid ∧ s.leaves = (comb k).leaves ∧ height s ≤ Nat.clog 2 k + 2 ∧
        ls.length ≤ 2 * Nat.clog 2 k ∧ (∀ l ∈ ls, Layer Prod.fst univ h l) ∧
        Rounds (Slice Prod.fst h univ univ) ((Nat.clog 2 k+2) * Nat.clog 2 d)
          (eval Prod.fst h t s) ∧
        eval Prod.fst h t s * ls.flatten.reverse.prod = op k d (S k t h) := by
  obtain ⟨t,ht,hb,hd,h0,hc⟩ := TwoGroupsConclusion.lemma_6_3 T
  exact ⟨t,ht,hb,hd,two_sizes hb,h0,hc,levels k hd⟩

end FourierSchur.TwoGroupsLevels

end
end

-- Rect Create Compute
section

/-! # Lemma 5.2. Both directions of the classical rectangular register computation -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.RectCreate
open RectRegisters RectWire BitCircuit RoutingCircuit
variable {N d v : ℕ} {A : Type} [Encoding A] {x : Item N d v → A}

theorem header_cost (he : N = d*v) :
    From (initial (N:=N) (d:=d) (v:=v)) header 2 := by
  by_cases h : Nonempty (Item N d v)
  · obtain ⟨i⟩ := h
    exact ⟨_,HasCost.const _ (header i),header_eq he i⟩
  let p : Packet N := ⟨fun _ => 0⟩
  exact ⟨_,HasCost.const _ ((0 : Fin (N+1)),(Fin.natAdd d : Fin N → Fin (d+N)),p),fun i => (h ⟨i⟩).elim⟩

theorem read_field {p : Item N d v → Packet N} (h : From x p 0)
    (j : Fin N) (z : Fin 4) : From x (fun i => field (p i) j z) 0 :=
  (unpack h).get (finProdFinEquiv (j,z)).succ

theorem copy_cost : From (initial (N:=N) (d:=d) (v:=v)) copy 0 := by
  have h := From.self (initial (N:=N) (d:=d) (v:=v))
  have e : From initial (copy (N:=N) (d:=d) (v:=v)) ((N*4+1)*0) := by
    apply assemble
    · exact (unpack h).get 0
    intro j z
    change From _ (fun i => field (copy i) j z) 0
    fin_cases z
    · erw [show (fun i : Item N d v => field (copy i) j 0) = (fun i => field (initial i) j 2) from funext fun i => (q_fields i j).1]
      exact read_field h j 2
    · erw [show (fun i : Item N d v => field (copy i) j 1) = (fun i => field (initial i) j 3) from funext fun i => (q_fields i j).2.1]
      exact read_field h j 3
    · erw [show (fun i : Item N d v => field (copy i) j 2) = (fun i => field (initial i) j 2) from funext fun i => (q_fields i j).2.2.1]
      exact read_field h j 2
    · erw [show (fun i : Item N d v => field (copy i) j 3) = (fun i => field (initial i) j 3) from funext fun i => (q_fields i j).2.2.2]
      exact read_field h j 3
  exact e

theorem basic {a : Item N d v → Fin (N+1)} (h : From x a 0) :
    From x a (per N) := h.weaken (Nat.zero_le _)

theorem complete_cost (hd : d ≤ N+1) (hv : v ≤ N+1)
    (h : From x initial 0) (ho : From x order 0)
    (hc : From x (fun i => (header i).2.2) 0) :
    From x complete ((N*4+1)*per N) := by
  apply assemble
  · exact basic ((unpack hc).get 0)
  intro j z
  have hl : From x (fun i => i.l) 0 := (unpack h).get 0
  change From x (fun i => field (complete i) j z) (per N)
  fin_cases z
  · erw [show (fun i : Item N d v => field (complete i) j 0) = (fun i => field (header i).2.2 j 0) from funext fun i => (top_fields i j).1]
    exact basic (read_field hc j 0)
  · erw [show (fun i : Item N d v => field (complete i) j 1) = (fun i => field (header i).2.2 j 1) from funext fun i => (top_fields i j).2]
    exact basic (read_field hc j 1)
  · refine branch j hl (read_field h j 0) ((ho.get j).snd.map (raise hd))
      ?_ (fun i hi => (p_fields i j hi).1) (fun i hi => Fin.ext (tail_fields i j hi).1)
    change 0 + Nat.clog 2 (N+1)*2 ≤ _
    omega
  · refine branch j hl (read_field h j 1) ((ho.get j).fst.map (raise hv))
      ?_ (fun i hi => (p_fields i j hi).2) (fun i hi => Fin.ext (tail_fields i j hi).2)
    change 0 + Nat.clog 2 (N+1)*2 ≤ _
    omega

theorem restore_cost (h : From x copy 0) (hc : From x complete 0) :
    From x initial ((N*4+1)*per N) := by
  apply assemble
  · exact basic ((unpack h).get 0)
  intro j z
  have hl : From x (fun i => i.l) 0 := (unpack h).get 0
  change From x (fun i => field (initial i) j z) (per N)
  fin_cases z
  · exact branch j hl (read_field hc j 2) (LabelRankBits.const x 0) (by omega)
      (fun i hi => (p_fields i j hi).1.symm) (fun i hi => p_blank i j hi 0)
  · exact branch j hl (read_field hc j 3) (LabelRankBits.const x 0) (by omega)
      (fun i hi => (p_fields i j hi).2.symm) (fun i hi => p_blank i j hi 1)
  · erw [show (fun i : Item N d v => field (initial i) j 2) = (fun i => field (copy i) j 2) from funext fun i => (q_fields i j).2.2.1.symm]
    exact basic (read_field h j 2)
  · erw [show (fun i : Item N d v => field (initial i) j 3) = (fun i => field (copy i) j 3) from funext fun i => (q_fields i j).2.2.2.symm]
    exact basic (read_field h j 3)

end FourierSchur.RectCreate

end
end

-- Rect Replace Route
section

/-! # Static projections and the prefix of the ordered completion -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.RectReplace
open RectRegisters RectWire RoutingCircuit BitCircuit RectCreate
variable {N d v : ℕ}

theorem agree (x : Key N d v) (j : Fin N) :
    field (withQ x) j 0 = field (withC x) j 0 ∧
    field (withQ x) j 1 = field (withC x) j 1 ∧
    field (withQ x) j 2 = field (copy x.1) j 2 ∧
    field (withQ x) j 3 = field (copy x.1) j 3 ∧
    field (copy x.1) j 0 = field (withQ x) j 2 ∧
    field (copy x.1) j 1 = field (withQ x) j 3 := by
  unfold withQ withC copy
  rcases lt_or_ge j.val x.1.l.val with h|h
  · repeat' first | constructor | apply Fin.ext | (rw [occupied _ _ _ _ j h,occupied _ _ _ _ j h]; rfl)
  · simp only [blank _ _ _ _ j h,and_self]

theorem zero_cost {A : Type} [Encoding A] {a : Key N d v → A} {p : Key N d v → Packet N}
    (h0 : From a (fun x => (p x).data 0) 0)
    (h : ∀ j : Fin N, ∀ z : Fin 4, From a (fun x => field (p x) j z) 0) :
    From a p 0 :=
  (assemble (p:=p) h0 h).weaken (by simp)

theorem forward (hd : 2 ≤ d) :
    From (fromData (N:=N) (v:=v) hd) (toData hd) 0 := by
  have h := From.self (fromData (N:=N) (v:=v) hd)
  have c := unpack h.snd.snd.snd.snd
  have q := unpack h.fst.fst
  have hp : From (fromData (N:=N) (v:=v) hd) withQ 0 := by
    apply zero_cost (p:=withQ) (c.get 0)
    intro j z
    fin_cases z
    · exact SparseLookup.from_eq (c.get (finProdFinEquiv (j,0)).succ) (fun x => (agree x j).1.symm)
    · exact SparseLookup.from_eq (c.get (finProdFinEquiv (j,1)).succ) (fun x => (agree x j).2.1.symm)
    · exact SparseLookup.from_eq (q.get (finProdFinEquiv (j,2)).succ) (fun x => (agree x j).2.2.1.symm)
    · exact SparseLookup.from_eq (q.get (finProdFinEquiv (j,3)).succ) (fun x => (agree x j).2.2.2.1.symm)
  exact h.snd.fst.pair (h.snd.snd.fst.pair (h.snd.snd.snd.fst.pair hp))

theorem copy_from (hd : 2 ≤ d) :
    From (toData (N:=N) (v:=v) hd) (fun x => copy x.1) 0 := by
  have q := unpack (From.self (toData (N:=N) (v:=v) hd)).snd.snd.snd
  apply zero_cost (p:=fun x : Key N d v => copy x.1) (q.get 0)
  intro j z
  fin_cases z
  · exact SparseLookup.from_eq (q.get (finProdFinEquiv (j,2)).succ)
      (fun x => (agree x j).2.2.2.2.1.symm)
  · exact SparseLookup.from_eq (q.get (finProdFinEquiv (j,3)).succ)
      (fun x => (agree x j).2.2.2.2.2.symm)
  · exact SparseLookup.from_eq (q.get (finProdFinEquiv (j,2)).succ)
      (fun x => (agree x j).2.2.1)
  · exact SparseLookup.from_eq (q.get (finProdFinEquiv (j,3)).succ)
      (fun x => (agree x j).2.2.2.1)

theorem first_cells (x : Key N d v) (j : Fin N) (hj : j.val < x.1.l.val) :
    (field (withC x) j 2).val = (order x.1 j).2.val ∧
    (field (withC x) j 3).val = (order x.1 j).1.val := by
  unfold withC
  rw [order_left x.1 j hj,occupied _ _ _ _ j hj,occupied _ _ _ _ j hj]
  exact ⟨rfl,rfl⟩

theorem apply_mask {A : Type} [Encoding A] {a : Key N d v → A} {m : ℕ} (hm : m ≤ N+1)
    (j : Fin N) (z : Fin 4) {f : Key N d v → Fin m}
    (hl : From a (fun x => x.1.l) 0) (hf : From a f 0)
    (he : ∀ x, j.val < x.1.l.val → (field (withC x) j z).val = (f x).val) :
    From a (fun x => field (withC x) j z) (per N) := by
  have h := SchurTrim.choose (SchurTrim.before j hl) (hf.map (raise hm))
    (SchurTrim.constant a 0)
  have hcost : (4*GateBounds.bits (N+1)+7) + (0+width (Fin (N+1))*2+2) +
      width (Fin (N+1))*3 ≤ per N := by
    change (4*Nat.clog 2 (N+1)+7) + (0+Nat.clog 2 (N+1)*2+2) + Nat.clog 2 (N+1)*3 ≤ _
    unfold per
    omega
  refine SparseLookup.from_eq (h.weaken hcost) ?_
  intro x
  simp only [decide_eq_true_eq]
  split
  · exact Fin.ext (he x ‹_›).symm
  · exact (blank x.1.l x.1.r x.2.2.2 x.1.L.C j (le_of_not_gt ‹_›) z).symm

theorem withC_cost {A : Type} [Encoding A] {a : Key N d v → A}
    (hd : d ≤ N+1) (hv : v ≤ N+1) (hq : From a withQ 0)
    (ho : From a (fun x => order x.1) 0) :
    From a withC ((N*4+1)*per N) := by
  have h := unpack hq
  have hl : From a (fun x => x.1.l) 0 := h.get 0
  apply assemble
  · exact hl.weaken (Nat.zero_le _)
  intro j z
  change From a (fun x => field (withC x) j z) (per N)
  fin_cases z
  · exact SparseLookup.from_eq ((h.get (finProdFinEquiv (j,0)).succ).weaken (Nat.zero_le _))
      (fun x => (agree x j).1)
  · exact SparseLookup.from_eq ((h.get (finProdFinEquiv (j,1)).succ).weaken (Nat.zero_le _))
      (fun x => (agree x j).2.1)
  · exact apply_mask hd j 2 hl (ho.get j).snd (fun x hj => (first_cells x j hj).1)
  · exact apply_mask hv j 3 hl (ho.get j).fst (fun x hj => (first_cells x j hj).2)

theorem backward {b : ℕ} (hd : 2 ≤ d) (hd' : d ≤ N+1) (hv : v ≤ N+1)
    (ho : From (copy (N:=N) (d:=d) (v:=v)) order b)
    (hm : From (copy (N:=N) (d:=d) (v:=v)) Item.metaData b) :
    From (toData (N:=N) (v:=v) hd) (fromData hd) (2*b+(N*4+1)*per N) := by
  have q := copy_from (N:=N) (v:=v) hd
  let a := fun x : Key N d v => (toData hd x,copy x.1,x.1.metaData,order x.1)
  have ha : From (toData hd) a (2*b) := by
    refine ((From.self (toData hd)).pair
      (q.pair ((q.trans (hm.restrict Sigma.fst)).pair (q.trans (ho.restrict Sigma.fst))))).weaken ?_
    omega
  have h := From.self a
  have c := withC_cost hd' hv h.fst.snd.snd.snd h.snd.snd.snd
  refine ha.trans ?_
  exact ((h.snd.fst.pair h.snd.snd.fst).pair
    (h.fst.fst.pair (h.fst.snd.fst.pair (h.fst.snd.snd.fst.pair c)))).weaken (by omega)

end FourierSchur.RectReplace

end
end

-- Hodge Complement
section

/-! # Appendix D.3. Computing the ordered complement in either direction

Mark every possible cell by a batched join. Sort unmarked cells first in
column and row order and overwrite the remaining rows by padding. No
branch of the circuit depends on the two lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.HodgeComplement
open HodgeCode BitCircuit RoutingCircuit
open RoutingRecord (asPair asLex lex_compare)
variable {N d v : ℕ} {X A : Type} [Encoding A]

theorem row_from (hN : N = d*v) (x : X → Fin N → Grid N d v) :
    From (fun z => (x z,slots hN)) (fun z => rows hN (x z))
      (lookupCost N (width (Grid N d v))) := by
  let u := fun z => (x z,slots hN)
  have h := From.self u
  have hf := lookup_cost h.fst h.snd
  refine (hf.pair h.snd).trans (t:=0) ?_
  let a := fun z => (stamp (x z) (slots hN),slots hN)
  have ha := From.self a
  apply From.wires
  intro i
  have ht := ((ha.fst.get i).pair ((ha.snd.get i).map (asLex _ _))).map (asLex _ _)
  apply SparseLookup.from_eq ht
  intro z
  have he : stamp (x z) (slots hN) i = marked (x z) (slots hN i) :=
    Bool.eq_iff_iff.mpr ((stamp_spec _ _ _).trans decide_eq_true_iff.symm)
  change toLex (stamp (x z) (slots hN) i,toLex (slots hN i)) = _
  rw [he]
  rfl

theorem read_rows (r : X → Fin N → Row N d v) :
    From r (fun z i => extract (r z i) i) (2 + N*(CosetCode.w (d+N)*3)) := by
  let a := fun z => (r z,fun i : Fin N => Fin.natAdd d i)
  have hi : From r a 2 := (From.self r).pair ⟨_,HasCost.const _ _,fun _ => rfl⟩
  refine hi.trans ?_
  apply From.tab
  intro i
  have ht := (From.self a)
  have hr := (ht.fst.get i).map (asPair _ _)
  simpa only [zero_add] using! hr.fst.select (ht.snd.get i) (hr.snd.map (asPair _ _)).snd

theorem compute (hN : N = d*v) (h : 2 ≤ N)
    (f : X → A) (x : X → Fin N → Grid N d v) (hx : From f x 0)
    (σ : X → Equiv.Perm (Fin N)) (hs : ∀ z, StrictMono (rows hN (x z) ∘ σ z)) :
    From f (fun z i => extract (rows hN (x z) (σ z i)) i) (cost N d v) := by
  let _ : NeZero (d+N) := ⟨by omega⟩
  let _ : NeZero (v+N) := ⟨by omega⟩
  have hi : From f (fun z => (x z,slots hN)) 2 :=
    hx.pair ⟨_,HasCost.const _ _,fun _ => rfl⟩
  have hb : Compare Bool 1 := HasCost.binary (fun x y => decide (y < x))
  have hc := lex_compare hb (lex_compare (fin_compare (v+N)) (fin_compare (d+N)))
  have hw := HodgePermuteSort.order h hc (fun z => rows hN (x z)) (From.self _) σ hs
  have hr := ((hi.trans (row_from hN x)).trans hw).trans (read_rows _)
  simpa only [cost,sortCost,cmp,Nat.add_assoc] using! hr

theorem from_suffix (N d v : ℕ) (hN : N=d*v) (hd : 2 ≤ d) (hv : 1 ≤ v) :
    From (fun p : Pair N d v => (p.C,p.Z)) (fun p => (p.C,p.Y)) (cost N d v) := by
  let f := fun p : Pair N d v => (p.C,p.Z)
  let x := fun p : Pair N d v => padded p.hn p.u p.z
  have hu := From.self f
  have hx : From f x 0 := From.wires fun i => (hu.fst.snd.snd.fst.get i).pair (hu.snd.get i)
  choose σ hs he using (fun p : Pair N d v =>
    correct hN p.hk p.hn p.size p.m p.u p.y p.z p.hm p.hu p.hy p.hz p.hfull)
  have h := compute hN (by nlinarith) f x hx σ hs
  have g : From f (fun p => p.Y) (cost N d v) := SparseLookup.from_eq h fun p => funext (he p)
  simpa only [zero_add] using hu.fst.pair g

theorem from_prefix (N d v : ℕ) (hN : N=d*v) (hd : 2 ≤ d) (hv : 1 ≤ v) :
    From (fun p : Pair N d v => (p.C,p.Y)) (fun p => (p.C,p.Z)) (cost N d v) := by
  let f := fun p : Pair N d v => (p.C,p.Y)
  let x := fun p : Pair N d v => padded p.hk p.m p.y
  have hu := From.self f
  have hx : From f x 0 := From.wires fun i => (hu.fst.snd.fst.get i).pair (hu.snd.get i)
  choose σ hs he using (fun p : Pair N d v =>
    correct hN p.hn p.hk ((Nat.add_comm _ _).trans p.size) p.u p.m p.z p.y p.hu p.hm p.hz p.hy
      (RectHodge.flip p.hfull))
  have h := compute hN (by nlinarith) f x hx σ hs
  have g : From f (fun p => p.Z) (cost N d v) := SparseLookup.from_eq h fun p => funext (he p)
  simpa only [zero_add] using hu.fst.pair g

end FourierSchur.HodgeComplement

end
end

-- Rect Create Cost
section

/-! # D.3. Register and gate counts for creating the full rectangle -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.RectCreate
open BitCircuit
open Tableaux (Word)

abbrev Meta (N d v : ℕ) :=
  Fin (N+1) × Word N (v+N) × Word N (v+N) × Word N (d+N) × Word N (d+N)

abbrev Result (N d v : ℕ) :=
  (RectWire.Packet N × Meta N d v) × Fin (N+1) × Word N (d+N) × RectWire.Packet N

def fee (N d v : ℕ) :=
  192*((2*RectWire.budget N + 2 + (N*4+1)*(100*(Nat.clog 2 (N+1)+1))) +
       ((N*4+1)*(100*(Nat.clog 2 (N+1)+1)))) +
  3*(BitCircuit.width (RectWire.Packet N) + BitCircuit.width (Result N d v))

theorem fin_width (n : ℕ) : width (Fin n) = Nat.clog 2 n := rfl

theorem word_size (N m : ℕ) (hm : m ≤ N) :
    Nat.clog 2 (m+N) ≤ Nat.clog 2 (N+1)+1 := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2),pow_succ]
  have := Nat.le_pow_clog (by decide : 1 < 2) (N+1)
  omega

theorem registers (N d v : ℕ) (hn : 2 ≤ N) (hd : d ≤ N) (hv : v ≤ N) :
    width (RectWire.Packet N) + width (Result N d v) ≤
      22*N*(Nat.clog 2 (N+1)+1) := by
  simp only [Result,RectWire.Packet,Meta,Word,LabelConversion.packed_width,
    width_product,width_function,fin_width,Fintype.card_fin]
  let b := Nat.clog 2 (N+1)
  have hb : b+1 ≤ N*(b+1) := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith only [hb,hn,Nat.mul_le_mul_left N (word_size N d hd),
    Nat.mul_le_mul_left N (word_size N v hv),Nat.zero_le b]

theorem fee_bound : ∃ C : ℕ, ∀ N d v, N = d*v → 2 ≤ d → 1 ≤ v →
    fee N d v ≤ C*N*(Nat.clog 2 (N+1)+1)^3 := by
  obtain ⟨C,h⟩ := RectWire.budget_bound
  refine ⟨384*C+200000,fun N d v he hd hv => ?_⟩
  have hd' : d ≤ N := he.symm ▸ Nat.le_mul_of_pos_right d hv
  have hv' : v ≤ N := he.symm ▸ Nat.le_mul_of_pos_left v (by omega : 0 < d)
  have hn := hd.trans hd'
  let b := Nat.clog 2 (N+1)
  have hb : b+1 ≤ N*(b+1) := Nat.le_mul_of_pos_left _ (by omega)
  have hc : b+1 ≤ (b+1)^3 := Nat.le_self_pow (by decide) _
  unfold fee
  nlinarith only [h N hn, registers N d v hn hd' hv', hb,
    Nat.mul_le_mul_left N hc,Nat.zero_le b,hn]

end FourierSchur.RectCreate

end
end

-- Cut Insert Realize
section

/-! Reconstructing paired masks and labels from the merged row words. -/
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

open RowsRealize (count)

theorem pack_mask (x : Fin k → Fin r ⊕ ℕ) :
    ∃ (m : Fin (k+1)) (u : Mask k r m.val) (w : Fin m.val → ℕ),
      x = fun a => Sum.map id w (u.val a) := by
  let S := univ.filter fun i => ∃ j, x i = Sum.inr j
  let m : Fin (k+1) := ⟨S.card,Nat.lt_succ_of_le (by simpa using S.card_le_univ)⟩
  let e : Fin m.val ≃o S := S.orderIsoOfFin rfl
  have hS : ∀ i : S, ∃ j, x i = Sum.inr j := fun i => (mem_filter.mp i.property).2
  have hT : ∀ i, i ∉ S → ∃ j, x i = Sum.inl j := by
    intro i hi
    cases he : x i with
    | inl j => exact ⟨j,rfl⟩
    | inr j => exact (hi (mem_filter.mpr ⟨mem_univ _,j,he⟩)).elim
  let u := fun i => if hi : i ∈ S then Sum.inr (e.symm ⟨i,hi⟩) else Sum.inl (hT i hi).choose
  have hu : Hecke.MaskOK u := by
    constructor
    · intro i j p q hij hi hj
      unfold u at hi hj
      split at hi
      · split at hj
        · rw [← Sum.inr.inj hi, ← Sum.inr.inj hj]
          exact e.symm.strictMono hij
        · contradiction
      · contradiction
    · intro p
      refine ⟨(e p).val, ?_⟩
      unfold u
      rw [dif_pos (e p).property]
      simp
  refine ⟨m,⟨u,hu⟩,fun p => (hS (e p)).choose,?_⟩
  funext i
  by_cases hi : i ∈ S
  · simp [u,hi]
    exact (hS ⟨i,hi⟩).choose_spec
  · simp [u,hi]
    exact (hT i hi).choose_spec

theorem counts_mask (u : Mask k r m) (w : Fin m → ℕ) (f : ℕ) :
    count w (time f u) = tally (fun a => Sum.map id w (u.val a)) f :=
  funext fun i => tally_mask u w f i

theorem counts_total (w : Fin m → ℕ) (hw : ∀ j, w j < d) :
    ∑ i : Fin d, count w m i.val = m := by
  simp only [count,Finset.card_filter]
  rw [Finset.sum_comm]
  have hj (j : Fin m) : (∑ i : Fin d, if j.val < m ∧ w j = i.val then 1 else 0) = 1 := by
    rw [sum_eq_single (⟨w j,hw j⟩ : Fin d)]
    · exact if_pos ⟨j.isLt,rfl⟩
    · exact fun i _ hi => if_neg (fun h => hi (Fin.ext h.2.symm))
    · simp
  simp only [hj]
  simp

theorem time_reaches (u : Mask k r m) (f : ℕ) :
    ∃ g : ℕ, ∀ i : Fin m, i.val < f ↔ i.val < time g u := by
  by_cases hf : f < m
  · refine ⟨(slot u ⟨f,hf⟩).val,fun i => ?_⟩
    rw [time_iff]
    exact ((slot_order u).lt_iff_lt (a := i) (b := ⟨f,hf⟩)).symm
  · refine ⟨k,fun i => ?_⟩
    rw [time_total k le_rfl]
    omega

theorem counts_order (u : Mask k r m) (w : Fin m → ℕ)
    (ho : ∀ f, Antitone (tally (fun a => Sum.map id w (u.val a)) f))
    (f : ℕ) : Antitone (count w f) := by
  obtain ⟨g,hg⟩ := time_reaches u f
  have he : count w f = count w (time g u) := by
    funext i
    exact congrArg card (filter_congr fun j _ => and_congr_left' (hg j))
  rw [he,counts_mask]
  exact ho g

theorem realize_flat (x : Bool → Fin k → Fin r ⊕ ℕ)
    (hd : ∀ b i j, x b i = Sum.inr j → j < d)
    (ho : ∀ b f, Antitone (tally (x b) f))
    (he : tally (x false) k = tally (x true) k) :
    ∃ y : Residual k r d, flat y = x := by
  obtain ⟨m,u,w,hw⟩ := pack_mask (x false)
  obtain ⟨n,v,z,hz⟩ := pack_mask (x true)
  have hw' (j : Fin m.val) : w j < d := hd false _ _
    (by simp [hw,slot_spec] : x false (slot u j) = Sum.inr (w j))
  have hz' (j : Fin n.val) : z j < d := hd true _ _
    (by simp [hz,slot_spec] : x true (slot v j) = Sum.inr (z j))
  rw [hw,hz,← counts_mask,← counts_mask,time_total k le_rfl,time_total k le_rfl] at he
  have hmn : m = n := by
    apply Fin.ext
    rw [← counts_total w hw',← counts_total z hz',he]
  subst n
  let W := fun b : Bool => if b then z else w
  have hd' : ∀ b j, W b j < d := by
    rintro (_|_)
    · exact hw'
    · exact hz'
  have ho' : ∀ b f, Antitone (count (W b) f) := by
    rintro (_|_)
    · exact counts_order u w (hw ▸ ho false)
    · exact counts_order v z (hz ▸ ho true)
  obtain ⟨p,hp⟩ := RowsRealize.realize W hd' ho' he
  refine ⟨⟨⟨m,u,v⟩,p⟩,?_⟩
  change row p = W at hp
  funext b
  cases b
  · rw [hw]
    change (fun i => Sum.map id (row p false) (u.val i)) = _
    rw [hp]
    rfl
  · rw [hz]
    change (fun i => Sum.map id (row p true) (v.val i)) = _
    rw [hp]
    rfl

end FourierSchur.CutInsert

end
end

-- Cut Insert Block
section

/-! Insertion with arbitrary smaller matrices is a compression of a
direct sum. The summand records both bottom-row position sets. -/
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

def pattern (p : Labels k (d+1)) (b : Bool) (i : Fin k) := decide (row p b i = d)

theorem pattern_iff {p q : Labels k (d+1)} :
    pattern p = pattern q ↔ ∀ b i, row p b i = d ↔ row q b i = d := by
  simp only [pattern,funext_iff,decide_eq_decide]

theorem size_of_pattern {p q : Labels k (d+1)} (h : pattern p = pattern q) :
    lengths p.1.val d = lengths q.1.val d := by
  rw [row_count p false,row_count q false]
  exact congrArg card (filter_congr fun i _ => pattern_iff.mp h false i)

theorem transfer {p q : Labels k (r+d+1)} {y : Residual k r (d+1)}
    {a a' : Labels m (r+d)} {z : Residual m r d} {e' : Bool → Fin m → Fin k}
    (h : pattern p = pattern q) (ha' : Deletes (r+d) q a' e') (hy : Inserts p y a z) :
    Inserts q y a' z := by
  obtain ⟨e,f,ha,hz,hm,hl⟩ := hy
  obtain rfl := kept_eq ha ha' (pattern_iff.mp h)
  exact ⟨e,f,ha',hz,hm,fun b i => (pattern_iff.mp h b i).symm.trans (hl b i)⟩

abbrev Key (k : ℕ) := Fin (k+1) × (Bool → Fin k → Bool)

abbrev Col (r d : ℕ) (i : Key k) := Labels i.1.val (r+d)

abbrev Row (r d : ℕ) (i : Key k) := Residual i.1.val r d

def colRel (p : Labels k (r+d+1)) (w : Σ i : Key k, Col r d i) : Prop :=
  pattern p = w.1.2 ∧ ∃ e, Deletes (r+d) p w.2 e

def rowRel (y : Residual k r (d+1)) (w : Σ i : Key k, Row r d i) : Prop :=
  ∃ p a, pattern p = w.1.2 ∧ Inserts p y a w.2

theorem col_functional (p : Labels k (r+d+1)) (w w' : Σ i : Key k, Col r d i)
    (h : colRel p w) (h' : colRel p w') : w = w' := by
  obtain ⟨⟨m,u⟩,a⟩ := w
  obtain ⟨⟨n,v⟩,a'⟩ := w'
  obtain ⟨(hu : pattern p = u),e,he⟩ := h
  obtain ⟨(hv : pattern p = v),e',he'⟩ := h'
  subst u v
  have h₁ : m.val + lengths p.1.val (r+d) = k := delete_size he
  have h₂ : n.val + lengths p.1.val (r+d) = k := delete_size he'
  have hm : m = n := Fin.ext (by omega)
  subst n
  obtain ⟨rfl,_⟩ := deletes_unique he he'
  rfl

theorem col_injective (p q : Labels k (r+d+1)) (w : Σ i : Key k, Col r d i)
    (h : colRel p w) (h' : colRel q w) : p = q :=
  insert_unique h.2.choose_spec h'.2.choose_spec (pattern_iff.mp (h.1.trans h'.1.symm))

theorem row_functional (y : Residual k r (d+1)) (w w' : Σ i : Key k, Row r d i)
    (h : rowRel y w) (h' : rowRel y w') : w = w' := by
  obtain ⟨⟨m,u⟩,z⟩ := w
  obtain ⟨⟨n,v⟩,z'⟩ := w'
  obtain ⟨p,a,(hu : pattern p = u),hy⟩ := h
  obtain ⟨q,a',(hv : pattern q = v),hy'⟩ := h'
  have hpat := pattern_iff.mpr (same_pattern hy.choose_spec.choose_spec.2.2.2
    hy'.choose_spec.choose_spec.2.2.2)
  have huv : u = v := hu.symm.trans (hpat.trans hv)
  clear hv
  subst v
  have ha := hy.choose_spec.choose_spec.1
  have ha' := hy'.choose_spec.choose_spec.1
  have h₁ : m.val + lengths p.1.val (r+d) = k := delete_size ha
  have h₂ : n.val + lengths q.1.val (r+d) = k := delete_size ha'
  rw [size_of_pattern hpat] at h₁
  have hm : m = n := Fin.ext (by omega)
  subst n
  have he := (short_unique (transfer hpat ha' hy) hy').2
  change z = z' at he
  subst z'
  rfl

theorem row_injective (y y' : Residual k r (d+1)) (w : Σ i : Key k, Row r d i)
    (h : rowRel y w) (h' : rowRel y' w) : y = y' := by
  obtain ⟨p,a,hu,hy⟩ := h
  obtain ⟨q,a',hv,hy'⟩ := h'
  exact long_unique (transfer (hu.trans hv.symm) hy'.choose_spec.choose_spec.1 hy) hy'

theorem block_coordinates {A : Family r d} {y : Residual k r (d+1)}
    {p : Labels k (r+d+1)} (h : V_of_A k r d A y p ≠ 0) :
    ∃ (i : Key k) (a : Col r d i) (z : Row r d i), colRel p ⟨i,a⟩ ∧ rowRel y ⟨i,z⟩ := by
  obtain ⟨m,a,z,hy,_⟩ := V_of_A_witness h
  have ha := hy.choose_spec.choose_spec.1
  have hm := delete_size ha
  exact ⟨(⟨m,by omega⟩,pattern p),a,z,⟨rfl,_,ha⟩,p,a,rfl,hy⟩

theorem norm_sub (k r d : ℕ) (A B : Family r d)
    {R : ℝ} (h : ∀ m ≤ k, ‖(Matrix.toEuclideanLin (A m - B m)).toContinuousLinearMap‖ ≤ R) :
    ‖(Matrix.toEuclideanLin (V_of_A k r d A - V_of_A k r d B)).toContinuousLinearMap‖ ≤ R := by
  have hR := le_trans (norm_nonneg _) (h k le_rfl)
  refine PartialBlock.contract (I := Key k) (R := Row r d) (C := Col r d) _
    (fun i => A i.1.val - B i.1.val) colRel rowRel col_functional col_injective
    row_functional row_injective ?_ ?_ hR (fun i => h _ (Nat.le_of_lt_succ i.1.isLt))
  · intro y p i a z hp hy
    obtain ⟨q,a',hq,hy⟩ := hy
    have hi := transfer (hq.trans hp.1.symm) hp.2.choose_spec hy
    rw [Matrix.sub_apply,V_of_A_apply A hi,V_of_A_apply B hi]
    rfl
  · intro y p hp
    rw [Matrix.sub_apply] at hp
    by_cases hA : V_of_A k r d A y p = 0
    · rw [hA,zero_sub,neg_ne_zero] at hp
      exact block_coordinates hp
    exact block_coordinates hA

end FourierSchur.CutInsert

end
end

-- Cut Insert Flat
section

/-! The two merged row words of an insertion. This formulation records
all prefix shapes on the original clock and on the shortened clock. -/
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

variable {p q : Labels k (r+d+1)} {y : Residual k r (d+1)}
  {a a' : Labels m (r+d)} {z : Residual m r d}
  {e e' : Bool → Fin m → Fin k}

theorem flat_lt (z : Residual m r d) (b : Bool) (i : Fin m) (j : ℕ)
    (h : flat z b i = Sum.inr j) : j < d := by
  unfold flat at h
  cases hu : (chosenMask b z.1).val i with
  | inl a => simp [hu] at h
  | inr a =>
    have hl : row z.2 b a = j := by simpa [hu] using h
    exact hl ▸ row_lt z.2 b a

theorem of_flat (ht : 1 < t) (ha : Deletes (r+d) p a e)
    (hk : ∀ b i, flat y b (e b i) = flat z b i)
    (hl : ∀ b i, row p b i = r+d → flat y b i = Sum.inr d) :
    Inserts p y a z := by
  have h : Aligned p y := by
    apply aligned_iff.mpr
    intro b i
    refine ⟨hl b i, fun hi => ?_⟩
    by_contra hn
    obtain ⟨j,rfl⟩ := (ha.kept b i).mpr hn
    exact lt_irrefl d (flat_lt z b j d ((hk b j).symm.trans hi))
  obtain ⟨m',a',z',hy⟩ := aligned_exists ht h
  have he := hy.choose_spec.choose_spec.1
  have h₁ := delete_size ha
  have h₂ := delete_size he
  have hm : m = m' := by omega
  subst m'
  obtain ⟨rfl,_⟩ := deletes_unique ha he
  have hz : z = z' := flat_ext fun b i => (hk b i).symm.trans (flat_short ha hy b i)
  exact hz.symm ▸ hy

theorem tally_trim (ha : Deletes (r+d) p a e) (x : Bool → Fin k → Fin r ⊕ ℕ)
    (hk : ∀ b i, x b (e b i) = flat z b i)
    (hl : ∀ b i, row p b i = r+d → x b i = Sum.inr d)
    (f : ℕ) (b : Bool) (i : ℕ) (hi : i < d) :
    tally (x b) f i = output (trim f b p) b z i := by
  rw [output_tally,tally,tally]
  symm
  refine card_bij (fun j _ => e b j) ?_ (fun _ _ _ _ h => (ha.mono b).injective h) ?_
  · intro j hj
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,(trim_iff ha f b j).mp h₁,(hk b j).trans h₂⟩
  · intro j hj
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hj).2
    have he : row p b j ≠ r+d :=
      fun h => hi.ne (Sum.inr.inj (h₂.symm.trans (hl b j h)))
    obtain ⟨u,rfl⟩ := (ha.kept b j).mpr he
    exact ⟨u,mem_filter.mpr ⟨mem_univ _, (trim_iff ha f b u).mpr h₁,
      (hk b u).symm.trans h₂⟩,rfl⟩

theorem output_trim (h : Inserts p y a z) (f : ℕ) (b : Bool) (i : ℕ) (hi : i < d) :
    output f b y i = output (trim f b p) b z i := by
  obtain ⟨e,f',ha,hz,hm,hl⟩ := h
  rw [output_tally]
  exact tally_trim ha _ (flat_kept hz hm) (fun b i => (aligned_iff.mp hl b i).mp) f b i hi

theorem bottom_eq (h : V k r d t y p ≠ 0) (f : ℕ) (b : Bool) :
    output f b y d = input f b p (r+d) :=
  output_bottom (V_aligned h) f b

end FourierSchur.CutInsert

end
end

-- Cut Ratio Pair
section

/-! Matching prefix counts identify the inversion set of a two-row path.
These are the factors that cancel between the two applications of D.5. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutRatioPair
open HeckeEncoding HeckeSplit CutRatioDelete CutRatioPrefix CutRatioSmall
open PathMarginals (turn)
open ThresholdProject (chosenMask)
open AlphabetRestriction (lengths)
open CutLaw (input output)
open Finset

variable {k r c d i Δ : ℕ} {t q : ℝ}

theorem time_lt (p : Labels k c) (s : Bool) (i a : ℕ) (ha : a < lengths p.1.val i) :
    BottomFactors.time (turn s p).2.1 i a < k := by
  rw [← input_threshold p s _ _ _ ha,CutLaw.input_total _ le_rfl]
  exact ha

def invs (p : Labels k c) (s : Bool) (i d : ℕ) : Finset (ℕ × ℕ) :=
  RowCut.inversions (lengths p.1.val i) (lengths p.1.val d)
    (BottomFactors.time (turn s p).2.1 i) (BottomFactors.time (turn s p).2.1 d)

theorem inversion_iff (p : Labels k c) (s : Bool) (i d a b : ℕ)
    (ha : a < lengths p.1.val i) (hb : b < lengths p.1.val d) :
    BottomFactors.time (turn s p).2.1 d b < BottomFactors.time (turn s p).2.1 i a ↔
      ∃ f ≤ k, b < input f s p d ∧ ¬ a < input f s p i := by
  simp_rw [input_threshold p s d b _ hb,input_threshold p s i a _ ha]
  constructor
  · intro h
    exact ⟨_,(time_lt p s i a ha).le,h,lt_irrefl _⟩
  · rintro ⟨f,_,h,h'⟩
    exact h.trans_le (not_lt.mp h')

variable {p : Labels k (r+d+1)} {y : Residual k r (d+1)}

theorem lengths_match (h : Matches Δ p y) (hi : Δ ≤ i) (hl : i ≤ d) :
    lengths p.1.val (r+i) = lengths y.2.1.val i :=
  lengths_equal i (fun f hf => h f hf false i hi hl)

theorem invs_eq (h : Matches Δ p y) (s : Bool) (hi : Δ ≤ i) (hl : i ≤ d) :
    invs p s (r+i) (r+d) = invs y.2 s i d := by
  have e₁ := lengths_match h hi hl
  have e₂ := lengths_match h (hi.trans hl) le_rfl
  ext ⟨a,b⟩
  simp only [invs,RowCut.inversions,mem_filter,mem_product,mem_range,e₁,e₂]
  refine and_congr_right fun hab => ?_
  obtain ⟨ha,hb⟩ := hab
  rw [inversion_iff p s _ _ _ _ (e₁.symm ▸ ha) (e₂.symm ▸ hb),
      inversion_iff y.2 s _ _ _ _ ha hb]
  constructor
  · rintro ⟨f,hf,hb',ha'⟩
    rw [h f hf s _ (hi.trans hl) le_rfl] at hb'
    rw [h f hf s _ hi hl] at ha'
    exact ⟨_,time_bound (chosenMask s y.1) f,hb',ha'⟩
  · rintro ⟨g,hg,hb',ha'⟩
    obtain ⟨f,hf,rfl⟩ := time_surj (chosenMask s y.1) hg
    refine ⟨f,hf,?_⟩
    rw [h f hf s _ (hi.trans hl) le_rfl,h f hf s _ hi hl]
    exact ⟨hb',ha'⟩

def factors (q : ℝ) (p : Labels k c) (s : Bool) (i d : ℕ) : ℝ :=
  ∏ z ∈ invs p s i d, RowCut.crossing q (d-i+z.1-z.2-1)

theorem term_eq (t : ℝ) (p : Labels k (d+1)) (i : ℕ) :
    term t d p i = RowCut.initialPair (t⁻¹^2) (d-i) (lengths p.1.val i) (lengths p.1.val d) *
      factors (t⁻¹^2) p false i d * factors (t⁻¹^2) p true i d := rfl

theorem term_match (h : Matches Δ p y) (hi : Δ ≤ i) (hl : i < d) :
    term t (r+d) p (r+i) = term t d y.2 i := by
  have e : r+d-(r+i) = d-i := by omega
  rw [term_eq, term_eq,lengths_match h hi hl.le,
    lengths_match h (hi.trans hl.le) le_rfl,e]
  unfold factors
  rw [invs_eq h false hi hl.le,invs_eq h true hi hl.le]
  simp_rw [e]

theorem cancel_matched (ht : 1 < t) (hΔ : Δ ≤ d) (h : Matches Δ p y) {U V : ℂ}
    (he : gamma t d y.2 • U = gamma t (r+d) p • V) :
    small t Δ d y.2 • U = small t (r+Δ) (r+d) p • V :=
  CutRatioSmall.cancel ht hΔ p y.2 (fun _ hi hl => term_match h hi hl) he

end FourierSchur.CutRatioPair

end
end

-- Cut Ratio Projection
section

/-! Extracting a prescribed last row before and after a split.
Interlacing excludes columns with too few bottom steps. The prefix
minimum excludes those with too many. Orthogonality isolates the unique
remaining shortened label. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.CutRatioProjection
open HeckeEncoding HeckeFactor HeckeSplit
open CutRatioDelete CutRatioSmall CutRatioUnique CutRatioPrefix CutRatioWord
open AlphabetMask (Pair Tag low mergePair)
open AlphabetRestriction (lengths)
open CutLaw (input output)

variable {k m d r n : ℕ} {t : ℝ}

def Dominates (d : ℕ) (y u : Labels k (d+1)) : Prop :=
  ∀ b f, f ≤ k → input f b y d ≤ input f b u d

theorem lifted {y : Labels k (d+1)} {z : Labels m d} {e}
    (ht : 1 < t) (h : Deletes d y z e) (x : Pair m d) :
    encode k (d+1) t (both e x) y = (gamma t d y : ℂ) * encode m d t x z :=
  formula ht h x.1 x.2 _ _ (pad_extends (h.mono false) _) (pad_extends (h.mono true) _)

theorem gram (ht : 0 < t) (y u : Labels k d) :
    (∑ x, star (encode k d t x y) * encode k d t x u) = if y = u then 1 else 0 := by
  have e := congrArg (fun M : Matrix (Labels k d) (Labels k d) ℂ => M y u)
    (encode_iso k d ht)
  rw [Matrix.mul_apply,Matrix.one_apply] at e
  exact e

theorem column_projection {y : Labels k (d+1)} {z : Labels m d} {e}
    (ht : 1 < t) (h : Deletes d y z e) (u : Labels k (d+1)) (hu : Dominates d y u) :
    (∑ x, star (encode m d t x z) * encode k (d+1) t (both e x) u) =
      if y = u then (gamma t d y : ℂ) else 0 := by
  by_cases hz : ∀ x, encode k (d+1) t (both e x) u = 0
  · have hne : y ≠ u := by
      rintro rfl
      have hn := gram (zero_lt_one.trans ht) z z
      have hzero (x : Pair m d) : encode m d t x z = 0 := by
        have e := hz x
        rw [lifted ht h] at e
        exact (mul_eq_zero.mp e).resolve_left (Complex.ofReal_ne_zero.mpr (gamma_pos ht y).ne')
      simp [hzero] at hn
    simp [hz,hne]
  push Not at hz
  obtain ⟨x,hx⟩ := hz
  have he (b f) (hf : f ≤ k) : input f b y d = input f b u d :=
    le_antisymm (hu b f hf) (minimum (zero_lt_one.trans ht) h hx b f)
  have hr := flags he
  have hm : m + lengths u.1.val d = k := by
    have hlen := he false k le_rfl
    rw [CutLaw.input_total _ le_rfl,CutLaw.input_total _ le_rfl] at hlen
    rw [← hlen]
    exact delete_size h
  obtain ⟨v,f,hv⟩ := deletes_exists ht u hm
  have hef := kept_eq h hv hr
  subst f
  simp_rw [lifted ht hv, mul_left_comm (star _) (gamma t d u : ℂ), ← Finset.mul_sum,
    gram (zero_lt_one.trans ht)]
  by_cases hzu : y = u
  · subst u
    have eq := (deletes_unique h hv).1
    rw [if_pos eq,if_pos rfl,mul_one]
  · have hne : z ≠ v := by
      rintro rfl
      exact hzu (insert_unique h hv hr)
    rw [if_neg hne,if_neg hzu,mul_zero]

theorem pull (ht : 0 < t) (z : Residual m r d) (a : Labels m (r+d)) :
    (∑ x, star (encode z.1.1.val d t x z.2) *
      encode m (r+d) t (mergePair (low r d) ⟨z.1,x⟩) a) = U (low r d) m t z a := by
  have he : (encode z.1.1.val d t)ᴴ *
      (encode z.1.1.val d t * slice (low r d) z.1 t) = slice (low r d) z.1 t := by
    rw [← Matrix.mul_assoc,encode_iso _ _ ht,Matrix.one_mul]
  have h := congrArg (fun M : Matrix (Labels z.1.1.val d) (Labels m (r+d)) ℂ => M z.2 a) he
  rw [Matrix.mul_apply] at h
  simp_rw [Matrix.conjTranspose_apply,slice_eq (low r d) z.1 ht] at h
  exact h

variable {p : Labels k (r+d+1)} {y : Residual k r (d+1)}
  {a : Labels m (r+d)} {z : Residual m r d}

theorem extract_first (ht : 1 < t)
    {e : Bool → Fin m → Fin k} {f : Bool → Fin z.1.1.val → Fin y.1.1.val}
    (hp : Deletes (r+d) p a e) (hy : Deletes d y.2 z.2 f)
    (hm : ∀ b i, (ThresholdProject.chosenMask b y.1).val (e b i) =
      Sum.map id (f b) ((ThresholdProject.chosenMask b z.1).val i)) (hal : Aligned p y) :
    (∑ x, star (encode z.1.1.val d t x z.2) *
      encode k (r+d+1) t (mergePair (low r (d+1)) ⟨y.1,both f x⟩) p) =
      (gamma t (r+d) p : ℂ) * U (low r d) m t z a := by
  rw [← pull (zero_lt_one.trans ht),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  let X := mergePair (low r (d+1)) ⟨y.1,both f x⟩
  let Y := mergePair (low r d) ⟨z.1,x⟩
  have he := formula ht hp Y.1 Y.2 X.1 X.2 (commute hp hy hm hal x false)
    (commute hp hy hm hal x true)
  exact (congrArg (star (encode z.1.1.val d t x z.2) * ·) he).trans (mul_left_comm _ _ _)

theorem extract_after (ht : 1 < t) {f : Bool → Fin z.1.1.val → Fin y.1.1.val}
    (hy : Deletes d y.2 z.2 f)
    (hs : ∀ u : Labels y.1.1.val (d+1), U (low r (d+1)) k t ⟨y.1,u⟩ p ≠ 0 →
      Dominates d y.2 u) :
    (∑ x, star (encode z.1.1.val d t x z.2) *
      encode k (r+d+1) t (mergePair (low r (d+1)) ⟨y.1,both f x⟩) p) =
      (gamma t d y.2 : ℂ) * U (low r (d+1)) k t y p := by
  have hsx (x : Pair z.1.1.val d) :
      encode k (r+d+1) t (mergePair (low r (d+1)) ⟨y.1,both f x⟩) p =
        ∑ u : Labels y.1.1.val (d+1), encode y.1.1.val (d+1) t (both f x) u *
          U (low r (d+1)) k t ⟨y.1,u⟩ p := by
    exact (slice_eq (low r (d+1)) y.1 (zero_lt_one.trans ht) (both f x) p).symm.trans
      Matrix.mul_apply
  simp_rw [hsx,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc,← Finset.sum_mul]
  rw [Finset.sum_eq_single y.2]
  · rw [column_projection ht hy y.2 (fun _ _ _ => le_rfl),if_pos rfl]
  · intro u _ hne
    by_cases he : U (low r (d+1)) k t ⟨y.1,u⟩ p = 0
    · exact mul_eq_zero_of_right _ he
    · rw [column_projection ht hy u (hs u he),if_neg (Ne.symm hne),zero_mul]
  · simp

theorem ratio (ht : 1 < t) (h : Inserts p y a z)
    (hs : ∀ u : Labels y.1.1.val (d+1), U (low r (d+1)) k t ⟨y.1,u⟩ p ≠ 0 →
      Dominates d y.2 u) :
    gamma t d y.2 • U (low r (d+1)) k t y p =
      gamma t (r+d) p • U (low r d) m t z a := by
  obtain ⟨e,f,hp,hy,hm,hal⟩ := h
  rw [Complex.real_smul,Complex.real_smul]
  exact (extract_after ht hy hs).symm.trans (extract_first ht hp hy hm hal)

end FourierSchur.CutRatioProjection

end
end

-- Cut Width
section

/-! # The overwidth term in Lemma 5.6 and the length test in Lemma 5.5

We work with the split U itself, restricted to inputs of width at most w,
on the direct sum of all lengths up to M. The cutoff uses integer ceiling
division, and the exponent is rounded up to a whole power of q. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutWidth
open Matrix Tableaux HeckeFactor CutWidthProjection
open AlphabetMask (Cut)
open CutWidthLaw (over)
open AlphabetRestriction (lengths)
variable {r d u w M Δ k : ℕ} {t : ℝ}

/-- The threshold in (5.7). -/
def cutoff (M u w : ℕ) := min w (Encoding.up (2*M) u)

/-- The overwidth component of the actual split, with coherent length register. -/
def component (C : Cut r d u) (M w : ℕ) (t : ℝ) :
    RowCut.Words (Inputs M u w) →L[ℂ] RowCut.Words (Outputs M r d) :=
  (direct C M w (cutoff M u w) t).toEuclideanLin.toContinuousLinearMap

theorem split_gram (C : Cut r d u) (hC : ∀ i j, C.l i < C.r j)
    (ht : 1 < t) (k w v : ℕ) :
    (bad C k w v t)ᴴ * bad C k w v t =
      Matrix.diagonal (fun p : Input k u w => (mass (t⁻¹^2) r d v p.val : ℂ)) :=
  bad_gram C k w v t (CutLaw.total C hC ht (over v) k)

theorem width_squared (C : Cut r d u) (hC : ∀ i j, C.l i < C.r j)
    (ht : 1 < t) (hu : 0 < u) (hd : 4*d ≤ u) (M w : ℕ) :
    ‖component C M w t‖ ^ 2 ≤ (M:ℝ) * (t⁻¹^2)^((u+3)/4) :=
  direct_bound C M w ht (CutLaw.cardinal C) hu hd
    (fun j => split_gram C hC ht j w (cutoff M u w))

theorem width_root (C : Cut r d u) (hC : ∀ i j, C.l i < C.r j)
    (ht : 1 < t) (hu : 0 < u) (hd : 4*d ≤ u) (M w : ℕ) :
    ‖component C M w t‖ ≤ Real.sqrt (M:ℝ) * (t⁻¹)^((u+3)/4) := by
  have ht' := zero_lt_one.trans ht
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    pow_right_comm _ _ 2]
  exact width_squared C hC ht hu hd M w

/-- A split on the original alphabet, with r = u - 2Δ and d = 2Δ. -/
def boundary (u Δ : ℕ) (hd : 8*Δ ≤ u) : Cut (u-2*Δ) (2*Δ) u where
  l := fun i => ⟨i.val,by omega⟩
  r := fun j => ⟨u-2*Δ+j.val,by omega⟩
  hl := fun _ _ h => Fin.ext (congrArg (@Fin.val u) h)
  hr := fun _ _ h => Nat.add_lt_add_left h _
  sep := Or.inl (by intro i j; change i.val < u-2*Δ+j.val; omega)
  covers := by
    intro x
    by_cases h : x.val < u-2*Δ
    · exact Or.inl ⟨⟨x.val,h⟩,rfl⟩
    · exact Or.inr ⟨⟨x.val-(u-2*Δ), by omega⟩,Fin.ext (by simp; omega)⟩

theorem boundary_lt (hd : 8*Δ ≤ u) (i : Fin (u-2*Δ)) (j : Fin (2*Δ)) :
    (boundary u Δ hd).l i < (boundary u Δ hd).r j := by
  change i.val < u-2*Δ+j.val
  omega

/-- The second term of (5.7) with the stronger decay t^(-2Δ). -/
theorem residual_width (ht : 1 < t) (hΔ : 1 ≤ Δ) (hd : 8*Δ ≤ u) (M w : ℕ) :
    ‖component (boundary u Δ hd) M w t‖ ≤ Real.sqrt (M:ℝ) * (t⁻¹)^(2*Δ) := by
  apply (width_root _ (boundary_lt hd) ht (by omega) (by omega) M w).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (inv_pos.mpr (zero_lt_one.trans ht)).le (inv_lt_one_of_one_lt₀ ht).le (by omega))
    (Real.sqrt_nonneg _)

/-- The polynomial-times-geometric form of the width term in (5.7). -/
theorem width_term (ht : 1 < t) (hΔ : 1 ≤ Δ) (hd : 8*Δ ≤ u) (hM : 1 ≤ M) (w : ℕ) :
    ‖component (boundary u Δ hd) M w t‖ ≤
      (M:ℝ) * (t⁻¹)^Δ / Real.sqrt (1-t⁻¹^2) := by
  have ht' := zero_lt_one.trans ht
  have hi := inv_lt_one_of_one_lt₀ ht
  have hq : 0 < 1-t⁻¹^2 :=
    sub_pos.mpr (pow_lt_one₀ (inv_pos.mpr ht').le hi (by decide))
  have h₁ : Real.sqrt (1-t⁻¹^2) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one,by nlinarith [sq_nonneg t⁻¹]⟩
  have h₂ : Real.sqrt (M:ℝ) ≤ (M:ℝ) := by
    rw [Real.sqrt_le_iff]
    have : (1:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
    exact ⟨by positivity,by nlinarith⟩
  have h₃ : (t⁻¹)^(2*Δ) ≤ (t⁻¹)^Δ :=
    pow_le_pow_of_le_one (inv_pos.mpr ht').le hi.le (by omega)
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hq)).mpr
  exact (mul_le_of_le_one_right (norm_nonneg _) h₁).trans
    ((residual_width ht hΔ hd M w).trans (mul_le_mul h₂ h₃ (by positivity) (by positivity)))

end FourierSchur.CutWidth

end
end

-- Cut Law Checks
section

/-! # All row matches and the individual operator-norm tail estimates -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open Matrix
open HeckeEncoding (Labels)
open HeckeFactor (U)
open HeckeSplit (Residual)
open AlphabetMask (low)
open RowCut (Words filters)
variable {k r d Δ : ℕ} {t : ℝ}

abbrev Check (k d : ℕ) := Fin (k+1) × Bool × Fin (d+1)

def count (k d : ℕ) := Fintype.card (Check k d)

theorem count_eq (k d : ℕ) : count k d = (k+1)*(2*(d+1)) := by
  simp [count,Check]

def test (k d j : ℕ) : Check k d :=
  if h : j < Fintype.card (Check k d) then (Fintype.equivFin (Check k d)).symm ⟨j,h⟩ else (0,false,0)

theorem test_surj (x : Check k d) : ∃ j < count k d, test k d j = x := by
  let z := Fintype.equivFin (Check k d) x
  refine ⟨z.val,z.isLt,?_⟩
  rw [test,dif_pos z.isLt]
  exact Equiv.symm_apply_apply _ _

def left (k r d f : ℕ) (b : Bool) (i : ℕ)
    (p : Labels k (r+d+1)) : Fin (k+1) :=
  ⟨input f b p (r+i),Nat.lt_succ_of_le (input_le _ _ _ _)⟩

def right (k r d f : ℕ) (b : Bool) (i : ℕ)
    (y : Residual k r (d+1)) : Fin (k+1) :=
  ⟨output f b y i,Nat.lt_succ_of_le (output_le _ _ _ _)⟩

def first (k r d Δ j : ℕ) :=
  let x := test k d j
  left k r d x.1.val x.2.1 (max Δ x.2.2.val)

def second (k r d Δ j : ℕ) :=
  let x := test k d j
  right k r d x.1.val x.2.1 (max Δ x.2.2.val)

theorem matches_all (p : Labels k (r+d+1)) (y : Residual k r (d+1))
    (h : ∀ j < count k d, first k r d Δ j p = second k r d Δ j y) :
    ∀ f, f ≤ k → ∀ b i, Δ ≤ i → i ≤ d → input f b p (r+i) = output f b y i := by
  intro f hf b i hi hid
  obtain ⟨j,hj,he⟩ := test_surj
    ((⟨f,Nat.lt_succ_of_le hf⟩,b,⟨i,Nat.lt_succ_of_le hid⟩) : Check k d)
  have hh := congrArg Fin.val (h j hj)
  simp only [first,second,he,max_eq_right hi,left,right] at hh
  exact hh

def tail (t : ℝ) (r Δ : ℕ) : ℝ := (r:ℝ) * ((t⁻¹^2)^Δ/(1-t⁻¹^2))

theorem q_lt (ht : 1 < t) : t⁻¹^2 < 1 :=
  pow_lt_one₀ (inv_pos.mpr (zero_lt_one.trans ht)).le (inv_lt_one_of_one_lt₀ ht) (by decide)

theorem tail_nonneg (ht : 1 < t) (r Δ : ℕ) : 0 ≤ tail t r Δ :=
  mul_nonneg (Nat.cast_nonneg _) (div_nonneg (pow_nonneg (sq_nonneg _) _)
    (sub_nonneg.mpr (q_lt ht).le))

theorem tail_input (ht : 1 < t) {i m c : ℕ} (hi : Δ ≤ i) (hid : i < d)
    (p : Labels m c) (f : ℕ) (b : Bool) (hc : c = r + d) :
    expect (t⁻¹^2) d (RowCut.mismatch (input f b p (r+i)) i) r (input f b p) ≤ tail t r Δ := by
  have hq := pow_pos (inv_pos.mpr (zero_lt_one.trans ht)) 2
  have he := mismatch_expect hq (q_lt ht) hid r _ (input_mono f b p)
    (fun j hj => input_zero f b p j (by omega)) (input f b p (r+i))
  rw [Nat.add_comm i r,RowCut.mismatch,if_pos rfl,zero_add] at he
  exact he.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (pow_le_pow_of_le_one hq.le (q_lt ht).le (by omega : Δ ≤ i+1))
    (sub_nonneg.mpr (q_lt ht).le)) (Nat.cast_nonneg _))

theorem u_bound (ht : 1 < t) (k r f : ℕ) (b : Bool) {i : ℕ} (hi : Δ ≤ i) (hid : i ≤ d) :
    Bound (U (low r (d+1)) k t) (left k r d f b i) (right k r d f b i) (tail t r Δ) := by
  intro p
  refine ⟨fun g => expect (t⁻¹^2) (d+1) (fun l => g (l i)) r (input f b p),?_,?_⟩
  · intro g u
    have he := prefixLaw _ (low_order r (d+1)) ht (fun l => g (l i)) k f b
    unfold right
    rw [he,diagonal_apply]
  · exact tail_input ht hi (Nat.lt_succ_of_le hid) p f b rfl

abbrev Split (k r d : ℕ) := Matrix (Residual k r d) (Labels k (r+d)) ℂ

theorem all_steps {A : Split k r (d+1)} (ht : 1 < t) (hd : Δ ≤ d)
    (h : ∀ f b i, Δ ≤ i → i ≤ d →
      Bound A (left k r d f b i) (right k r d f b i) (tail t r Δ)) (j : ℕ) :
    ‖filters (first k r d Δ) (second k r d Δ) j (act A) -
      filters (first k r d Δ) (second k r d Δ) (j+1) (act A)‖^2 ≤ tail t r Δ := by
  apply filter_step _ _ _ _ (tail_nonneg ht r Δ)
  let x := test k d j
  exact h x.1.val x.2.1 (max Δ x.2.2.val) (le_max_left _ _)
    (max_le hd (Nat.le_of_lt_succ x.2.2.isLt))

theorem u_steps (ht : 1 < t) (hd : Δ ≤ d) (k r j : ℕ) :
    ‖filters (first k r d Δ) (second k r d Δ) j (act (U (low r (d+1)) k t)) -
      filters (first k r d Δ) (second k r d Δ) (j+1) (act (U (low r (d+1)) k t))‖^2 ≤ tail t r Δ :=
  all_steps ht hd (fun f b _ => u_bound ht k r f b) j

end FourierSchur.CutLaw

end
end

-- Cut Law Direct
section

/-! # Width restrictions and coherent sums over all input lengths -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open Matrix
open RowCut (Words)
open CutWidthProjection (Input Inputs Outputs)
open HeckeEncoding (Labels)
open HeckeSplit (Residual)

theorem restriction_bound {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W]
    [DecidableEq X] [DecidableEq W] (A : Matrix Y X ℂ) (f : W → X)
    (hf : Function.Injective f) : ‖act (A.submatrix id f)‖ ≤ ‖act A‖ := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
  intro ψ hψ
  let φ : Words X := WithLp.toLp 2 (Function.extend f ψ.ofLp 0)
  have hz (x : X) (hx : x ∉ Set.range f) : φ x = 0 := Function.extend_apply' _ _ _ hx
  have he (w : W) : φ (f w) = ψ w := hf.extend_apply _ _ _
  have hn : ‖ψ‖ = ‖φ‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    apply Fintype.sum_of_injective f hf
    · intro x hx
      simp [hz x hx]
    · intro x
      rw [he]
  have hv : act (A.submatrix id f) ψ = act A φ := by
    ext y
    rw [act_apply,act_apply]
    apply Fintype.sum_of_injective f hf
    · intro x hx
      simp [hz x hx]
    · intro x
      rw [he]
      rfl
  rw [hv]
  exact (act A).le_opNorm φ |>.trans_eq (by rw [← hn,hψ,mul_one])

section Blocks

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → Type}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (X i)]

def part (ψ : Words (Σ i, X i)) (i : ι) : Words (X i) :=
  WithLp.toLp 2 fun x => ψ ⟨i,x⟩

omit [DecidableEq ι] [∀ i, DecidableEq (X i)] in
theorem norm_parts (ψ : Words (Σ i, X i)) : ‖ψ‖^2 = ∑ i, ‖part ψ i‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2,Fintype.sum_sigma]
  rfl

theorem part_image (A : ∀ i, Matrix (Y i) (X i) ℂ)
    (ψ : Words (Σ i, X i)) (i : ι) :
    part (act (Matrix.blockDiagonal' A) ψ) i = act (A i) (part ψ i) := by
  ext y
  change act (Matrix.blockDiagonal' A) ψ ⟨i,y⟩ = _
  rw [act_apply,act_apply,Fintype.sum_sigma,Finset.sum_eq_single i]
  · simp [part]
  · intro j _ hj
    simp [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hj)]
  · simp

theorem blocks_bound (A : ∀ i, Matrix (Y i) (X i) ℂ) {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ i, ‖act (A i)‖ ≤ R) :
    ‖act (Matrix.blockDiagonal' A)‖ ≤ R := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hR
  intro ψ hψ
  rw [← sq_le_sq₀ (norm_nonneg _) hR,norm_parts]
  refine le_trans (b := ∑ i, (R * ‖part ψ i‖)^2) ?_ ?_
  · apply Finset.sum_le_sum
    intro i _
    rw [part_image]
    exact pow_le_pow_left₀ (norm_nonneg _) ((act (A i)).le_of_opNorm_le (h i) _) _
  · simp only [mul_pow,← Finset.mul_sum,← norm_parts,hψ,one_pow,mul_one,le_refl]

end Blocks

variable {r d M : ℕ}

def boundedInput (M w : ℕ) (A : ∀ m, Matrix (Residual m r d) (Labels m (r+d)) ℂ) :
    Matrix (Outputs M r d) (Inputs M (r+d) w) ℂ :=
  Matrix.blockDiagonal' fun k : Fin (M+1) =>
    (A k.val).submatrix id (fun p : Input k.val (r+d) w => p.val)

theorem boundedInput_bound (w : ℕ)
    (A B : ∀ m, Matrix (Residual m r d) (Labels m (r+d)) ℂ) {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ m ≤ M, ‖act (A m) - act (B m)‖ ≤ R) :
    ‖act (boundedInput M w A) - act (boundedInput M w B)‖ ≤ R := by
  have he : boundedInput M w A - boundedInput M w B =
      boundedInput M w (fun m => A m - B m) := by
    ext ⟨i,y⟩ ⟨j,p⟩
    by_cases hij : i = j
    · subst j
      simp [boundedInput]
    · simp [boundedInput,Matrix.blockDiagonal'_apply_ne _ _ _ hij]
  rw [← act_sub,he]
  refine blocks_bound _ hR (fun k => ?_)
  refine (restriction_bound _ _ Subtype.val_injective).trans ?_
  rw [act_sub]
  exact h k.val (Nat.le_of_lt_succ k.isLt)

end FourierSchur.CutLaw

end
end

-- Cut Law Identity
section

/-! # The exact single-filter norm identity in the proof of Lemma 5.6 -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.CutLaw
open Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {k : ℕ} {e : ℝ}

def testProj (a : X → Fin (k+1)) (j : Fin (k+1)) : Matrix X X ℂ :=
  diagonal fun p => if a p = j then 1 else 0

omit [Fintype X] in
theorem testProj_star (a : X → Fin (k+1)) (j : Fin (k+1)) :
    (testProj a j)ᴴ = testProj a j := by
  rw [testProj,diagonal_conjTranspose]
  congr 1
  funext p
  simp [apply_ite star]

theorem testProj_idem (a : X → Fin (k+1)) (j : Fin (k+1)) :
    testProj a j * testProj a j = testProj a j := by
  rw [testProj,diagonal_mul_diagonal]
  congr 1
  funext p
  split <;> simp

theorem pinching (A : Matrix Y X ℂ) (a : X → Fin (k+1)) (b : Y → Fin (k+1)) :
    A - ∑ j, testProj b j * A * testProj a j = dropped A a b := by
  ext y p
  rw [Matrix.sub_apply,Matrix.sum_apply,Finset.sum_eq_single_of_mem (a p) (Finset.mem_univ _)]
  · by_cases h : b y = a p <;> simp [dropped,testProj,mul_diagonal,diagonal_mul,h]
  · intro j _ hj
    simp [testProj,mul_diagonal,hj.symm]

omit [Fintype X] in
theorem complement (a : X → Fin (k+1)) (j : Fin (k+1)) :
    1 - testProj a j = diagonal (fun p => if a p = j then 0 else 1) := by
  ext p q
  by_cases hp : p = q
  · subst q
    by_cases h : a p = j <;> simp [testProj,h]
  · simp [testProj,hp,one_apply]

theorem dropped_gram (A : Matrix Y X ℂ) (a : X → Fin (k+1)) (b : Y → Fin (k+1))
    (h : Bound A a b e) :
    (dropped A a b)ᴴ * dropped A a b =
      ∑ j, testProj a j * (Aᴴ * (1 - testProj b j) * A) * testProj a j := by
  ext p u
  let g (i : ℕ) : ℝ := if i = (a p).val ∨ i = (a u).val then 0 else 1
  trans (Aᴴ * diagonal (fun y => (g (b y).val:ℂ)) * A) p u
  · rw [mul_apply,mul_apply]
    apply Finset.sum_congr rfl
    intro y _
    rw [mul_diagonal,conjTranspose_apply,conjTranspose_apply]
    by_cases h₁ : b y = a p <;> by_cases h₂ : b y = a u <;>
      simp [dropped,g,Fin.val_inj,h₁,h₂]
  rw [Matrix.sum_apply,Finset.sum_eq_single_of_mem (a p) (Finset.mem_univ _)]
  · rw [complement,testProj,mul_diagonal,diagonal_mul,if_pos rfl,one_mul]
    by_cases he : a u = a p
    · have hg : (fun y => (g (b y).val:ℂ)) =
          (fun y => if b y = a p then (0:ℂ) else 1) := by
        funext y
        simp [g,he,Fin.val_inj,apply_ite Complex.ofReal]
      rw [if_pos he,mul_one,hg]
    · obtain ⟨F,hF,_⟩ := h p
      rw [hF,if_neg (show p ≠ u from fun h' => he (congrArg a h'.symm)),if_neg he,mul_zero]
  · intro j _ hj
    rw [testProj,mul_diagonal,diagonal_mul,if_neg hj.symm,zero_mul,zero_mul]

theorem single_filter_identity (A : Matrix Y X ℂ)
    (a : X → Fin (k+1)) (b : Y → Fin (k+1)) (he : 0 ≤ e) (h : Bound A a b e) :
    ‖A - ∑ j, testProj b j * A * testProj a j‖^2 =
      ‖∑ j, testProj a j * (Aᴴ * (1-testProj b j) * A) * testProj a j‖ ∧
    ‖A - ∑ j, testProj b j * A * testProj a j‖^2 ≤ e := by
  rw [pinching,← dropped_gram A a b h,Matrix.l2_opNorm_conjTranspose_mul_self,← sq]
  exact ⟨rfl,dropped_bound A a b he h⟩

end FourierSchur.CutLaw

end
end

-- Cut Width Joint Law
section

/-! # Residual law of the joint summand in Lemma 5.6 -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutWidthJointLaw
open Tableaux HeckeTensor HeckeCharacter HeckeEncoding Matrix
open CutWidthJoint CutWidthParts
open AlphabetMask (Cut)
open AlphabetRestriction (lengths lengths_mono lengths_zero Z_principal includeWord)
open HighestWeight (shapeWeight)
open ThresholdTrace (Index label measure)
open ResidualLaw (weights Supported)
open CutWidthLaw (over)
open CutWidthOrder (drop)
open HeckePrefix (traceSuffix)
open ResidualTrace (select select_idem)
variable {k n c d r v : ℕ} {t : ℝ}
variable {a : Shape k} {b : Shape n} {s : Shape (k+n)}

theorem supported (c : ℕ) (ht : 0 < t) (P : SYT a) (Q : SYT b) (s : Shape (k+n)) :
    Supported t (shapeWeight s c) (weights (t⁻¹^2) c) (weighted c t P Q s) := by
  obtain ⟨A,hA⟩ := joint_lift c ht P Q s
  refine ⟨A,?_,?_⟩
  · rw [hA]
    rfl
  rw [hA,joint,← Matrix.mul_assoc,(select_idem _ _ _).eq]

def outcomes (k r d : ℕ) : Finset (Fin d → ℕ) :=
  Finset.univ.image (label (k:=k) (r:=r) (d:=d))

def loss (C : Cut r d c) (t : ℝ) (g : RowCut.Shape → ℝ)
    (P : SYT a) (Q : SYT b) (s : Shape (k+n)) : ℂ :=
  (Z s (principal t c) : ℂ)⁻¹ *
    ∑ u ∈ outcomes (k+n) r d, (g (RowCut.pad u):ℂ) * measure C t u (weighted c t P Q s)

/-- The entire residual distribution is fixed by the original diagram. -/
theorem joint_law (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j) (ht : 1 < t)
    (ha : height a ≤ c) (hb : height b ≤ c) (hs : height s ≤ c)
    (hsum : shapeWeight s c = shapeWeight a c + shapeWeight b c)
    (g : RowCut.Shape → ℝ) (P : SYT a) (Q : SYT b) :
    loss C t g P Q s = (CutLaw.expect (t⁻¹^2) d g r (lengths s) : ℂ) := by
  have hp : 0 < t := zero_lt_one.trans ht
  have hq : 0 < t⁻¹ ^ 2 := by positivity
  have hq' : t⁻¹ ^ 2 < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ ht) (by decide)
  have he : RowCut.pad (shapeWeight s c) = lengths s :=
    RowCut.pad_trunc (n:=c) (m:=lengths s) (fun i hi => lengths_zero s i (hs.trans hi))
  have hz : (Z s (principal t c) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Z_pos s hs _ (principal_pos hp c)).ne'
  have hy : ∀ i : Index (k+n) r d, label i ∈ outcomes (k+n) r d :=
    fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [loss,CutLaw.trace_law C hC hp hq hq' s hs _ (supported c hp P Q s) g _ hy,
    weighted_trace hp ha hb hs hsum, he, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]

/-- Overwidth loss cannot exceed the failure probability of observing a
low first block, and that probability has the geometric hook bound. -/
theorem comparison (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j)
    (hr : r ≤ c) (hlarge : 3*c ≤ 4*r) (hpos : 0 < c) (ht : 1 < t)
    (ha : height a ≤ c) (hb : height b ≤ c) (hs : height s ≤ c)
    (hsum : shapeWeight s c = shapeWeight a c + shapeWeight b c)
    {M : ℕ} (hm : k+n ≤ M) (hv : width s ≤ v ∨ 2*M ≤ c*v)
    (he : ∀ i, lengths a i = lengths s i - v) (P : SYT a) (Q : SYT b) :
    let X := (Z s (principal t c) : ℂ)⁻¹ • traceSuffix k n (weighted c t P Q s)
    let F := 1 - ((X.submatrix (includeWord (Fin.castLE hr)) (includeWord (Fin.castLE hr))).trace).re
    (loss C t (over v) P Q s).re ≤ F ∧ F ≤ (M:ℝ) * (t⁻¹^2)^((c+3)/4) := by
  have hc := CutLaw.cardinal C
  subst c
  have hh := excess_short hpos hs hm hv he
  have har : height a ≤ r := by omega
  have hp : 0 < t := zero_lt_one.trans ht
  have hq : 0 < t⁻¹ ^ 2 := by positivity
  have hq' : t⁻¹ ^ 2 < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ ht) (by decide)
  have hdrop : lengths a = drop v (lengths s) := funext he
  refine ⟨?_, exception hr hlarge hpos ht ha hb hs hsum hm hv he P Q⟩
  rw [joint_law C hC ht ha hb hs hsum, Complex.ofReal_re, low_probability hr hp ha hb hs hsum,
    Complex.ofReal_re, Z_principal a har ht, Z_principal a ha ht, hdrop]
  apply CutWidthLaw.hook_comparison hq hq' (lengths_mono s)
  · exact fun i hi => lengths_zero s i (hs.trans hi)
  intro i hi
  have hz := lengths_zero a i (har.trans hi)
  rw [he] at hz
  omega

end FourierSchur.CutWidthJointLaw

end
end

-- Cut Width Support
section

/-! # Width support conditional on an entirely low first block

After removal of that block, every high letter comes from the capped
block. Single-sided residual projections therefore annihilate the
overwidth component, even with arbitrary coherences in the joint state. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutWidthSupport
open Tableaux HeckeTensor HeckeCharacter HeckeEncoding HeckeFactor Matrix CutWidthJoint
open CutWidthProjection (width_first)
open HighestWeight (shapeWeight)
open ResidualTrace (select)
open AlphabetMask (Cut Mask Tag)
open AlphabetRestriction (lengths includeWord)
open HeckeSplit (Residual)
open CutLaw (support_general input_total output_total)
open ThresholdPullback (appendWords)
variable {k n d c m r v : ℕ} {t : ℝ} {s : Shape n}

theorem width_support (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j)
    (ht : 1 < t) (p : Labels n c) (z : Residual n r d) (h : U C n t z p ≠ 0) :
    width z.2.1.val ≤ width p.1.val := by
  have hw := (support_general C hC ht n false p z h 0).2
  rw [input_total n le_rfl, output_total n le_rfl] at hw
  simpa only [width_first] using hw

theorem encoded_entry (p : Labels n c) (x y : Word n c) :
    encode n c t (x,y) p =
    ((Real.sqrt (Z p.1.val (principal t c)) : ℂ)⁻¹ *
      Hecke.weight (fun i => (principal t c i:ℂ)) y) * lift n c t (unit p.2.1 p.2.2) x y := by
  simp only [encode, W, Matrix.of_apply, Hecke.vec, Hecke.weighted, Matrix.smul_apply,
    half, D, Matrix.mul_diagonal, smul_eq_mul]
  change _ * (lift n c t (unit p.2.1 p.2.2) x y * _) = _
  ring

theorem select_null (p : Labels m d) (a : Fin d → ℕ)
    (ha : shapeWeight p.1.val d ≠ a) (x y : Word m d) :
    ∑ u, lift m d t (select m a) x u * encode m d t (u,y) p = 0 := by
  have h : select m a * unit p.2.1 p.2.2 = 0 := by
    funext b
    rw [ResidualTrace.select_mul]
    by_cases h : b = p.1.val
    · subst b
      rw [if_neg ha]
      rfl
    · simp [unit_other _ _ h]
  have hm : lift m d t (select m a) * lift m d t (unit p.2.1 p.2.2) = 0 := by
    rw [← map_mul,h,map_zero]
  simp only [encoded_entry]
  simp_rw [mul_left_comm (lift m d t (select m a) x _)]
  rw [← Finset.mul_sum, ← Matrix.mul_apply,hm,Matrix.zero_apply,mul_zero]

theorem slice_null (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j)
    (ht : 1 < t) (p : Labels n c) (z : Tag n r) (a : Fin d → ℕ)
    (ha : ∃ i : Fin d, width p.1.val < a i) (x y : Word z.1.val d) :
    ∑ u, lift z.1.val d t (select z.1.val a) x u *
      encode n c t (AlphabetMask.mergePair C ⟨z,u,y⟩) p = 0 := by
  simp_rw [← slice_eq C z (zero_lt_one.trans ht), Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro q _
  by_cases h : slice C z t q p = 0
  · simp [h]
  have h' : U C n t ⟨z,q⟩ p ≠ 0 := h
  have hw : width q.1.val ≤ width p.1.val := width_support C hC ht p ⟨z,q⟩ h'
  have he : shapeWeight q.1.val d ≠ a := by
    rintro rfl
    obtain ⟨i,hi⟩ := ha
    rw [width_first] at hw
    exact (hi.trans_le ((AlphabetRestriction.lengths_mono q.1.val
      (Nat.zero_le i.val)).trans hw)).false
  simp_rw [← mul_assoc, ← Finset.sum_mul, select_null q a he x y, zero_mul]

theorem fill_null (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j)
    (ht : 1 < t) (hs : height s ≤ c) (Q : SYT s) (f : Mask n r m) (a : Fin d → ℕ)
    (ha : ∃ i : Fin d, width s < a i) (x : Word m d) (y : Word n c) :
    ∑ u, lift m d t (select m a) x u *
      lift n c t (unit Q Q) (Hecke.fill C.l C.r f.val u) y = 0 := by
  have hp : 0 < t := zero_lt_one.trans ht
  obtain ⟨⟨⟨j,hj⟩,g,y⟩,rfl⟩ := AlphabetMask.merge_surjective C y
  change Mask n r j at g
  change Word j d at y
  by_cases he : j = m
  · subst j
    let z : Tag n r := ⟨⟨m,hj⟩,f,g⟩
    let p : Labels n c := ⟨⟨s,hs⟩,Q,Q⟩
    let w := Hecke.fill C.l C.r g.val y
    let e : ℂ := (Real.sqrt (Z s (principal t c)) : ℂ)⁻¹ *
      Hecke.weight (fun i => (principal t c i:ℂ)) w
    have he : e ≠ 0 := by
      apply mul_ne_zero
      · exact inv_ne_zero (Complex.ofReal_ne_zero.mpr
          (Real.sqrt_pos.mpr (Z_pos s hs _ (principal_pos hp c))).ne')
      · exact Finset.prod_ne_zero_iff.mpr (fun i _ => Complex.ofReal_ne_zero.mpr
          (principal_pos hp c (w i)).ne')
    apply mul_left_cancel₀ he
    rw [mul_zero,Finset.mul_sum]
    refine Eq.trans ?_ (slice_null C hC ht p z a ha x y)
    apply Finset.sum_congr rfl
    intro u _
    change e * (_ * lift n c t (unit Q Q) (Hecke.fill C.l C.r f.val u) w) =
      _ * encode n c t (Hecke.fill C.l C.r f.val u,w) p
    rw [encoded_entry,mul_left_comm]
  · apply Finset.sum_eq_zero
    intro u _
    have h := Hecke.split_different_lengths (t:ℂ) C.sep g.property f.property
      (by simpa using he)
      (HeckeSpan.span_of_lift (realization n c) hp (unit Q Q)) (Pi.single y 1) u
    rw [HeckeSplit.inject_single C g, Matrix.mulVec_single_one] at h
    exact mul_eq_zero_of_right _ h

theorem parallel_right_entry (X : Mat n c) (Y : Mat (k+n) c) (x : Word k c)
    (z : Word n c) (w : Word (k+n) c) :
    (parallel (1 : Mat k c) X * Y) (Fin.append x z) w =
      ∑ i : Word n c, X z i * Y (Fin.append x i) w := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp (appendWords k n c), Fintype.sum_prod_type]
  simp [appendWords, parallel_entry, Matrix.one_apply, ite_mul]

variable {b : Shape k}

theorem suffix_action (c : ℕ) (ht : 0 < t) (P : SYT b) (Q : SYT s) (l : Shape (k+n)) :
    parallel (1 : Mat k c) (lift n c t (unit Q Q)) * joint c t P Q l = joint c t P Q l := by
  obtain ⟨B,hB,_⟩ := parallel_mem ht c (1 : Blocks k) (unit Q Q)
  rw [map_one] at hB
  have hc := (central t B (shapeWeight l c)).eq
  rw [← hB, joint, ← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, hB, pair, parallel_mul,
    unit_product, one_mul]

/-- With all symbols of the first block already removed, no wide residual
shape is possible. The identity holds separately for every mask, on the
left of the projection; taking the adjoint gives the other side. -/
theorem no_overflow (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j)
    (ht : 1 < t) (hs : height s ≤ c) (P : SYT b) (Q : SYT s) (l : Shape (k+n))
    (hv : width s ≤ v) (f : Mask n r m) (a : Fin d → ℕ)
    (ha : ∃ i : Fin d, v < a i) (x : Word m d) (y : Word (k+n) c) (z : Word k r) :
    ∑ u, lift m d t (select m a) x u * joint c t P Q l
      (Fin.append (includeWord C.l z) (Hecke.fill C.l C.r f.val u)) y = 0 := by
  obtain ⟨i,hi⟩ := ha
  conv_lhs => rw [← suffix_action c (zero_lt_one.trans ht) P Q l]
  simp_rw [parallel_right_entry, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro w _
  simp_rw [← mul_assoc, ← Finset.sum_mul, fill_null C hC ht hs Q f a ⟨i,hv.trans_lt hi⟩ x w, zero_mul]

theorem weighted_no_overflow (C : Cut r d c) (hC : ∀ i j, C.l i < C.r j)
    (ht : 1 < t) (hs : height s ≤ c) (P : SYT b) (Q : SYT s) (l : Shape (k+n))
    (hv : width s ≤ v) (f : Mask n r m) (a : Fin d → ℕ)
    (ha : ∃ i : Fin d, v < a i) (x : Word m d) (y : Word (k+n) c) (z : Word k r) :
    ∑ u, lift m d t (select m a) x u * CutWidthParts.weighted c t P Q l
      (Fin.append (includeWord C.l z) (Hecke.fill C.l C.r f.val u)) y = 0 := by
  obtain ⟨A,hA⟩ := CutWidthParts.joint_lift c (zero_lt_one.trans ht) P Q l
  have h : CutWidthParts.weighted c t P Q l = joint c t P Q l * D (k+n) (HeckePrefix.powers t) := by
    rw [CutWidthParts.weighted, ← hA, (D_commute (zero_lt_one.trans ht) _ _).eq]
  simp only [h, D, Matrix.mul_diagonal, ← mul_assoc, ← Finset.sum_mul]
  rw [no_overflow C hC ht hs P Q l hv f a ha x y z, zero_mul]

end FourierSchur.CutWidthSupport

end
end

-- Init Estimate
section

/-! # Lemma 5.3. Uniform initialization error in operator norm -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.InitEstimate
open Tableaux HeckePermutation Matrix InitFlag InitOverlap

variable {k d : ℕ}

theorem lower (a : Shape k) (hd : 0 < d) (hk : k ≤ d) :
    1 - 2*(k:ℝ)^2/(d:ℝ) ≤ factor d a :=
  InitDimension.sqrt_bound a hd hk ⟨HighestWeight.highest a ((height_le_size a).trans hk)⟩

theorem conjugate {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    {A B : Matrix Y X ℂ} {δ : ℝ} (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1)
    (hd : 0 ≤ δ) {Z : Type} [Fintype Z] [DecidableEq Z]
    (U : Matrix Z X ℂ) (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (c : Z → ℝ) (hc : ∀ i, 1 - δ ≤ c i)
    (h : Aᴴ * B = Uᴴ * Matrix.diagonal (fun i => (c i : ℂ)) * U) :
    ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤ 2*δ := by
  have h1 : (A * Uᴴ)ᴴ * (A * Uᴴ) = 1 := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ A,ha,Matrix.one_mul,hv]
  have h2 : (B * Uᴴ)ᴴ * (B * Uᴴ) = 1 := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc Bᴴ B,hb,Matrix.one_mul,hv]
  have h3 : (A * Uᴴ)ᴴ * (B * Uᴴ) = Matrix.diagonal (fun i => (c i : ℂ)) := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ B,h, Matrix.mul_assoc _ U Uᴴ,
      hv,Matrix.mul_one,← Matrix.mul_assoc,hv,Matrix.one_mul]
  have he := InitNorm.right_isometry (A * Uᴴ - B * Uᴴ) U hu
  rw [Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,hu,Matrix.mul_one,Matrix.mul_one] at he
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans (InitNorm.estimate h1 h2 h3 hd hc)

theorem initialization_sq (hd : 0 < d) (hk : k ≤ d) :
    ‖(J k d - clean (V k d)).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
      4*(k:ℝ)^2/d := by
  rw [show 4*(k:ℝ)^2/d = 2*(2*(k:ℝ)^2/d) by ring]
  exact conjugate (J_iso k hd) (clean_iso hk) (by positivity) (F k)
    (F_iso k).1 (F_iso k).2 (fun l => factor d l.1) (fun l => lower l.1 hd hk)
    (equation_D_4 hk)

theorem initialization (hd : 0 < d) (hk : k ≤ d) :
    ‖(J k d - clean (V k d)).toEuclideanLin.toContinuousLinearMap‖ ≤
      2*(k:ℝ)/Real.sqrt d := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),
    div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  exact (initialization_sq hd hk).trans_eq (by ring)

end FourierSchur.InitEstimate

end
end

-- Init Step
section

/-! # Algorithm 5.3. One coherent halving including failure and inverse deformation -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Classical
namespace FourierSchur.InitStep
open Matrix HeckePermutation InitHalving InitDecay
open HeckeEncoding (Labels principal)
open AlphabetMask (Pair)

variable {k r j c b : ℕ} {t L : ℝ}

def success (hr : r ≤ j) (hj : j ≤ c) (t : ℝ) :
    Matrix (Pair k j) (Labels k r) ℂ :=
  (changeOfBasis k j t)ᴴ * (keep (k:=k) hj * A (k:=k) hr hj t)

def failure (hr : r ≤ j) (hj : j ≤ c) (t : ℝ) :
    Matrix (Pair k c) (Labels k r) ℂ :=
  A (k:=k) hr hj t - (keep (k:=k) hj)ᴴ * (keep (k:=k) hj * A (k:=k) hr hj t)

def step (hr : r ≤ j) (hj : j ≤ c) (t : ℝ) :
    Matrix (Pair k j ⊕ Pair k c) (Labels k r) ℂ :=
  fromRows (success (k:=k) hr hj t) (failure (k:=k) hr hj t)

def ideal (hr : r ≤ j) (c : ℕ) :
    Matrix (Pair k j ⊕ Pair k c) (Labels k r) ℂ :=
  fromRows (block (k:=k) hr 1) 0

theorem backward_block (k : ℕ) (hr : r ≤ j) (ht : 0 < t) :
    (changeOfBasis k j t)ᴴ * block (k:=k) hr t = block (k:=k) hr 1 := by
  ext i p
  exact congrArg (fun D => D i (jump hr p)) (backward k j ht)

theorem success_eq (k : ℕ) (hr : r ≤ j) (hj : j ≤ c) (ht : 0 < t) :
    success (k:=k) hr hj t = block (k:=k) hr 1 * diagonal (scale (k:=k) r hj t) := by
  rw [success,restrict_A k hr hj ht,forward_block,← Matrix.mul_assoc,backward_block k hr ht]

theorem split_gram {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (M : Matrix X Z ℂ) (K : Matrix Y X ℂ) (h : K * Kᴴ = 1) :
    (M - Kᴴ * (K * M))ᴴ * (M - Kᴴ * (K * M)) =
      Mᴴ * M - (K*M)ᴴ * (K*M) := by
  have hq : K * (M - Kᴴ * (K * M)) = 0 := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc K Kᴴ,h,Matrix.one_mul,sub_self]
  rw [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc _ K,hq,Matrix.mul_zero,
    sub_zero,Matrix.mul_sub, Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem success_gram (k : ℕ) (hr : r ≤ j) (hj : j ≤ c) (ht : 0 < t) :
    (success (k:=k) hr hj t)ᴴ * success (k:=k) hr hj t =
      (keep (k:=k) hj * A (k:=k) hr hj t)ᴴ * (keep (k:=k) hj * A (k:=k) hr hj t) := by
  rw [success_eq k hr hj ht,restrict_A k hr hj ht,forward_block]
  simp only [Matrix.conjTranspose_mul,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (block (k:=k) hr 1)ᴴ, Matrix.mul_assoc _ (block (k:=k) hr t)ᴴ,
    block_iso k hr one_pos, block_iso k hr ht]

theorem step_iso (k : ℕ) (hr : r ≤ j) (hj : j ≤ c) (ht : 0 < t) :
    (step (k:=k) hr hj t)ᴴ * step (k:=k) hr hj t = 1 := by
  rw [step,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows,
    success_gram k hr hj ht, failure,split_gram _ _ (keep_iso k hj),A_iso k hr hj ht]
  abel

theorem ideal_iso (k c : ℕ) (hr : r ≤ j) :
    (ideal (k:=k) hr c)ᴴ * ideal (k:=k) hr c = 1 := by
  rw [ideal,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows,
    block_iso k hr one_pos,Matrix.mul_zero,add_zero]

theorem step_overlap (k : ℕ) (hr : r ≤ j) (hj : j ≤ c) (ht : 0 < t) :
    (ideal (k:=k) hr c)ᴴ * step (k:=k) hr hj t = diagonal (scale (k:=k) r hj t) := by
  rw [ideal,step,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows,
    Matrix.conjTranspose_zero,Matrix.zero_mul,add_zero,success_eq k hr hj ht,
    ← Matrix.mul_assoc,block_iso k hr one_pos,Matrix.one_mul]

theorem halving (k : ℕ) (hb : 1 ≤ b) (hj : 0 < j) (hr : r + Encoding.up r b ≤ j)
    (hl : 0 < L) :
    ‖(step (k:=k) (show r ≤ j by omega) (show j ≤ 2*j by omega) (parameter b j L) -
      ideal (k:=k) (show r ≤ j by omega) (2*j)).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
      2 * (k * Real.exp (-2*Real.pi*L^2)) := by
  have ht := zero_lt_one.trans (greater hb hj hl)
  have h : r ≤ j := by omega
  have hc : j ≤ 2*j := by omega
  have hs : (step (k:=k) h hc (parameter b j L))ᴴ * ideal (k:=k) h (2*j) =
      diagonal (scale (k:=k) r hc (parameter b j L)) := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,scale_real]
      using congrArg Matrix.conjTranspose (step_overlap k h hc ht)
  exact InitNorm.estimate (step_iso k h hc ht) (ideal_iso k (2*j) h)
    (c:=fun p => AlphabetRestriction.coefficient p.1.val (principal (parameter b j L) (2*j))
      (Fin.castLE hc)) hs (by positivity)
    (lower hb hj hr hl)

end FourierSchur.InitStep

end
end

-- Query Segments Ham
section

/-! # Realizing a sampled rectangle field by signed word Hamiltonians -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QuerySegmentsParents
open Finset TransportBlocks TransportBracket TransportAdjoint QueryFlow WordCasimir
open QuerySegmentsWire

variable {S ι : Type} [DecidableEq S] [Fintype S] [Fintype ι] {k d : ℕ}
  (A B : ι → Finset S) (e : Fin k ≃ S) (o : S → Bool)

theorem part_action (ha : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, o x = o y)
    (hb : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, o x = o y) (a : Parent A B) (u v : Fin d) :
    global e (parts (blocks A B e) (tone A B o) a u v) = MixedConnection.block o a.val u v := by
  have he : parts (blocks A B e) (tone A B o) a u v =
      ∑ i ∈ blocks A B e a, TransportWords.letters (o ∘ e) i u v := by
    rw [parts,unit]
    have hm (i) (hi : i ∈ blocks A B e a) : o (e i) = tone A B o a := by
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      simpa using tone_eq A B o ha hb a j hj
    have h' (i) (hi : i ∈ blocks A B e a) :
        TransportWords.letters (o ∘ e) i u v =
          if tone A B o a then -Collective.site i v u else Collective.site i u v := by
      rw [TransportWords.letters,Function.comp_apply,hm i hi]
    rw [Finset.sum_congr rfl h']
    cases hc : tone A B o a <;> simp [Collective.units]
    symm; exact Finset.sum_neg_distrib (fun i : Fin k => Collective.site i v u)
  rw [he,map_sum,blocks,sum_map,MixedConnection.block]
  simp only [global_oriented,Equiv.toEmbedding_apply,Equiv.apply_symm_apply]

def mark {α : Type} [DecidableEq α] (i j : α) : ℂ := if i=j then 1 else 0

theorem mark_signed {α : Type} [DecidableEq α] (i : α) : Signed (mark i) := by
  intro j
  by_cases h : i = j <;> simp [mark,h]

theorem mark_mask {R α : Type} [Fintype α] [DecidableEq α] [Ring R] [Algebra ℂ R]
    (E : α → Fin d → Fin d → R) (z : α) (i j : Fin d) :
    Collective.mask E univ (mark z) i j = E z j i := by
  simp [Collective.mask,mark,ite_smul]

def shade (I J : Finset (Fin d)) (t : ℝ) (u : Fin d) : ℂ :=
  if u ∈ I then QuerySegmentsWire.phase J t u else 0

theorem shade_small (I J : Finset (Fin d)) (t : ℝ) : Small (shade I J t) := by
  intro i
  unfold shade phase
  split_ifs <;> simp [Infinity.norm_cis]

def generator (D : ℝ) (I J : ι → Finset (Fin d)) (t : ℝ) (i : ι) :=
  ham (parts (blocks A B e) (tone A B o)) (D:ℂ)⁻¹
    (mark (left A B i)) (mark (right A B i)) (shade (I i) (J i) t) (star (shade (I i) (J i) t))

def level (D : ℝ) (I J : ι → Finset (Fin d)) (t : ℝ) :=
  ∑ i, generator A B e o D I J t i

theorem extend_sum {R : Type*} [AddCommMonoid R] (I : Finset (Fin d)) (f : Fin d → Fin d → R)
    (hh : ∀ u v, u ∉ I ∨ v ∉ I → f u v = 0) :
    ∑ u ∈ I, ∑ v ∈ I, f u v = ∑ u, ∑ v, f u v := by
  calc
    _ = ∑ u ∈ I, ∑ v, f u v :=
      Finset.sum_congr rfl fun u _ =>
        Finset.sum_subset (subset_univ _) fun v _ hv => hh u v (.inr hv)
    _ = _ := Finset.sum_subset (subset_univ _) fun u _ hu =>
      Finset.sum_eq_zero fun v _ => hh u v (.inl hu)

theorem generator_action (ha : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, o x = o y)
    (hb : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, o x = o y)
    (D : ℝ) (I J : ι → Finset (Fin d)) (t : ℝ) (i : ι) :
    global e (generator A B e o D I J t i) =
      (D:ℂ)⁻¹ • weighted o (A i) (B i) (I i) (J i) t := by
  rw [generator,ham,map_smul]
  congr 1
  simp only [Collective.coupled,mark_mask,map_sum,map_smul,global_mul,
    part_action A B e o ha hb,Pi.star_apply,left,right]
  rw [Finset.sum_comm]
  rw [weighted]
  symm
  calc
    _ = ∑ u ∈ I i, ∑ v ∈ I i,
        (shade (I i) (J i) t u * star (shade (I i) (J i) t v)) •
        (MixedConnection.block o (A i) u v * MixedConnection.block o (B i) v u) := by
          exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv =>
            by rw [shade,shade,if_pos hu,if_pos hv]
    _ = _ := extend_sum _ _ (fun u v h => by rcases h with h|h <;> simp [shade,h])

theorem level_action (ha : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, o x = o y)
    (hb : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, o x = o y)
    {D : ℝ} (hD : 0 < D) (I J : ι → Finset (Fin d)) (h t : ℝ) :
    (∑ i, Connection.residue h (weighted o (A i) (B i) (I i) (J i) t)) =
    (-D*h) • (Complex.I • global e (level A B e o D I J t)) := by
  rw [level,map_sum,Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [generator_action A B e o ha hb,Connection.residue,← Complex.coe_smul h,
    ← Complex.coe_smul (-D*h),smul_smul,smul_smul,smul_smul]
  congr 1
  push_cast
  have hd : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  field_simp

omit [Fintype S] in
theorem level_fixed (hT : Separate (blocks A B e))
    (hd : ∀ i, Disjoint (A i) (B i)) (ha : ∀ i, (A i).Nonempty)
    (D : ℝ) (I J : ι → Finset (Fin d)) (t : ℝ) :
    let H := level A B e o D I J t
    Adj H H ∧ TransportRectangles.Group (parts (blocks A B e) (tone A B o))
      (D:ℂ)⁻¹ (pair A B) (fun i => (I i : Set (Fin d))) H := by
  let p := fun i => mark (left A B i)
  let q := fun i => mark (right A B i)
  let a := fun i => shade (I i) (J i) t
  have hp : ∀ i, Signed (p i) := fun _ => mark_signed _
  have hq : ∀ i, Signed (q i) := fun _ => mark_signed _
  have hn : ∀ i s, p i s * q i s = 0 := by
    intro i s
    have hne := different A B hd ha i
    by_cases h : left A B i = s
    · subst s; simp [q,mark,hne.symm]
    · simp [p,mark,h]
  have hh : ∀ i, Small (a i) := fun i => shade_small _ _ _
  have hm := TransportLevel.bisections hT (tone A B o) (pair A B) (fun i => (I i : Set (Fin d)))
    (δ := (D:ℂ)⁻¹) (by simp) p q a hp hq hh hn
    (fun i s hs => by
      simp [pair] at hs
      simp [p,q,mark,Ne.symm hs.1,Ne.symm hs.2])
    (fun i j hj => by simp [a,shade,(show j ∉ I i from hj)])
  refine ⟨hm.1,fun i => generator A B e o D I J t i,?_,rfl⟩
  intro i
  refine ⟨p i,q i,a i,star (a i),1,hp i,hq i,hn i,hh i,?_,by simp,?_,?_,by rw [one_smul]; rfl⟩
  · intro j; simpa using hh i j
  · intro s hs
    simp [pair] at hs
    simp [p,q,mark,Ne.symm hs.1,Ne.symm hs.2]
  · intro j hj
    simp [a,shade,(show j ∉ I i from hj)]

end FourierSchur.QuerySegmentsParents

end
end

-- Shear End Unitary
section

/-! # The ideal occupation unitary on the degree cutoff

The target defined by the transformed wave determines a unique linear
isometry on the finite occupation space. The reverse gate estimate thus
applies to every target vector and its inverse image.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.ShearEndUnitary

open Finset Matrix FiniteShears ShearGatesReference ShearGatesNumbers
open ShearEndAction ShearEndCircuit
open scoped Classical

variable {n l : ℕ}

abbrev Occupation (n l : ℕ) := EuclideanSpace ℂ ↥(cutoff n l)

def coefs (n l : ℕ) : Occupation n l →ₗ[ℂ] Coeff n where
  toFun x u := if h : u ∈ cutoff n l then x ⟨u,h⟩ else 0
  map_add' x y := by funext u; split <;> simp_all
  map_smul' c x := by funext u; split <;> simp_all

theorem coefs_on (x : Occupation n l) (u : ↥(cutoff n l)) :
    coefs n l x u = x u := by simp [coefs,u.property]

def collect (l : ℕ) : Coeff n →ₗ[ℂ] Occupation n l where
  toFun x := WithLp.toLp 2 (fun u => x u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem collect_norm (l : ℕ) (x : Coeff n) :
    ‖collect l x‖^2 = ∑ i ∈ cutoff n l, ‖x i‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_coe_sort _ (fun i => ‖x i‖^2)

theorem collect_left (x : Occupation n l) : collect l (coefs n l x) = x := by
  apply PiLp.ext
  exact fun u => coefs_on x u

theorem coefs_norm (x : Occupation n l) :
    ∑ i ∈ cutoff n l, ‖coefs n l x i‖^2 = ‖x‖^2 := by
  rw [← collect_norm,collect_left]

def evaluate (s : Finset (Levels n)) (z : Z n) : Coeff n →ₗ[ℂ] ℂ where
  toFun x := ShearGradient.wave s x z
  map_add' x y := by simp [ShearGradient.wave,add_mul,sum_add_distrib]
  map_smul' c x := by simp [ShearGradient.wave,mul_assoc,mul_sum]

theorem transfer_add {U : Mat n} (hU : U ∈ unitaryGroup (Fin n) ℂ) (x y : Coeff n) :
    collect l (transfer l U (x+y)) = collect l (transfer l U x) + collect l (transfer l U y) := by
  rw [← map_add]
  have he : input (cutoff n l) (transfer l U (x+y)) =
      input (cutoff n l) (transfer l U x + transfer l U y) := by
    rw [formula hU]
    funext z
    rw [input,show ShearGradient.wave (cutoff n l) (transfer l U x + transfer l U y)
          (ShearTranslation.join z) = input (cutoff n l) (transfer l U x) z +
            input (cutoff n l) (transfer l U y) z from map_add
              (evaluate (cutoff n l) (ShearTranslation.join z)) _ _,
      formula hU,formula hU]
    exact map_add (evaluate (cutoff n l) (ShearTranslation.join
      (rows Uᵀ z.1, -(rows (U.map star) z.2)))) x y
  apply PiLp.ext
  exact fun i => ShearEndAction.unique he _ i.property

theorem transfer_smul {U : Mat n} (hU : U ∈ unitaryGroup (Fin n) ℂ) (c : ℂ) (x : Coeff n) :
    collect l (transfer l U (c • x)) = c • collect l (transfer l U x) := by
  rw [← map_smul]
  have he : input (cutoff n l) (transfer l U (c • x)) =
      input (cutoff n l) (c • transfer l U x) := by
    rw [formula hU]
    funext z
    rw [input,show ShearGradient.wave (cutoff n l) (c • transfer l U x)
          (ShearTranslation.join z) = c • input (cutoff n l) (transfer l U x) z from map_smul
              (evaluate (cutoff n l) (ShearTranslation.join z)) c _, formula hU]
    exact map_smul (evaluate (cutoff n l) (ShearTranslation.join
      (rows Uᵀ z.1, -(rows (U.map star) z.2)))) c x
  apply PiLp.ext
  exact fun i => ShearEndAction.unique he _ i.property

def isometry {U : Mat n} (hU : U ∈ unitaryGroup (Fin n) ℂ) (l : ℕ) :
    Occupation n l →ₗᵢ[ℂ] Occupation n l where
  toFun x := collect l (transfer l U (coefs n l x))
  map_add' x y := by rw [map_add,transfer_add hU]
  map_smul' c x := by rw [map_smul,transfer_smul hU]; rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖collect l (transfer l U (coefs n l x))‖^2 = _
    rw [collect_norm,norm_transfer,coefs_norm]

def action {U : Mat n} (hU : U ∈ unitaryGroup (Fin n) ℂ) (l : ℕ) :
    Occupation n l ≃ₗᵢ[ℂ] Occupation n l :=
  LinearIsometryEquiv.ofSurjective (isometry hU l)
    (LinearMap.injective_iff_surjective.mp (isometry hU l).injective)

theorem restrict_action {U : Mat n} (hU : U ∈ unitaryGroup (Fin n) ℂ) (x : Coeff n) :
    action hU l (collect l x) = collect l (transfer l U x) := by
  change collect l (transfer l U (coefs n l (collect l x))) = _
  have he : input (cutoff n l) (transfer l U (coefs n l (collect l x))) =
      input (cutoff n l) (transfer l U x) := by
    rw [formula hU, formula hU]
    funext z
    apply sum_congr rfl
    intro i hi
    have h : coefs n l (collect l x) i = x i := coefs_on _ ⟨i,hi⟩
    exact congrArg (· * _) h
  apply PiLp.ext
  exact fun i => ShearEndAction.unique he _ i.property

def extended (l : ℕ) (U : Mat n) : Occupation n l ≃ₗᵢ[ℂ] Occupation n l :=
  if hu : U ∈ unitaryGroup (Fin n) ℂ then action hu l else LinearIsometryEquiv.refl ℂ _

theorem apply_extended (U : Mat n) (x : Coeff n) :
    extended l U (collect l x) = collect l (transfer l U x) := by
  by_cases hu : U ∈ unitaryGroup (Fin n) ℂ
  · rw [extended,dif_pos hu,restrict_action]
  · rw [extended,dif_neg hu,transfer,dif_neg hu]
    rfl

end FourierSchur.ShearEndUnitary

end
end

-- Query Pulse Signed
section

/-! # Lemma 6.1. Pulse programs over signed bit vectors

Reversal negates the already quantized angle. The precision estimate
for an approximate pulse can be limited to these digital inputs.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.QueryPulse
open Duhamel Pulse ElementaryFixed

variable {q k d L : ℕ} {A : ℝ}

abbrev RegisterWord (q k : ℕ) := List (Fin q × W k)

def encode (b : Bool) (k : ℕ) (w : Pulse.Word (Fin q)) : RegisterWord q k :=
  let u := w.map fun a => (a.1,quant k a.2)
  if b then u.reverse.map fun a => (a.1,(0 : W k) - a.2) else u

def decode (w : RegisterWord q k) : Pulse.Word (Fin q) :=
  w.map fun a => (a.1,val a.2)

theorem val_flip {x : W k} (h : |-val x| ≤ 1) : val ((0 : W k) - x) = -val x := by
  have h₀ : val (0 : W k) = 0 := by simp [val]
  rw [val_sub,h₀,zero_sub]
  rw [h₀,zero_sub]
  exact h.trans (by linarith [one_le_pow₀ (n := k) (by norm_num : (1:ℝ) ≤ 2)])

theorem decode_encode (b : Bool) (k : ℕ) (w : Pulse.Word (Fin q))
    (ha : ∀ a ∈ orient b (quantize k w), |a.2| ≤ 1) :
    decode (encode b k w) = orient b (quantize k w) := by
  cases b
  · simp [encode,decode,orient,quantize,QueryPrecision.time,Function.comp_def]
  · simp only [encode,decode,orient,if_true,reverseWord,quantize,List.map_map,Function.comp_def,
      ← List.map_reverse] at ha ⊢
    apply List.map_congr_left
    intro a h
    exact Prod.ext rfl (val_flip (ha _ (List.mem_map_of_mem h)))

variable {E U K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup K] [NormedSpace ℂ K]
  {Y : Fin q → End E}
  (e : E →ₗᵢ[ℂ] U) (j : U →ₗᵢ[ℂ] K) (call : Fin q → W k → K → K)

def runRegisters (w : RegisterWord q k) (x : K) : K :=
  w.foldl (fun u a => call a.1 a.2 u) x

theorem signed_error (F : Flow Y) {ε : ℝ}
    (hc : ∀ i t, |val t| ≤ 1 → ∀ x y, ‖call i t x - call i t y‖ ≤ ‖x-y‖)
    (hε : ∀ i t, |val t| ≤ 1 → ∀ v, ‖call i t (j (e v)) - j (e (F.P i (val t) v))‖ ≤ ε * ‖v‖)
    (w : RegisterWord q k) (hw : ∀ a ∈ decode w, |a.2| ≤ 1) (x : K) (v : E) :
    ‖runRegisters call w x - j (e (evolve F (decode w) 1 v))‖ ≤
      ‖x - j (e v)‖ + w.length * (ε * ‖v‖) := by
  induction w generalizing x v with
  | nil => simp [decode,runRegisters,evolve]
  | cons a w ih =>
    obtain ⟨i,t⟩ := a
    have ht : |val t| ≤ 1 := hw _ List.mem_cons_self
    have hs : ∀ b ∈ decode w, |b.2| ≤ 1 := fun b h => hw b (List.mem_cons_of_mem _ h)

    have he := ih hs (call i t x) (F.P i (val t) v)
    rw [F.norm] at he
    have hh := (norm_sub_le_norm_sub_add_norm_sub _ (call i t (j (e v))) _).trans
      (add_le_add (hc i t ht x (j (e v))) (hε i t ht v))
    change ‖runRegisters call w (call i t x) - j (e (evolve F ((i,val t)::decode w) 1 v))‖ ≤ _
    rw [evolve,Module.End.mul_apply,mul_one,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (he.trans (add_le_add hh le_rfl)).trans_eq (by ring)

theorem signed_length (w : RegisterWord q k) : (decode w).length = w.length :=
  List.length_map _

theorem signed_pattern (w : RegisterWord q k) : (decode w).map Prod.fst = w.map Prod.fst := by
  simp [decode,Function.comp_def]

end FourierSchur.QueryPulse

end
end
