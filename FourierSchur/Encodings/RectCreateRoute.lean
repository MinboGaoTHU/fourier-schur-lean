import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.SchurTransform.TrimmingCircuit
import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.Foundations.Encodings
import FourierSchur.Foundations.RegisterBlocks
import FourierSchur.RowOperations.RowsRealize
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.Interactions.AlphabetTransport
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.CircuitPrimitives.TwistFlatChart
import FourierSchur.HarmonicAnalysis.HaarDesign
import FourierSchur.SchurTransform.MultisetShuffles
import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.QueryCircuits.QueryScanSort
import FourierSchur.SchurTransform.LabelConversion
import FourierSchur.Encodings.RectCorner
import FourierSchur.Interactions.CommutatorIdentity
import FourierSchur.Uniformity.ReversibleEvaluation
import FourierSchur.CircuitPrimitives.ShearGatesDigits
import FourierSchur.QueryCircuits.QueryCapacityPackBase
import FourierSchur.Hecke.InitialState
import Mathlib.Data.List.Forall2
import FourierSchur.Interactions.QueryCapacity

-- Rect Create Route
section

/-! # Fixed-wire access and branch selection on a Fourier packet -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace FourierSchur.RectCreate
open BitCircuit RoutingCircuit RectWire
variable {X A : Type} [Encoding A] {N m b : ℕ} {x : X → A}

def per (N : ℕ) := 100*(Nat.clog 2 (N+1)+1)

theorem assemble {p : X → Packet N} (h0 : From x (fun t => (p t).data 0) b)
    (h : ∀ j : Fin N, ∀ z : Fin 4,
      From x (fun t => (p t).data (finProdFinEquiv (j,z)).succ) b) :
    From x p ((N*4+1)*b) := by
  have hw : From x (fun t => (p t).data) ((N*4+1)*b) := by
    apply From.tab
    intro i
    cases i using Fin.cases with
    | zero => exact h0
    | succ i =>
      obtain ⟨⟨j,z⟩,rfl⟩ := finProdFinEquiv.surjective i
      exact h j z
  exact hw.map (LabelConversion.pack_cost_zero _ _)

theorem unpack {p : X → Packet N} (h : From x p 0) :
    From x (fun t => (p t).data) 0 :=
  h.map (LabelConversion.unpack_cost_zero _ _)

theorem raise (h : m ≤ N+1) :
    HasCost (Fin.castLE h) (width (Fin (N+1))*2) := by
  apply ofCode
  intro i
  by_cases hi : i.val < width (Fin m)
  · have e : (fun c : Fin m => code (Fin.castLE h c) i) = fun c => code c ⟨i.val,hi⟩ := by
      funext c
      rw [LabelRankBits.code_fin,LabelRankBits.code_fin]
      rfl
    rw [e]
    exact (HasCost.rewire (fun _ => ⟨i.val,hi⟩) (fun _ => rfl)).mono (by decide)
  have e : (fun c : Fin m => code (Fin.castLE h c) i) = fun _ => false := by
    funext c
    rw [LabelRankBits.code_fin]
    have hb : m ≤ 2^i.val :=
      (Nat.le_pow_clog (by decide) m).trans (Nat.pow_le_pow_right (by decide) (not_lt.mp hi))
    exact Nat.testBit_lt_two_pow (c.isLt.trans_le hb)
  rw [e]
  exact HasCost.const _ _

theorem branch {l a b c : X → Fin (N+1)} {u : ℕ} (j : Fin N)
    (hl : From x l 0) (ha : From x a 0) (hb : From x b u)
    (hu : u ≤ 2*Nat.clog 2 (N+1)+2)
    (h₁ : ∀ t, j.val < (l t).val → c t = a t)
    (h₂ : ∀ t, (l t).val ≤ j.val → c t = b t) :
    From x c (per N) := by
  have hf := (hl.pair (LabelRankBits.const x j.castSucc)).map
    (show HasCost _ _ from fin_compare (N+1))
  have hs := (hf.pair (ha.pair hb)).map (RoutingCircuit.select _)
  have e : c = fun t => if decide (j.castSucc < l t) then a t else b t := by
    funext t
    simp only [decide_eq_true_eq]
    split
    · exact h₁ t (by assumption)
    · exact h₂ t (le_of_not_gt (by assumption))
  rw [e]
  refine hs.weaken ?_
  change 0 + 2 + (4*Nat.clog 2 (N+1)+5) + (0+u) + Nat.clog 2 (N+1)*3 ≤ _
  unfold per
  omega

end FourierSchur.RectCreate

end
end

-- Rect Replace Base
section

/-! # Lemma 5.2. Physical endpoints of the final tableau replacement
The first word and the middle sorted word are arbitrary and are preserved.
Only the second tableau and the completion controls are changed. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RectReplace
open RectRegisters RectWire Model NandCompiler BitCircuit
open Tableaux (Word SYT)
variable {N d v : ℕ}

abbrev Key (N d v : ℕ) := Σ i : Item N d v, Word i.l.val d × Word i.l.val d × SYT i.r

def source (hd : 2 ≤ d) (x : Key N d v) :=
  ket (join x.1.tag (join (SchurFront.variableWord hd x.1.l x.2.1)
    (fj x.1.l x.2.2.1 x.2.2.2 x.1.L.C)))

def target (hd : 2 ≤ d) (x : Key N d v) :=
  ket (join (SchurFront.variableWord hd x.1.l x.2.1)
    (fj x.1.l x.2.2.1 x.2.2.2 x.1.Q))

def withC (x : Key N d v) : Packet N := pkt ⟨x.1.l,x.1.r,x.2.2.2,x.1.L.C⟩
def withQ (x : Key N d v) : Packet N := pkt ⟨x.1.l,x.1.r,x.2.2.2,x.1.Q⟩

def fromData (hd : 2 ≤ d) (x : Key N d v) :=
  ((copy x.1,x.1.metaData), (x.1.l,SchurFront.zeroWord hd x.1.l x.2.1),
    x.1.l,pad x.1.l x.2.2.1,withC x)

def toData (hd : 2 ≤ d) (x : Key N d v) :=
  ((x.1.l,SchurFront.zeroWord hd x.1.l x.2.1),x.1.l,pad x.1.l x.2.2.1,withQ x)

theorem pair_code {A B : Type} [Encoding A] [Encoding B] (x : A) (y : B) :
    code (x,y) = join (code x) (code y) := by
  change Fin.append (code x) (code y) = _
  apply bits_ext
  · intro i
    change Fin.append (code x) (code y) (Fin.castAdd (width B) i) = _
    rw [Fin.append_left,join_left]
  · intro i
    change Fin.append (code x) (code y) (Fin.natAdd (width A) i) = _
    rw [Fin.append_right,join_right]

theorem source_eq (hd : 2 ≤ d) (x : Key N d v) :
    ket (code (fromData hd x)) = source hd x := by
  simp only [fromData,pair_code,withC,pkt_code,copy_code]
  rfl

theorem target_eq (hd : 2 ≤ d) (x : Key N d v) :
    ket (code (toData hd x)) = target hd x := by
  simp only [toData,pair_code,withQ,pkt_code]
  rfl

end FourierSchur.RectReplace

end
end

-- Rect Wire Order
section

/-! # D.3. Canonical ordered lists determined by the membership mask of Q -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped Classical
namespace FourierSchur.RectWire
open RectRegisters RectSpec Tableaux

variable {N k n d v : ℕ}

theorem cells_strict {r : Shape k} (T : SYT r) (hd : height r ≤ d) (hv : width r ≤ v)
    (f : Fin n → Fin k) (hf : StrictMono f) (hm : Monotone (cols T hv ∘ f)) :
    StrictMono (fun j => toLex (cols T hv (f j),rows T hd (f j))) := by
  intro i j hij
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases (hm hij.le).eq_or_lt with he|hl
  · refine Or.inr ⟨he,?_⟩
    by_contra! h
    have hc : T.val.symm (f j) ≤ T.val.symm (f i) := ⟨h,he.ge⟩
    have hu := T.property.monotone hc
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hu
    exact (hf hij).not_ge hu
  · exact Or.inl hl

def frontCell (i : Item N d v) (j : Fin i.l.val) := (i.ms j,i.a j)
def backCell (i : Item N d v) (j : Fin i.n) := (i.us j,i.b j)

theorem front_strict (i : Item N d v) : StrictMono (toLex ∘ frontCell i) :=
  cells_strict i.L.C i.hd i.hv id strictMono_id (fun _ _ h => i.L.cm h)

theorem back_strict (i : Item N d v) : StrictMono (toLex ∘ backCell i) :=
  cells_strict i.L.S i.L.hr i.L.wr (Fin.natAdd i.l.val)
    (by intro j k h; exact Nat.add_lt_add_left h _) i.L.sm

theorem cover (i : Item N d v) :
    Function.Bijective (Fin.append (frontCell i) (backCell i)) := by
  have he : Fin.append (frontCell i) (backCell i) = fun j =>
      (Fin.append i.ms i.us j,Fin.append i.a i.b j) := by
    funext j
    cases j using Fin.addCases <;> simp [frontCell,backCell]
  rw [he]
  exact RectImage.perfect i.L

theorem reverse_cover (i : Item N d v) :
    Function.Bijective (Fin.append (backCell i) (frontCell i)) := by
  let e : Fin (i.n+i.l.val) ≃ Fin (i.l.val+i.n) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  have he : Fin.append (backCell i) (frontCell i) = Fin.append (frontCell i) (backCell i) ∘ e := by
    funext j
    obtain ⟨a|a,rfl⟩ := finSumFinEquiv.surjective j
    · simp [e]
    · simp [e]
  rw [he]
  exact (cover i).comp e.bijective

def marked (i : Item N d v) (x : Fin v × Fin d) : Bool :=
  decide (∃ j, frontCell i j = x)

theorem marked_front (i : Item N d v) (j : Fin i.l.val) : marked i (frontCell i j) = true :=
  decide_eq_true ⟨j,rfl⟩

theorem marked_back (i : Item N d v) (j : Fin i.n) : marked i (backCell i j) = false := by
  apply decide_eq_false
  rintro ⟨a,ha⟩
  have he : Fin.castAdd i.n a = Fin.natAdd i.l.val j :=
    (cover i).1 (by rw [Fin.append_left,Fin.append_right,ha])
  have hh := congrArg Fin.val he
  simp only [Fin.val_natAdd,Fin.val_castAdd] at hh
  omega

def ranked (f : Fin v × Fin d → Bool) (x : Fin v × Fin d) :
    Bool ×ₗ (Fin v ×ₗ Fin d) := toLex (f x,toLex x)

theorem ranked_strict (f : Fin v × Fin d → Bool) (x : Fin k → Fin v × Fin d)
    (y : Fin n → Fin v × Fin d) (hx : StrictMono (toLex ∘ x)) (hy : StrictMono (toLex ∘ y))
    (fx : ∀ j, f (x j) = false) (fy : ∀ j, f (y j) = true) :
    StrictMono (ranked f ∘ Fin.append x y) := by
  intro a b h
  apply Prod.Lex.toLex_lt_toLex.mpr
  cases a using Fin.addCases <;> cases b using Fin.addCases <;>
    simp only [Fin.append_left,Fin.append_right,fx,fy]
  · exact Or.inr ⟨trivial,hx h⟩
  · exact Or.inl (by decide)
  · simp only [Fin.lt_def,Fin.val_natAdd,Fin.val_castAdd] at h
    omega
  · exact Or.inr ⟨trivial,hy (Nat.lt_of_add_lt_add_left h)⟩

def reverseOrder (i : Item N d v) (j : Fin N) : Fin v × Fin d :=
  Fin.append (backCell i) (frontCell i) (Fin.cast ((Nat.add_comm _ _).trans i.size).symm j)

theorem reverseOrder_left (i : Item N d v) (j : Fin N) (hj : j.val < i.n) :
    reverseOrder i j = (i.us ⟨j.val,hj⟩,i.b ⟨j.val,hj⟩) :=
  Fin.append_left (backCell i) (frontCell i) ⟨j.val,hj⟩

theorem order_eq (i : Item N d v) :
    order i = Fin.append (frontCell i) (backCell i) ∘ (finCongr i.size.symm) := by
  funext j
  change (Fin.append i.ms i.us (Fin.cast i.size.symm j),
    Fin.append i.a i.b (Fin.cast i.size.symm j)) =
    Fin.append (frontCell i) (backCell i) (Fin.cast i.size.symm j)
  cases Fin.cast i.size.symm j using Fin.addCases <;> simp [frontCell,backCell]

theorem order_spec (i : Item N d v) :
    Function.Bijective (order i) ∧ StrictMono (ranked (fun x => !marked i x) ∘ order i) := by
  rw [order_eq]
  refine ⟨(cover i).comp (Equiv.bijective _),?_⟩
  have h := ranked_strict (fun x => !marked i x) _ _ (front_strict i) (back_strict i)
    (by simp [marked_front]) (by simp [marked_back])
  exact h.comp (show StrictMono (finCongr i.size.symm) from fun _ _ e => e)

theorem reverseOrder_spec (i : Item N d v) :
    Function.Bijective (reverseOrder i) ∧ StrictMono (ranked (marked i) ∘ reverseOrder i) := by
  let e : Fin N ≃ Fin (i.n+i.l.val) := finCongr ((Nat.add_comm _ _).trans i.size).symm
  refine ⟨(reverse_cover i).comp e.bijective,?_⟩
  have h := ranked_strict (marked i) _ _ (back_strict i) (front_strict i)
    (marked_back i) (marked_front i)
  exact h.comp (show StrictMono e from fun _ _ t => t)

end FourierSchur.RectWire

/-! # D.3. From the Q records to a mask of all cells in the rectangle -/
set_option autoImplicit false
set_option maxHeartbeats 700000
open scoped Classical
namespace FourierSchur.RectWire
open RectRegisters RectSpec RoutingCircuit BitCircuit
open Tableaux (row col)

variable {N d v : ℕ}

def coord (z : Fin 4) (i : Item N d v) (j : Fin N) : Fin (N+1) :=
  (copy i).data (finProdFinEquiv (j,z)).succ

theorem length_from : From (copy (N:=N) (d:=d) (v:=v)) Item.l 0 :=
  ((From.self _).map (LabelConversion.unpack_cost_zero _ _)).get 0

theorem coord_from (z : Fin 4) : From (copy (N:=N) (d:=d) (v:=v)) (coord z) 0 :=
  From.wires fun j =>
    ((From.self _).map (LabelConversion.unpack_cost_zero _ _)).get (finProdFinEquiv (j,z)).succ

theorem coord_val (i : Item N d v) (j : Fin N) (hj : j.val < i.l.val) :
    (coord 1 i j).val = (col (i.Q.val.symm ⟨j.val,hj⟩)).val ∧
    (coord 0 i j).val = (row (i.Q.val.symm ⟨j.val,hj⟩)).val :=
  ⟨FourierCode.pair_record i.l ⟨i.r,i.Q,i.Q⟩ j hj 1,
    FourierCode.pair_record i.l ⟨i.r,i.Q,i.Q⟩ j hj 0⟩

def wide (hd : d ≤ N) (hv : v ≤ N) (x : Fin v × Fin d) : Fin (N+1) × Fin (N+1) :=
  ((x.1.castLE hv).castSucc,(x.2.castLE hd).castSucc)

theorem live (hd : d ≤ N) (hv : v ≤ N) (i : Item N d v)
    (j : Fin N) (hj : j.val < i.l.val) :
    (coord 1 i j,coord 0 i j) = wide hd hv (frontCell i
      (i.L.C.val (i.Q.val.symm ⟨j.val,hj⟩))) := by
  obtain ⟨hc,hr⟩ := coord_val i j hj
  apply Prod.ext
  · apply Fin.ext
    change (coord 1 i j).val =
      (col (i.L.C.val.symm (i.L.C.val (i.Q.val.symm ⟨j.val,hj⟩)))).val
    rw [Equiv.symm_apply_apply,hc]
  · apply Fin.ext
    change (coord 0 i j).val =
      (row (i.L.C.val.symm (i.L.C.val (i.Q.val.symm ⟨j.val,hj⟩)))).val
    rw [Equiv.symm_apply_apply,hr]

theorem mask_spec (hd : d ≤ N) (hv : v ≤ N) (i : Item N d v) (x : Fin v × Fin d) :
    (∃ j : Fin N, j.val < i.l.val ∧ (coord 1 i j,coord 0 i j) = wide hd hv x)
      ↔ ∃ t, frontCell i t = x := by
  constructor
  · rintro ⟨j,hj,h⟩
    rw [live hd hv i j hj] at h
    exact ⟨_,Prod.ext (Fin.ext (congrArg (fun p => p.1.val) h))
      (Fin.ext (congrArg (fun p => p.2.val) h))⟩
  · rintro ⟨t,rfl⟩
    let u := i.Q.val (i.L.C.val.symm t)
    let j := u.castLE (Nat.le_of_lt_succ i.l.isLt)
    refine ⟨j,u.isLt,(live hd hv i j u.isLt).trans ?_⟩
    change wide hd hv (frontCell i (i.L.C.val (i.Q.val.symm (i.Q.val (i.L.C.val.symm t)))))
      = _
    rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply]

theorem mask_from (hN : 2 ≤ N) (hd : d ≤ N) (hv : v ≤ N)
    (q : Fin N → Fin v × Fin d) :
    From copy (fun i : Item N d v => marked i ∘ q) (RectMark.budget N) := by
  have h := RectMark.mark_cost hN (length_from (d:=d) (v:=v)) (coord_from 1)
    (coord_from 0) (wide hd hv ∘ q)
  apply SparseLookup.from_eq h
  intro i
  funext j
  simp only [Function.comp_apply,marked,mask_spec]

end FourierSchur.RectWire

end
end

-- Cut Insert Mask
section

/-! Deleting aligned bottom steps from a residual word, including the
induced order-preserving renumbering of both masks. -/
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

def flat (y : Residual k r d) (b : Bool) (i : Fin k) :=
  Sum.map id (row y.2 b) ((chosenMask b y.1).val i)

theorem aligned_iff {p : Labels k (r+d+1)} {y : Residual k r (d+1)} :
    Aligned p y ↔ ∀ b i, row p b i = r+d ↔ flat y b i = Sum.inr d := by
  have h (b : Bool) (i : Fin k) : flat y b i = Sum.inr d ↔
      ∃ j, (chosenMask b y.1).val i = Sum.inr j ∧ row y.2 b j = d := by
    unfold flat
    cases (chosenMask b y.1).val i <;> simp
  simp_rw [h]
  rfl

theorem flat_kept {y : Residual k r (d+1)} {z : Residual m r d}
    {e : Bool → Fin m → Fin k} {f : Bool → Fin z.1.1.val → Fin y.1.1.val}
    (hz : Deletes d y.2 z.2 f)
    (hm : ∀ b i, (chosenMask b y.1).val (e b i) =
      Sum.map id (f b) ((chosenMask b z.1).val i)) (b : Bool) (i : Fin m) :
    flat y b (e b i) = flat z b i := by
  rw [flat,flat,hm]
  cases (chosenMask b z.1).val i <;> simp [hz.rows]

theorem delete_any (ht : 1 < t) (p : Labels k (d+1)) :
    ∃ (m : ℕ) (a : Labels m d) (e : Bool → Fin m → Fin k), Deletes d p a e := by
  have h : lengths p.1.val d ≤ k := by
    rw [row_count p false d]
    exact (card_filter_le _ _).trans (by simp)
  obtain ⟨a,e,ha⟩ := deletes_exists ht p (Nat.sub_add_cancel h)
  exact ⟨_,a,e,ha⟩

theorem reduce_mask {p : Labels k (r+d+1)} {y : Residual k r (d+1)}
    {a : Labels m (r+d)} {z : Labels n d}
    {e : Bool → Fin m → Fin k} {f : Bool → Fin n → Fin y.1.1.val}
    (ha : Deletes (r+d) p a e) (hz : Deletes d y.2 z f) (h : Aligned p y) (b : Bool) :
    ∃ u : Mask m r n, ∀ i, (chosenMask b y.1).val (e b i) = Sum.map id (f b) (u.val i) := by
  let Y := chosenMask b y.1
  have hex (i : Fin m) : ∃ v : Fin r ⊕ Fin n, Y.val (e b i) = Sum.map id (f b) v := by
    cases he : Y.val (e b i) with
    | inl x => exact ⟨Sum.inl x,rfl⟩
    | inr j =>
      have hn : row y.2 b j ≠ d := by
        intro hj
        exact (ha.kept b _).mp (Set.mem_range_self i) ((h b _).mpr ⟨j,he,hj⟩)
      obtain ⟨u,rfl⟩ := (hz.kept b j).mpr hn
      exact ⟨Sum.inr u,rfl⟩
  choose u hu using hex
  refine ⟨⟨u,?_,?_⟩,hu⟩
  · intro i j x w hij hi hj
    have hi' : Y.val (e b i) = Sum.inr (f b x) := by rw [hu,hi]; rfl
    have hj' : Y.val (e b j) = Sum.inr (f b w) := by rw [hu,hj]; rfl
    exact (hz.mono b).lt_iff_lt.mp (Y.property.ordered (ha.mono b hij) hi' hj')
  · intro j
    obtain ⟨i,hi⟩ := Y.property.full (f b j)
    have hn : row p b i ≠ r+d := by
      intro he
      obtain ⟨u,hu',hr⟩ := (h b i).mp he
      have huj : f b j = u := Sum.inr.inj (hi.symm.trans hu')
      exact (hz.kept b _).mp (Set.mem_range_self j) (huj.symm ▸ hr)
    obtain ⟨l,rfl⟩ := (ha.kept b i).mpr hn
    refine ⟨l,?_⟩
    rw [hu] at hi
    cases he : u l with
    | inl a => simp [he] at hi
    | inr c =>
      rw [he] at hi
      exact congrArg Sum.inr ((hz.mono b).injective (Sum.inr.inj hi))

theorem mask_le (u : Mask m r n) : n ≤ m := by
  choose f hf using u.property.full
  have hi : Function.Injective f := by
    intro i j he
    exact Sum.inr.inj ((hf i).symm.trans (he ▸ hf j))
  simpa using Fintype.card_le_of_injective f hi

theorem aligned_exists (ht : 1 < t) {p : Labels k (r+d+1)} {y : Residual k r (d+1)}
    (h : Aligned p y) : ∃ (m : ℕ) (a : Labels m (r+d)) (z : Residual m r d), Inserts p y a z := by
  obtain ⟨m,a,e,ha⟩ := delete_any ht p
  obtain ⟨n,z,f,hz⟩ := delete_any ht y.2
  choose u hu using reduce_mask ha hz h
  refine ⟨m,a,⟨⟨⟨n,Nat.lt_succ_of_le (mask_le (u false))⟩,u false,u true⟩,z⟩,
    e,f,ha,hz,?_,h⟩
  intro b
  cases b
  · exact hu false
  · exact hu true

end FourierSchur.CutInsert

end
end

-- Cut Ratio Unique
section

/-! Uniqueness of deleting and inserting the bottom row in Lemma 5.6. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutRatioUnique
open Tableaux hiding row
open HeckeEncoding HeckeSplit CutRatioDelete
open AlphabetRestriction (lengths)
open BottomSort (rowAt)
open Finset

variable {k m n r c d : ℕ} {t : ℝ}

theorem column_number {s : Shape k} (P : SYT s) (i : Fin k) :
    (col (P.val.symm i)).val =
    (univ.filter fun j : Fin k => j < i ∧ rowAt P j = rowAt P i).card := by
  let a := P.val.symm i
  have he : (col a).val = (range (col a).val).card := (card_range _).symm
  symm
  refine Eq.trans ?_ he.symm
  refine card_bij (fun j _ => (col (P.val.symm j)).val) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hji,he⟩ := (mem_filter.mp hj).2
    apply mem_range.mpr
    by_contra! hg
    have hl : a ≤ P.val.symm j := ⟨(Fin.ext he.symm).le,hg⟩
    have := P.property.monotone hl
    simp only [a,Equiv.apply_symm_apply] at this
    exact hji.not_ge this
  · intro j hj l hl e
    have hr := (mem_filter.mp hj).2.2.trans (mem_filter.mp hl).2.2.symm
    exact P.val.symm.injective (Subtype.ext (Prod.ext (Fin.ext hr) (Fin.ext e)))
  · intro j hj
    have hj' := mem_range.mp hj
    let l : Fin k := ⟨j,hj'.trans (col a).isLt⟩
    let b : Cell s := ⟨(Tableaux.row a,l),
      s.property.2 (show (Tableaux.row a,l) ≤ a.val from ⟨le_rfl,hj'.le⟩) a.property⟩
    have hba : b < a := lt_of_le_not_ge ⟨le_rfl,hj'.le⟩ (fun h => hj'.not_ge h.2)
    have hbi : P.val b < i := (P.property hba).trans_eq (P.val.apply_symm_apply i)
    refine ⟨P.val b,mem_filter.mpr ⟨mem_univ _,hbi,?_⟩,?_⟩
    · rw [rowAt,Equiv.symm_apply_apply]
      rfl
    · rw [Equiv.symm_apply_apply]

theorem tableau_rows {s : Shape k} {P Q : SYT s}
    (h : ∀ i, rowAt P i = rowAt Q i) : P = Q := by
  apply Subtype.ext
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro i
  apply Subtype.ext
  apply Prod.ext
  · exact Fin.ext (h i)
  · apply Fin.ext
    change (col (P.val.symm i)).val = (col (Q.val.symm i)).val
    simp_rw [column_number,h]

theorem row_ext {p q : Labels k c} (h : ∀ b i, row p b i = row q b i) : p = q := by
  have hs : p.1.val = q.1.val := by
    apply HeckeBottom.shape_ext
    funext i
    rw [row_count p false,row_count q false]
    simp_rw [h]
  obtain ⟨⟨s,hs'⟩,P,Q⟩ := p
  obtain ⟨⟨u,hu⟩,A,B⟩ := q
  change s = u at hs
  subst u
  rw [show P = A from tableau_rows (h false),show Q = B from tableau_rows (h true)]

variable {p q : Labels k (d+1)} {a a' : Labels m d} {e f : Bool → Fin m → Fin k}

theorem delete_size (h : Deletes d p a e) : m + lengths p.1.val d = k := by
  let S := univ.filter fun i => ¬ row p false i = d
  have eS : S.card = m := by
    rw [← Fintype.card_fin m,← card_univ]
    symm
    refine card_bij (fun i _ => e false i) ?_ ?_ ?_
    · intro i _
      exact mem_filter.mpr ⟨mem_univ _,(h.kept _ _).mp ⟨i,rfl⟩⟩
    · exact fun _ _ _ _ he => (h.mono false).injective he
    · intro j hj
      obtain ⟨i,rfl⟩ := (h.kept false j).mpr (mem_filter.mp hj).2
      exact ⟨_,mem_univ _,rfl⟩
  rw [row_count p false,add_comm,← eS,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]

theorem kept_eq (h : Deletes d p a e) (h' : Deletes d q a' f)
    (hb : ∀ b i, row p b i = d ↔ row q b i = d) : e = f := by
  funext b
  apply ((h.mono b).range_inj (h'.mono b)).mp
  ext i
  rw [h.kept,h'.kept]
  exact not_congr (hb b i)

theorem deletes_unique (h : Deletes d p a e) (h' : Deletes d p a' f) : a = a' ∧ e = f := by
  have he := kept_eq h h' (fun _ _ => Iff.rfl)
  subst f
  exact ⟨row_ext fun b i => (h.rows b i).symm.trans (h'.rows b i),rfl⟩

theorem insert_unique (h : Deletes d p a e) (h' : Deletes d q a f)
    (hb : ∀ b i, row p b i = d ↔ row q b i = d) : p = q := by
  have he := kept_eq h h' hb
  subst f
  apply row_ext
  intro b i
  by_cases hi : row p b i = d
  · exact hi.trans ((hb b i).mp hi).symm
  obtain ⟨j,rfl⟩ := (h.kept b i).mpr hi
  exact (h.rows b j).trans (h'.rows b j).symm

theorem formula (ht : 1 < t) (h : Deletes d p a e) : Formula t d p a e := by
  obtain ⟨b,f,hb,hf⟩ := delete_eval ht p (delete_size h)
  obtain ⟨rfl,rfl⟩ := deletes_unique h hb
  exact hf

end FourierSchur.CutRatioUnique

end
end

-- Cut Ratio Word
section

/-! Commutation of an alphabet split with insertion of the prescribed
last letters, and the prefix support of the normalized columns. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutRatioWord
open Tableaux (Word)
open HeckeEncoding HeckeFactor HeckeSplit CutRatioDelete
open PathMarginals (turn amplitude)
open ThresholdProject (chosenMask)
open AlphabetMask (Pair Mask Tag low mergePair)
open AlphabetRestriction (lengths)
open Finset

variable {k m n r c d : ℕ} {t : ℝ}

def pad (e : Fin m → Fin k) (x : Word m d) : Word k (d+1) :=
  fun i => if h : i ∈ Set.range e then (x h.choose).castSucc else Fin.last d

theorem pad_extends {e : Fin m → Fin k} (he : StrictMono e) (x : Word m d) :
    Extends e x (pad e x) := by
  constructor
  · intro i
    have h : e i ∈ Set.range e := ⟨i,rfl⟩
    rw [pad,dif_pos h,he.injective h.choose_spec]
  · intro i hi
    rw [pad,dif_neg hi]

def both (e : Bool → Fin m → Fin k) (x : Pair m d) : Pair k (d+1) :=
  (pad (e false) x.1,pad (e true) x.2)

def arg (b : Bool) (x : Pair k c) : Word k c := if b then x.2 else x.1

theorem at_side (b : Bool) (e : Bool → Fin m → Fin k) (x : Pair m d) :
    arg b (both e x) = pad (e b) (arg b x) := by
  cases b <;> rfl

theorem pad_bottom {p : Labels k (d+1)} {a : Labels m d} {e}
    (h : Deletes d p a e) (b : Bool) (x : Word m d) (i : Fin k) :
    pad (e b) x i = Fin.last d ↔ row p b i = d := by
  by_cases hi : i ∈ Set.range (e b)
  · rw [iff_false_intro ((h.kept b i).mp hi)]
    obtain ⟨j,rfl⟩ := hi
    rw [(pad_extends (h.mono b) x).1]
    simp
  · rw [(pad_extends (h.mono b) x).2 i hi]
    exact iff_of_true rfl (of_not_not fun hn => hi ((h.kept b i).mpr hn))

theorem split_side (b : Bool) (u : Tag k r) (x : Pair u.1.val d) :
    arg b (mergePair (low r d) ⟨u,x⟩) =
      Hecke.fill (low r d).l (low r d).r (chosenMask b u).val (arg b x) := by
  cases b <;> rfl

theorem commute {p : Labels k (r+d+1)} {y : Residual k r (d+1)}
    {a : Labels m (r+d)} {z : Residual m r d}
    {e : Bool → Fin m → Fin k} {f : Bool → Fin z.1.1.val → Fin y.1.1.val}
    (hp : Deletes (r+d) p a e) (hy : Deletes d y.2 z.2 f)
    (hm : ∀ b i, (chosenMask b y.1).val (e b i) = Sum.map id (f b) ((chosenMask b z.1).val i))
    (hal : Aligned p y) (x : Pair z.1.1.val d) (b : Bool) :
    Extends (e b) (arg b (mergePair (low r d) ⟨z.1,x⟩))
      (arg b (mergePair (low r (d+1)) ⟨y.1,both f x⟩)) := by
  rw [split_side,split_side,at_side]
  constructor
  · intro i
    rw [Hecke.fill,hm,Hecke.fill]
    cases (chosenMask b z.1).val i with
    | inl l => rfl
    | inr j =>
      change Fin.natAdd r (pad (f b) (arg b x) (f b j)) = _
      rw [(pad_extends (hy.mono b) (arg b x)).1]
      rfl
  · intro i hi
    have hb : row p b i = r+d := by
      by_contra h
      exact hi ((hp.kept b i).mpr h)
    obtain ⟨j,hj,hb'⟩ := (hal b i).mp hb
    rw [Hecke.fill,hj]
    change Fin.natAdd r (pad (f b) (arg b x) j) = _
    rw [(pad_bottom hy b (arg b x) j).mpr hb']
    rfl

theorem turned (ht : 0 < t) (p : Labels k c) (b : Bool) (x : Pair k c) :
    encode k c t x p =
      encode k c t (arg b x,arg (!b) x) (turn b p) := by
  cases b
  · rfl
  · exact congrArg (fun M => M x.2 x.1) (PathMarginals.transpose_amplitude ht p)

theorem nonzero (ht : 0 < t) {p : Labels k c} {x : Pair k c} (b : Bool)
    (h : encode k c t x p ≠ 0) :
    HeckeCharacter.lift k c t (HeckeTensor.unit (turn b p).2.1 (turn b p).2.2)
      (arg b x) (arg (!b) x) ≠ 0 := by
  intro he
  apply h
  rw [turned ht p b x]
  change AlphabetRestriction.column t (principal t c) (turn b p).1.property
    (turn b p).2.1 (turn b p).2.2 (arg b x) (arg (!b) x) = 0
  rw [AlphabetRestriction.column_apply,he,zero_mul,mul_zero]

/-- For rows of the residual encoder whose paired words have last
letters at the prescribed times, no competing tableau can have more
last-row steps than the prescription in any prefix. -/
theorem minimum (ht : 0 < t) {p u : Labels k (d+1)} {a : Labels m d} {e}
    (h : Deletes d p a e) {x : Pair m d}
    (hu : encode k (d+1) t (both e x) u ≠ 0) (b : Bool) (j : ℕ) :
    CutLaw.input j b u d ≤ CutLaw.input j b p d := by
  have hn := nonzero ht b hu
  let H := Nat.min_le_right j k
  have he : BottomSupport.count (arg b (both e x) ∘ Fin.castLE H) (Fin.last d) =
      CutLaw.input j b p d := by
    change _ = BottomSort.count d (YoungPrefix.shape H (turn b p).2.1)
    rw [BottomSort.count_positions d (YoungPrefix.path H (turn b p).2.1)]
    unfold BottomSupport.count
    congr 1
    apply filter_congr
    intro i _
    rw [Function.comp_apply,at_side,pad_bottom h b (arg b x)]
    rfl
  by_contra! hlt
  rw [← he] at hlt
  exact hn (BottomPrefix.prefix_minimum H ht _ _ _ _ hlt)

end FourierSchur.CutRatioWord

end
end

-- Cut Law Tail
section

/-! # Tail and support of the iterated transition law -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open RowCut (mismatch supportSet supportSet_iff prob prob_nonneg prob_sum)
open Finset
variable {d i r : ℕ} {q : ℝ}

theorem expect_zero (q : ℝ) (d : ℕ) (g : RowCut.Shape → ℝ)
    (r : ℕ) (l : RowCut.Shape) (hz : ∀ i, d+r ≤ i → l i = 0)
    (hg : ∀ m, (∀ i, l (r+i) ≤ m i ∧ m i ≤ l i) → g m = 0) :
    expect q d g r l = 0 := by
  induction r generalizing l with
  | zero =>
    rw [expect]
    exact hg l (fun i => by simp)
  | succ r ih =>
    rw [expect]
    apply sum_eq_zero
    intro m hm
    obtain ⟨hb,hz'⟩ := (supportSet_iff hz m).mp hm
    rw [ih m hz',mul_zero]
    intro n hn
    apply hg n
    intro i
    rw [show r.succ+i = r+i+1 by omega]
    exact ⟨(hb (r+i)).1.trans (hn i).1,(hn i).2.trans (hb i).2⟩

theorem mismatch_expect (hq : 0 < q) (hq' : q < 1) (hi : i < d)
    (r : ℕ) (l : RowCut.Shape) (hl : Antitone l)
    (hz : ∀ j, d+r ≤ j → l j = 0) (b : ℕ) :
    expect q d (mismatch b i) r l ≤
      mismatch b (i+r) l + (r:ℝ)*(q^(i+1)/(1-q)) := by
  induction r generalizing l with
  | zero => simp [expect]
  | succ r ih =>
    rw [expect]
    refine le_trans (b := ∑ m ∈ supportSet (d+r) l,
      prob (d+r) q l m * (mismatch b (i+r) m + (r:ℝ)*(q^(i+1)/(1-q)))) ?_ ?_
    · apply sum_le_sum
      intro m hm
      obtain ⟨hb,hz'⟩ := (supportSet_iff hz m).mp hm
      exact mul_le_mul_of_nonneg_left (ih m (RowCut.between_antitone hb) hz')
        (prob_nonneg hq.le hq'.le _ _ _)
    · simp only [mul_add,sum_add_distrib,← sum_mul,prob_sum _ hq hq' hl,one_mul]
      have he := RowCut.mismatch_step hq hq' (by omega : i+r < d+r) hl hz b
      have hs := div_le_div_of_nonneg_right
        (pow_le_pow_of_le_one hq.le hq'.le (by omega : i+1 ≤ i+r+1)) (sub_nonneg.mpr hq'.le)
      rw [Nat.cast_succ,add_mul,one_mul,add_comm ((r:ℝ)*_),← add_assoc]
      exact add_le_add (he.trans (add_le_add le_rfl hs)) le_rfl

end FourierSchur.CutLaw

end
end

-- Cut Width Projection
section

/-! # The overwidth projection on the residual tableau register

The input includes every length up to M as a coherent direct sum.
The projection onto wide residual shapes is diagonal in the output
basis of the split, including both masks. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutWidthProjection
open Matrix Tableaux HeckeEncoding HeckeSplit HeckeFactor
open AlphabetMask (Cut)
open AlphabetRestriction (lengths lengths_mono lengths_zero)
open RowCut (Words)
open CutWidthLaw (over)
variable {k d r u w M v : ℕ} {t q : ℝ}

theorem width_first (s : Shape k) : width s = lengths s 0 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro p hp
    have h : p.2.val < lengths s p.1.val :=
      (Partition.in_row s p.1 p.2.val).mpr ⟨⟨p,hp⟩,rfl,rfl⟩
    exact (Nat.succ_le_of_lt h).trans (lengths_mono s (Nat.zero_le _))
  · by_contra! h
    obtain ⟨a,_,ha⟩ := (Partition.in_row s (0 : Fin 1) (width s)).mp h
    have he : (col a).val + 1 ≤ width s :=
      Finset.le_sup (f:=fun p : Fin k × Fin k => p.2.val + 1) a.property
    omega

theorem size_eq (s : Shape k) (hs : height s ≤ u) :
    ∑ i ∈ Finset.range u, lengths s i = k := by
  rw [← Fin.sum_univ_eq_sum_range]
  change ∑ i, HighestWeight.shapeWeight s u i = k
  rw [← HighestWeight.highest_weight s hs, HighestWeight.weight_sum]

abbrev Input (k u w : ℕ) := {p : Labels k u // width p.1.val ≤ w}
abbrev Inputs (M u w : ℕ) := Σ k : Fin (M+1), Input k.val u w
abbrev Outputs (M r d : ℕ) := Σ k : Fin (M+1), Residual k.val r d

def Q (k r d v : ℕ) : Matrix (Residual k r d) (Residual k r d) ℂ :=
  Matrix.diagonal fun z => if v < width z.2.1.val then 1 else 0

theorem Q_diag (k r d v : ℕ) :
    Q k r d v = Matrix.diagonal (fun z : Residual k r d =>
      (over v (lengths z.2.1.val) : ℂ)) := by
  unfold Q
  congr 1
  funext z
  rw [width_first,over]
  split <;> simp

theorem Q_star (k r d v : ℕ) : (Q k r d v)ᴴ = Q k r d v := by
  rw [Q_diag, Matrix.diagonal_conjTranspose]
  simp

theorem Q_idem (k r d v : ℕ) : Q k r d v * Q k r d v = Q k r d v := by
  rw [Q,Matrix.diagonal_mul_diagonal]
  congr 1
  funext z
  split <;> simp

def bad (C : Cut r d u) (k w v : ℕ) (t : ℝ) :
    Matrix (Residual k r d) (Input k u w) ℂ :=
  (Q k r d v * U C k t).submatrix id Subtype.val

def direct (C : Cut r d u) (M w v : ℕ) (t : ℝ) :
    Matrix (Outputs M r d) (Inputs M u w) ℂ :=
  Matrix.blockDiagonal' fun k : Fin (M+1) => bad C k.val w v t

def mass (q : ℝ) (r d v : ℕ) (p : Labels k u) : ℝ :=
  CutLaw.expect q d (over v) r (lengths p.1.val)

theorem mass_le (hq : 0 < q) (hq' : q < 1) (hu : u = d+r) (hu' : 0 < u)
    (hd : 4*d ≤ u) (hm : k ≤ M) (p : Input k u w) :
    mass q r d (min w (Encoding.up (2*M) u)) p.val ≤ (M:ℝ) * q^((u+3)/4) := by
  subst u
  refine CutWidthLaw.width_probability hq hq' (lengths_mono _) hu' hd
    (fun i hi => lengths_zero _ i (p.val.1.property.trans hi))
    (le_trans (size_eq _ p.val.1.property).le hm) ?_
  rcases le_total w (Encoding.up (2*M) (d+r)) with h | h
  · rw [min_eq_left h, ← width_first]
    exact Or.inl p.property
  · rw [min_eq_right h]
    exact Or.inr (Encoding.up_bounds _ _ hu').1

theorem norm_diagonal {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (A : Matrix Y X ℂ) (p : X → ℝ)
    (hA : Aᴴ * A = Matrix.diagonal fun i => (p i : ℂ)) (ψ : Words X) :
    ‖A.toEuclideanLin.toContinuousLinearMap ψ‖ ^ 2 = ∑ i, p i * ‖ψ i‖ ^ 2 := by
  apply Complex.ofReal_injective
  have he : inner ℂ (A.toEuclideanLin.toContinuousLinearMap ψ) (A.toEuclideanLin.toContinuousLinearMap ψ) =
      (‖A.toEuclideanLin.toContinuousLinearMap ψ‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K _
  rw [Complex.ofReal_pow, ← he]
  change inner ℂ (WithLp.toLp 2 (A *ᵥ ψ.ofLp)) (WithLp.toLp 2 (A *ᵥ ψ.ofLp)) = _
  rw [EuclideanSpace.inner_toLp_toLp, Matrix.star_mulVec, dotProduct_comm,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hA, dotProduct_comm]
  simp [dotProduct, Matrix.mulVec_diagonal, mul_assoc,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem norm_bound {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (A : Matrix Y X ℂ) (p : X → ℝ)
    (hA : Aᴴ * A = Matrix.diagonal fun i => (p i : ℂ)) {R : ℝ} (hR : 0 ≤ R)
    (hp : ∀ i, p i ≤ R) : ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤ R := by
  have hb : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt R := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
    intro ψ hψ
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hR, norm_diagonal A p hA]
    apply le_trans (b := ∑ i, R * ‖ψ i‖^2)
    · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hp i) (sq_nonneg _)
    rw [← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2, hψ, one_pow, mul_one]
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (Real.sq_sqrt hR)

/-- The residual length promised by a width cutoff, including the empty shape. -/
theorem length_le (p : Labels k d) (hw : width p.1.val ≤ v) : k ≤ d*v := by
  rw [width_first] at hw
  have h : (∑ i ∈ Finset.range d, lengths p.1.val i) ≤ ∑ _i ∈ Finset.range d, v :=
    Finset.sum_le_sum fun i _ => (lengths_mono _ (Nat.zero_le i)).trans hw
  simpa [size_eq p.1.val p.1.property] using h

def overflow (k r d v : ℕ) : Matrix (Residual k r d) (Residual k r d) ℂ :=
  Matrix.diagonal fun z => if d*v < z.1.1.val then 1 else 0

theorem overflow_star (k r d v : ℕ) : (overflow k r d v)ᴴ = overflow k r d v := by
  rw [overflow, Matrix.diagonal_conjTranspose]
  congr 1
  funext z
  by_cases h : d*v < z.1.1.val <;> simp [h]

theorem overflow_idem (k r d v : ℕ) :
    overflow k r d v * overflow k r d v = overflow k r d v := by
  rw [overflow, Matrix.diagonal_mul_diagonal]
  congr 1
  funext z
  split <;> simp

/-- The length overflow subspace lies in the overwidth subspace of §5.3. -/
theorem overflow_absorbs (k r d v : ℕ) :
    overflow k r d v * Q k r d v = overflow k r d v := by
  rw [overflow,Q,Matrix.diagonal_mul_diagonal]
  congr 1
  funext z
  by_cases h : v < width z.2.1.val
  · simp [h]
  · simp [h,not_lt.mpr (length_le z.2 (le_of_not_gt h))]

theorem bad_gram (C : Cut r d u) (k w v : ℕ) (t : ℝ)
    (h : (U C k t)ᴴ * Matrix.diagonal (fun z : Residual k r d =>
          (over v (lengths z.2.1.val) : ℂ)) * U C k t =
      Matrix.diagonal (fun p : Labels k u => (mass (t⁻¹^2) r d v p : ℂ))) :
    (bad C k w v t)ᴴ * bad C k w v t =
      Matrix.diagonal (fun p : Input k u w => (mass (t⁻¹^2) r d v p.val : ℂ)) := by
  rw [bad, Matrix.conjTranspose_submatrix,
    ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.conjTranspose_mul,
    Q_star, ← Matrix.mul_assoc, Matrix.mul_assoc _ (Q k r d v) (Q k r d v), Q_idem, Q_diag, h]
  ext i j
  simp [Matrix.diagonal_apply, Subtype.val_inj]

theorem direct_gram (C : Cut r d u) (M w v : ℕ) (t : ℝ)
    (h : ∀ k : ℕ, (bad C k w v t)ᴴ * bad C k w v t =
      Matrix.diagonal (fun p : Input k u w => (mass (t⁻¹^2) r d v p.val : ℂ))) :
    (direct C M w v t)ᴴ * direct C M w v t =
      Matrix.diagonal (fun p : Inputs M u w => (mass (t⁻¹^2) r d v p.2.val : ℂ)) := by
  rw [direct, Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
  simp_rw [h]
  rw [Matrix.blockDiagonal'_diagonal]

/-- All coherent lengths have the same cutoff and probability bound. -/
theorem direct_bound (C : Cut r d u) (M w : ℕ) (ht : 1 < t)
    (hu : u = d+r) (hu' : 0 < u) (hd : 4*d ≤ u)
    (h : ∀ k : ℕ, (bad C k w (min w (Encoding.up (2*M) u)) t)ᴴ *
      bad C k w (min w (Encoding.up (2*M) u)) t =
      Matrix.diagonal (fun p : Input k u w =>
        (mass (t⁻¹^2) r d (min w (Encoding.up (2*M) u)) p.val : ℂ))) :
    ‖(direct C M w (min w (Encoding.up (2*M) u)) t).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
      (M:ℝ) * (t⁻¹^2)^((u+3)/4) := by
  have hp : 0 < t := zero_lt_one.trans ht
  have hq : 0 < t⁻¹^2 := by positivity
  have hq' : t⁻¹^2 < 1 :=
    pow_lt_one₀ (inv_pos.mpr hp).le (inv_lt_one_of_one_lt₀ ht) (by decide)
  exact norm_bound _ _ (direct_gram C M w _ t h) (by positivity)
    (fun p => mass_le hq hq' hu hu' hd (Nat.le_of_lt_succ p.1.isLt) p.2)

end FourierSchur.CutWidthProjection

end
end

-- Shear End Circuit
section

/-! # E.3, the physical composite with both preparations discharged -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ShearEndCircuit

open Model Matrix CountLayout NandCompiler Finset
open ShearGatesWords (Block)
open ShearGatesPhysical ShearGatesReference ShearGatesNumbers
open ShearGatesDecode (lift recover sandwich)
open ShearEndAction ShearEndWires ShearEndLayout ShearEndAggregate ShearEndEncoder ShearEndRegister
open scoped Matrix.Norms.L2Operator Classical

variable {R : Type} [Fintype R] {n p κ l a t u : ℕ} {A c L : ℝ}

def transfer (l : ℕ) (U : Mat n) (x : Coeff n) : Coeff n :=
  if hu : U ∈ unitaryGroup (Fin n) ℂ then (ShearEndAction.action hu l x).choose else x

def output (l : ℕ) (U : Block n p → Mat n) (x : R → Block n p → Coeff n)
    (r : R) (h : Block n p) : Coeff n := transfer l (U h) (x r h)

theorem norm_transfer (U : Mat n) (x : Coeff n) :
    ∑ i ∈ cutoff n l, ‖transfer l U x i‖^2 = ∑ i ∈ cutoff n l, ‖x i‖^2 := by
  unfold transfer
  split
  · rename_i h
    exact (ShearEndAction.action h l x).choose_spec.2
  · rfl

theorem formula {U : Mat n} (hu : U ∈ unitaryGroup (Fin n) ℂ) (x : Coeff n) :
    FiniteShears.input (cutoff n l) (transfer l U x) = FiniteShears.ideal U (cutoff n l) x := by
  rw [transfer,dif_pos hu]
  exact (ShearEndAction.action hu l x).choose_spec.1

omit [Fintype R] in
theorem pullback (μ : R → Block n p → ℂ) (x : R → Block n p → Coeff n)
    (U : Block n p → Mat n) (hu : ∀ r h, μ r h ≠ 0 → U h ∈ unitaryGroup (Fin n) ℂ) :
    prepared (2*κ) (cutoff n l) μ (output l U x) =
      transformed (2*κ) (cutoff n l) μ x U := by
  funext r
  unfold prepared transformed
  apply congrArg vector
  funext h j
  by_cases hz : μ r h = 0
  · simp [hz]
  · rw [output,formula (hu r h hz)]

def Applied (F : Block n p → Mat n) (S : Circuit (widthAll n p κ t + a)) : Prop :=
  ∀ v : Space (size n p (2*κ)), run S (embed (activeLayout n p κ t a) v) =
    embed (activeLayout n p κ t a) (quantum (bitPerm F (2*κ)) v)

theorem apply_exact {F : Block n p → Mat n}
    {S : Circuit (size n p (2*κ) + a)} (hS : Bennett.BothWays S (bitPerm F (2*κ))) (t : ℕ) :
    ∃ c : Circuit (widthAll n p κ t + a), c.length = S.length ∧
      Applied (κ:=κ) (a:=a) (t:=t) F c := by
  exact CountLayout.pad _ S (fun v => (hS v).1) (activeLayout n p κ t a) (by omega)

theorem staged_error {F : Block n p → Mat n} {S : Circuit (widthAll n p κ t + a)}
    (hS : Applied (κ:=κ) (a:=a) (t:=t) F S)
    (v w : R → Space (size n p (2*κ))) :
    ‖lift S (staged n p κ t a v) - staged n p κ t a w‖^2 =
      ∑ r, ‖quantum (bitPerm F (2*κ)) (v r) - w r‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine sum_congr rfl fun r _ => ?_
  rw [PiLp.sub_apply]
  change ‖run S (embed (activeLayout n p κ t a) (v r)) -
    embed (activeLayout n p κ t a) (w r)‖ ^ 2 = _
  rw [hS (v r),← map_sub,LinearIsometry.norm_map]

theorem simulate (hn : 1 ≤ n) (hl : l ≤ n^2) (hL : 1 ≤ L)
    (ha : (n:ℝ) ≤ Real.exp (c*L)) (hk : threshold A c * L ≤ (κ:ℝ))
    {F U : Block n p → Mat n} {G : Circuit (size n p (2*κ) + u)}
    (hG : Bennett.BothWays G (bitPerm F (2*κ)))
    (J : Circuit (SumWidth n κ t))
    (hJ : Tested (κ:=κ) (t:=t) (cutoff n l) (Real.exp (-A*L)/5) J)
    (S : Circuit (widthAll n p κ t + a)) (hS : Applied (κ:=κ) (a:=a) (t:=t) F S)
    (μ : R → Block n p → ℂ) (hμ : ∑ r, ∑ h, ‖μ r h‖^2 = 1)
    (x : R → Block n p → Coeff n)
    (hx : ∀ r h, μ r h ≠ 0 → ∑ j ∈ cutoff n l, ‖x r h j‖^2 = 1)
    (hu : ∀ r h, μ r h ≠ 0 → U h ∈ unitaryGroup (Fin n) ℂ)
    (hf : ∀ r h, μ r h ≠ 0 → ‖F h - U h‖ ≤ Grid.spacing (2^(2*κ)) ^ 2) :
    ‖lift (sandwich (prepareGate n p κ t a J) S) (registered κ t a (cutoff n l) μ x) -
      registered κ t a (cutoff n l) μ (output l U x)‖ ≤ Real.exp (-A*L) := by
  obtain ⟨hκ,_,hb⟩ := threshold_bound hL hk
  have hd : ∀ i ∈ cutoff n l, ∑ j, i j ≤ n^2 := fun i hi => (degree i hi).trans hl
  let δ := Real.exp (-A*L)/5
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hr := preparation (a:=a) hn _ hd J hJ hδ μ hμ x hx
  have hy : ∀ r h, μ r h ≠ 0 → ∑ i ∈ cutoff n l, ‖output l U x r h i‖^2 = 1 := by
    intro r h hz
    rw [output, norm_transfer, hx r h hz]
  have hs := preparation (a:=a) hn _ hd J hJ hδ μ hμ (output l U x) hy
  rw [pullback μ x U hu] at hs
  have htr : δ ≤ 2 * δ := by linarith
  refine (recover _ _ _ _ _ _ (δ:=δ) (hr.trans htr) (hs.trans htr) ?_).trans
    (by unfold δ; linarith)
  apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
  rw [staged_error hS]
  have he := reference (by omega) F U hG (cutoff n l) degree μ hμ x hx hu hf
  have hc (v : Space (size n p (2*κ))) := (hG v).1
  simp only [hc,← map_sub,LinearIsometry.norm_map] at he
  exact he.trans (ShearGatesDecay.exponential hn hl hL ha hb)

end FourierSchur.ShearEndCircuit

end
end

-- Query Pulse Calls
section

/-! # Lemma 6.1. Stability under imperfect implementations of pulse calls

Only the action on the embedded promise subspace is approximated.
On leakage vectors the physical calls need only be nonexpansive.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.QueryPulse

open GridSymbol QueryCoefficients Pulse Duhamel DuhamelTangent Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {q L p m : ℕ}
  {Y : Fin q → End E} {A Z ν s : ℝ}

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {R : Type*}
  [CStarAlgebra R] (ρ : R →ₐ[ℂ] (U →L[ℂ] U)) (e : E →ₗᵢ[ℂ] U)

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
  (j : U →ₗᵢ[ℂ] K) (call : Fin q → ℝ → K → K)

def execute (w : Pulse.Word (Fin q)) (x : K) : K :=
  w.foldl (fun u a => call a.1 a.2 u) x

omit [NormedSpace ℂ K] in
theorem execute_nonexpansive
    (hc : ∀ i t, |t| ≤ 1 → ∀ x y, ‖call i t x - call i t y‖ ≤ ‖x-y‖)
    (w : Pulse.Word (Fin q)) (hw : ∀ a ∈ w, |a.2| ≤ 1) (x y : K) :
    ‖execute call w x - execute call w y‖ ≤ ‖x-y‖ := by
  induction w generalizing x y with
  | nil => exact le_rfl
  | cons a w ih =>
    exact (ih (fun b h => hw _ (List.mem_cons_of_mem a h)) _ _).trans
      (hc a.1 a.2 (hw _ List.mem_cons_self) x y)

theorem execute_error (F : Flow Y) {ε : ℝ}
    (hc : ∀ i t, |t| ≤ 1 → ∀ x y, ‖call i t x - call i t y‖ ≤ ‖x-y‖)
    (hε : ∀ i t, |t| ≤ 1 → ∀ v, ‖call i t (j (e v)) - j (e (F.P i t v))‖ ≤ ε * ‖v‖)
    (w : Pulse.Word (Fin q)) (hw : ∀ a ∈ w, |a.2| ≤ 1) (v : E) :
    ‖execute call w (j (e v)) - j (e (evolve F w 1 v))‖ ≤ w.length * (ε * ‖v‖) := by
  induction w generalizing v with
  | nil => simp [execute,evolve]
  | cons a w ih =>
    obtain ⟨i,t⟩ := a
    have ht : |t| ≤ 1 := hw _ List.mem_cons_self
    have hs : ∀ b ∈ w, |b.2| ≤ 1 := fun b h => hw b (List.mem_cons_of_mem _ h)
    have he := ih hs (F.P i t v)
    rw [F.norm] at he
    rw [evolve,Module.End.mul_apply,mul_one,List.length_cons,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (execute call w (j (e (F.P i t v)))) _).trans ?_
    exact add_le_add ((execute_nonexpansive call hc w hs _ _).trans (hε i t ht v)) he

theorem call_tolerance {N d : ℕ} (hN : N ≤ L^d) (A : ℝ) :
    (N:ℝ) * Real.exp (-(A+d)*L) ≤ Real.exp (-A*L) := by
  have hn : (N:ℝ) ≤ (L:ℝ)^d := by exact_mod_cast hN
  refine (mul_le_mul_of_nonneg_right (hn.trans (power_cost L d)) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem three_errors (hL : 4 ≤ L) (A : ℝ) :
    Real.exp (-(A+1)*L) + Real.exp (-(A+1)*L) + Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by
  have hl : 4 ≤ (L:ℝ) := by exact_mod_cast hL
  have hh : 3 ≤ Real.exp L := by linarith [Real.add_one_le_exp (L:ℝ)]
  calc
    _ = 3 * Real.exp (-(A+1)*L) := by ring
    _ ≤ Real.exp L * Real.exp (-(A+1)*L) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by rw [← Real.exp_add]; exact congrArg Real.exp (by ring)

theorem execute_tolerance (F : Flow Y)
    (hc : ∀ i t, |t| ≤ 1 → ∀ x y, ‖call i t x - call i t y‖ ≤ ‖x-y‖)
    (d : ℕ) (hL : 4 ≤ L) (w : Pulse.Word (Fin q))
    (hw : ∀ a ∈ w, |a.2| ≤ 1) (hl : w.length ≤ L^d)
    (hε : ∀ i t, |t| ≤ 1 → ∀ v, ‖call i t (j (e v)) - j (e (F.P i t v))‖ ≤
      Real.exp (-(A+1+d)*L) * ‖v‖) {S T : R} (v : E)
    (hp : ‖e (evolve F w 1 v) - ρ S (e v)‖ ≤ Real.exp (-(A+1)*L) * ‖v‖)
    (ht : ‖ρ S (e v) - ρ T (e v)‖ ≤ Real.exp (-(A+1)*L) * ‖v‖) :
    ‖execute call w (j (e v)) - j (ρ T (e v))‖ ≤ Real.exp (-A*L) * ‖v‖ := by
  have h₁ := execute_error e j call F hc hε w hw v
  rw [← mul_assoc] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (call_tolerance hl (A+1)) (norm_nonneg _))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (j (ρ S (e v))) _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (three_errors hL A) (norm_nonneg _))
  rw [add_mul,add_mul]
  refine add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ (j (e (evolve F w 1 v))) _).trans
    (add_le_add h₂ ?_)) ?_
  · rwa [← map_sub,j.norm_map]
  · rwa [← map_sub,j.norm_map]

end FourierSchur.QueryPulse

end
end

-- C Build
section

/-! # C.4. Uniform coefficient generation for all input lists

The circuit is independent of the coordinates, number of lists, and locations
of their boundaries. Its inputs are binary shifted coordinates in the two
directions and one continuation bit per direction. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.CBuild
open COneLaw CBuildBase CBuildLists CBuildBlocks CBuildBand CBuildValues
open CBuildBlank CBuildDecode
open Finset Interpolation
variable {m n L : ℕ}

theorem band_ext {ι : Type} {A B : CTwoSystem.Band m ι}
    (hd : ∀ i q, A.diag i q = B.diag i q)
    (hl : ∀ i, A.lo i = B.lo i) (hh : ∀ i, A.hi i = B.hi i) : A = B := by
  have hd' := funext (fun i => funext (hd i))
  have hl' := funext hl
  have hh' := funext hh
  cases A; cases B
  congr

variable (s : Lists m n)

def slice (L : ℕ) (b : Fin s.count) (j : Fin (s.len b)) : Context L :=
  contexts m L (encoded s L) (s.ix ⟨b,j⟩)

def systems (hN : 32*n ≤ 2^L) : Bands s (Lane L) :=
  fun b => band (sites s hN b) (weights (slice s L b))

theorem decoded (hN : 32*n ≤ 2^L) :
    CTwoBase.band (packed m L (encoded s L)) = fuse s (systems s hN) := by
  apply band_ext
  · intro i q
    obtain ⟨⟨b,j⟩,rfl⟩ := s.ix.surjective i
    rw [packed,CTwoPack.diag,choice,fuse_diag]
    exact home_eq (y := slice s L b) (CBuildLists.valid s hN b) j q
  · intro i
    obtain ⟨⟨b,j⟩,rfl⟩ := s.ix.surjective i
    rw [packed,CTwoPack.lo,fuse_lo]
    exact lower_eq (y := slice s L b) (CBuildLists.valid s hN b) j
  · intro i
    obtain ⟨⟨b,j⟩,rfl⟩ := s.ix.surjective i
    rw [packed,CTwoPack.hi,fuse_hi]
    exact upper_eq (y := slice s L b) (CBuildLists.valid s hN b) j

theorem list_valid (hN : 32*n ≤ 2^L) (b : Fin s.count) :
    CBuildModel.Valid (sites s hN b) (weights (slice s L b)) :=
  CBuildCorrect.valid _ _ (CBuildLists.valid s hN b)

theorem change_bounds {X : Type} [Fintype X] {D D' : DecidableEq X} {M : Matrix X X ℝ}
    {B : ℝ} (h : @Bounds X _ D M B) : @Bounds X _ D' M B := by
  rw [Subsingleton.elim D' D]
  exact h

theorem list_bounds (hN : 32*n ≤ 2^L) (b : Fin s.count) (p : Bits (s.len b))
    (U J : Finset (Fin (s.len b))) (hJ : CFourRoute.Interval J) :
    Bounds (CTwoSystem.full (systems s hN b) p U J) (CTwoSystem.scale L) :=
  change_bounds (CBuildBand.bounds _ _ J p U (list_valid s hN b) hJ)

theorem list_stable (hN : 32*n ≤ 2^L) (b : Fin s.count) :
    CTwoSystem.Stable (systems s hN b) L :=
  by
    constructor
    intro p U J h
    have hh := list_bounds s hN b p U J h
    exact ⟨hh.1,pointwise hh.2.1,pointwise hh.2.2⟩

theorem list_accurate (hN : 32*n ≤ 2^L) (b : Fin s.count)
    (p : Bits (s.len b)) (i : Fin (s.len b)) :
    |CTwoSystem.output (systems s hN b) p i (u false) v -
      estimate (s.nodes b) ((2^L:ℕ):ℝ) p (Ioi i) i| ≤ 1/((2^L:ℕ):ℝ)^20 := by
  push_cast
  have hi := CBuildOutput.accuracy _ _ (list_valid s hN b) p i
  have he := Subsingleton.elim (fun a b : Lane L => Classical.propDecidable (a=b))
    (inferInstance : DecidableEq (Lane L))
  rw [he] at hi
  exact hi

theorem correct (hN : 32*n ≤ 2^L) :
    let A := CTwoBase.band (packed m L (encoded s L))
    CTwoSystem.Stable A L ∧ ∀ p i,
      |CTwoSystem.output A p i (u false) v - COneLaw.cond s (2^L) p i| ≤ 1/(2^L:ℝ)^20 := by
  have h := precision_preserved s (systems s hN) (list_stable s hN) hN
    (u false) v (list_accurate s hN)
  push_cast at h
  rw [decoded s hN]
  exact h

theorem interval (hN : 32*n ≤ 2^L) (p : Bits m) (U J : Finset (Fin m))
    (hJ : CFourRoute.Interval J) :
    Bounds (CTwoSystem.full (CTwoBase.band (packed m L (encoded s L))) p U J)
      (CTwoSystem.scale L) := by
  rw [decoded s hN]
  exact full_bounds s _ (by unfold CTwoSystem.scale; positivity) (list_bounds s hN) p U J hJ

end FourierSchur.CBuild

end
end

-- Small Probability Arithmetic
section

/-! A.7. Boolean circuits for signed content differences and the
truncating multiply. The product is widened before the low bits are
discarded, so no wraparound can reach the retained bits. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.SmallProbability
open SmallCornersBits BitCircuit RoutingCircuit ElementaryBits
variable {k p : ℕ}

def minusPrice (w : ℕ) := 2 + 16*(w+1)^3 + 8*(w+1)^2
def contentPrice (k : ℕ) := width k * 2 + width k * 2 + minusPrice (width k)
def deltaPrice (k : ℕ) := contentPrice k + contentPrice k + minusPrice (width k)

theorem minus_int (w : ℕ) (x y : ℤ) :
    BitVec.ofInt w (x-y) = BitVec.ofInt w x - BitVec.ofInt w y := by
  rw [sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,sub_eq_add_neg]

theorem coordinate (k : ℕ) : HasCost (fun i : Fin (k+1) => BitVec.ofInt (width k) i.val)
    (width k * 2) := by
  have hi : HasCost (fun i : Fin (k+1) => toBits i) 0 :=
    HasCost.rewire (fun i => i) (fun _ => rfl)
  have h := (zero_extend _ (width k)).comp hi
  rw [Nat.zero_add] at h
  convert h using 1
  funext i
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,toBits_val,BitVec.ofInt_natCast,BitVec.toNat_ofNat]

theorem content_cost (k : ℕ) : HasCost (fun a : Item k => BitVec.ofInt (width k) (value a))
    (contentPrice k) := by
  let h := HasCost.snd Bool (Fin (k+1) × Fin (k+1))
  have hc := (subtract (width k)).comp
    (((coordinate k).comp ((HasCost.fst _ _).comp h)).pair
      ((coordinate k).comp ((HasCost.snd _ _).comp h)))
  simp only [Nat.zero_add] at hc
  simp only [value,minus_int]
  exact hc

theorem delta_cost (k : ℕ) :
    HasCost (fun z : Item k × Item k => delta z.1 z.2) (deltaPrice k) := by
  have h := (subtract (width k)).comp
    (((content_cost k).comp (HasCost.fst _ _)).pair ((content_cost k).comp (HasCost.snd _ _)))
  simp only [Nat.zero_add] at h
  simp only [delta,minus_int]
  exact h

def multPrice (p : ℕ) := (2*p+2)*2 + (2*p+2)*2 + 16*(2*p+2+1)^3

theorem mul_eq (p : ℕ) (a b : Word p) :
    mul p a b = ((a.setWidth (2*p+2)) * (b.setWidth (2*p+2))).extractLsb' p (p+1) := by
  have hp : p+1 ≤ 2*p+2 := by omega
  have ha : a.toNat < 2^(2*p+2) := a.isLt.trans_le (Nat.pow_le_pow_right (by decide) hp)
  have hb : b.toNat < 2^(2*p+2) := b.isLt.trans_le (Nat.pow_le_pow_right (by decide) hp)
  have hm : a.toNat*b.toNat < 2^(2*p+2) := by
    rw [show 2*p+2 = p+1+(p+1) by omega,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt a.isLt b.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [mul,BitVec.toNat_ofNat,BitVec.extractLsb',BitVec.toNat_mul,
    BitVec.toNat_setWidth,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hm,
    Nat.shiftRight_eq_div_pow]

theorem mul_cost (p : ℕ) :
    HasCost (fun z : Word p × Word p => mul p z.1 z.2) (multPrice p) := by
  have h := zero_extend (p+1) (2*p+2)
  have hm := (BitArithmetic.mul _).comp
    ((h.comp (HasCost.fst _ _)).pair (h.comp (HasCost.snd _ _)))
  simp only [Nat.zero_add] at hm
  simp only [mul_eq]
  exact hm.extract (by omega)

end FourierSchur.SmallProbability

end
end

-- Exterior Power Wire Alt
section

/-! Proposition I.1. Width and the diagonal action on the filled top wedge,
expressed directly on tensor words with a copy label at each site. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped Classical
namespace FourierSchur.ExteriorPowerWire
open Tableaux RectSpec SlotBlocks SiteWidth WordCasimir Finset
variable {k d r : ℕ} {m : Word k r} {f : Word k d → ℂ}

theorem alt_tensor (hf : alt m f) (U : Matrix (Fin d) (Fin d) ℂ) :
    alt m (tensor k U f) := by
  intro g hg y
  have h : slots g f = sign g • f := funext (hf g hg)
  have e := tensor_slots U g f
  rw [h,map_smul] at e
  exact congrFun e.symm y

theorem width (hf : alt m f) : Width r ((vec k d).symm f) := by
  apply (width_iff _ _).mpr
  intro U y i hi
  rw [LinearEquiv.apply_symm_apply]
  by_contra hn
  have h := RectDet.injective (alt_tensor hf U.val) hn
  let A := univ.filter fun a => y a = i
  have inj : Function.Injective (fun a : ↥A => m a.val) := by
    intro a b he
    exact Subtype.ext (h (Prod.ext he (((mem_filter.mp a.property).2).trans
      (mem_filter.mp b.property).2.symm)))
  apply hi.not_ge
  simpa only [count,A,Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective _ inj

def total (i j : Fin d) (f : Word k d → ℂ) (x : Word k d) : ℂ :=
  ∑ p, if x p = i then f (Function.update x p j) else 0

theorem alt_total (hf : alt m f) (i j : Fin d) : alt m (total i j f) := by
  intro g hg y
  rw [total,total,mul_sum]
  apply Fintype.sum_equiv g
  intro p
  rw [← Function.update_comp_eq_of_injective y g.injective,hf g hg]
  simp only [Function.comp_apply,mul_ite,mul_zero]

theorem full_of_alt {a : Word k d} (ha : full m a) (hf : alt m f)
    {x : Word k d} (hx : f x ≠ 0) : full m x :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨RectDet.injective hf hx,Fintype.card_congr (Equiv.ofBijective _ ha)⟩

theorem top (a : Word k d) (ha : full m a) (hf : alt m f) (i j : Fin d) (x : Word k d) :
    total i j f x = if i = j then (r : ℂ) * f x else 0 := by
  by_cases hx : full m x
  · by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      let e : Fin k ≃ Fin r × Fin d := Equiv.ofBijective _ hx
      have h (p : Fin k) : (if x p = i then f (Function.update x p i) else 0) =
          (if (e p).2 = i then f x else 0) := by
        change _ = if x p = i then f x else 0
        by_cases hp : x p = i
        · rw [← hp,Function.update_eq_self]
        · rw [if_neg hp,if_neg hp]
      simp only [total,h]
      rw [Equiv.sum_comp e (fun t => if t.2 = i then f x else 0),Fintype.sum_prod_type]
      simp
    · rw [if_neg hij]
      apply sum_eq_zero
      intro p _
      split
      · rename_i hp
        by_contra hn
        have hs := RectDet.injective hf hn
        obtain ⟨q,hq⟩ := hx.2 (m p,j)
        have hqj : x q = j := congrArg Prod.snd hq
        have hne : q ≠ p := by rintro rfl; exact hij (hp.symm.trans hqj)
        apply hne
        apply hs
        change (m q,Function.update x p j q) = (m p,Function.update x p j p)
        rw [Function.update_of_ne hne,Function.update_self]
        exact hq
      · rfl
  · have h₁ : f x = 0 := by_contra fun hn => hx (full_of_alt ha hf hn)
    have h₂ : total i j f x = 0 := by_contra fun hn => hx (full_of_alt ha (alt_total hf i j) hn)
    simp [h₁,h₂]

end FourierSchur.ExteriorPowerWire

end
end

-- Rect Precision
section

/-! # Lemma 5.2. A single polylogarithmic cost for all non-Fourier operations -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.RectPrecision
open SchurFront (wiringBudget prec)

def fee (N d v : ℕ) (δ : ℝ) :=
  3*wiringBudget N d (δ/8) + HodgeCircuit.cost N d v (δ/8)

def depth (N : ℕ) (δ : ℝ) := Nat.clog 2 ⌈((N:ℝ)+2)/δ⌉₊ + 1

variable {N d v : ℕ} {δ : ℝ}

theorem size (hδ : 0 < δ) (hδ' : δ ≤ 1) (N : ℕ) :
    N+2 ≤ ⌈((N:ℝ)+2)/δ⌉₊ := by
  apply (Nat.cast_le (α:=ℝ)).mp
  refine le_trans ?_ (Nat.le_ceil _)
  rw [le_div_iff₀ hδ]
  push_cast
  exact mul_le_of_le_one_right (by positivity) hδ'

theorem room (hδ : 0 < δ) (hδ' : δ ≤ 1) (N : ℕ) : 2 ≤ depth N δ := by
  have h := Nat.clog_pos (by decide : 1 < 2)
    (show 1 < ⌈((N:ℝ)+2)/δ⌉₊ by have := size hδ hδ' N; omega)
  unfold depth
  omega

theorem widths (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : d ≤ N) :
    Nat.clog 2 (N+1)+1 ≤ depth N δ ∧ Nat.clog 2 (d+N) ≤ depth N δ := by
  have h := size hδ hδ' N
  refine ⟨Nat.add_le_add_right (Nat.clog_mono_right _ (by omega)) _,?_⟩
  apply Nat.clog_le_of_le_pow
  unfold depth
  rw [pow_succ]
  have := Nat.le_pow_clog (by decide : 1 < 2) ⌈((N:ℝ)+2)/δ⌉₊
  omega

theorem precision (hδ : 0 < δ) (hδ' : δ ≤ 1) (N : ℕ) {η : ℝ}
    (hη : δ/16 ≤ η) : prec N η ≤ 8*depth N δ := by
  let m := ⌈((N:ℝ)+2)/δ⌉₊
  have h := Nat.le_ceil (((N:ℝ)+2)/δ)
  have ht : ((N:ℝ)+2)/η ≤ (m:ℝ)*16 := by
    refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ (N:ℝ)+2)
      (show 0 < δ/16 by positivity) hη).trans ?_
    rw [div_div_eq_mul_div]
    exact (show ((N:ℝ)+2)*16/δ = ((N:ℝ)+2)/δ * 16 by ring).trans_le
      (mul_le_mul_of_nonneg_right h (by norm_num))
  have hb : Nat.clog 2 ⌈((N:ℝ)+2)/η⌉₊ ≤ Nat.clog 2 m+4 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have hceil : ⌈((N:ℝ)+2)/η⌉₊ ≤ m*16 := Nat.ceil_le.mpr (by push_cast; exact ht)
    exact hceil.trans (Nat.mul_le_mul_right 16 (Nat.le_pow_clog (by decide) m))
  have hr := room hδ hδ' N
  change 2 ≤ Nat.clog 2 m+1 at hr
  change Nat.clog 2 ⌈((N:ℝ)+2)/η⌉₊+5 ≤ 8*(Nat.clog 2 m+1)
  omega

theorem controlled {p L b : ℕ} (h : ∀ (u : ℕ) (x : ℝ), 2 ≤ x → (u:ℝ) ≤ 8*x →
    (SchurBudget.price u:ℝ) ≤ x^p) (hL : 2 ≤ L) (hb : b ≤ 8*L) :
    CosetFirst.polynomial b ≤ L^p := by
  have he : SchurBudget.price b ≤ L^p := by
    exact_mod_cast h b L (by exact_mod_cast hL) (by exact_mod_cast hb)
  unfold SchurBudget.price at he
  omega

theorem arithmetic {D V W P Q L p : ℕ} (hn : 2 ≤ N) (hL : 2 ≤ L)
    (hd : D ≤ L) (hv : V ≤ L) (hw : W+1 ≤ L) (hp : P ≤ L^p) (hq : Q ≤ L^p) :
    3*(N*D*P + 6*N*D + 2715*N*W + 100000*N*(D+W+1)) +
      (100000000000000*(N+1)*(W+1)^3 + 2*(N*V*Q)) ≤
    1000000000000000 * N * L^(3+p) := by
  have ha : N*L ≤ N*L^3 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  have hb : N*L^3 ≤ N*L^3*L^p := Nat.le_mul_of_pos_right _ (by positivity)
  have hc : N*D*P ≤ N*L^3*L^p :=
    Nat.mul_le_mul ((Nat.mul_le_mul_left _ hd).trans ha) hp
  have he : N*V*Q ≤ N*L^3*L^p :=
    Nat.mul_le_mul ((Nat.mul_le_mul_left _ hv).trans ha) hq
  have hf : (N+1)*(W+1)^3 ≤ (2*N)*L^3 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hw 3)
  rw [pow_add]
  nlinarith only [ha,hb,hc,he,hf,Nat.mul_le_mul_left N hd,Nat.mul_le_mul_left N hw,
    Nat.zero_le N,Nat.zero_le (N*L)]

theorem bound : ∃ C c : ℕ, ∀ N d v : ℕ, 2 ≤ N → d ≤ N → v ≤ N → ∀ δ : ℝ,
    0 < δ → δ ≤ 1 → fee N d v δ ≤ C*N*(Nat.clog 2 ⌈((N:ℝ)+2)/δ⌉₊+1)^c := by
  obtain ⟨p,hp⟩ := SchurBudget.price_controlled
  refine ⟨1000000000000000,3+p,?_⟩
  intro N d v hn hd hv δ hδ hδ'
  obtain ⟨hw,hD⟩ := widths hδ hδ' hd
  have hV := (widths hδ hδ' hv).2
  have h := room hδ hδ' N
  exact arithmetic hn h hD hV hw
    (controlled hp h (precision hδ hδ' N (show δ/16 ≤ δ/8 by linarith)))
    (controlled hp h (precision hδ hδ' N (show δ/16 ≤ δ/8/2 by linarith)))

end FourierSchur.RectPrecision

end
end

-- Schur Variable Front
section

/-! # Physical input through the height-restricted transform at all lengths -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FourierSchur.SchurVariable
open Model GateBounds SchurFront
open scoped Classical
variable {n d : ℕ} {δ g : ℝ}

def padKey (n d : ℕ) : R n d :=
  fun k μ => (CosetPad.sorted (Nat.le_of_lt_succ k.isLt) μ).val

theorem injective (k : Fin (n+1)) : Function.Injective (padKey n d k) := by
  intro μ ν h
  exact CosetPad.sorted_injective (Nat.le_of_lt_succ k.isLt) (Subtype.ext h)

theorem front (hn : 2 ≤ n) (hd : 2 ≤ d) (he : 0 < δ) (he' : δ ≤ 1/10)
    (hf : (short Main.data n d).has g δ) :
    Routed (variableSource hd) (onLabels (padKey n d)) (↑(wiringBudget n d δ)+g) (δ+δ) := by
  have h : Routed (variableSource hd) (onImages (padKey n d)) (wiringBudget n d δ) δ :=
    (wiring n d hn hd δ he he').routed
  exact h.trans (execute _ injective hf he.le)

end FourierSchur.SchurVariable

end
end

-- Rect FJ Image
section

/-! # Lemma 5.2. Rendering the joint Fourier image on the exact rectangle registers -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open scoped Classical
namespace FourierSchur.RectFJ
open Model NandCompiler Tableaux RectRegisters
open SchurFront SchurControl
open BitCircuit (code)
variable {n d v : ℕ}

abbrev Spectra (k d : ℕ) := Coset.Sorted k (Fin d) → Coset.Spectrum (SYT (k:=k))

def render (d : ℕ) (k : Fin (n+1)) : Spectra k.val d →ₗ[ℂ] Space (B n d) where
  toFun x := ∑ μ : Coset.Sorted k.val (Fin d), ∑ L : FourierLabel k.val,
    x μ L.1 L.2.1 L.2.2 • ket (fj k μ.val L.2.1 L.2.2)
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

theorem column (k : Fin (n+1)) (l : SchurLabel k.val d) :
    render d k (CosetJoint.joint l) = image k l := by
  change (∑ μ : Coset.Sorted k.val (Fin d), ∑ L : FourierLabel k.val,
    CosetJoint.joint l μ L.1 L.2.1 L.2.2 • ket (fj k μ.val L.2.1 L.2.2)) = _
  unfold image
  rw [Finset.sum_eq_single (SchurBasis.μ l.2.1)]
  · simp only [CosetJoint.joint,if_true,Fintype.sum_sigma]
    rw [Finset.sum_eq_single l.1]
    · rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.sum_eq_single l.2.2]
      · simp [Coset.column,SchurBasis.coeff]
      · intro Y _ hy
        simp [Coset.column,hy]
      · simp
    · intro t _ ht
      simp [Coset.column,ht]
    · simp
  · intro μ _ hμ
    simp [CosetJoint.joint,hμ]
  · simp

theorem expand_dst (α : Branch n d v → ℂ) :
    (∑ i, α i • dst i) = ∑ k : Fin (n+1), render d k (CosetJoint.image (words α k)) := by
  rw [show (∑ i, α i • dst i) = _ from expand α image]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [words,synthesis,CosetJoint.superposition,map_sum]
  simp only [map_smul,column]

def output (α : Branch n d v → ℂ) :=
  store (fun k : Fin (n+1) => code k)
    (fun k => store (fun μ => code (contents n d k μ)) (SchurVariableSlice.dst k (words α k)))

theorem render_output (α : Branch n d v → ℂ) :
    (∑ i, α i • dst i) = output α := by
  rw [expand_dst]
  simp only [output,store,SchurVariableSlice.dst,map_sum,map_smul,
    ShuffleLift.slot_ket,GridFlagAux.pack_turn]
  rfl

theorem norm_dst (α : Branch n d v → ℂ) :
    ‖∑ i, α i • dst i‖^2 = ∑ i, ‖α i‖^2 := by
  rw [render_output,output,energy _ BitCircuit.Encoding.inj,← words_norm α]
  apply Finset.sum_congr rfl
  intro k _
  have hf : Function.Injective (fun μ => code (contents n d k μ)) :=
    BitCircuit.Encoding.inj.comp (contents_injective k)
  rw [energy _ hf,← SchurCode.load_norm_sq (SchurCode.code k.val d).input,
    ← SchurVariableSlice.norm_sq k (words α k)]
  apply Finset.sum_congr rfl
  intro μ _
  exact congrArg (fun x : ℝ => x^2) (norm_eq _ _ (valid k (amplitudes α k) (support α k) μ)).symm

theorem source_amplitudes (hd : 2 ≤ d) (α : UnitVec n d v) :
    variableSource hd (input α) = ∑ i, α.val i • src hd i :=
  (expand_src hd α.val).symm

theorem target_amplitudes (α : UnitVec n d v) :
    SchurVariable.onLabels (contents n d) (input α) = ∑ i, α.val i • dst i := by
  rw [expand_dst]
  rfl

end FourierSchur.RectFJ

end
end

-- Tensor Call Joint
section

/-! # Lemma 3.3. Physical action on arbitrary joint amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.TensorCall
open Model Matrix
open SchurFront (variableSource)
open scoped Classical

variable {I : Type} [Fintype I] {l a t : ℕ} {P : I → Mat a → Prop} {B δ : ℝ}

/-- No conditional normalization of the amplitude array is required. -/
structure Joint (l a : ℕ) (I : Type) [Fintype I] (P : I → Mat a → Prop) where
  U : I → Mat a
  x : I → Raw l a
  norm : ∑ i, ∑ k, ∑ y, ‖x i k y‖^2 = 1
  promise : ∀ i, x i ≠ 0 → P i (U i)
  unitary : ∀ i, x i ≠ 0 → U i ∈ unitaryGroup (Fin a) ℂ

def disintegrate (z : Joint l a I P) : Data l a I P :=
  Data.ofUnitary z.U (fun i => weight (z.x i)) (by simp only [weight_sq,z.norm])
    (fun i => normalize (z.x i)) (fun i hi => z.promise i ((weight_zero _).not.mp hi))
    (fun i hi => z.unitary i ((weight_zero _).not.mp hi))

theorem joint_input (ha : 2 ≤ a) (p : I → Bits t) (z : Joint l a I P) :
    controlled p (variableSource ha ∘ (disintegrate z).src) (disintegrate z).weight =
      physical ha p z.x :=
  assemble ha p _ _ _ fun i => factor (z.x i)

theorem joint_output (ha : 2 ≤ a) (p : I → Bits t) (z : Joint l a I P) :
    controlled p (variableSource ha ∘ (disintegrate z).dst) (disintegrate z).weight =
      physical ha p (transform z.U z.x) := by
  refine assemble ha p _ _ _ fun i => ?_
  rw [transform_factor]
  have hf : (fun j => (disintegrate z).weight j • ((disintegrate z).src j).val) = z.x :=
    funext fun j => factor (z.x j)
  rw [hf]
  rfl

theorem source_norm (ha : 2 ≤ a) (x : SchurFront.VariableInput l a) :
    ‖variableSource ha x‖^2 = 1 := by
  have h := congrArg (fun t : ℝ => t^2)
    (ShuffleLift.norm_basis _ (RectFJ.word_injective (n:=l) ha) (fun i => x.val i.1 i.2))
  simp only [Fintype.sum_sigma,PiLp.norm_sq_eq_of_L2] at h
  rw [PiLp.norm_sq_eq_of_L2]
  exact h.trans x.property

theorem normal (ha : 2 ≤ a) (p : I → Bits t) (hp : Function.Injective p)
    (z : Joint l a I P) :
    ‖physical ha p z.x‖ = 1 ∧ ‖physical ha p (transform z.U z.x)‖ = 1 := by
  rw [← joint_input ha p z,← joint_output ha p z]
  constructor <;> apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <;>
    rw [one_pow,controlled_norm p hp] <;>
    simp only [Function.comp_apply,source_norm,mul_one,(disintegrate z).norm]

theorem arbitrary (ha : 2 ≤ a) (p : I → Bits t)
    (h : RoutedBoth
      (fun w : Data l a I P => controlled p (variableSource ha ∘ w.src) w.weight)
      (fun w => controlled p (variableSource ha ∘ w.dst) w.weight) B δ) :
    RoutedBoth (fun z : Joint l a I P => physical ha p z.x)
      (fun z => physical ha p (transform z.U z.x)) B δ := by
  obtain ⟨N,hx,hy,c,hc,he⟩ := h
  refine ⟨N,hx,hy,c,hc,fun z => ?_⟩
  simp only [← joint_input ha p z,← joint_output ha p z]
  exact he (disintegrate z)

end FourierSchur.TensorCall

end
end

-- Small Cycle Circuit
section

/-! A.7. Binary retained digits and the entire cycle in a single bank of
temporary wires, including the inverse with the same phase convention. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.SmallCycleControl
open Tableaux SmallFourier SmallYoung Model Control
open scoped Classical
variable {k : ℕ}

theorem chain (p : ℕ) (i : Digit k) :
    ∃ c : Circuit (wires k + budget k p), c.length ≤ (k-i.val)*budget k p ∧
      ∀ z : Amps k, ‖run c (clean _ _ (joint z)) -
        clean _ _ (joint (partialAction i z))‖ ≤
          ((k-i.val:ℕ):ℝ) * ((2:ℝ)^p)⁻¹ * ‖joint z‖ := by
  induction i using Fin.reverseInduction with
  | last =>
    refine ⟨[],Nat.zero_le _,fun z => ?_⟩
    rw [start_action]
    change ‖clean _ (budget k p) (joint z) - clean _ _ (joint z)‖ ≤ _
    rw [sub_self,norm_zero]
    positivity
  | cast i ih =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := single i p
    have hk : k - i.castSucc.val = k - i.succ.val + 1 := by
      change k - i.val = k - (i.val+1) + 1
      omega
    refine ⟨a++b,?_,fun z => ?_⟩
    · rw [List.length_append,hk,add_mul,one_mul]
      exact Nat.add_le_add ha hb
    rw [run_append]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (run b (clean _ _ (joint (partialAction i.succ z)))) _).trans ?_
    rw [← map_sub,LinearIsometryEquiv.norm_map,hk,Nat.cast_add,Nat.cast_one,
      add_mul,add_mul,one_mul]
    have ht := eb (partialAction i.succ z)
    rw [advance_action,partial_norm] at ht
    exact add_le_add (ea z) ht

def cycled (z : Amps k) : Amps k := fun d => action (cycle d) (z d)

theorem cycle_circuit (k p : ℕ) :
    ∃ c : Circuit (wires k + budget k p), c.length ≤ k * budget k p ∧
      (∀ z : Amps k, ‖run c (clean _ _ (joint z)) -
        clean _ _ (joint (cycled z))‖ ≤ k * ((2:ℝ)^p)⁻¹ * ‖joint z‖) ∧
      (∀ z : Amps k, ‖run (dagger c) (clean _ _ (joint (cycled z))) -
        clean _ _ (joint z)‖ ≤ k * ((2:ℝ)^p)⁻¹ * ‖joint z‖) := by
  obtain ⟨c,hc,h⟩ := chain p (0 : Digit k)
  have he (z : Amps k) : ‖run c (clean _ _ (joint z)) -
      clean _ _ (joint (cycled z))‖ ≤ k * ((2:ℝ)^p)⁻¹ * ‖joint z‖ := by
    have ht := h z
    rw [finish_action,Fin.val_zero,Nat.sub_zero] at ht
    exact ht
  refine ⟨c,by simpa using hc,he,fun z => ?_⟩
  rw [run_dagger,← (run c).norm_map (_ - _),map_sub,LinearIsometryEquiv.apply_symm_apply,
    norm_sub_rev]
  exact he z

theorem layer_circuit (k p : ℕ) :
    ∃ c : Circuit (wires k + budget k p), c.length ≤ k * budget k p ∧
      ∀ x : Perm (k+1) → ℂ,
        ‖run c (clean _ _ (joint (fun d => branch (source x d)))) -
          clean _ _ (joint (prepare x))‖ ≤
          k * ((2:ℝ)^p)⁻¹ * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Perm (k+1)))‖ := by
  obtain ⟨c,hc,he,_⟩ := cycle_circuit k p
  refine ⟨c,hc,fun x => ?_⟩
  let z : Amps k := fun d => branch (source x d)
  have hn : ‖joint z‖ = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Perm (k+1)))‖ := by
    rw [← partial_norm 0,finish_action]
    change ‖joint (prepare x)‖ = _
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [energy_eq,prepare_norm,EuclideanSpace.norm_sq_eq]
  rw [← hn]
  exact he z

end FourierSchur.SmallCycleControl

end
end

-- Tensor Compress
section

/-! # Section 8. Two physical shuffles for simultaneous row compression -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FourierSchur.TensorCompress
open Model BitCircuit NandCompiler Coset TensorBundle TensorReframe
open scoped Classical
variable {l a : ℕ}

def routing (A : Type) [Encoding A] (l a : ℕ) :=
  price A l a + TensorStable.cost l a + 1000000000000 * a^2 * (Nat.clog 2 a + 1)^3

theorem circuit (A : Type) [Encoding A] (ha : 2 ≤ a) (hl : l ≤ a^2) :
    Reach (fun p : (A × Data l a) × RowWord l a => ket (code p))
      (fun p => ket (code (p.1.1,scatter p.1.2 p.2))) (routing A l a) := by
  apply (stable A l a).trans
  let z := fun p : (A × Data l a) × RowWord l a => TensorStable.undo (p.2,p.1.2)
  exact hold (x:=z) (y:=fun p => scatter p.1.2 p.2) (fun p => p.1.1)
    ((TensorPairWire.pair l a ha hl).reindex z)

variable {A X I : Type} [Encoding A] [Fintype I] {δ : ℝ}
  (q : I → A) (m : I → Tags l a) (f : X → I → Data l a → ℂ)

theorem route (ha : 2 ≤ a) (hl : l ≤ a^2) :
    Reach (TensorTwo.middle q m f) (TensorTwo.rotated q m f) (routing A l a) := by
  obtain ⟨N,hx,hy,h₁,h₂,c,hc,h⟩ := circuit A ha hl
  have hr (i : I) (y : Data l a) (w : RowWord l a) :
      run c (ReachPad hx (ket (code ((q i,y),w)))) =
        ReachPad hy (ket (code (q i,scatter y w))) := h ((q i,y),w)
  refine ⟨N,hx,hy,h₁,h₂,c,hc,fun x => ?_⟩
  simp only [TensorTwo.middle,TensorTwo.rotated,map_sum,map_smul,hr]

def cost (A : Type) [Encoding A] (l a : ℕ) (δ : ℝ) :=
  MultisetShuffle.budget l (a+1) δ + routing A l a + MultisetShuffle.budget l ((a+1)*a) δ

theorem compress (hq : Function.Injective q) (ha : 2 ≤ a) (hl : l ≤ a^2)
    (he : 0 < δ) (he' : δ ≤ 1/10) (hn : ∀ x, ∑ i, ∑ y, ‖f x i y‖^2 ≤ 1)
    (hf : ∀ x i, TensorFiber.Fixed (m i) (f x i)) :
    RoutedBoth (TensorTwo.start q m f) (TensorTwo.target q m f) (cost A l a δ) (δ+δ) := by
  have a₁ := TensorTwo.first q m f hq ha he he' hn
  have a₂ := (route q m f ha hl).close.routed
  have a₃ := TensorTwo.second q m f hq ha he he' hn hf
  simpa only [cost,Nat.cast_add,add_zero] using ((a₁.trans a₂).trans a₃).both

end FourierSchur.TensorCompress

end
end

-- Tensor Payload
section

/-! # Section 8. Conversion from sorted joint symbols to occupation numbers -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FourierSchur.TensorPayload
open Model BitCircuit NandCompiler TensorPad TensorBundle
open TensorCall (header rows)
open SchurFront (VariableInput)
open TensorRows (flat counts)
open scoped Classical
variable {l a : ℕ} [NeZero l] [NeZero a]

def source (ha : 2 ≤ a) (t : T l a) (μ : Pairs l a) : TensorRows.Source l a :=
  (t.val.1,rows ha t.val,val ∘ μ.val)

def coeff (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a) (μ : Pairs l a) :=
  TensorFiber.compress row val (tag ha t) (f x t) μ

def registers (ha : 2 ≤ a) (x : VariableInput l a) :=
  ∑ t : T l a, ∑ μ : Pairs l a, coeff ha x t μ •
    ket (code (header t.val,source ha t μ))

def numbers (ha : 2 ≤ a) (x : VariableInput l a) :=
  ∑ t : T l a, ∑ μ : Pairs l a, coeff ha x t μ •
    ket (code (header t.val,flat (counts (source ha t μ))))

abbrev Support (l a : ℕ) [NeZero a] (ha : 2 ≤ a) :=
  {p : T l a × Pairs l a // ∃ x : VariableInput l a, coeff ha x p.1 p.2 ≠ 0}

theorem valid (ha : 2 ≤ a) (s : Support l a ha) :
    row ∘ s.val.2.val = (tag ha s.val.1).val ∧ TensorRows.Valid (source ha s.val.1 s.val.2) := by
  obtain ⟨x,hx⟩ := s.property
  exact support ha x s.val.1 s.val.2 hx

theorem lift {B M N : ℕ} (ha : 2 ≤ a) (u : T l a → Pairs l a → Space M)
    (v : T l a → Pairs l a → Space N)
    (h : Reach (fun s : Support l a ha => u s.val.1 s.val.2)
      (fun s => v s.val.1 s.val.2) B) :
    Reach (fun x => ∑ t, ∑ μ, coeff ha x t μ • u t μ)
      (fun x => ∑ t, ∑ μ, coeff ha x t μ • v t μ) B := by
  obtain ⟨w,hx,hy,h₁,h₂,c,hc,e⟩ := h
  refine ⟨w,hx,hy,h₁,h₂,c,hc,fun x => ?_⟩
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun μ _ => ?_
  by_cases hz : coeff ha x t μ = 0
  · rw [hz,zero_smul,zero_smul]
  exact congrArg (coeff ha x t μ • ·) (e ⟨(t,μ),x,hz⟩)

theorem count (ha : 2 ≤ a) (hl : l ≤ a^2) :
    Reach (registers (l:=l) ha) (numbers ha) (600*TensorRows.budget a) := by
  refine lift ha (fun t μ => ket (code (header t.val,source ha t μ)))
    (fun t μ => ket (code (header t.val,flat (counts (source ha t μ))))) ?_
  let u := fun s : Support l a ha => source ha s.val.1 s.val.2
  exact TensorReframe.hold (x:=u) (y:=fun s => flat (counts (u s)))
    (fun s => header s.val.1.val) (TensorRows.clean ha hl u (fun s => (valid ha s).2))

end FourierSchur.TensorPayload

end
end

-- Refinement Pad Src
section

/-! # Lemma 3.1. The padded decoder input in physical coordinates -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RefinementPad
open Tableaux

variable {k n d : ℕ} {s : Shape k}

theorem mu_eq (h : k ≤ n) (G : SSYT s d) :
    SchurBasis.μ (ssyt h G) = CosetPad.sorted h (SchurBasis.μ G) :=
  Subtype.ext (letters_eq h G)

theorem src_eq (h : k ≤ n) (l : SchurLabel k d) :
    DecodePhysical.src (SchurPadLabel.extend h l) =
      ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2.1).coeff T : ℂ) •
        SchurBack.physical (CosetPad.sorted h (SchurBasis.μ l.2.1))
          (SchurPadLabel.pair h ⟨l.1,T,l.2.2⟩) := by
  rw [← mu_eq]
  exact vector_complex h l.2.1 (Canonical.vectors l.1 l.2.1)
    (Canonical.vectors _ (ssyt h l.2.1))
    (fun U => SchurBack.physical (SchurBasis.μ (ssyt h l.2.1))
      ⟨shape h l.1,U,syt h l.2.2⟩)

end FourierSchur.RefinementPad

end
end

-- Schur Pad Bill
section

/-! Section 3.1. Bound both exact conversions and the padded decoder
with one budget for the coherent-length register. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.SchurPadBack
open Model NandCompiler BitCircuit GateBounds Control
open Tableaux hiding width
open SchurTrim (Label)
open ShuffleLift (slot slot_ket)
open GridFlagAux (pack_turn turn)
open SchurPadLabel (extend)
variable {n k d B K : ℕ} {δ : ℝ}

open SchurPad (routePrice)

def budget (n d K : ℕ) :=
  routePrice n d + SchurBack.budget n (d+n) K + SchurTrim.budget n d

theorem route_le (hn : 2 ≤ n) (d : ℕ) :
    routePrice n d ≤ SchurTrim.budget n d := by
  refine le_trans (b:=10000000*(n*SchurTrim.size n d)) ?_
    (Nat.mul_le_mul_left _ (SchurTrim.linear_le n d))
  unfold routePrice
  rw [SchurPad.width_port]
  unfold SchurPad.scanPrice SchurPad.frameBill SchurPad.fee LabelConversion.digits
    SchurTrim.size bits
  have hb := Nat.le_mul_of_pos_left (Nat.clog 2 (n+1)) (show 0 < n by omega)
  linarith only [hn,hb,Nat.zero_le (n*Nat.clog 2 d),Nat.zero_le (n*Nat.clog 2 n),
    Nat.zero_le (n*Nat.clog 2 (d+n)),Nat.zero_le (Nat.clog 2 (n+1))]

theorem alphabet (n : ℕ) (hd : 2 ≤ d) :
    Nat.clog 2 (d+n) ≤ 8*Nat.clog 2 d*(Nat.clog 2 n+1) :=
  le_trans (b:=SchurTrim.size n d) (by unfold SchurTrim.size bits; omega)
    (SchurTrim.size_le n d hd)

theorem budget_le (hn : 2 ≤ n) (hd : 2 ≤ d) (K : ℕ) :
    budget n d K ≤ 50000000000*n*Nat.clog 2 d*(Nat.clog 2 n + 1)^4 + 4*K := by
  have h₁ := SchurBack.budget_le hn (show 2 ≤ d+n by omega) K
  have h₂ := SchurTrim.budget_le hn hd
  have h₃ := Nat.mul_le_mul_right ((Nat.clog 2 n + 1)^3)
    (Nat.mul_le_mul_left (5000000000*n) (alphabet n hd))
  have h₄ := Nat.mul_le_mul_left (1000000000*n*Nat.clog 2 d)
    (Nat.pow_le_pow_right (show 0 < Nat.clog 2 n + 1 by omega) (show 3 ≤ 4 by decide))
  unfold budget
  linarith only [route_le hn d,h₁,h₂,h₃,h₄,Nat.zero_le (SchurTrim.budget n d)]

end FourierSchur.SchurPadBack

end
end

-- Schur Pad Control
section

/-! Lemma 3.1. Use the same capacity-n decoder on a superposition of
all the lengths, including zero and one. Its error does not grow with
the number of lengths. -/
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

abbrev D (n d : ℕ) := DecodePhysical.W n (d+n)
abbrev T (n : ℕ) := width (Fin (n+1))

def amp (a : VariableInput n d) (x : Label n d) :=
  Canonical.transform (a.val x.1) x.2

def padded (x : Label n d) : SchurLabel n (d+n) :=
  extend (Nat.le_of_lt_succ x.1.isLt) x.2

def reg (x : Label n d) : Bits (T n) := code x.1

def controlled (f : SchurLabel n (d+n) → Space (D n d)) (a : VariableInput n d) :=
  ∑ x : Label n d, amp a x • slot (turn (flat (T n) (D n d))) (reg x) (f (padded x))

theorem extend_injective (h : k ≤ n) :
    Function.Injective (extend (d:=d) h) := by
  rintro ⟨s,G,P⟩ ⟨s',G',P'⟩ e
  have es : s = s' := RefinementPad.shape_injective h (congrArg Sigma.fst e)
  subst s'
  have e' : (RefinementPad.ssyt h G,RefinementPad.syt h P) =
      (RefinementPad.ssyt h G',RefinementPad.syt h P') := eq_of_heq (Sigma.mk.inj e).2
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e'
  rw [RefinementPad.ssyt_injective h s d e₁,RefinementPad.syt_injective h s e₂]

theorem tagged_injective (n d : ℕ) :
    Function.Injective (fun x : Label n d => (reg x,padded x)) := by
  rintro ⟨i,l⟩ ⟨j,m⟩ e
  have e' : i = j := Encoding.inj (Prod.mk.inj e).1
  subst j
  have el : l = m := extend_injective (Nat.le_of_lt_succ i.isLt) (Prod.mk.inj e).2
  rw [el]

theorem norm_amp (a : VariableInput n d) :
    ‖WithLp.toLp 2 (amp a)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_sigma,one_pow]
  refine Eq.trans ?_ a.property
  apply Finset.sum_congr rfl
  intro i _
  apply Complex.ofReal_injective
  simpa only [Coset.ip,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow,amp]
    using Canonical.inner (a.val i) (a.val i)

theorem decoded (hδ : 0 ≤ δ) (hp : DecodePhysical.Decoded n (d+n) B δ) :
    Close (controlled (n:=n) (d:=d) DecodePhysical.src)
      (controlled DecodePhysical.dst) B δ := by
  obtain ⟨u,hu,c,hc,_,he⟩ := hp
  let e := turn (flat (T n) (D n d+u))
  have h := Nat.le_add_right (D n d) u
  have hh := Nat.add_le_add_left h (T n)
  refine ⟨_,hh,hh,by omega,by omega,place e c,by rw [place_length]; exact hc,?_⟩
  intro a
  have h₁ (ψ : SchurLabel n (d+n) → ℂ) :
      ‖run c (∑ i, ψ i • clean _ u (DecodePhysical.src i)) -
        ∑ i, ψ i • clean _ u (DecodePhysical.dst i)‖ ≤ δ * ‖WithLp.toLp 2 ψ‖ := by
    simpa only [map_sum,map_smul] using (he ψ).1
  have hc' := DecodeControl.lifted e c _ _ hδ h₁ reg padded (tagged_injective n d) (amp a)
  rw [norm_amp,mul_one] at hc'
  have h₂ (x : Label n d) (v : Space (D n d)) :
      ReachPad hh (slot (turn (flat (T n) (D n d))) (reg x) v) =
        slot e (reg x) (clean _ u v) := by
    rw [Reach.pad_front (Nat.le_add_right (D n d) u),ReachPad_add]
  simp only [controlled,map_sum,map_smul,h₂]
  simpa only [map_sum,map_smul] using hc'

def plain (a : VariableInput n d) :=
  ∑ x : Label n d, amp a x •
    ket (join (reg x) ((SchurCode.code n (d+n)).output (padded x)))

theorem drop (n d : ℕ) :
    Reach (controlled (n:=n) (d:=d) DecodePhysical.dst) plain (DecodeBridge.gap n (d+n)) := by
  let h := SchurBack.fits n (d+n)
  have he := SchurBack.width_eq n (d+n)
  have hg : D n d ≤ (SchurCode.code n (d+n)).wires + DecodeBridge.gap n (d+n) := he.ge
  refine ⟨T n + D n d,le_rfl,Nat.add_le_add_left h _,Nat.le_add_right _ _,
    by rw [Nat.add_assoc]; exact Nat.add_le_add_left hg _,[],Nat.zero_le _,?_⟩
  intro a
  rw [ReachPad_self]
  change controlled DecodePhysical.dst a = _
  have key (x : Label n d) :
      ReachPad (Nat.add_le_add_left h (T n))
        (ket (join (reg x) ((SchurCode.code n (d+n)).output (padded x)))) =
        slot (turn (flat (T n) (D n d))) (reg x) (DecodePhysical.dst (padded x)) := by
    have hk : ReachPad h (ket ((SchurCode.code n (d+n)).output (padded x))) =
        DecodePhysical.dst (padded x) := by
      rw [ReachPad_ket]
      exact congrArg ket (SchurBack.padded_zeros he ((SchurCode.code n (d+n)).output (padded x))).symm
    have h' := Reach.pad_front h (reg x) (ket ((SchurCode.code n (d+n)).output (padded x)))
    rw [hk,slot_ket,pack_turn] at h'
    exact h'
  rw [plain,map_sum,controlled]
  exact Finset.sum_congr rfl fun x _ => by rw [map_smul,key]

end FourierSchur.SchurPadBack

end
end

-- Schur Reduction
section

/-! # Algorithm 4.1 on the wires of Theorem 1.1 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FourierSchur.SchurReduction
open scoped Classical
open Model Tableaux GateBounds SchurMiddle
variable {n d K : ℕ} {g δ : ℝ}

theorem composition (hn : 2 ≤ n) (hd : 2 ≤ d) (he : 0 < δ) (he' : δ ≤ 1/10)
    (hp : RefineCode.Prepared n d K δ) (hf : (short Main.data n d).has g δ) :
    Routed (fun a : UnitInput n d => load (SchurCode.code n d).input a.val)
      (fun a => load (SchurCode.code n d).output (Canonical.transform a.val))
      (↑(SchurFront.budget n d δ) + g + ↑(SchurBack.budget n d K)) (δ+δ+δ) := by
  have h₁ : Routed (fun a : UnitInput n d => load (SchurCode.code n d).input a.val)
      input (SchurFront.budget n d δ) δ :=
    (SchurFront.front n d hn hd δ he he').routed
  have h₂ := SchurMiddle.execute hf he.le
  have h₃ : Routed (@output n d)
      (fun a => load (SchurCode.code n d).output (Canonical.transform a.val))
      (SchurBack.budget n d K) δ :=
    (SchurBack.back hn hd he.le hp).routed
  exact (h₁.trans h₂).trans h₃

theorem physical (hn : 2 ≤ n) (hd : 2 ≤ d) (he : 0 < δ) (he' : δ ≤ 1/10)
    (hp : RefineCode.Prepared n d K δ) (hf : (short Main.data n d).has g δ) :
    (schur Main.data n d).both (↑(SchurFront.budget n d δ) + g + ↑(SchurBack.budget n d K))
      (δ+δ+δ) := by
  obtain ⟨a,c,hc,he⟩ := (composition hn hd he he' hp hf).extract
  apply GateBounds.reverse
  refine ⟨a,c,hc,?_⟩
  rintro _ _ ⟨x,hx,hy⟩ hu
  subst_vars
  have h := he ⟨x,hu⟩
  rw [← show (fun l => ∑ i, (schurEntry (YoungForm.young n)
      (fun {_} => Canonical.vectors _) l i : ℂ) * x i) = Canonical.transform x from
      funext (Canonical.coefficients x)] at h
  exact h

theorem precision {η : ℝ} (hp : RefineCode.Prepared n d K η) (h : η ≤ δ) :
    RefineCode.Prepared n d K δ := by
  obtain ⟨a,ha,c,hc,hv⟩ := hp
  exact ⟨a,ha,c,hc,fun ψ => (hv ψ).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩

theorem cost (hn : 2 ≤ n) (hd : 2 ≤ d) (he : 0 < δ) (he' : δ ≤ 1/10)
    (hp : RefineCode.Prepared n d K (δ/3)) (hf : (short Main.data n d).has g (δ/3))
    {b : ℝ} (hb : ((SchurFront.budget n d (δ/3) +
      5000000000*n*Nat.clog 2 d*(Nat.clog 2 n + 1)^3 + 4*K : ℕ):ℝ) ≤ b) :
    (schur Main.data n d).both (g+b) δ := by
  obtain ⟨a,c,hc,he⟩ := physical hn hd (by positivity) (by linarith) hp hf
  have hx := Nat.cast_le (α:=ℝ) |>.mpr (SchurBack.budget_le hn hd K)
  rw [Nat.cast_add,Nat.cast_add] at hb
  rw [Nat.cast_add] at hx
  rw [show δ/3 + δ/3 + δ/3 = δ by ring] at he
  exact ⟨a,c,hc.trans (by linarith),he⟩

end FourierSchur.SchurReduction

end
end

-- TM Search
section

/-! # A.6. Polynomial-time candidate selection and table compression

The first accepted word is selected in the given order. An empty list of
accepted words yields the empty circuit. The address set for compression
is finite and independent of the input precision.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FourierSchur.TMSearch
open Model Model.Generation Library SKCompiler TMList TMNet EffectiveLibraryBits

theorem fast_check (n : ℕ) (hn : n ≤ 3) {G : Alphabet}
    (Y : Access) (hy : Reliable G Y) (hp : SKInput.Supplied G Y) (t : ℕ) :
    Fast (fun z : (List Bool × Numerators n) × W G n =>
      TMNet.check (source Y n) z.1.1.length t z.1.2 z.2) := by
  have h := fast_id (α := (List Bool × Numerators n) × W G n)
  have he := (TMEval.fast_eval n hn Y hy hp).comp (h.fst.fst.pair h.snd)
  unfold TMNet.check TMNet.out
  have hc := (fast_close n t).comp (he.pair h.fst.snd)
  exact hc

theorem fast_find (n : ℕ) (hn : n ≤ 3) {G : Alphabet}
    (Y : Access) (hy : Reliable G Y) (hp : SKInput.Supplied G Y) (t : ℕ) :
    Fast (fun z : List Bool × Numerators n × Book G n =>
      TMNet.find (source Y n) z.1.length t z.2.1 z.2.2) := by
  have h := fast_id (α := List Bool × Numerators n × Book G n)
  have hc := (fast_filter (fast_check n hn Y hy hp t)).comp
    ((h.fst.pair h.snd.fst).pair h.snd.snd)
  exact (fast_get (Rows.mk [] : W G n)).comp (hc.pair (fast_const []))

theorem fast_squeeze (n : ℕ) (hn : n ≤ 3) {G : Alphabet}
    (Y : Access) (hy : Reliable G Y) (hp : SKInput.Supplied G Y) :
    Fast (fun z : List Bool × Book G n =>
      TMNet.squeeze (source Y n) z.1.length z.2) := by
  have h := fast_id (α := List Bool × Book G n)
  have hk := h.fst.append (fast_const (List.replicate 32 false))
  have he := (TMEval.fast_eval n hn Y hy hp).comp (hk.pair (fast_const (Rows.mk [])))
  unfold TMNet.squeeze
  apply fast_entries
  intro a
  have hf := (fast_find n hn Y hy hp 3).comp
    (hk.pair (((fast_encode a).comp he).pair h.snd))
  simpa only [List.length_append,List.length_replicate,List.map_nil] using hf

end FourierSchur.TMSearch

end
end

-- TM Adjoint
section

/-!
# Uniform generation of inverse circuits and concatenations

The inverse generator calls the forward printer once at the original
precision. It splits its output into escaped records, reverses that list,
and takes the conjugate transpose of each local numerator matrix. The
width and all active addresses survive unchanged. Neither routine needs
the output length as an input to its machine.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMAdjoint
open Computability Model Model.Generation EffectiveLibraryTime EffectiveLibraryBits
open TMList TMAdjointGate SKInput
open Polynomial (X eval_X)
variable {n : ℕ} {ι : Type}

def packet (s : Slot n) (p : ℕ) : Entry := ⟨n,s.g,s.read p⟩

def rows (L : List (Slot n)) (p : ℕ) : ℕ × Rows Entry :=
  (n,Rows.mk (L.map fun s => packet s p))

theorem code_rows (L : List (Slot n)) (p : ℕ) :
    code (n,Rows.mk (L.map fun s => s.tape p)) = code (rows L p) := by
  change pack (code n) (store code (L.map _)) = pack (code n) (store code (L.map _))
  rw [store_map,store_map]
  rfl

def invert (z : ℕ × Rows Entry) := unsigned z.1 ++ (z.2.vals.reverse.map output).flatten

theorem fast_invert : Fast invert := by
  have h := fast_id (α:=ℕ × Rows Entry)
  have hr := TMWord.fast_reverse.comp h.snd
  have hb := TMList.fast_concat.comp ((TMWord.fast_map_each fast_output).comp hr)
  exact TMPlaceCore.cat (TMPlaceCore.fast_unsigned.comp h.fst) hb

theorem writes_inverse {w : ι → ℕ} {x : ι → Tape} {N : ι → ℕ}
    (L : ∀ i, List (Slot (N i))) (p : ι → ℕ)
    (h : Writes w x (fun i => description (L i) (p i))) :
    Writes w x (fun i => invert (rows (L i) (p i))) := by
  have hi := TMParse.split_writes L p h
  have ht : Writes w x (fun i => code (rows (L i) (p i))) :=
    writes_congr hi (fun i => code_rows _ _)
  exact fast_invert.apply (u:=fun i => rows (L i) (p i)) ht

theorem records (L : List (Slot n)) (p : ℕ) :
    List.Forall₂ (Describes p) (L.map (fun s => s.g.dagger))
      (L.map (fun s => output (packet s p))) := by
  induction L with
  | nil => exact .nil
  | cons s l ih => exact .cons ⟨adjoint (s.read p),(s.acc p).symm,rfl⟩ ih

theorem inverse_records (L : List (Slot n)) (p : ℕ) :
    ∃ ts : List Tape, List.Forall₂ (Describes p) (dagger (L.map Slot.g)) ts ∧
      invert (rows L p) = unsigned n ++ ts.flatten := by
  refine ⟨L.reverse.map (fun s => output (packet s p)),?_,?_⟩
  · rw [dagger,← List.map_reverse,List.map_map]
    exact records L.reverse p
  · simp only [invert,rows,← List.map_reverse,List.map_map,Function.comp_def]

variable {params : Encoding ι Bool} {width : ι → ℕ} {C D : ∀ i, Circuit (width i)}

theorem uniform_dagger (h : Generation.Uniform params width C) :
    Generation.Uniform params width (fun i => dagger (C i)) := by
  obtain ⟨L,hL,hw⟩ := SKInput.input C h
  apply (uniform_iff _ _).mpr
  have he : charge params (fun i => dagger (C i)) = charge params C := by
    funext t
    rw [charge,charge,dagger_cost]
  refine ⟨fun t => invert (rows (L t.1) t.2),?_,?_⟩
  · rw [he]
    exact writes_inverse (N:=fun t : ι × ℕ => width t.1) (fun t => L t.1) Prod.snd hw
  · intro t
    simpa only [describes,hL] using inverse_records (L t.1) t.2

theorem involutive (L : Circuit n) : dagger (dagger L) = L := by
  have he : Gate.dagger ∘ Gate.dagger = (id : Gate n → Gate n) := by
    funext g
    rfl
  rw [dagger,dagger,← List.map_reverse,List.reverse_reverse,List.map_map,he,List.map_id]

theorem uniform_dagger_iff :
    Generation.Uniform params width (fun i => dagger (C i)) ↔
      Generation.Uniform params width C := by
  refine ⟨fun h => ?_,uniform_dagger⟩
  simpa only [involutive] using uniform_dagger h

theorem uniform_append (hC : Generation.Uniform params width C)
    (hD : Generation.Uniform params width D) :
    Generation.Uniform params width (fun i => C i ++ D i) := by
  obtain ⟨y,hy,h₁⟩ := (uniform_iff params C).mp hC
  obtain ⟨z,hz,h₂⟩ := (uniform_iff params D).mp hD
  let E := fun i => C i ++ D i
  apply (uniform_iff params E).mpr
  have hc : Writes (charge params E) (query params) y := by
    refine hy.reindex id X ?_
    intro t
    simp only [eval_X,id,charge,E,List.length_append]
    omega
  have hd : Writes (charge params E) (query params) z := by
    refine hz.reindex id X ?_
    intro t
    simp only [eval_X,id,charge,E,List.length_append]
    omega
  have ht : Writes (charge params E) (query params) (fun i => TMParse.rest (z i)) :=
    TMParse.rest_fast.apply (u:=z) hd
  refine ⟨_,hc.append ht,?_⟩
  intro t
  obtain ⟨a,ha,ea⟩ := h₁ t
  obtain ⟨b,hb,eb⟩ := h₂ t
  refine ⟨a ++ b,List.rel_append ha hb,?_⟩
  rw [ea,eb,TMParse.rest_unsigned,List.flatten_append,List.append_assoc]

end FourierSchur.TMAdjoint

end
end

-- TM Run
section

/-! # Polynomial-time word production, given the sequence of target records -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMRun
open Model Generation Library EffectiveLibraryBits TMIndex TMStage TMList TMNet SKSelect TMAdvance
open Polynomial
variable {G : Alphabet} {n : ℕ} {M : Read n}

abbrev Task (n : ℕ) := List Bool × Input n

def runStep (hc : Closed G) (M : Read n) (T : Book G n) (z : S G n) : S G n :=
  (z.1, advance hc M T z.1 z.2)

theorem iter (hc : Closed G) (M : Read n) (T : Book G n) (A : Input n) (j : ℕ) :
    (runStep hc M T)^[j] (A, initial G n) = (A,stage hc M T A j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih,TMStage.succ]; rfl

def word (hc : Closed G) (M : Read n) (T : Book G n) (z : Task n) :=
  (stage hc M T z.2 (z.1.length + 1)).2

theorem fast_word (hc : Closed G) (hm : Checks G M) (T : Book G n)
    (P : Polynomial ℕ) (hb : ∀ A k, size (stage hc M T A k) ≤ P.eval k) :
    Fast (word hc M T) := by
  let R := 2*X+1+P
  have hr : Fast (runStep hc M T) := (fast_id (α := S G n)).fst.pair (step hc hm T)
  have h := fast_id (α := Task n)
  have hh := (fast_const false).cons h.fst
  have hi := h.snd.pair (fast_const (initial G n))
  have hbound (z : Task n) (j : ℕ) (hj : j ≤ (false :: z.1).length) :
      size ((runStep hc M T)^[j] (z.2,initial G n)) ≤ R.eval (size z) := by
    rcases z with ⟨l,A⟩
    change j ≤ l.length+1 at hj
    rw [iter,size_pair]
    have he : size (l,A) = 2*l.length + 1 + size A := by rw [size_pair,size_list]
    have ha := EffectiveLibraryOutput.poly_mono P (show j ≤ size (l,A) by omega)
    have ht := (hb A j).trans ha
    simp only [R,eval_add,eval_mul,eval_ofNat,eval_one,eval_X]
    omega
  have hfast := (EffectiveLibraryBits.iterate hh hi hr R hbound).snd.snd
  simp only [iter,List.length_cons] at hfast
  exact hfast

def input (a : ℕ → Numerators n) (k : ℕ) : Input n :=
  ⟨(List.range (k+33)).map a⟩

theorem word_eq (hc : Closed G) (M : Read n) (T : Book G n) (a : ℕ → Numerators n)
    (k : ℕ) :
    out (word hc M T (u k,input a k)) = SKProgram.program M (view T) a k := by
  unfold word
  simp only [TMIndex.length]
  apply realizes
  intro j hj
  simp only [feed,input,List.getElem?_map]
  rw [List.getElem?_eq_getElem (by rw [List.length_range]; omega),List.getElem_range]
  rfl

end FourierSchur.TMRun

end
end

-- A2 TM Coeff
section

/-! # A.2. Coefficients of polynomial families on a Turing machine -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.A2TM
open EffectiveLibraryBits Finset Polynomial
open ElementaryFunctions (rescale)
open ElementarySeries (primitive)

variable {α β : Type} [Data α] [Data β] {n m : α → ℕ}
variable {P Q : α → ℝ[X]} {f g : α → ℝ}

/-- One machine computes arbitrary coefficients from the family
parameters and the requested unary index. -/
def Coeffs (P : α → ℝ[X]) : Prop :=
  Exact (fun v : α × Ix => (P v.1).coeff v.2.val)

theorem Coeffs.get {h : β → α} {k : β → ℕ} (hp : Coeffs P)
    (hh : Fast h) (hk : Small k) : Exact (fun b => (P (h b)).coeff (k b)) := by
  exact Exact.comp (f:=fun v : α × Ix => (P v.1).coeff v.2.val) hp
    (hh.pair (show Fast (fun b => Ix.mk (k b)) from hk))

theorem Coeffs.mono (hf : Exact f) (hn : Small n) :
    Coeffs (fun a => C (f a) * X^(n a)) := by
  unfold Coeffs
  simp only [coeff_C_mul_X_pow]
  have h := fast_id (α:=α × Ix)
  exact Exact.branch ((Small.of_fast h.snd).eq (hn.comp h.fst)) (hf.comp h.fst) Exact.zero

theorem Coeffs.const (hf : Exact f) : Coeffs (fun a => C (f a)) := by
  simpa using Coeffs.mono hf (Small.const 0)

theorem Coeffs.sub (hp : Coeffs P) (hq : Coeffs Q) : Coeffs (fun a => P a - Q a) := by
  unfold Coeffs at *
  simp only [coeff_sub]
  exact hp.sub hq

theorem Coeffs.scale (hf : Exact f) (hp : Coeffs P) : Coeffs (fun a => C (f a) * P a) := by
  unfold Coeffs at *
  simp only [coeff_C_mul]
  exact (hf.comp fast_id.fst).mul hp

theorem Coeffs.rescaled (hn : Small n) (hp : Coeffs P) :
    Coeffs (fun a => rescale (n a) (P a)) := by
  unfold Coeffs at *
  simp only [rescale,comp_C_mul_X_coeff]
  have h := fast_id (α:=α × Ix)
  exact hp.mul (((Exact.two.pow hn).inv.comp h.fst).pow (Small.of_fast h.snd))

theorem Coeffs.sum (hn : Small n) (P : α → ℕ → ℝ[X])
    (hp : Coeffs (fun v : α × Ix => P v.1 v.2.val)) :
    Coeffs (fun a => ∑ i ∈ range (n a), P a i) := by
  unfold Coeffs
  simp only [finsetSum_coeff]
  apply Exact.sum (hn.comp fast_id.fst) (fun (a : α × Ix) i => (P a.1 i).coeff a.2.val)
  have h := fast_id (α:=(α × Ix) × Ix)
  exact hp.get (h.fst.fst.pair h.snd) (Small.of_fast h.fst.snd)

theorem binomial (n m : ℕ) (x y : ℝ) :
    (C x * X^m + C y : ℝ[X])^n =
      ∑ i ∈ range (n+1), C (x^i * y^(n-i) * n.choose i) * X^(m*i) := by
  rw [add_pow]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_pow,pow_mul,map_mul,map_pow,map_natCast]
  ring

theorem Coeffs.binomial (hn : Small n) (hm : Small m) (hf : Exact f) (hg : Exact g) :
    Coeffs (fun a => (C (f a) * X^(m a) + C (g a))^(n a)) := by
  simp only [A2TM.binomial]
  apply Coeffs.sum (hn.add (Small.const 1))
    (fun a i => C (f a^i * g a^(n a-i) * (n a).choose i) * X^(m a*i))
  have h := fast_id (α:=α × Ix)
  have hi := Small.of_fast h.snd
  have ht := hn.comp h.fst
  exact Coeffs.mono ((((hf.comp h.fst).pow hi).mul
    ((hg.comp h.fst).pow (ht.sub hi))).mul (ht.choose hi)) ((hm.comp h.fst).mul hi)

theorem primitive_sum (P : ℝ[X]) (n : ℕ) (hp : P.natDegree ≤ n) :
    primitive P = ∑ i ∈ range (n+1), C (P.coeff i / ((i:ℝ)+1)) * X^(i+1) := by
  unfold primitive
  apply sum_subset (range_mono (Nat.succ_le_succ hp))
  intro i _ hi
  rw [mem_range] at hi
  simp [coeff_eq_zero_of_natDegree_lt (show P.natDegree < i by omega)]

theorem Coeffs.integrate (hn : Small n) (hp : Coeffs P) (hd : ∀ a, (P a).natDegree ≤ n a) :
    Coeffs (fun a => primitive (P a)) := by
  simp only [fun a => primitive_sum _ _ (hd a)]
  apply Coeffs.sum (hn.add (Small.const 1))
    (fun a i => C ((P a).coeff i / ((i:ℝ)+1)) * X^(i+1))
  have h := fast_id (α:=α × Ix)
  have hi := Small.of_fast h.snd
  exact Coeffs.mono ((hp.get h.fst hi).div (hi.exact.add Exact.one)) (hi.add (Small.const 1))

end FourierSchur.A2TM

end
end

-- Query Capacity Conclusion
section

/-! # Lemma 6.1. A static capacity schedule for the mixed-word transport

The factorization keeps the physical rotations in chronological order.
The bisection matrices use the product order inside each commuting row.
A row is indexed by the interval sizes allowed at its alphabet depth.
The schedule is independent of the word passing through the circuit.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.QueryCapacity
open PrefixCoordinates Finset TwistTree HilbertConnection MixedConnection

variable {α : Type*} [LinearOrder α] {I : Finset α}

theorem width_range {t : TwistTree.Tree I} (ht : Balanced t) (hI : 0 < I.card) (i : ℕ) :
    ∀ j ∈ widths t i, 0 < j ∧ j ≤ I.card := by
  induction i generalizing I with
  | zero => simp [widths,hI]
  | succ i ih =>
    cases t with
    | leaf => simp [widths]
    | branch J l r =>
      rw [TwistTree.Balanced] at ht
      obtain ⟨hbig,hl,hr,hbl,hbr⟩ := ht
      rw [widths]
      intro j hj
      rcases mem_union.mp hj with h|h
      · have := ih hbl (by omega) j h
        omega
      · have := ih hbr (by omega) j h
        omega

theorem plan_range {t : TwistTree.Tree I} (ht : Balanced t) (hI : 0 < I.card) (n : ℕ) :
    ∀ B ∈ plan t n, ∀ j ∈ B, 0 < j ∧ j ≤ I.card := by
  intro B hB
  obtain ⟨l,hl,hB⟩ := List.mem_flatten.mp hB
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hl
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hB
  exact width_range ht hI i

variable {k M : ℕ}

theorem plan_bill {t : TwistTree.Tree I} (ht : Balanced t) (hI : 0 < I.card)
    (hM : 0 < M) (n : ℕ) :
    ∀ B ∈ plan t n, ((requests M B).map Prod.fst).sum ≤ 2*((Nat.clog 2 M+1)*(4*M)) ∧
      ∀ K j, (K,j) ∈ requests M B → 0 < K ∧ K ≤ M ∧ 0 < j ∧ j ≤ I.card := by
  intro B hB
  refine ⟨requests_bill M (plan_width ht n B hB),?_⟩
  intro K j h
  obtain ⟨hK,hj⟩ := requests_mem h
  exact ⟨bucket_pos hM hK,(bucket_spec hK).1,plan_range ht hI n B hB j hj⟩

variable [Fintype α] [Nonempty α]

theorem factor (k : ℕ) (I : Finset α) (h : ℝ) :
    ∃ (t : TwistTree.Tree I) (s : Site (Sites k))
      (ls : List (List (Op (Space (Sites k) α)))) (xs : List (List (Wire (Sites k) α))),
      TwoGroupsSibling.Ordered t ∧ Balanced t ∧ depth t = Nat.clog 2 I.card ∧
      s.Valid ∧ s.leaves = (comb k).leaves ∧ height s ≤ Nat.clog 2 k + 2 ∧
      ls.length ≤ 2 * Nat.clog 2 k ∧ (∀ l ∈ ls, Round I h l) ∧
      xs.length = (Nat.clog 2 k + 2) * Nat.clog 2 I.card ∧
      List.Forall₂ (Batch Prod.fst h univ I) (plan t (Nat.clog 2 k+2)) xs ∧
      (xs.map fun row => (row.map Prod.snd).prod).reverse.prod * ls.flatten.reverse.prod =
        eval Prod.fst h t (comb k) := by
  obtain ⟨t,ho,hb,hd⟩ := balanced_tree I
  obtain ⟨s,ls,hm,hs,hn,hr⟩ := comb_path I h k
  have hv := hm.valid (comb_valid k)
  have he := sites Prod.fst h t hv (Nat.clog 2 k + 2) hs
  rw [← hm.support,comb_support] at he
  obtain ⟨xs,hxs,hx⟩ := he.rows
  refine ⟨t,s,ls,xs,ho,hb,hd,hv,hm.leaves.symm,hs,hn,hr,?_,hxs,?_⟩
  · rw [← hxs.length_eq,plan_length,hd]
  · rw [hx]
    exact hm.correct t (comb_valid k)

end FourierSchur.QueryCapacity

end
end

-- Query Cut
section

/-! # Lemma 6.1. Synchronizing the site pairs in every letter-bisection layer

A single layer never uses two different overlapping pairs of site blocks.
Each block has constant orientation. All cuts with an empty alphabet or
an empty arm disappear before the physical call budget is charged. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.QueryCut
open Finset TwistTree TwistSites HilbertConnection MixedConnection
open QueryCapacity (Rect Wire InBox agenda plan)
variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [LinearOrder α]
  {d : S → Bool} {h : ℝ} {E F T : Finset S} {I J K : Finset α} {B : Finset ℕ}

def Solid (d : S → Bool) (A : Finset S) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, d i = d j

def Arms (d : S → Bool) : Site S → Prop
  | .empty | .leaf _ => True
  | .node a b => Solid d a.support ∧ Solid d b.support

omit [Fintype S] in
theorem arms_of_solid {s : Site S} (h : Solid d s.support) : Arms d s := by
  cases s with
  | empty | leaf => exact trivial
  | node l r =>
    rw [Site.support_node] at h
    exact ⟨fun i hi j hj => h i (subset_union_left hi) j (subset_union_left hj),
      fun i hi j hj => h i (subset_union_right hi) j (subset_union_right hj)⟩

def Aligned (g z : Rect S α) : Prop :=
  Disjoint g.sites z.sites ∨ g.A = z.A ∧ g.B = z.B

structure Batch (d : S → Bool) (h : ℝ) (E : Finset S) (I : Finset α)
    (B : Finset ℕ) (xs : List (Wire S α)) : Prop where
  base : QueryCapacity.Batch d h E I B xs
  solid : ∀ g ∈ xs, Solid d g.1.A ∧ Solid d g.1.B
  aligned : xs.Pairwise (fun g z => Aligned g.1 z.1)
  live : ∀ g ∈ xs, g.1.sites.Nonempty ∧ g.1.I.Nonempty
  sides : ∀ g ∈ xs, g.1.A.Nonempty ∧ g.1.B.Nonempty

variable {xs ys : List (Wire S α)}

theorem Batch.combine (hx : Batch d h E I B xs) (hy : Batch d h F J B ys)
    (hd : Disjoint E F ∨ Disjoint I J)
    (ha : ∀ g ∈ xs, ∀ z ∈ ys, Aligned g.1 z.1)
    (he : E ⊆ T) (hf : F ⊆ T) (hi : I ⊆ K) (hj : J ⊆ K) :
    Batch d h T K B (xs ++ ys) := by
  refine ⟨hx.base.combine hy.base hd he hf hi hj,?_,
    List.pairwise_append.mpr ⟨hx.aligned,hy.aligned,ha⟩,?_,?_⟩
  · exact fun g hg => (List.mem_append.mp hg).elim (hx.solid g) (hy.solid g)
  · exact fun g hg => (List.mem_append.mp hg).elim (hx.live g) (hy.live g)
  · exact fun g hg => (List.mem_append.mp hg).elim (hx.sides g) (hy.sides g)

/-- The temporary predicate fixes both arms during an alphabet recursion. -/
def TrackFor (P : Rect S α → Prop) (d : S → Bool) (h : ℝ) (E : Finset S) (I : Finset α) :
    List (Finset ℕ) → Op (Space S α) → Prop
  | [], X => X = 1
  | B :: bs, X => ∃ xs Y, Batch d h E I B xs ∧ (∀ g ∈ xs, P g.1) ∧
      TrackFor P d h E I bs Y ∧ X = Y * (xs.map Prod.snd).prod

abbrev Track (d : S → Bool) (h : ℝ) (E : Finset S) (I : Finset α) :=
  TrackFor (fun _ => True) d h E I

variable {P : Rect S α → Prop} {bs cs : List (Finset ℕ)} {X Y : Op (Space S α)}

theorem idle (P : Rect S α → Prop) (d : S → Bool) (h : ℝ) (E : Finset S) (I : Finset α)
    (bs : List (Finset ℕ)) : TrackFor P d h E I bs 1 := by
  induction bs with
  | nil => rw [TrackFor]
  | cons b bs ih =>
    rw [TrackFor]
    exact ⟨[],1,by constructor <;> simp [QueryCapacity.Batch],by simp,ih,by simp⟩

theorem TrackFor.base (hx : TrackFor P d h E I bs X) :
    QueryCapacity.Track d h E I bs X := by
  induction bs generalizing X with
  | nil => rw [TrackFor] at hx; rw [QueryCapacity.Track]; exact hx
  | cons b bs ih =>
    rw [TrackFor] at hx
    obtain ⟨xs,Y,hxs,_,hy,rfl⟩ := hx
    rw [QueryCapacity.Track]
    exact ⟨xs,Y,hxs.base,ih hy,rfl⟩

theorem TrackFor.erase (hx : TrackFor P d h E I bs X) : Track d h E I bs X := by
  induction bs generalizing X with
  | nil => rw [TrackFor] at hx; exact hx
  | cons b bs ih =>
    rw [TrackFor] at hx
    obtain ⟨xs,Y,hxs,_,hy,rfl⟩ := hx
    rw [Track,TrackFor]
    exact ⟨xs,Y,hxs,fun _ _ => trivial,ih hy,rfl⟩

theorem TrackFor.par (hx : TrackFor P d h E I bs X) (hy : TrackFor P d h F J bs Y)
    (hd : Disjoint E F ∨ Disjoint I J)
    (ha : ∀ g z, InBox d h E I g → InBox d h F J z → P g.1 → P z.1 → Aligned g.1 z.1)
    (he : E ⊆ T) (hf : F ⊆ T) (hi : I ⊆ K) (hj : J ⊆ K) :
    TrackFor P d h T K bs (X*Y) := by
  induction bs generalizing X Y with
  | nil =>
    rw [TrackFor] at hx hy ⊢
    rw [hx,hy,one_mul]
  | cons b bs ih =>
    rw [TrackFor] at hx hy ⊢
    obtain ⟨xs,U,hxs,px,hU,rfl⟩ := hx
    obtain ⟨ys,V,hys,py,hV,rfl⟩ := hy
    have hsep (g) (hg : g ∈ xs) (z) (hz : z ∈ ys) : Aligned g.1 z.1 :=
      ha g z (hxs.base.1 _ hg).1 (hys.base.1 _ hz).1 (px _ hg) (py _ hz)
    refine ⟨xs ++ ys,U*V,hxs.combine hys hd hsep he hf hi hj,
      fun g hg => (List.mem_append.mp hg).elim (px g) (py g),ih hU hV,?_⟩
    have hc : Commute (xs.map Prod.snd).prod V := by
      apply Commute.list_prod_left
      intro g hg
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hg
      exact (hV.base.commutes (hxs.base.1 _ hw).1 (hd.imp (fun h => h.symm) (fun h => h.symm))).symm
    rw [List.map_append,List.prod_append]
    simp only [mul_assoc,hc.left_comm]

theorem TrackFor.seq (hx : TrackFor P d h E I bs X) (hy : TrackFor P d h E I cs Y) :
    TrackFor P d h E I (bs ++ cs) (Y*X) := by
  induction bs generalizing X with
  | nil =>
    rw [TrackFor] at hx
    rwa [List.nil_append,hx,mul_one]
  | cons b bs ih =>
    rw [TrackFor] at hx
    obtain ⟨xs,Z,hxs,px,hz,rfl⟩ := hx
    rw [List.cons_append,TrackFor]
    exact ⟨xs,Y*Z,hxs,px,ih hz,(mul_assoc _ _ _).symm⟩

theorem Track.base (hx : Track d h E I bs X) :
    QueryCapacity.Track d h E I bs X := TrackFor.base hx

theorem Track.rows (hx : Track d h E I bs X) :
    ∃ ls : List (List (Wire S α)), List.Forall₂ (Batch d h E I) bs ls ∧
      (ls.map fun xs => (xs.map Prod.snd).prod).reverse.prod = X := by
  induction bs generalizing X with
  | nil =>
    rw [Track,TrackFor] at hx
    exact ⟨[],.nil,hx.symm⟩
  | cons b bs ih =>
    rw [Track,TrackFor] at hx
    obtain ⟨xs,Y,hxs,_,hy,rfl⟩ := hx
    obtain ⟨ls,hls,he⟩ := ih hy
    exact ⟨xs::ls,.cons hxs hls,by rw [List.map_cons,List.reverse_cons,List.prod_append,he,
      List.prod_singleton]⟩

open Filter Topology Connection ConnectionCommute SiteConnection
variable {A Z : Finset S}

theorem empty_letters (hab : Disjoint A Z) (hu : C d A Z (∅ : Finset α) J h X) : X = 1 := by
  have hz : pole d A Z (∅ : Finset α) h = 0 := by simp [pole,residue,coupling,omega]
  apply C_unique hab hu
  refine ⟨(unitary _).one_mem,fun _ => 1,rfl,?_,?_⟩
  · intro t _
    simpa [hz,turn] using (hasDerivAt_const t (1 : Op (Space S α)))
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun t => ?_)
    let +nondep : NormedAlgebra ℚ (Op (Space S α)) := .restrictScalars ℚ ℂ _
    simp [children,left,right,hz,transport,stripped,Infinity.framed,Infinity.frame]

def Fixed (A Z : Finset S) (r : Rect S α) := r.A = A ∧ r.B = Z

theorem single (hab : Disjoint A Z) (ha : Solid d A) (hz : Solid d Z)
    (hw : C d A Z I J h X) (hb : I.card ∈ B) :
    TrackFor (Fixed A Z) d h (A ∪ Z) I [B] X := by
  by_cases ha' : A.Nonempty
  · by_cases hz' : Z.Nonempty
    · by_cases hi : I.Nonempty
      · let z : Wire S α := (⟨A,Z,I⟩,X)
        rw [TrackFor]
        refine ⟨[z],1,?_,?_,by rw [TrackFor],by simp [z]⟩
        · refine ⟨⟨?_,by simp⟩,?_,by simp,?_,?_⟩
          · intro g hg
            obtain rfl := List.mem_singleton.mp hg
            exact ⟨⟨hab,Subset.refl _,Subset.refl _,J,hw⟩,hb⟩
          · intro g hg
            obtain rfl := List.mem_singleton.mp hg
            exact ⟨ha,hz⟩
          · intro g hg
            obtain rfl := List.mem_singleton.mp hg
            exact ⟨ha'.mono subset_union_left,hi⟩
          · intro g hg
            obtain rfl := List.mem_singleton.mp hg
            exact ⟨ha',hz'⟩
        · intro g hg
          obtain rfl := List.mem_singleton.mp hg
          exact ⟨rfl,rfl⟩
      · rw [not_nonempty_iff_eq_empty.mp hi] at hw ⊢
        rw [empty_letters hab hw]
        exact idle _ _ _ _ _ _
    · rw [empty_C (.inr (not_nonempty_iff_eq_empty.mp hz')) hw]
      exact idle _ _ _ _ _ _
  · rw [empty_C (.inl (not_nonempty_iff_eq_empty.mp ha')) hw]
    exact idle _ _ _ _ _ _

theorem alphabet {t : TwistTree.Tree I} (hab : Disjoint A Z) (ha : Solid d A) (hz : Solid d Z)
    (hu : TwistTree.Product d A Z h t X) (bs : List (Finset ℕ))
    (hn : depth t ≤ bs.length) (hb : ∀ i (hi : i < bs.length), widths t i ⊆ bs[i]) :
    TrackFor (Fixed A Z) d h (A ∪ Z) I bs X := by
  induction t generalizing bs X with
  | leaf =>
    rw [TwistTree.Product] at hu
    rw [hu]
    exact idle _ _ _ _ _ _
  | @branch I J l r il ir =>
    rw [depth] at hn
    rw [TwistTree.Product] at hu
    obtain ⟨R,L,W,hR,hL,hW,rfl⟩ := hu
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
      have hp : TrackFor (Fixed A Z) d h (A ∪ Z) I bs (R*L) :=
        hr.par hl (.inr (disjoint_children I J).symm)
          (fun _ _ _ _ p q => .inr ⟨p.1.trans q.1.symm,p.2.trans q.2.symm⟩)
          (Subset.refl _) (Subset.refl _) (filter_subset _ _) (filter_subset _ _)
      exact (single hab ha hz hW hw).seq hp

theorem sites [Nonempty α] (d : S → Bool) (h : ℝ) (t : TwistTree.Tree I) {s : Site S}
    (hs : s.Valid) (hArms : Arms d s) (n : ℕ) (hn : height s ≤ n) :
    Track d h s.support I (plan t n) (eval d h t s) := by
  induction s generalizing n with
  | empty | leaf => rw [eval]; exact idle _ _ _ _ _ _
  | node l r il ir =>
    obtain ⟨hl,hr,hd⟩ := Site.valid_node.mp hs
    rw [Arms] at hArms
    rw [height] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.succ_le_succ_iff,max_le_iff] at hn
      have hcut := (alphabet hd hArms.1 hArms.2 (cut_product d h t hd) (agenda t)
        (by simp [agenda]) (by intro i hi; simp [agenda])).erase
      have hpar : Track d h (l.support ∪ r.support) I (plan t n)
          (eval d h t r * eval d h t l) :=
        TrackFor.par (ir hr (arms_of_solid hArms.2) n hn.2)
          (il hl (arms_of_solid hArms.1) n hn.1) (.inl hd.symm)
          (fun _ _ x y _ _ => .inl (hd.symm.mono x.2.1 y.2.1))
          subset_union_right subset_union_left (Subset.refl _) (Subset.refl _)
      rw [Site.support_node,plan,List.replicate_succ,List.flatten_cons,eval]
      exact TrackFor.seq hcut hpar

end FourierSchur.QueryCut

end
end
