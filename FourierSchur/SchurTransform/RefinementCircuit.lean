import FourierSchur.RowOperations.LastRow
import FourierSchur.CircuitPrimitives.CapacityInput
import FourierSchur.CircuitPrimitives.SmallAmplify
import FourierSchur.CircuitPrimitives.CBuildPadding
import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.SchurTransform.LabelConversion
import FourierSchur.RowOperations.RowsRealize
import FourierSchur.Interactions.QueryCapacity
import FourierSchur.SchurTransform.Padding
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.SchurTransform.MultisetShuffles
import FourierSchur.Synthesis.EffectiveLibrary
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.RepresentationTheory.SchurEncoding
import FourierSchur.Foundations.RegisterBlocks
import Mathlib.Data.Nat.Choose.Multinomial
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.Interactions.PhaseLogBounds
import FourierSchur.Interactions.PhaseLogarithm
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.Fourier.CosetCircuits
import FourierSchur.Hecke.InitialState
import FourierSchur.RepresentationTheory.YoungClassification
import FourierSchur.CircuitPrimitives.CountPhase

-- Refine Route
section

/-! # Undoing the route while appending the next bits
The inverse extracts one low bit from each key, restores the order
expected by Lemma C.1, and reproduces its classical input. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.RefineRoute
open RefineCode RefineBitStep RefineShift Model BitCircuit RoutingCircuit
open FisherParallel (Raw)
variable {n d h r : ℕ} {I : Type} [Encoding I]

abbrev State (n d h : ℕ) := Slice n d h × Bits n

def fee (n d h r : ℕ) := 3*r + RefineSort.cost n d h 1

variable (A : Label n d → Sites n d) (input : COneLaw.Lists n n → I)
    (hc : From (fun l => data l) (fun l => ((A l).letter,(A l).col)) r)
    (hi : From (saved (h:=h)) (fun x => input (blocks A x)) r)

include hc in
theorem forward (h : ℕ) :
    From (packed A input (h:=h)) RefineBitStep.next (fee n d h r) := by
  let x := packed A input (h:=h)
  let U (w : State n d h) := A w.1.1
  let K (w : State n d h) := w.1.2
  let z (w : State n d h) := w.2
  let p (w : State n d h) := w.2 ∘ order (U w) (K w)
  have v := From.self x
  have hx := v.fst.fst.trans (hc.restrict (fun w : State n d h => w.1.1))
  have hp : From x p 0 := v.snd.snd.trans (unwrap p)
  have hd := (hx.fst.pair (hx.snd.pair (v.fst.snd.pair hp))).trans (RefineSort.unsort U K p)
  have he : (fun w => p w ∘ (order (U w) (K w)).symm) = z := by
    funext w i
    simp only [p,z,Function.comp_apply,Equiv.apply_symm_apply]
  rw [he] at hd
  refine (v.fst.fst.pair ((v.fst.snd.pair hd).trans (append_from K z))).weaken ?_
  unfold fee
  rw [show width Bool = 1 from rfl]
  omega

include hc hi in
theorem inverse : From (RefineBitStep.next (h:=h)) (packed A input) (fee n d h r) := by
  let x := RefineBitStep.next (n:=n) (d:=d) (h:=h)
  let U (w : State n d h) := A w.1.1
  let K (w : State n d h) := w.1.2
  let z (w : State n d h) := w.2
  let p (w : State n d h) := w.2 ∘ order (U w) (K w)
  have v := From.self x
  have hx := v.fst.trans (hc.restrict (fun w : State n d h => w.1.1))
  have hk := v.snd.trans (recover_from K z)
  have hd := (hx.fst.pair (hx.snd.pair hk)).trans (RefineSort.sort U K z)
  have hs := v.fst.pair hk.fst
  have hq := hs.trans (hi.restrict (fun w : State n d h => w.1))
  refine (hs.pair (hq.pair (hd.trans (wrap p)))).weaken ?_
  unfold fee
  rw [show width Bool = 1 from rfl]
  omega

theorem step_mono {A : Label n d → Sites n d} {h a b : ℕ} {δ : ℝ}
    (hs : RefineBitStep.Step A h a δ) (hb : a ≤ b) : RefineBitStep.Step A h b δ := by
  obtain ⟨g,hg,he⟩ := hs
  exact ⟨g,hg.mono hb,he⟩

include hc hi in
theorem one_step {δ : ℝ} {b : ℕ} (hprep : COne.Prepared input COneLaw.P
    (fun _ _ => true) δ b) :
    Step A h (stepPrice n d h b (fee n d h r) (width I)) δ :=
  RefineBitStep.step A input hprep (hi.weaken (by unfold fee; omega))
    (forward A input hc h) (inverse A input hc hi)

open Polynomial
open RefineInput (cap cost cap_low cap_sort)

def tariff : Polynomial ℕ := 10000 * cost + COne.fee

theorem tariff_eval (n d L : ℕ) :
    n * Nat.clog 2 d * tariff.eval L =
      50000 * cap n d L + n * Nat.clog 2 d * COne.fee.eval L := by
  rw [tariff,eval_add,eval_mul,eval_ofNat,mul_add,← mul_assoc, mul_comm _ 10000,
    mul_assoc 10000,RefineInput.cost_eq]
  ring

theorem cap_records {L : ℕ} (n : ℕ) (hd : 2 ≤ d) :
    n * (Nat.clog 2 d + 20*L + 20) ≤ cap n d L := by
  have h₁ : 1 ≤ Nat.clog 2 d := Nat.clog_pos (by decide) hd
  have h₂ := Nat.le_mul_of_pos_left L h₁
  rw [cap,mul_assoc]
  apply Nat.mul_le_mul_left
  refine le_trans ?_ (Nat.mul_le_mul_left (Nat.clog 2 d)
    (show 21*L + 21 ≤ RefineInput.base L by unfold RefineInput.base; omega))
  linarith

theorem width_list (n L : ℕ) : width (CBuildBase.RawInput n L) =
    n * (2*(L+2)+2*1) := by
  rw [width_function,Fintype.card_fin,width_product,width_function,width_function,Fintype.card_bool]
  rfl

theorem width_saved {L : ℕ} (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) (hh : h ≤ 4*L+1) :
    width (Data n d × Keys n h) ≤ cap n d L := by
  have hl : Nat.clog 2 n ≤ L := Nat.clog_le_of_le_pow (by omega)
  rw [width_product,width_records,width_keys,← mul_add]
  exact (Nat.mul_le_mul_left _ (by omega)).trans (cap_records n hd)

theorem cost_le {L : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L)
    (hh : h ≤ 4*L) :
    stepPrice n d h (n*COne.fee.eval L) (fee n d h (n * Nat.clog 2 d * cost.eval L))
      (width (CBuildBase.RawInput n L)) ≤ n * Nat.clog 2 d * tariff.eval L := by
  have h₀ := cap_low hn hd L
  have hs := cap_sort hd hN hh (show 1 ≤ Nat.clog 2 d + 6*L+4 by omega)
  have hw := width_saved hd hN (show h ≤ 4*L+1 by omega)
  have hw' := width_saved hd hN (show h+1 ≤ 4*L+1 by omega)
  have hu : width (CBuildBase.RawInput n L)+n ≤ cap n d L := by
    rw [width_list,← Nat.mul_succ]
    exact (Nat.mul_le_mul_left _ (by omega)).trans (cap_records n hd)
  have hm := Nat.mul_le_mul_right (COne.fee.eval L)
    (Nat.le_mul_of_pos_right n (Nat.clog_pos (by decide : 1 < 2) hd))
  rw [tariff_eval,RefineInput.cost_eq,stepPrice,fee]
  omega

theorem actual {L : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L)
    (hh : h ≤ 4*L) :
    Step (sites (n:=n) (d:=d)) h (n * Nat.clog 2 d * tariff.eval L) (COne.epsilon n L) :=
  step_mono (one_step _ (fun x => CBuildLists.encoded x L)
    (RefineInput.site_controls hn hd hN) (RefineInput.site_input hn hd hN hh)
    (COne.lemma_C_1 le_rfl hN)) (cost_le hn hd hN hh)

theorem reference {L : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L)
    (hh : h ≤ 4*L) :
    Step (consecutive (n:=n) (d:=d)) h (n * Nat.clog 2 d * tariff.eval L) (COne.epsilon n L) :=
  step_mono (one_step _ (fun x => CBuildLists.encoded x L)
    (RefineInput.consecutive_controls hn hd hN) (RefineInput.consecutive_input hn hd hN hh)
    (COne.lemma_C_1 le_rfl hN)) (cost_le hn hd hN hh)

end FourierSchur.RefineRoute

/-! # Composing and reversing key preparations on coherent inputs -/
set_option autoImplicit false
open scoped Classical
namespace FourierSchur.RefineBridge
open RefineCode Model NandCompiler BitCircuit
variable {X : Type} [Fintype X] {m n d B : ℕ}

theorem full {x : X → Space n} {y : X → Space m} (h : Reach x y B) :
    ∃ hm : m ≤ n+B, ∃ c : Circuit (n+B), c.length ≤ B ∧ ∀ ψ : X → ℂ,
      run c (clean n B (∑ i, ψ i • x i)) = ReachPad hm (∑ i, ψ i • y i) := by
  obtain ⟨N,hx,hy,h₁,_,c,hc,he⟩ := h
  obtain ⟨p,hp,ep⟩ := ReachPad_place h₁ c
  refine ⟨hy.trans h₁,p,hp.trans_le hc,fun ψ => ?_⟩
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ReachPad_add,← ReachPad_comp hx h₁,ep,he,ReachPad_comp]

theorem finish {x y : Label n d → Space m}
    (h₁ : Reach source x B) (h₂ : Reach target y B) (δ : ℝ)
    (he : ∀ ψ : Label n d → ℂ,
      ‖(∑ l, ψ l • x l) - (∑ l, ψ l • y l)‖ ≤ δ * ‖WithLp.toLp 2 ψ‖) :
    Prepared n d (2*B) δ := by
  obtain ⟨hm,p,hp,ep⟩ := full h₁
  obtain ⟨_,q,hq,eq⟩ := full h₂
  refine ⟨B,by omega,p ++ dagger q,by rw [append_cost,dagger_cost]; omega,fun ψ => ?_⟩
  rw [run_append,run_dagger,← (run q).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,ep,eq,← map_sub,LinearIsometry.norm_map]
  exact he ψ

theorem weaken {a b : ℕ} {δ ε : ℝ} (h : Prepared n d a δ)
    (hab : a ≤ b) (he : δ ≤ ε) : Prepared n d b ε := by
  obtain ⟨u,hu,c,hc,h⟩ := h
  exact ⟨u,hu.trans hab,c,hc.trans hab,fun ψ =>
    (h ψ).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

end FourierSchur.RefineBridge

end
end

-- Small Batch Fork
section

/-! Realize a pair of reversible XOR outputs while reusing one scratch area. -/
set_option autoImplicit false
set_option maxHeartbeats 360000
noncomputable section
namespace FourierSchur.SmallBatch
open Model BitCircuit NandCompiler
variable {A B C : Type} [Encoding A] [Encoding B] [Encoding C]
  {t u G H : ℕ} {f : A → B} {g : A → C}

theorem Realizes.fork (hf : Realizes f t G) (hg : Realizes g u H) :
    Realizes (fun x => (f x,g x)) (max t u) (G+H) := by
  intro w a b h hb hh hab hah hbh
  let l := b ∘ left (width B) (width C)
  let r := b ∘ right (width B) (width C)
  have hal : Apart a l := fun i j => hab i _
  have har : Apart a r := fun i j => hab i _
  have hlh : Apart l h := fun i j => hbh _ j
  have hrh : Apart r h := fun i j => hbh _ j
  have hlr : Apart l r := fun i j => hb.ne (separate _ _ i j)
  obtain ⟨c,hc,ec⟩ := (hf.pad (le_max_left t u)) a l h (hb.comp (left_inj _ _)) hh hal hah hlh
  obtain ⟨d,hd,ed⟩ := (hg.pad (le_max_right t u)) a r h (hb.comp (right_inj _ _)) hh har hah hrh
  refine ⟨c++d,by rw [List.length_append]; omega,?_⟩
  intro x v hv hz
  obtain ⟨y,ey,ty,fy⟩ := ec x v hv hz
  obtain ⟨z,ez,tz,fz⟩ := ed x y ((fy.read hal).trans hv) (fy.zero hlh.symm hz)
  refine ⟨z,by rw [run_append,ey,ez],?_,fun i hi =>
    (fz i (fun j => hi _)).trans (fy i (fun j => hi _))⟩
  intro i
  rw [GridFlagAux.code_pair]
  obtain ⟨i|i,rfl⟩ := (finSumFinEquiv : Fin (width B) ⊕ Fin (width C) ≃ _).surjective i
  · change z (l i) = (v (l i) ^^ join (code (f x)) (code (g x)) (left _ _ i))
    rw [join_left]
    exact (fz _ (fun j => hlr.symm j i)).trans (ty i)
  · change z (r i) = (v (r i) ^^ join (code (f x)) (code (g x)) (right _ _ i))
    rw [join_right,tz,fy _ (fun j => hlr j i)]

end FourierSchur.SmallBatch

end
end

-- Small Column Pull
section

/-! A.7. Compute a table in spare wires, prepare a quantum address,
then uncompute the table without disturbing the address. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.SmallColumn
open Model Control NandCompiler GridFlagAux BitCircuit ShuffleLift SmallBatch COneCost
open scoped Classical
variable {m n b w t G : ℕ} {A B X : Type} [Encoding A] [Encoding B]

theorem load (m : ℕ) {g : A → B} (hg : Realizes g w G) :
    ∃ c : Circuit (width A+m+(width B+w)), c.length ≤ G ∧
    ∀ (x : A) (y : Bits m),
      run c (ket (join (join (code x) y) (zeros (width B+w)))) =
        ket (join (join (code x) y) (join (code (g x)) (zeros w))) := by
  let n := width A
  let b := width B
  let a := left (n+m) (b+w) ∘ left n m
  let d := right (n+m) (b+w) ∘ left b w
  let h := right (n+m) (b+w) ∘ right b w
  have hd := (right_inj (n+m) (b+w)).comp (left_inj b w)
  have hh := (right_inj (n+m) (b+w)).comp (right_inj b w)
  have had : Apart a d := fun i j => separate _ _ _ _
  have hah : Apart a h := fun i j => separate _ _ _ _
  have hdh : Apart d h := fun i j => (right_inj _ _).ne (separate _ _ i j)
  obtain ⟨c,hc,ec⟩ := hg a d h hd hh had hah hdh
  refine ⟨c,hc,fun x y => ?_⟩
  let v := join (join (code x) y) (zeros (b+w))
  have hv : v ∘ a = code x := funext (fun i =>
    (join_left _ _ (left n m i)).trans (join_left _ _ i))
  have hz : ZeroOn h v := fun _ => join_right _ _ _
  obtain ⟨u,eu,tu,fu⟩ := ec x v hv hz
  change run c (ket v) = _
  rw [eu]
  apply congrArg ket
  apply bits_ext
  · intro i
    rw [join_left,fu _ (fun j => (separate _ _ _ _).symm)]
    exact join_left _ _ _
  · intro i
    rw [join_right]
    obtain ⟨j,rfl⟩ := (flat b w).surjective i
    cases j with
    | inl j =>
      change u (d j) = join (code (g x)) _ (left b w j)
      rw [tu,show v (d j) = false from join_right _ _ _,Bool.false_xor,join_left]
    | inr j =>
      change u (h j) = join (code (g x)) _ (right b w j)
      rw [join_right]
      exact fu.zero hdh.symm hz j

theorem pull (a : X → A) {g : A → B} (hg : Realizes g t G)
    (f : X → Bits m → ℂ) (c : Circuit (width B+m+w))
    (hc : Column (fun j => g (a j)) f w c) :
    ∃ C : Circuit (width A+m+(width B+max t w)),
      C.length ≤ 2*G+c.length ∧ Column a f (width B+max t w) C := by
  obtain ⟨u,hu,eu⟩ := load m (hg.pad (le_max_left t w))
  obtain ⟨v,hv,ev⟩ := pad _ _ c hc (le_max_right t w)
  let e := order (width A) m (width B) (max t w)
  refine ⟨u ++ place e v ++ dagger u,?_,fun j => ?_⟩
  · rw [List.length_append,List.length_append,place_length,dagger_cost,hv]
    omega
  have eh := lift a _ _ v ev j
  rw [run_append,run_append,eu,eh,run_dagger,map_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [map_smul,← eu,LinearIsometryEquiv.symm_apply_apply]

end FourierSchur.SmallColumn

end
end

-- Small Batch Read
section

/-! A.7. The physical inputs include arbitrary binary strings. Validity
tests read the intended wires independent of the function-space encoding. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
noncomputable section
namespace FourierSchur.SmallBatch
open BitCircuit Model NandCompiler SmallReflection SmallLayer
open scoped Classical
variable {A : Type} [Encoding A] {G H t u n m k : ℕ} {f : A → Bool}

theorem Realizes.weaken (hf : Realizes f t G) (ht : t ≤ u) (hg : G ≤ H) :
    Realizes f u H := by
  intro w a b h hb hh hab hah hbh
  obtain ⟨c,hc,e⟩ := hf.pad ht a b h hb hh hab hah hbh
  exact ⟨c,hc.trans hg,e⟩

def physical (n : ℕ) (i : Fin n) : Fin (width (Bits n)) :=
  loc (Fin n) (width Bool) (i,0)

theorem physical_bit (x : Bits n) (i : Fin n) : code x (physical n i) = x i :=
  code_loc x i 0

theorem Realizes.read (hf : Realizes f t G) (a : Wires (width A) n)
    {g : Bits n → Bool} (e : ∀ z : Bits n, ∃ x, z ∘ a = code x ∧ f x = g z) :
    Realizes g t G := by
  intro w v b h hb hh hvb hvh hbh
  obtain ⟨c,hc,he⟩ := hf (v ∘ physical n ∘ a) b h hb hh
    (fun i j => hvb _ _) (fun i j => hvh _ _) hbh
  refine ⟨c,hc,fun z y hy hz => ?_⟩
  obtain ⟨x,hx,eq⟩ := e z
  rw [← eq]
  apply he x y _ hz
  rw [← hx]
  funext i
  exact (congrFun hy (physical n (a i))).trans (physical_bit z (a i))

theorem Realizes.select {p : Bits n → Bool} (hp : Realizes p t G) (a : Wires n m) :
    Realizes (fun x : Bits m => p (x ∘ a)) t G := by
  apply hp.read (a ∘ SignPostPhase.readWire n)
  intro x
  exact ⟨x ∘ a,SignPostPhase.read_bits (x ∘ a),rfl⟩

def room (t u : ℕ) := 2 + (max t u + 64)
def price (G H : ℕ) := 4 * max G H + 769

theorem Realizes.conj {g : A → Bool} (hf : Realizes f t G) (hg : Realizes g u H) :
    Realizes (fun x => f x && g x) (room t u) (price G H) := by
  let V (i : Fin 2) : A → Bool := if i = 0 then f else g
  have hv (i) : Realizes (V i) (max t u) (max G H) := by
    unfold V
    split
    · exact hf.weaken (le_max_left ..) (le_max_left ..)
    · exact hg.weaken (le_max_right ..) (le_max_right ..)
  have h := (batch hv).comp (of_cost (SmallValid.checkAll_cost 2))
  have he : (fun x => SmallValid.checkAll (fun i => V i x)) = fun x => f x && g x := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [SmallValid.checkAll,decide_eq_true_eq,Fin.forall_fin_two]
    simp [V]
  rw [he,width_function,Fintype.card_fin] at h
  convert h using 1
  · rfl
  · change 4 * max G H + 769 = 2 * (2 * max G H) + 769
    ring

theorem word_iff {I : Type} (r : I → Bits n) (z : Bits n) :
    isWord r z = true ↔ ∃ i, r i = z := by
  simp only [isWord,decide_eq_true_eq]

theorem label_test (hk : 0 < k) :
    ∃ t G, t ≤ 4000000000 * (k + SmallValid.blocks k) ∧
      G ≤ 2000000000000 * SmallValid.blocks k ^ 2 * (k + SmallValid.blocks k) ∧
      Realizes (isWord (code ∘ (SmallValid.label (k:=k)))) t G := by
  obtain ⟨t,G,ht,hg,h⟩ := SmallValid.circuit hk
  refine ⟨t,G,ht,hg,h.read (fun i => i) ?_⟩
  intro z
  obtain ⟨x,hx⟩ := SmallValid.raw_surjective k z
  refine ⟨x,hx.symm,?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [SmallValid.accepted_iff,word_iff,hx]
  rfl

end FourierSchur.SmallBatch

end
end

-- Small Layer Overlap
section

/-! A.7. Projecting the binary register onto its clean word implements
the induction step with the amplification angle and the correct phase. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SmallLayer
open Tableaux SmallFourier SmallYoung SmallCycleControl Model Control BitCircuit
open SmallValid (label Label)
open SmallReflection NandCompiler GridFlagAux ShuffleLift SmallErase
open scoped Classical InnerProductSpace
variable {n N k t : ℕ}

theorem transpose (b : Bits t) (x : Space n) (j : Bits n) :
    split (flat t n) (tagged b x) j = x j • ket b := by
  apply PiLp.ext
  intro i
  rw [split_pack,← pack_turn,← split_pack,tagged,slot_block]
  by_cases hi : i = b <;> simp [ket,hi]

theorem block (c : Circuit t) (a b : Bits t) (x : Space n) :
    split (turn (flat t n)) (run (place (flat t n) c) (tagged a x)) b =
      run c (ket a) b • x := by
  apply PiLp.ext
  intro j
  rw [split_pack,pack_turn,← split_pack,place_run,transpose,map_smul,PiLp.smul_apply,
    PiLp.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]

theorem inner_tag (z : Space (t+n)) (x : Space n) (b : Bits t) :
    ⟪tagged b x,z⟫_ℂ = ⟪x,split (turn (flat t n)) z b⟫_ℂ := by
  rw [← (split (turn (flat t n))).inner_map_map,PiLp.inner_apply]
  simp only [tagged,slot_block]
  rw [Finset.sum_eq_single b]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

def goal (k : ℕ) : Vec (k+1) →ₗᵢ[ℂ] Space (wires k) :=
  (slot (turn (flat (registers k) (after k))) (blank k)).comp (fourier (k+1))

def destination (L : FourierLabel (k+1)) : Bits (wires k) :=
  pack (turn (flat (registers k) (after k))) (blank k) (code (label L))

theorem goal_range (h : wires k ≤ N) :
    Range (fun x => ReachPad h (goal k x)) (isWord (extend h ∘ destination)) := by
  apply range_of_span h destination (goal k) (fun x => transform x)
  · intro z
    obtain ⟨x,hx⟩ := transform_surjective (k+1) z
    exact ⟨WithLp.toLp 2 x,hx⟩
  · intro x
    change tagged (blank k) (fourier (k+1) x) = _
    simp only [tagged,fourier_eq,input,map_sum,map_smul,
      slot_ket,destination]

def erase (k : ℕ) : Circuit (wires k) :=
  place (flat (registers k) (after k)) (digit (bits k))

theorem erase_cost (k : ℕ) : (erase k).length ≤ 1+(bits k ^ 2 + bits k) := by
  rw [erase,place_length]
  exact digit_cost _

theorem collapse (x : Vec (k+1)) :
    ∑ d, input (prepare x d) = fourier (k+1) x := by
  simp only [fourier_eq,input]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun L _ => by rw [← Finset.sum_smul,induction_step]

theorem overlap (v x : Vec (k+1)) :
    ⟪goal k v,run (erase k) (joint (prepare x))⟫_ℂ =
      (Real.sin (GridAmplification.angle (rounds (bits k))) : ℂ) * ⟪v,x⟫_ℂ := by
  change ⟪tagged (blank k) (fourier (k+1) v),run (erase k)
    (∑ d, tagged (off d) (input (prepare x d)))⟫_ℂ = _
  rw [map_sum,inner_sum]
  simp only [inner_tag,erase,block,SmallErase.row,inner_smul_right]
  rw [← Finset.mul_sum,← inner_sum,collapse,LinearIsometry.inner_map_map]

end FourierSchur.SmallLayer

end
end

-- TM Emit
section

/-! # A polynomial-time printer for each occurrence of a target gate -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.TMEmit
open Model Generation Library TMIndex TMNet TMList TMStage EffectiveLibraryBits
open SKCompiler SKInput TMPiece
variable {n k : ℕ} {G : Alphabet} {B : SKCompiler.Data G}

def single (hc : Closed G) (Y : Access) (T : Books B) (z : Args × Piece) : Tape :=
  let x := z.2
  TMPlace.emit Y x.k (z.1.1,x.a,x.b,z.1.2.1,
    TMPart.word hc Y (T.table x.k x.valid) (z.1.2.2,x.nums))

def branch (hc : Closed G) (Y : Access) (T : Books B) (hk : k=1 ∨ k=2)
    (f : Piece → Input k) (z : Args × Piece) : Tape :=
  TMPlace.emit Y k (z.1.1,z.2.a,z.2.b,z.1.2.1,
    TMPart.word hc Y (T.table k hk) (z.1.2.2,f z.2))

theorem branch_fast (hc : Closed G) (Y : Access) (hy : Reliable G Y)
    (hp : Supplied G Y) (T : Books B) (hk : k=1 ∨ k=2) {f : Piece → Input k} (hf : Fast f) :
    Fast (branch hc Y T hk f) := by
  have hd : SKBuild.Seed G (view (T.table k hk)) B.b := by rw [T.eq]; exact B.seed k hk
  have hw := TMPart.fast_word hc Y hy hp _ hd (by omega)
  have h := fast_id (α := Args × Piece)
  have hr := raw_fast.comp h.snd
  have hu := hw.comp (h.fst.snd.snd.pair (hf.comp h.snd))
  exact (TMPlace.fast_emit Y hp k).comp
    (h.fst.fst.pair (hr.snd.fst.pair (hr.snd.snd.fst.pair (h.fst.snd.fst.pair hu))))

theorem single_fast (hc : Closed G) (Y : Access) (hy : Reliable G Y)
    (hp : Supplied G Y) (T : Books B) :
    Fast (single hc Y T) := by
  have he : single hc Y T = fun z => if large z.2 then
      branch hc Y T (Or.inr rfl) two z else branch hc Y T (Or.inl rfl) one z := by
    funext z
    rcases z with ⟨v,⟨k,hk,a,b,m⟩⟩
    rcases hk with rfl|rfl <;> rfl
  rw [he]
  have h := fast_id (α := Args × Piece)
  exact (raw_fast.fst.comp h.snd).branch
    (branch_fast hc Y hy hp T (Or.inr rfl) two_fast)
    (branch_fast hc Y hy hp T (Or.inl rfl) one_fast)

theorem emit_eq (hc : Closed G) (Y : Access) (T : Books B) (s : Slot n) (N p : ℕ) :
    single hc Y T ((n,u p,u (Nat.log 2 N)),piece (Nat.log 2 N) s) =
    (SKComplete.item B Y N s).flatMap (TMPlace.print Y p) := by
  simp only [single,piece]
  rw [TMPlace.emit_eq,TMPart.word_eq,T.eq s.g.active s.g.arity,TMIndex.length]
  rfl

def many (hc : Closed G) (Y : Access) (T : Books B) (z : Args × Rows Piece) :=
  z.2.vals.flatMap (fun x => single hc Y T (z.1,x))

theorem many_fast (hc : Closed G) (Y : Access) (hy : Reliable G Y)
    (hp : Supplied G Y) (T : Books B) :
    Fast (many hc Y T) := TMList.fast_emit (single_fast hc Y hy hp T)

theorem many_eq (hc : Closed G) (Y : Access) (T : Books B) (L : List (Slot n)) (N p : ℕ) :
    many hc Y T ((n,u p,u (Nat.log 2 N)),⟨L.map (piece (Nat.log 2 N))⟩) =
    (L.flatMap (SKComplete.item B Y N)).flatMap (TMPlace.print Y p) := by
  induction L with
  | nil => rfl
  | cons s l ih =>
    simp only [many,List.map_cons,List.flatMap_cons,List.flatMap_append,emit_eq] at ih ⊢
    rw [ih]

end FourierSchur.TMEmit

end
end

-- A2 TM Eval
section

/-! # A.2. Uniform Turing evaluation of dyadic polynomial approximants

Work in exact fractions and round only the final output.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.A2TM
open EffectiveLibraryBits EffectiveLibraryBinary Polynomial Finset

variable {α : Type} [Data α] {f g : α → ℝ} {z : α → ℤ}
variable {n d p R : α → ℕ} {P : α → ℝ[X]}

theorem Exact.le (hf : Exact f) (hg : Exact g) :
    Fast (fun a => decide (f a ≤ g a)) := by
  obtain ⟨r,hr,er⟩ := hf
  obtain ⟨s,hs,es⟩ := hg
  have he (a : α) : (f a ≤ g a) = ((r a).1 * (s a).2 ≤ (s a).1 * (r a).2) := by
    apply propext
    rw [(er a).2,(es a).2,div_le_div_iff₀ (by exact_mod_cast (er a).1)
      (by exact_mod_cast (es a).1)]
    norm_cast
  simp only [he]
  exact int_le.comp ((int_mul.comp (hr.fst.pair hs.snd)).pair (int_mul.comp (hs.fst.pair hr.snd)))

theorem Exact.abs (hf : Exact f) : Exact (fun a => |f a|) := by
  have he (x : ℝ) : |x| = if 0 ≤ x then x else -x := by
    split
    · exact abs_of_nonneg ‹_›
    · exact abs_of_neg (by linarith)
  simp only [he]
  exact Exact.branch (Exact.zero.le hf) hf hf.neg

theorem Coeffs.value (hP : Coeffs P) (hn : Small n)
    (hd : ∀ a, (P a).natDegree < n a) (hf : Exact f) :
    Exact (fun a => (P a).eval (f a)) := by
  have he (a : α) := eval_eq_sum_range' (hd a) (f a)
  simp only [he]
  apply Exact.sum hn (fun a i => (P a).coeff i * f a ^ i)
  have h := fast_id (α:=α × Ix)
  have hi := Small.of_fast h.snd
  exact (hP.get h.fst hi).mul ((hf.comp h.fst).pow hi)

def dyad (d : ℕ) (z : ℤ) : ℝ := (z:ℝ)/2^d

def quantize (p : ℕ) (x : ℝ) : ℤ := ⌊x * 2^(p+1)⌋

theorem exact_dyad (hd : Small d) (hz : Fast z) :
    Exact (fun a => dyad (d a) (z a)) :=
  (Exact.integer hz).div (Exact.two.pow hd)

theorem Exact.quantize (hf : Exact f) (hp : Small p) :
    Fast (fun a => A2TM.quantize (p a) (f a)) :=
  (hf.mul (Exact.two.pow (hp.add (Small.const 1)))).floor

theorem quantize_error (p : ℕ) {x y : ℝ} (h : |x-y| ≤ ((2:ℝ)^(p+1))⁻¹) :
    |dyad (p+1) (quantize p x) - y| ≤ ((2:ℝ)^p)⁻¹ := by
  refine (abs_sub_le _ x _).trans ((add_le_add (ElementaryPolynomial.quantization (p+1) x) h).trans_eq ?_)
  rw [pow_succ]
  field_simp
  ring

theorem choose {β : Type} [Data β] {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : Fast (fun a => decide (p a))) (hf : Fast f) (hg : Fast g) :
    Fast (fun a => if p a then f a else g a) := by
  simpa only [decide_eq_true_eq] using hp.branch hf hg

def window (d p R : ℕ) (P : ℝ[X]) (z : ℤ) : ℤ :=
  if |dyad d z| ≤ R then quantize p (P.eval (dyad d z)) else 0

theorem Coeffs.window (hP : Coeffs P) (hn : Small n)
    (h : ∀ a, (P a).natDegree < n a)
    (hd : Small d) (hp : Small p) (hR : Small R) (hz : Fast z) :
    Fast (fun a => A2TM.window (d a) (p a) (R a) (P a) (z a)) := by
  have hx := exact_dyad hd hz
  exact choose (hx.abs.le hR.exact) ((hP.value hn h hx).quantize hp) (fast_const 0)

theorem window_error (d p R : ℕ) (P : ℝ[X]) (z : ℤ) (f : ℝ → ℝ)
    (he : ∀ x : ℝ, |x| ≤ R → |P.eval x - f x| ≤ ((2:ℝ)^(p+1))⁻¹) :
    (|dyad d z| ≤ R →
      |dyad (p+1) (window d p R P z) - f (dyad d z)| ≤ ((2:ℝ)^p)⁻¹) ∧
    (¬ |dyad d z| ≤ R → window d p R P z = 0) := by
  constructor
  · intro h
    rw [window,if_pos h]
    exact quantize_error p (he _ h)
  · intro h
    rw [window,if_neg h]

def logarithmic (d p : ℕ) (z : ℤ) : ℤ :=
  if 0 < z then quantize p ((A2TMLog.logPoly p d (Nat.log 2 z.natAbs)).eval (dyad d z)) else 0

theorem fast_logarithmic (hd : Small d) (hp : Small p) (hz : Fast z) :
    Fast (fun a => logarithmic (d a) (p a) (z a)) := by
  have hh := TMRequest.fast_log.comp (magnitude.comp hz)
  have hk : Small (fun a => Nat.log 2 (z a).natAbs) := by
    unfold Fast at hh
    simp only [TMList.unary_code] at hh
    exact hh
  have h := (logarithm hp hd hk).value (hp.add (Small.const 3))
    (fun a => A2TMLog.degree_log _ _ _) (exact_dyad hd hz)
  exact choose (int_lt.comp ((fast_const 0).pair hz)) (h.quantize hp) (fast_const 0)

theorem log_accuracy (d p : ℕ) (z : ℤ) :
    (0 < dyad d z →
      |dyad (p+1) (logarithmic d p z) - Real.log (dyad d z)| ≤ ((2:ℝ)^p)⁻¹) ∧
    (dyad d z ≤ 0 → logarithmic d p z = 0) := by
  have he : 0 < dyad d z ↔ 0 < z := by
    rw [dyad,lt_div_iff₀ (by positivity),zero_mul]
    norm_cast
  constructor
  · intro h
    have hz := he.mp h
    let k := Nat.log 2 z.natAbs
    have h₁ : (2:ℝ)^k ≤ z := by
      have h₀ : 2^k ≤ z.natAbs := Nat.pow_log_le_self 2 (by omega)
      rw [← Int.natAbs_of_nonneg hz.le]
      exact_mod_cast h₀
    have h₂ : (z:ℝ) < 2^(k+1) := by
      have h₀ : z.natAbs < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
      rw [← Int.natAbs_of_nonneg hz.le]
      exact_mod_cast h₀
    rw [logarithmic,if_pos hz]
    apply quantize_error
    apply A2TMLog.log_error
    unfold dyad
    refine ⟨?_,div_le_div_of_nonneg_right h₂.le (by positivity)⟩
    rw [pow_succ,div_right_comm,mul_div_cancel_right₀ _ (by norm_num)]
    exact div_le_div_of_nonneg_right h₁ (by positivity)
  · intro h
    rw [logarithmic,if_neg (fun hz => (not_lt.mpr h) (he.mpr hz))]

end FourierSchur.A2TM

end
end

-- A2 TM Horner
section

/-! # A.2 and E.3. Uniform generation of all Horner constants in Algorithm 8.1 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.A2TMHorner
open A2TM EffectiveLibraryBits EffectiveLibraryBinary TMList
open ShearGatesWords ShearGatesNumbers ShearGatesTaylor ShearGatesHorner

variable {α : Type} [Data α] {κ j d : α → ℕ}

theorem rounded {f : α → ℝ} (hf : Exact f) : Fast (fun a => round (f a)) := by
  simp only [round_eq]
  exact (hf.add (Exact.one.div Exact.two)).floor

theorem coefficients (hk : Small κ) (hj : Small j) :
    Fast (fun a => coeff (κ a) (j a)) := by
  have hb : Small (fun a => fraction (κ a)) :=
    (((Small.const 3).mul hk).add (Small.const 4)).add (Small.const (Nat.clog 2 1))
  exact rounded (hj.factorial.inv.mul (Exact.two.pow hb))

theorem depth_small (hk : Small κ) : Small (fun a => depth (κ a)) :=
  (((Small.const 2).mul hk).add (Small.const 1)).add (Small.const 2)

def word (κ d j : ℕ) := coeff κ j * 2^(d*(depth κ-j))

def words (κ d : ℕ) := Rows.mk ((List.range (depth κ)).map (word κ d))

theorem print (hk : Small κ) (hd : Small d) : Fast (fun a => words (κ a) (d a)) := by
  apply (depth_small hk).tabulate (f:=fun a => word (κ a) (d a))
  have h := fast_id (α:=α × Ix)
  have hi := Small.of_fast h.snd
  have hκ := hk.comp h.fst
  have hu := (hd.comp h.fst).mul ((depth_small hκ).sub hi)
  have hpow := (Exact.two.pow hu).floor
  simp only [show ∀ n : ℕ, ⌊(2:ℝ)^n⌋ = (2:ℤ)^n by
    intro n; rw [← Int.floor_intCast (R:=ℝ) ((2:ℤ)^n)]; norm_cast] at hpow
  exact int_mul.comp ((coefficients hκ hi).pair hpow)

theorem machine : Fast (fun t : Ix × Ix => words t.1.val t.2.val) := by
  have h := fast_id (α:=Ix × Ix)
  exact print (Small.of_fast h.fst) (Small.of_fast h.snd)

theorem step (κ d m j : ℕ) (h : m+1+j = depth κ) :
    lookup (words κ d) j = coeff κ j * 2^(d*(m+1)) := by
  have h₁ : j < depth κ := by omega
  have h₂ : depth κ-j=m+1 := by omega
  simp [lookup,words,h₁,word,h₂]

def replay {n : ℕ} (t : Rows ℤ) (X : ZPair n) : ℕ → ℕ → ZPair n
  | 0, _ => 0
  | m+1, j => constant n (lookup t j) + zmul (timesI X) (replay t X m (j+1))

theorem replay_eq {n : ℕ} (κ d : ℕ) (X : ZPair n) (m j : ℕ) (h : m+j = depth κ) :
    replay (words κ d) X m j = horner κ d X m j := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    rw [replay,horner,step κ d m j h,ih _ (by omega)]

end FourierSchur.A2TMHorner

end
end

-- Interaction Layer Ledger Chunks
section

/-! Explicit addresses for all sibling masks. Each comb row uses the
same shift and parity tests at every length where that depth occurs. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.InteractionLayerLedger.Comb
open Finset TwistTree TwistSites PrefixCoordinates QueryCapacity

variable {k n e : ℕ} {b : Bool} {xs : List (Site (Sites k))}

def has (xs : List (Site (Sites k))) (i : ℕ) (a : Sites k) : Prop :=
  ∃ h : i < xs.length, a ∈ xs[i].support

theorem first (x : Site (Sites k)) (a : Sites k) :
    has (x :: xs) 0 a ↔ a ∈ x.support := by simp [has]

theorem later (x : Site (Sites k)) (i : ℕ) (a : Sites k) :
    has (x :: xs) (i+1) a ↔ has xs i a := by simp [has]

theorem pair_has (b : Bool) (xs : List (Site (Sites k))) (i : ℕ) (a : Sites k) :
    has (pairSites b xs) i a ↔ has xs (2*i) a ∨ has xs (2*i+1) a := by
  induction xs using List.twoStepInduction generalizing i with
  | nil => simp [pairSites,has]
  | singleton x =>
    cases i with
    | zero => simp [pairSites,has]
    | succ i => simp [pairSites,has,Nat.mul_succ]
  | cons_cons x y xs ih _ =>
    cases i with
    | zero => rw [pairSites,first,join_union,mem_union,mul_zero,first,later,first]
    | succ i =>
      rw [pairSites,later,ih,Nat.mul_succ,show 2*i+2 = (2*i+1)+1 from rfl,later,later,later,later]

theorem row_info (b : Bool) (xs : List (Site (Sites k))) :
    (shape b xs).n = xs.length/2 ∧ (shape b xs).b = b ∧
      ∀ i : Fin (shape b xs).n, ∀ a : Sites k,
        (a ∈ (shape b xs).A i ↔ has xs (2*i.val) a) ∧
        (a ∈ (shape b xs).B i ↔ has xs (2*i.val+1) a) := by
  induction xs using List.twoStepInduction with
  | nil | singleton => refine ⟨by simp [shape],rfl,fun i => Fin.elim0 i⟩
  | cons_cons x y xs ih _ =>
    rw [shape]
    refine ⟨?_,rfl,?_⟩
    · simp only [Row.prepend,List.length_cons,ih.1]
      omega
    intro i a
    cases i using Fin.cases with
    | zero => simp only [Row.prepend,Fin.cons_zero,Fin.val_zero,mul_zero,first,later,iff_self,and_self]
    | succ i =>
      simp only [Row.prepend,Fin.cons_succ,Fin.val_succ,Nat.mul_succ,show 2*i.val+2 = (2*i.val+1)+1 from rfl,later]
      exact ih.2.2 i a

def Chunks (b : Bool) (xs : List (Site (Sites k))) (e : ℕ) :=
  (∀ i, i < xs.length ↔ i * 2^e < k) ∧
  (∀ i a, has xs i a ↔ a.1 = b ∧ a.2.val / 2^e = i)

theorem chunks_word (k : ℕ) (b : Bool) : Chunks b ((word k b).map Site.leaf) 0 := by
  constructor
  · simp [word]
  intro i a
  rcases a with ⟨c,j⟩
  simp only [pow_zero,Nat.div_one]
  constructor
  · rintro ⟨hi,h⟩
    simp only [word,List.getElem_map,List.getElem_finRange] at h
    simpa [Site.support,Site.leaves,Fin.ext_iff] using h
  · rintro ⟨rfl,hi⟩
    change j.val = i at hi
    refine ⟨by simp [word,← hi],?_⟩
    simp only [word,List.getElem_map,List.getElem_finRange]
    simp [Site.support,Site.leaves,Fin.ext_iff,hi]

theorem Chunks.next (h : Chunks b xs e) : Chunks b (pairSites b xs) (e+1) := by
  constructor
  · intro i
    rw [pair_count,pow_succ',← mul_assoc,mul_comm i 2,← h.1]
    omega
  intro i a
  rw [pair_has,h.2,h.2,pow_succ,← Nat.div_div_eq_div_mul]
  by_cases h : a.1 = b <;> simp [h]
  omega

def Dyadic (r : Row (Sites k)) (e : ℕ) :=
  (∀ i, i < r.n ↔ (2*i+1)*2^e < k) ∧
    ∀ (i : Fin r.n) (a : Sites k),
      (a ∈ r.A i ↔ a.1 = r.b ∧ a.2.val / 2^e = 2*i.val) ∧
      (a ∈ r.B i ↔ a.1 = r.b ∧ a.2.val / 2^e = 2*i.val+1)

theorem Chunks.dyadic (h : Chunks b xs e) : Dyadic (shape b xs) e := by
  obtain ⟨hn,hb,hi⟩ := row_info b xs
  constructor
  · intro i
    rw [hn,← h.1]
    omega
  intro i a
  rw [hb,(hi i a).1,(hi i a).2,h.2,h.2]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem levels (h : Chunks b xs e) (n : ℕ) :
    ∀ r ∈ balance b xs n, ∃ l < e+n, Dyadic r l := by
  induction n generalizing e xs with
  | zero => simp [balance]
  | succ n ih =>
    rw [balance]
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hm
    · exact ⟨e,by omega,h.dyadic⟩
    · obtain ⟨l,hl,hu⟩ := ih h.next _ hm
      exact ⟨l,by omega,hu⟩

theorem dyadic {r : Row (Sites k)} (h : r ∈ rotations k) :
    ∃ l < Nat.clog 2 k, Dyadic r l := by
  have ha (b : Bool) : ∀ r ∈ armRows k b, ∃ l < Nat.clog 2 k, Dyadic r l := by
    simpa only [zero_add,armRows] using levels (chunks_word k b) (Nat.clog 2 k)
  exact (List.mem_append.mp h).elim (ha false r) (ha true r)

theorem Dyadic.address {r : Row (Sites k)} (h : Dyadic r e)
    (hl : r.n ≤ 2^n) (a : Sites k) (ha : ∃ i, a ∈ r.A i ∪ r.B i) :
    (QueryRotation.label hl (fun i => r.A i ∪ r.B i) a).val = a.2.val / 2^(e+1) := by
  rw [QueryRotation.label,dif_pos ha,pow_succ,← Nat.div_div_eq_div_mul]
  change ha.choose.val = _
  rcases mem_union.mp ha.choose_spec with hm | hm
  · have := ((h.2 ha.choose a).1.mp hm).2
    omega
  · have := ((h.2 ha.choose a).2.mp hm).2
    omega

end FourierSchur.InteractionLayerLedger.Comb

end
end

-- Query Cut Level Window
section

/-! # Lemma 6.1. The ordered balanced tree agrees with integer bisection -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace FourierSchur.QueryCutLevel
open Finset TwistSites QueryKey
variable {S : Type*} [DecidableEq S] {d k m : ℕ} {I J : Finset (Fin d)}

def region (d lo hi : ℕ) :=
  univ.filter (fun j : Fin d => lo ≤ j.val ∧ j.val < hi)

theorem mem_region (lo hi : ℕ) (j : Fin d) :
    j ∈ region d lo hi ↔ lo ≤ j.val ∧ j.val < hi := by
  simp [region]

theorem region_card {lo hi : ℕ} (h : hi ≤ d) : (region d lo hi).card = hi-lo := by
  rw [← card_range (hi-lo)]
  refine card_bij (fun (j : Fin d) _ => j.val-lo) ?_ ?_ ?_
  · intro j hj
    rw [mem_region] at hj
    rw [mem_range]
    omega
  · intro i hi' j hj h'
    rw [mem_region] at hi' hj
    exact Fin.ext (by omega)
  · intro j hj
    rw [mem_range] at hj
    exact ⟨⟨lo+j,by omega⟩,(mem_region _ _ _).mpr ⟨by dsimp; omega,by dsimp; omega⟩,by dsimp; omega⟩

theorem interval_card (k : ℕ) (j : Fin d) :
    (interval k j).card = (window k j).2 - (window k j).1 :=
  region_card (lo := (window k j).1) (window_bound k j).2.2

theorem window_lo {i j : Fin d} (h : interval k j = interval k i) :
    (window k i).1 ≤ (window k j).1 := by
  have hb := window_bound k j
  let x : Fin d := ⟨(window k j).1,by omega⟩
  have hx : x ∈ interval k j := (mem_iff _ _ _).mpr ⟨le_rfl,hb.1.trans_lt hb.2.1⟩
  rw [h,mem_iff] at hx
  exact hx.1

theorem window_eq {i j : Fin d} (h : interval k j = interval k i) :
    window k j = window k i := by
  have he := le_antisymm (window_lo h.symm) (window_lo h)
  have hj := window_bound k j
  have hi := window_bound k i
  have hc := congrArg Finset.card h
  rw [interval_card,interval_card] at hc
  exact Prod.ext he (by omega)

end FourierSchur.QueryCutLevel

end

-- Query Segments Width Base
section

/-! # Width on the occupied defining and dual subwords -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.QuerySegmentsWidth
open Finset QueryFlow PrefixCoordinates WordCasimir QueryCut
open QuerySegmentsParents QueryCapacity BlockWidth

variable {k d w : ℕ} {A : Finset (Sites k)}

theorem solid_card (ha : Solid Prod.fst A) : A.card ≤ k := by
  have hi : Set.InjOn Prod.snd (↑A : Set (Sites k)) := by
    intro x hx y hy he
    exact Prod.ext (ha x hx y hy) he
  have hc := Finset.card_image_of_injOn hi
  rw [← hc]
  exact (card_le_univ _).trans_eq (Fintype.card_fin k)

theorem zone_card (k : ℕ) (b : Bool) : (zone k b).card = k := by
  let f : Fin k ↪ Sites k := ⟨fun i => (b,i),fun _ _ h => (Prod.mk.inj h).2⟩
  have he : zone k b = univ.map f := by
    ext ⟨c,i⟩
    rw [zone,mem_filter,mem_map]
    constructor
    · rintro ⟨_,he⟩
      change c = b at he
      subst c
      exact ⟨i,mem_univ _,rfl⟩
    · rintro ⟨j,_,hj⟩
      exact ⟨mem_univ _,(congrArg Prod.fst hj).symm⟩
  simp [he]

theorem free_bound (v : V k d) (s : Finset (Fin k)) (hs : s.card ≤ w) :
    Bound s w v := by
  intro z
  apply (SiteWidth.width_iff _ _).mpr
  intro U x i h
  exact (not_lt.mpr ((Finset.card_filter_le _ _).trans ((card_univ.trans
    (Fintype.card_fin s.card)).le.trans hs)) h).elim

theorem sector_all (e : Fin (2*k) ≃ Sites k) (T : Submodule ℂ (V (2*k) d))
    (hT : ∀ v, v ∈ T) (u : MixedConnection.Space (Sites k) (Fin d)) :
    ∃ z : Sector T, embed e T z = u := by
  obtain ⟨v,rfl⟩ := physical_surjective e d u
  exact ⟨chart T ⟨v,hT v⟩,by rw [embed_eq,coord_chart]⟩

theorem parent_card {ι : Type} [Fintype ι] (B C : ι → Finset (Sites k))
    (e : Fin (2*k) ≃ Sites k) (hh : ∀ i, Solid Prod.fst (B i) ∧ Solid Prod.fst (C i))
    (j : Parent B C) : (blocks B C e j).card ≤ k := by
  rw [blocks,card_map]
  obtain ⟨i,hi|hi⟩ := member B C j
  · rw [hi]; exact solid_card (hh i).1
  · rw [hi]; exact solid_card (hh i).2

end FourierSchur.QuerySegmentsWidth

end
end

-- Query Cut Schedule
section

/-! # Lemma 6.1. A single static schedule for the whole two-group family -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.QueryCutSchedule
open Finset PrefixCoordinates TwistTree
open QueryCapacity (Rect Row Wire plan plan_length template zone)
open QueryCutTemplate (Matches)
open TwoGroupsCoherent (canonical family)

theorem factor (k d : ℕ) [Nonempty (Fin d)] :
    ∃ (rs : List (Row (Sites k))) (rows : List (List (Rect (Sites k) (Fin d) × Finset (Fin d)))),
      rs.length ≤ 2 * Nat.clog 2 k ∧
      (∀ r ∈ rs, r.n ≤ 2^Nat.clog 2 k ∧ r.Valid (zone k r.b)) ∧
      rows.length = (Nat.clog 2 k+2) * Nat.clog 2 d ∧
      ∀ h : ℝ, ∃ (ls : List (List (O k d))) (zs : List (List (Wire (Sites k) (Fin d)))),
        List.Forall₂ (Row.matches Prod.fst univ h) rs ls ∧
        List.Forall₂ (List.Forall₂ (Matches Prod.fst h)) rows zs ∧
        List.Forall₂ (QueryCut.Batch Prod.fst h univ univ) (plan (canonical d) (Nat.clog 2 k+2)) zs ∧
        (zs.map fun row => (row.map Prod.snd).prod).reverse.prod * ls.flatten.reverse.prod =
          op k d (family k d h) := by
  obtain ⟨s,rs,hv,ha,he,ht,hn,hr,hs⟩ := template k (univ : Finset (Fin d))
  have hu : s.support = univ := (congrArg List.toFinset he).trans (comb_support k)
  have hx := QueryCutTemplate.sites Prod.fst (canonical d) hv ha (Nat.clog 2 k+2) ht
  rw [hu] at hx
  obtain ⟨rows,hrows⟩ := hx
  refine ⟨rs,rows,hn,hr,?_,?_⟩
  · obtain ⟨zs,hm,hb,_⟩ := hrows 0
    rw [hm.length_eq,← hb.length_eq,plan_length,(TwoGroupsCoherent.tree d).2.2]
  · intro h
    obtain ⟨ls,hl,hm⟩ := hs h
    obtain ⟨zs,hz,hb,hp⟩ := hrows h
    refine ⟨ls,zs,hl,hz,hb,?_⟩
    rw [hp,family,TwoGroupsConclusion.S,(op k d).apply_symm_apply]
    exact hm.correct (canonical d) (comb_valid k)

end FourierSchur.QueryCutSchedule

end
end

-- Rect Create
section

/-! # Lemma 5.2. Preparation of the full rectangular call

The source permutation-picture label is converted to a copy of Q, coherent
metadata and the rectangular Fourier-register label. The inverse conversion
only reads the stored Q and the active prefix of the completed tableau.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.RectCreate
open RectRegisters RectWire NandCompiler
variable {N d v : ℕ}

theorem reach (he : N = d*v) (hd : 2 ≤ d) (hv : 1 ≤ v) :
    Reach (fun i : Item N d v => ket i.input)
      (fun i => ket (join i.tag i.first)) (fee N d v) := by
  have hd' := (Nat.le_mul_of_pos_right d hv).trans_eq he.symm
  have hv' := (Nat.le_mul_of_pos_left v (by omega : 0 < d)).trans_eq he.symm
  have h := Reach.of_from (forward he (by omega) (by omega)
    (ordered he hd hv) (metadata he hd hv)) inverse
  simp only [input_code,output_code] at h
  exact h

end FourierSchur.RectCreate

end
end

-- Hodge Circuit
section

/-! # Lemma 5.2. Coherent Hodge circuit at all live sizes simultaneously

The two approximate stages each have error at most δ/2 in the full
direct sum, irrespective of the number of sectors. The intervening
complement is exact. All costs include cleanup and additional wires.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.HodgeCircuit
open Model NandCompiler BitCircuit HodgeData HodgeLift
variable {N d v : ℕ}

theorem central (hN : N = d*v) (hd : 2 ≤ d) (hv : 1 ≤ v) :
    Reach (mix (leftSorted (N:=N) (d:=d) (v:=v)) leftCoeff)
      (mix rightSorted rightCoeff) (HodgeMiddle.cost N d v) := by
  have h : Reach (@leftSorted N d v) (fun r : Index N d v => phase r • rightSorted r)
      (HodgeMiddle.cost N d v) :=
    (HodgeMiddle.reach N d v hN hd hv).reindex edge
  have hs := exact_mix h leftCoeff
  unfold mix at hs ⊢
  simp only [smul_smul] at hs
  unfold rightCoeff
  exact hs

theorem port_bound (hd : d ≤ N) (hv : v ≤ N) :
    HodgePort.cost N d v ≤ 50000 * overhead N := by
  apply (HodgePort.cost_le hd hv).trans
  rw [mul_assoc,overhead]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))

theorem parity_bound (N : ℕ) :
    HodgeParity.cost N ≤ 100000000 * overhead N := by
  apply (HodgeParity.cost_le N).trans
  rw [mul_assoc,overhead]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.clog_mono_right 2 (Nat.le_succ _))) _))

theorem route_bound (hN : 2 ≤ N) (hd : d ≤ N) (hv : v ≤ N) (δ : ℝ) :
    spreadBill N d v δ ≤
      21000000000000 * overhead N + SchurFront.cosetBill N (v+N) δ := by
  have h₁ := HodgeRoute.first_bound hN hd hv
  have h₂ := HodgeRoute.last_bound hN hd hv
  have hw := image_width N
  have hp := parity_bound N
  unfold spreadBill HodgeSpread.cost HodgeSpread.price
  unfold HodgeRoute.routeBudget at h₁ h₂
  rw [mul_assoc] at h₁ h₂
  unfold overhead at hw hp ⊢
  omega

theorem overall_bound (hN : N=d*v) (hd : 2 ≤ d) (hv : 1 ≤ v) (δ : ℝ) :
    HodgePort.cost N d v + spreadBill N d v (δ/2) + HodgeMiddle.cost N d v +
      spreadBill N d v (δ/2) + HodgePort.cost N d v ≤ cost N d v δ := by
  have hd' : d ≤ N := hN.symm ▸ Nat.le_mul_of_pos_right d hv
  have hv' : v ≤ N := hN.symm ▸ Nat.le_mul_of_pos_left v (by omega : 0 < d)
  have hr := route_bound (hd.trans hd') hd' hv' (δ/2)
  have hp := port_bound hd' hv'
  have hm := HodgeMiddle.cost_le N d v hN hd hv
  unfold overhead at hr hp
  unfold cost
  rw [mul_assoc] at hm ⊢
  omega

theorem implement (N d v : ℕ) (hN : N = d*v) (hd : 2 ≤ d) (hv : 1 ≤ v)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    Close (source (N:=N) (v:=v) hd) (target hd) (cost N d v δ) δ := by
  have hn : 2 ≤ N := hd.trans (hN.symm ▸ Nat.le_mul_of_pos_right d hv)
  have h : 0 < δ/2 := by positivity
  have ht : δ/2 ≤ 1/10 := by linarith
  have hin := (pack_left (v:=v) hn hd).close.trans (expand_left hn h ht).symm
  have mid := hin.trans (central hN hd hv).close
  have hout := (mid.trans (expand_right hn h ht)).trans (pack_right hn hd).symm.close
  exact hout.mono (overall_bound hN hd hv δ) (by linarith)

end FourierSchur.HodgeCircuit

end
end

-- Cut Insert Gram
section

/-! Pulling a weighted column Gram matrix through bottom-row insertion. -/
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

theorem sum_match {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → ℂ) (g : Y → ℂ) (R : X → Y → Prop)
    (hx : ∀ x, f x ≠ 0 → ∃ y, R x y)
    (hy : ∀ y, g y ≠ 0 → ∃ x, R x y)
    (hx' : ∀ x y y', R x y → R x y' → y = y')
    (hy' : ∀ y x x', R x y → R x' y → x = x')
    (he : ∀ x y, R x y → f x = g y) :
    ∑ x, f x = ∑ y, g y := by
  have h₁ : ∑ x, f x = ∑ x ∈ univ.filter (fun x => f x ≠ 0), f x := by
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    split
    · rfl
    · exact not_ne_iff.mp (by assumption)
  have h₂ : ∑ y, g y = ∑ y ∈ univ.filter (fun y => g y ≠ 0), g y := by
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    split
    · rfl
    · exact not_ne_iff.mp (by assumption)
  rw [h₁,h₂]
  have H (x) (h : x ∈ univ.filter (fun x => f x ≠ 0)) := hx x (mem_filter.mp h).2
  refine sum_bij (fun x h => (H x h).choose) ?_ ?_ ?_ (fun x h => he x _ (H x h).choose_spec)
  · intro x h
    exact mem_filter.mpr ⟨mem_univ _, (he x _ (H x h).choose_spec) ▸ (mem_filter.mp h).2⟩
  · intro x h x' h' hxx
    exact hy' _ _ _ (H x h).choose_spec (hxx.symm ▸ (H x' h').choose_spec)
  · intro y h
    obtain ⟨x,hr⟩ := hy _ (mem_filter.mp h).2
    have hf : f x ≠ 0 := by rw [he x y hr]; exact (mem_filter.mp h).2
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hf⟩,hx' x _ _ (H x (mem_filter.mpr ⟨mem_univ _,hf⟩)).choose_spec hr⟩

variable {p q : Labels k (r+d+1)} {a a' : Labels m (r+d)}
    {e e' : Bool → Fin m → Fin k}

theorem gram_expand {X Y : Type} [Fintype Y] [DecidableEq Y] (A : Matrix Y X ℂ)
    (G : Y → ℂ) (p q : X) :
    (Aᴴ * Matrix.diagonal G * A) p q = ∑ y, star (A y p) * G y * A y q := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply]

theorem V_of_A_aligned {A : Family r d} {y : Residual k r (d+1)}
    (h : V_of_A k r d A y p ≠ 0) : Aligned p y := by
  obtain ⟨_,_,_,⟨_,_,_,_,_,ha⟩,_⟩ := V_of_A_witness h
  exact ha

theorem V_of_A_short {A : Family r d} {y : Residual k r (d+1)}
    (ha : Deletes (r+d) p a e) (h : V_of_A k r d A y p ≠ 0) :
    ∃ z : Residual m r d, Inserts p y a z := by
  obtain ⟨m',a',z',⟨e',f,ha',hz,hm,hl⟩,_⟩ := V_of_A_witness h
  have h₁ := delete_size ha
  have h₂ := delete_size ha'
  have h' : m = m' := by omega
  subst m'
  obtain ⟨rfl,rfl⟩ := deletes_unique ha ha'
  exact ⟨z',e,f,ha,hz,hm,hl⟩

theorem lift_columns (ht : 1 < t) (A : Family r d)
    (hs : ∀ a z, A m z a ≠ 0 → Interlaces a z)
    (ha : Deletes (r+d) p a e) (ha' : Deletes (r+d) q a' e')
    (h : pattern p = pattern q)
    (G : Residual k r (d+1) → ℂ) (H : Residual m r d → ℂ)
    (he : ∀ y z, Inserts p y a z → G y = H z) :
    ((V_of_A k r d A)ᴴ * Matrix.diagonal G * V_of_A k r d A) p q =
      ((A m)ᴴ * Matrix.diagonal H * A m) a a' := by
  rw [gram_expand,gram_expand]
  refine sum_match _ _ (fun y z => Inserts p y a z) ?_ ?_
    (fun _ _ _ h₁ h₂ => (short_unique h₁ h₂).2) (fun _ _ _ => long_unique) ?_
  · intro y hn
    have hne : V_of_A k r d A y p ≠ 0 := by intro hv; simp [hv] at hn
    exact V_of_A_short ha hne
  · intro z hn
    have hne : A m z a ≠ 0 := by intro hv; simp [hv] at hn
    exact inserts_exists ht ha (hs a z hne)
  · intro y z hy
    rw [V_of_A_apply A hy,V_of_A_apply A (transfer h ha' hy),he y z hy]

theorem gram_off (h : pattern p ≠ pattern q) (G : Residual k r (d+1) → ℂ) (A : Family r d) :
    (∑ y, star (V_of_A k r d A y p) * G y * V_of_A k r d A y q) = 0 := by
  apply sum_eq_zero
  intro y _
  by_cases hp : V_of_A k r d A y p = 0
  · simp [hp]
  by_cases hq : V_of_A k r d A y q = 0
  · simp [hq]
  exact (h (pattern_iff.mpr (same_pattern (V_of_A_aligned hp) (V_of_A_aligned hq)))).elim

theorem lift_gram (ht : 1 < t) (A : Family r d)
    (hs : ∀ a z, A m z a ≠ 0 → Interlaces a z)
    (ha : Deletes (r+d) p a e)
    (G : Residual k r (d+1) → ℂ) (H : Residual m r d → ℂ)
    (he : ∀ y z, Inserts p y a z → G y = H z)
    (D : Labels m (r+d) → ℂ)
    (hd : (A m)ᴴ * Matrix.diagonal H * A m = Matrix.diagonal D) :
    ((V_of_A k r d A)ᴴ * Matrix.diagonal G * V_of_A k r d A) p q =
    if p = q then D a else 0 := by
  by_cases h : pattern p = pattern q
  · have hm : m + lengths q.1.val (r+d) = k := by rw [← size_of_pattern h]; exact delete_size ha
    obtain ⟨a',e',ha'⟩ := deletes_exists ht q hm
    rw [lift_columns ht A hs ha ha' h G H he,hd,Matrix.diagonal_apply]
    have he' : a = a' ↔ p = q := by
      constructor
      · rintro rfl
        exact insert_unique ha ha' (pattern_iff.mp h)
      · rintro rfl
        exact (deletes_unique ha ha').1
    simp only [he']
  · rw [gram_expand,gram_off h G A,if_neg (fun hpq => h (congrArg pattern hpq))]

end FourierSchur.CutInsert

end
end

-- Append Route Code
section

/-! # Algorithm 5.2. A flat encoding of the residual and the recorded lower rows

Zero denotes an unused slot. Positive codes store one plus the original
letter, or one plus the residual row offset by the alphabet cut. The
lower-row register is sparse in the original clock of the full tableau.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.AppendRoute
open HeckeEncoding HeckeSplit CutRatioDelete CutInsert
variable {k m r c d M : ℕ}

abbrev Digit (M : ℕ) := Fin (2*M+1)
abbrev Reg (M : ℕ) := Fin M → Digit M

def digit (M x : ℕ) : Digit M := if h : x ≤ 2*M then ⟨x,Nat.lt_succ_of_le h⟩ else 0

theorem digit_val {x : ℕ} (h : x ≤ 2*M) : (digit M x).val = x := by
  simp [digit,h]

def value (y : Residual k r c) (b : Bool) (i : Fin k) : ℕ :=
  Sum.elim Fin.val (r+·) (flat y b i)

theorem value_lt (y : Residual k r c) (b : Bool) (i : Fin k) :
    value y b i < r+c := by
  unfold value
  cases h : flat y b i with
  | inl a => exact a.isLt.trans_le (Nat.le_add_right ..)
  | inr j => exact Nat.add_lt_add_left (flat_lt _ _ _ _ h) r

def stream (M : ℕ) (y : Residual k r c) (b : Bool) : Reg M :=
  fun i => if h : i.val < k then digit M (value y b ⟨i.val,h⟩ + 1) else 0

def sparse (M u : ℕ) (p : Labels k c) (b : Bool) : Reg M :=
  fun i => if h : i.val < k then
    if u ≤ row p b ⟨i.val,h⟩ then digit M (row p b ⟨i.val,h⟩ + 1) else 0
  else 0

def residual (M : ℕ) (y : Residual k r c) : Reg M × Reg M :=
  (stream M y false, stream M y true)

def lower (M u : ℕ) (p : Labels k c) : Reg M × Reg M :=
  (sparse M u p false, sparse M u p true)

theorem stream_at (y : Residual k r c) (b : Bool) (hk : k ≤ M) (hc : r+c ≤ 2*M)
    (i : Fin k) :
    (stream M y b (Fin.castLE hk i)).val = value y b i + 1 := by
  simp only [stream,Fin.val_castLE,dif_pos i.isLt]
  exact digit_val ((value_lt y b i).trans_le hc)

theorem sparse_at (p : Labels k c) (u : ℕ) (b : Bool) (hk : k ≤ M) (hc : c ≤ 2*M)
    (i : Fin k) :
    (sparse M u p b (Fin.castLE hk i)).val = if u ≤ row p b i then row p b i + 1 else 0 := by
  simp only [sparse,Fin.val_castLE,dif_pos i.isLt]
  split
  · exact digit_val ((row_lt p b i).trans_le hc)
  · rfl

end FourierSchur.AppendRoute

end
end

-- Cut Law Step
section

/-! # Appending one row in the threshold split -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open Matrix
open HeckeEncoding (Labels)
open HeckeFactor (U U_spec)
open HeckeSplit (Residual)
open AlphabetMask (low)
open RowCut (Words filters)
open CutInsert (V trim)
open CutRatioSmall (small)
variable {k r d Δ M : ℕ} {t : ℝ}

/-- The conditional output law with the two prescribed sets of bottom
positions fixed. The retained paths can be shorter than the input. -/
def Trimmed (k r d : ℕ) (t : ℝ) : Prop :=
  ∀ p : Labels k (r+d+1), ∃ (m : ℕ) (x : Labels m (r+d)),
    ∀ f b i, i < d → input (trim f b p) b x (r+i) = input f b p (r+i) ∧
      ∀ (g : ℕ → ℝ) (u : Labels k (r+d+1)),
      ((V k r d t)ᴴ * Matrix.diagonal (fun z : Residual k r (d+1) => (g (output f b z i):ℂ)) * V k r d t) p u =
        if p = u then (expect (t⁻¹^2) d (fun l => g (l i)) r
          (input (trim f b p) b x) : ℂ) else 0

set_option maxHeartbeats 800000 in
theorem v_bound (ht : 1 < t) (hV : (V k r d t)ᴴ * V k r d t = 1)
    (hT : Trimmed k r d t) (f : ℕ) (b : Bool) {i : ℕ} (hi : Δ ≤ i) (hid : i ≤ d) :
    Bound (V k r d t) (left k r d f b i) (right k r d f b i) (tail t r Δ) := by
  rcases hid.eq_or_lt with rfl|hid
  · refine bound_eq _ hV _ _ (tail_nonneg ht r Δ) ?_
    intro y p hp
    exact Fin.ext (CutInsert.bottom_eq hp f b)
  · intro p
    obtain ⟨m,x,hx⟩ := hT p
    obtain ⟨he,hg⟩ := hx f b i hid
    refine ⟨fun g => expect (t⁻¹^2) d (fun l => g (l i)) r (input (trim f b p) b x),
      ?_,?_⟩
    · intro g u
      simp only [right]
      have e := hg g u
      rw [Matrix.mul_apply] at e ⊢
      simp only [Matrix.mul_diagonal] at e ⊢
      by_cases hpu : p = u <;> simpa only [hpu,if_false,if_true] using e
    have h : expect (t⁻¹^2) d
        (RowCut.mismatch (input (trim f b p) b x (r+i)) i) r (input (trim f b p) b x) ≤
        tail t r Δ := tail_input ht hi hid x (trim f b p) b (r:=r) rfl
    rw [he] at h
    simp only [left]
    exact h

theorem matched_comparison (ht : 1 < t) (hΔ : 0 < Δ) (hle : 2*Δ ≤ d)
    (hd : r+d ≤ 2*M) (hk : k ≤ M) (hV : (V k r d t)ᴴ * V k r d t = 1)
    (hT : Trimmed k r d t) :
    RowCut.Comparison (t⁻¹^2) Δ r (count k d) (4*M+4*M*M)
      (act (U (low r (d+1)) k t)) (act (V k r d t)) := by
  have hsub : Δ ≤ d := by omega
  let a := first k r d Δ
  let b := second k r d Δ
  let A := U (low r (d+1)) k t
  let B := V k r d t
  refine ⟨fun j => filters a b j (act A),fun j => filters a b j (act B),
    small t (r+Δ) (r+d),fun y => small t Δ d y.2,rfl,rfl,
    fun j _ => u_steps ht hsub k r j,
    fun j _ => all_steps ht hsub (fun f b _ => v_bound ht hV hT f b) j,
    (RowCut.filters_contract _ _ _ _).trans
      (act_contract _ (U_spec _ _ (zero_lt_one.trans ht)).2),
    (RowCut.filters_contract _ _ _ _).trans (act_contract _ hV),
    CutRatio.input_bound ht hΔ hle hd hk,CutRatio.output_bound ht hΔ hle hd hk,?_⟩
  exact filter_relation A B a b _ _ _ (fun p y h =>
    CutRatio.matched ht (by omega) hsub p y (matches_all p y h))

/-- Explicit polynomial factors for a single step and the whole row cut. -/
def cost (M : ℕ) : ℕ := 2*((M+1)*(2*(2*M+1)))*(2*M+1)+4*(4*M+4*M*M)

def scale (t : ℝ) (Δ : ℕ) : ℝ := (t⁻¹)^Δ / Real.sqrt (1-t⁻¹^2)

theorem scale_nonneg (ht : 1 < t) (Δ : ℕ) : 0 ≤ scale t Δ :=
  div_nonneg (pow_nonneg (inv_pos.mpr (zero_lt_one.trans ht)).le _) (Real.sqrt_nonneg _)

theorem step_bound (ht : 1 < t) (hΔ : 0 < Δ) (hle : 2*Δ ≤ d)
    (hd : r+d ≤ 2*M) (hk : k ≤ M) (hV : (V k r d t)ᴴ * V k r d t = 1)
    (hT : Trimmed k r d t) :
    ‖act (U (low r (d+1)) k t) - act (V k r d t)‖ ≤ (cost M:ℝ) * scale t Δ := by
  have h := single_error (sq_nonneg _) (q_lt ht) (matched_comparison ht hΔ hle hd hk hV hT)
  rw [RowCut.row_exponent ht,count_eq] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (scale_nonneg ht Δ)
  unfold cost
  norm_cast
  gcongr <;> omega

end FourierSchur.CutLaw

end
end

-- Init Packing
section

/-!
# Algorithm 5.3. Encoding the flag and the two words on the full output space

Inactive slots contain pairwise distinct letters beyond the real alphabet.
These are fixed points of the extended permutation, so the test at capacity
M detects exactly the collisions in the live prefix.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Classical
namespace FourierSchur.InitPacking
open Tableaux Model NandCompiler InitLayout Matrix
open BitCircuit (code)
open GateBounds (load)

variable {k M d : ℕ}

abbrev Sample (M d : ℕ) := Σ z : Index M, Word z.1.val d
abbrev Out (M d : ℕ) := Σ i : Fin (M+1), InitFlag.Register i.val d
abbrev Tail (M d : ℕ) := Word M (d+M) × Word M (d+M) × Bool × CosetRoute.V M
abbrev Output (M d : ℕ) := Fin (M+1) × Tail M d
abbrev Wide (M d : ℕ) := Data M × Word M (d+M)

def padded (z : Sample M d) : Wide M d :=
  (data z.1,CosetPad.pad (Nat.le_of_lt_succ z.1.1.isLt) z.2)

def words (h : k ≤ M) : InitFlag.Register k d → Tail M d
  | Sum.inl (y,x) => (CosetPad.pad h y,CosetPad.pad h x,false,fun _ => 0)
  | Sum.inr (g,y,x) => (CosetPad.pad h y,CosetPad.pad h x,true,
      CosetCode.images (CosetPad.perm h g))

def frame (v : Out M d) : Output M d :=
  (v.1,words (Nat.le_of_lt_succ v.1.isLt) v.2)

def addr (z : Sample M d) : Out M d := ⟨z.1.1,InitFlag.label z.1.2 z.2⟩

theorem words_injective (h : k ≤ M) : Function.Injective (words (d:=d) h) := by
  rintro (⟨y,x⟩|⟨g,y,x⟩) (⟨v,u⟩|⟨f,v,u⟩) he <;>
    simp [words,(CosetPad.pad_injective h).eq_iff,(CosetPad.perm_injective h).eq_iff,
      (CosetCode.images_injective M).eq_iff] at he ⊢ <;> tauto

theorem frame_injective : Function.Injective (@frame M d) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  have h : i = j := congrArg Prod.fst he
  subst j
  exact congrArg (Sigma.mk i) (words_injective (Nat.le_of_lt_succ i.isLt)
    (congrArg Prod.snd he))

def enc (M d : ℕ) : Out M d ↪ Bits (BitCircuit.width (Output M d)) :=
  ⟨fun v => code (frame v),fun _ _ he => frame_injective (BitCircuit.Encoding.inj he)⟩

theorem collision (h : k ≤ M) (x : Word k d) :
    Function.Injective (CosetPad.pad h x) ↔ Function.Injective x := by
  constructor
  · intro hp i j he
    have hh : CosetPad.pad h x (Fin.castLE h i) = CosetPad.pad h x (Fin.castLE h j) := by
      apply Fin.ext
      rw [CosetPad.pad_at,CosetPad.pad_at,he]
    exact Fin.castLE_injective h (hp hh)
  · intro hx i j he
    have hh := congrArg Fin.val he
    by_cases hi : i.val < k
    · rw [CosetPad.pad_lt _ _ _ hi] at hh
      by_cases hj : j.val < k
      · rw [CosetPad.pad_lt _ _ _ hj] at hh
        have hh' := congrArg Fin.val (hx (Fin.ext hh))
        exact Fin.ext hh'
      · rw [CosetPad.pad_ge _ _ _ (not_lt.mp hj)] at hh
        omega
    · rw [CosetPad.pad_ge _ _ _ (not_lt.mp hi)] at hh
      by_cases hj : j.val < k
      · rw [CosetPad.pad_lt _ _ _ hj] at hh
        omega
      · rw [CosetPad.pad_ge _ _ _ (not_lt.mp hj)] at hh
        exact Fin.ext (by omega)

theorem entry (z : Index M) (v : Out M d) :
    InitCoherent.start M d v z =
      ∑ x : Word z.1.val d, if addr ⟨z,x⟩ = v then InitFlag.amplitude z.1.val d else 0 := by
  obtain ⟨i,g⟩ := z
  obtain ⟨j,w⟩ := v
  by_cases h : j = i
  · subst j
    rw [InitCoherent.start,Matrix.blockDiagonal'_apply_eq]
    simp [InitFlag.J,addr]
  · rw [InitCoherent.start,Matrix.blockDiagonal'_apply_ne _ _ _ h]
    symm
    exact Finset.sum_eq_zero fun x _ => if_neg fun e => h (congrArg Sigma.fst e.symm)

abbrev state (M d : ℕ) := Space (BitCircuit.width (Output M d))

def signal (d : ℕ) (x : Input M) : state M d :=
  load (enc M d) ((InitCoherent.start M d) *ᵥ x.val)

def desired (d : ℕ) (x : Input M) : state M d :=
  load (enc M d) ((InitCoherent.target M d) *ᵥ x.val)

theorem expansion (d : ℕ) (x : Input M) :
    signal d x =
      ∑ z : Index M, x.val z • ∑ y : Word z.1.val d,
        InitFlag.amplitude z.1.val d • ket (code (frame (addr ⟨z,y⟩))) := by
  rw [signal,SignPost.load_eq]
  simp only [Matrix.mulVec,dotProduct,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp only [entry,Finset.sum_mul,Finset.sum_smul,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [ite_mul,zero_mul,ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,
    if_true,mul_comm (InitFlag.amplitude _ _),mul_smul]
  rfl

theorem difference (d : ℕ) (x : Input M) :
    signal d x - desired d x =
      load (enc M d) ((InitCoherent.start M d - InitCoherent.target M d) *ᵥ x.val) := by
  simp only [signal,desired,Matrix.sub_mulVec,SignPost.load_eq,Pi.sub_apply,sub_smul,
    Finset.sum_sub_distrib]

theorem error (hd : 0 < d) (hm : M ≤ d) (x : Input M) :
    ‖signal d x - desired d x‖ ≤ 2*(M:ℝ)/Real.sqrt d := by
  rw [difference,Coherent.load_norm]
  let D := InitCoherent.start M d - InitCoherent.target M d
  have hl := D.toEuclideanLin.toContinuousLinearMap.le_opNorm (WithLp.toLp 2 x.val)
  rw [x.property,mul_one] at hl
  apply hl.trans
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),div_pow,mul_pow,
    Real.sq_sqrt (by positivity)]
  exact (InitCoherent.initialization hd hm).trans_eq (by ring)

end FourierSchur.InitPacking

end
end

-- Query Rotation Round
section

/-! # Lemma 6.1. The two-pole model of an entire chronological comb round -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.QueryRotation
open Finset QueryCapacity WordCasimir TransportNorm TransportLevel PrefixCoordinates
open MixedConnection ConnectionCommute
variable {d k K : ℕ} {h D : ℝ}

theorem round (e : Fin K ≃ Sites k) (hD : 0 < D)
    {fs : List (HilbertConnection.Op (Space (Sites k) (Fin d)))}
    (hr : Round univ h fs) :
    ∃ (b : Bool) (H : Fin (Nat.clog 2 k+1) → Op (V K d)),
      (∀ j, Fixed ((zone k b).map e.symm.toEmbedding) (Prod.fst ∘ e) (D:ℂ)⁻¹ (H j)) ∧
      (∀ j, Routed e (Nat.clog 2 k) (zone k b) Prod.fst (D:ℂ)⁻¹ (H j)) ∧
      Phi ((-D*h) • ∑ i : Fin (Nat.clog 2 k), Complex.I • QueryFlow.global e (H i.succ))
        ((-D*h) • (Complex.I • QueryFlow.global e (H 0))) fs.reverse.prod := by
  obtain ⟨_,hl,b,A,B,hd,hp,he,hw,ht⟩ := hr
  have hb : ∀ i ∈ zone k b, ∀ j ∈ zone k b, i.1 = j.1 :=
    fun _ hi _ hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  obtain ⟨H,hH,hX,hY,hR⟩ := global_routed e hD (b:=Prod.fst) hb d h hl hd he hw
  refine ⟨b,H,hH,hR,?_⟩
  rw [← hX,← hY]
  exact Steps.phi hd hp hw ht

end FourierSchur.QueryRotation

end
end

-- Interaction Layer Width Axis
section

/-! A specified pair of masks for the actual generator, without choosing a routing. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.InteractionLayerAddress
open Finset QueryRotation QueryCapacity WordCasimir QueryFlow MixedConnection
open TransportWords TransportBracket DyadicPrefix
variable {S : Type} [Fintype S] [DecidableEq S] {k d n : ℕ} {E : Finset S}

def blocks (P : Fin (2^n) → S → ℂ) (j : Fin (2^n)) := univ.filter (fun s => P j s ≠ 0)

theorem exact_masks (e : Fin k ≃ S) (o : S → Bool) (δ : ℂ) (d : ℕ)
    (P Q : Fin (2^n) → S → ℂ) (hp : ∀ j, BitsOn E (P j)) (hq : ∀ j, BitsOn E (Q j))
    (hc : Pulse (QueryCapacity.mask (univ : Finset (Fin d)) P Q)) :
    Pulse (fun j => ⟨blocks P j,blocks Q j,(univ : Finset (Fin d))⟩) ∧
    (∀ j, blocks P j ∪ blocks Q j ⊆ E) ∧
    global e (∑ j, ham (letters (d := d) (o ∘ e)) δ (P j ∘ e) (Q j ∘ e) 1 1) =
      δ • ∑ j, coupling o (blocks P j) (blocks Q j) univ := by
  refine ⟨hc,?_,?_⟩
  · intro j
    exact union_subset (fun _ hs => ((hp j _).resolve_left (mem_filter.mp hs).2).2)
      (fun _ hs => ((hq j _).resolve_left (mem_filter.mp hs).2).2)
  rw [map_sum,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [ham,map_smul,Pi.one_apply,one_mul,coupling_global e,blocks,(hp j).eq e,(hq j).eq e]

variable {m : ℕ} (hl : m ≤ 2^n) (A B : Fin m → Finset S)

def family (i : Fin (n+1)) :
    (Fin (2^n) → S → ℂ) × (Fin (2^n) → S → ℂ) :=
  let C := fun l => A l ∪ B l
  let f := label hl C
  Fin.cases (oneBlock f (active A),oneBlock f (active B))
    (fun l => (leftHalf f (active C) l,rightHalf f (active A) l)) i

omit [Fintype S] in
theorem exclusive (hd : ∀ i, Disjoint (A i) (B i))
    (hp : Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j))) (s : S) :
    active A s * active B s = 0 := by
  by_cases h : ∃ i, s ∈ A i
  · obtain ⟨i,hi⟩ := h
    have h' : ¬ ∃ j, s ∈ B j := by
      rintro ⟨j,hj⟩
      by_cases e : i = j
      · subst j
        exact disjoint_left.mp (hd i) hi hj
      · exact disjoint_left.mp (hp e) (mem_union_left _ hi) (mem_union_right _ hj)
    simp [active,h']
  · simp [active,h]

def left (i : Fin (n+1)) := blocks (family hl A B i).1
def right (i : Fin (n+1)) := blocks (family hl A B i).2

theorem binary (d : ℕ) (hd : ∀ i, Disjoint (A i) (B i))
    (he : ∀ i, A i ∪ B i ⊆ E)
    (hp : Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j)))
    (i : Fin (n+1)) :
    (∀ j, BitsOn E ((family hl A B i).1 j)) ∧
    (∀ j, BitsOn E ((family hl A B i).2 j)) ∧
    Pulse (QueryCapacity.mask (univ : Finset (Fin d))
      (family hl A B i).1 (family hl A B i).2) := by
  let f := label hl (fun i => A i ∪ B i)
  have hA := active_bits (A := A) (fun i => subset_union_left.trans (he i))
  have hB := active_bits (A := B) (fun i => subset_union_right.trans (he i))
  cases i using Fin.cases with
  | zero => exact ⟨hA.pick f,hB.pick f, siblings _ f _ _ (exclusive A B hd hp)⟩
  | succ l =>
    have hu := active_bits he
    refine ⟨?_,?_,QueryCapacity.dyadic _ f _ _ l⟩
    · exact fun j => hu.mul (q := fun s => Dyadic.p n l j (f s)) fun s =>
        Dyadic.p_binary n l j (f s)
    · exact fun j => hA.mul (q := fun s => Dyadic.q n l j (f s)) fun s =>
        Dyadic.q_binary n l j (f s)

end FourierSchur.InteractionLayerAddress

end
end

-- Tensor Action
section

/-! # Lemma 3.3. Pushing tensor coefficients into the joint occupation space -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorAction
open Matrix Finset Tableaux ShearGatesFactors ShearEndAction ShearEndUnitary
open scoped Classical
variable {k l a : ℕ}

/-- Count the labelled letters in each row, leaving the auxiliary modes empty. -/
def tagcount (hk : k ≤ l) (r z : Word k a) : ↥(cutoff a l) :=
  (ShearEndJoint.signal a l).symm
    ⟨Shears.counts (fun i => (r i,z i)), by rw [Shears.counts_total]; exact hk⟩

theorem count_apply (hk : k ≤ l) (r z : Word k a) (i j : Fin a) :
    (tagcount hk r z).val (Sum.inl (i,j)) = #{b | r b = i ∧ z b = j} := by
  change Shears.counts (fun b => (r b,z b)) (i,j) = _
  simp only [Shears.counts,Fintype.card_subtype,Prod.mk.injEq]

def weight (hk : k ≤ l) (r z : Word k a) : ℂ :=
  ∏ i, (Real.sqrt (Nat.multinomial univ
    (fun j => (tagcount hk r z).val (Sum.inl (i,j)))) : ℂ)

theorem weight_ne (hk : k ≤ l) (r z : Word k a) : weight hk r z ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i _ => Complex.ofReal_ne_zero.mpr ?_
  exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.multinomial_pos _ _))).ne'

def compress (hk : k ≤ l) (r : Word k a) (f : Word k a → ℂ) : Occupation a l :=
  WithLp.toLp 2 fun u => ∑ z, if tagcount hk r z = u then f z / weight hk r z else 0

theorem compress_apply (hk : k ≤ l) (r : Word k a) (f : Word k a → ℂ)
    (u : ↥(cutoff a l)) : compress hk r f u =
    ∑ z, if tagcount hk r z = u then f z / weight hk r z else 0 := by
  rfl

theorem sum_compress {E : Type} [AddCommMonoid E] [Module ℂ E] (hk : k ≤ l)
    (r : Word k a) (f : Word k a → ℂ) (H : ↥(cutoff a l) → E) :
    ∑ u, compress hk r f u • H u = ∑ z, (f z / weight hk r z) • H (tagcount hk r z) := by
  simp only [compress_apply,Finset.sum_smul,ite_smul,zero_smul]
  rw [sum_comm]
  simp

end FourierSchur.TensorAction

end
end

-- Tensor Shear Labels
section

/-! Section 8. The data array is letter-major. Its coordinate in the
two-array shear simulation has the row first and the letter second. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorShear
open LabelConversion LinearOccupationParallel LinearOccupationSort
open ShearEndWires (modes)
variable {l a : ℕ}

def label (u : ↥(ShearEndAction.cutoff a l)) : Labels (a*a) :=
  fun i => BitVec.ofNat _ (u.val (Sum.inl ((coord i).2,(coord i).1)))

theorem label_slot (u : ↥(ShearEndAction.cutoff a l)) (j r : Fin a) :
    label u (slot j r) = BitVec.ofNat _ (u.val (Sum.inl (r,j))) := by
  rw [label,coord_slot]

def fee (a : ℕ) := modes a * (bits (modes a)*2+2)

end FourierSchur.TensorShear

end
end

-- Interaction Layer Width Tables
section

/-! The same branch address stores every signed clock needed by a word.
The reads below use the very same index for each coherent branch. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.InteractionLayerAddress
open Model BitCircuit QueryPulse ElementaryFixed
open InteractionLayerEvolve (Copies)
variable {J : Type} {a q m l : ℕ} {τ : J → Bits a}

def clocks (p l : ℕ) (z : J → RegisterWord q m) (j : J) (i : Fin l) : W p :=
  match (z j)[i.val]? with
  | some w => quant p (-val w.2)
  | none => 0

def labelWithClocks (τ : J → Bits a) (p l : ℕ) (z : J → RegisterWord q m) (j : J) :=
  NandCompiler.join (τ j) (code (clocks p l z j))

theorem retains (hτ : Function.Injective τ) (p l : ℕ) (z : J → RegisterWord q m) :
    Function.Injective (labelWithClocks τ p l z) := by
  intro i j he
  apply hτ
  funext u
  exact (NandCompiler.join_left (τ i) (code (clocks p l z i)) u).symm.trans
    ((congrFun he _).trans (NandCompiler.join_left (τ j) (code (clocks p l z j)) u))

theorem clock_read (p : ℕ) (z : J → RegisterWord q m) (hl : ∀ j, (z j).length ≤ l)
    (i : Fin q) (t : J → W m) (ht : Tables z i t) :
    Copies (labelWithClocks τ p l z) (fun j => code (quant p (-val (t j)))) := by
  obtain ⟨u,hu⟩ := ht
  cases isEmpty_or_nonempty J with
  | inl he => exact fun _ => .inr ⟨false,fun j => (he.false j).elim⟩
  | inr hn =>
    obtain ⟨j⟩ := hn
    have h : u < l := ((List.getElem?_eq_some_iff.mp (hu j)).choose).trans_le (hl j)
    have hr : (fun a => quant p (-val (t a))) = fun a => clocks p l z a ⟨u,h⟩ := by
      funext a
      simp only [clocks,hu]
    change Copies (labelWithClocks τ p l z) (fun a => code ((fun j => quant p (-val (t j))) a))
    rw [hr]
    exact (Copies.snd τ (fun a => code (clocks p l z a))).trans
      (Copies.get (clocks p l z) ⟨u,h⟩)

end FourierSchur.InteractionLayerAddress

end
end

-- Query Pulse Threshold Base
section

/-! # Lemma 6.1. Explicit simultaneous thresholds for the routed pulse reduction -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.QueryPulseThreshold
open QuerySegments QueryPhysical QuerySegmentsBank

variable {k L p m r d w M b G R f t : ℕ} {C D A h δ Z : ℝ}

def threshold (A C : ℝ) (r : ℕ) : ℕ :=
  max (max 4 (2*⌈C⌉₊ + 2))
    (max ⌈2*((A+1) + 1 + (1+12*(C+1)))⌉₊
      (2 * Nat.factorial (depth 2 9 r (A+1) (5*(C+1)+1) + 4)))

theorem base (hL : threshold A C r ≤ L) : 4 ≤ L ∧ 2*⌈C⌉₊ + 2 ≤ L :=
  max_le_iff.mp (max_le_iff.mp hL).1

theorem params (hA : 1 ≤ A) (hC : 1 ≤ C) (hL : threshold A C r ≤ L) :
    Parameters L 2 9 r (A+1) (5*(C+1)+1) (1+12*(C+1)) := by
  have hh := max_le_iff.mp (max_le_iff.mp hL).2
  exact ⟨(base hL).1,by linarith,by linarith,(Nat.le_ceil _).trans (Nat.cast_le.mpr hh.1),hh.2⟩

theorem binary (hM : (M:ℝ) ≤ Real.exp (C*L)) : M ≤ 2^(2*⌈C⌉₊*L) := by
  have he := QueryPrecision.precision C L
  rw [neg_mul,Real.exp_neg] at he
  have hh := (inv_le_inv₀ (by positivity) (Real.exp_pos _)).mp he
  unfold QueryPrecision.bits at hh
  exact_mod_cast hM.trans hh

theorem digits (hL : threshold A C r ≤ L) (hM : (M:ℝ) ≤ Real.exp (C*L)) :
    Nat.clog 2 M + 1 ≤ L^2 ∧ Nat.clog 2 (2*(2*M)) ≤ L^2 := by
  obtain ⟨hl,hc⟩ := base hL
  have hb := binary hM
  have hb' : 2*(2*M) ≤ 2^(2 + 2*⌈C⌉₊*L) := by
    rw [pow_add]
    exact (by omega : 2*(2*M) = 2^2*M).trans_le (Nat.mul_le_mul_left _ hb)
  have hu : 2*⌈C⌉₊*L + 2 ≤ L^2 := by
    have hh := Nat.mul_le_mul_right L hc
    rw [add_mul] at hh
    rw [sq]
    omega
  have h₁ := Nat.clog_le_of_le_pow hb
  have h₂ := Nat.clog_le_of_le_pow hb'
  omega

theorem doubled (hL : 1 ≤ L) (hk : (k:ℝ) ≤ Real.exp (C*L)) :
    ((2*k:ℕ):ℝ) ≤ Real.exp ((C+1)*L) := by
  push_cast
  rw [add_mul,one_mul,Real.exp_add,mul_comm]
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  exact mul_le_mul hk (by linarith [Real.add_one_le_exp (L:ℝ)]) (by norm_num) (Real.exp_pos _).le

def bits (L : ℕ) (A C : ℝ) (e : ℕ) := QueryPrecision.bits (A+1+e+6*C+6) L

theorem call_accuracy {D : ℕ} (hL : 1 ≤ L) (hM : (M:ℝ) ≤ Real.exp (C*L))
    (hd : (d:ℝ) ≤ Real.exp (C*L)) (hD : 0 < D) (e : ℕ)
    (hδ : δ ≤ Real.exp (-(A+1+e+2*C+6)*L)) :
    accuracy (bits L A C e) M d D δ ≤ Real.exp (-(A+1+e)*L) :=
  exp_bound hL hM hd hD hδ

theorem price_estimate {y : ℕ} (hy : 1 ≤ y) (hc : Nat.clog 2 M+1 ≤ y)
    (hr : Nat.clog 2 (2*(2*M)) ≤ y) (hb : b ≤ y) (hG : G ≤ y)
    (hR : R ≤ y) (hf : f ≤ M*y) :
    price M b G R f ≤ M * y^4 * 16080018 := by
  have ha : 2*f ≤ M*y^4*2 := by
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (hf.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow
      (by decide) _)))
  have hu : 2 * routeFee (2*M) b ≤ M*y^4*16080000 := by
    unfold routeFee
    calc
      _ ≤ 2 * (2010000*(2*M)*(y+y)*y^3) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add hb hr)) (Nat.pow_le_pow_left hr _))
      _ = _ := by ring
  have hv : capBill M * G * (1+R) ≤ M*y^4*16 := by
    unfold capBill
    calc
      _ ≤ 2*(y*(4*M))*y*(y+y) := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)) hG) (Nat.add_le_add hy hR)
      _ = M*y^3*16 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy (by decide)))
  unfold price fee
  omega

theorem cost_bound (hL : threshold A C r ≤ L) (hM : (M:ℝ) ≤ Real.exp (C*L))
    (ht : 2 ≤ t) (hb : b ≤ L^t) (hG : G ≤ L^t) (hR : R ≤ L^t) (hf : f ≤ M*L^t) :
    price M b G R f ≤ M * L^(4*t+12) := by
  obtain ⟨hc,hr⟩ := digits hL hM
  have hl := (base hL).1
  have hy : 1 ≤ L^t := Nat.one_le_pow _ _ (by omega)
  have ht' : L^2 ≤ L^t := Nat.pow_le_pow_right (by omega) ht
  have h₀ : 16080018 ≤ L^12 := (by decide : 16080018 ≤ 4^12).trans (Nat.pow_le_pow_left hl _)
  refine (price_estimate hy (hc.trans ht') (hr.trans ht') hb hG hR hf).trans ?_
  rw [pow_add, mul_comm 4 t, pow_mul, ← mul_assoc]
  exact Nat.mul_le_mul_left _ h₀

theorem total_cost (hL : threshold A C r ≤ L) (hM : (M:ℝ) ≤ Real.exp (C*L))
    (ht : 2 ≤ t) (hb : b ≤ L^t) (hG : G ≤ L^t) (hR : R ≤ L^t)
    (hf : f ≤ M*L^t) (e : ℕ) :
    L^e * price M b G R f ≤ M * L^(e+4*t+12) := by
  rw [Nat.add_assoc, pow_add, mul_left_comm M]
  exact Nat.mul_le_mul_left _ (cost_bound hL hM ht hb hG hR hf)
end FourierSchur.QueryPulseThreshold

end
end

-- Query Segments Flags
section

/-! # One forward table implements all four orientations of a phase-correction query -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.QuerySegmentsFlags
open QuerySegmentsConjugate PrefixCoordinates QueryPhysical QueryPulse Model
open PhaseLogCalls PhaseLogRetained
open Matrix HeckeEncoding HeckeTensor PhaseLogHecke
open scoped ComplexConjugate

abbrev U (k d : ℕ) := MixedConnection.Space (Sites k) (Fin d)
abbrev Mat (k d : ℕ) := Matrix (Register k d) (Register k d) ℂ

variable {k d n B : ℕ} {X J : Type} {δ : ℝ}

theorem op_conj (S : Mat k d) (v : U k d) :
    op k d (S.map star) (bar v) = bar (op k d S v) := by
  apply PiLp.ext
  intro x
  simp [op_apply,mulVec,dotProduct,bar_apply]

theorem adjoint (S : Mat k d) (hs : S ∈ unitary (Mat k d)) (v : U k d) :
    op k d S (op k d Sᴴ v) = v := by
  change (op k d S * op k d Sᴴ) v = _
  rw [← map_mul,show S * Sᴴ = 1 from hs.2,map_one]
  rfl

def mirror (b : Bool) (v : U k d) := if b then bar v else v

def start (q : Query) (S : ℝ → Mat k d) (v : U k d) :=
  mirror q.conjugate (if q.inverse then op k d (PhaseLogCalls.gate S q) v else v)

theorem gate_start (q : Query) (S : ℝ → Mat k d)
    (hs : S q.parameter ∈ unitary (Mat k d)) (v : U k d) :
    op k d (S q.parameter) (start q S v) =
      mirror q.conjugate (if q.inverse then v else op k d (PhaseLogCalls.gate S q) v) := by
  rcases q with ⟨p,c,b⟩
  cases c <;> cases b
  · rfl
  · exact adjoint _ hs _
  · change op k d (S p) (bar v) = bar (op k d ((S p).map star) v)
    simpa only [bar_twice] using (congrArg bar (op_conj (S p) (bar v))).symm
  · have he : ((S p).map star)ᴴ = (S p)ᴴ.map star := by ext; simp
    change op k d (S p) (bar (op k d ((S p).map star)ᴴ v)) = bar v
    have hb : bar (op k d ((S p)ᴴ.map star) v) = op k d (S p)ᴴ (bar v) := by
      simpa only [bar_twice] using congrArg bar (op_conj (S p)ᴴ (bar v))
    rw [he,hb]
    exact adjoint (S p) hs (bar v)

variable [Fintype J] (P : PiLp 2 (fun _ : J => U k d) →ₗᵢ[ℂ] Model.Space n)

def RealEncoding : Prop :=
  ∀ v : J → U k d, pack P (fun j => bar (v j)) = bar (pack P v)

theorem mirrored_io (hP : RealEncoding P) (b : Bool) (x y : X → J → U k d)
    (h : TwoWay (fun i => pack P (fun j => mirror b (x i j)))
      (fun i => pack P (fun j => mirror b (y i j))) B δ) :
    TwoWay (fun i => pack P (x i)) (fun i => pack P (y i)) B δ := by
  cases b
  · exact h
  · have hc := conjugated h
    simp only [mirror,if_true,hP _,bar_twice] at hc
    exact hc

theorem oriented (hP : RealEncoding P) (c b : Bool) (q : J → Query)
    (hc : ∀ j, (q j).conjugate = c) (hb : ∀ j, (q j).inverse = b)
    (S : ℝ → Mat k d) (hs : ∀ j, S (q j).parameter ∈ unitary (Mat k d))
    (v : X → J → U k d)
    (h : TwoWay (fun x => pack P (fun j => start (q j) S (v x j)))
      (fun x => pack P (fun j => op k d (S (q j).parameter)
        (start (q j) S (v x j)))) B δ) :
    TwoWay (fun x => pack P (v x))
      (fun x => pack P (fun j => op k d (PhaseLogCalls.gate S (q j)) (v x j))) B δ := by
  have hu (j : J) := gate_start (q j) S (hs j)
  simp only [hu] at h
  simp only [start,hc,hb] at h
  cases b
  · exact mirrored_io P hP c _ _ h
  · exact both (QuerySegmentsBank.two_way (mirrored_io P hP c (fun x j => op k d (PhaseLogCalls.gate S (q j)) (v x j)) v h)).symm

end FourierSchur.QuerySegmentsFlags

end
end

-- Interaction Layer Layout
section

/-! Already addressed pulse slots on the retained wires of the bank.
The cost of preparing those wires is charged to the two Reach witnesses.
The unused routing array is initialized exactly and counted at its full
width. Every slot in requests, including each inactive one, still runs. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLayout
open Model Control QueryPhysical QueryCapacity BitCircuit ShuffleLift
open NandCompiler (zeros ket join expand clean_ket)
variable {p K j D n m t a b M r f : ℕ} {X : Type}
  {q : List (ℕ × ℕ)} {x y : X → Space n}

theorem zero_pair (p K j D : ℕ) : idealStep p K j D 0 0 := by
  refine ⟨fun _ => 0,fun _ => 0,?_,?_,?_,?_⟩
  · intro c hc
    contradiction
  · intro c hc
    contradiction
  · simp [state]
  · simp [state,pulse]

theorem step_slot (h : Step p K j D x y) (e : Model.Layout m n a) (z : Bits a) :
    Step p K j D (fun i => slot e z (x i)) (fun i => slot e z (y i)) := by
  obtain ⟨l,u,hu⟩ := h
  refine ⟨l+a,nest e u,?_⟩
  intro i s
  obtain ⟨w,v,rfl⟩ := GridFlagAux.pack_surj (flat l a) s
  rw [split_nest,split_nest,slot_block,slot_block]
  split
  · exact hu i v
  · rw [map_zero,PiLp.zero_apply]
    exact zero_pair _ _ _ _

theorem schedule_slot (h : Schedule p D q x y) (e : Model.Layout m n a) (z : Bits a) :
    Schedule p D q (fun i => slot e z (x i)) (fun i => slot e z (y i)) := by
  induction q generalizing x with
  | nil =>
    change x = y at h
    subst x
    rfl
  | cons u l ih =>
    obtain ⟨K,j⟩ := u
    obtain ⟨v,hv,hl⟩ := h
    exact ⟨_,step_slot hv e z,ih hl⟩

def vacant (m b : ℕ) : Capacity.Layout m b :=
  ⟨fun _ => 0,fun _ _ => 0,by simp,
    ⟨fun i => Fin.elim0 i.2,fun i => Fin.elim0 i.2⟩⟩

def retained (m b : ℕ) (s : Bits t) : RecordSet m b t := (s,vacant m b,fun _ _ => 0)

theorem code_zero (d : ℕ) [NeZero d] :
    code (0 : Fin d) = zeros (width (Fin d)) := by
  funext i
  rw [LabelRankBits.code_fin]
  simp [zeros]

theorem raw_zero (m b : ℕ) :
    code (CapacityInput.input (vacant m b)) = zeros (width (Raw m b)) := by
  funext i
  obtain ⟨⟨k,l⟩,rfl⟩ := (loc (Fin m) (width (CapacityInput.Record m b))).surjective i
  have he : k ∉ Set.range (vacant m b).addr := by
    rintro ⟨a,_⟩
    exact Fin.elim0 a.2
  rw [code_loc,CapacityInput.input,Capacity.packed_blank _ _ he]
  simp only [CapacityInput.trim,Capacity.blank,GridFlagAux.code_pair,code_zero,width_product,
    GridFlagAux.pack_zero]
  rfl

theorem packed (m b : ℕ) (u : X → Space t) :
    Reach u (packedState (fun _ s => retained m b s) (fun x s => u x s)) (width (Raw m b)) := by
  let a := width (Raw m b)
  refine ⟨t+a,Nat.le_add_right ..,le_rfl,le_rfl,Nat.le_add_right ..,[],Nat.zero_le _,?_⟩
  intro i
  rw [ReachPad_self,ReachPad_add]
  change clean t a (u i) = _
  conv_lhs => rw [← expand (u i)]
  rw [map_sum,packedState]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul,clean_ket]
  change _ = u i s • ket (join s (code (CapacityInput.input (vacant m b))))
  rw [raw_zero]

def sortedBits (m b : ℕ) :=
  code (CapacityPayload.replace (vacant m b) (fun _ _ => 0))

theorem sorted_eq (m b : ℕ) (u : X → Space t) :
    sortedState (fun _ s => retained m b s) (fun x s => u x s) =
      fun i => slot (flat t (width (Sorted m b))) (sortedBits m b) (u i) := by
  funext i
  conv_rhs => rw [← expand (u i)]
  rw [map_sum,sortedState]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul,slot_ket]
  rfl

theorem of_schedule {u v : X → Space t} {sizes : Finset ℕ}
    (hs : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ r)
    (hx : Reach x u f) (hy : Reach y v f) (hz : Schedule p D (requests M sizes) u v) :
    QuerySegmentsBank.Layout p M r D b (f+width (Raw (2*M) b)) x y := by
  refine ⟨Bits t,inferInstance,t,sizes,fun _ s => retained (2*M) b s,
    fun _ s => retained (2*M) b s,fun i s => u i s,fun i s => v i s,hs,hj,
    hx.trans (packed _ _ u),hy.trans (packed _ _ v),?_⟩
  rw [sorted_eq,sorted_eq]
  exact schedule_slot hz _ _

theorem overhead (M b : ℕ) :
    width (Raw (2*M) b) = 2*M * (3*Nat.clog 2 (4*M+1)+b) := by
  simp only [Raw,CapacityInput.Record,width_function,width_product,Fintype.card_fin,
    CapacityCircuit.word_width]
  change 2*M*(Nat.clog 2 (2*(2*M)+1) +
    (Nat.clog 2 (2*(2*M)+1)+(Nat.clog 2 (2*(2*M)+1)+b))) = _
  rw [show 2*(2*M) = 4*M by omega]
  ring

end FourierSchur.InteractionLayerLayout

end
end

-- Interaction Layer Price Paid
section

/-! Coherent error and physical charges for one and the same circuit.
Ordinary gates and auxiliary wires have bound B, the sum of squared
dimensions has bound F, and each dimension has bound H. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.InteractionLayerPrice
open Model QueryPhysical
variable {X Y : Type} {n m k B C F G R : ℕ} {H J δ ε : ℝ} {lib : QueryPhysical.Library}
    {x : X → Space n} {y : X → Space m} {z : X → Space k}

def Paid (lib : QueryPhysical.Library) (x : X → Space n) (y : X → Space m)
    (B F : ℕ) (H δ : ℝ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, N ≤ n+B ∧ N ≤ m+B ∧
    ∃ c : Circuit N, ∃ g ≤ B, ∃ l : List ℕ, squares l ≤ F ∧
    (∀ b ∈ l, (b:ℝ) ≤ H) ∧ Billed (Extended lib) c g l ∧
    ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ

theorem Paid.close (h : Paid lib x y B F H δ) (hp : Priced lib R) :
    Close x y (B+F*R) δ := by
  obtain ⟨N,hx,hy,ha,hb,c,g,hg,l,hl,_,hbill,he⟩ := h
  exact ⟨N,hx,hy,by omega,by omega,c,(priced (extended_priced hp) hbill).trans
    (Nat.add_le_add hg (Nat.mul_le_mul_right R hl)),he⟩

theorem Paid.ordinary (h : Close x y B δ) : Paid lib x y B 0 H δ := by
  obtain ⟨N,hx,hy,ha,hb,c,hc,he⟩ := h
  exact ⟨N,hx,hy,ha,hb,c,c.length,hc,[],le_rfl,by simp,.gates c,he⟩

theorem Paid.reindex (h : Paid lib x y B F H δ) (f : Y → X) :
    Paid lib (fun i => x (f i)) (fun i => y (f i)) B F H δ := by
  obtain ⟨N,hx,hy,ha,hb,c,g,hg,l,hl,hm,hbill,he⟩ := h
  exact ⟨N,hx,hy,ha,hb,c,g,hg,l,hl,hm,hbill,fun i => he (f i)⟩

theorem Paid.mono (h : Paid lib x y B F H δ) (hb : B ≤ C) (hf : F ≤ G)
    (hm : H ≤ J) (hδ : δ ≤ ε) : Paid lib x y C G J ε := by
  obtain ⟨N,hx,hy,ha,hw,c,g,hg,l,hl,hd,hbill,he⟩ := h
  exact ⟨N,hx,hy,by omega,by omega,c,g,hg.trans hb,l,hl.trans hf,
    fun b h => (hd b h).trans hm,hbill,fun i => (he i).trans hδ⟩

theorem Paid.symm (h : Paid lib x y B F H δ) : Paid lib y x B F H δ := by
  obtain ⟨N,hx,hy,ha,hb,c,g,hg,l,hl,hm,hbill,he⟩ := h
  refine ⟨N,hy,hx,hb,ha,dagger c,g,hg,l.reverse,by simpa [squares] using hl,
    fun b h => hm b (List.mem_reverse.mp h),hbill.dagger,?_⟩
  intro i
  rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact he i

theorem Paid.trans (h : Paid lib x y B F H δ) (h' : Paid lib y z C G H ε) :
    Paid lib x z (B+C) (F+G) H (δ+ε) := by
  obtain ⟨N,hx,hy,h₁,h₂,c,g,hg,l,hl,hd,hbill,he⟩ := h
  obtain ⟨M,hy',hz,h₃,h₄,d,g',hg',l',hl',hd',hbill',hf⟩ := h'
  have hN : N ≤ max N M := le_max_left _ _
  have hM : M ≤ max N M := le_max_right _ _
  obtain ⟨p,_,hp,ep⟩ := hbill.pad hN
  obtain ⟨q,_,hq,eq⟩ := hbill'.pad hM
  refine ⟨max N M,hx.trans hN,hz.trans hM,by omega,by omega,p++q,g+g',
    Nat.add_le_add hg hg',l++l',by rw [squares_append]; exact Nat.add_le_add hl hl',
    fun b h => (List.mem_append.mp h).elim (hd b) (hd' b),hp.seq hq,?_⟩
  intro i
  rw [run_append]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (run q (ReachPad (hy.trans hN) (y i))) _).trans
    (add_le_add ?_ ?_)
  · rw [← map_sub,(run q).norm_map,← ReachPad_comp hx hN,ep,← ReachPad_comp hy hN,
      ← map_sub,LinearIsometry.norm_map]
    exact he i
  · rw [← ReachPad_comp hy' hM,eq,← ReachPad_comp hz hM,← map_sub,LinearIsometry.norm_map]
    exact hf i

end FourierSchur.InteractionLayerPrice

end
end

-- Query Pulse Registers
section

/-! # Lemma 6.1. Signed angle registers and approximate calls on a reference -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.QueryPulse
open Duhamel Pulse QuerySegments ElementaryFixed
variable {E U K κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup K] [NormedSpace ℂ K] {q L p m r n d k : ℕ}
  {Y : Fin q → End E} {A Z : ℝ}
  (e : E →ₗᵢ[ℂ] U) (j : U →ₗᵢ[ℂ] K)

omit [CompleteSpace U] in
theorem register_call (F : Flow Y) (hL : 4 ≤ L)
    (call : Fin q → W k → K → K)
    (hc : ∀ i t, |val t| ≤ 1 → ∀ x y, ‖call i t x - call i t y‖ ≤ ‖x-y‖)
    (hε : ∀ i t, |val t| ≤ 1 → ∀ v, ‖call i t (j (e v)) - j (e (F.P i (val t) v))‖ ≤
      Real.exp (-(A+1+d)*L) * ‖v‖)
    (w : RegisterWord q k) (hw : ∀ a ∈ decode w, |a.2| ≤ 1) (hl : w.length ≤ L^d)
    (v : E) (y : U)
    (hp : ‖e (evolve F (decode w) 1 v) - y‖ ≤ 2 * Real.exp (-(A+1)*L) * ‖v‖) :
    ‖runRegisters call w (j (e v)) - j y‖ ≤ Real.exp (-A*L) * ‖v‖ := by
  have h₁ := signed_error e j call F hc hε w hw (j (e v)) v
  rw [sub_self,norm_zero,zero_add,← mul_assoc] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (call_tolerance hl (A+1)) (norm_nonneg _))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (j (e (evolve F (decode w) 1 v))) _).trans ?_
  rw [← map_sub, j.norm_map]
  refine (add_le_add h₂ hp).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (three_errors hL A) (norm_nonneg _))
  exact le_of_eq (by ring)

theorem retained_registers (F : Flow Y) (hL : 4 ≤ L)
    (call : Fin q → W (segmentBits L p m r (A+1) Z) → K → K)
    (hc : ∀ i t, |val t| ≤ 1 → ∀ x y, ‖call i t x - call i t y‖ ≤ ‖x-y‖)
    (hε : ∀ i t, |val t| ≤ 1 → ∀ v, ‖call i t (j (e v)) - j (e (F.P i (val t) v))‖ ≤
      Real.exp (-(A+1+lengthExponent p m r (A+1) Z)*L) * ‖v‖)
    (T : κ → U →L[ℂ] U) (hu : ∀ i, Compiled e F L p m r n (A+1) Z (T i))
    (b : Bool) :
    ∃ z : κ → RegisterWord q (segmentBits L p m r (A+1) Z),
      (∀ i, (z i).map Prod.fst =
          orientedPattern b L p q (n * meshSize L p m r (A+1) Z) ∧
        (z i).length ≤ L^lengthExponent p m r (A+1) Z ∧ (∀ a ∈ z i, |val a.2| ≤ 1)) ∧
      ∀ {J : Type*} (c : J → κ) (v : J → E), Summable (fun a => ‖v a‖^2) →
        let err := fun a => runRegisters call (z (c a)) (j (e (v a))) -
          j (target b (T (c a)) (e (v a)))
        (Summable fun a => ‖err a‖^2) ∧
          Real.sqrt (square err) ≤ Real.exp (-A*L) * Real.sqrt (square v) := by
  unfold Compiled at hu
  choose w hw using hu
  let k := segmentBits L p m r (A+1) Z
  let z (i : κ) := encode b k (w i)
  have ha (i : κ) : ∀ a ∈ orient b (quantize k (w i)), |a.2| ≤ 1 := by
    cases b
    · exact (hw i).2.2.2.1
    · exact (hw i).2.2.2.2.1
  have hz (i : κ) : decode (z i) = orient b (quantize k (w i)) :=
    decode_encode b k _ (ha i)
  have hl (i : κ) : (z i).length ≤ L^lengthExponent p m r (A+1) Z := by
    rw [← signed_length,hz]
    cases b <;> simpa [orient,reverseWord,quantize] using (hw i).2.1
  have hd (i : κ) : ∀ a ∈ decode (z i), |a.2| ≤ 1 := by rw [hz]; exact ha i
  refine ⟨z,fun i => ⟨?_,hl i,?_⟩,?_⟩
  · rw [← signed_pattern,hz]
    exact shared b k _ (hw i).1
  · intro a h
    exact hd i (a.1,val a.2) (List.mem_map_of_mem h)
  · intro J c v hv
    apply amplify hv (Real.exp_pos _).le
    intro a
    apply register_call e j F hL call hc hε (z (c a)) (hd _) (hl _)
    rw [hz]
    cases b
    · exact ((hw (c a)).2.2.2.2.2 (v a)).1
    · exact ((hw (c a)).2.2.2.2.2 (v a)).2

end FourierSchur.QueryPulse

end
end

-- Refine Estimate
section

/-! # Theorem 4.2. Layer iteration and gate estimates

Two runs of the key algorithm are compared on the same set of wires.
The second run uses consecutive contents and is reversed. This clears
the sorted keys up to the collision error and the two arithmetic errors.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open scoped Classical
namespace FourierSchur.Refine
open RefineCode RefineRepeat Model BitCircuit Polynomial
open DecodePhysical (Decoded)
variable {n d L : ℕ}

def work (n d L : ℕ) :=
  4*L*(n*Nat.clog 2 d*RefineRoute.tariff.eval L) + start n d

def error (n L : ℕ) := ((4*L:ℕ):ℝ) * COne.epsilon n L

theorem error_bound (hn : 2 ≤ n) (hN : 32*n ≤ 2^L) :
    (n:ℝ)/((2:ℝ)^L)^2 + 2*error n L ≤ 2*(n:ℝ)/((2:ℝ)^L)^2 := by
  have h : 32 ≤ (2:ℝ)^L := by exact_mod_cast (show 32 ≤ 2^L by omega)
  have hu := (Refinement.key_error_budget (Nat.cast_nonneg (α:=ℝ) n) h L rfl).1
  rw [error,COne.epsilon_eq]
  push_cast
  have e : 2 * (4 * (L:ℝ) * (5 * n / ((2:ℝ)^L)^6)) =
      10 * (4 * (L:ℝ)) * n / ((2:ℝ)^L)^6 := by ring
  rw [e]
  exact hu

theorem build (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) :
    Built (sites (n:=n) (d:=d)) (4*L) (work n d L) (error n L) ∧
    Built (consecutive (n:=n) (d:=d)) (4*L) (work n d L) (error n L) :=
  ⟨repeat_keys _ _ _ _ (COne.epsilon_nonneg n L)
      (fun _ hj => RefineRoute.actual hn hd hN hj.le),
    repeat_keys _ _ _ _ (COne.epsilon_nonneg n L)
      (fun _ hj => RefineRoute.reference hn hd hN hj.le)⟩

def prepCost (n d L : ℕ) := 2*(work n d L + RefineEnd.fee n d (4*L))

def front : Polynomial ℕ :=
  2 * (4*X * RefineRoute.tariff + 100*RefineInput.cost + RefineEnd.tariff)

def tariff : Polynomial ℕ := 4000000000*(X+1)^3 + 4*front

theorem start_le (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) :
    start n d ≤ 100 * (n*Nat.clog 2 d*RefineInput.cost.eval L) := by
  have h₀ := RefineInput.cap_low hn hd L
  have h₁ := RefineRoute.width_saved hd hN (show 0 ≤ 4*L+1 by omega)
  have h₂ : width (Data n d) ≤ width (Data n d × Keys n 0) := Nat.le_add_right _ _
  rw [start,RefineInput.cost_eq]
  omega

theorem front_le (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) :
    prepCost n d L ≤ n*Nat.clog 2 d*front.eval L := by
  simp only [front,eval_mul,eval_add,eval_X,eval_ofNat,prepCost,work]
  refine (Nat.mul_le_mul_left 2 (Nat.add_le_add
    (Nat.add_le_add (le_refl (4*L*(n*Nat.clog 2 d*RefineRoute.tariff.eval L)))
      (start_le hn hd hN)) (RefineEnd.fee_le hn hd hN))).trans_eq ?_
  ring

theorem tariff_eval (n d L : ℕ) :
    n*Nat.clog 2 d*tariff.eval L =
      4000000000*n*Nat.clog 2 d*(L+1)^3 + 4*(n*Nat.clog 2 d*front.eval L) := by
  simp only [tariff,eval_add,eval_mul,eval_ofNat,eval_pow,eval_X,eval_one]
  ring

theorem larger {a b : ℕ} {δ ε : ℝ} (h : Decoded n d a δ) (hab : a ≤ b) (he : δ ≤ ε) :
    Decoded n d b ε := by
  obtain ⟨u,hu,c,hc,hc',h⟩ := h
  refine ⟨u,hu.trans hab,c,hc.trans hab,hc'.trans hab,fun ψ => ?_⟩
  have hh := mul_le_mul_of_nonneg_right he (norm_nonneg (WithLp.toLp 2 ψ))
  exact ⟨(h ψ).1.trans hh,(h ψ).2.trans hh⟩

def price (n d : ℕ) (ε : ℝ) := n * Nat.clog 2 d * tariff.eval (Coset.keyBits n ε)

theorem precision_size (n : ℕ) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/10) :
    32*n ≤ 2^Coset.keyBits n ε := by
  have h : 32*(n:ℝ) ≤ 32*n/ε :=
    (le_div_iff₀ he).mpr (mul_le_of_le_one_right (by positivity) (by linarith))
  exact_mod_cast h.trans (Coset.keyBits_size n ε)

theorem gate_bound :
    ∃ c : ℕ, ∀ (n d : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ d → 0 < ε → ε ≤ 1/10 →
      (price n d ε : ℝ) ≤ n * (Nat.clog 2 d:ℝ) * Real.log (2*n/ε)^c := by
  obtain ⟨c,hc⟩ := SchurBudget.polynomial tariff
  refine ⟨c,fun n d ε hn _ he he' => ?_⟩
  have hp := (SchurBudget.precision n ε hn he he').2
  have hb : (Coset.keyBits n ε : ℝ) ≤ 8 * Real.log (2*n/ε) :=
    (Nat.cast_le (α:=ℝ)).mpr (Coset.keyBits_bound n he (by linarith)).2 |>.trans hp
  rw [price,Nat.cast_mul,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (hc _ _ (HeightBudget.scale hn he he').1 hb) (by positivity)

end FourierSchur.Refine

end
end

-- Small Batch Bridge
section

/-! Compute one output, rotate it to the leading wires, and erase the
input by reversing a clean computation in the opposite direction. -/
set_option autoImplicit false
set_option maxHeartbeats 430000
noncomputable section
namespace FourierSchur.SmallBatch
open Model BitCircuit NandCompiler
variable {A B X : Type} [Encoding A] [Encoding B]
  {t u G H n : ℕ} {f : A → B} {g : B → A}

theorem Realizes.write (hf : Realizes f t G)
    (h : width A + width B + t ≤ n) :
    ∃ c : Circuit n, c.length ≤ G ∧ ∀ x : A,
      run c (ReachPad (show width A ≤ n by omega) (ket (code x))) =
        ReachPad (show width A + width B ≤ n by omega) (ket (join (code x) (code (f x)))) := by
  obtain ⟨c,hc,ec⟩ := hf.clean
  obtain ⟨d,hd,ed⟩ := ReachPad_place h c
  refine ⟨d,hd.le.trans hc,fun x => ?_⟩
  have e := ec x (zeros (width B))
  have he : (fun i => zeros (width B) i ^^ code (f x) i) = code (f x) := by
    funext i
    simp [zeros]
  rw [he] at e
  have l := ed (ket (join (join (code x) (zeros (width B))) (zeros t)))
  rw [e,← clean_ket,← clean_ket,← clean_ket] at l
  simp only [← ReachPad_add,ReachPad_comp] at l
  exact l

theorem bridge {a : X → A} {b : X → B}
    (hf : Realizes f t G) (hg : Realizes g u H)
    (ef : ∀ x, f (a x) = b x) (eg : ∀ x, g (b x) = a x)
    (h : width A+width B+max t u ≤ n) :
    ∃ c : Circuit n, c.length ≤ G+(width A+width B)+H ∧ ∀ x : X,
      run c (ReachPad (show width A ≤ n by omega) (ket (code (a x)))) =
        ReachPad (show width B ≤ n by omega) (ket (code (b x))) := by
  obtain ⟨c,hc,ec⟩ := hf.write (n:=n) (by omega)
  obtain ⟨d,hd,ed⟩ := hg.write (n:=n) (by omega)
  obtain ⟨s,hs,es⟩ := Reach.swap (width A) (width B)
  obtain ⟨r,hr,er⟩ := ReachPad_place (show width A+width B ≤ n by omega) s
  refine ⟨c++r++dagger d,?_,fun x => ?_⟩
  · rw [List.length_append,List.length_append,dagger_cost]; omega
  rw [run_append,run_append,ec,ef,er,es,ReachPad_comp,run_dagger,
    LinearIsometryEquiv.symm_apply_eq,ed,eg]

end FourierSchur.SmallBatch

end
end

-- Small Column Book
section

/-! A.7. From a sorted corner book to an address superposition, leaving
only the book and address. The entries of the work table are genuine
integer circuit outputs. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SmallColumn
open Model SmallCornersBits Tableaux SmallProbability
open SmallPrepare (precision digits Scores Addr spread)
open scoped Classical

def tableCost (k L : ℕ) := cap k * (192 * scorePrice k (precision L) + (precision L+1))
def space (k L : ℕ) :=
  BitCircuit.width (Scores (cap k) L) +
  max (16 * scorePrice k (precision L)) (SmallPrepare.price (cap k) L)
def cost (k L : ℕ) := 2 * tableCost k L + SmallPrepare.price (cap k) L

theorem prepare_book (k L : ℕ) (h : cap k ≤ 2^L) :
    ∃ c : Circuit (BitCircuit.width (Data k) + digits (cap k) + space k L),
      c.length ≤ cost k L ∧
        ∃ f : Shape k → Addr (cap k) → ℂ,
        COneCost.Column book f (space k L) c ∧
          ∀ s, ∑ z, ‖f s z - (Real.sqrt (spread (prob s) z) : ℂ)‖^2 ≤
            (5*(cap k:ℝ)*COneError.scale L)^2 := by
  obtain ⟨t,ht,c,hc,f,hf,ef⟩ := SmallProbability.prepare k L h
  obtain ⟨v,hv,ev⟩ := pad _ _ c hf ht
  have htable := SmallProbability.table k (precision L)
  obtain ⟨C,hC,e⟩ := pull (book (k:=k)) htable f v ev
  refine ⟨C,hC.trans ?_,f,e,ef⟩
  rw [hv]
  exact Nat.add_le_add_left hc _

end FourierSchur.SmallColumn

end
end

-- Small Batch Pad
section

/-! A.7. Predicates on concatenated registers and clean padding, including
their values off the valid subspace. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.SmallBatch
open BitCircuit Model NandCompiler SmallReflection SmallLayer
open scoped Classical
variable {I J : Type} {G H t u n m : ℕ} {p : I → Bits n} {q : J → Bits m}

theorem pair_test (hp : Realizes (isWord p) t G) (hq : Realizes (isWord q) u H) :
    Realizes (isWord (fun z : I × J => join (p z.1) (q z.2)))
      (room t u) (price G H) := by
  have h := (hp.select (left n m)).conj (hq.select (right n m))
  convert h using 1
  funext z
  obtain ⟨x,y,rfl⟩ := UniformDigitCoin.join_surj (n:=n) (a:=m) z
  have e : join x y ∘ left n m = x := funext (join_left _ _)
  have d : join x y ∘ right n m = y := funext (join_right _ _)
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,e,d,word_iff,UniformDigitCoin.join_eq,Prod.exists]
  exact ⟨fun ⟨i,j,a,b⟩ => ⟨⟨i,a⟩,⟨j,b⟩⟩,
    fun ⟨⟨i,a⟩,⟨j,b⟩⟩ => ⟨i,j,a,b⟩⟩

def clear (S : Finset (Fin n)) (v : Bits n) : Bool :=
  SmallValid.reduce true S (fun i => !(v i))

theorem clear_iff (S : Finset (Fin n)) (v : Bits n) :
    clear S v = true ↔ ∀ i ∈ S, v i = false := by simp [clear,SmallValid.reduce]

theorem clear_cost (S : Finset (Fin n)) :
    HasCost (clear S) (2*n+2) := by
  have hb (i : Fin n) := BitArithmetic.gate (fun b _ => !b)
    ((HasCost.id (Bits n)).get i) ((HasCost.id (Bits n)).get i)
  have h := SmallValid.reduce_cost hb true S
  apply h.mono
  have ht := S.card_le_univ
  rw [Fintype.card_fin] at ht
  omega

def tail (n m : ℕ) := Finset.univ.filter (fun i : Fin m => n ≤ i.val)

theorem extend_iff (h : n ≤ m) (z : Bits m) :
    isWord (extend h ∘ p) z = true ↔
    isWord p (z ∘ Fin.castLE h) = true ∧ clear (tail n m) z = true := by
  rw [word_iff,word_iff,clear_iff]
  constructor
  · rintro ⟨i,rfl⟩
    constructor
    · refine ⟨i,funext fun j => ?_⟩
      simp [SmallLayer.extend,j.isLt]
    · intro j hj
      simp only [tail,Finset.mem_filter] at hj
      simp [SmallLayer.extend,not_lt.mpr hj.2]
  · rintro ⟨⟨i,hi⟩,hz⟩
    refine ⟨i,funext fun j => ?_⟩
    simp only [Function.comp_apply,SmallLayer.extend]
    split
    · rename_i hj
      exact congrFun hi ⟨j.val,hj⟩
    · rename_i hj
      exact (hz j (by simp [tail,Nat.le_of_not_gt hj])).symm

theorem extend_test (h : n ≤ m) (hp : Realizes (isWord p) t G) :
    Realizes (isWord (extend h ∘ p)) (room t (16*(2*m+2)))
      (price G (192*(2*m+2)+1)) := by
  have u := (hp.select (Fin.castLE h)).conj (of_cost (clear_cost (tail n m)))
  convert u using 1 <;> try rfl
  funext z
  apply Bool.eq_iff_iff.mpr
  rw [extend_iff,Bool.and_eq_true]

theorem zero_test (z : Bits n) (hz : z = zeros n) :
    Realizes (isWord (fun _ : Unit => z)) (16*(2*n+2)) (192*(2*n+2)+1) := by
  convert of_cost (clear_cost (Finset.univ : Finset (Fin n))) using 1 <;> try rfl
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [word_iff,clear_iff,hz,exists_const,Finset.mem_univ,forall_const]
  exact ⟨fun e i => (congrFun e i).symm,fun h => funext fun i => (h i).symm⟩

end FourierSchur.SmallBatch

end
end

-- Small Rows Packet
section

/-! A.7. Expand the three gathered fields into sorted lists of addable
and removable corners. An extra copy of the first row supplies the
unique addable corner of row zero. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.SmallRows
open Tableaux SmallCornersBits BitCircuit RoutingCircuit RoutingRecord SparseLookup SmallBatch
open LabelConversion (idx digits idx_val Index)
open AlphabetRestriction (lengths)
open scoped Classical
variable {k : ℕ}

abbrev Bundle (k : ℕ) := Fin 4 → Arr (digits k) (cap k)

def packet (hk : 0 < k) (x : Profile k) : Bundle k
  | 0 => get hk none x
  | 1 => get hk (some false) x
  | 2 => get hk (some true) x
  | _ => fun _ => x ⟨0,hk⟩

theorem loosen {A B : Type} [Encoding A] [Encoding B]
    {u t G H : ℕ} {f : A → B} (hf : Realizes f t G) (ht : t ≤ u) (hg : G ≤ H) :
    Realizes f u H := by
  intro w a b h hb hh hab hah hbh
  obtain ⟨c,hc,e⟩ := hf.pad ht a b h hb hh hab hah hbh
  exact ⟨c,hc.trans hg,e⟩

theorem packet_cost (hk : 0 < k) :
    Realizes (packet hk) (fieldRoom k) (4*(fieldPrice k + width (Arr (digits k) (cap k)))) := by
  apply batch (f:=fun i x => packet hk x i)
  intro i
  fin_cases i
  · exact loosen (get_cost hk none) le_rfl (Nat.le_add_right _ _)
  · exact loosen (get_cost hk (some false)) le_rfl (Nat.le_add_right _ _)
  · exact loosen (get_cost hk (some true)) le_rfl (Nat.le_add_right _ _)
  · have h := HasCost.tabulate (fun _ : Fin (cap k) =>
      (HasCost.id (Profile k)).get (⟨0,hk⟩ : Fin k))
    rw [Nat.mul_zero] at h
    exact loosen (of_cost h) (Nat.zero_le _) (by rw [Nat.mul_zero,Nat.zero_add]; exact Nat.le_add_left _ _)

def narrow (z : Index k) : Fin (k+1) :=
  if h : z.val ≤ k then ⟨z.val,Nat.lt_succ_of_le h⟩ else 0

theorem narrow_idx (i : ℕ) (hi : i ≤ k) : (narrow (idx k i)).val = i := by
  simp [narrow,idx_val hi,hi]

theorem narrow_cost (k : ℕ) :
    HasCost (@narrow k) (digits k * (4*digits k+8)) := by
  have hcmp := Fisher.word_lt (digits k)
  unfold Compare at hcmp
  have h := hcmp.comp ((HasCost.id _).pair (HasCost.const (Index k) (idx k k)))
  apply ofCode (s:=4*digits k+8)
  intro j
  let i : Fin (width (Index k)) :=
    ⟨j.val,j.isLt.trans_eq (SortedJoin.width_word _).symm⟩
  have hb : HasCost (fun x : Index k => code x i) 0 :=
    HasCost.rewire (fun _ => i) (fun _ => rfl)
  have he : (fun x : Index k => code (narrow x) j) =
      (fun x => (!decide (idx k k < x)) && code x i) := by
    funext x
    rw [LabelConversion.code_fin,SortedJoin.code_word]
    change (narrow x).val.testBit j.val = ((!decide (idx k k < x)) && x.val.testBit j.val)
    simp only [Fin.lt_def,idx_val le_rfl,narrow]
    by_cases hx : x.val ≤ k
    · simp [hx,not_lt.mpr hx]
    · simp [hx,lt_of_not_ge hx]
  rw [he]
  exact (BitArithmetic.gate (fun u v => (!u) && v) h hb).mono (by omega)

def unpack (v : Bundle k) (b : Bool) (i : Fin (cap k)) : Item k :=
  (decide (0 < v 0 i),narrow (v (if b then 2 else 1) i),narrow (v 0 i))

def prev (i : Fin (cap k)) : Fin (cap k) :=
  ⟨i.val-1,(Nat.sub_le _ _).trans_lt i.isLt⟩

def render (v : Bundle k) : SmallCornersBits.Data k :=
  (fun i => if i.val = 0 then (true,narrow (v 3 i),0) else unpack v true (prev i),
   fun i => unpack v false i)

end FourierSchur.SmallRows

end
end

-- Small Digits
section

/-! Coset digits in decreasing order of the prefix length. A zero wire
immediately after each digit serves as the flag in the induction step. -/
set_option autoImplicit false
set_option maxHeartbeats 470000
noncomputable section
namespace FourierSchur.SmallDigits
open Model NandCompiler BitCircuit Tableaux SmallFourier SmallCycleControl
open Control GridFlagAux ShuffleLift
open SmallLayer (Vec)
open scoped Classical
variable {k : ℕ}

def size : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | k+2 => registers (k+1) + size (k+1)

def digits : (k : ℕ) → Perm k → Bits (size k)
  | 0,_ => zeros 0
  | 1,_ => zeros 0
  | k+2,g =>
    let a := Errors.removeDigit (k+1) g
    join (off a.1) (digits (k+1) a.2)

theorem step (d : Digit (k+1)) (g : Perm (k+1)) :
    digits (k+2) (cycle d * lift g) = join (off d) (digits (k+1) g) := by
  have e : Errors.removeDigit (k+1) (cycle d * lift g) = (d,g) := by
    rw [← insert_eq]
    exact (Errors.removeDigit _).apply_symm_apply _
  simp only [digits,e]
  rfl

theorem injective (k : ℕ) : Function.Injective (digits k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => exact fun _ _ _ => Subsingleton.elim _ _
    | 1 => exact fun _ _ _ => Subsingleton.elim _ _
    | k+2 =>
      intro g h e
      simp only [digits] at e
      apply (Errors.removeDigit _).injective
      have he := COneCoherent.join_inj e
      exact Prod.ext (off_injective _ he.1) (ih (k+1) (Nat.lt_succ_self _) he.2)

def input (x : Vec k) : Space (size k) := ∑ g, x g • ket (digits k g)

theorem input_norm (x : Vec k) : ‖input x‖ = ‖x‖ :=
  ShuffleLift.norm_basis _ (injective k) x.ofLp

def slice (x : Vec (k+1)) (d : Digit k) : Vec k :=
  WithLp.toLp 2 fun g => x (cycle d * lift g)

theorem decompose (x : Vec (k+2)) :
    input x = SchurControl.store off (fun d => input (slice x d)) := by
  rw [input,sum_digits]
  simp only [SchurControl.store,input,map_sum,map_smul,slot_ket,pack_turn,step]
  rfl

theorem after_child (x : Vec (k+1)) :
    SchurControl.store off (fun d => SmallLayer.fourier k (slice x d)) =
      SmallLayer.first k x := rfl

end FourierSchur.SmallDigits

end
end

-- Small Digits Drop
section

/-! Move a cleared prefix behind the path output. The extra cost is at
most the number of wires before padding. -/
set_option autoImplicit false
set_option maxHeartbeats 430000
noncomputable section
namespace FourierSchur.SmallDigits
open Model NandCompiler SmallLayer SmallCycleControl SmallErase
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k n t N : ℕ}

theorem rotate (t n : ℕ) : ∃ c : Circuit (t+n), c.length ≤ t+n ∧ ∀ v : Space n,
    run c (slot (turn (flat t n)) (zeros t) v) =
      ReachPad (Nat.le_add_left n t) v := by
  obtain ⟨c,hc,ec⟩ := Reach.wire_permutation (Reach.rotate t n)
  have e (i : Bits n) : run c (slot (turn (flat t n)) (zeros t) (ket i)) =
      ReachPad (Nat.le_add_left n t) (ket i) := by
    rw [slot_ket,pack_turn]
    change run c (ket (join (zeros t) i)) = _
    rw [ec,Reach.rotate_zeros,ReachPad_ket]
    rfl
  refine ⟨c,hc,fun v => ?_⟩
  have hv : v = ∑ i, v i • ket i := by
    apply PiLp.ext
    intro i
    simp [ket,Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum,map_smul,e]
  conv_rhs => rw [hv]
  simp only [map_sum,map_smul]

theorem blank_zero (k : ℕ) : blank k = zeros (registers k) := by
  apply bits_ext <;> intro i <;> simp [blank,join_left,join_right,zeros]

theorem drop (h : wires k ≤ N) :
    ∃ c : Circuit N, c.length ≤ wires k ∧ ∀ x : Vec (k+1),
      run c (ReachPad h (goal k x)) =
        ReachPad ((Nat.le_add_left _ _).trans h) (fourier (k+1) x) := by
  obtain ⟨c,hc,ec⟩ := rotate (registers k) (after k)
  obtain ⟨b,hb,eb⟩ := ReachPad_place h c
  refine ⟨b,hb.trans_le hc,fun x => ?_⟩
  rw [eb]
  change ReachPad h (run c (slot (turn (flat (registers k) (after k)))
    (blank k) (fourier (k+1) x))) = _
  rw [blank_zero,ec,ReachPad_comp]

end FourierSchur.SmallDigits

end
end

-- Small Layer Accuracy
section

/-! A.7. The exact clean row gives a matrix element estimate on the full
input subspace for the implemented operation and its adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 380000
noncomputable section
namespace FourierSchur.SmallLayer
open Tableaux SmallFourier SmallYoung SmallCycleControl SmallAmplify
open Model SmallErase
open scoped Classical InnerProductSpace
variable {k n p : ℕ} {δ : ℝ}

def src (h : before k ≤ n) := (ReachPad h).comp (first k)
def dst (h : wires k ≤ n) := (ReachPad h).comp (goal k)
def branched (x : Vec (k+1)) : Space (wires k) :=
  joint (fun d => branch (source x d))

def err (k p : ℕ) : ℝ := k * ((2:ℝ)^p)⁻¹

theorem assembled (hx : before k ≤ n) (hy : wires k ≤ n)
    (hc : wires k + budget k p ≤ n)
    (b : Circuit n)
    (hb : ∀ x : Vec (k+1), ‖run b (src hx x) - ReachPad hy (branched x)‖ ≤ δ * ‖x‖) :
    ∃ c : Circuit n, c.length ≤ b.length + k * budget k p + (1+(bits k ^ 2 + bits k)) ∧
      ∀ x : Vec (k+1), ‖run c (src hx x) -
        ReachPad hy (run (erase k) (joint (prepare x)))‖ ≤ (δ + err k p) * ‖x‖ := by
  obtain ⟨a,ha,h⟩ := SmallCycleControl.layer_circuit k p
  have h₁ (x : Vec (k+1)) : ‖run a (clean (wires k) (budget k p) (branched x)) -
      clean _ _ (joint (prepare x))‖ ≤ err k p * ‖x‖ := by
    unfold branched err
    exact h x.ofLp
  obtain ⟨c,hlen,hc'⟩ := compose_layer (fun x => ‖x‖) (src hx) branched
    (fun x => joint (prepare x)) hy hc b a (erase k) hb h₁
  refine ⟨c,?_,hc'⟩
  rw [hlen]
  exact Nat.add_le_add (Nat.add_le_add_left ha _) (erase_cost k)

theorem success (hx : before k ≤ n) (hy : wires k ≤ n) (c : Circuit n)
    (hc : ∀ x : Vec (k+1), ‖run c (src hx x) -
        ReachPad hy (run (erase k) (joint (prepare x)))‖ ≤ δ * ‖x‖) :
    Accuracy (run c) (src hx) (dst hy) (rounds (bits k)) δ := by
  intro v x
  have e :
      ⟪dst hy v, ReachPad hy (run (erase k) (joint (prepare x)))⟫_ℂ =
        (Real.sin (GridAmplification.angle (rounds (bits k))):ℂ) * ⟪v,x⟫_ℂ := by
    change ⟪ReachPad hy (goal k v), _⟫_ℂ = _
    rw [LinearIsometry.inner_map_map,overlap]
  rw [← e,← inner_sub_right]
  apply (norm_inner_le_norm _ _).trans
  rw [LinearIsometry.norm_map]
  exact mul_le_mul_of_nonneg_left (hc x) (norm_nonneg _)

end FourierSchur.SmallLayer

end
end

-- TM Print
section

/-! # The final printer of the polynomial-time universal synthesis algorithm -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.TMPrint
open Model Generation Library TMIndex TMNet TMList TMStage EffectiveLibraryBits
open SKCompiler SKInput TMPiece TMEmit EffectiveLibraryTime EffectiveLibraryLoop
variable {n : ℕ} {G : Alphabet} {B : SKCompiler.Data G}

abbrev Job := Args × Rows Piece

def write (hc : Closed G) (Y : Access) (T : Books B) (z : Job) : Tape :=
  unsigned (z.1.1+1) ++ (many hc Y T z ++
    TMPlace.extra B Y (z.1.1,z.1.2.1,u z.2.vals.length))

theorem fast (hc : Closed G) (Y : Access) (hy : Reliable G Y)
    (hp : Supplied G Y) (T : Books B) :
    Fast (write hc Y T) := by
  have hi := fast_id (α := Job)
  have hs := EffectiveLibraryBinary.nat_add.comp (hi.fst.fst.pair (fast_const 1))
  have hw := TMPlaceCore.fast_unsigned.comp hs
  have hl := fast_length.comp hi.snd
  have he := (TMPlace.fast_extra hc B Y hp).comp
    (hi.fst.fst.pair (hi.fst.snd.fst.pair hl))
  exact TMPlaceCore.cat hw (TMPlaceCore.cat (many_fast hc Y hy hp T) he)

def request (L : List (Slot n)) (j p : ℕ) : Job :=
  ((n,u p,u j),⟨L.map (piece j)⟩)

theorem write_eq (hc : Closed G) (Y : Access) (T : Books B) (L : List (Slot n)) (r p : ℕ) :
    write hc Y T (request L (Nat.log 2 (L.length*(r+3))) p) =
    unsigned (n+1) ++ (SKComplete.render B Y L r).flatMap (TMPlace.print Y p) := by
  unfold write request
  rw [many_eq]
  simp only [TMPlace.extra,List.length_map,TMIndex.length,SKComplete.render,
    List.append_assoc,List.flatMap_append]

theorem job {σ : Type} {w : σ → ℕ} {x : σ → Tape} {N : σ → ℕ}
    (L : ∀ i, List (Slot (N i))) (k p : σ → ℕ)
    (hn : Writes w x (fun i => code (N i))) (hk : Writes w x (fun i => unary (k i)))
    (hp : Writes w x (fun i => unary (p i)))
    (ht : Writes w x (fun i => code (Rows.mk ((List.range (k i+33)).map (description (L i)))))) :
    Writes w x (fun i => code (request (L i) (k i) (p i))) := by
  have hh := TMTranspose.transpose_writes L k ht
  have he (i : σ) : code (request (L i) (k i) (p i)) =
      pack (pack (code (N i)) (pack (unary (p i)) (unary (k i))))
        (code (Rows.mk ((L i).map (TMTranspose.entry (k i))))) := by
    change pack (pack (code (N i)) (pack (code (u (p i))) (code (u (k i)))))
      (code (Rows.mk ((L i).map (piece (k i))))) = _
    rw [collection,u,u,unary_code,unary_code]
  simp only [he]
  exact writes_pack (writes_pack hn (writes_pack hp hk)) hh

end FourierSchur.TMPrint

end
end

-- A2 TM Compact
section

/-! # A.2. Uniform evaluation on arbitrary compact intervals and all positive logarithm inputs -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.A2TM
open EffectiveLibraryBits ElementarySeries

abbrev Request := (Ix × Ix × Ix) × ℤ

def request (d p R : ℕ) (x : ℤ) : Request := ((⟨d⟩,⟨p⟩,⟨R⟩),x)

def Computes (f : ℝ → ℝ) (valid : ℕ → ℝ → Prop) : Prop :=
  ∃ F : Request → ℤ, Fast F ∧ ∀ (d p R : ℕ) (x : ℤ),
    (valid R (dyad d x) →
      |dyad (p+1) (F (request d p R x)) - f (dyad d x)| ≤ ((2:ℝ)^p)⁻¹) ∧
    (¬ valid R (dyad d x) → F (request d p R x) = 0)

def radius (R : ℕ) (x : ℝ) : Prop := |x| ≤ R

def argument (i : Request) := i.1.1.val
def accuracy (i : Request) := i.1.2.1.val
def interval (i : Request) := i.1.2.2.val

theorem small_arg : Small argument := Small.of_fast (fast_id (α:=Request)).fst.fst
theorem small_acc : Small accuracy := Small.of_fast (fast_id (α:=Request)).fst.snd.fst
theorem small_range : Small interval := Small.of_fast (fast_id (α:=Request)).fst.snd.snd

theorem compact (f : ℝ → ℝ) (P : ℕ → ℕ → Polynomial ℝ) (n : ℕ → ℕ → ℕ)
    (hn : Small (fun s => n (accuracy s) (interval s)))
    (hp : Coeffs (fun s => P (accuracy s) (interval s)))
    (hd : ∀ p R, (P p R).natDegree < n p R)
    (he : ∀ (p R : ℕ) (x : ℝ), |x| ≤ R → |(P p R).eval x - f x| ≤ ((2:ℝ)^(p+1))⁻¹) :
    Computes f radius := by
  refine ⟨_,hp.window hn (fun s => hd _ _) small_arg small_acc small_range fast_id.snd,?_⟩
  exact fun d p R x => window_error d p R (P p R) x f (he p R)

theorem exp_machine : Computes Real.exp radius := by
  refine compact Real.exp (fun p R => expPoly (expTerms p R) 1 Complex.reLm) expTerms
    (small_acc.exp_terms small_range) (exponential (small_acc.exp_terms small_range))
    (fun p R => degree_exp (by unfold expTerms; omega) _ _) ?_
  intro p R x hx
  have ht := projection_error p R 1 Complex.reLm Complex.abs_re_le_norm
    (x:=x) (by simpa using hx)
  simpa [Complex.reLm, ← Complex.ofReal_exp] using ht

theorem sine_machine : Computes Real.sin radius := by
  refine compact Real.sin (fun p R => expPoly (expTerms p R) Complex.I Complex.imLm) expTerms
    (small_acc.exp_terms small_range) (sine (small_acc.exp_terms small_range))
    (fun p R => degree_exp (by unfold expTerms; omega) _ _) ?_
  intro p R x hx
  have ht := projection_error p R Complex.I Complex.imLm Complex.abs_im_le_norm
    (x:=x) (by simpa [norm_mul] using hx)
  rw [mul_comm Complex.I, Complex.exp_mul_I] at ht
  simpa [Complex.imLm, ← Complex.ofReal_sin, ← Complex.ofReal_cos] using ht

theorem cosine_machine : Computes Real.cos radius := by
  refine compact Real.cos (fun p R => expPoly (expTerms p R) Complex.I Complex.reLm) expTerms
    (small_acc.exp_terms small_range) (cosine (small_acc.exp_terms small_range))
    (fun p R => degree_exp (by unfold expTerms; omega) _ _) ?_
  intro p R x hx
  have ht := projection_error p R Complex.I Complex.reLm Complex.abs_re_le_norm
    (x:=x) (by simpa [norm_mul] using hx)
  rw [mul_comm Complex.I, Complex.exp_mul_I] at ht
  simpa [Complex.reLm, ← Complex.ofReal_sin, ← Complex.ofReal_cos] using ht

theorem arctangent_machine : Computes Real.arctan radius := by
  exact compact Real.arctan arcPoly (fun p R => arcLength p R*2+2)
    (((small_acc.arc_length small_range).mul (Small.const 2)).add (Small.const 2))
    (arctangent small_acc small_range) degree_arc (fun p R _ h => arc_error p R h)

theorem log_machine : Computes Real.log (fun _ x => 0 < x) := by
  refine ⟨_,fast_logarithmic small_arg small_acc fast_id.snd,?_⟩
  intro d p R x
  exact ⟨(log_accuracy d p x).1,fun h => (log_accuracy d p x).2 (le_of_not_gt h)⟩

end FourierSchur.A2TM

end
end

-- Discrete Gaussian Arithmetic Pi
section

/-! A rational approximation of pi from the polynomial arctangent machine.
The precision parameter is unary. All numerator and denominator arithmetic is binary. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.DiscreteGaussianArithmetic
open A2TM EffectiveLibraryBits ElementarySeries
open scoped Real

def piHat (p : ℕ) : ℝ := 4 * (arcPoly (p+1) 1).eval 1

theorem pi_exact {α : Type} [Data α] {p : α → ℕ} (hp : Small p) :
    Exact (fun a => piHat (p a)) := by
  have hp' := hp.add (Small.const 1)
  have hn := ((hp'.arc_length (Small.const 1)).mul (Small.const 2)).add (Small.const 2)
  have h := (arctangent hp' (Small.const 1)).value hn (fun _ => degree_arc _ _) Exact.one
  have h4 : Exact (fun _ : α => (4:ℝ)) := by simpa using (Small.const (α:=α) 4).exact
  exact h4.mul h

theorem pi_error (p : ℕ) : |piHat p - π| ≤ ((2:ℝ)^p)⁻¹ := by
  have h := arc_error (p+1) 1 (x:=1) (by norm_num)
  rw [Real.arctan_one] at h
  unfold piHat
  rw [show 4*(arcPoly (p+1) 1).eval 1 - π =
    4*((arcPoly (p+1) 1).eval 1 - π/4) by ring, abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  rw [pow_succ,pow_succ]
  field_simp
  ring

end FourierSchur.DiscreteGaussianArithmetic

end
end

-- Discrete Gaussian Arithmetic Root
section

/-! The fourth root of two using two integer square roots, with no real advice. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.DiscreteGaussianArithmetic
open A2TM EffectiveLibraryBits
open A2TMSqrt (numerator)
open scoped Real

def rootHat (p : ℕ) : ℝ :=
  dyad (p+1) (numerator (p+1) p (numerator 0 p 2))

theorem root_exact {α : Type} [Data α] {p : α → ℕ} (hp : Small p) :
    Exact (fun a => rootHat (p a)) :=
  exact_dyad (hp.add (Small.const 1)) (A2TMSqrt.fast (hp.add (Small.const 1)) hp
    (A2TMSqrt.fast (Small.const 0) hp (fast_const 2)))

theorem root_error (p : ℕ) :
    |rootHat p - √(√2)| ≤ 2 * ((2:ℝ)^p)⁻¹ := by
  let r : ℝ := (numerator 0 p 2:ℝ) / 2^(p+1)
  have hr : 0 ≤ r := by unfold r numerator; positivity
  have h₁ : |r - √2| ≤ ((2:ℝ)^p)⁻¹ := by
    simpa only [r,pow_zero,div_one,Int.cast_ofNat] using A2TMSqrt.accuracy 0 p 2
  have h₂ : |rootHat p - √r| ≤ ((2:ℝ)^p)⁻¹ := A2TMSqrt.accuracy (p+1) p (numerator 0 p 2)
  have ht : 1 ≤ √r + √(√2) := by
    refine le_add_of_nonneg_of_le (Real.sqrt_nonneg _) ?_
    simp
  have hu : |√r - √(√2)| ≤ |r - √2| := by
    refine (le_mul_of_one_le_right (abs_nonneg _) ht).trans_eq ?_
    rw [← abs_of_nonneg (show 0 ≤ √r + √(√2) by linarith),← abs_mul,
      mul_comm,← sq_sub_sq,Real.sq_sqrt hr,Real.sq_sqrt (Real.sqrt_nonneg _)]
  rw [two_mul]
  exact (abs_sub_le _ (√r) _).trans (add_le_add h₂ (hu.trans h₁))

theorem root_bound : √(√2) ≤ 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · norm_num
  rw [Real.sqrt_le_iff]
  norm_num

end FourierSchur.DiscreteGaussianArithmetic

end
end
