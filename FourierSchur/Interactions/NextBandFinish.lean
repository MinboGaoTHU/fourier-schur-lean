import FourierSchur.Gaussian.Sign
import FourierSchur.RowOperations.RowHalvingScaleLayer
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.Interactions.ShareNarrow
import FourierSchur.Interactions.LedgerNarrow
import FourierSchur.Interactions.PriceChecked
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.Synthesis.UniformSynthesis
import FourierSchur.Interactions.SharedLayers
import FourierSchur.CircuitPrimitives.SmallQFTLog
import FourierSchur.Interactions.SharePulse
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.CircuitPrimitives.SmallAmplify
set_option Elab.async true

-- Interaction Layer Next Band Finish
section

/-! Enumerating the complete band table, with idle branches retained,
and billing the actual simultaneous plan for each entry. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerNext.BandTree
open InteractionLayerLedger.Comb (Band enumerate dyadic)
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed
open InteractionLayerShare (FullFamily Positive)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {M D w m k d n : ℕ} {X : Type}

theorem classify {x y : X → Full k d} (hk : k ≤ M) (h : Tick D w m x y) :
    ∃ b : Band M d, Slot D w m b x y := by
  have hq := Nat.clog_mono_right 2 hk
  let c : Fin (Nat.clog 2 M+1) := ⟨Nat.clog 2 k,by omega⟩
  rcases h with h|⟨s,hs,hi,ha,i,t,ht,u,hx,hy⟩
  · exact ⟨(c,.inl (false,0,0)),.inl h⟩
  rcases hs with ⟨z,hz,hl,hv,rfl,_⟩|⟨xs,rfl,hc,a,ha',hs⟩
  · obtain ⟨e,he,hd⟩ := dyadic hz
    change Fin (Nat.clog 2 k+1) at i
    refine ⟨(c,.inl (z.b,⟨e,by omega⟩,⟨i.val,by omega⟩)),Or.inr ⟨rfl,?_⟩⟩
    exact ⟨z,hz,hl,hv,rfl,hd,i,rfl,hi,ha,t,ht,u,hx,hy⟩
  · have hab : a < (Nat.clog 2 M+2)*Nat.clog 2 d :=
      ha'.trans_le (Nat.mul_le_mul_right _ (Nat.add_le_add_right hq _))
    refine ⟨(c,.inr (⟨a,hab⟩,i)),Or.inr ⟨rfl,?_⟩⟩
    exact ⟨xs,hc,ha',hs,hi,ha,t,ht,u,hx,hy⟩

def Column (D w m : ℕ) (x y : FullFamily M d X) :=
  ∀ k, Tick D w m (x k) (y k)

theorem grouped {x y : FullFamily M d X} (h : Column D w m x y) :
    ∃ z : ℕ → FullFamily M d X, z 0 = x ∧ z (Fintype.card (Band M d)) = y ∧
      ∀ j : Fin (Fintype.card (Band M d)), ∀ k,
        Slot D w m ((enumerate M d).symm j) (z j.val k) (z (j.val+1) k) := by
  choose b hb using fun k : Positive M => classify (M:=M) (D:=D)
    (Nat.le_of_lt_succ k.val.isLt) (h k)
  let e := enumerate M d
  let z : ℕ → FullFamily M d X := fun i k => if (e (b k)).val < i then y k else x k
  refine ⟨z,by funext k; simp [z],?_,?_⟩
  · funext k
    exact if_pos (e (b k)).isLt
  intro j k
  rcases lt_trichotomy (e (b k)).val j.val with hk|hk|hk
  · exact Or.inl ((if_pos hk).trans (if_pos (hk.trans (Nat.lt_succ_self _))).symm)
  · have hq : e (b k) = j := Fin.ext hk
    change Slot D w m (e.symm j) _ _
    rw [← hq,Equiv.symm_apply_apply]
    simp only [z,lt_self_iff_false,if_false,Nat.lt_succ_self,if_true]
    exact hb k
  · exact Or.inl ((if_neg (not_lt.mpr hk.le)).trans
      (if_neg (not_lt.mpr (Nat.succ_le_of_lt hk))).symm)

end FourierSchur.InteractionLayerNext.BandTree

namespace FourierSchur.InteractionLayerNext.BandTree
open QueryPhysical
open InteractionLayerShare (FullFamily Positive stacked layerFee)
open InteractionLayerLedger.Comb (Band enumerate)
variable {n m p D M d g w b : ℕ} {X : Type} {ε : ℝ}
  {x y : FullFamily M d X}

theorem columns_norm (h : InteractionLayerLedger.Path (Column D w m) n x y) :
    ∀ k i, ‖y k i‖ = ‖x k i‖ := by
  induction n generalizing x with
  | zero =>
    change x = y at h
    subst x
    exact fun _ _ => rfl
  | succ n ih =>
    obtain ⟨z,hz,hl⟩ := h
    exact fun k i => (ih hl k i).trans (tick_norm (hz k) i)

def Line (D w m n : ℕ) (ε : ℝ) (x y : FullFamily M d X) :=
  ∀ k : Positive M, Row D w m n ε (x k) (y k)

theorem panel_column (hd : 1 ≤ d) (hm : 0 < M)
    (hr : Bus p D w m M d g X hd) (h : Column D w m x y) :
    InteractionLayerShare.Path p D M d X (stacked hd x) (stacked hd y)
      ((Fintype.card (Band M d))*layerFee M g) ((Fintype.card (Band M d))*capBill M) 0 := by
  obtain ⟨z,hx,hy,hz⟩ := grouped h
  have aux (j : ℕ) (hj : j ≤ Fintype.card (Band M d)) :
      InteractionLayerShare.Path p D M d X (stacked hd (z 0)) (stacked hd (z j))
        (j*layerFee M g) (j*capBill M) 0 := by
    induction j with
    | zero =>
      rw [zero_mul,zero_mul]
      exact .same _
    | succ j ih =>
      have hs := hr _ _ _ (hz ⟨j,hj⟩)
      rw [Nat.succ_mul,Nat.succ_mul]
      simpa only [add_zero,layerFee] using (ih (by omega)).trans (InteractionLayerShare.Path.layout hm hs)
  rw [← hx,← hy]
  exact aux _ le_rfl

theorem columns_depth (hd : 1 ≤ d) (hm : 0 < M)
    (hr : Bus p D w m M d g X hd)
    (h : InteractionLayerLedger.Path (Column D w m) n x y) :
    InteractionLayerShare.Path p D M d X (stacked hd x) (stacked hd y)
      (n*((Fintype.card (Band M d))*layerFee M g)) (n*((Fintype.card (Band M d))*capBill M)) 0 := by
  induction n generalizing x with
  | zero =>
    change x = y at h
    subst x
    rw [zero_mul,zero_mul]
    exact .same _
  | succ n ih =>
    obtain ⟨z,hz,hl⟩ := h
    have e := (panel_column hd hm hr hz).trans (ih hl)
    rw [Nat.succ_mul n,Nat.succ_mul n,add_comm (n*_),add_comm (n*_)]
    simpa only [zero_add,layerFee] using e

theorem line_depth (hd : 2 ≤ d) (hm : 0 < M) (he : 0 ≤ ε)
    (hr : Bus p D w m M d g X (by omega)) (h : Line D w m n ε x y) :
    InteractionLayerShare.Path p D M d X (stacked (by omega) x) (stacked (by omega) y)
      (n*((Fintype.card (Band M d))*layerFee M g)) (n*((Fintype.card (Band M d))*capBill M)) ε := by
  unfold Line Row at h
  choose z ht hz hn using h
  have ha : InteractionLayerLedger.Path (Column D w m) n x z :=
    InteractionLayerLedger.Path.together (R:=fun _ => Tick D w m) ht
  have hnorm := columns_norm ha
  have hε := InteractionLayerShare.Path.relative (p:=p) (D:=D) hd (x:=z) (y:=y) he
    (fun k i => (hn k i).trans_le (hnorm k i).symm.le)
    (fun k i => by rw [hnorm k i]; exact hz k i)
  simpa only [add_zero,zero_add] using (columns_depth _ hm hr ha).trans hε

theorem table_depth (hd : 2 ≤ d) (hm : 0 < M) (he : 0 ≤ ε)
    (hr : Bus p D w m M d g X (by omega))
    (h : InteractionLayerLedger.Path (Line D w m n ε) b x y) :
    InteractionLayerShare.Path p D M d X (stacked (by omega) x) (stacked (by omega) y)
      (b*(n*((Fintype.card (Band M d))*layerFee M g))) (b*(n*((Fintype.card (Band M d))*capBill M))) (b*ε) := by
  induction b generalizing x with
  | zero =>
    change x = y at h
    subst x
    rw [zero_mul,zero_mul,Nat.cast_zero,zero_mul]
    exact .same _
  | succ b ih =>
    obtain ⟨z,hz,hl⟩ := h
    have e := (line_depth hd hm he hr hz).trans (ih hl)
    rw [Nat.succ_mul b,Nat.succ_mul b,Nat.cast_succ,add_mul (b:ℝ),one_mul,
      add_comm (b*_),add_comm (b*_),add_comm ((b:ℝ)*_)]
    exact e

end FourierSchur.InteractionLayerNext.BandTree

namespace FourierSchur.InteractionLayerNext.BandTree
open InteractionLayerLedger (digits cycles err evolveAll priceBound Forward wide_price wide_precision script)
open InteractionLayerLedger.Comb (band_price)
open InteractionLayerShare (collect live weight initial finalAmp gateCost)
open QueryPhysical QuerySegmentsBank
open QueryPulseThreshold (threshold callBits callExponent)
open InteractionLayerPrice (Paid peak)
open PhaseLogCalls (Inside)
open PhaseLogRetained (scale)
open PhaseLogResult (program)
open InteractionLayerLength (UnitInput)

variable {M d D L r G R t g w : ℕ} {A h δ : ℝ} {lib : Library} {X : Type}
  [Nonempty (Fin d)]

def BandRoute (M d w D L r g : ℕ) (A : ℝ) (hd : 1 ≤ d) (X : Type) :=
  Bus (callBits L (A+6) 1 r) D w (digits L r A) M d g X hd

theorem shared_forward (hd : 2 ≤ d) (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hb : Bank lib (callBits L (A+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hg : gateCost M g ≤ M*L^t)
    (hr : BandRoute M d w D L r g A (by omega) X) :
    Forward lib M d w L r D (priceBound M L r t A) (priceBound M L r t A)
      (peak M D G) (Real.exp (-A*L)) (by omega) X := by
  intro h hh v a hv hx
  have hs := align hA hL hb.letters hb.scale hMD hw hM hD hh v hv
  have he : 0 ≤ err L A := by unfold err; positivity
  have hp := table_depth (n:=cycles L r A) (b:=L^6) (x:=v) (y:=evolveAll h v)
    hd hb.sites he hr hs
  have hpay := hp.paid hb a hx
  have hbnd := band_price hL hM ((Nat.cast_le.mpr hb.scale).trans hD)
  have hg' := wide_price hL hM ht hG hg hbnd
  have ht' := wide_precision hL hM ((Nat.cast_le.mpr hb.scale).trans hD)
    (hb.letters.trans_le hb.scale) hbnd hδ
  exact hpay.mono hg' (Nat.le_add_left _ _ |>.trans hg') le_rfl ht'

theorem shared {n p : ℕ} (hd : 2 ≤ d) (hA : 0 ≤ A)
    (hL : threshold (A+4+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hb : Bank lib (callBits L (A+4+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hg : gateCost M g ≤ M*L^t)
    (hr : BandRoute M d w D L r g (A+4) (by omega) (UnitInput M d w))
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hl : Inside (-1) (program n p (-1))) :
    Paid lib (collect (M:=M) (X:=UnitInput M d w) weight (live (by omega) initial))
      (collect weight (live (by omega) (finalAmp ((program n p (-1)).map (scale (-h))))))
      ((program n p (-1)).length*priceBound M L r t (A+4))
      ((program n p (-1)).length*priceBound M L r t (A+4)) (peak M D G)
      ((program n p (-1)).length*Real.exp (-(A+4)*L)) :=
  script hd (shared_forward hd (by linarith : 0 ≤ A+4) hL hM hMD hw hD hb hδ ht hG hg hr) hh hl

end FourierSchur.InteractionLayerNext.BandTree

end
end

-- Interaction Layer Panel Fold
section

/-! In a pairing round only one threshold at a fixed wire decides whether
the next parent is a genuine binary join or just the unpaired tail. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.InteractionLayerPanel
open TwistTree
open InteractionLayerLedger.Comb (Chunks chunks_word root branch)
open InteractionLayerShare (Clock addSites)
open PrefixCoordinates (Sites)
variable {M e n : ℕ} {b : Bool} {k l : Clock M} {a : Sites M}
  {xs : List (Site (Sites k.val))} {ys : List (Site (Sites l.val))}

def splitAt (a : Sites M) (e : ℕ) := (2*(a.2.val / 2^(e+1))+1)*2^e

def Together (k l : Clock M) (a : Sites M) (xs : List (Site (Sites k.val)))
    (ys : List (Site (Sites l.val))) :=
  ∀ (i : ℕ) s u, xs[i]? = some s → ys[i]? = some u → Match k l a s u

theorem next (hx : Chunks b xs e) (hy : Chunks b ys e)
    (h : Together k l a xs ys) (ha : a.2.val < k.val ↔ a.2.val < l.val)
    (he : splitAt a e < k.val ↔ splitAt a e < l.val) :
    Together k l a (pairSites b xs) (pairSites b ys) := by
  intro i p q h₁ h₂
  by_cases hi : a.2.val / 2^(e+1) = i
  · have hv : i*2^(e+1) = 2*i*2^e := by ring
    have hk : 2*i*2^e < k.val := by
      rw [← hv,← hx.next.1]
      exact List.getElem?_eq_some_iff.mp h₁ |>.choose
    have hl : 2*i*2^e < l.val := by
      rw [← hv,← hy.next.1]
      exact List.getElem?_eq_some_iff.mp h₂ |>.choose
    obtain ⟨s,hs,cs⟩ := get_cell hx hk
    obtain ⟨u,hu,cu⟩ := get_cell hy hl
    rw [splitAt,hi] at he
    rw [pair_at,hs] at h₁
    rw [pair_at,hu] at h₂
    by_cases hm : (2*i+1)*2^e < k.val
    · obtain ⟨t,ht,ct⟩ := get_cell hx hm
      obtain ⟨w,hw,cw⟩ := get_cell hy (he.mp hm)
      rw [ht,combine,Option.some.injEq] at h₁
      rw [hw,combine,Option.some.injEq] at h₂
      rw [← h₁,← h₂]
      exact (h _ _ _ hs hu).glue (h _ _ _ ht hw) cs ct cu cw hm (he.mp hm) ha
    · rw [no_cell hx (not_lt.mp hm),combine,Option.some.injEq] at h₁
      rw [no_cell hy (not_lt.mp (mt he.mpr hm)),combine,Option.some.injEq] at h₂
      rw [← h₁,← h₂]
      exact h _ _ _ hs hu
  · apply absent
    · intro hp
      exact hi ((widen_cell (cell hx.next h₁) a).mp hp).2.2
    · intro hq
      exact hi ((widen_cell (cell hy.next h₂) a).mp hq).2.2

theorem stem_one {s : Site (Sites k.val)} {u : Site (Sites l.val)}
    (h : Match k l a s u) (b : Bool) :
    Match k l a (joinSide b .empty s) (joinSide b .empty u) := by
  intro n v
  cases b <;> cases n <;> simp [joinSide,view_zero,view_next,
    show ∀ (k : Clock M) n v, ¬ View k a .empty n v from by
      intros; simp [View,InteractionLayerNext.BandTree.Sibling],h _ _]

theorem finish (hx : Chunks b xs e) (hy : Chunks b ys e)
    (h : Together k l a xs ys) (ha : a.2.val < k.val ↔ a.2.val < l.val)
    (hk : 0 < k.val) (hl : 0 < l.val) (hn : xs.length ≤ 2^n) (hm : ys.length ≤ 2^n)
    (he : ∀ j, e ≤ j → j < e+n → (splitAt a j < k.val ↔ splitAt a j < l.val)) :
    Match k l a (root b xs n) (root b ys n) := by
  induction n generalizing e xs ys with
  | zero =>
    have hx₀ := (hx.1 0).mpr (by simpa using hk)
    have hy₀ := (hy.1 0).mpr (by simpa using hl)
    rw [pow_zero] at hn hm
    match xs,ys with
    | [s],[u] => exact stem_one (h 0 s u rfl rfl) b
    | [],_ => simp at hx₀
    | _,[] => simp at hy₀
    | _::_::_,_ => simp at hn
    | _,_::_::_ => simp at hm
  | succ n ih =>
    rw [root,root]
    rw [pow_succ] at hn hm
    refine ih hx.next hy.next (next hx hy h ha (he e le_rfl (by omega))) ?_ ?_ ?_
    · rw [pair_count]; omega
    · rw [pair_count]; omega
    · intro j hj hj'
      exact he j (by omega) (by omega)

theorem branch_match (b : Bool) (hk : 0 < k.val) (hl : 0 < l.val)
    (hn : Nat.clog 2 k.val = n) (hm : Nat.clog 2 l.val = n)
    (ha : a.2.val < k.val ↔ a.2.val < l.val)
    (he : ∀ j < n, splitAt a j < k.val ↔ splitAt a j < l.val) :
    Match k l a (branch k.val b) (branch l.val b) := by
  rw [branch,branch,hn,hm]
  refine finish (chunks_word k.val b) (chunks_word l.val b) ?_ ha hk hl ?_ ?_ ?_
  · intro i s u hs hu
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp hs
    obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp hu
    intro j v
    simp [View,List.getElem_map,InteractionLayerNext.BandTree.Sibling]
  · simpa only [word,List.length_map,List.length_finRange,hn] using
      Nat.le_pow_clog (by decide : 1 < 2) k.val
  · simpa only [word,List.length_map,List.length_finRange,hm] using
      Nat.le_pow_clog (by decide : 1 < 2) l.val
  · intro j _ hj
    exact he j (by omega)

end FourierSchur.InteractionLayerPanel

end
end

-- Interaction Layer Dock Frame
section

/-! Reversible embedding of all length sectors in one table. Retrieval
uses the post-query letters, with the key copied out of the live tag. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerDock
open Model RoutingCircuit BitCircuit
open NandCompiler (join ket)
open PrefixCoordinates (Sites)
open InteractionLayerRoute (rows fullFrame table span)
open InteractionLayerShare (Clock Positive FullFamily ordering enter stacked ordered inflate loadFee)
open InteractionLayerAddress (size readKeys)
open ElementaryFixed (W)
open QueryScan (Input len)
variable {M d n : ℕ} {X : Type}

def tagWidth (p M n : ℕ) := width (Panel M p) + width (Input (2*M) (size M n))

def frameCost (p M d n : ℕ) :=
  192 * ((R M n + (0 + (0 + (0 + R M n))) + InteractionLayerDynamic.fee p M d (size M n)) +
    (2 + ((2+0) + InteractionLayerReturn.fee M (size M n) d) + 0)) +
  3 * ((width (Panel M p) + width (Tableaux.Word (2*M) d)) +
    span p (tagWidth p M n) (table M {d}))

def cost (p M d n : ℕ) := loadFee M d (width (W p × Bool)) + frameCost p M d n

variable (t : ℕ) (b : Bool) (i : Fin (n+1)) (en : Clock M → Bool)
  (f : Clock M → ℝ) (k : X → Clock M) (u : X → Sites M → Fin d)
  (p : ℕ) (hd : 1 ≤ d)

/-- The same physical wire layout is used for every value of the length. -/
theorem basis (hz : ∀ x a, len (keys t b i en k x) a ≤ M) :
    Reach (fun x => ket (join (code (k x,dial en f p (k x))) (code (u x ∘ ordering M))))
      (fun x => ket (output t b i en f k u p hd x).bits) (frameCost p M d n) := by
  have h := From.self (input en f k u p)
  have ha := InteractionLayerDynamic.forward p hd (ordering M)
    (keys t b i en k) (fun x => f (k x)) u (stamp t b i en f k p) hz
    (keys_from t b i en f k u p) h.fst.snd.fst h.snd (tag_from t b i en f k u p)
  have hr := InteractionLayerReturn.reverse p (fun x _ => f (k x)) (keys t b i en k)
    (ordering M) ⟨0,hd⟩ (fun _ _ => false) (stamp t b i en f k p) u hz
    (untag t b i en f k u p hd)
  have hb := restore t b i en f k u p hd hr
  have hket (x : X) :
      ket (join (code (k x,dial en f p (k x))) (code (u x ∘ ordering M))) =
        ket (code (input en f k u p x)) :=
    congrArg ket (GridFlagAux.code_pair (k x,dial en f p (k x)) (u x ∘ ordering M)).symm
  simp_rw [hket]
  exact Reach.of_from (raw ha) hb

def branch (x : X × Positive M) := x.2.val

def packed (x : FullFamily M d X) (z : X × Positive M) :=
  fullFrame p (fun _ => f z.2.val) (keys t b i en branch z) (ordering M)
    ⟨0,hd⟩ (fun _ => false) (stamp t b i en f branch p z) (inflate hd z.2.val (x z.2 z.1))

theorem dock (hz : ∀ (k : Positive M) a,
    len (readKeys (ordering M) t b i (en k.val) k.val) a ≤ M) (x : FullFamily M d X) :
    Reach (stacked hd x) (packed t b i en f p hd x) (cost p M d n) := by
  let Y := Σ _ : X × Positive M, Sites M → Fin d
  let a : Y → Clock M := fun r => r.1.2.val
  let w : Y → Sites M → Fin d := fun r => r.2
  have h := basis t b i en f a w p hd (fun r => hz r.1.2)
  refine (enter hd (dial en f p) x).trans ?_
  exact Reach.sum (J:=fun _ : X × Positive M => Sites M → Fin d) h
    (fun z u => inflate hd z.2.val (x z.2 z.1) u)

end FourierSchur.InteractionLayerDock

end
end

-- Interaction Layer Dock Sizes
section

/-! Explicit bounds on the packed panel and scan key. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.InteractionLayerDock
open BitCircuit
open QueryPulseThreshold (threshold digits base)
open InteractionLayerShare (loadFee fetchFee)
open InteractionLayerAddress (size keyFee)
open QueryScan (Input)
open ElementaryFixed (W)
variable {M d p H L n t r : ℕ} {A : ℝ}

theorem address_bits (hn : n ≤ Nat.clog 2 M) :
    size M n ≤ Nat.clog 2 M + 2 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  have ha : 2^n ≤ 2^Nat.clog 2 M := Nat.pow_le_pow_right (by decide) hn
  have hb := Nat.le_pow_clog (by decide : 1 < 2) M
  omega

theorem panel_bits (p M : ℕ) :
    width (Panel M p) = Nat.clog 2 (M+1) + (2*p+4+1) := rfl

theorem scan_bits (M n : ℕ) :
    width (Input (2*M) (size M n)) = 2*M*(size M n+1) := by
  simp only [Input,width_function,Fintype.card_fin,width_product,SortedJoin.width_word]
  rfl

theorem word_bits (M d : ℕ) :
    width (Tableaux.Word (2*M) d) = 2*M*Nat.clog 2 d := by
  change width (Fin (2*M) → Fin d) = _
  rw [width_function,Fintype.card_fin]
  rfl

theorem addresses (hM : 0 < M) (hH : 1 ≤ H) (hn : n ≤ Nat.clog 2 M)
    (hv : Nat.clog 2 M + 2 ≤ H) (hd : Nat.clog 2 d ≤ H) (hp : p ≤ H) :
    R M n ≤ 80*(M*H) ∧
    loadFee M d (width (W p × Bool)) ≤ 12000*(M*H) ∧
    width (Panel M p) + width (Input (2*M) (size M n)) ≤ 16*(M*H) ∧
    width (Tableaux.Word (2*M) d) ≤ 2*(M*H) := by
  have hc : Nat.clog 2 (M+1) ≤ H := by
    have hu : M+1 ≤ 2^n+2*M := (by omega : M+1 ≤ 2*M).trans (Nat.le_add_left _ _)
    exact (Nat.clog_mono_right 2 hu).trans ((address_bits hn).trans hv)
  have hs := (address_bits hn).trans hv
  have h₁ := Nat.le_mul_of_pos_left H hM
  have h₂ := Nat.le_mul_of_pos_right M hH
  have h₃ := Nat.mul_le_mul_left M hp
  have h₄ := Nat.mul_le_mul_left M hc
  have h₅ := Nat.mul_le_mul_left M hd
  have h₆ := Nat.mul_le_mul_left M hs
  have hb : SmallCycleControl.bits M = Nat.clog 2 (M+1) := rfl
  have ha : RectRegisters.A M d = Nat.clog 2 (M+1) + M * Nat.clog 2 d := by
    change width (Fin (M+1)) + width (Fin M → Fin d) = _
    rw [width_function,Fintype.card_fin]
    rfl
  rw [panel_bits,scan_bits,word_bits]
  simp only [R,keyFee,RectSlide.compareBill,width_product,SortedJoin.width_word,
    show width Bool = 1 from rfl,loadFee,fetchFee,hb,ha,word_bits,
    show width (W p) = 2*p+4 from rfl]
  refine ⟨?_,?_,?_,?_⟩ <;>
    nlinarith only [hc,hd,hp,hs,h₁,h₂,h₃,h₄,h₅,h₆,hM,hH]

end FourierSchur.InteractionLayerDock

end
end

-- Interaction Layer Link Bank
section

/-! One query list for a complete alphabet-cut band. Idle amplitudes
remain unconstrained. Active branches retain ordered sibling coverage. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLink
open Model (Bits)
open QueryKey (Layer)
open PrefixCoordinates (Sites)
open QueryCutLevel (Level)
open QueryCutLevelRows (Cuts)
open QueryPhysical (Schedule)
open QueryCapacity (requests)
open QuerySegmentsLayer (Full)
open InteractionLayerShare (Positive FullFamily ordering)
open InteractionLayerRoute (panel)
open RoutingCircuit (From)
open InteractionLayerLedger.Comb (tree)
open InteractionLayerNext.BandTree (Complete Cut)
variable {X : Type} {M d D w n i m k : ℕ} {j : Fin 3}

def Panels (rs : Strips M d) (R : ℕ) :=
  From (fun k : Positive M => k.val) (fun k => panel (ordering M) Prod.fst (full rs k)) R

def Pick (n i : ℕ) (rs : Layer (Sites k) d) :=
  rs = [] ∨ Nat.clog 2 k = n ∧ i < (Nat.clog 2 k+2)*Nat.clog 2 d ∧
    Complete (tree k) (Nat.clog 2 d) i rs

theorem Pick.level {rs : Layer (Sites k) d} (h : Pick n i rs) :
    Level (i % Nat.clog 2 d) rs := by
  rcases h with rfl|h
  · exact Level.empty _
  exact h.2.2.level

theorem choose_branch {x y : X → Full k d}
    (h : x = y ∨ Nat.clog 2 k = n ∧ Cut D w m i j x y) :
    ∃ rs t, Pick n i rs ∧ Branch D w j rs t x y := by
  rcases h with rfl|⟨hn,rs,hr,hi,hc,h⟩
  · exact ⟨[],0,Or.inl rfl,quiet _ _ _ _⟩
  obtain ⟨t,ht⟩ := active D hr h
  exact ⟨rs,t,Or.inr ⟨hn,hi,hc⟩,ht⟩

theorem cut_bank (p : ℕ) (hd : 1 ≤ d) (hw : w ≤ D)
    {x y : FullFamily M d X}
    (h : ∀ k, x k = y k ∨ Nat.clog 2 k.val.val = n ∧ Cut D w m i j (x k) (y k)) :
    ∃ (rs : Strips M d) (t : Positive M → ℝ),
      (∀ k, Pick n i (rs k)) ∧ (∀ k, Cuts (rs k)) ∧ (∀ k, |t k| ≤ 1) ∧
      ∀ {a : ℕ} (tag : X × Positive M → Bits a),
        Schedule p D (requests M (pool d (i % Nat.clog 2 d)))
          (shortFrame p hd rs (i % Nat.clog 2 d) t tag (phased rs j x))
          (shortFrame p hd rs (i % Nat.clog 2 d) t tag (phased rs j y)) := by
  choose rs t hr hb using fun k => choose_branch (h k)
  refine ⟨rs,t,hr,fun k => (hb k).valid,fun k => (hb k).clock,?_⟩
  intro a tag
  exact short_cut p hd hw (fun k => (hr k).level) (fun k => (hb k).valid)
    (fun k => (hb k).clock) tag (fun k => (hb k).initial) (fun k => (hb k).result)

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Basis
section

/-! Fixed-length physical compiler on the original tableau amplitudes.
The intermediate layer list, the time lookup and all layout evidence
are internal. The only oracle is the priced physical query bank. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLink
open Model
open QueryPulseThreshold (base threshold callBits callExponent pulseDegree)
open QueryPhysical (Library)
open QuerySegmentsBank (Bank)
open QuerySegmentsRotation (source)
open QuerySegmentsTargets (Coeff data energy)
open QueryCapacityPack (embed real_encoding)
open InteractionLayerWire (enc)
open InteractionLayerPrice (peak Paid)
variable {J X : Type} [Fintype J] [Nonempty J] {M d n w r : ℕ}
  {A : ℝ} {τ : J → Bits n}

def degree (A : ℝ) (r t : ℕ) := pulseDegree (A+4+6) 1 r + 4*(4*t+52) + 21

theorem narrow [Nonempty (Fin d)] (hτ : Function.Injective τ) (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℕ, threshold (A+4+6) 1 r ≤ L → B ≤ L →
    ∀ {D G R t : ℕ} {δ : ℝ} {lib : Library},
    (M:ℝ) ≤ Real.exp L → M ≤ D^2 → w ≤ D → (D:ℝ) ≤ Real.exp L →
    ∀ h : J → ℝ, (∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r) →
    Bank lib (callBits L (A+4+6) 1 r) M d D G R δ →
    δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L) → 2 ≤ t → G ≤ L^t → R ≤ L^t →
    ∀ x : X → Coeff J M d, (∀ i, energy (x i) ≤ 1) →
    (∀ i j a, w < Tableaux.width a.1.val → x i j a = 0) →
    Paid lib (enc (X:=X) (k:=M) d hτ (fun i => data (fun _ => 0) (x i)))
      (enc (X:=X) (k:=M) d hτ (fun i => data h (x i)))
      (M * L^(degree A r t)) (M * L^(degree A r t)) (peak M D G) (Real.exp (-A*L)) := by
  obtain ⟨B,hB,h⟩ := InteractionLayerPrice.Pulses.narrow_basis (k:=M) (d:=d) (J:=J) (X:=X) (r:=r) (w:=w)
    (embed d (source M) hτ) (real_encoding d (source M) hτ) hA
  let K := n + Fintype.card J + callBits 1 (A+4+6) 1 r
  refine ⟨max B (K:ℝ),hB.trans_le (le_max_left _ _),?_⟩
  intro L hL hK D G R t δ lib hM hm hw hD a ha hb hδ ht hG hR
  have hl := (base hL).1
  have ht' : L^t ≤ L^(4*t+52) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₀ : 0 < D := hb.letters.trans_le hb.scale
  have hs : (d:ℝ) ≤ Real.exp L := (Nat.cast_le.mpr hb.scale).trans hD
  have hK' : K ≤ L := Nat.cast_le.mp ((le_max_right _ _).trans hK)
  unfold K at hK'
  have hp : callBits L (A+4+6) 1 r ≤ L^t := by
    have hc : callBits L (A+4+6) 1 r = callBits 1 (A+4+6) 1 r * L := by
      simp [callBits,QueryPulseThreshold.bits,QueryPrecision.bits]
    rw [hc]
    exact (Nat.mul_le_mul_right _ (show callBits 1 (A+4+6) 1 r ≤ L by omega)).trans
      ((sq L).symm.le.trans (Nat.pow_le_pow_right (by omega) ht))
  have he : L ≤ L^t := Nat.le_self_pow (by omega) _
  obtain ⟨l,ys,_,_,hy,hh⟩ := h L hL ((le_max_left _ _).trans hK) hb.sites le_rfl hM
    hm hw hD a ha hb hδ (show 2 ≤ 4*t+52 by omega) (hG.trans ht') (hR.trans ht')
  exact hh (fun q hq => priced hτ hb.letters h₀ hw hL ht hb.sites hM hs hp (by omega)
    ((show Fintype.card J ≤ L^t by omega).trans (Nat.le_mul_of_pos_left _ hb.sites))
    (ys q) (hy q hq).2.1)

end FourierSchur.InteractionLayerLink

end
end

-- Small Capacity Physical
section

/-! A direct transform on all lengths at once. The same circuit works
for every subset of labels in the promise, forward and backward. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.SmallCapacity
open Model NandCompiler GateBounds SchurSlice
open SmallCycleControl (Digit)
open SchurControl (store)
open scoped Classical
variable {n : ℕ} {G δ : ℝ}

def gates (n : ℕ) (G : ℝ) :=
  tagCost n+((n:ℝ)+1)*(fee n+22*(changeFee n+G+changeFee n)+fee n)+tagCost n

theorem family (hd : 0 ≤ δ)
    (p : ∀ i : Digit n, ∃ z, ∃ c : Circuit (W i.val+z),
      Krovi.Fourier i.val z c δ ∧ (c.length:ℝ) ≤ G) :
    Approx (fun x : Inputs n => load (FourierCode.code n).input x.val)
      (fun x => load (FourierCode.code n).output (qft YoungForm.young x.val))
      (gates n G) (((n:ℝ)+1)*δ) := by
  have h := all (fun x : Inputs n => src x.val) (fun x => dst x.val)
    (fun i => block i hd (p i))
  exact Approx.surround ((input n).reindex (fun x : Inputs n => x.val))
    ((output n).reindex (fun x : Inputs n => x.val)) h

theorem physical (hd : 0 ≤ δ)
    (p : ∀ i : Digit n, ∃ z, ∃ c : Circuit (W i.val+z),
      Krovi.Fourier i.val z c δ ∧ (c.length:ℝ) ≤ G)
    (cut : Pairs n → Prop) :
    (fourierTask YoungForm.young (FourierCode.code n) cut).both (gates n G) (((n:ℝ)+1)*δ) := by
  apply GateBounds.reverse
  obtain ⟨z,c,hc,ec⟩ := family hd p
  refine ⟨z,c,hc,?_⟩
  rintro _ _ ⟨x,_,rfl,rfl⟩ hx
  exact ec ⟨x,hx⟩

theorem fixed_all {A : ℝ} {s : ℕ}
    (ha : 0 < A)
    (h : ∀ (k : ℕ) (ε : ℝ), 2 ≤ k → 0 < ε → ε ≤ 1/10 →
      ∃ a, ∃ c : Circuit (W k+a), Krovi.Fourier k a c (ε/6) ∧
        (c.length:ℝ) ≤ A*(k:ℝ)^2*Real.sqrt k*Real.log (k/ε)^s)
    (hn : 2 ≤ n) (hd : 0 < δ) (hu : δ ≤ 1/10) (i : Digit n) :
    ∃ a, ∃ c : Circuit (W i.val+a), Krovi.Fourier i.val a c (δ/6) ∧
      (c.length:ℝ) ≤ A*(n:ℝ)^3*Real.log (n/δ)^s := by
  have ht := (Krovi.logarithm hn hd hu).1
  have hp : 0 < Real.log (n/δ) := by linarith
  by_cases hi : 2 ≤ i.val
  · obtain ⟨a,c,e,hc⟩ := h _ δ hi hd hu
    have hw : (2:ℝ) ≤ i.val := by exact_mod_cast hi
    have hm : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hs : Real.sqrt i.val ≤ n := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    have hl : Real.log (i.val/δ) ≤ Real.log (n/δ) := Real.log_le_log
      (by positivity) (div_le_div_of_nonneg_right hm hd.le)
    have h₀ : 0 ≤ Real.log (i.val/δ) :=
      le_trans (by norm_num : (0:ℝ) ≤ 1) (Krovi.logarithm hi hd hu).1
    refine ⟨a,c,e,hc.trans ?_⟩
    rw [show A*(n:ℝ)^3 = A*(n:ℝ)^2*n by ring]
    gcongr
  · refine ⟨0,[],trivial_circuit (lt_of_not_ge hi) (by positivity),?_⟩
    rw [List.length_nil,Nat.cast_zero]
    positivity

end FourierSchur.SmallCapacity

end
end

-- Discrete Gaussian Splice
section

/-! Complete a tail generator on the four small precisions with
the legal empty circuit, writing its true width. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.DiscreteGaussianFamily
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (uniform_reindex binary_k)
open SmallEraseTM (parameters)
open TMPlaceCore (fast_unsigned)
open Polynomial (X eval_add eval_X eval_C)
variable {w : ℕ → ℕ}

def splice (w : ℕ → ℕ) (D : ∀ q : ℕ, Circuit (w (q+4))) : ∀ c, Circuit (w c)
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => []
  | q+4 => D q

theorem splice_small (D : ∀ q : ℕ, Circuit (w (q+4))) (c : ℕ) (h : c < 4) :
    splice w D c = [] := by
  interval_cases c <;> rfl

theorem splice_uniform (hw : Fast w) {D : ∀ q : ℕ, Circuit (w (q+4))}
    (hD : Uniform parameters (fun q => w (q+4)) D) :
    Uniform parameters w (splice w D) := by
  let E := splice w D
  let T := fun c : ℕ => D (c-4)
  let f := fun c : ℕ => decide (c < 4)
  have hf : Fast f := EffectiveLibraryBinary.nat_lt.comp
    ((fast_id (α:=ℕ)).pair (fast_const 4))
  have h := uniform_reindex hD (f:=fun c => c-4)
    (EffectiveLibraryBinary.nat_sub.comp ((fast_id (α:=ℕ)).pair (fast_const 4)))
  obtain ⟨y,hy,hd⟩ := (uniform_iff parameters T).mp h
  have hY : Writes (charge parameters E) (query parameters) y := by
    refine hy.reindex id (X+Polynomial.C (D 0).length) ?_
    rintro ⟨i,p⟩
    rw [eval_add,eval_X,eval_C]
    simp only [charge,id,T,E]
    by_cases hi : i < 4
    · rw [Nat.sub_eq_zero_of_le hi.le]
      omega
    · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
      rw [Nat.add_comm 4 q,Nat.add_sub_cancel,splice]
      omega
  let z := fun t : ℕ × ℕ => unsigned (w t.1)
  have hZ : Writes (charge parameters E) (query parameters) z :=
    fast_unsigned.apply (u:=fun t : ℕ × ℕ => w t.1)
      (hw.apply (u:=Prod.fst) (binary_k E))
  have hu := EffectiveLibraryInteger.tuple (f:=z) (g:=y) hZ hY
  have ha := hf.apply (u:=Prod.fst) (binary_k E)
  have hs := EffectiveLibraryInteger.tuple (f:=fun t : ℕ × ℕ => f t.1)
    (g:=fun t => (z t,y t)) ha hu
  have hg := fast_id (α:=Bool × Tape × Tape)
  have ho := (hg.fst.branch hg.snd.fst hg.snd.snd).apply
    (u:=fun t : ℕ × ℕ => (f t.1,z t,y t)) hs
  apply (uniform_iff parameters E).mpr
  refine ⟨fun t => if f t.1 then z t else y t,ho,?_⟩
  rintro ⟨i,p⟩
  simp only [f,decide_eq_true_eq]
  by_cases hi : i < 4
  · rw [if_pos hi]
    refine ⟨[],?_,by simp [z]⟩
    simp only [E,splice_small D i hi]
    exact .nil
  · rw [if_neg hi]
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
    rw [Nat.add_comm 4 q]
    have r := hd (q+4,p)
    simp only [describes,T,Nat.add_sub_cancel] at r
    exact r

end FourierSchur.DiscreteGaussianFamily

end
end

-- Discrete Gaussian Match
section

/-! Calibrate the actual threshold mean against the signed grid amplitudes.
All errors below are for complex amplitudes with their absolute phase. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.DiscreteGaussianMatch
open Model BinaryQFT GridGaussian DiscreteGaussianError
open FlagFourier (coeff)
open DiscreteGaussianArithmetic GridAmplification
open GridFlagAux (bitvec)
open DiscreteGaussianMain (average below below_mean prepareSigned scratch)
open NandCompiler (ket zeros)
open scoped Real

def rounds (c : ℕ) := 2^(extra c+1)

def factor (c : ℕ) : ℝ := Real.sin (angle (rounds c))

theorem rounds_pos (c : ℕ) : 1 ≤ rounds c := by unfold rounds; exact one_le_pow₀ (by norm_num)

theorem factor_lower (c : ℕ) : (2 * (rounds c:ℝ) + 1)⁻¹ ≤ factor c := by
  obtain ⟨ha,hb,hv⟩ := angle_bounds (rounds_pos c)
  refine le_trans ?_ (Real.mul_le_sin ha (by linarith [Real.pi_pos]))
  unfold angle
  field_simp
  exact le_of_eq (by ring)

theorem factor_pos (c : ℕ) : 0 < factor c :=
  lt_of_lt_of_le (by positivity) (factor_lower c)

theorem inverse_bound (c : ℕ) : ‖(factor c:ℂ)⁻¹‖ ≤ (2:ℝ)^(c+3) := by
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (factor_pos c)]
  have he : extra c ≤ c := by unfold extra; omega
  have hm : (rounds c:ℝ) ≤ 2^(c+1) := by
    unfold rounds
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hp : (1:ℝ) ≤ rounds c := by exact_mod_cast rounds_pos c
  refine (inv_anti₀ (by positivity) (factor_lower c)).trans ?_
  rw [inv_inv,show c+3 = c+1+2 by omega,pow_add (2:ℝ) (c+1)]
  linarith only [hm,hp]

theorem real_scale (c : ℕ) : prefactor c * (√2)^c = √(√2) := by
  have hp : 0 < prefactor c := by
    unfold prefactor
    have := Grid.spacing_pos (2^(2*c))
    positivity
  rw [← sq_eq_sq₀ (by positivity : 0 ≤ prefactor c * (√2)^c) (Real.sqrt_nonneg _),
    ← sq_eq_sq₀ (sq_nonneg _) (sq_nonneg _)]
  rw [← pow_mul,← pow_mul,show 2*2 = 4 by decide,mul_pow,prefactor_fourth,
    ← pow_mul,show c*4 = 2*(2*c) by omega,pow_mul (√2),Real.sq_sqrt (by norm_num),
    div_mul_cancel₀ _ (by positivity)]
  rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num)]

theorem calibration (c : ℕ) :
    coeff (width c) * (gain (extra c):ℂ) = (factor c:ℂ) * prefactor c := by
  have he : angle (rounds c) = π / denom (extra c) := by
    unfold angle rounds denom
    push_cast
    rfl
  have h : ((√2)^width c)⁻¹ * gain (extra c) = factor c * prefactor c := by
    rw [factor,he,gain,width,pow_add,pow_mul (√2) 2,Real.sq_sqrt (by norm_num),
      ← real_scale c]
    field_simp
  rw [coeff]
  exact_mod_cast h

def cutoff (c : ℕ) (x : Bits (2*c)) : ℕ :=
  threshold c (extra c) (digits c) (bitvec (2*c) x)

def predicate (c : ℕ) := below (cutoff c) (digits c+1)

def matched (c : ℕ) : Space (2*c) := WithLp.toLp 2
  (fun x => (factor c:ℂ)⁻¹ * (character c (2*c) x * average (predicate c) x))

theorem phase_mean (c : ℕ) (x : Bits (2*c)) :
    average (predicate c) x = (mean (digits c) (cutoff c x) : ℂ) := by
  have h : cutoff c x ≤ 2^(digits c+1) := cut_le _ _
  rw [predicate,below_mean _ _ h,mean]
  push_cast
  rfl

theorem mean_approx (c : ℕ) (hc : 4 ≤ c) (x : Bits (2*c)) :
    ‖average (predicate c) x -
      (wanted c (extra c) (Grid.signed (label _ x)) : ℂ)‖ ≤ 2 * ((2:ℝ)^digits c)⁻¹ := by
  rw [phase_mean,← bitvec_signed (show 1 ≤ 2*c by omega),← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact threshold_error c (extra c) (digits c) _ (shape_bound c (by omega) _)

theorem exact_coeff (c : ℕ) (hc : 4 ≤ c) (x : Bits (2*c)) :
    character c (2*c) x * (wanted c (extra c) (Grid.signed (label _ x)):ℂ) =
    (factor c:ℂ) * vector c x := by
  rw [vector,BinaryQFT.encode_at,coefficient,wanted,show upperPi c = theta c from rfl]
  by_cases ht : Within c (Grid.signed (label _ x))
  · rw [if_pos ht,if_pos ht, character, if_pos (support c hc _ ht),
      Complex.ofReal_mul, Complex.ofReal_mul, ← mul_assoc,calibration]
    rw [mul_assoc]
  · simp only [if_neg ht,mul_zero,Complex.ofReal_zero]

theorem multiply (c : ℕ) (x : Bits (2*c)) :
    character c (2*c) x * average (predicate c) x = (factor c:ℂ) * matched c x := by
  have hs : (factor c:ℂ) ≠ 0 := by exact_mod_cast (factor_pos c).ne'
  change _ = (factor c:ℂ) * ((factor c:ℂ)⁻¹ * _)
  rw [mul_inv_cancel_left₀ hs]

theorem coordinate_error (c : ℕ) (hc : 4 ≤ c) (x : Bits (2*c)) :
    ‖matched c x - vector c x‖ ≤ tolerance (2*c+6) := by
  have hs : (factor c:ℂ) ≠ 0 := by exact_mod_cast (factor_pos c).ne'
  have he : matched c x - vector c x = (factor c:ℂ)⁻¹ *
      (character c (2*c) x * (average (predicate c) x -
        (wanted c (extra c) (Grid.signed (label _ x)):ℂ))) := by
    rw [mul_sub,multiply,exact_coeff c hc,← mul_sub,inv_mul_cancel_left₀ hs]
  rw [he,norm_mul,norm_mul]
  refine (mul_le_mul (inverse_bound c) ?_ (by positivity) (by positivity)).trans
    (show (2:ℝ)^(c+3) * (2 * ((2:ℝ)^digits c)⁻¹) ≤ tolerance (2*c+6) from ?_)
  · exact (mul_le_of_le_one_left (norm_nonneg _) (character_bound c _ x)).trans
      (mean_approx c hc x)
  · unfold tolerance
    rw [show digits c = (c+3)+1+(2*c+6) by unfold digits; omega,
      pow_add (2:ℝ) (c+3+1),pow_succ (2:ℝ) (c+3)]
    field_simp
    exact le_rfl

theorem vector_error (c : ℕ) (hc : 4 ≤ c) :
    ‖matched c - vector c‖ ≤ tolerance (c+4) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (tolerance_pos _).le, EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (coordinate_error c hc i) 2)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card (Bits (2*c)) = 2^(2*c)
    by simp [Bits],nsmul_eq_mul]
  push_cast
  unfold tolerance
  rw [show 2*c+6 = c+(c+4)+2 by omega,pow_add (2:ℝ) (c+(c+4)),pow_add (2:ℝ) c,
    Nat.mul_comm 2 c,pow_mul]
  field_simp
  norm_num

theorem signed_bound (c : ℕ) (hc : 4 ≤ c) :
    ‖matched c - signedState (2*c)‖ ≤ tolerance (c+3) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (vector c) _).trans ?_
  refine (add_le_add (vector_error c hc) (global_error c (by omega))).trans_eq ?_
  unfold tolerance
  rw [show c+4 = c+3+1 by omega,pow_succ]
  field_simp
  ring

theorem physical (c a : ℕ) (hc : 4 ≤ c) (C : Circuit (2*c))
    (hC : ∀ x, run C (ket (zeros (2*c))) x = character c (2*c) x)
    {D : Circuit (2*c+(digits c+1)+(1+a))} (hd : SmallReflectionTM.Sets (predicate c) D) :
    ‖run (prepareSigned C D (rounds c)) (ket (zeros (2*c + scratch (2*c) (digits c+1) a))) -
      clean (2*c) (scratch (2*c) (digits c+1) a) (signedState (2*c))‖ ≤
        5 * Grid.spacing (2^(2*c)) := by
  refine DiscreteGaussianMain.signed_error (by omega) C hd (rounds_pos c) ?_ (signed_bound c hc)
  intro x
  rw [hC]
  exact multiply c x

theorem actual_error (q a : ℕ) (hq : 2 ≤ q)
    {D : Circuit (2*(q+2)+(digits (q+2)+1)+(1+a))}
    (hd : SmallReflectionTM.Sets (predicate (q+2)) D) :
    ‖run (prepareSigned (DiscreteGaussianWindow.actual q) D (rounds (q+2)))
        (ket (zeros (2*(q+2) + scratch (2*(q+2)) (digits (q+2)+1) a))) -
      clean (2*(q+2)) (scratch (2*(q+2)) (digits (q+2)+1) a) (signedState (2*(q+2)))‖ ≤
        5 * Grid.spacing (2^(2*(q+2))) :=
  physical (q+2) a (by omega) _ (DiscreteGaussianWindow.actual_amplitude q) hd

end FourierSchur.DiscreteGaussianMatch

end
end

-- Small Uniform Compare
section

/-! # The comparison restores every work bit by reversing its own prefix -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open NandCompiler (separate right_inj)
open SmallReflectionTM (wire)
open SmallCycleControl (bits registers)
variable {j : ℕ}

def BorrowState (x d : BitVec (n+1)) (j : ℕ) (y : Bits (testWidth n)) : Prop :=
  (∀ i : Fin (n+1), y (left _ _ i) = x.getLsbD i.val) ∧
  (∀ i : Fin (1+(n+1)), i.val < n+1-j → y (right _ _ i) = false) ∧
  y (right _ _ (current n j)) = borrow x d j

def cmpInput (x : BitVec (n+1)) : Bits (testWidth n) :=
  join (BitCircuit.code x) (zeros (1+(n+1)))

theorem zero_borrow (x d : BitVec (n+1)) : BorrowState x d 0 (cmpInput x) := by
  refine ⟨fun i => join_left _ _ i,fun i _ => join_right _ _ i,?_⟩
  rw [cmpInput,join_right,borrow,BitVec.carry_zero]
  rfl

theorem borrow_value (x d : BitVec (n+1)) (hj : j < n+1) {y : Bits (testWidth n)}
    (h : BorrowState x d j y) :
    run (borrowRow n d.toNat j) (ket y) =
      ket (Function.update y (right _ _ (current n (j+1))) (borrow x d (j+1))) := by
  have he : min j n = j := min_eq_left (by omega)
  have ht : y (destAt n j) = false := by
    apply h.2.1
    simp only [current]
    omega
  have ha : y (accAt n j) = borrow x d j := by rw [accAt,he,h.2.2]
  have hi : y (readAt n j) = x.getLsbD j := by rw [readAt,h.1,item]; simp only [he]
  rw [borrowRow_run,ht,Bool.false_xor,ha,hi,destAt,he,borrow_succ x d hj]
  rfl

theorem cmpPrefix_correct (x d : BitVec (n+1)) (hj : j ≤ n+1) :
    ∃ y, run (cmpPrefix n d.toNat j) (ket (cmpInput x)) = ket y ∧ BorrowState x d j y := by
  induction j with
  | zero => exact ⟨_,rfl,zero_borrow _ _⟩
  | succ j ih =>
    obtain ⟨y,hy,ey⟩ := ih (by omega)
    rw [cmpPrefix,List.range_succ,List.flatMap_append,List.flatMap_singleton,run_append,
      ← cmpPrefix,hy,borrow_value x d hj ey]
    refine ⟨_,rfl,?_,?_,Function.update_self ..⟩
    · intro i
      rw [Function.update_of_ne (separate _ _ _ _)]
      exact ey.1 _
    · intro i hi
      have hn : i ≠ current n (j+1) := by
        intro e
        subst i
        exact Nat.lt_irrefl _ hi
      rw [Function.update_of_ne ((right_inj _ _).ne hn)]
      exact ey.2.1 _ (by omega)

theorem ket_inj {x y : Bits n} (h : ket x = ket y) : x = y := by
  by_contra hn
  have he := congrArg (fun v : Space n => v x) h
  simp [ket,hn] at he

def cmp (n d : ℕ) := cmpPrefix n d (n+1) ++ dagger (cmpPrefix n d n)

theorem cmp_action (x d : BitVec (n+1)) :
    run (cmp n d.toNat) (ket (cmpInput x)) =
      ket (Function.update (cmpInput x) (cmpWire n) (x.ult d)) := by
  obtain ⟨y,hy,ey⟩ := cmpPrefix_correct x d (Nat.le_succ n)
  obtain ⟨z,hz,ez⟩ := cmpPrefix_untouched le_rfl d.toNat (cmpInput x) (x.ult d)
  have he := ket_inj (hy.symm.trans hz)
  subst z
  rw [cmp,run_append,run_dagger,LinearIsometryEquiv.symm_apply_eq,ez]
  rw [cmpPrefix,List.range_succ,List.flatMap_append,List.flatMap_singleton,run_append,
    ← cmpPrefix,hy,borrow_value x d (Nat.lt_succ_self n) ey,borrow_ult,cmpWire_eq]

theorem cmpPrefix_length (n d j : ℕ) :
    7*j ≤ (cmpPrefix n d j).length ∧ (cmpPrefix n d j).length ≤ 8*j := by
  induction j with
  | zero => simp [cmpPrefix]
  | succ j ih =>
    rw [cmpPrefix,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,
      ← cmpPrefix]
    have := borrowRow_bounds n d j
    omega

theorem cmp_length (n d : ℕ) :
    7*(n+1)+7*n ≤ (cmp n d).length ∧ (cmp n d).length ≤ 8*(n+1)+8*n := by
  rw [cmp,List.length_append,dagger_cost]
  have := cmpPrefix_length n d n
  have := cmpPrefix_length n d (n+1)
  omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Bounds
section

/-! # One quantitative family with the explicit binary request map -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open SmallCycleControl (registers)
open SmallValid (bits)
open EffectiveLibraryBinary (nat_sub)
open SmallDigits (precision)

open SmallQFT (accuracy ratio_two digits_ok memory_le poly_log)

theorem action_relax {N n : ℕ} {c : Circuit N} {δ ε : ℝ}
    (h : SmallQFT.Action n N c δ) (he : δ ≤ ε) : SmallQFT.Action n N c ε := by
  obtain ⟨a,b,hc,hd⟩ := h
  exact ⟨a,b,(fun x => (hc x).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))),
    fun x => (hd x).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

def Bounds (C : Stages) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ d : ℕ, ∀ (n : ℕ) (δ : ℝ), 2 ≤ n → 0 < δ → δ ≤ 1/2 →
    let i := request n (accuracy δ)
    (work i:ℝ) ≤ K * ((n:ℝ)*Real.log n + Real.log (n/δ)^d) ∧
    ((assemble C i).length:ℝ) ≤ K * (n:ℝ)^2 * Real.sqrt n * Real.log (n/δ)^d ∧
    SmallQFT.Action n (work i) (assemble C i) δ

theorem bounds {C : Stages} (hc : Correct C) : Bounds C := by
  obtain ⟨a,ha,d,h⟩ := poly_log
  let w := 4000000000001 * (3/Real.log 2 + a)
  let g := 12000000000000000*a
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨max w g,lt_of_lt_of_le (show 0 < g by unfold g; positivity) (le_max_right _ _),d,?_⟩
  intro n δ hn hd hu
  let t := precision n (accuracy δ)
  let q := Real.log (n/δ)^d
  let i := request n (accuracy δ)
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))
  have hq : 0 ≤ q := pow_nonneg (Real.log_nonneg ((show (1:ℝ) ≤ 2 by norm_num).trans
    (ratio_two hn hd hu))) _
  obtain ⟨hN,hg,ec⟩ := dyadic hc hn (accuracy δ)
  have ht := h n δ hn hd hu
  refine ⟨?_,hg.trans ?_,action_relax ec (digits_ok hd)⟩
  · have hm : (work i:ℝ) ≤ 4000000000001*(SmallCost.memory n t:ℝ) := by
      exact_mod_cast hN.le
    refine hm.trans ?_
    have he : (SmallCost.memory n t:ℝ) ≤ (3/Real.log 2+a)*((n:ℝ)*Real.log n+q) :=
      memory_le (δ:=δ) hn hq ha ht
    refine (mul_le_mul_of_nonneg_left he (by norm_num)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left w g) (add_nonneg (by positivity) hq)
  · calc
      _ ≤ 12000000000000000 * (n:ℝ)^2 * Real.sqrt n * (a*q) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = g*(n:ℝ)^2*Real.sqrt n*q := by unfold g; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hq
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right w g) (sq_nonneg _)) (Real.sqrt_nonneg _)

theorem growth_family : ∃ C : Stages, Correct C ∧ Bounds C := by
  obtain ⟨C,h⟩ := exists_stages
  exact ⟨C,h,bounds h⟩

theorem generated_bounds {C : Stages} (h : Correct C) (hu : GeneratedStages C) :
    Uniform parameters work (assemble C) ∧
    Uniform parameters work (fun i => dagger (assemble C i)) ∧ Bounds C :=
  ⟨uniform_assemble hu,uniform_inverse hu,bounds h⟩

end FourierSchur.SmallUniform

end
end

-- Row Halving Paid Base
section

/-! Algorithm 5.3. Lift the charged full-length actions of Lemma 6.1
to the actual sequence of basis changes. Keep the external denominator
in each device charge, including for the two small alphabets. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open RowRecursionPrice (changes delta rows width)
open InteractionLayerPrice (peak)
open QueryPhysical (Library)
open InitSchedule (size)
open InitCapacity (factor)
variable {L M r v J b Q F G : ℕ} {A C δ H : ℝ} {lib : Library}

theorem alphabet (h : Input L M r v) (a : Call) (ha : a ∈ calls L M r v J) :
    2 ≤ a.change.alphabet := by
  obtain ⟨_,_,hr,_,_,hd,_⟩ := data h
  rcases List.mem_append.mp ha with hx | hx
  · obtain ⟨i,_,hh⟩ := (occurrence ..).mp hx
    have hb : r ≤ size (base L r) i :=
      (Nat.le_add_right r (delta L r)).trans (RowHalving.base_le ..)
    rcases hh with rfl|rfl
    · change 2 ≤ 2*size (base L r) i
      omega
    · exact hr.trans hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
  have he := (cut h).2.2.1
  have hu := (data h).2.2.2.2.2.2.2.1
  simp only [List.mem_reverse,changes,List.mem_cons,List.not_mem_nil,or_false] at hc
  change 2 ≤ c.alphabet
  rcases hc with rfl|rfl|rfl|rfl <;> dsimp only <;> omega

theorem peak_le (h : Input L M r v) {D : ℕ} (hd : r ≤ D) (G : ℕ) :
    peak M D G ≤ ((M:ℝ)/r)*G := by
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (by have := (data h).2.2.1; omega)
  exact mul_le_mul_of_nonneg_right
    (max_le ((one_le_div hr).mpr (Nat.cast_le.mpr h.site))
      (div_le_div_of_nonneg_left (by positivity) hr (Nat.cast_le.mpr hd))) (by positivity)

abbrev time (a : Call) := Real.exp (-Real.pi*a.z)
def allot (A : ℝ) (L : ℕ) := Real.exp (-((A+1+1+1)*L))

/-- The stored list for each call is the forward list. -/
def Compiled (lib : Library) (L M r v J Q F : ℕ) (H δ : ℝ) (T : Call → List ℕ) : Prop :=
  ∀ a ∈ calls L M r v J,
    Bounded F H (T a) ∧
    ∀ ha : 1 ≤ a.change.alphabet, Shift lib a.change.cap a.change.alphabet
      a.change.limit ha (time a) Q δ (T a)

def Units (lib : Library) (L M r v J Q F G : ℕ) (δ : ℝ) : Prop :=
  ∀ a ∈ calls L M r v J, ∀ ha : 1 ≤ a.change.alphabet,
    Sector lib a.change.cap a.change.alphabet a.change.limit ha
      (time a) Q F (peak M a.D G) δ

theorem compile_units (h : Input L M r v) (he : ∀ a ∈ calls L M r v J, r ≤ a.D)
    (hp : Units lib L M r v J Q F G δ) :
    ∃ T, Compiled lib L M r v J Q F (((M:ℝ)/r)*G) δ T := by
  choose! T hx using fun a ha => shift (alphabet h a ha) (Real.exp_pos _)
    (hp a ha (le_trans (by decide) (alphabet h a ha)))
  refine ⟨T,fun a ha => ⟨?_,fun _ => (hx a ha).2⟩⟩
  have hb := (hx a ha).1
  exact ⟨hb.1,fun x hmem => (hb.2 x hmem).trans (peak_le h (he a ha) G)⟩

theorem allot_le (hA : 0 ≤ A) (L : ℕ) (C : ℝ) :
    Real.exp (-(A+1+1)*scale A C L) ≤ allot A L := by
  have hp : 2 ≤ dilation (A+1) C := by
    unfold dilation QueryPulseThreshold.threshold
    omega
  have hx : 2*(L:ℝ) ≤ scale A C L := by exact_mod_cast Nat.mul_le_mul_right L hp
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ A+1+1),
    mul_nonneg (by linarith : 0 ≤ A+1) (Nat.cast_nonneg (α:=ℝ) L)]

theorem weaken {n m : ℕ} {X : Type} {x : X → Model.Space n} {y : X → Model.Space m}
    {g e : ℝ} {l : List ℕ} (hc : TracedMove lib x y g δ l) (he : δ ≤ e) :
    TracedMove lib x y g e l := by
  obtain ⟨N,hx,hy,c,f,hf,hb,ha⟩ := hc.circuit
  exact ⟨hc.iso,N,hx,hy,c,f,hf,hb,fun i a =>
    (ha i a).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

theorem normalize (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hA : 0 ≤ A) (hL : 4 ≤ L) (hw : (b:ℝ)+1 ≤ factor A C * L)
    (he : size (base L r) J + M ≤ 2^b)
    (hp : Units lib L M r v J Q F G (Real.exp (-(A+1+1)*scale A C L))) :
    ∃ T, Compiled lib L M r v J Q F (((M:ℝ)/r)*G) (allot A L) T := by
  obtain ⟨T,hT⟩ := compile_units h
    (fun a hc => (stage h ha hL hw he a hc).2.2.2.1) hp
  exact ⟨T,fun a hc => ⟨(hT a hc).1,fun hd =>
    weaken ((hT a hc).2 hd) (allot_le hA L C)⟩⟩

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Paid Shared
section

/-! The shared phase program on the real length clock. Both adapters
are paid for in ordinary gates; neither issues tensor requests. The
zero-length amplitude passes unchanged through the shared operation. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowHalvingPaid
open InteractionLayerLength (UnitInput tagFee basis result common_script)
open InteractionLayerShare (collect live initial finalAmp weight forward backward)
open InteractionLayerPrice (Paid peak)
open QueryPhysical (Library)
open InteractionLayerLedger (priceBound)
open QueryPulseThreshold (threshold pulseDegree)
open PhaseLogCalls (Query Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)
open SmallCycleControl (bits registers)
open RectRegisters (A)
variable {M d w L r t D G : ℕ} {a h : ℝ} {lib : Library}

abbrev rank (a : ℝ) (r t : ℕ) := pulseDegree (a+4+6) 1 r + 4*t + 22

theorem tag_price (hl : threshold (a+4+6) 1 r ≤ L)
    (hm : 1 ≤ M) (hM : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) :
    tagFee M d + tagFee M d ≤ M*L^8 := by
  have hL := (QueryPulseThreshold.base hl).1
  have hc := (QueryPulseThreshold.digits hl (M:=M) (by simpa using hM)).2
  have he := (QueryPulseThreshold.digits hl (M:=d) (by simpa using hd)).1
  have hq : bits M ≤ L^2 :=
    (Nat.clog_mono_right 2 (by omega : M+1 ≤ 2*(2*M))).trans hc
  let z := M*L^2
  have hz : L^2 ≤ z := Nat.le_mul_of_pos_left _ hm
  have hb : 1 ≤ L^2 := Nat.pow_le_pow_left (by omega : 1 ≤ L) 2
  have hx : M * Nat.clog 2 d ≤ z := Nat.mul_le_mul_left _ (by omega)
  have hg : A M d ≤ 2*z := by
    change bits M + Fintype.card (Fin M)*Nat.clog 2 d ≤ _
    rw [Fintype.card_fin]
    omega
  have hi : registers M ≤ 2*z := by unfold registers; omega
  have htag : tagFee M d ≤ 1000*z := by unfold tagFee; omega
  have hk : 2000 ≤ L^6 := le_trans (by decide : 2000 ≤ 4^6) (Nat.pow_le_pow_left hL _)
  exact le_trans (by omega : tagFee M d + tagFee M d ≤ 2000*z)
    ((Nat.mul_le_mul_right _ hk).trans_eq (by unfold z; ring))

theorem shared_finish (ha : 0 ≤ a) : ∃ B : ℝ, 0 < B ∧
    ∀ L r : ℕ, threshold (a+4+6) 1 r ≤ L → B ≤ L →
    ∃ n p : ℕ, Odd p ∧ (program n p (-1)).length ≤ L^3 ∧ Inside (-1) (program n p (-1)) ∧
    ∀ {M d w D G t : ℕ} {lib : Library} [Nonempty (Fin d)], ∀ hd : 2 ≤ d,
      1 ≤ M → (M:ℝ) ≤ Real.exp L → (d:ℝ) ≤ Real.exp L → ∀ h ∈ Set.Icc (-1:ℝ) 0,
      Paid lib (collect (M:=M) (X:=UnitInput M d w) weight (live (by omega : 1 ≤ d) initial))
        (collect weight (live (by omega : 1 ≤ d) (finalAmp ((program n p (-1)).map (scale (-h))))))
        ((program n p (-1)).length * priceBound M L r t (a+4))
        ((program n p (-1)).length * priceBound M L r t (a+4))
        (peak M D G) ((program n p (-1)).length * Real.exp (-(a+4)*L)) →
      RowHalvingScale.Sector lib M d w (by omega) (Real.exp (-Real.pi*h))
        (M*L^rank a r t) (M*L^rank a r t) (peak M D G) (Real.exp (-a*L)) := by
  obtain ⟨B,hB,hcommon⟩ := common_script (A:=a+1) (by linarith)
  refine ⟨B,hB,?_⟩
  intro L r hl hb
  have hL := (QueryPulseThreshold.base hl).1
  obtain ⟨n,p,ho,hn,hi,he⟩ := hcommon L (by omega) hb
  refine ⟨n,p,ho,hn,hi,?_⟩
  intro M d w D G t lib inst hd hm hM hd' h hh hs
  have hd₁ : 1 ≤ d := by omega
  have h₁ := (Paid.ordinary (forward (M:=M) (w:=w) hd₁).close).trans hs
  have h₂ := h₁.trans (Paid.ordinary (backward hd₁ _).close)
  have h₃ := h₂.trans (Paid.ordinary (he (w:=w) hd hM hd' h hh))
  simp only [add_zero,zero_add] at h₃
  let u := pulseDegree (a+4+6) 1 r + 4*t + 21
  have hf : (program n p (-1)).length * priceBound M L r t (a+4) ≤ M*L^u := by
    refine (Nat.mul_le_mul_right _ hn).trans_eq ?_
    unfold priceBound u
    ring
  have ht : tagFee M d + tagFee M d ≤ M*L^u :=
    (tag_price hl hm hM hd').trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega : 0 < L) (by unfold u; omega)))
  have hx : 2*(M*L^u) ≤ M*L^rank a r t := by
    rw [show rank a r t = u+1 from rfl,pow_succ L u,← Nat.mul_assoc M (L^u) L,Nat.mul_comm 2 (M*L^u)]
    exact Nat.mul_le_mul_left _ (by omega)
  refine h₃.mono (by omega) (by omega) le_rfl ?_
  have herr := QueryPulse.call_tolerance hn (a+1)
  rw [show a+1+((3:ℕ):ℝ) = a+4 by norm_num; ring] at herr
  linarith only [herr,QueryPulse.three_errors hL a,Real.exp_pos (-(a+1)*L)]

end FourierSchur.RowHalvingPaid

end
end

-- Interaction Layer Ledger Joint
section

/-! Compilation with one shared choice of the phase program for all
lengths. The direct implementation sums ordinary costs and squared
dimensions over the selected branches, with no change to the peak. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLedger
open InteractionLayerLength
open InteractionLayerPrice (peak)
open QuerySegmentsBank QueryPulseThreshold
open QueryPhysical (Library)
open PhaseLogCalls (Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)

theorem joint {a : ℝ} (ha : 0 ≤ a) :
    ∃ B : ℝ, 0 < B ∧ ∀ {L r : ℕ}, threshold (a+4+6) 1 r ≤ L →
      B ≤ L → ∃ n p : ℕ, Odd p ∧ (program n p (-1)).length ≤ L^3 ∧
      Inside (-1) (program n p (-1)) ∧
      ∀ {M d w D G R t : ℕ} [Nonempty (Fin d)] {δ h : ℝ} {lib : Library},
      ∀ hd : 2 ≤ d, (M:ℝ) ≤ Real.exp L → M ≤ D^2 → w ≤ D → (D:ℝ) ≤ Real.exp L →
      (-1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r) →
      Bank lib (callBits L (a+4+6) 1 r) M d D G R δ →
      δ ≤ Real.exp (-callExponent (a+4+6) 1 r * L) →
      2 ≤ t → G ≤ L^t → R ≤ L^t →
      ∃ ys : Schedule M d w L r a, Valid D (program n p (-1)) ys ∧
        (Paid D t (program n p (-1)) ys →
          RowHalvingScale.Sector (Guard lib) M d w (by omega) (Real.exp (-Real.pi*h))
            (fee M d (bill M L r t a (program n p (-1))))
            ((M+1)*bill M L r t a (program n p (-1))) (peak M D G) (Real.exp (-a*L))) := by
  obtain ⟨B,hB,hs⟩ := common_script (show 0 ≤ a+1 by linarith)
  refine ⟨B,hB,?_⟩
  intro L r hl hb
  have hL := (base hl).1
  obtain ⟨n,p,hp,hcount,hi,he⟩ := hs L (by omega) hb
  refine ⟨n,p,hp,hcount,hi,?_⟩
  intro M d w D G R t _ δ h lib hd hM hMD hw hD hh hbank hδ ht hG hR
  obtain ⟨ys,hy,hu⟩ := sectors ha hl hM hMD hw hD hh hbank hδ ht hG hR hi
  refine ⟨ys,hy,?_⟩
  intro hpay
  have hc := he (w:=w) hd hM ((Nat.cast_le.mpr hbank.scale).trans hD) h ⟨hh.1,hh.2.1⟩
  apply (direct hd _ (by positivity) (hu hpay) hc).mono le_rfl le_rfl le_rfl
  exact aggregate_error hL hM hcount a

end FourierSchur.InteractionLayerLedger

end
end

-- Row Recursion Ledger Move
section

/-! A coherent approximation with a physical bill keeps the same transcript
with an entangled spectator. Each composition pads and concatenates both
circuits, and the adjoint reverses their physical bills. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open scoped Classical
namespace FourierSchur.RowHalvingScale.TracedMove
open Model Control NandCompiler GridFlagAux ShuffleLift RectShift QueryPhysical
variable {X Y : Type} {n m k t : ℕ} {B C δ ε : ℝ}
  {x : X → Space n} {y : X → Space m} {z : X → Space k}
  {lib : Library} {l r : List ℕ}

theorem local_gates (lib : Library) (h : Move x y B δ) : TracedMove lib x y B δ [] := by
  obtain ⟨N,hn,hm,c,hc,he⟩ := h.circuit
  exact ⟨h.iso,N,hn,hm,c,c.length,hc,.gates c,he⟩

theorem symm (h : TracedMove lib x y B δ l) : TracedMove lib y x B δ l.reverse := by
  obtain ⟨N,hn,hm,c,j,hc,hb,he⟩ := h.circuit
  refine ⟨fun f a => (h.iso f a).symm,N,hm,hn,dagger c,j,hc,hb.dagger,?_⟩
  intro I _ f a
  rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,
    norm_sub_rev,← h.iso]
  exact he f a

theorem trans (h : TracedMove lib x y B δ l) (g : TracedMove lib y z C ε r) : TracedMove lib x z (B+C) (δ+ε) (l++r) := by
  obtain ⟨N,hx,hy,c,j,hc,hb,he⟩ := h.circuit
  obtain ⟨M,hy',hz,d,k',hd,ha,hf⟩ := g.circuit
  have hN : N ≤ max N M := le_max_left _ _
  have hM : M ≤ max N M := le_max_right _ _
  obtain ⟨p,_,hp,ep⟩ := hb.pad hN
  obtain ⟨q,_,hq,eq⟩ := ha.pad hM
  refine ⟨fun f a => (h.iso f a).trans (g.iso f a),max N M,hx.trans hN,hz.trans hM,p++q,j+k',
    by rw [Nat.cast_add]; exact add_le_add hc hd,.seq hp hq,?_⟩
  intro I _ f a
  rw [run_append,add_mul]
  have hh := dist_triangle (run q (run p (ReachPad (hx.trans hN) (∑ i, a i • x (f i)))))
    (run q (ReachPad (hy.trans hN) (∑ i, a i • y (f i))))
    (ReachPad (hz.trans hM) (∑ i, a i • z (f i)))
  simp only [dist_eq_norm] at hh
  refine hh.trans (add_le_add ?_ ?_)
  · rw [← map_sub,(run q).norm_map,← ReachPad_comp hx hN,ep,← ReachPad_comp hy hN,
      ← map_sub,LinearIsometry.norm_map]
    exact he f a
  · rw [← ReachPad_comp hy' hM,eq,← ReachPad_comp hz hM,← map_sub,LinearIsometry.norm_map,h.iso]
    exact hf f a

theorem reindex (h : TracedMove lib x y B δ l) (e : Y → X) :
    TracedMove lib (fun j => x (e j)) (fun j => y (e j)) B δ l := by
  obtain ⟨N,hn,hm,c,j,hc,hb,he⟩ := h.circuit
  exact ⟨fun f a => h.iso (e ∘ f) a,N,hn,hm,c,j,hc,hb,fun f a => he (e ∘ f) a⟩

theorem superpose (h : TracedMove lib x y B δ l) {J : Y → Type} [∀ j, Fintype (J j)]
    (e : ∀ j, J j → X) (b : ∀ j, J j → ℂ) :
    TracedMove lib (fun j => ∑ u, b j u • x (e j u)) (fun j => ∑ u, b j u • y (e j u)) B δ l := by
  obtain ⟨N,hn,hm,c,j,hc,hb,he⟩ := h.circuit
  constructor
  · intro I _ f a
    simpa only [Fintype.sum_sigma, Finset.smul_sum, smul_smul] using
      h.iso (fun t : Σ i, J (f i) => e (f t.1) t.2) (fun t => a t.1 * b (f t.1) t.2)
  · refine ⟨N,hn,hm,c,j,hc,hb,?_⟩
    intro I _ f a
    simpa only [Fintype.sum_sigma, Finset.smul_sum, smul_smul] using
      he (fun t : Σ i, J (f i) => e (f t.1) t.2) (fun t => a t.1 * b (f t.1) t.2)

theorem left (h : TracedMove lib x y B δ l) (hd : 0 ≤ δ) (b : X → Bits t) :
    TracedMove lib (fun i => front (b i) (x i)) (fun i => front (b i) (y i)) B δ l := by
  obtain ⟨N,hn,hm,c,j,hc,hb,he⟩ := h.circuit
  constructor
  · intro I _ f a
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [front]
    rw [norm_slots,norm_slots]
    exact Finset.sum_congr rfl (fun j _ => congrArg (· ^ 2) (h.iso f (keep (b ∘ f) a j)))
  · refine ⟨t+N,Nat.add_le_add_left hn t,Nat.add_le_add_left hm t,
      place (turn (flat t N)) c,j,hc,hb.place _,?_⟩
    intro I _ f a
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))).mp
    simp only [front,map_sum,map_smul,Reach.pad_front hn,Reach.pad_front hm,slot_run,
      ← Finset.sum_sub_distrib,← smul_sub,← map_sub]
    rw [norm_slots,mul_pow,norm_slots,Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hh := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))).mpr
      (he f (keep (b ∘ f) a j))
    simpa only [map_sum,map_smul,smul_sub,Finset.sum_sub_distrib,mul_pow,Function.comp_def]
      using hh

end FourierSchur.RowHalvingScale.TracedMove

namespace FourierSchur.RowRecursionLedger
open Model QueryPhysical RowHalvingScale
variable {X : Type} {n m k : ℕ} {G H δ ε : ℝ}
  {x : X → Space n} {y : X → Space m} {z : X → Space k} {weight : X → ℝ}
  {lib : Library} {l r : List ℕ}

def Step (lib : Library) (weight : X → ℝ) (x : X → Space n) (y : X → Space m)
    (G δ : ℝ) (l : List ℕ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, ∃ g : ℕ, (g : ℝ) ≤ G ∧
    Billed (Extended lib) c g l ∧
    ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ * weight i

theorem Step.local_gates (lib : Library) (h : RowRecursion.Step weight x y G δ) :
    Step lib weight x y G δ [] := by
  obtain ⟨N,hn,hm,c,hc,he⟩ := h
  exact ⟨N,hn,hm,c,c.length,hc,.gates c,he⟩

theorem Step.trans (s : Step lib weight x y G δ l) (q : Step lib weight y z H ε r) :
    Step lib weight x z (G+H) (δ+ε) (l++r) := by
  obtain ⟨N,hx,hy,c,g,hc,hb,he⟩ := s
  obtain ⟨K,hy',hz,d,f,hd,ha,hf⟩ := q
  have hN : N ≤ max N K := le_max_left _ _
  have hK : K ≤ max N K := le_max_right _ _
  obtain ⟨p,_,hp,ep⟩ := hb.pad hN
  obtain ⟨u,_,hu,eu⟩ := ha.pad hK
  refine ⟨max N K,hx.trans hN,hz.trans hK,p++u,g+f,
    by rw [Nat.cast_add]; exact add_le_add hc hd,.seq hp hu,?_⟩
  intro i
  rw [run_append,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (run u (ReachPad (hy.trans hN) (y i))) _).trans
    (add_le_add ?_ ?_)
  · rw [← map_sub,(run u).norm_map,← ReachPad_comp hx hN,ep,← ReachPad_comp hy hN,
      ← map_sub,LinearIsometry.norm_map]
    exact he i
  · rw [← ReachPad_comp hy' hK,eu,← ReachPad_comp hz hK,← map_sub,LinearIsometry.norm_map]
    exact hf i

theorem Step.of_move (s : TracedMove lib x y G δ l) (hn : ∀ i, ‖x i‖ = weight i) :
    Step lib weight x y G δ l := by
  obtain ⟨N,hx,hy,c,g,hc,hb,he⟩ := s.circuit
  refine ⟨N,hx,hy,c,g,hc,hb,fun i => ?_⟩
  simpa only [Fintype.sum_unique,one_smul,hn] using
    he (fun _ : Unit => i) (fun _ => 1)

theorem Step.weighted (a : TracedMove lib x y G δ l) (hδ : 0 ≤ δ) (hy : ∀ i, ‖y i‖ ≤ weight i) :
    Step lib weight x y G δ l := by
  obtain ⟨N,hx,hz,c,g,hc,hb,he⟩ := a.circuit
  refine ⟨N,hx,hz,c,g,hc,hb,?_⟩
  intro i
  have hi := he (fun _ : Unit => i) (fun _ => 1)
  have hnorm := a.iso (fun _ : Unit => i) (fun _ => 1)
  simp only [Fintype.sum_unique,one_smul] at hi hnorm
  exact hi.trans (mul_le_mul_of_nonneg_left (hnorm.trans_le (hy i)) hδ)

end FourierSchur.RowRecursionLedger

end
end

-- Interaction Layer Panel Root
section

/-! Comparing two length sectors at every depth of the full tree. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerPanel
open Finset TwistTree
open PrefixCoordinates (Sites)
open QueryCapacity (zone)
open QueryKey (index)
open InteractionLayerLedger.Comb (tree branch_zone)
open InteractionLayerShare (Clock Positive ordering grow addSites)
variable {M n d i : ℕ} {k l : Clock M} {a : Sites M}

theorem zone_mem (k : Clock M) (a : Sites M) (b : Bool) :
    a ∈ addSites k (zone k.val b) ↔ a.2.val < k.val ∧ a.1 = b := by
  rw [addSites,mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.2.isLt,(mem_filter.mp hx).2⟩
  · rintro ⟨hk,hb⟩
    exact ⟨(a.1,⟨a.2.val,hk⟩),mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩

theorem zone_first (hk : 0 < k.val) :
    (index (ordering M) (addSites k (zone k.val false ∪ zone k.val true))).val = 0 := by
  apply index_val _ (fun _ _ => Nat.zero_le _)
  let x : Sites k.val := (false,⟨0,hk⟩)
  refine ⟨grow k x,mem_map.mpr ⟨x,mem_union_left _ (mem_filter.mpr ⟨mem_univ _,rfl⟩),rfl⟩,?_⟩
  rw [position]
  rfl

theorem zone_shade (hk : 0 < k.val) (b : Bool) : shade (zone k.val b) = b := by
  cases b with
  | false => simp [shade,zone]
  | true =>
    apply decide_eq_true
    exact ⟨(true,⟨0,hk⟩),mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

theorem tree_match (hk : 0 < k.val) (hl : 0 < l.val)
    (hn : Nat.clog 2 k.val = n) (hm : Nat.clog 2 l.val = n)
    (ha : a.2.val < k.val ↔ a.2.val < l.val)
    (he : ∀ j < n, splitAt a j < k.val ↔ splitAt a j < l.val) :
    Match k l a (tree k.val) (tree l.val) := by
  have ne (m : Clock M) (h : 0 < m.val) (b : Bool) : (zone m.val b).Nonempty :=
    ⟨(b,⟨0,h⟩),mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  apply (branch_match false hk hl hn hm ha he).node (branch_match true hk hl hn hm ha he)
  · rw [branch_zone,branch_zone]
    exact iff_of_true (ne k hk _) (ne l hl _)
  · rw [branch_zone,branch_zone]
    exact iff_of_true (ne k hk _) (ne l hl _)
  · rw [branch_zone,branch_zone,zone_mem,zone_mem,ha]
  · rw [branch_zone,branch_zone,zone_mem,zone_mem,ha]
  · intro _ _
    have hid := Fin.ext ((zone_first hk).trans (zone_first hl).symm)
    simp only [value,branch_zone,hid,zone_shade hk,zone_shade hl,zone_mem,ha]

def breaks (n : ℕ) (a : Sites M) :=
  a.2.val :: (List.range n).map (splitAt a)

theorem match_of_tests (k l : Positive M)
    (hn : Nat.clog 2 k.val.val = n) (hm : Nat.clog 2 l.val.val = n)
    (ht : ∀ t ∈ breaks n a, t < k.val.val ↔ t < l.val.val) :
    Match k.val l.val a (tree k.val.val) (tree l.val.val) := by
  refine tree_match k.property l.property hn hm (ht _ List.mem_cons_self) ?_
  intro j hj
  exact ht _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩))

end FourierSchur.InteractionLayerPanel

end
end

-- Interaction Layer Dock Plan
section

/-! One bank for a mixed-radix rotation band, including every inactive
length in the same sector. The bound is independent of the number of
active lengths and of the number of input amplitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerDock
open InteractionLayerShare (FullFamily stacked Positive)
open InteractionLayerPrice (Plan)
open InteractionLayerLedger.Comb (Turn Cut Slot Bus)
variable {M d D w m n e j g : ℕ} {b : Bool} {X : Type}

theorem turn (p : ℕ) (hd : 1 ≤ d) (hD : 0 < D) (hw : w ≤ D)
    (hg : cost p M d n ≤ g) {x y : FullFamily M d X}
    (h : ∀ k, x k = y k ∨ Nat.clog 2 k.val.val = n ∧ Turn D w m b e j (x k) (y k)) :
    Plan p M d D g (stacked hd x) (stacked hd y) := by
  obtain ⟨i,en,f,hz,hs⟩ := InteractionLayerCommon.turn_bank p hd hD hw h
  refine ⟨_,{d},packed e b i en f p hd x,packed e b i en f p hd y,by simp,?_,
    (dock e b i en f p hd hz x).mono hg,(dock e b i en f p hd hz y).mono hg,?_⟩
  · intro l hl
    obtain rfl := Finset.mem_singleton.mp hl
    exact ⟨hd,le_rfl⟩
  · exact hs (stamp e b i en f (branch (X:=X)) p)

theorem assemble (p : ℕ) (hd : 1 ≤ d) (hD : 0 < D) (hw : w ≤ D)
    (hg : ∀ n ≤ Nat.clog 2 M, cost p M d n ≤ g)
    (hc : ∀ (n : Fin (Nat.clog 2 M + 1))
      (i : Fin ((Nat.clog 2 M + 2)*Nat.clog 2 d)) (j : Fin 3)
      (x y : FullFamily M d X), (∀ k, x k = y k ∨ Nat.clog 2 k.val.val = n.val ∧
        Cut D w m i.val j (x k) (y k)) →
      Plan p M d D g (stacked hd x) (stacked hd y)) :
    Bus p D w m M d g X hd := by
  rintro ⟨n,⟨b,e,j⟩ | ⟨i,j⟩⟩ x y h
  · exact turn (b:=b) (e:=e.val) (j:=j.val) (m:=m) p hd hD hw
      (hg n.val (Nat.le_of_lt_succ n.isLt)) h
  · exact hc n i j x y h

end FourierSchur.InteractionLayerDock

end
end

-- Interaction Layer Dock Price
section

/-! Cost per common rotation band. There is no multiplier for the
number of clock sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace FourierSchur.InteractionLayerDock
open QueryPulseThreshold (threshold digits base)
open InteractionLayerAddress (size)
open InteractionLayerRoute (table_bound)
variable {M d p L n t r : ℕ} {A : ℝ}

theorem price (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t) (hM : 0 < M)
    (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) (hp : p ≤ L^t)
    (hn : n ≤ Nat.clog 2 M) : cost p M d n ≤ M * L^(4*t+35) := by
  have hl := (base hL).1
  have h₀ := (digits hL (by simpa using hm : (M:ℝ) ≤ Real.exp (1*L))).1
  have h₁ := (digits hL (by simpa using hd : (d:ℝ) ≤ Real.exp (1*L))).1
  have ht' : L^2 ≤ L^t := Nat.pow_le_pow_right (by omega) ht
  have hv : Nat.clog 2 M + 2 ≤ L^(t+1) := by
    rw [pow_succ]
    have h₄ : 4*L^t ≤ L^t*L := by
      rw [Nat.mul_comm 4]
      exact Nat.mul_le_mul_left _ hl
    omega
  have hu : Nat.clog 2 d ≤ L^(t+1) :=
    (Nat.le_add_right _ 1).trans (h₁.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hq : p ≤ L^(t+1) := hp.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hw := (address_bits hn).trans hv
  obtain ⟨hr,he,hk,hb⟩ := addresses hM (Nat.one_le_pow _ _ (by omega)) hn hv hu hq
  have hf := InteractionLayerDynamic.fee_power hL (t:=t+1) (by omega) hM hm hd hq hw
  have hg := InteractionLayerReturn.fee_power hL (t:=t+1) (by omega) hM hm hd hw
  have hs := table_bound (n:=tagWidth p M n) hL hM hm hd hp ht
  let B := M*L^(4*(t+1)+23)
  have hu₀ : M*L^(t+1) ≤ B :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hu₁ : M*L^(t+6) ≤ B :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have ht₀ : 1 ≤ B := Nat.mul_pos hM (pow_pos (by omega) _)
  have hprice : B*65536 ≤ M*L^(4*t+35) := by
    rw [show 4*t+35 = 4*(t+1)+23+8 by omega,pow_add,← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 8)
  have hk' : BitCircuit.width (Panel M p) ≤ tagWidth p M n :=
    Nat.le_add_right _ _
  change tagWidth p M n ≤ _ at hk
  unfold cost frameCost
  omega

end FourierSchur.InteractionLayerDock

end
end

-- Interaction Layer Link Frame
section

/-! A branch-dependent bank is loaded and erased coherently. The panel
is synthesized once per basis input from the physical length register. -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLink
open Model RoutingCircuit BitCircuit
open NandCompiler (ket join)
open PrefixCoordinates (Sites)
open QueryCutLevel (Level)
open QueryCutLevelRows (Cuts)
open InteractionLayerShare (Positive Clock FullFamily stacked enter inflate ordering)
open InteractionLayerEvolve (clocks cutRow)
open InteractionLayerRoute (branch panel programmable digitFee forwardFee)
variable {M d m R : ℕ} {X : Type}

def panelFee (p M d m R : ℕ) :=
  (digitFee (M+1) + R) + forwardFee p M d m (pool d m)

def frameFee (p M d m R : ℕ) :=
  rowFee p M d (width (Clock M × Dial p)) (pool d m) (panelFee p M d m R)
    (InteractionLayerUnpack.fee M d (pool d m))

def dockFee (p M d m R : ℕ) :=
  InteractionLayerShare.loadFee M d (width (Dial p)) + frameFee p M d m R

variable (p : ℕ) (hd : 1 ≤ d) {rs : Strips M d} (hl : ∀ k, Level m (rs k))
  (hr : ∀ k, Cuts (rs k)) (hp : Panels rs R) (t : Positive M → ℝ)
include hd hl hr hp

theorem basis (k : X → Positive M) (u : X → Sites M → Fin d) :
    Reach (fun x => ket (join (stamp p t (k x)) (code (u x ∘ ordering M))))
      (fun x => ket (cutRow p (clocks (t (k x))) (ordering M) (full rs (k x)) m
        (pool d m) (stamp p t (k x)) (u x))) (frameFee p M d m R) := by
  let q := fun x => full rs (k x)
  let tag := fun x => stamp p t (k x)
  let s := fun x => clocks (t (k x))
  have h₁ (x) : Level m (q x) := lift_level (k:=(k x).val) (hl (k x))
  have h₂ (x) : QueryKey.Static (q x) :=
    lift_static (k:=(k x).val) (static_of_cut (hr (k x)))
  have h₃ (x) : QuerySegmentsStatic.Regular Prod.fst (q x) :=
    lift_regular (k:=(k x).val) (hr (k x)).1
  have hj (j) (h : j ∈ pool d m) : 0 < j ∧ j ≤ d := pool_ok h
  have hf : From (branch (ordering M) tag u)
      (fun x => panel (ordering M) Prod.fst (q x)) (digitFee (M+1)+R) := by
    have h := (From.self (branch (ordering M) tag u)).fst
    unfold Panels at hp
    have h' := h.trans ((stamp_clock p t k).trans (hp.restrict k))
    simpa only [zero_add] using! h'
  have f := programmable p (ordering M) h₁ h₂ h₃ hj tag s u (stamp_read p t k) hf
  have b := InteractionLayerUnpack.dynamic_from p s (ordering M) tag u h₁ h₂ h₃ hd hj
    (fun x => pool_mem (h₁ x))
  have h := Reach.of_from f b
  simp only [HodgeLift.code_prod] at h
  exact h

theorem dock (x : FullFamily M d X) :
    Reach (stacked hd x)
      (shortFrame p hd rs m t (fun z => stamp p t z.2) x) (dockFee p M d m R) := by
  let Y := Σ _ : X × Positive M, Sites M → Fin d
  let k := fun r : Y => r.1.2
  let u := fun r : Y => r.2
  refine (enter hd (dial p t) x).trans ?_
  exact Reach.sum (J:=fun _ : X × Positive M => Sites M → Fin d)
    (basis p hd hl hr hp t k u) (fun z a => inflate hd z.2.val (x z.2 z.1) a)

end FourierSchur.InteractionLayerLink

end
end

-- Small Capacity Price
section

/-! Polynomial base-case cost with an explicit charge for the test,
work registers, changes of word size and coherent length register. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
noncomputable section
namespace FourierSchur.SmallCapacity
open Model GateBounds SchurSlice LabelConversion
open SmallCycleControl (Digit)
variable {n : ℕ} {A L δ : ℝ}

def overhead (n : ℕ) :=
  tagCost n+(n+1)*(fee n+22*(changeFee n+changeFee n)+fee n)+tagCost n

private theorem arithmetic (n b : ℕ) (h : b ≤ n) :
    let W := (n*4+1)*b
    let t := 192*2+3*(W+(b+1+W))
    let r := (n*4+1)*(b*2+b*(4*b+8)+2)
    let f := 192*(0+(0+2+(b*2+2))+(0+2))+3*(b+1+(b+1))
    let p := 192*(r+r)+3*(W+W)
    t+(n+1)*(f+22*(p+p)+f)+t ≤ 4000000*(n+1)^4 := by
  intro W t r f p
  unfold t f p r W
  have he (m : ℕ) : m ≤ n → m*m ≤ n*n := fun a => Nat.mul_le_mul a a
  have hh := he b h
  nlinarith [Nat.mul_le_mul_left n h,Nat.mul_le_mul_left n hh,
    Nat.mul_le_mul_left (n^2) h,Nat.mul_le_mul_left (n^2) hh,Nat.zero_le (n^3),
    Nat.zero_le (n^4)]

theorem overhead_bound (n : ℕ) : overhead n ≤ 4000000*(n+1)^4 :=
  arithmetic n (digits n) (Nat.clog_le_of_le_pow Nat.lt_two_pow_self)

theorem price (n : ℕ) (g : ℝ) :
    gates n g ≤ 4000000*((n:ℝ)+1)^4+22*((n:ℝ)+1)*g := by
  have h := (Nat.cast_le (α:=ℝ)).mpr (overhead_bound n)
  unfold overhead at h
  push_cast at h
  unfold gates
  linarith

theorem adjusted (hn : 2 ≤ n) (hd : 0 < δ) (hu : δ ≤ 1/10) :
    0 < δ/((n:ℝ)+1) ∧ δ/((n:ℝ)+1) ≤ 1/10 ∧
    Real.log (n/(δ/((n:ℝ)+1))) ≤ 3 * Real.log (n/δ) := by
  have hv : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h : (n:ℝ)+1 ≤ n/δ := (le_div_iff₀ hd).mpr (by nlinarith)
  have h₁ := Real.log_le_log (by positivity) h
  have h₂ := (Krovi.logarithm hn hd hu).1
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith),?_⟩
  rw [show (n:ℝ)/(δ/(n+1)) = (n+1)*(n/δ) by field_simp,
    Real.log_mul (by positivity) (by positivity)]
  linarith

theorem total_bound (s : ℕ) (hA : 0 < A) (hn : 2 ≤ n) (hd : 0 < δ) (hu : δ ≤ 1/10) :
    gates n (A*(n:ℝ)^3*Real.log (n/(δ/((n:ℝ)+1)))^s) ≤
      (64000000+44*A*3^s)*(n:ℝ)^4*Real.log (n/δ)^s := by
  obtain ⟨hh,hb,h⟩ := adjusted hn hd hu
  have hl := (Krovi.logarithm hn hh hb).1
  have hq := (Krovi.logarithm hn hd hu).1
  have h₀ : 0 ≤ Real.log (n/(δ/((n:ℝ)+1))) := by linarith
  have hv : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hx : (n:ℝ)+1 ≤ 2*n := by linarith
  refine (price n _).trans ?_
  calc
    _ ≤ 4000000*(2*(n:ℝ))^4*Real.log (n/δ)^s+
        22*(2*(n:ℝ))*(A*(n:ℝ)^3*(3*Real.log (n/δ))^s) := by
      apply add_le_add
      · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq))
        gcongr
      · gcongr
    _ = _ := by rw [mul_pow (3:ℝ)];ring

end FourierSchur.SmallCapacity

end
end

-- Small Capacity Skip
section

/-! Coherently omit calls of capacity zero or one, including the
all-empty case in a segmented tensor product. -/
set_option autoImplicit false
set_option maxHeartbeats 530000
noncomputable section
namespace FourierSchur.SmallCapacity
open Model NandCompiler GateBounds Tableaux
open SmallCycleControl (Digit)
open scoped Classical
variable {m w : ℕ}

theorem identical (x : Images m → ℂ) (i : Digit m) (hi : i.val < 2) :
    src x i = dst x i := by
  let _ : Subsingleton (Fin i.val) := ⟨fun a b => Fin.ext (by omega)⟩
  have h : Fintype.card (FourierLabel i.val) = 1 := by
    rw [YoungComplete.label_count]
    exact Fintype.card_eq_one_iff.mpr ⟨1,fun _ => Subsingleton.elim _ _⟩
  obtain ⟨L,hL⟩ := Fintype.card_eq_one_iff.mp h
  have e : (FourierCode.code m).input ⟨i,1⟩ = (FourierCode.code m).output ⟨i,L⟩ := by
    have t : FourierCode.images (n:=m) ⟨i,1⟩ = FourierCode.pairs (n:=m) ⟨i,L⟩ := by
      refine Sigma.ext rfl ?_
      exact heq_of_eq (Subsingleton.elim (α:=Raw i.val) _ _)
    exact congrArg (fun a => FourierCode.pack m _ (FourierCode.fields a)) t
  rw [src,dst,Finset.sum_eq_single_of_mem (1 : Perm i.val) (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem L (Finset.mem_univ _)]
  · simp only [qft]
    rw [Finset.sum_eq_single_of_mem (1 : Perm i.val) (Finset.mem_univ _)]
    · rw [trivial_entry hi,Complex.ofReal_one,one_mul,e]
    · exact fun _ _ he => False.elim (he (Subsingleton.elim _ _))
  · exact fun l _ he => False.elim (he (hL l))
  · exact fun _ _ he => False.elim (he (Subsingleton.elim _ _))

theorem skip (hm : m ≤ 1) : (narrow Main.data m w).both 0 0 := by
  apply GateBounds.reverse
  refine ⟨0,[],by simp,?_⟩
  rintro _ _ ⟨x,_,rfl,rfl⟩ _
  have he : load (FourierCode.code m).input x =
      load (FourierCode.code m).output (qft YoungForm.young x) := by
    rw [SignPost.load_eq,SignPost.load_eq,Fintype.sum_sigma,Fintype.sum_sigma]
    exact Finset.sum_congr rfl (fun i _ => identical x i (by omega))
  change ‖clean _ 0 (load (FourierCode.code m).input x)-
    clean _ 0 (load (FourierCode.code m).output (qft YoungForm.young x))‖ ≤ _
  rw [he,sub_self,norm_zero]

end FourierSchur.SmallCapacity

end
end

-- Discrete Gaussian Oracle
section

/-! A reversible implementation of the signed Gaussian threshold. The first
ancilla is the answer bit. Every other wire, including all Bennett work
bits, is restored exactly before applying the phase marker. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.DiscreteGaussianOracle
open Model NandCompiler SmallReflectionTM
open GridFlagAux (bitvec code_bitvec bitvec_toNat)
open BitCircuit (HasCost code)
open DiscreteGaussianArithmetic (digits fee threshold_cost)
open DiscreteGaussianError (extra)
variable {n t a g : ℕ}

def unpack (n t : ℕ) (x : Bits (n+t)) : BitVec n × BitVec t :=
  (bitvec n (x ∘ left n t), bitvec t (x ∘ right n t))

theorem unpack_code (x : Bits (n+t)) : code (unpack n t x) = x := by
  change Fin.append (code (bitvec n (x ∘ left n t))) (code (bitvec t (x ∘ right n t))) = x
  rw [code_bitvec,code_bitvec]
  exact bits_ext (fun i => Fin.append_left _ _ i) (fun i => Fin.append_right _ _ i)

def CleanTest (f : Bits n → Bool) (D : Circuit (n+(1+a))) : Prop :=
  ∀ x : Bits n, run D (ket (join x (zeros (1+a)))) =
    ket (join x (join (fun _ : Fin 1 => f x) (zeros a)))

theorem sets {f : Bits n → Bool} {D : Circuit (n+(1+a))} (h : CleanTest f D) :
    Sets f D := by
  intro x
  refine ⟨_,h x,?_⟩
  rw [wire,join_right,join_left]

theorem compile {f : BitVec n × BitVec t → Bool} (hf : HasCost f g) :
    ∃ D : Circuit ((n+t)+(1+16*g)), D.length ≤ 192*g+1 ∧
      CleanTest (fun x => f (unpack n t x)) D := by
  let m := n+t
  let u := 16*g
  let src := left m (1+u)
  let dst := right m (1+u) ∘ left 1 u
  let tmp := right m (1+u) ∘ right 1 u
  have hd : Function.Injective dst := (right_inj _ _).comp (left_inj _ _)
  have ht : Function.Injective tmp := (right_inj _ _).comp (right_inj _ _)
  have hsd : Apart src dst := fun _ _ => separate _ _ _ _
  have hst : Apart src tmp := fun _ _ => separate _ _ _ _
  have hdt : Apart dst tmp := fun i j => (right_inj _ _).ne (separate _ _ i j)
  obtain ⟨D,hD,he⟩ := SmallBatch.of_cost hf src dst tmp hd ht hsd hst hdt
  refine ⟨D,hD,?_⟩
  intro x
  let v := join x (zeros (1+u))
  have hv : v ∘ src = code (unpack n t x) := by
    rw [unpack_code]
    exact funext fun i => join_left x _ i
  have hz : ZeroOn tmp v := fun i => join_right _ _ _
  obtain ⟨y,hy,ey,fr⟩ := he _ v hv hz
  rw [hy]
  apply congrArg ket
  apply bits_ext
  · intro i
    rw [join_left]
    exact (congrFun (fr.read hsd) i).trans (join_left x _ i)
  · intro i
    rw [join_right]
    change (y ∘ right m (1+u)) i = _
    apply congrFun _ i
    apply bits_ext
    · intro j
      rw [join_left]
      change y (dst j) = f (unpack n t x)
      rw [ey]
      have e : v (dst j) = false := join_right _ _ _
      rw [e,Bool.false_xor]
      rfl
    · intro j
      rw [join_right]
      exact fr.zero hdt.symm hz j

abbrev test := DiscreteGaussianMatch.predicate

def work (c : ℕ) := 16 * fee (2*c) c (digits c)
def price (c : ℕ) := 192 * fee (2*c) c (digits c) + 1

theorem clean_test (c : ℕ) (hc : 1 ≤ c) :
    ∃ D : Circuit (2*c+(digits c+1)+(1+work c)),
      D.length ≤ price c ∧ CleanTest (test c) D := by
  obtain ⟨D,hD,he⟩ := compile (threshold_cost c (extra c) (digits c) (w:=2*c) (by omega))
  refine ⟨D,hD,?_⟩
  simp only [unpack,bitvec_toNat] at he
  exact he

theorem oracle (c : ℕ) (hc : 1 ≤ c) :
    ∃ D : Circuit (2*c+(digits c+1)+(1+work c)),
      D.length ≤ price c ∧ Sets (test c) D := by
  obtain ⟨D,hD,h⟩ := clean_test c hc
  exact ⟨D,hD,sets h⟩

open ElementarySize (IsPolynomial const index precision_size gates_size)
open EffectiveLibraryBits (Fast)

theorem fee_poly : IsPolynomial (fun c => fee (2*c) c (digits c)) := by
  have hw := (const 2).mul index
  have hp := ((const 3).mul index).add (const 10)
  have hm := index.add (const 4)
  have hb := ((((const 2).mul hm).add (const 0)).add (const 4))
  have ht := (((const 30).mul hb).add hm).add (const 3)
  have hn := ((const 2).mul ht).add (const 1)
  have hd := precision_size hw hn hp (const 2)
  have hg := gates_size hw hn hp (const 2)
  have hv := ((const 2).mul hd).add (const 4)
  have hj := (((const 4).mul (hw.add (const 2))).add (const 7))
  have hwin := ((const 2).mul ((const 2).add hj)).add (const 1)
  have hkeep := (hwin.add (hg.add (const 2))).add (hv.mul (const 3))
  have hcmp := (((const 4).mul hv).add (const 7)).add
    (((const 8).mul ((hv.add (const 1)).pow 2)).add ((hv.mul (const 2)).add (const 2)))
  exact hkeep.add hcmp

theorem work_poly : IsPolynomial work := (const 16).mul fee_poly

theorem price_poly : IsPolynomial price := ((const 192).mul fee_poly).add (const 1)

theorem work_fast : Fast work := by
  obtain ⟨P,hP⟩ := work_poly
  rw [← funext hP]
  exact SmallUniform.polynomial_fast P

theorem price_fast : Fast price := by
  obtain ⟨P,hP⟩ := price_poly
  rw [← funext hP]
  exact SmallUniform.polynomial_fast P

end FourierSchur.DiscreteGaussianOracle

end
end

-- Small Uniform Compare TM
section

/-! # Uniform, output-sensitive comparison on arbitrary binary address families -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

variable {w a b d : ℕ → ℕ} {i j k : ∀ q, Fin (w q)}

theorem uniform_negativeAnd (hw : Fast w) (hi : Fast (fun q => (i q).val))
    (hj : Fast (fun q => (j q).val)) (hk : Fast (fun q => (k q).val))
    (hij : ∀ q, i q ≠ j q) (hik : ∀ q, i q ≠ k q) (hjk : ∀ q, j q ≠ k q) :
    Uniform parameters w (fun q => negativeAnd (i q) (j q) (k q) (hij q) (hik q) (hjk q)) := by
  have h₁ := uniform_not hw hi
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append h₁
    (uniform_triple hw hi hj hk hij hik hjk)) h₁

theorem readAt_family (ha : Fast a) (hb : Fast b) :
    Fast (fun q => (readAt (a q) (b q)).val) :=
  fast_two (f:=min) min_fast hb ha

theorem accAt_family (ha : Fast a) (hb : Fast b) :
    Fast (fun q => (accAt (a q) (b q)).val) :=
  acc_address_fast (succ_fast.comp ha) (readAt_family ha hb)

theorem destAt_family (ha : Fast a) (hb : Fast b) :
    Fast (fun q => (destAt (a q) (b q)).val) :=
  acc_address_fast (succ_fast.comp ha) (succ_fast.comp (readAt_family ha hb))

theorem uniform_borrowRow (ha : Fast a) (hd : Fast d) (hb : Fast b) :
    Uniform parameters (fun q => testWidth (a q))
      (fun q => borrowRow (a q) (d q) (b q)) := by
  have hw := testWidth_fast.comp ha
  have hi := readAt_family ha hb
  have hj := accAt_family ha hb
  have hk := destAt_family ha hb
  have h₀ : Uniform parameters (fun q => testWidth (a q))
      (fun q => testRow (a q) (b q)) :=
    uniform_negativeAnd hw hi hj hk (fun q => (acc_ne_read (a q) (b q)).symm)
      (fun q => read_ne_dest (a q) (b q)) (fun q => acc_ne_dest (a q) (b q))
  have h₁ : Uniform parameters (fun q => testWidth (a q))
      (fun q => oneBorrow (a q) (b q)) :=
    TMAdjoint.uniform_append (uniform_negativeAnd hw hj hi hk
      (fun q => acc_ne_read (a q) (b q)) (fun q => acc_ne_dest (a q) (b q))
      (fun q => read_ne_dest (a q) (b q))) (uniform_not hw hk)
  exact uniform_branch h₁ h₀ (bit_fast.comp (hd.pair hb)) 8
    (fun _ => le_rfl) (fun _ => Nat.le_succ 7)

theorem uniform_cmpPrefix (ha : Fast a) (hd : Fast d) (hb : Fast b) :
    Uniform parameters (fun q => testWidth (a q))
      (fun q => cmpPrefix (a q) (d q) (b q)) := by
  have h := uniform_borrowRow (ha.comp TMPair.unpair.fst) (hd.comp TMPair.unpair.fst)
    TMPair.unpair.snd
  refine uniform_range (fun q => borrowRow (a q) (d q)) (testWidth_fast.comp ha) hb ?_ h
  intro q
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 7)).trans
    (cmpPrefix_length (a q) (d q) (b q)).1

theorem uniform_cmp (ha : Fast a) (hd : Fast d) :
    Uniform parameters (fun q => testWidth (a q)) (fun q => cmp (a q) (d q)) :=
  TMAdjoint.uniform_append (uniform_cmpPrefix ha hd (succ_fast.comp ha))
    (TMAdjoint.uniform_dagger (uniform_cmpPrefix ha hd ha))

theorem uniform_cmp_pair :
    Uniform parameters (fun q => testWidth q.unpair.1) (fun q => cmp q.unpair.1 q.unpair.2) :=
  uniform_cmp TMPair.unpair.fst TMPair.unpair.snd

theorem uniform_cmp_pair_inverse :
    Uniform parameters (fun q => testWidth q.unpair.1)
      (fun q => dagger (cmp q.unpair.1 q.unpair.2)) :=
  TMAdjoint.uniform_dagger uniform_cmp_pair

end FourierSchur.SmallUniform

end
end

-- Row Halving Paid History
section

/-! The transcript obtained by concatenating the actual forward and
adjoint device lists of all 2J + 4 calls in execution order. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open RowRecursionPrice (changes delta width retained)
open InitSchedule (size)
open RowHalving (loss)
open QueryPhysical (Library)
variable {L M r v J Q F : ℕ} {A H : ℝ} {lib : Library} {T : Call → List ℕ}

def emit (T : Call → List ℕ) (a : Call) :=
  if a.change.inverse then (T a).reverse else T a

def logbook (L M r v J : ℕ) (T : Call → List ℕ) :=
  (calls L M r v J).flatMap (emit T)

def upper (L M r v : ℕ) (T : Call → List ℕ) (i : ℕ) :=
  T (high M v L (size (base L r) i))

def lower (L M r v : ℕ) (T : Call → List ℕ) (i : ℕ) :=
  T (low M v L (size (base L r) i))

def last (L M r v : ℕ) (T : Call → List ℕ) (d w : ℕ) (inv : Bool) :=
  T (undo L r v ⟨M,d,w,inv⟩)

def forward (L M r v : ℕ) (T : Call → List ℕ) :=
  let p := last L M r v T
  let w := width M r v
  p r v false ++ (p (2*delta L r) w true).reverse ++ [] ++
    p (height L r) w false ++ (p (base L r) v true).reverse

theorem loop_eq (L M r v J : ℕ) (T : Call → List ℕ) :
    (loop L M r v J).flatMap (emit T) = history (upper L M r v T) (lower L M r v T) J := by
  induction J with
  | zero => rfl
  | succ i ih =>
    simp only [loop,List.flatMap_cons,history,ih,List.append_assoc]
    rfl

theorem exact_order (h : Input L M r v) (J : ℕ) (T : Call → List ℕ) :
    logbook L M r v J T =
      history (upper L M r v T) (lower L M r v T) J ++ (forward L M r v T).reverse := by
  have hh : RowRecursionPrice.rows L r (base L r) = height L r := by
    rw [(cut h).2.2.1]
    unfold height
    omega
  rw [logbook,calls,List.flatMap_append,loop_eq,changes,hh]
  simp [forward,last,List.reverse_append,List.append_assoc,emit,undo]

theorem bound_entries {as : List Call} (h : ∀ a ∈ as, Bounded F H (T a)) :
    Bounded (as.length*F) H (as.flatMap (emit T)) := by
  induction as with
  | nil => simp [Bounded,QueryPhysical.squares]
  | cons a as ih =>
    have hx : Bounded F H (emit T a) := by
      have ha := h a List.mem_cons_self
      unfold emit
      split
      · exact ha.flip
      · exact ha
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (_*_),List.flatMap_cons]
    exact hx.join (ih (fun x h' => h x (List.mem_cons_of_mem _ h')))

theorem book_bound (hs : Compiled lib L M r v J Q F H (allot A L) T) :
    Bounded ((2*J+4)*F) H (logbook L M r v J T) := by
  rw [← call_count L M r v J]
  exact bound_entries (fun a ha => (hs a ha).1)

theorem pairs (h : Input L M r v)
    (hs : Compiled lib L M r v J Q F H (allot A L) T) :
    Receipts lib (upper L M r v T) (lower L M r v T) M v (L^5)
      (base L r) (A+1) L (fun _ => Q) (fun _ => Q) J
      (le_trans (data h).2.2.1 (Nat.le_add_right ..)) := by
  have he : allot A L ≤ loss (A+1) L := by
    unfold allot loss
    exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) L])
  intro i hi
  let j := size (base L r) i
  have hj : 2 ≤ j := (data h).2.2.1.trans ((Nat.le_add_right r (delta L r)).trans
    (RowHalving.base_le ..))
  have hh : high M v L j ∈ calls L M r v J :=
    List.mem_append.mpr (Or.inl ((occurrence ..).mpr ⟨i,hi,Or.inl rfl⟩))
  have hl : low M v L j ∈ calls L M r v J :=
    List.mem_append.mpr (Or.inl ((occurrence ..).mpr ⟨i,hi,Or.inr rfl⟩))
  have hp : Real.exp (-Real.pi * HalfParams.shift (L^5) j L) =
      InitDecay.parameter (L^5) j L := by
    rw [HalfParams.shift,InitDecay.parameter]
    congr 1
    ring
  have a := (hs _ hh).2 (by change 1 ≤ 2*j; omega)
  have b := (hs _ hl).2 (by change 1 ≤ j; omega)
  simp only [time,high,low,hp] at a b
  exact ⟨weaken a he,weaken b he⟩

end FourierSchur.RowHalvingPaid

end
end

-- Row Recursion Ledger Fourier
section

/-! Keep the bill of one actual Fourier circuit through the two spectator
registers and the variable-length coset isometry. The control fields do
not duplicate this call. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionLedger
open Model QueryPhysical GateBounds
open RowHalvingScale (Trace TracedMove)
variable {lib : Library} {l : List ℕ} {n v w : ℕ} {g η : ℝ}

def Fourier (lib : Library) (n w : ℕ) (g η : ℝ) (l : List ℕ) : Prop :=
  let T := narrow Main.data n w
  ∃ a : ℕ, ∃ c : Circuit (T.wires+a), ∃ k : ℕ, (k:ℝ) ≤ g ∧
    Billed (Extended lib) c k l ∧
    ∀ x y, T.valid x y → ‖x‖ = 1 →
      ‖run c (clean T.wires a x) - clean T.wires a y‖ ≤ η

theorem Fourier.local_gates (lib : Library) (h : (narrow Main.data n w).has g η) :
    Fourier lib n w g η [] := by
  obtain ⟨a,c,hc,he⟩ := h
  exact ⟨a,c,c.length,hc,.gates c,he⟩

theorem Fourier.restrict (h : Fourier lib n w g η l) (hvw : v ≤ w) :
    Fourier lib n v g η l := by
  obtain ⟨a,c,k,hc,hb,he⟩ := h
  refine ⟨a,c,k,hc,hb,?_⟩
  rintro x y ⟨z,hz,hx,hy⟩
  exact he x y ⟨z,fun i hi => hz i (fun e => hi (e.trans hvw)),hx,hy⟩

theorem Fourier.has (h : Fourier lib n w g η l) {R : ℕ} (hr : Priced lib R) :
    (narrow Main.data n w).has (g+((squares l*R:ℕ):ℝ)) η := by
  obtain ⟨a,c,k,hc,hb,he⟩ := h
  refine ⟨a,c,?_,he⟩
  exact (Nat.cast_le.mpr (priced (extended_priced hr) hb)).trans
    (by rw [Nat.cast_add]; exact add_le_add hc le_rfl)

section
open RectShift
variable {X : Type} {m : ℕ} {x : X → Space n} {y : X → Space m} {B δ : ℝ}

theorem normalized [Fintype X]
    (hx : ∀ a : X → ℂ, ‖∑ i, a i • x i‖^2 = ∑ i, ‖a i‖^2)
    (hy : ∀ a : X → ℂ, ‖∑ i, a i • y i‖^2 = ∑ i, ‖a i‖^2)
    (h : Trace lib (fun a : UnitVec X => ∑ i, a.val i • x i)
      (fun a => ∑ i, a.val i • y i) B δ l) :
    TracedMove lib x y B δ l := by
  have hi {I : Type} [Fintype I] (f : I → X) (a : I → ℂ) :
      ‖∑ i, a i • x (f i)‖ = ‖∑ i, a i • y (f i)‖ := by
    rw [← group f a x, ← group f a y]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hx _).trans (hy _).symm)
  obtain ⟨N,hn,hm,c,k,hc,hb,he⟩ := h
  refine ⟨hi,N,hn,hm,c,k,hc,hb,?_⟩
  intro I _ f a
  refine RectShift.scale hn hm c (hi f a) ?_
  intro z hz
  let b := fun j => ∑ i, if j = f i then z * a i else 0
  have hg {k : ℕ} (v : X → Space k) : ∑ j, b j • v j = z • ∑ i, a i • v (f i) := by
    simp only [b,group,Finset.smul_sum,smul_smul]
  have hb : ∑ i, ‖b i‖^2 = 1 := by rw [← hx,hg,hz,one_pow]
  rw [← hg,← hg]
  exact he ⟨b,hb⟩

end
end FourierSchur.RowRecursionLedger

namespace FourierSchur.RectFJ
open QueryPhysical (Library)
open RowRecursionLedger (Fourier)
open RowHalvingScale (Trace)
variable {lib : Library} {l : List ℕ}
open Model NandCompiler Tableaux GateBounds SchurVariableSlice
open SchurControl SchurVariable
open RectRegisters (Branch)
variable {n d v : ℕ} {g η : ℝ}

theorem joint_billed (hη : 0 ≤ η) (hf : Fourier lib n v g η l) :
    Trace lib (fun a : UnitVec n d v => keep (contents n d) (input a) src)
      (fun a => keep (contents n d) (input a) dst) g η l := by
  obtain ⟨b,c,j,hc,hb,h⟩ := hf
  change Circuit (W n+b) at c
  have hw := Nat.le_add_right (W n) b
  have ht := Nat.add_le_add_left hw (t n d)
  have hu := Nat.add_le_add_left ht (u n)
  refine ⟨_,hu,hu,carry (u n) (carry (t n d) c),j,hc,?_,fun a => ?_⟩
  · exact (hb.place (GridFlagAux.turn (Control.flat (t n d) (W n+b)))).place (GridFlagAux.turn (Control.flat (u n) (t n d+(W n+b))))
  apply (sq_le_sq₀ (norm_nonneg _) hη).mp
  have hi : Function.Injective (fun k : Fin (n+1) => BitCircuit.code k) :=
    BitCircuit.Encoding.inj
  have hj (k : Fin (n+1)) : Function.Injective (fun μ => BitCircuit.code (contents n d k μ)) :=
    BitCircuit.Encoding.inj.comp (contents_injective k)
  unfold keep
  rw [difference ht _ hi]
  calc
    _ ≤ ∑ k, η^2 * (∑ x, ‖(input a).val k x‖^2) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [difference hw _ (hj k),← SchurCode.load_norm_sq (SchurCode.code k.val d).input,
        ← norm_sq k ((input a).val k),Finset.mul_sum]
      refine Finset.sum_le_sum fun μ _ => ?_
      rw [ReachPad_add,← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (scaled c h _ _ (valid k (amplitudes a.val k) (support a.val k) μ)) 2
    _ = η^2 := by rw [← Finset.mul_sum,(input a).property,mul_one]

theorem execute_billed (hη : 0 ≤ η) (hf : Fourier lib n v g η l) (d : ℕ) :
    Trace lib (fun a : UnitVec n d v => onImages (contents n d) (input a))
      (fun a => ∑ i, a.val i • RectRegisters.dst i) g η l := by
  have h := joint_billed (d:=d) hη hf
  have he : (fun a : UnitVec n d v => ∑ i, a.val i • RectRegisters.dst i) =
      (fun a => onLabels (contents n d) (input a)) :=
    funext fun a => (target_amplitudes a).symm
  rw [he]
  simp only [keep,store,src,dst,map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn] at h
  exact h

end FourierSchur.RectFJ

namespace FourierSchur.RowRecursionLedger
open Model RectRegisters
open SchurFront (wiringBudget)
open RowHalvingScale (Trace TracedMove)
variable {lib : QueryPhysical.Library} {l : List ℕ} {n d v : ℕ} {g δ η : ℝ}

theorem fj (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/10) (hη : 0 ≤ η) (hf : Fourier lib n v g η l) :
    TracedMove lib (src (N:=n) (v:=v) hd) dst
      ((wiringBudget n d δ:ℝ)+g) (δ+η) l := by
  have hc := Trace.local_gates lib (RectFJ.coset hn hd hδ hδ' v)
  exact normalized (RectFJ.norm_src hd) RectFJ.norm_dst (hc.trans (RectFJ.execute_billed hη hf d))

end FourierSchur.RowRecursionLedger

/-! The compressed rectangle uses the same billed Fourier circuit three
times. The first and third uses are adjoints. Each call retains its own
copy of the complete tensor history. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open scoped Classical
namespace FourierSchur.RectWalk
open Tableaux RectRegisters RectShift Model NandCompiler
open RectMiddle (front_sum front_smul)
open SchurFront (variableWord)
open RowHalvingScale (TracedMove)
variable {N d v K : ℕ} {B δ : ℝ} {lib : QueryPhysical.Library} {l : List ℕ}

theorem prepare_billed (hd : 2 ≤ d) (hδ : 0 ≤ δ)
    (h : TracedMove lib (src (N:=N) (v:=v) hd) dst B δ l) :
    TracedMove lib initial (RectMiddle.full (N:=N) (v:=v) hd) B δ l.reverse := by
  have t := (h.symm.reindex top).left hδ Item.tag
  simp only [dst,top,top_dst,front_ket] at t
  exact t

theorem project_billed (hd : 2 ≤ d) (hδ : 0 ≤ δ)
    (h : TracedMove lib (src (N:=N) (v:=v) hd) dst B δ l) (T : ∀ i : Item N d v, SYT i.r) :
    TracedMove lib (fun i => columns hd i (T i)) (fun i => projected hd i (T i)) B δ l := by
  let e := fun q : Σ i : Item N d v, Keys i => branch q.1 (T q.1) q.2
  have g := (h.reindex e).left hδ (fun q => variableWord hd q.1.l q.2.1)
  have t := g.superpose (Y:=Item N d v) (J:=Keys) (fun i a => ⟨i,a⟩) amp
  simp only [e,expand] at t
  exact t

theorem change_column_billed (hd : 2 ≤ d) (hδ : 0 ≤ δ)
    (h : TracedMove lib (src (N:=N) (v:=v) hd) dst B δ l)
    (r : Reach (RectReplace.source (N:=N) (v:=v) hd) (RectReplace.target hd) K) :
    TracedMove lib (RectMiddle.lower (N:=N) (v:=v) hd) (fun i => i.final hd)
      (B+K+B) (δ+δ) (l ++ l.reverse) := by
  have a := (project_billed hd hδ h (fun i => i.L.C)).left hδ Item.tag
  have b := (project_billed hd hδ h (fun i => i.Q)).symm
  have t := (a.trans (TracedMove.local_gates lib (replace hd r))).trans b
  rw [add_zero,List.append_nil] at t
  exact t

end FourierSchur.RectWalk

namespace FourierSchur.RowRecursionLedger
open Model NandCompiler RectRegisters
open RowHalvingScale (TracedMove Bounded)
open SchurFront (wiringBudget)
open RectEncoder (Label input output complete)
variable {N d v K : ℕ} {g g' δ δ' : ℝ} {l : List ℕ} {lib : QueryPhysical.Library}

def triple (l : List ℕ) := l.reverse ++ l ++ l.reverse

theorem triple_bound {F : ℕ} {H : ℝ} (h : Bounded F H l) : Bounded (3*F) H (triple l) := by
  rw [show 3*F = F+F+F by omega]
  exact (h.flip.join h).join h.flip

theorem label_move (he : N = d*v) (hd : 1 ≤ d) (hv : 1 ≤ v)
    (h : TracedMove lib (fun i : Item N d v => ket i.input) (RectOne.final hd) g δ l) :
    TracedMove lib (fun q : Label N d v => ket (input q)) (output hd) g δ l := by
  choose i h₁ h₂ using complete he hd hv
  have t := h.reindex i
  simpa only [h₁,h₂] using t

theorem weaken_move {X : Type} {a b : ℕ} {x : X → Space a} {y : X → Space b}
    (h : TracedMove lib x y g δ l) (hg : g ≤ g') (hδ : δ ≤ δ') : TracedMove lib x y g' δ' l := by
  obtain ⟨M,hx,hy,c,j,hc,hb,hc'⟩ := h.circuit
  exact ⟨h.iso,M,hx,hy,c,j,hc.trans hg,hb,fun f z =>
    (hc' f z).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))⟩

theorem join_three (he : N = d*v) (hd : 2 ≤ d) (hv : 1 ≤ v)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/10)
    (f : Fourier lib N v g δ l)
    (h : Close (HodgeData.source (N:=N) (v:=v) hd) (HodgeData.target hd) K δ) :
    TracedMove lib (fun i : Item N d v => ket i.input) (fun i => i.final hd)
      (3*g + ↑(RectBudget.static N d v + (3*wiringBudget N d δ+K))) (7*δ) (triple l) := by
  have hn := hd.trans ((Nat.le_mul_of_pos_right d hv).trans_eq he.symm)
  have F := fj hn hd hδ hδ' hδ.le f
  have ht := add_nonneg hδ.le hδ.le
  have a := TracedMove.local_gates lib (RectShift.exact_move (RectCreate.reach he hd hv))
  have b := RectWalk.prepare_billed hd ht F
  have c := TracedMove.local_gates lib (RectMiddle.implement hd hδ.le h)
  have e := RectWalk.change_column_billed hd ht F (RectReplace.physical he hd hv)
  have z := ((a.trans b).trans c).trans e
  simp only [List.nil_append,List.append_nil] at z
  rw [triple,List.append_assoc]
  refine weaken_move z ?_ ?_
  · simp only [RectBudget.static,if_neg (by omega : d ≠ 1),Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat]
    exact le_of_eq (by ring)
  · exact le_of_eq (by ring)

open RectEncoder (fee bound depth)

theorem rect_raw (he : N = d*v) (hd : 2 ≤ d) (hv : 1 ≤ v)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (f : Fourier lib N v g (δ/8) l) :
    TracedMove lib (fun q : Label N d v => ket (input q)) (output (by omega))
      (3*g+↑(fee N d v δ)) δ (triple l) := by
  have he₁ : 0 < δ/8 := by positivity
  have he₂ : δ/8 ≤ 1/10 := by linarith
  have h := HodgeCircuit.implement N d v he hd hv (δ/8) he₁ he₂
  have t := join_three he hd hv he₁ he₂ f h
  apply label_move he (by omega) hv
  have eq : RectOne.final (by omega : 1 ≤ d) (N:=N) (v:=v) = fun i => i.final hd :=
    funext (RectOne.final_eq hd)
  rw [eq,fee,if_neg (by omega : d ≠ 1)]
  exact weaken_move t le_rfl (by linarith)

theorem rect_encode : ∃ C c : ℕ, ∀ {lib : QueryPhysical.Library} {l : List ℕ}
    {N d v : ℕ} {δ g : ℝ}, N = d*v → ∀ hd : 2 ≤ d,
    1 ≤ v → 0 < δ → δ ≤ 1/2 → Fourier lib N v g (δ/8) l →
      TracedMove lib (fun q : Label N d v => ket (input q)) (output (by omega))
        (3*g+↑(C*N*(Nat.clog 2 ⌈((N:ℝ)+2)/δ⌉₊+1)^c)) δ (triple l) := by
  obtain ⟨C,c,h⟩ := bound
  refine ⟨C,c,?_⟩
  intro lib l N d v δ g he hd hv hδ hδ' f
  exact weaken_move (rect_raw he hd hv hδ hδ' f)
    (add_le_add le_rfl (Nat.cast_le.mpr (h he (by omega) hv hδ (by linarith)))) le_rfl

theorem rectangle (A B : ℝ) (hA : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {lib : QueryPhysical.Library} {l : List ℕ} {N d v : ℕ} {L g : ℝ}, N = d*v → ∀ hd : 2 ≤ d, 1 ≤ v →
    1 ≤ L → (N:ℝ) ≤ Real.exp (B*L) →
    Fourier lib N v g (Real.exp (-(A*L))/80) l →
      TracedMove lib (fun q : Label N d v => ket (input q)) (output (by omega))
        (3*g+C*N*L^c) (Real.exp (-(A*L))) (triple l) := by
  obtain ⟨K,c,h⟩ := rect_encode
  refine ⟨(K:ℝ)*(8*(Real.log 40+B+A))^c,c,?_⟩
  intro lib l N d v L g he hd hv hL hN f
  have hn := hd.trans ((Nat.le_mul_of_pos_right d hv).trans_eq he.symm)
  let δ := Real.exp (-(A*L))/10
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/2 := by
    have h₁ := Real.exp_le_one_iff.mpr (show -(A*L) ≤ 0 by nlinarith)
    unfold δ
    linarith
  rw [show Real.exp (-(A*L))/80 = δ/8 by unfold δ; ring] at f
  refine weaken_move (h he hd hv hδ hδ' f) ?_ ?_
  · have t := depth (by omega : 1 ≤ N) hN hL hA
    apply add_le_add le_rfl
    change ((K*N*(RectPrecision.depth N δ)^c:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t c)
      (by positivity : (0:ℝ) ≤ K*N)).trans ?_
    exact le_of_eq (by simp only [mul_pow]; ring)
  · unfold δ
    linarith [Real.exp_pos (-(A*L))]

end FourierSchur.RowRecursionLedger

end
end
end

-- Row Recursion Ledger Guard
section

/-! Compile the zero-controlled suffix separately on each part of the
physical bill. Only one controlled copy of each tensor invocation occurs.
The inactive branch is unchanged on arbitrary (also unnormalized) vectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionLedger
open Model NandCompiler Control ShuffleLift QueryPhysical
open RowRecursionBoundary (branches packed zero_control)
open RowRecursion (flagged region ideal liftWords Upper branchBits rawBits positioned empty_last)
open RowCut (Words)
open AppendInsert (Source)
variable {M r d h w v N m g R : ℕ} {t G δ : ℝ}
  {lib : Library} {l : List ℕ} {c : Circuit N}

inductive Under (lib : Library) : ∀ n : ℕ, ℕ → Circuit n → Prop
  | plain {k b : ℕ} {u : Circuit k} (hc : Extended lib k b u) :
      Under lib k b u
  | guarded {k b : ℕ} {u : Circuit k} {D : Circuit (k+1)}
      (hc : Extended lib k b u) (hD : D.length ≤ 22*u.length)
      (he : ∀ x z, run D (branches x z) = branches (run u x) z) :
      Under lib (k+1) b D

theorem under_priced (hr : Priced lib R) : Priced (Under lib) (22*R) := by
  intro n b u h
  cases h with
  | plain hu =>
    refine (extended_priced hr _ _ _ hu).trans (Nat.mul_le_mul_left _ ?_)
    omega
  | guarded hu hD _ =>
    refine hD.trans ((Nat.mul_le_mul_left 22 (extended_priced hr _ _ _ hu)).trans_eq ?_)
    ring

theorem plain_bill (h : Billed (Extended lib) c g l) :
    Billed (Extended (Under lib)) c g l := by
  induction h with
  | gates u => exact .gates u
  | call hu => exact .call (.seed (.plain hu))
  | seq _ _ ih ik => exact .seq ih ik

theorem guard_bill (h : Billed (Extended lib) c g l) :
    ∃ D : Circuit (N+1), ∃ k ≤ 22*g, Billed (Extended (Under lib)) D k l ∧
      ∀ x z, run D (branches x z) = branches (run c x) z := by
  induction h with
  | gates u =>
    obtain ⟨D,hD,he⟩ := zero_control u
    exact ⟨D,D.length,hD,.gates D,he⟩
  | @call b u hu =>
    obtain ⟨D,hD,he⟩ := zero_control u
    exact ⟨D,0,le_rfl,.call (.seed (.guarded hu hD he)),he⟩
  | seq _ _ ih ik =>
    obtain ⟨a,i,hi,ha,ea⟩ := ih
    obtain ⟨b,j,hj,hb,eb⟩ := ik
    refine ⟨a++b,i+j,by rw [Nat.mul_add]; exact Nat.add_le_add hi hj,.seq ha hb,?_⟩
    intro x z
    rw [run_append,ea,eb,run_append]

theorem Step.plain {X : Type} {weight : X → ℝ} {x : X → Space N} {y : X → Space m}
    (h : Step lib weight x y G δ l) : Step (Under lib) weight x y G δ l := by
  obtain ⟨K,hx,hy,u,k,hk,hb,he⟩ := h
  exact ⟨K,hx,hy,u,k,hk,plain_bill hb,he⟩

def Guarded (lib : Library) (hd : 1 ≤ d) (t : ℝ) (v : ℕ)
    (y : Words (Source M r d h w) → Space m) (G δ : ℝ) (l : List ℕ) : Prop :=
  ∃ K, ∃ hx : region M d ≤ K, ∃ hy : m ≤ K, ∃ u : Circuit (K+1), ∃ j : ℕ,
    let hp : flagged M d ≤ K+1 := by unfold flagged; unfold region at hx; omega
    (j:ℝ) ≤ G ∧ Billed (Extended lib) u j l ∧
    (∀ ψ, ‖run u (ReachPad hp (ideal hd t v ψ)) -
      ReachPad (hy.trans (Nat.le_add_right K 1)) (y ψ)‖ ≤ δ * ‖ψ‖) ∧
    (∀ z : Words (Upper M r d),
        run u (ReachPad hp (liftWords (fun i => branchBits hd i true) z)) =
          slot (flat K 1) (fun _ => true) (ReachPad hx (liftWords (rawBits hd) z)))

theorem guard_suffix (hd : 1 ≤ d) {y : Words (Source M r d h w) → Space m}
    (s : Step lib (fun ψ => ‖ψ‖) (packed hd t v) y G δ l) :
    Guarded (Under lib) hd t v y (1+22*G) δ l := by
  obtain ⟨K,hx,hy,u,i,hc,hb,he⟩ := s
  obtain ⟨a,ha,ea⟩ := positioned hd hx r
  obtain ⟨b,j,hj,hg,eb⟩ := guard_bill hb
  have hbill : Billed (Extended (Under lib)) (a++b) (a.length+j) l :=
    .seq (.gates a) hg
  refine ⟨K,hx,hy,a++b,a.length+j,?_,hbill,?_,?_⟩
  · rw [Nat.cast_add]
    exact add_le_add (by exact_mod_cast ha)
      (le_trans (b:=22*(i:ℝ)) (by exact_mod_cast hj)
        (mul_le_mul_of_nonneg_left hc (by norm_num)))
  · intro ψ
    have h₀ (z : Space K) : slot (flat K 1) (fun _ => false) z = branches z 0 :=
      by rw [branches,map_zero,add_zero]
    rw [run_append,ideal,ea,h₀,eb,empty_last,
      ← ReachPad_comp hy (Nat.le_add_right K 1),← map_sub,LinearIsometry.norm_map]
    exact he ψ
  · intro z
    have h₁ (x : Space K) : slot (flat K 1) (fun _ => true) x = branches 0 x :=
      by rw [branches,map_zero,zero_add]
    rw [run_append,ea,h₁,eb,map_zero]

theorem Guarded.step {hd : 1 ≤ d} {y : Words (Source M r d h w) → Space m}
    (s : Guarded lib hd t v y G δ l) :
    Step lib (fun ψ => ‖ψ‖) (ideal hd t v) y G δ l := by
  obtain ⟨K,hx,hy,u,j,hc,hb,he,_⟩ := s
  exact ⟨K+1,by change flagged M d ≤ K+1; unfold flagged; unfold region at hx; omega,
    hy.trans (Nat.le_add_right K 1),u,j,hc,hb,he⟩

end FourierSchur.RowRecursionLedger

end
end

-- Row Recursion Ledger Ports
section

/-! One charged invocation for each alphabet change and one invocation of
the child, even on a superposition of lower paths, masks and lengths. The
narrow Fourier cost belongs to the gates of the ordinary rectangular
decoder. Only tensor library calls are recorded in the dimension list. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionLedger
open Model NandCompiler RectShift AppendInsert QueryPhysical
open RowHalvingScale (TracedMove Shift Extend)
open RowCut (Words)
open CutWidthProjection (Inputs)
open AppendPort (resize column)
open GateBounds (narrow)
open RowRecursion (start start_norm lowerClock)
open RowRecursionBoundary (packed decoded price path)
open RowRecursionChild (cap fits)
variable {M r d c h w v Δ : ℕ} {A B C L G g t δ ε : ℝ}
  {lib : Library} {l lE : List ℕ}

def Encoder (lib : Library) (M c v : ℕ) (hc : 1 ≤ c) (g δ : ℝ) (l : List ℕ) : Prop :=
  TracedMove lib (fun q : RectEncoder.Label (cap M c v) c v => ket (RectEncoder.input q))
    (RectEncoder.output hc) g δ l

theorem encoder_of_local {hc : 1 ≤ c} (lib : Library) (h : RowRecursionChild.Encoder M c v hc g δ) :
    Encoder lib M c v hc g δ [] := TracedMove.local_gates lib h

theorem shift (hu : 1 ≤ r+d) (hd : 2 ≤ d) (hs : r+d ≤ 2*M) (h : ℕ)
    (hδ : 0 ≤ δ) (hc : Shift lib M (r+d) w hu t G δ l) :
    Step lib (fun ψ : Words (Source M r d h w) => ‖ψ‖) (start hu 1) (start hu t) G δ l := by
  unfold Shift at hc
  rw [← AppendPort.column_one] at hc
  have q := (hc.reindex (restrict r d h)).left hδ (fun x => BitCircuit.code (lowerClock (key (r+d) x)))
  exact Step.of_move (q.superpose (J:=fun _ : Words (Source M r d h w) => Source M r d h w)
    (fun _ x => x) (fun ψ x => ψ x)) (start_norm hd hs (by norm_num))

theorem projected (hd : 1 ≤ d) (hδ : 0 ≤ δ)
    (hc : TracedMove lib (column hd t) (fun q : Inputs M d v => ket (path q)) g δ l) :
    TracedMove lib (packed (M:=M) (r:=r) (h:=h) (w:=w) hd t v)
      (decoded t v) g δ l := by
  have z := (hc.reindex (RowRecursionBoundary.res (r:=r))).left hδ RowRecursionBoundary.tag
  simp only [front_ket] at z
  have y := z.superpose (J:=fun _ : Words (Source M r d h w) => RowRecursionBoundary.Live M r d v)
    (fun _ i => i) (fun ψ i => preGood M w r d h v t ψ i.val)
  rw [show packed (M:=M) (r:=r) (h:=h) (w:=w) hd t v = _ from
    funext (RowRecursionBoundary.unpack hd t v)]
  exact y

theorem projected_wide (A B : ℝ) (hA : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {lib : Library} {l : List ℕ} {M d v w : ℕ} {L g t G δ : ℝ}, ∀ hd : 1 ≤ d, 1 ≤ v → v ≤ w →
    1 ≤ L → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) → 0 ≤ δ →
    Shift lib M d v hd t G δ l →
    (narrow Main.data (d*v) w).has g (Real.exp (-(A*L))/80) →
    ∀ {r h W : ℕ},
      TracedMove lib (packed (M:=M) (r:=r) (h:=h) (w:=W) hd t v) (decoded t v)
        (G + (price M (d*v) d + (3*g+C*(d*v:ℕ)*L^c)))
        (δ + Real.exp (-(A*L))) l.reverse := by
  obtain ⟨C,c,h⟩ := RowRecursionBoundary.decode_one A B hA
  refine ⟨C,c,?_⟩
  intro lib l M d v w L g t G δ hd hv hvw hL hN hδ hc hf r h' W
  have h0 := h (M:=M) hd hv hvw hL hN hf
  rw [AppendPort.column_one (M:=M) (v:=v) hd] at h0
  unfold Shift at hc
  have hm := hc.symm.trans (TracedMove.local_gates lib h0)
  rw [List.append_nil] at hm
  exact projected hd (add_nonneg hδ (Real.exp_pos _).le) hm

theorem insert_child (hc : 1 ≤ c) (he : Encoder lib M c v hc g δ lE)
    (ht : Shift lib M c v hc t G ε l) :
    TracedMove lib (fun q : Inputs M c v => ket (RectEncoder.input (resize q (fits q))))
      (column hc t) (g + price M (cap M c v) c + G) (δ+ε) (lE++l) := by
  unfold Encoder at he
  unfold Shift at ht
  have a := he.reindex (fun q : Inputs M c v => resize q (fits q))
  have b := TracedMove.local_gates lib (RowRecursionChild.restore M v hc)
  simpa only [add_zero,List.append_nil] using (a.trans b).trans ht

theorem child (hc : 1 ≤ d+h) (hδ : 0 ≤ δ+ε)
    (he : Encoder lib M (d+h) v hc g δ lE)
    (ht : Shift lib M (d+h) v hc t G ε l) :
    TracedMove lib (RowRecursionChild.start (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) t v)
      (RowRecursionChild.finish hc t v)
      (g + price M (cap M (d+h) v) (d+h) + G) (δ+ε) (lE++l) := by
  rw [show RowRecursionChild.finish (M:=M) (r:=r) (w:=w) hc t v = _ from
    funext (RowRecursionChild.finish_eq hc t v)]
  have a := (insert_child hc he ht).reindex (RowRecursionChild.res (r:=r))
  have b := a.left hδ (fun i => BitCircuit.code (RowRecursionChild.tag i.val))
  simp only [front_ket] at b
  exact b.superpose (J:=fun _ : Words (Source M r d h w) => RowRecursionChild.Live M r (d+h) v)
    (fun _ i => i) (fun ψ i => postGood M w r d h v t ψ i.val)

open RowRecursionTail (state target output state_norm unsplit)
open RowRecursionChild (finish_le finish_error)
open CutWidth (cutoff)

theorem child_step (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (w : ℕ) :
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    0 ≤ δ+ε → Encoder lib M (2*Δ+h) v (by omega) g δ lE →
    Shift lib M (2*Δ+h) v (by omega) t G ε l →
    Step lib (fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖)
      (RowRecursionChild.start t v) (state (by omega) t)
      (g + price M (cap M (2*Δ+h) v) (2*Δ+h) + G) (δ+ε+Real.exp (-A*L)) (lE++l) := by
  intro t v hδ he ht
  have a := child (r:=r) (d:=2*Δ) (h:=h) (w:=w) (by omega) hδ he ht
  have b := Step.weighted (weight:=fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖) a hδ
    (finish_le (by omega) (by omega) hs (parameter_gt hL hΔ) v)
  have e := b.trans (Step.local_gates lib (RowRecursion.Step.of_norm (finish_error hL hC hA hΔ hu hs)))
  rw [add_zero,List.append_nil] at e
  exact e

theorem tail_step (hc : 2 ≤ d+h) (hs : r+(d+h) ≤ 2*M) (ht : 0 < t)
    (chg : Shift lib M (r+(d+h)) w (by omega) t G δ l) :
    Step lib (fun ψ : Words (Source M r d h w) => ‖ψ‖) (state (by omega) t)
      (target (by omega)) (↑(2*AppendRoute.fee M : ℕ)+G) δ l.reverse := by
  unfold Shift at chg
  have u : TracedMove lib (output (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) (by omega) t)
      (target (by omega)) G δ l.reverse :=
    chg.symm.superpose (J:=fun _ : Words (Source M r d h w) => Source M r d h w)
      (fun _ x => x) (fun ψ x => ψ x)
  have p := (TracedMove.local_gates lib (exact_move (unsplit hc hs ht w))).trans u
  rw [zero_add,List.nil_append] at p
  exact Step.of_move p (state_norm hc hs ht)

end FourierSchur.RowRecursionLedger

end
end

-- Interaction Layer Panel Build
section

/-! One clock lookup supplies the enable flag for the entire cut.
Each site then uses only the thresholds on its own ancestral path. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerPanel
open PrefixCoordinates (Sites)
open InteractionLayerShare (Positive ordering)
open InteractionLayerRoute (panel Instruction)
open InteractionLayerLedger.Comb (tree)
open InteractionLayerLink (Strips Pick Panels full)
open InteractionLayerNext.BandTree (Complete)
open QueryCutLevelRows (Cuts)
open QueryKey (interval)
open BitCircuit (width)
variable {M d n i : ℕ} {k l : Positive M} {a : Sites M} {rs : Strips M d}

theorem visible (h : Complete (tree k.val.val) (Nat.clog 2 d) i (rs k))
    (hc : Cuts (rs k)) (hw : ∃ j : Fin d, 2 ≤ (interval (i%Nat.clog 2 d) j).card)
    (v : Instruction (2*M)) :
    read k.val (rs k) a ≠ idle M ∧ read k.val (rs k) a = v ↔
    View k.val a (tree k.val.val) (i/Nat.clog 2 d) v := by
  rw [read_iff h hc hw]
  simp only [View,Live,and_assoc]

def enabled (rs : Strips M d) (k : Positive M) := decide (rs k ≠ [])

theorem same (h : ∀ k, Pick n i (rs k)) (hc : ∀ k, Cuts (rs k))
    (hf : enabled rs k = enabled rs l)
    (ht : ∀ t ∈ breaks n a, t < k.val.val ↔ t < l.val.val) :
    read k.val (rs k) a = read l.val (rs l) a := by
  have he : rs k ≠ [] ↔ rs l ≠ [] := by
    simpa only [enabled,decide_eq_true_eq] using
      (show enabled rs k = true ↔ enabled rs l = true by rw [hf])
  by_cases hk : rs k = []
  · have hl := not_ne_iff.mp (mt he.mpr (not_not.mpr hk))
    rw [hk,hl,unobserved k.val [] a (by simp [InteractionLayerLink.liftList]),
      unobserved l.val [] a (by simp [InteractionLayerLink.liftList])]
  · obtain ⟨hn,_,h₁⟩ := (h k).resolve_left hk
    obtain ⟨hm,_,h₂⟩ := (h l).resolve_left (he.mp hk)
    by_cases hw : ∃ j : Fin d, 2 ≤ (interval (i%Nat.clog 2 d) j).card
    · have ha (v : Instruction (2*M)) :=
        ((visible (a:=a) h₁ (hc k) hw v).trans (match_of_tests k l hn hm ht _ _)).trans
          (visible h₂ (hc l) hw v).symm
      by_cases h₃ : read k.val (rs k) a = idle M
      · by_cases h₄ : read l.val (rs l) a = idle M
        · exact h₃.trans h₄.symm
        · exact (((ha _).mpr ⟨h₄,rfl⟩).1 h₃).elim
      · exact ((ha _).mp ⟨h₃,rfl⟩).2.symm
    · exact (read_small h₁ (hc k) hw a).trans (read_small h₂ (hc l) hw a).symm

def price (M n : ℕ) := flagCost M (n+1) (width (Instruction (2*M)))

theorem panels (hM : 0 < M) (h : ∀ k, Pick n i (rs k)) (hc : ∀ k, Cuts (rs k)) :
    Panels rs (price M n) := by
  refine lookup_flag (n:=n+1) hM (fun j => breaks n (ordering M j))
    (fun k => panel (ordering M) Prod.fst (full rs k)) (enabled rs) ?_ ?_
  · intro j
    simp [breaks]
  · intro j k l hf ht
    simpa only [read,full,Equiv.symm_apply_apply] using same h hc hf ht

end FourierSchur.InteractionLayerPanel

end
end
