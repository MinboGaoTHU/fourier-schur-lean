import FourierSchur.RowOperations.RowRecursionPrintJoin
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.Gaussian.Sign
import FourierSchur.Recursion.RecursionNodeGlobalCircuit
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.Recursion.RecursionNodeTreeCost
import FourierSchur.Arithmetic.ConditionalProbabilities
import FourierSchur.RowOperations.RowExtensionStop
import FourierSchur.PulseGeneration.Flag
import FourierSchur.Uniformity.Program

-- Row Encoding Order
section

/-! Algorithm 5.1 returns the inverse. Its adjoint is the forward
Fourier transform in Main.data. This change of direction reverses the
whole log including the last permutation. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowEncoding
open QueryPhysical Model RecursionNodeTrans
open RowRecursionLedger (Encoder Fourier)
open RowRecursionChild (cap)
open RowHalvingScale (Trace)
open GateBounds (narrow load)
open RecursionNode (signCost signCost_nonneg)
variable {m d v : ℕ} {g G δ ε : ℝ} {lib : Library} {l p : List ℕ}

theorem root (hm : 2 ≤ m) (hv : 1 ≤ v)
    (enc : Encoder lib m m v (by omega) g δ l)
    (perm : V lib (cap m m v) m v hm G ε p) :
    Fourier lib m v (g+G) (δ+ε) (l++p.reverse).reverse := by
  have hc : cap m m v = m := min_eq_left (Nat.le_mul_of_pos_right _ hv)
  unfold Encoder at enc
  rw [hc] at enc perm
  have inv := (child hm enc).trans (Trace.symm perm)
  obtain ⟨N,hx,_,c,k,hk,hb,he⟩ := inv.symm
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hx
  refine ⟨a,c,k,hk,hb,?_⟩
  rintro _ _ ⟨x,hx,rfl,rfl⟩ hn
  change ‖load (FourierCode.code m).input x‖ = 1 at hn
  rw [Coherent.load_norm] at hn
  have hs : InitPromise.support m v (⟨x,hn⟩ : InitLayout.Input m) := by
    intro q hq
    exact hx q (not_le.mpr (hq.resolve_left (not_lt.mpr (all_height q))))
  have u := he ⟨⟨x,hn⟩,hs⟩
  simp only [ReachPad_add] at u
  exact u

theorem upgrade (h : Fourier lib m v g δ l) (hg : g ≤ G) (he : δ ≤ ε) :
    Fourier lib m v G ε l := by
  obtain ⟨a,c,k,hk,hc,ha⟩ := h
  exact ⟨a,c,k,hk.trans hg,hc,fun x y h n => (ha x y h n).trans he⟩

/-- The two directional statements and their ordinary/device costs
use the same work width, gate list and clean ancillary state. -/
theorem both (h : Fourier lib m v g δ l) :
    let T := narrow Main.data m v
    ∃ a : ℕ, ∃ c : Circuit (T.wires+a), ∃ k : ℕ, (k:ℝ) ≤ g ∧
      Billed (Extended lib) c k l ∧ Billed (Extended lib) (dagger c) k l.reverse ∧
      (∀ R, Priced lib R → c.length ≤ k+squares l*R ∧
        (dagger c).length ≤ k+squares l.reverse*R) ∧
      ∀ x y, T.valid x y → ‖x‖ = 1 →
        ‖run c (clean T.wires a x) - clean T.wires a y‖ ≤ δ ∧
        ‖run (dagger c) (clean T.wires a y) - clean T.wires a x‖ ≤ δ := by
  intro T
  obtain ⟨a,c,k,hk,hc,ha⟩ := h
  refine ⟨a,c,k,hk,hc,hc.dagger,fun R hr =>
    ⟨priced (extended_priced hr) hc,priced (extended_priced hr) hc.dagger⟩,?_⟩
  intro x y h n
  refine ⟨ha x y h n,?_⟩
  rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact ha x y h n

end FourierSchur.RowEncoding

/-! The order of tensor calls in Algorithm 5.1. A row site has a hole:
its second group of queries follows the supplied lower encoder. The
flattened site list counts exactly the same occurrences. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace FourierSchur.RowEncoding
open RecursionNode (Site convertPair sites program)
open Encoding (up)
open QueryPhysical (squares)
open RowHalvingScale (Bounded)

abbrev Ports := Site → List ℕ × List ℕ

def traffic (P : Ports) : Site → List ℕ
  | .small | .leaf _ _ => []
  | .perm r v inv =>
    let l := (P (.perm r v inv)).1
    if inv then l.reverse else l
  | .extend u s v => (P (.extend u s v)).1 ++ (P (.extend u s v)).2

def insert (p : List ℕ × List ℕ) (a : List ℕ) := p.1 ++ a ++ p.2

def flips (P : Ports) (s v : ℕ) := (convertPair s v).flatMap (traffic P)

def history (P : Ports) (L m : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | d+1, s, v =>
    if s ≤ (L^5)^2 then []
    else
      let u := up s 2
      let p := s-u+2*up u (L^5)
      let w := min v (up (2*min m (s*v)) u)
      history P L m d (max u v) (min u v) ++ flips P u v ++
        insert (P (.extend u s v)) (history P L m d (max p w) (min p w) ++ flips P p w)

def inverseLog (P : Ports) (L m W : ℕ) :=
  if m ≤ (L^5)^4 then [] else
    history P L m (12*L) m W ++ (P (.perm m W true)).1.reverse

theorem reorder {a b c d : List ℕ} (ha : a.Perm b) (hc : c.Perm d)
    (p : List ℕ × List ℕ) :
    (a ++ insert p c).Perm (b ++ (p.1++p.2) ++ d) := by
  rw [List.append_assoc, List.append_assoc p.1]
  unfold insert
  rw [List.append_assoc p.1]
  exact ha.append (((hc.append_right p.2).trans List.perm_append_comm).append_left p.1)

theorem account (P : Ports) (L m d s v : ℕ) :
    (history P L m d s v).Perm ((sites L m d s v).flatMap (traffic P)) := by
  induction d generalizing s v with
  | zero => simp [history,sites]
  | succ d ih =>
    rw [history,sites]
    split
    · simp [traffic]
    · let u := up s 2
      let p := s-u+2*up u (L^5)
      let w := min v (up (2*min m (s*v)) u)
      simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact reorder ((ih (max u v) (min u v)).append_right (flips P u v))
        ((ih (max p w) (min p w)).append_right (flips P p w)) (P (.extend u s v))

theorem account_root (P : Ports) (L m W : ℕ) :
    (inverseLog P L m W).Perm ((program L m W).flatMap (traffic P)) := by
  rw [inverseLog,program]
  split
  · simp [traffic]
  · simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact (account P L m (12*L) m W).append_right _

theorem squares_eq (P : Ports) (L m W : ℕ) :
    squares (inverseLog P L m W) =
      ((program L m W).map (fun q => squares (traffic P q))).sum := by
  rw [squares,((account_root P L m W).map (fun x => x^2)).sum_eq]
  induction program L m W with
  | nil => simp
  | cons q l ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
    rfl

theorem costs (P : Ports) (L m W : ℕ) (S : Site → ℕ) (H : ℝ)
    (hs : ∀ q ∈ program L m W, Bounded (S q) H (traffic P q)) :
    Bounded (((program L m W).map S).sum) H (inverseLog P L m W) := by
  constructor
  · rw [squares_eq]
    generalize program L m W = xs at hs ⊢
    induction xs with
    | nil => simp
    | cons q xs ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (hs q List.mem_cons_self).1 (ih fun r hr => hs r (List.mem_cons_of_mem _ hr))
  · intro x hx
    obtain ⟨q,hq,hy⟩ := List.mem_flatMap.mp ((account_root P L m W).mem_iff.mp hx)
    exact (hs q hq).2 x hy

end FourierSchur.RowEncoding

end
end

-- Row Encoding Compile
section

/-! The lower encoder is inside the extension. The cut strips are
decoded by the billed narrow Fourier transform, before that encoder.
Only the normalized comparison vector requires a promise, since the
suffix is an isometry on the whole register. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.RowEncoding
open QueryPhysical RowRecursionLedger
open RowRecursionPrice (Input rows width Change tolerance linearCost dimensions boundary delta)
open RecursionNodeRows (localCost charge)

def around (L M u s w : ℕ) (T : Change → List ℕ) (lF : List ℕ) : List ℕ × List ℕ :=
  let v := width M u w
  let d := 2*delta L u
  (T ⟨M,u,w,false⟩ ++ (T ⟨M,d,v,true⟩).reverse ++ (triple lF).reverse,
   T ⟨M,rows L u s,v,false⟩ ++ (T ⟨M,s,w,true⟩).reverse)

theorem plug (L M u s w : ℕ) (T : Change → List ℕ) (lE lF : List ℕ) :
    insert (around L M u s w T lF) lE = fullScript L M u s w T lE lF := by
  simp only [insert,around,fullScript,chain,List.append_assoc]

theorem node {A B C : ℝ} {c : ℕ} (t : RowExtension.Both A B C c)
    {lib : Library} {L m M u s w : ℕ} {U E g δ η : ℝ} {G : Change → ℝ}
    {T : Change → List ℕ} {lU lE lF : List ℕ} (hm : M = min m (s*w)) (hi : Input L M u s w)
    (hb : ((s*w:ℕ):ℝ) ≤ Real.exp (B*L)) (hl : 7 ≤ (L:ℝ))
    (hL : 840+5*B+(A+1) ≤ (L:ℝ)) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (top : ∀ hx : 1 ≤ u, Encoder lib m u w hx U δ lU)
    (gates : BilledSupply lib L M u s w G (tolerance A L) T)
    (next : ∀ hp : 1 ≤ rows L u s, Encoder lib m (rows L u s) (width M u w) hp E η lE)
    (hf : Fourier lib (boundary L M u w) w g (tolerance A L/80) lF) :
    ∀ hs : 1 ≤ s, Encoder lib m s w hs
      (U + localCost L M u s w G g C c + E) (δ + Real.exp (-A*L) + η)
      (lU ++ insert (around L M u s w T lF) lE) := by
  have k := (t hi hb hl hL gates hη
    (fun hp => (rebase hm (RowRecursionPrice.child_ok hi).2.2.2.2.2).mpr (next hp)) hf).1
  obtain ⟨e₁,_,e₃,hu,hs⟩ := dimensions hi
  obtain ⟨h₁,h₂,_⟩ := RowRecursionPrice.scale hi
  have h₃ := hi.site
  have h₄ := hi.upper
  have b : ∀ hx : 1 ≤ RowRecursionPrice.retained L u + 2*delta L u,
      Encoder lib M (RowRecursionPrice.retained L u + 2*delta L u) w hx U δ lU := by
    rw [e₁]
    exact fun hx => (rebase hm (Nat.mul_le_mul_right _ hi.extend.le)).mpr (top hx)
  have y := extend (by omega) (by omega) (m:=m) (by rw [e₃]; exact hm) hδ (b hu) k
  rw [e₁,e₃] at y
  intro hs'
  rw [plug]
  refine weaken (y hs') ?_ (by apply le_of_eq; ring)
  unfold localCost charge linearCost RowRecursion.linearPrice RowRecursion.suffixPrice
  apply le_of_eq
  ring

end FourierSchur.RowEncoding

/-! Assemble the actual rooted circuit, with closed leaves, each row
child inserted inside its parent, and the last permutation reversed. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.RowEncoding
open QueryPhysical RowRecursionLedger
open RecursionNode (Site convertPair sites program signCost signCost_nonneg)
open RowRecursionPrice (rows width)
open RowRecursionChild (cap)
variable {L m W d s v a : ℕ} {g : Site → ℝ} {δ : ℝ} {lib : Library} {P : Ports}

def Job (lib : Library) (P : Ports) (L m W : ℕ) (δ : ℝ) : Site → ℝ → Prop
  | .small, b => Fourier lib m W b δ []
  | .leaf s v, b => ∀ hs : 1 ≤ s, Encoder lib m s v hs b δ []
  | .perm r v inv, b =>
    ∃ hr : 2 ≤ r, ∃ c : ℝ, V lib (cap m r v) r v hr c δ (P (.perm r v inv)).1 ∧
      c + (if inv then signCost (cap m r v) else 0) ≤ b
  | .extend u s v, b =>
    let M := cap m s v
    ∀ {U E x y : ℝ} {lU lE : List ℕ}, 0 ≤ x → 0 ≤ y →
    (∀ hu : 1 ≤ u, Encoder lib m u v hu U x lU) →
    (∀ hp : 1 ≤ rows L u s, Encoder lib m (rows L u s) (width M u v) hp E y lE) →
    ∀ hs : 1 ≤ s, Encoder lib m s v hs (U+b+E) (x+δ+y) (lU ++ insert (P (.extend u s v)) lE)

theorem orient {B E : ℝ} {l : List ℕ} (hs : 1 ≤ s)
    (enc : Encoder lib m (max s v) (min s v) (by omega) B E l)
    (h : ∀ q ∈ convertPair s v, Job lib P L m W δ q (g q)) :
    Encoder lib m s v hs (B + ((convertPair s v).map g).sum)
      (E + (convertPair s v).length*δ) (l ++ flips P s v) := by
  have hall : ∀ hx : 1 ≤ max s v, Encoder lib m (max s v) (min s v) hx B E l := fun _ => enc
  by_cases hf : s < v
  · unfold flips
    rw [convertPair,if_pos hf] at h ⊢
    obtain ⟨hv,a,ha,ha'⟩ := h (.perm v s true) (by simp)
    obtain ⟨hd,b,hb,hb'⟩ := h (.perm s v false) (by simp)
    rw [max_eq_right hf.le,min_eq_left hf.le] at hall
    have en := hall (by omega)
    have hc : cap m v s = cap m s v := by unfold cap; rw [mul_comm v s]
    simp [hc] at ha' hb'
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,List.length_cons,
      List.length_nil,Nat.cast_add,Nat.cast_one,Nat.cast_zero,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,traffic,if_true,Bool.false_eq_true,if_false,← List.append_assoc]
    refine weaken (turn hd hv en ha hb) ?_ ?_
    · change B+a+b+signCost (cap m s v) ≤ _
      linarith only [ha',hb']
    · exact le_of_eq (by ring)
  · rw [max_eq_left (le_of_not_gt hf),min_eq_right (le_of_not_gt hf)] at hall
    simpa [flips,convertPair,hf] using hall hs

theorem encode (hl : 2 ≤ L) (hd : 0 ≤ δ) (plan : Encoding.Plan (L^5) m W d s v a)
    (h : ∀ q ∈ sites L m d s v, Job lib P L m W δ q (g q)) :
    ∀ hs : 1 ≤ s, Encoder lib m s v hs ((sites L m d s v).map g).sum
      ((sites L m d s v).length*δ) (history P L m d s v) := by
  induction plan with
  | @leaf d s v hv ho hm hw hs =>
    rw [sites,if_pos hs] at h ⊢
    rw [history,if_pos hs]
    intro hpos
    simpa using (show ∀ hx : 1 ≤ s, Encoder lib m s v hx (g (.leaf s v)) δ [] from
      h (.leaf s v) List.mem_cons_self) hpos
  | @node d s v u p w a b hv ho hm hw hs hu hp hw' hc upper lower iha ihb =>
    rw [sites,if_neg (not_le.mpr hs)] at h ⊢
    rw [history,if_neg (not_le.mpr hs)]
    dsimp only at h ⊢
    rw [← hu,← hp,← hw'] at h ⊢
    simp only [List.forall_mem_append,List.mem_singleton,forall_eq] at h
    obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄,h₅⟩ := h
    have hU := hc.upper_pos
    have hP := hc.lower_pos
    have i := orient hc.upper_pos (iha h₁ (by omega)) h₂
    have j := orient hc.lower_pos (ihb h₄ (by omega)) h₅
    have hi : RowRecursionPrice.Input L (min m (s*v)) u s v :=
      ⟨hl,hc.transposeUpper.1,hc.rowCut.2.2.1,hc.rowCut.2.2.2.1,
        hc.transposeUpper.2,hc.rowCut.2.2.2.2,min_le_right _ _⟩
    have ep : RowRecursionPrice.rows L u s = p :=
      (RowRecursionPrice.cut_ok hi).2.2.2.2.2.1.trans hp.symm
    have ew : RowRecursionPrice.width (min m (s*v)) u v = w := hw'.symm
    simp only [Job,cap,ep,ew] at h₃
    intro hs'
    have k := h₃ (by positivity) (by positivity) (fun _ => i) (fun _ => j) hs'
    refine weaken k ?_ ?_
    · simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,
        List.map_nil,List.sum_nil,add_zero]
      exact le_rfl
    · simp only [List.length_append,List.length_cons,List.length_nil,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one]
      apply le_of_eq
      ring

theorem execute (hL : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (hd : 0 ≤ δ) (h : ∀ q ∈ program L m W, Job lib P L m W δ q (g q)) :
    Fourier lib m W ((program L m W).map g).sum
      ((program L m W).length*δ) (inverseLog P L m W).reverse := by
  unfold program at h ⊢
  unfold inverseLog
  by_cases hc : m ≤ (L^5)^4
  · rw [if_pos hc] at h ⊢
    rw [if_pos hc]
    simpa using (show Fourier lib m W (g .small) δ [] from h .small List.mem_cons_self)
  · rw [if_neg hc] at h ⊢
    rw [if_neg hc]
    have hb : 16 ≤ L^5 := (by decide : 16 ≤ 4^5).trans (Nat.pow_le_pow_left hL _)
    obtain ⟨a,plan⟩ := Encoding.plan_exists hb hw hw' le_rfl le_rfl
      (Encoding.logarithmic_depth (by omega) hw' hm)
    simp only [List.forall_mem_append,List.mem_singleton,forall_eq] at h
    have enc := encode (g:=g) (by omega) hd plan h.1 (hw.trans hw')
    obtain ⟨hr,b,hb,hg⟩ := h.2
    have hh : b ≤ g (.perm m W true) :=
      le_trans (le_add_of_nonneg_right (signCost_nonneg _)) hg
    refine upgrade (root hr hw enc hb) ?_ ?_
    · simpa using add_le_add (le_refl ((sites L m (12*L) m W).map g).sum) hh
    · simp [add_mul]

end FourierSchur.RowEncoding

/-! Resource constants are fixed across all sites. The two terminal
branches have no tensor calls. All other branches keep the history of
the supplied compiled changes and their billed Fourier children. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.RowEncoding
open QueryPhysical RowRecursionLedger
open RecursionNode (Site Prices program schedule uniform_small uniform_terminal)
open RowRecursionPrice (tolerance boundary Change)
open RecursionNodeRows (localCost)

def physical (lib : Library) (P : Ports) (L m W : ℕ) (A : ℝ) (k : Prices) : Site → ℝ → Prop
  | .small, g => m*(20*(L:ℝ))^k.smallPower ≤ g
  | .leaf s v, g => k.leaf * (min m (s*v) : ℕ) * (L:ℝ)^k.leafPower ≤ g
  | .extend u s v, g =>
    let M := min m (s*v)
    ∃ (G : Change → ℝ) (f : ℝ) (T : Change → List ℕ) (l : List ℕ),
      BilledSupply lib L M u s v G (tolerance A L) T ∧
      Fourier lib (boundary L M u v) v f (tolerance A L / 80) l ∧
      P (.extend u s v) = around L M u s v T l ∧
      localCost L M u s v G f k.row k.rowPower ≤ g
  | .perm r v inv, g => Job lib P L m W (Real.exp (-A*L)) (.perm r v inv) g

theorem realize_uniform : ∃ k : Prices, ∀ A : ℝ, 1 ≤ A →
    ∀ {lib : Library} {P : Ports} {L m W : ℕ}, 100 ≤ L → 855+(A+1) ≤ (L:ℝ) → (m:ℝ) ≤ Real.exp L →
    1 ≤ W → W ≤ m → m ≤ 4^L →
    ∀ q ∈ program L m W, ∀ g, physical lib P L m W A k q g →
      Job lib P L m W (Real.exp (-A*L)) q g := by
  obtain ⟨C,c,t⟩ := RowExtension.physical_uniform 3 (by norm_num)
  obtain ⟨K,b,hb⟩ := uniform_terminal
  obtain ⟨p,hp⟩ := uniform_small
  refine ⟨⟨K,b,C,c,p⟩,?_⟩
  intro A ha lib P L m W hl hL hm hw hm' hm'' q hq g h
  have h₄ : 4 ≤ L := by omega
  have h₇ : 7 ≤ (L:ℝ) := by exact_mod_cast (by omega : 7 ≤ L)
  have valid := (schedule h₄ hw hm' hm'').1 q hq
  cases q with
  | small =>
    have e := hp ha h₄ (by linarith) hw hm' hm'' hq
    apply Fourier.local_gates
    refine GateBounds.mono e h ?_
    rw [neg_mul]
    linarith [Real.exp_pos (-(A*L))]
  | leaf s v =>
    obtain ⟨hv,_,ho,hs,harea⟩ := valid
    intro hd
    have b' := hb ha (min m (s*v)) s v L (min_eq_right harea) hd hv ho
      (by linarith) (by linarith) (by exact_mod_cast hs)
    rw [neg_mul]
    apply encoder_of_local
    exact RectEncoder.weaken b' h le_rfl
  | perm => exact h
  | extend u s v =>
    obtain ⟨hv,_,hi⟩ := valid
    obtain ⟨G,f,T,l,hg,hf,hP,price⟩ := h
    have hs : s ≤ 2*m :=
      hi.upper.trans (Nat.mul_le_mul_left 2 (hi.site.trans (min_le_left _ _)))
    have he : ((s*v:ℕ):ℝ) ≤ Real.exp (3*L) := by
      rw [Nat.cast_mul,show 3*(L:ℝ) = L+L+L by ring,Real.exp_add, Real.exp_add]
      have h2 : (2:ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp (L:ℝ)]
      have ht : (s:ℝ) ≤ 2*m := by exact_mod_cast hs
      exact mul_le_mul (ht.trans (mul_le_mul h2 hm (by positivity) (by positivity)))
        ((Nat.cast_le.mpr (hv.trans hm')).trans hm) (by positivity) (by positivity)
    intro U E x y lU lE hx hy i j hpos
    have n := node (m:=m) (t ha) rfl hi he h₇ (by linarith) hx hy i hg j hf hpos
    rw [hP]
    exact weaken n (add_le_add (add_le_add le_rfl price) le_rfl) le_rfl

end FourierSchur.RowEncoding

end
end
end
end

-- Row Encoding Driver
section

/-! A binary Turing machine for the chronological control flow.
The extra all-zero cut tag starts the split. A real positive cut
launches the first half of the extension and the matching true marker
executes its tail, after the lower child. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 4700
noncomputable section
namespace FourierSchur.RowEncoding.Driver
open RecursionNode RecursionNodePrint A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)
open Polynomial (X eval_add eval_mul eval_X eval_one eval_ofNat eval_pow)
variable {L m W d s v a : ℕ}

def beginSplit (s v : ℕ) := done (.extend 0 s v)
def resume (u s v : ℕ) : Mark := (.extend u s v,true)

def frame (u s v p w : ℕ) :=
  [beginSplit s v] ++ fork u s v p w ++ [resume u s v]

def step (L m : ℕ) (r : Mark) : List Mark :=
  if r.2 then
    if (fields r.1).1 = 1 then
      let x := (fields r.1).2.1
      let y := (fields r.1).2.2.1
      if x ≤ (L^5)^2 then [done (.leaf x y)]
      else
        let u := Encoding.up x 2
        let p := x-u+2*Encoding.up u (L^5)
        let w := min y (Encoding.up (2*min m (x*y)) u)
        frame u x y p w
    else [r]
  else [r]

def trace (L m : ℕ) : ℕ → ℕ → ℕ → List Mark
  | 0, _, _ => []
  | d+1, s, v =>
    if s ≤ (L^5)^2 then [done (.leaf s v)]
    else
      let u := Encoding.up s 2
      let p := s-u+2*Encoding.up u (L^5)
      let w := min v (Encoding.up (2*min m (s*v)) u)
      [beginSplit s v] ++ (trace L m d (max u v) (min u v) ++ pair u v ++ [done (.extend u s v)] ++
        (trace L m d (max p w) (min p w) ++ pair p w)) ++ [resume u s v]

def stream (L m W : ℕ) :=
  if usable L m W then
    if m ≤ (L^5)^4 then [done .small]
    else trace L m (12*L) m W ++ [done (.perm m W true)]
  else []

theorem stable (L m k : ℕ) (q : Site) :
    sweep (step L m) k [done q] = [done q] := freeze (by rfl) _

theorem fixed (L m k u s v : ℕ) :
    sweep (step L m) k [resume u s v] = [resume u s v] := freeze (by rfl) _

theorem signs (L m k s v : ℕ) :
    sweep (step L m) k (pair s v) = pair s v := by
  unfold pair convertPair
  split
  · change sweep _ k ([done (.perm v s true)] ++ [done (.perm s v false)]) = _
    rw [spread,stable,stable]
    rfl
  · exact empty _ k

theorem walk (pl : Encoding.Plan (L^5) m W d s v a) :
    sweep (step L m) d [pending s v] = trace L m d s v ∧
    ∀ k ≤ d, mass (sweep (step L m) k [pending s v]) ≤ (sites L m d s v).length * (3*slot m) := by
  induction pl with
  | @leaf d s v hv ho hm hw hs =>
    have h : step L m (pending s v) = [done (.leaf s v)] := by
      simp [step,pending,fields,hs]
    rw [sites,if_pos hs,trace,if_pos hs,RecursionNodePrint.first,h,stable]
    refine ⟨rfl,?_⟩
    rintro (_|k) _
    · rw [List.length_singleton,one_mul]
      exact (leaf_charge hm (ho.trans hm) true).trans (by omega)
    · rw [RecursionNodePrint.first,h,stable,List.length_singleton,one_mul]
      exact (leaf_charge hm (ho.trans hm) false).trans (by omega)
  | @node d s v u p w a b hv ho hm hw hs hu hp hw' hc upper lower iha ihb =>
    have h : step L m (pending s v) = frame u s v p w := by
      change (if s ≤ (L^5)^2 then [done (.leaf s v)]
        else frame (Encoding.up s 2) s v
          (s-Encoding.up s 2+2*Encoding.up (Encoding.up s 2) (L^5))
          (min v (Encoding.up (2*min m (s*v)) (Encoding.up s 2)))) = _
      rw [if_neg (not_le.mpr hs),← hu,← hp,← hw']
    rw [sites,if_neg (not_le.mpr hs),trace,if_neg (not_le.mpr hs)]
    dsimp only
    rw [← hu,← hp,← hw']
    constructor
    · simp only [RecursionNodePrint.first,h,frame,fork,beginSplit,spread,signs,stable,fixed,iha.1,ihb.1]
    · have hi : u ≤ m := by have := hc.upper; omega
      have hj : p ≤ m := by have := hc.lower; omega
      have hv' := ho.trans hm
      have hk := hc.width.trans hv'
      rintro (_|k) he
      · refine (leaf_charge hm hv' true).trans (le_trans (show slot m ≤ 3*slot m by omega)
          (Nat.le_mul_of_pos_left _ ?_))
        simp only [List.length_append,List.length_singleton]
        omega
      · rw [RecursionNodePrint.first,h]
        have triple (x : ℕ) : x*(3*slot m) = 3*(x*slot m) := Nat.mul_left_comm ..
        simp only [frame,fork,beginSplit,spread,signs,stable,fixed,mass_append,
          List.length_append,List.length_singleton,add_mul,one_mul,triple]
        have top := iha.2 k (by omega)
        have low := ihb.2 k (by omega)
        rw [triple] at top low
        have x₁ := pair_charge hi hv'
        have x₂ := pair_charge hj hk
        have x₃ : mass [done (.extend 0 s v)] ≤ slot m :=
          tag_charge (t:=2) (y:=false) false (by decide) (Nat.zero_le _) hm hv' rfl
        have x₄ : mass [done (.extend u s v)] ≤ slot m :=
          tag_charge (t:=2) (y:=false) false (by decide) hi hm hv' rfl
        have x₅ : mass [resume u s v] ≤ slot m :=
          tag_charge (t:=2) (y:=false) true (by decide) hi hm hv' rfl
        omega

theorem frame_fast {α : Type} [Data α] {u s v p w : α → ℕ}
    (hu : Fast u) (hs : Fast s) (hv : Fast v) (hp : Fast p) (hw : Fast w) :
    Fast (fun x => Rows.mk (frame (u x) (s x) (v x) (p x) (w x))) :=
  append_fast (append_fast (single_fast (done_fast (extend_fast (fast_const 0) hs hv)))
    (fork_fast hu hs hv hp hw)) (single_fast ((extend_fast hu hs hv).pair (fast_const true)))

theorem step_fast {α : Type} [Data α] {L m : α → ℕ}
    (hL : Fast L) (hm : Fast m) {r : α → Mark} (hr : Fast r) :
    Fast (fun a => Rows.mk (step (L a) (m a) (r a))) := by
  have hx := fields_fast hr.fst
  have hs := hx.snd.fst
  have hv := hx.snd.snd.fst
  have hB := npow hL 5
  have hu := up_fast hs (fast_const 2)
  have hp := nplus (nat_sub.comp (hs.pair hu)) (nprod (fast_const 2) (up_fast hu hB))
  have hw := least_fast hv (up_fast (nprod (fast_const 2) (least_fast hm (nprod hs hv))) hu)
  simp only [step,apply_ite Rows.mk]
  exact hr.snd.branch (A2TM.choose (nat_eq.comp (hx.fst.pair (fast_const 1)))
    (A2TM.choose (nat_le.comp (hs.pair (npow hB 2))) (single_fast (done_fast (leaf_fast hs hv)))
      (frame_fast hu hs hv hp hw)) (single_fast hr)) (single_fast hr)

theorem root_trace (L m W : ℕ) :
    sweep (step L m) (12*L) (seed L m W) = stream L m W ∧
    ∀ j ≤ 12*L, mass (sweep (step L m) j (seed L m W)) ≤ factor L * m * (3*slot m) := by
  unfold seed stream
  by_cases h : usable L m W
  · rw [if_pos h,if_pos h]
    obtain ⟨hl,hw,hw',hm⟩ := (usable_iff ..).mp h
    have he := Nat.mul_le_mul_right (3*slot m) (count_sites (by omega : 4 ≤ L) hw hw' hm)
    unfold program at he
    split
    next hs =>
      rw [if_pos hs] at he
      refine ⟨stable ..,fun k _ => le_trans ?_ he⟩
      rw [stable,List.length_singleton,one_mul]
      refine le_trans ?_ (show slot m ≤ 3*slot m by omega)
      exact tag_charge (t:=0) (i:=0) (j:=0) (k:=0) (y:=false) false
        (by decide) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) rfl
    next hs =>
      rw [if_neg hs] at he
      have hb : 16 ≤ L^5 := (by decide : 16 ≤ 4^5).trans (Nat.pow_le_pow_left (by omega) _)
      obtain ⟨a,pl⟩ := Encoding.plan_exists hb hw hw' le_rfl le_rfl
        (Encoding.logarithmic_depth (by omega) hw' hm)
      obtain ⟨hc,hd⟩ := walk pl
      have ht (k : ℕ) := spread (step L m) k [pending m W] [done (.perm m W true)]
      simp only [stable] at ht
      constructor
      · rw [ht,hc]
      · intro k hk
        rw [ht,mass_append]
        rw [List.length_append,List.length_singleton,add_mul,one_mul] at he
        exact (Nat.add_le_add (hd k hk) ((perm_charge le_rfl hw' _).trans (by omega))).trans he
  · rw [if_neg h,if_neg h]
    exact ⟨empty ..,fun k _ => by rw [empty,mass_nil]; exact Nat.zero_le _⟩

theorem machine :
    Fast (fun x : Header => Rows.mk (stream x.1.val x.2.1.val x.2.2.val)) := by
  have hf := fast_id (α:=Header)
  have hl := Small.of_fast hf.fst
  have hm := Small.of_fast hf.snd.fst
  have hw := Small.of_fast hf.snd.snd
  have hg := fast_id (α:=Header × Mark)
  have hv := step_fast (hl.binary.comp hg.fst) (hm.binary.comp hg.fst) hg.snd
  let P : Polynomial ℕ := 5185*X^2*X*(3*(64*(X+1)))
  have hb (x : Header) (k : ℕ) (hk : k ≤ 12*x.1.val) :
      mass (sweep (step x.1.val x.2.1.val) k (seed x.1.val x.2.1.val x.2.2.val)) ≤
        P.eval (size x) := by
      refine ((root_trace x.1.val x.2.1.val x.2.2.val).2 k hk).trans ?_
      have hs : size x = 2*x.1.val+1+(2*x.2.1.val+1+x.2.2.val) := by
        obtain ⟨a,b,c⟩ := x
        simp only [size_pair,size_ix]
      have hy : x.1.val ≤ size x := by omega
      have hz : x.2.1.val ≤ size x := by omega
      simp only [P,eval_add,eval_mul,eval_ofNat,eval_pow,eval_X,eval_one,factor,slot]
      exact Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy 2)) hz)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hz _)))
  have ht := sweep_fast (d:=fun x : Header => 12*x.1.val)
    (start:=fun x => seed x.1.val x.2.1.val x.2.2.val)
    (g:=fun x => step x.1.val x.2.1.val)
    ((Small.const 12).mul hl) (seed_fast hl hm.binary hw.binary) hv P hb
  have he (L m W : ℕ) := (root_trace L m W).1
  simpa only [he] using ht

theorem stream_fast {α : Type} [Data α] {L m W : α → ℕ}
    (hl : Small L) (hm : Small m) (hw : Small W) :
    Fast (fun a => Rows.mk (stream (L a) (m a) (W a))) :=
  machine.comp (Fast.pair hl (Fast.pair hm hw))

end FourierSchur.RowEncoding.Driver

/-! Read the two phases of every extension at their execution points.
A physical history is recovered from a chronological binary stream
without post-sorting the calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.RowEncoding.Driver
open RecursionNode RecursionNodePrint A2TM EffectiveLibraryBits TMList
open RowHalvingPrint (Token)
open SmallUniform (nplus nprod npow)
variable {L m W d s v a : ℕ}

def readMark (P : Ports) : Mark → List ℕ
  | (.extend u s v,b) =>
    if u = 0 then [] else if b then (P (.extend u s v)).2 else (P (.extend u s v)).1
  | (q,_) => traffic P q

theorem pair_read (P : Ports) (s v : ℕ) :
    (pair s v).flatMap (readMark P) = flips P s v := by
  unfold pair flips convertPair
  split <;> rfl

theorem in_order (P : Ports) (pl : Encoding.Plan (L^5) m W d s v a) :
    (trace L m d s v).flatMap (readMark P) = history P L m d s v := by
  induction pl with
  | @leaf d s v hv ho hm hw hs =>
    rw [trace,if_pos hs,history,if_pos hs]
    rfl
  | @node d s v u p w a b hv ho hm hw hs hu hp hw' hc upper lower iha ihb =>
    rw [trace,if_neg (not_le.mpr hs),history,if_neg (not_le.mpr hs)]
    dsimp only
    rw [← hu,← hp,← hw']
    have hu₀ := ne_of_gt hc.upper_pos
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,pair_read,
      iha,ihb,beginSplit,done,resume,readMark,if_neg hu₀,if_true,
      Bool.false_eq_true,if_false,List.nil_append,List.append_nil,insert,List.append_assoc]

theorem root_read (P : Ports) (hu : usable L m W) :
    (stream L m W).flatMap (readMark P) = inverseLog P L m W := by
  obtain ⟨hL,hw,hw',hm⟩ := (usable_iff ..).mp hu
  rw [stream,if_pos hu,inverseLog]
  split
  · rfl
  · have hb : 16 ≤ L^5 := (by decide : 16 ≤ 4^5).trans (Nat.pow_le_pow_left (by omega) _)
    obtain ⟨a,pl⟩ := Encoding.plan_exists hb hw hw' le_rfl le_rfl
      (Encoding.logarithmic_depth (by omega) hw' hm)
    rw [List.flatMap_append,in_order P pl,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl

def direction (b : Bool) (xs : List Mark) := if b then xs.reverse else xs
def chunk (P : Ports) (b : Bool) (z : Mark) :=
  if b then (readMark P z).reverse else readMark P z

theorem reversed_read (P : Ports) (xs : List Mark) :
    xs.reverse.flatMap (chunk P true) = (xs.flatMap (readMark P)).reverse := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.reverse_cons,List.flatMap_append,ih,List.flatMap_cons,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.reverse_append]
    rfl

abbrev Item := Mark × Rows Token

def keys (L m A : ℕ) (b : Bool) : Site → List Token
  | .extend u s v =>
    if u = 0 then [] else
    let M := min m (s*v)
    let z := RowRecursionPrice.width M u v
    let hdr := fun r w inv => RowHalvingPrint.rowToken L u s v (M,r,w,inv)
    if b then [hdr (RowRecursionPrice.rows L u s) z false,hdr s v true]
    else [hdr u v false,hdr (2*RowRecursionPrice.delta L u) z true]
  | q => tickets L m (A+4) q

theorem both_halves (L m A u s v : ℕ) (hu : 0 < u) :
    keys L m A false (.extend u s v) ++ keys L m A true (.extend u s v) =
      tickets L m (A+4) (.extend u s v) := by
  rw [keys,keys,if_neg (ne_of_gt hu),if_neg (ne_of_gt hu)]
  rfl

theorem keys_fast {α : Type} [Data α] {L m A : α → ℕ} {q : α → Site} {b : α → Bool}
    (hl : Small L) (hm : Fast m) (ha : Small A) (hb : Fast b) (hq : Fast q) :
    Fast (fun i => Rows.mk (keys (L i) (m i) (A i) (b i) (q i))) := by
  refine select_site hq (fun i z => Rows.mk (keys (L i) (m i) (A i) (b i) z))
    (fast_const (Rows.mk [])) (fun _ _ => fast_const (Rows.mk [])) ?_ ?_
  · intro u s v hu hs hv
    have hM := least_fast hm (nprod hs hv)
    have ht := RowHalvingPrint.width_fast hM hu hv
    have hd := nprod (fast_const 2) (RowHalvingPrint.delta_fast hl.binary hu)
    have hp := RowHalvingPrint.rows_fast hl.binary hu hs
    have hc {r w : α → ℕ} (hr : Fast r) (hw : Fast w) (z : Bool) :=
      RowHalvingPrint.rowToken_fast hl.binary hu hs hv
        (hM.pair (hr.pair (hw.pair (fast_const z))))
    have first := append_fast (single_fast (hc hu hv false)) (single_fast (hc hd ht true))
    have last := append_fast (single_fast (hc hp ht false)) (single_fast (hc hs hv true))
    simp only [keys,apply_ite Rows.mk]
    exact A2TM.choose (EffectiveLibraryBinary.nat_eq.comp (hu.pair (fast_const 0)))
      (fast_const (Rows.mk [])) (hb.branch last first)
  · intro r v z hr hv hz
    exact tickets_fast hl hm (ha.add (Small.const 4)) (perm_fast hr hv hz)

def item (L m A : ℕ) (z : Mark) : Item := (z,⟨keys L m A z.2 z.1⟩)
def codebook (L m W A : ℕ) (b : Bool) :=
  (direction b (stream L m W)).map (item L m A)

theorem two_ways (P : Ports) (hu : usable L m W) (A : ℕ) (b : Bool) :
    (codebook L m W A b).flatMap (fun x => chunk P b x.1) =
      if b then (inverseLog P L m W).reverse else inverseLog P L m W := by
  rw [← root_read P hu,codebook,List.flatMap_map]
  cases b
  · rfl
  · exact reversed_read P _

theorem codebook_fast {α : Type} [Data α] {L m W A : α → ℕ} {b : α → Bool}
    (hl : Small L) (hm : Small m) (hw : Small W) (ha : Small A) (hb : Fast b) :
    Fast (fun i => Rows.mk (codebook (L i) (m i) (W i) (A i) (b i))) := by
  have h := fast_id (α:=α × Mark)
  have ht := keys_fast (hl.comp h.fst) (hm.binary.comp h.fst) (ha.comp h.fst) h.snd.snd h.snd.fst
  have u := stream_fast hl hm hw
  have v : Fast (fun i => Rows.mk (direction (b i) (stream (L i) (m i) (W i)))) := by
    simp only [direction,apply_ite Rows.mk]
    exact hb.branch (TMWord.fast_reverse.comp u) u
  exact (fast_map (h.snd.pair ht)).comp (fast_id.pair v)

end FourierSchur.RowEncoding.Driver

end
end
end

-- Row Encoding Recursive
section

/-! Put each occurrence in the exact cells of the schedule. A device
transcript is indexed by the request before any direction reversal. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowEncoding
open QueryPhysical Tableaux
open RecursionNode (Site program Rates Prices requestList capacities fourierChildren
  fourier_contraction schedule bill timed row batch threshold_le perm_mem row_fourier_mem)
open RowRecursionChild (cap)
open RowHalvingScale (Call rect Bounded Shift tolerance)
open RowRecursionPrice (boundary)
open RowRecursionLedger (Fourier BilledSupply)
open RowHalvingPrint (explicitJ)
open InteractionLayerPrice (peak)
open RowHalvingPaid (time Compiled fullbook)
variable {L m W A P n v : ℕ} {lib : Library}

def loops (L m A : ℕ) : Site → ℕ
  | .perm r v _ => explicitJ L (cap m r v) r A
  | _ => 0

def promote (W : ℕ) (F : ℕ → ℕ → List ℕ) (z : ℕ) := F z (min W z)

def ports (L m W A : ℕ) (T : Call → List ℕ) (F : ℕ → ℕ → List ℕ) : Ports
  | .small | .leaf _ _ => ([],[])
  | .extend u s v =>
    let M := cap m s v
    around L M u s v (fun a => T (row L u s v a)) (promote W F (boundary L M u v))
  | .perm r v _ =>
    let M := cap m r v
    let J := explicitJ L M r A
    (fullbook L M r v J T (promote W F (rect L M r v)) (promote W F (boundary L M r v)),[])

def fee (L m P A : ℕ) (k : Rates) (b : Site → ℕ) (F : ℕ → ℕ → ℝ) (W : ℕ) (q : Site) :=
  bill L m W A k (loops L m A q) (b q) (fun _ => (q.cap m*P:ℕ)) F q

def Have (lib : Library) (L m A P : ℕ) (T : Call → List ℕ) (q : Site) : Prop :=
  ∀ a ∈ batch L m (loops L m A q) q,
    Bounded (q.cap m*P) (peak (q.cap m) a.D P) (T a) ∧
    ∀ h : 1 ≤ a.change.alphabet, Shift lib a.change.cap a.change.alphabet a.change.limit h
      (time a) (q.cap m*P:ℕ) (tolerance A L) (T a)

/-- The very same wiring can instead be audited by integer TM address.
Address magnitudes are unrelated to tensor dimensions. Keep them out of
the ordinary gate budget. -/
def Access (lib : Library) (L m A P : ℕ) (T : Call → List ℕ) (q : Site) : Prop :=
  ∀ a ∈ batch L m (loops L m A q) q,
    ∀ h : 1 ≤ a.change.alphabet, Shift lib a.change.cap a.change.alphabet a.change.limit h
      (time a) (q.cap m*P:ℕ) (tolerance A L) (T a)

theorem finite_bound (xs : List Call) (T : Call → List ℕ) :
    ∃ U H : ℕ, ∀ a ∈ xs, Bounded U H (T a) := by
  have single (l : List ℕ) (x : ℕ) (h : x ∈ l) : x ≤ l.sum := by
    induction l with
    | nil => contradiction
    | cons y l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with h|h
      · omega
      · exact (ih h).trans (Nat.le_add_left ..)
  refine ⟨(xs.map (fun a => squares (T a))).sum,(xs.flatMap T).sum,?_⟩
  intro a ha
  exact ⟨single _ _ (List.mem_map.mpr ⟨a,ha,rfl⟩),fun x hx =>
    Nat.cast_le.mpr (single _ _ (List.mem_flatMap.mpr ⟨a,ha,hx⟩))⟩

theorem bigger {g δ : ℝ} {l : List ℕ}
    (h : Fourier lib n (min W n) g δ l) : Fourier lib n W g δ l := by
  obtain ⟨a,c,k,hc,hb,he⟩ := h
  refine ⟨a,c,k,hc,hb,?_⟩
  rintro x y ⟨z,hz,hx,hy⟩
  exact he x y ⟨z,fun i hi => hz i (fun e => hi (le_min e (GateBounds.all_width i))),hx,hy⟩

theorem request (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    {g : ℕ → ℕ → ℝ} {δ : ℝ} {F : ℕ → ℕ → List ℕ}
    (h : ∀ i ∈ fourierChildren L m W, Fourier lib i.1 i.2 (g i.1 i.2) δ (F i.1 i.2)) :
    ∀ i ∈ requestList L m W, Fourier lib i.1 i.2 (g i.1 (min W i.1)) δ (promote W F i.1) := by
  intro i hi
  have hc : i.1 ∈ capacities L m W := List.mem_map.mpr ⟨i,hi,rfl⟩
  have he : (i.1,min W i.1) ∈ fourierChildren L m W := List.mem_map.mpr ⟨i.1,hc,rfl⟩
  exact (bigger (W:=W) (h _ he)).restrict ((fourier_contraction hL hw hw' hm).1 i hi).2.2

theorem site (stop : Bool) (p : Prices) :
    ∃ k : Rates, k.node = p ∧
    ∀ {lib : Library} {L m W A : ℕ}, 100 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L →
    (m:ℝ) ≤ Real.exp L → 16*(InitCapacity.factor A 2 + 1) ≤ (L:ℝ) →
    855+((A:ℝ)+1) ≤ (L:ℝ) →
    ∀ q ∈ program L m W, ∃ b : ℕ, timed L m A (loops L m A q) b q ∧
    ∀ {P : ℕ} {T : Call → List ℕ} {F : ℕ → ℕ → List ℕ} {g : ℕ → ℕ → ℝ},
    Access lib L m A P T q →
    (∀ i ∈ fourierChildren L m W, Fourier lib i.1 i.2 (g i.1 i.2) (tolerance A L / 80) (F i.1 i.2)) →
    physical (raise stop lib) (ports L m W A T F) L m W A p q
      (bill L m W A k (loops L m A q) b (fun _ => (q.cap m*P:ℕ)) g q) := by
  obtain ⟨K,C,e,c,t⟩ := perm_uniform stop
  refine ⟨⟨p,K,C,e,c⟩,rfl,?_⟩
  intro lib L m W A hL hw hw' hm he hl hb q hq
  cases q with
  | small => exact ⟨0,⟨rfl,rfl⟩,fun _ _ => le_rfl⟩
  | leaf => exact ⟨0,⟨rfl,rfl⟩,fun _ _ => le_rfl⟩
  | extend u s v =>
    refine ⟨0,⟨rfl,rfl⟩,?_⟩
    intro P T F g ht hf
    let M := cap m s v
    let z := boundary L M u v
    refine ⟨fun _ => (M*P:ℕ),g z (min W z),fun a => T (row L u s v a),promote W F z,
      ?_,?_,rfl,le_rfl⟩
    · intro a ha hd
      have h := ht _ (List.mem_map.mpr ⟨a,ha,rfl⟩) hd
      exact RowHalvingPaid.weaken (liftS stop h) (threshold_le A L)
    · exact upgrade (liftF stop (request hL hw hw' hm hf _ (row_fourier_mem hq)))
        le_rfl (div_le_div_of_nonneg_right (threshold_le A L) (by norm_num))
  | perm r v inv =>
    let M := cap m r v
    obtain ⟨_,hv,_,h₁,h₂,h₃⟩ := (schedule (by omega : 4 ≤ L) hw hw' hm).1 _ hq
    have hi : RowHalvingScale.Input L M r v :=
      ⟨by omega,h₁,h₂,h₃,min_le_right _ _⟩
    have hr := h₃.trans (min_le_left _ _)
    have ha : ((r*v:ℕ):ℝ) ≤ Real.exp (2*L) := by
      rw [Nat.cast_mul,two_mul,Real.exp_add]
      exact mul_le_mul ((Nat.cast_le.mpr hr).trans he)
        ((Nat.cast_le.mpr (hv.trans hw')).trans he) (by positivity) (by positivity)
    obtain ⟨b,hj,hf,hb',ht,hs,hn,valid,act⟩ := t (lib:=lib) hi ha hl (by linarith)
    refine ⟨b,⟨hj,hf,hb',ht,hs,hn,valid⟩,?_⟩
    intro P T F g hG hF
    have req := request hL hw hw' hm hF
    have h₄ := req _ (perm_mem hq _ (.inl rfl))
    have h₅ := req _ (perm_mem hq _ (.inr rfl))
    obtain ⟨U,H,hmax⟩ := finite_bound
      (RowHalvingScale.calls L M r v (explicitJ L M r A)) T
    have paid : Compiled lib L M r v (explicitJ L M r A) (M*P) U H
        (tolerance A L) T := fun a ha' => ⟨hmax a ha',hG a ha'⟩
    exact ⟨_,_,act paid h₄ h₅,le_rfl⟩

end FourierSchur.RowEncoding

/-! A single instance of Algorithm 5.1, with the exact schedule in both
directions. Timings are fixed before supplying subcircuits. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowEncoding
open QueryPhysical
open RecursionNode (Site Rates program schedule fourierChildren valid_children timed error_sum)
open RowHalvingScale (Call tolerance)
open RowRecursionLedger (Fourier)
open RecursionNodePrint (tickets tickets_eq)
open RowHalvingPrint (decode)
variable {L m W A P n v : ℕ} {lib : Library}

def whole (L m W P A : ℕ) (k : Rates) (b : Site → ℕ) (g : ℕ → ℕ → ℝ) :=
  ((program L m W).map (fee L m P (A+4) k b g W)).sum

def forward (L m W A : ℕ) (T : Call → List ℕ) (F : ℕ → ℕ → List ℕ) :=
  (inverseLog (ports L m W (A+4) T F) L m W).reverse

def Schedule (L m W A : ℕ) (b : Site → ℕ) :=
  ∀ q ∈ program L m W, timed L m ((A:ℝ)+4) (loops L m (A+4) q) (b q) q

theorem align {b : Site → ℕ} (ht : Schedule L m W A b)
    (hL : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) :
    ∀ q ∈ program L m W, (tickets L m (A+4) q).map decode =
      RecursionNode.batch L m (loops L m (A+4) q) q := by
  intro q hq
  exact tickets_eq ((schedule hL hw hw' hm).1 q hq) (by simpa using ht q hq)

theorem stable_log (p : Ports) {d s v a : ℕ} (h : Encoding.Plan (L^5) m W d s v a)
    (extra : ℕ) :
    history p L m (d+extra) s v = history p L m d s v := by
  induction h with
  | @leaf d s v hv ho hm hw hs =>
    rw [Nat.succ_add,history,history,if_pos hs,if_pos hs]
  | @node d s v u b w a c hv ho hm hw hs hu hp hw' hc upper lower iha ihb =>
    rw [Nat.succ_add,history,history,if_neg (not_le.mpr hs),if_neg (not_le.mpr hs)]
    dsimp only
    rw [← hu,← hp,← hw',iha,ihb]

theorem exact_depth (p : Ports) (hL : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (hbig : (L^5)^4 < m) (extra : ℕ) :
    program L m W = RecursionNode.sites L m (12*L+extra) m W ++ [.perm m W true] ∧
    inverseLog p L m W = history p L m (12*L+extra) m W ++ (p (.perm m W true)).1.reverse := by
  refine ⟨(RecursionNode.no_truncation hL hw hw' hm hbig extra).1,?_⟩
  have hb : 16 ≤ L^5 := (by decide : 16 ≤ 4^5).trans (Nat.pow_le_pow_left hL _)
  obtain ⟨a,plan⟩ := Encoding.plan_exists hb hw hw' le_rfl le_rfl
    (Encoding.logarithmic_depth (by omega) hw' hm)
  rw [inverseLog,if_neg (not_le.mpr hbig),stable_log p plan extra]

theorem recorded (stop : Bool) :
    ∃ k : Rates, ∀ {lib : Library} {L m W A : ℕ}, 100 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L →
    (m:ℝ) ≤ Real.exp L → 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ) →
    855+((A:ℝ)+4+1) ≤ (L:ℝ) →
    ∃ b : Site → ℕ, Schedule L m W A b ∧
    (∀ i ∈ fourierChildren L m W, 2 ≤ i.1 ∧ i.1 < m ∧ 1 ≤ i.2 ∧ i.2 = min W i.1) ∧
    2 * ((fourierChildren L m W).map Prod.fst).sum ≤ m ∧
    ∀ {P : ℕ} {T : Call → List ℕ} {F : ℕ → ℕ → List ℕ} {g : ℕ → ℕ → ℝ},
    (∀ q ∈ program L m W, Access lib L m (A+4) P T q) →
    (∀ i ∈ fourierChildren L m W, Fourier lib i.1 i.2 (g i.1 i.2)
      (tolerance ((A:ℝ)+4) L / 80) (F i.1 i.2)) →
    Fourier (raise stop lib) m W (whole L m W P A k b g)
      (Real.exp (-(A:ℝ)*L)) (forward L m W A T F) := by
  obtain ⟨p,t⟩ := realize_uniform
  obtain ⟨k,hk,r⟩ := site stop p
  refine ⟨k,?_⟩
  intro lib L m W A hl hw hw' hm he hb hL
  obtain ⟨_,hv,_,hs⟩ := valid_children hl hw hw' hm
  have hA : ((A+4:ℕ):ℝ) = (A:ℝ)+4 := by norm_num
  choose! b hr using r (lib:=lib) (A:=A+4) hl hw hw' hm he
    (by rw [hA]; exact hb) (by rw [hA]; exact hL)
  refine ⟨b,fun q hq => by rw [← hA]; exact (hr q hq).1,hv,hs,?_⟩
  intro P T F g hT hf
  rw [← hA] at hf
  have hp : 1 ≤ ((A+4:ℕ):ℝ) := by rw [hA]; linarith [Nat.cast_nonneg (α:=ℝ) A]
  have ready := t _ hp hl (by rw [hA]; exact hL) he hw hw' hm
    (lib:=raise stop lib) (P:=ports L m W (A+4) T F)
  have u := execute (g:=fee L m P (A+4) k b g W) (P:=ports L m W (A+4) T F)
    (by omega : 4 ≤ L) hw hw' hm (Real.exp_pos (-((A+4:ℕ):ℝ)*L)).le
    (fun q hq => ready q hq _ ((hr q hq).2 (hT q hq) hf))
  exact upgrade u le_rfl (by rw [hA]; exact error_sum hl hw hw' hm he A)

theorem recursive_circuit (stop : Bool) :
    ∃ k : Rates, ∀ {lib : Library} {L m W A : ℕ}, 100 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L →
    (m:ℝ) ≤ Real.exp L → 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ) →
    855+((A:ℝ)+4+1) ≤ (L:ℝ) →
    ∃ b : Site → ℕ, Schedule L m W A b ∧
    (∀ i ∈ fourierChildren L m W, 2 ≤ i.1 ∧ i.1 < m ∧ 1 ≤ i.2 ∧ i.2 = min W i.1) ∧
    2 * ((fourierChildren L m W).map Prod.fst).sum ≤ m ∧
    ∀ {P : ℕ} {T : Call → List ℕ} {F : ℕ → ℕ → List ℕ} {g : ℕ → ℕ → ℝ},
    (∀ q ∈ program L m W, Have lib L m (A+4) P T q) →
    (∀ i ∈ fourierChildren L m W, Fourier lib i.1 i.2 (g i.1 i.2)
      (tolerance ((A:ℝ)+4) L / 80) (F i.1 i.2)) →
    Fourier (raise stop lib) m W (whole L m W P A k b g)
      (Real.exp (-(A:ℝ)*L)) (forward L m W A T F) := by
  obtain ⟨k,run⟩ := recorded stop
  refine ⟨k,?_⟩
  intro lib L m W A hl hw hw' hm he hb hL
  obtain ⟨b,ht,hv,hs,act⟩ := run (lib:=lib) hl hw hw' hm he hb hL
  refine ⟨b,ht,hv,hs,?_⟩
  intro P T F g hT hf
  exact act (fun q hq a ha => (hT q hq a ha).2) hf

end FourierSchur.RowEncoding

/-! Exact prices on the nested transcript. The lower child occurs at
the live insertion point and every repeated ticket contributes once. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.RowEncoding
open QueryPhysical Model
open RecursionNode (Site program fourierChildren capacities requestList batch Weighted schedule)
open RowHalvingScale (Call)
open RowRecursionLedger (Fourier triple)
open RowRecursionChild (cap)
open RowHalvingPrint (explicitJ)
variable {L m W A : ℕ} {T : Call → List ℕ} {F : ℕ → ℕ → List ℕ}

theorem site_sum {q : Site} (hL : 4 ≤ L) (hq : q.Valid L m W)
    (T : Call → List ℕ) (F : ℕ → ℕ → List ℕ) (A : ℕ) (f : ℕ → ℝ) :
    ((traffic (ports L m W A T F) q).map f).sum =
      (((batch L m (loops L m A q) q).flatMap T).map f).sum +
      ((q.requests L m).map (fun x => ((promote W F x.1).map f).sum)).sum := by
  cases q with
  | small => simp [traffic,batch,Site.requests]
  | leaf => simp [traffic,batch,Site.requests]
  | extend u s v =>
    simp only [traffic,ports,around,Site.requests,RowRecursionPrice.fourier,batch,
      RowRecursionPrice.changes,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,List.replicate_succ,List.replicate_zero,List.flatMap_cons,List.flatMap_nil,
      triple,List.map_append,List.sum_append,List.map_reverse,List.sum_reverse,
      cap]
    ring
  | perm r v inv =>
    obtain ⟨_,_,_,h₁,h₂,h₃⟩ := hq
    have hi : RowHalvingScale.Input L (cap m r v) r v :=
      ⟨by omega,h₁,h₂,h₃,min_le_right _ _⟩
    cases inv <;>
      simp only [traffic,ports,Site.requests,batch,loops,if_true,if_false,
        Bool.false_eq_true,List.map_reverse,List.sum_reverse,RowHalvingPaid.nested_sum hi,
        RowHalvingScale.fourier,List.map_append,List.sum_append,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,List.replicate_succ,List.replicate_zero] <;>
      unfold cap <;> ring

theorem grouped (xs : List Site) (hL : 4 ≤ L) (h : ∀ q ∈ xs, q.Valid L m W)
    (T : Call → List ℕ) (F : ℕ → ℕ → List ℕ) (A : ℕ) (f : ℕ → ℝ) :
    (((xs.flatMap (traffic (ports L m W A T F))).map f).sum) =
      (((xs.flatMap (fun q => batch L m (loops L m A q) q)).flatMap T).map f).sum +
      ((xs.flatMap (Site.requests L m)).map (fun x => ((promote W F x.1).map f).sum)).sum := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    have x := site_sum hL (h q List.mem_cons_self) T F A f
    have y := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [List.flatMap_cons,List.flatMap_append,List.map_append,List.sum_append,x,y]
    ring

def tape (L m W A : ℕ) :=
  (program L m W).flatMap (fun q => batch L m (loops L m (A+4) q) q)

theorem total_sum (hL : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (T : Call → List ℕ) (F : ℕ → ℕ → List ℕ) (A : ℕ) (f : ℕ → ℝ) :
    ((forward L m W A T F).map f).sum =
      (((tape L m W A).flatMap T).map f).sum +
      ((fourierChildren L m W).map (fun i => ((F i.1 i.2).map f).sum)).sum := by
  rw [forward,List.map_reverse,List.sum_reverse,((account_root _ L m W).map f).sum_eq,
    grouped _ hL (schedule hL hw hw' hm).1 T F (A+4)]
  simp only [tape,fourierChildren,capacities,requestList,List.map_map,Function.comp_def,promote]

theorem weighted {lib : Library} {g δ : ℝ} {f : ℕ → ℝ} (hf : Weighted lib f)
    (hL : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (h : Fourier lib m W g δ (forward L m W A T F)) :
    (GateBounds.narrow Main.data m W).both
      (g + (((tape L m W A).flatMap T).map f).sum +
        ((fourierChildren L m W).map (fun i => ((F i.1 i.2).map f).sum)).sum) δ := by
  obtain ⟨a,c,k,hk,hb,ha⟩ := h
  apply GateBounds.reverse
  refine ⟨a,c,?_,ha⟩
  rw [add_assoc,← total_sum hL hw hw' hm]
  exact (hf.extend.billed hb).trans (add_le_add hk le_rfl)

end FourierSchur.RowEncoding

/-! Bound all ordinary gates, including the actual basis-call overhead.
The ticket device weights are charged independently in the transcript. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.RowEncoding
open RecursionNode (Site Rates rawPrice treeRate treeRate_nonneg bill_sum_le program
  basisInvoice schedule ordinary_sum batch_size batch batch_valid controlled_mass
  load sum_basis_le sum_batch_le fourierChildren raw_nonneg)
open RowHalvingScale (Call)
variable {L m W A P c : ℕ} {b : Site → ℕ} {k : Rates}

theorem child_total (xs : List (ℕ × ℕ)) (R : ℝ) :
    (xs.map (fun i => 2*R*(i.1:ℝ))).sum = 2*R*((xs.map Prod.fst).sum:ℝ) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.cast_add,mul_add,ih]

theorem whole_rate (hl : 1000 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hb : 16*(InitCapacity.factor ((A:ℝ)+4) 2+1) ≤ (L:ℝ))
    (hr : rawPrice L ((A:ℝ)+4) k ≤ (L:ℝ)^c) (ht : Schedule L m W A b) (P : ℕ) :
    let R := treeRate L c P
    whole L m W P A k b (fun n _ => 2*R*n) ≤ 2*R*m := by
  intro R
  let xs := program L m W
  let J := loops L m (A+4)
  let G := fun (q : Site) (_ : Call) => ((q.cap m*P:ℕ):ℝ)
  have hR : 0 ≤ R := treeRate_nonneg L c (by positivity)
  have hL : 100 ≤ L := by omega
  obtain ⟨hv,hh⟩ := schedule (by omega : 4 ≤ L) hw hw' hm
  have hG : basisInvoice L m J G xs ≤ (load m xs:ℝ) * ((L:ℝ)^2*P) := by
    apply sum_basis_le
    intro q hq
    have hx : ((batch L m (J q) q).length:ℝ) ≤ (L:ℝ)^2 := by
      exact_mod_cast batch_size hL hb (ht _ hq)
    refine (sum_batch_le (G q) (P*q.cap m) ?_).trans ?_
    · intro a ha
      unfold G
      rw [abs_of_nonneg (by positivity),Nat.cast_mul,mul_comm]
    · exact (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (P:ℝ)*q.cap m)).trans_eq (by ring)
  have hy := ordinary_sum hL hm he hw' k J b G xs hv ht
  have hz : (load m xs:ℝ) ≤ RecursionNode.factor L * (m:ℝ) := by exact_mod_cast hh
  have hroot := hy.trans (add_le_add (mul_le_mul_of_nonneg_left hr (by positivity))
    (mul_le_mul_of_nonneg_left hG (by norm_num : (0:ℝ) ≤ 22)))
  rw [mul_left_comm (22:ℝ) (load m xs:ℝ),← mul_add] at hroot
  have hsite := hroot.trans (mul_le_mul_of_nonneg_right hz (by positivity))
  have hh' := bill_sum_le ((A:ℝ)+4) k J b G (fun n _ => 2*R*n)
    (L:=L) (m:=m) (W:=W) (by intros; positivity)
  rw [child_total] at hh'
  have hmass : 44 * (((fourierChildren L m W).map Prod.fst).sum:ℝ) ≤ (m:ℝ) :=
    by exact_mod_cast controlled_mass hl hw hw' hm
  have hc := mul_le_mul_of_nonneg_left hmass hR
  unfold whole fee
  simp only [Nat.cast_add,Nat.cast_ofNat]
  refine hh'.trans ?_
  have hsite' := hsite.trans_eq (show _ = R*m by unfold R treeRate; ring)
  linarith only [hc,hsite']

end FourierSchur.RowEncoding

end
end
end
end
end
