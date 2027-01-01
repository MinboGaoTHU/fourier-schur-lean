import FourierSchur.RowOperations.RowHalvingScaleLayer
import FourierSchur.Interactions.LedgerNarrow
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.Interactions.PriceChecked
import FourierSchur.Discretization.GridGroverInput
import FourierSchur.Interactions.ApproximateDesigns
import FourierSchur.Interactions.SharedLayers
import FourierSchur.RowOperations.RowCutBound
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.CircuitPrimitives.CapacityInput
import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.Synthesis.UniformSynthesis
import FourierSchur.CircuitPrimitives.FockUnitaryPulseFull
import FourierSchur.SchurTransform.RefinementCircuit
import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.SchurTransform.TrimmingCost
set_option Elab.async true

-- Small QFT Log
section

/-! Replace the dyadic precision by a logarithm of the requested
accuracy, retaining an absolute exponent independent of the length. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.SmallQFT
open Polynomial
open SmallDigits (precision)
open SmallValid (bits)
variable {x δ : ℝ} {n : ℕ}

theorem eval_power (P : Polynomial ℕ) :
    ∃ a d : ℕ, ∀ m : ℕ, 1 ≤ m → P.eval m ≤ a * m^d := by
  induction P using Polynomial.induction_on' with
  | monomial i a => exact ⟨a,i,fun _ _ => by rw [eval_monomial]⟩
  | add P Q hp hq =>
    obtain ⟨a,b,ha⟩ := hp
    obtain ⟨c,d,hc⟩ := hq
    refine ⟨a+c,max b d,fun m hm => ?_⟩
    rw [eval_add,Nat.add_mul]
    exact Nat.add_le_add ((ha m hm).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hm (le_max_left _ _)))) ((hc m hm).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (le_max_right _ _))))

theorem clog_real (hx : 2 ≤ x) :
    ((Nat.clog 2 ⌈x⌉₊:ℕ):ℝ) * Real.log 2 ≤ 2*Real.log x := by
  have ht : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  cases h : Nat.clog 2 ⌈x⌉₊ with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  | succ d =>
    have he : 2^d < ⌈x⌉₊ := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega)
    have hp : (2:ℝ)^d < x := by exact_mod_cast (Nat.lt_ceil.mp he)
    have hu := Real.log_le_log (by positivity) hp.le
    rw [Real.log_pow] at hu
    rw [Nat.cast_succ]
    linarith

theorem ratio_two (hn : 2 ≤ n) (hd : 0 < δ) (hu : δ ≤ 1/2) :
    2 ≤ (n:ℝ)/δ := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [le_div_iff₀ hd]
  linarith

theorem bits_real (hn : 2 ≤ n) :
    (bits n : ℝ) + 1 ≤ (3/Real.log 2) * Real.log n := by
  have hv : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ht := Real.log_le_log (by norm_num) hv
  have hh := clog_real hv
  rw [Nat.ceil_natCast] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  unfold bits
  linarith

theorem precision_real (hn : 2 ≤ n) (hd : 0 < δ) (hu : δ ≤ 1/2) :
    (precision n (accuracy δ) : ℝ) ≤ (16/Real.log 2)*Real.log (n/δ) := by
  have he : (precision n (accuracy δ):ℝ) ≤ 8+4*(logSize n δ:ℝ) := by
    exact_mod_cast precision_le (by omega) hd hu
  have hx := ratio_two hn hd hu
  have ht := Real.log_le_log (by norm_num) hx
  have hl := clog_real hx
  refine he.trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  unfold logSize
  linarith

theorem poly_log :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ (n : ℕ) (δ : ℝ), 2 ≤ n → 0 < δ → δ ≤ 1/2 →
      (SmallCost.poly (precision n (accuracy δ)):ℝ) ≤ C * Real.log (n/δ)^d := by
  obtain ⟨P,hP⟩ := SmallCost.polynomial
  obtain ⟨a,d,h⟩ := eval_power P
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨((a:ℝ)+1)*(16/Real.log 2)^d,by positivity,d,?_⟩
  intro n δ hn hd hu
  let m := precision n (accuracy δ)
  have he : (SmallCost.poly m:ℝ) ≤ a*(m:ℝ)^d := by
    rw [← hP]
    exact_mod_cast h m (by unfold m precision;omega)
  refine he.trans ?_
  rw [mul_assoc,← mul_pow]
  have ht : (m:ℝ) ≤ (16/Real.log 2)*Real.log (n/δ) := precision_real hn hd hu
  gcongr
  linarith

end FourierSchur.SmallQFT

end
end

-- Row Recursion Bounds
section

/-! Account for the physical circuit in Algorithm 5.2. Only recursive
subroutines and the explicitly supplied changes are left symbolic. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursion
open AppendRoute (fee)
open RowRecursionChild (cap)
open RowRecursionCosts (length_le split_le erase_le boundary_le fee_poly)
variable {M d h v r : ℕ} {L B : ℝ}

theorem insert_le (hm : 1 ≤ M) (hn : d*v ≤ M) (h : ℕ) :
    RowRecursionInsert.price M d h v ≤ 8 * fee M := by
  have ha := RowRecursionPath.fee_le hm hn d
  have hb := RowRecursionPath.fee_le hm (show cap M (d+h) v ≤ M from min_le_left _ _) (d+h)
  have he := erase_le hm
  unfold RowRecursionInsert.price
  omega

theorem total_le (hm : 1 ≤ M) (hn : d*v ≤ M) (hs : d+h ≤ 2*M)
    (G₁ G₂ G₃ G₄ E g C L : ℝ) (c : ℕ) :
    totalPrice M d h v G₁ G₂ G₃ G₄ E g C L c ≤
      G₁ + 22*(G₂+G₃+G₄+E+3*g+C*(d*v:ℕ)*L^c) + 269*(fee M:ℝ) := by
  have hf : (1:ℝ) ≤ fee M := by
    exact_mod_cast (show 0 < fee M by unfold fee; positivity)
  have hl : (RowRecursionLength.cost M:ℝ) ≤ fee M := by exact_mod_cast length_le M
  have hp : (splitPrice M:ℝ) ≤ 3*(fee M:ℝ) := by exact_mod_cast split_le M
  have hi : (RowRecursionInsert.price M d h v:ℝ) ≤ 8*(fee M:ℝ) :=
    by exact_mod_cast insert_le hm hn h
  have ha : (RowRecursionBoundary.price M (d*v) d:ℝ) ≤ fee M :=
    by exact_mod_cast boundary_le hm hn (by omega : d ≤ 2*M)
  have hb : (RowRecursionBoundary.price M (cap M (d+h) v) (d+h):ℝ) ≤ fee M :=
    by exact_mod_cast boundary_le hm (show cap M (d+h) v ≤ M from min_le_left _ _) hs
  unfold totalPrice suffixPrice
  rw [Nat.cast_mul 2 (fee M),Nat.cast_ofNat]
  linarith only [hf,hl,hp,hi,ha,hb]

theorem ordinary (hL : 1 ≤ L) (hM : (M:ℝ) ≤ Real.exp (B*L))
    (hm : 1 ≤ M) (hn : d*v ≤ M) (hs : d+h ≤ 2*M)
    (G₁ G₂ G₃ G₄ E g C : ℝ) (c : ℕ) :
    totalPrice M d h v G₁ G₂ G₃ G₄ E g C L c ≤
      G₁ + 22*(G₂+G₃+G₄+E+3*g) +
        (22*|C| *M*L^c + 4035000000*(2*|B|+3)^3*M*L^3) := by
  have hL' : 0 ≤ L := by linarith
  have harea : C*(d*v:ℕ)*L^c ≤ |C| *M*L^c :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (le_abs_self _) (Nat.cast_le.mpr hn) (by positivity) (abs_nonneg _))
      (by positivity)
  apply (total_le hm hn hs G₁ G₂ G₃ G₄ E g C L c).trans
  linarith only [harea,fee_poly hL hM]

end FourierSchur.RowRecursion

end
end

-- Row Recursion Linear
section

/-! Additive-cost extension for the recursive existence proof. The
algorithm with an exact stop on arbitrary overflow input is in
RowRecursionAssembly. Here the same length test is performed, and
the suffix acts unconditionally. Its behavior off the promised
subspace is immaterial by the full-vector prefix estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursion
open Model AppendInsert
open AppendPort (Change Extension)
open RowCut (Words)
open CutWidth (cutoff)
open RowRecursionBoundary (packed decoded projected_wide)
open RowRecursionChild (cap Encoder)
open RowRecursionTail (target)
open GateBounds (narrow)

open NandCompiler Control ShuffleLift
open RowRecursionBoundary (branches)

theorem clean_flag {M r d h w : ℕ} (hd : 1 ≤ d) (t : ℝ) (v : ℕ) :
    Step (fun ψ : Words (Source M r d h w) => ‖ψ‖)
      (ideal hd t v) (packed hd t v) 1 0 := by
  obtain ⟨c,hc,ec⟩ := positioned hd (le_refl (region M d)) r
  have e : flagged M d ≤ region M d + 1 := by unfold flagged region; omega
  refine ⟨region M d + 1,e,Nat.le_add_right _ 1,c,by exact_mod_cast hc,?_⟩
  intro ψ
  have h₀ (z : Space (region M d)) :
      slot (flat (region M d) 1) (fun _ => false) z = branches z 0 :=
    by rw [branches,map_zero,add_zero]
  rw [ideal,ec,h₀,empty_last,ReachPad_self]
  simp only [packed,sub_self,norm_zero,zero_mul,le_refl]

def linearPrice (M d h v : ℕ) (G₁ G₂ G₃ G₄ E g C L : ℝ) (c : ℕ) :=
  (RowRecursionLength.cost M:ℝ) + G₁ + splitPrice M +
    (1 + suffixPrice M d h v G₂ G₃ G₄ E g C L c)

theorem linear (A B : ℝ) (ha : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {M r Δ h w : ℕ} {L g G₁ G₂ G₃ G₄ E η : ℝ},
    7 ≤ L → (M:ℝ) ≤ Real.exp (B*L) → 840+5*B+(A+1) ≤ L →
    ∀ hΔ : 1 ≤ Δ, 8*Δ ≤ r+2*Δ → r+(2*Δ+h) ≤ 2*M →
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let δ := Real.exp (-((A+1)*L))
    1 ≤ v → v ≤ w → 2*Δ*v ≤ M →
    Change M (r+2*Δ) w (by omega) t G₁ δ →
    Change M (2*Δ) v (by omega) t G₂ δ →
    Change M (2*Δ+h) v (by omega) t G₃ δ →
    Change M (r+(2*Δ+h)) w (by omega) t G₄ δ →
    0 ≤ η → Encoder M (2*Δ+h) v (by omega) E η →
    (narrow Main.data (2*Δ*v) w).has g (δ/80) →
    Extension M r (2*Δ) h w (by omega) (by omega)
      (linearPrice M (2*Δ) h v G₁ G₂ G₃ G₄ E g C L c) (η + Real.exp (-A*L)) := by
  obtain ⟨C,c,decode⟩ := projected_wide (A+1) B (by linarith)
  refine ⟨C,c,?_⟩
  intro M r Δ h w L g G₁ G₂ G₃ G₄ E η hL hb hA hΔ hu hs t v δ hv hvw hn c₁ c₂ c₃ c₄ hη child hf
  have hl : 1 ≤ L := by linarith
  have hd : 2 ≤ 2*Δ := by omega
  have hr : r+2*Δ ≤ 2*M := by omega
  have ht : 1 < t := parameter_gt hl hΔ
  have ht' := zero_lt_one.trans ht
  have hδ : 0 ≤ δ := (Real.exp_pos _).le
  have he : ((2*Δ*v:ℕ):ℝ) ≤ Real.exp (B*L) := (Nat.cast_le.mpr hn).trans hb
  let wt := fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖
  have a := Step.of_reach (weight:=wt) (RowRecursionLength.extension_entry (by omega) hr h w)
  have b := shift (by omega) hd hr h hδ c₁
  have f := (a.trans b).trans (prefix_step hl hb hA hΔ hu hs w)
  rw [zero_add] at f
  have dm := decode (by omega) hv hvw hl he hδ c₂ hf (r:=r) (h:=h) (W:=w)
  have ds : Step wt (packed (M:=M) (h:=h) (w:=w) (r:=r) (by omega : 1 ≤ 2*Δ) t v) (decoded t v)
      (G₂ + (RowRecursionBoundary.price M (2*Δ*v) (2*Δ) + (3*g+C*(2*Δ*v:ℕ)*L^c))) (δ+δ) := by
    obtain ⟨N,hx,hy,u,hc,e⟩ := dm.circuit
    refine ⟨N,hx,hy,u,hc,fun ψ => ?_⟩
    have eq := e (fun _ : Unit => ψ) (fun _ => 1)
    simp only [Fintype.sum_unique,one_smul] at eq
    exact eq.trans (mul_le_mul_of_nonneg_left (packed_norm hd hr ht' v ψ) (add_nonneg hδ hδ))
  have ins := Step.of_reach (weight:=wt) (RowRecursionInsert.insert hd hs hn ht w)
  have enc := RowRecursionChild.child_step hl hb hA hΔ hu hs w (add_nonneg hη hδ) child c₃
  have last := RowRecursionTail.tail_step (by omega) hs ht' c₄
  have tail := ((ds.trans ins).trans enc).trans last
  have q := f.trans ((clean_flag (by omega) t v).trans tail)
  apply extension_of_step hd hs
  obtain ⟨N,hx,hy,u,hc,e⟩ := q
  refine ⟨N,hx,hy,u,hc,fun ψ => (e ψ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  have hy := eight_errors (A:=A) hL
  dsimp only [δ] at *
  linarith only [hy,hδ]

end FourierSchur.RowRecursion

end
end

-- Row Halving Scale Tickets
section

/-! Combine digital tickets for a nonconstant D. Each item records the
actual key, the one-slot circuit, the accuracy statement, and the Billed
transcript of that circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (Ticket Table TableOK)
open QueryPhysical (squares squares_append Proposition71 Priced priced)
open InitSchedule (size)
open InitCapacity (factor)
variable {M r v L J b N H e p G g : ℕ} {A C δ : ℝ} {lib : QueryPhysical.Library}

abbrev Item (lib : QueryPhysical.Library) (p G : ℕ) (δ : ℝ) :=
  Σ D : ℕ, Ticket lib p D G δ

def key (t : Item lib p G δ) := (t.1,t.2.key)

theorem item_list {z : Requests}
    (h : ∀ D K j, (D,K,j) ∈ z → 0 < D ∧
      ∃ d, 0 < K ∧ K ≤ M ∧ 0 < j ∧ j ≤ d ∧ Proposition71 lib p M d D G δ) :
    ∃ t : List (Item lib p G δ), t.map key = z := by
  induction z with
  | nil => exact ⟨[],rfl⟩
  | cons a z ih =>
    obtain ⟨D,K,j⟩ := a
    obtain ⟨hd,d,hk,hK,hj,hj',hcomp⟩ := h D K j List.mem_cons_self
    obtain ⟨l,hl⟩ := RowRecursionPrice.tickets hcomp hd (q:=[(K,j)]) (by
      intro k i hi
      have he : (k,i) = (K,j) := List.mem_singleton.mp hi
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨hk,hK,hj,hj'⟩)
    obtain ⟨a,_,hk'⟩ := List.mem_map.mp (show (K,j) ∈ l.map Ticket.key by rw [hl]; simp)
    obtain ⟨ts,hz⟩ := ih (fun d k i hi => h d k i (List.mem_cons_of_mem _ hi))
    exact ⟨⟨D,a⟩::ts,by simp only [List.map_cons,key,hk',hz]⟩

theorem compile (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hL : 4 ≤ L) (hw : (b:ℝ)+1 ≤ factor A C * L) (he : size (base L r) J + M ≤ 2^b)
    {ts : List Table} (ht : List.Forall₂ (fun c t => TableOK H c.change t) (calls L M r v J) ts)
    (hc : ∀ c ∈ calls L M r v J, Proposition71 lib p M c.change.alphabet c.D G δ) :
    ∃ t : List (Item lib p G δ), t.map key = keys (calls L M r v J) ts := by
  have hv := valid h ha hL hw he
  obtain ⟨_,_,hq⟩ := ledger hv ht
  apply item_list (M:=M)
  intro D K j hj
  obtain ⟨c,hc',rfl,h₁,h₂,h₃,h₄⟩ := hq D K j hj
  have hr := (hv c hc').2.2.2.1
  have hp := (data h).2.2.1
  exact ⟨by omega,_,h₁,h₂,h₃,h₄,hc c hc'⟩

theorem accumulated (l : List (Item lib p G δ)) :
    (l.map fun a => a.2.ordinary).sum ≤ mass (l.map key)*G ∧
    squares (l.flatMap fun a => a.2.calls) ≤ mass (l.map key)*G ∧
    (l.map fun a => a.2.aux).sum ≤ mass (l.map key)*G ∧
    ∀ R, Priced lib R → (l.map fun a => a.2.code.length).sum ≤ mass (l.map key)*G*(1+R) := by
  induction l with
  | nil => simp [squares,mass,QueryPhysical.work]
  | cons a l ih =>
    have he : mass ((a::l).map key) = a.2.key.1 + mass (l.map key) := by
      simp only [List.map_cons,mass,QueryPhysical.work,List.sum_cons,key]
    rw [he,add_mul,List.flatMap_cons,squares_append,List.map_cons,List.sum_cons,
      List.map_cons,List.sum_cons]
    refine ⟨Nat.add_le_add a.2.gate_le ih.1,Nat.add_le_add a.2.mass_le ih.2.1,
      Nat.add_le_add a.2.aux_le ih.2.2.1,?_⟩
    intro R hR
    rw [List.map_cons,List.sum_cons,add_mul]
    refine Nat.add_le_add ?_ (ih.2.2.2 R hR)
    rw [mul_add,mul_one]
    exact (priced hR a.2.charges).trans (Nat.add_le_add a.2.gate_le
      (Nat.mul_le_mul_right _ a.2.mass_le))

/-- The exact slots, ignoring none of the uncomputations, satisfy (5.4)
with denominator r, including the terminal invocation of Algorithm 5.2. -/
theorem tensor_budget (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hL : 4 ≤ L) (hw : (b:ℝ)+1 ≤ factor A C * L) (he : size (base L r) J + M ≤ 2^b)
    (hj : J ≤ b) {ts : List Table}
    (ht : List.Forall₂ (fun c t => TableOK H c.change t) (calls L M r v J) ts)
    (hH : H ≤ (dilation A C * L)^e) (hG : G ≤ (dilation A C * L)^g)
    (l : List (Item lib p G δ)) (hl : l.map key = keys (calls L M r v J) ts) :
    let N := dilation A C * L
    l.length ≤ M*N^(6+e) ∧
    (l.map fun a => a.2.ordinary).sum ≤ M*N^(6+e+g) ∧
    squares (l.flatMap fun a => a.2.calls) ≤ M*N^(6+e+g) ∧
    (∀ x : ℕ, x ∈ l.flatMap (fun a => a.2.calls) → (x:ℝ) ≤ ((M:ℝ)/r)*(N:ℝ)^g) ∧
    (l.map fun a => a.2.aux).sum ≤ M*N^(6+e+g) ∧
    (∀ R, Priced lib R → (l.map fun a => a.2.code.length).sum ≤ M*N^(6+e+g)*(1+R)) := by
  intro N
  obtain ⟨hn,hq,hm⟩ := all_requests h ha hL hw he hj ht hH
  rw [← hl,List.length_map] at hn
  rw [← hl] at hq hm
  have hc : mass (l.map key)*G ≤ M*N^(6+e+g) :=
    (Nat.mul_le_mul hq hG).trans_eq (by rw [pow_add N (6+e) g,mul_assoc])
  obtain ⟨hb,hs,hx,hr⟩ := accumulated l
  refine ⟨hn.trans hq,hb.trans hc,hs.trans hc,?_,hx.trans hc,
    fun R hR => (hr R hR).trans (Nat.mul_le_mul_right _ hc)⟩
  intro x hmem
  obtain ⟨a,ha,hx'⟩ := List.mem_flatMap.mp hmem
  have hm' := (hm a.1 a.2.key.1 a.2.key.2 (List.mem_map.mpr ⟨a,ha,rfl⟩)).2.2.2.2.2
  have hpr : 0 < (r:ℝ) := Nat.cast_pos.mpr (by have := (data h).2.2.1; omega)
  have hmr : 1 ≤ (M:ℝ)/r := (one_le_div hpr).mpr (Nat.cast_le.mpr h.site)
  exact (a.2.size_le x hx').trans (mul_le_mul (max_le hmr hm')
    (by exact_mod_cast hG : (G:ℝ) ≤ (N:ℝ)^g) (by positivity) (by positivity))

end FourierSchur.RowHalvingScale

end
end

-- Recursion Node Budget
section

/-! Match site-by-site local gate and tensor receipts to the actual
Algorithm 5.1 schedule, applying (5.4) with the correct denominator.
Local physical receipts are still required. No geometric bounds or
contracting Fourier budgets are assumed of these receipts. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.RecursionNode
open Recursion
variable {L m W P : ℕ} {q : Site} {x : Chunk} {xs : List Chunk}

structure Receipt (m P : ℕ) (q : Site) (x : Chunk) : Prop where
  cap : x.cap = q.cap m
  denom : x.D = q.divisor m
  mass : (x.tensors.map (· ^ 2)).sum ≤ x.cap * P
  work : x.gates ≤ x.cap * P
  bound : ∀ a ∈ x.tensors, (a : ℝ) ≤ max 1 ((x.cap : ℝ)/x.D)*P

theorem Receipt.good (h : Receipt m P q x) (hv : q.Valid L m W) :
    Good m W P x := by
  obtain ⟨hd,hs,hw,ha,_⟩ := geometry q hv
  rw [← h.cap,← h.denom] at hw ha
  exact ⟨hd.trans_eq h.denom.symm,h.cap.le.trans hs,hw,ha,h.mass,h.work,h.bound⟩

theorem receipts {qs : List Site} (h : List.Forall₂ (Receipt m P) qs xs)
    (hv : ∀ a ∈ qs, Site.Valid L m W a) :
    (∀ y ∈ xs, Good m W P y) ∧ (xs.map Chunk.cap).sum = load m qs := by
  induction h with
  | nil => simp [load]
  | @cons q x qs xs h _ ih =>
    obtain ⟨hg,he⟩ := ih (fun a ha => hv a (List.mem_cons_of_mem _ ha))
    constructor
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact h.good (hv _ List.mem_cons_self)
      · exact hg y hy
    · rw [List.map_cons,List.sum_cons,h.cap,he]
      rfl

def multiplier (L P : ℕ) := 2 * (factor L : ℝ) * P

theorem compose (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (h : List.Forall₂ (Receipt m P) (program L m W) xs) :
    ∃ D : Node m W (multiplier L P),
      List.ofFn D.d = capacities L m W ∧ List.ofFn D.a = xs.flatMap Chunk.tensors ∧
      (xs.map Chunk.gates).sum ≤ 2*factor L*P*m := by
  obtain ⟨hv,ha⟩ := schedule (by omega : 4 ≤ L) hw hw' hm
  obtain ⟨hg,he⟩ := receipts h hv
  have hf : 1 ≤ factor L := Nat.mul_pos (by decide) (Nat.pow_pos (by omega : 0 < L))
  exact tensor_node (capacities L m W) xs (hw.trans hw') hw hf
    (fun c hc => ((valid_children hL hw hw' hm).1 c hc).1)
    (fourier_contraction hL hw hw' hm).2 hg (he.le.trans ha)

/-- Segment the tensor-power requests and charge all four full Fourier
calls per nontrivial segment against this very same node. -/
theorem full_cost (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (h : List.Forall₂ (Receipt m P) (program L m W) xs) :
    let B := multiplier L P
    ∃ D : Node m W B, List.ofFn D.d = capacities L m W ∧
      List.ofFn D.a = xs.flatMap Chunk.tensors ∧
      ∀ p X : ℝ, ∀ g : ℕ → ℕ → ℝ,
        let z := tensorRows (segmentSize (radius m W) X) (xs.flatMap Chunk.tensors)
        ((xs.map Chunk.gates).sum : ℝ) + invoice g (fourierChildren L m W) +
          (z.map (reserve B p g)).sum ≤ D.work p X + D.children X g := by
  intro B
  obtain ⟨D,hd,ha,hg⟩ := compose hL hw hw' hm h
  refine ⟨D,hd,ha,?_⟩
  intro p X g z
  have hc : ((xs.map Chunk.gates).sum : ℝ) ≤ m * B := by
    rw [mul_comm]
    unfold B multiplier
    exact_mod_cast hg
  rw [← node_bill D p X g hd ha]
  exact add_le_add (add_le_add hc le_rfl) le_rfl

theorem multiplier_le (hL : 100 ≤ L) {e : ℕ} (hp : P ≤ L^e) :
    multiplier L P ≤ (L : ℝ)^(5+e) := by
  have hc : 2*5185 ≤ L^3 := (by decide : 2*5185 ≤ 100^3).trans (Nat.pow_le_pow_left hL _)
  unfold multiplier factor
  have hx : 2*(5185*L^2)*P ≤ L^(5+e) := calc
    _ = (2*5185)*L^2*P := by ring
    _ ≤ L^3*L^2*L^e := Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) hp
    _ = _ := by rw [pow_add]; ring
  exact_mod_cast hx

end FourierSchur.RecursionNode

end
end

-- Recursion Node Scale
section

/-! Global precision of Section 2. Bound the number of actual sites
and the total error of one contribution per site. The estimate includes
the small branch and the signed conversions along either child. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.RecursionNode
variable {L n m W : ℕ} {ε : ℝ}

theorem size_of_precision (hn : 1 ≤ n) (hm : m ≤ n) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hl : Real.log (2*n/ε) ≤ L) : (m:ℝ) ≤ Real.exp L ∧ m ≤ 4^L := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx : (m:ℝ) ≤ Real.exp L := by
    calc
      _ ≤ (n:ℝ) := by exact_mod_cast hm
      _ ≤ 2*n/ε := (le_div_iff₀ he).mpr (by nlinarith)
      _ ≤ _ := (Real.log_le_iff_le_exp (by positivity)).mp hl
  refine ⟨hx,?_⟩
  have hh : Real.exp L ≤ (4:ℝ)^L := by
    rw [← mul_one (L:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  exact_mod_cast hx.trans hh

theorem count_sites (hL : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) :
    (program L m W).length ≤ factor L * m := by
  obtain ⟨hs,hh⟩ := schedule hL hw hw' hm
  refine le_trans ?_ hh
  generalize program L m W = qs at hs ⊢
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have h := (geometry q (hs q List.mem_cons_self)).2.2.2.2
    have hy := ih (fun x hx => hs _ (List.mem_cons_of_mem q hx))
    change qs.length + 1 ≤ q.cap m + load m qs
    omega

theorem error_sum (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (he : (m:ℝ) ≤ Real.exp L) (A : ℝ) :
    (program L m W).length * Real.exp (-(A+4)*(L:ℝ)) ≤ Real.exp (-A*L) := by
  have hx : (L:ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hc : (5185:ℝ) ≤ Real.exp L := by
    have hi : 13 ≤ L := by omega
    calc
      _ ≤ (2:ℝ)^13 := by norm_num
      _ ≤ (Real.exp 1)^13 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul,Real.exp_le_exp]
        norm_num
        exact_mod_cast hi
  have ht : ((program L m W).length : ℝ) ≤ Real.exp (4*L) := by
    have h := count_sites (by omega : 4 ≤ L) hw hw' hm
    unfold factor at h
    calc
      _ ≤ 5185 * (L:ℝ)^2 * m := by exact_mod_cast h
      _ ≤ Real.exp L * (Real.exp L)^2 * Real.exp L :=
        mul_le_mul (mul_le_mul hc (pow_le_pow_left₀ (by positivity) hx _) (by positivity)
          (by positivity)) he (by positivity) (by positivity)
      _ = Real.exp L ^ 4 := by ring
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  refine (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end FourierSchur.RecursionNode

end
end

-- Interaction Layer Ledger Sector
section

/-! Compile each positive sector on the prescribed common script.  The
physical witness for each has both its own ordinary-gate bound and its
list of device charges at the prescribed precision. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLedger
open InteractionLayerLength
open PrefixCoordinates QuerySegmentsLayer QuerySegmentsSession QuerySegmentsBank
open QuerySegmentsTargets QueryPulseThreshold QueryPhysical QueryPulse
open PhaseLogCalls (Query Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)
open TwoGroupsCoherent (family)
open QuerySegmentsRotation (source)
open QueryCapacityPack (embed real_encoding)
open InteractionLayerPrice (peak)
variable {k d w M D L r G R t n p : ℕ} {A δ h : ℝ} {lib : Library} {X : Type}
variable [Nonempty (Fin d)]

theorem sector_session (ha : 0 ≤ A) (hl : threshold (A+4+6) 1 r ≤ L)
    (hk : 0 < k) (hkM : k ≤ M) (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hb : Bank lib (callBits L (A+4+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hR : R ≤ L^t)
    (hi : Inside (-1) (program n p (-1))) :
    ∃ ys : Query → Layers Unit k d w L r (A+4),
      (∀ q ∈ program n p (-1), WellFormed (carrier k d) X D L r (A+4) (ys q)) ∧
      ((∀ q ∈ program n p (-1), QuerySegmentsSession.Priced (carrier k d) X M D L r t (A+4) (ys q)) →
        ∀ x : X → QuerySegmentsTargets.Coeff Unit k d, (∀ i, energy (x i) ≤ 1) →
        (∀ i j a, w < Tableaux.width a.1.val → x i j a = 0) →
        InteractionLayerPrice.Paid lib (fun i => start (x i))
          (fun i => stop ((program n p (-1)).map (scale (-h))) (x i))
          (bill M L r t A (program n p (-1)))
        (bill M L r t A (program n p (-1))) (peak M D G)
          ((program n p (-1)).length * Real.exp (-(A+4)*L))) := by
  obtain ⟨ys,hy,he⟩ := InteractionLayerPrice.Pulses.narrow_run (X:=X) (carrier k d)
    (by linarith : 0 ≤ A+4) hl hk hkM hM hMD hw hD (fun _ => h) (fun _ => hh)
    hb hδ ht hG hR (real_encoding d (source k) tag_injective) _ hi
  refine ⟨ys,hy,?_⟩
  intro hp x hx hv
  have hnorm : QuerySegmentsFlags.normalized (carrier k d) (fun i => data (fun _ => 0) (x i)) := by
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [data_norm,one_pow]
    exact hx i
  exact he hp _ hnorm
    (QueryNarrow.all_queries (fun _ => h) (fun _ => ⟨hh.1,hh.2.1⟩) n p x hv)

theorem sectors (ha : 0 ≤ A) (hl : threshold (A+4+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hb : Bank lib (callBits L (A+4+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+4+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hR : R ≤ L^t)
    (hi : Inside (-1) (program n p (-1))) :
    ∃ ys : InteractionLayerLength.Schedule M d w L r A, Valid D (program n p (-1)) ys ∧
    (InteractionLayerLength.Paid D t (program n p (-1)) ys → ∀ k : Fin (M+1), 0 < k.val →
      InteractionLayerPrice.Paid lib (fun x : UnitInput M d w => small k.val (encoded 1 (extend x.val) k))
        (fun x => small k.val (applied ((program n p (-1)).map (scale (-h))) (extend x.val) k))
        (bill M L r t A (program n p (-1)))
        (bill M L r t A (program n p (-1))) (peak M D G)
        ((program n p (-1)).length * Real.exp (-(A+4)*L))) := by
  have all (k : Fin (M+1)) (hk : 0 < k.val) :=
    sector_session (X:=UnitInput M d w) ha hl hk (Nat.le_of_lt_succ k.isLt)
      hM hMD hw hD hh hb hδ ht hG hR hi
  choose! ys hy using all
  refine ⟨ys,fun k hk => (hy k hk).1,?_⟩
  intro hp k hk
  have u := (hy k hk).2 (hp k hk) (part k) (part_norm k) (part_width k)
  simp only [part_start,part_stop k hk] at u
  exact u

end FourierSchur.InteractionLayerLedger

end
end

-- Interaction Layer Ledger Clock
section

/-! Use one grid for all positive lengths, charging a common batch at
each clock tick. The input need only have narrow support in each length.
No physical routing assumption enters the construction of this grid. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FourierSchur.InteractionLayerLedger
open InteractionLayerShare (Positive FullFamily)
open QuerySegmentsLayer (Full)
open QueryPulseThreshold (pulseDegree threshold)
open PrefixCoordinates (op)
open TwoGroupsCoherent (family)

variable {X : Type} {M D d w L r : ℕ} {A h : ℝ}

def digits (L r : ℕ) (A : ℝ) := QuerySegmentsLayer.bits L 2 r (A+6) (1+1)

def cycles (L r : ℕ) (A : ℝ) := L ^ pulseDegree (A+6) 1 r

def err (L : ℕ) (A : ℝ) := 2 * Real.exp (-(A+6+1)*L)

def Aligned (D w L r : ℕ) (A : ℝ) (x y : FullFamily M d X) :=
  Path (fun u v : FullFamily M d X =>
    ∀ k, Row D w (digits L r A) (cycles L r A) (err L A) (u k) (v k)) (L^6) x y

def evolveAll [Nonempty (Fin d)] (h : ℝ) (x : FullFamily M d X) : FullFamily M d X :=
  fun k i => op k.val.val d (family k.val.val d h) (x k i)

theorem align [Nonempty (Fin d)] (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hd : 0 < d) (hdD : d ≤ D) (hMD : M ≤ D^2) (hw : w ≤ D)
    (hM : (M:ℝ) ≤ Real.exp L) (hD : (D:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (v : FullFamily M d X) (hv : ∀ k i, QueryNarrow.Supported w (v k i)) :
    Aligned D w L r A v (evolveAll h v) := by
  apply Path.together (V:=fun k : Positive M => X → Full k.val.val d)
    (R:=fun k => Row D w (digits L r A) (cycles L r A) (err L A))
  intro k
  have hk : k.val.val ≤ M := Nat.le_of_lt_succ k.val.isLt
  exact grid hA hL k.property hd hdD (hk.trans hMD) hw ((Nat.cast_le.mpr hk).trans hM)
    hD hh (v k) (hv k)

end FourierSchur.InteractionLayerLedger

end
end

-- Interaction Layer Ledger Wave
section

/-! Complex conjugation and the common inverse flag act on the entire
coherent direct sum. In particular we conjugate the vacuum amplitude too. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open scoped ComplexConjugate
namespace FourierSchur.InteractionLayerLedger
open Model InteractionLayerShare QuerySegmentsConjugate
open QueryCapacityPack (bar_ket bar_sum)
open QuerySegmentsFlags PrefixCoordinates
open QueryPhysical (Library)
open InteractionLayerPrice (Paid)
open ShuffleLift (slot slot_block)
open PhaseLogCalls (Query)
open TwoGroupsCoherent (family)

variable {X : Type} {M d n m t B F : ℕ} {H δ : ℝ} {lib : Library}

def wave (hd : 1 ≤ d) (a : X → ℂ) (x : FullFamily M d X) :=
  collect a (stacked hd x)

theorem bar_slot (e : Model.Layout n m t) (r : Bits t) (x : Space m) :
    bar (slot e r x) = slot e r (bar x) := by
  apply (Model.split e).injective
  apply PiLp.ext
  intro z
  rw [split_bar,slot_block,slot_block]
  split
  · rfl
  · exact bar_zero

theorem bar_box (hd : 1 ≤ d) (k : Positive M) (v : QuerySegmentsLayer.Full k.val.val d) :
    bar (fullBox hd k v) = fullBox hd k (bar v) := by
  simp only [fullBox,bar_sum,bar_smul,bar_ket,bar_apply]

theorem bar_wave (hd : 1 ≤ d) (a : X → ℂ) (x : FullFamily M d X) (i : X) :
    bar (wave hd a x i) = wave hd (fun b => conj (a b)) (fun k b => bar (x k b)) i := by
  simp only [wave,collect,SchurControl.store,bar_sum,bar_slot]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : 0 < k.val
  · simp only [InteractionLayerShare.insert,dif_pos h,stacked,bar_box]
  · simp only [InteractionLayerShare.insert,dif_neg h,bar_smul,bar_ket]

theorem wave_norm (hd : 2 ≤ d) (a : X → ℂ) {x y : FullFamily M d X}
    (h : ∀ k i, ‖y k i‖ = ‖x k i‖) (i : X) :
    ‖wave (by omega : 1 ≤ d) a y i‖ ≤ ‖wave (by omega : 1 ≤ d) a x i‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [wave,wave,collect,collect,SchurControl.energy _ (SmallCycleControl.off_injective M),
    SchurControl.energy _ (SmallCycleControl.off_injective M)]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : 0 < k.val
  · simp only [InteractionLayerShare.insert,dif_pos hk,stacked,fullBox_norm hd,h,le_refl]
  · rw [InteractionLayerShare.insert,InteractionLayerShare.insert,dif_neg hk,dif_neg hk]

def reflect (b : Bool) (a : X → ℂ) := if b then fun i => conj (a i) else a

theorem reflected (hd : 1 ≤ d) (b : Bool) (a : X → ℂ) (x y : FullFamily M d X)
    (h : Paid lib (wave hd (reflect b a) (fun k i => mirror b (x k i)))
      (wave hd (reflect b a) (fun k i => mirror b (y k i))) B F H δ) :
    Paid lib (wave hd a x) (wave hd a y) B F H δ := by
  cases b
  · exact h
  · have hc := h.conjugated
    simp only [reflect,mirror,if_true,bar_wave,bar_twice,starRingEnd_apply,star_star] at hc
    exact hc

variable [Nonempty (Fin d)]

def action (q : Query) (x : FullFamily M d X) : FullFamily M d X :=
  fun k i => op k.val.val d (PhaseLogCalls.gate (family k.val.val d) q) (x k i)

def before (q : Query) (x : FullFamily M d X) : FullFamily M d X :=
  fun k i => start q (family k.val.val d) (x k i)

theorem action_norm (q : Query) (hq : q.parameter ≤ 0) (x : FullFamily M d X)
    (k : Positive M) (i : X) : ‖action q x k i‖ = ‖x k i‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (gate_unit _ _ q hq) _

theorem before_norm (hd : 2 ≤ d) (q : Query) (hq : q.parameter ≤ 0) (x : FullFamily M d X)
    (a : X → ℂ) (i : X) :
    ‖wave (by omega : 1 ≤ d) (reflect q.conjugate a) (before q x) i‖ ≤
      ‖wave (by omega : 1 ≤ d) a x i‖ := by
  let v := if q.inverse then action q x else x
  have hh := wave_norm hd a (x:=x) (y:=v) (by
    intro k i
    unfold v
    split
    · exact action_norm q hq x k i
    · rfl) i
  have e : before q x = fun k j => mirror q.conjugate (v k j) := by
    funext k j
    simp only [before,start,v]
    split <;> rfl
  rw [e]
  cases q.conjugate
  · exact hh
  · simp only [reflect,mirror,if_true,← bar_wave,bar_norm]
    exact hh

theorem orientation (hd : 1 ≤ d) (q : Query) (a : X → ℂ) (x : FullFamily M d X)
    (h : Paid lib (wave hd (reflect q.conjugate a) (before q x))
      (wave hd (reflect q.conjugate a) (fun k i =>
        op k.val.val d (family k.val.val d q.parameter) (before q x k i))) B F H δ) :
    Paid lib (wave hd a x) (wave hd a (action q x)) B F H δ := by
  have e : before q x = fun k i => mirror q.conjugate
      (if q.inverse then action q x k i else x k i) := rfl
  have f : (fun (k : Positive M) i => op k.val.val d (family k.val.val d q.parameter) (before q x k i)) =
      fun k i => mirror q.conjugate (if q.inverse then x k i else action q x k i) := by
    funext k i
    exact gate_start q _ (family_unitary _ _ _) _
  rw [f,e] at h
  cases hb : q.inverse
  · simp only [hb,Bool.false_eq_true,if_false] at h
    exact reflected hd q.conjugate a x (action q x) h
  · simp only [hb,if_true] at h
    exact (reflected hd q.conjugate a (action q x) x h).symm

end FourierSchur.InteractionLayerLedger

end
end

-- Interaction Layer Share Error
section

/-! Convert simultaneous relative errors for positive-length pulse
rows to a single absolute error. No number-of-lengths factor enters. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model QueryPhysical QueryCapacity
open SchurControl (energy)
open SmallCycleControl (off_injective)
open InteractionLayerPrice (Paid peak)
open QuerySegmentsBank (Bank)
variable {n m p D M d g W : ℕ} {X : Type} {δ ε : ℝ}
  {u v : X × Positive M → Space n}

theorem collect_mass (a : X → ℂ) (u : X × Positive M → Space n) (i : X) :
    ∑ k : Positive M, ‖u (i,k)‖^2 ≤ ‖collect a u i‖^2 := by
  rw [collect,energy _ (off_injective M),
    ← Fintype.sum_subtype_add_sum_subtype (fun k : Fin (M+1) => 0 < k.val)]
  refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact le_of_eq (Finset.sum_congr rfl fun k _ => by rw [insert,dif_pos k.property])

theorem Path.proportional (he : 0 ≤ ε) (hn : ∀ i, ‖v i‖ ≤ ‖u i‖)
    (h : ∀ i, ‖u i-v i‖ ≤ ε*‖u i‖) : Path p D M d X u v 0 0 ε := by
  refine .loss he hn ?_
  intro a hx i
  have ht := (collect_mass a u i).trans (pow_le_pow_left₀ (norm_nonneg _) (hx i) 2)
  rw [one_pow] at ht
  refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg ε) ht)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h _) _

theorem Path.relative (hd : 2 ≤ d) {x y : FullFamily M d X}
    (he : 0 ≤ ε) (hn : ∀ k i, ‖y k i‖ ≤ ‖x k i‖)
    (h : ∀ k i, ‖x k i-y k i‖ ≤ ε*‖x k i‖) :
    Path p D M d X (stacked (by omega) x) (stacked (by omega) y) 0 0 ε := by
  refine .proportional he ?_ ?_
  · rintro ⟨i,k⟩
    rw [stacked,stacked,fullBox_norm hd,fullBox_norm hd]
    exact hn k i
  · rintro ⟨i,k⟩
    rw [stacked,stacked,fullBox_dist hd,fullBox_norm hd]
    exact h k i

theorem Path.same (u : X × Positive M → Space n) : Path p D M d X u u 0 0 0 :=
  .proportional le_rfl (fun _ => le_rfl) (fun _ => by simp)

theorem Path.pulse {v : X × Positive M → Space n} {sizes : Finset ℕ}
    (hM : 0 < M) (hs : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    (h : Schedule p D (requests M sizes) u v) :
    Path p D M d X u v 0 (capBill M) 0 :=
  (Path.query (request_sizes hM hj) h).mono le_rfl (requests_bill M hs) le_rfl

theorem Path.layout {x y : X × Positive M → Space n}
    (hM : 0 < M) (h : InteractionLayerPrice.Plan p M d D g x y) :
    Path p D M d X x y (gateCost M g + gateCost M g) (capBill M) 0 := by
  obtain ⟨_,_,u,v,hs,hj,hx,hy,hz⟩ := h
  have f : Path p D M d X x u _ 0 0 := .wire hx
  have b : Path p D M d X v y _ 0 0 := .wire hy.symm
  simpa only [add_zero,zero_add] using (f.trans (.pulse hM hs hj hz)).trans b

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Share Sizes
section

/-! The bank sizes at a fixed alphabet depth are independent of the
number of sites and of the active row. Their union over all lengths
still has cardinality at most two, including non-power-of-two d. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Finset QueryKey QueryCutLevel
variable {d e k j : ℕ}

def sizes (d e : ℕ) : Finset ℕ := univ.image (fun i : Fin d => (interval e i).card)

theorem size_gap (e : ℕ) (i j : Fin d) : (interval e i).card ≤ (interval e j).card + 1 := by
  induction e with
  | zero =>
    rw [interval_card,interval_card]
    change d-0 ≤ d-0+1
    omega
  | succ e ih =>
    have hi := window_bound e i
    have hj := window_bound e j
    rw [interval_card,interval_card] at ih
    rw [interval_card,interval_card,window_step,window_step,QueryCutLevel.step,QueryCutLevel.step]
    split_ifs <;> dsimp only <;> omega

theorem sizes_card (d e : ℕ) : (sizes d e).card ≤ 2 := by
  by_cases h : (sizes d e).Nonempty
  · let a := (sizes d e).min' h
    have ha : a ∈ sizes d e := min'_mem _ _
    obtain ⟨j,_,hj⟩ := mem_image.mp ha
    have hs : sizes d e ⊆ {a,a+1} := by
      intro t ht
      have hl : a ≤ t := min'_le _ _ ht
      obtain ⟨i,_,hi⟩ := mem_image.mp ht
      have hh := size_gap e i j
      rw [hi,hj] at hh
      rw [mem_insert,mem_singleton]
      omega
    exact (card_le_card hs).trans (by simp)
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    omega

theorem sizes_bound (d e : ℕ) : ∀ j ∈ sizes d e, 0 < j ∧ j ≤ d := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  have hi := window_bound e i
  rw [interval_card]
  omega

theorem root_size (hd : 0 < d) : d ∈ sizes d 0 := by
  refine mem_image.mpr ⟨⟨0,hd⟩,mem_univ _,?_⟩
  rw [interval_card]
  rfl

theorem live_sizes {xs : List (QueryCutLevelRows.Strip k d)} (hx : Level e xs) :
    ∀ x ∈ xs, x.1.I.card ∈ sizes d e := by
  intro x hx'
  obtain ⟨h,he⟩ := hx.cells x hx'
  obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < x.1.I.card)
  exact mem_image.mpr ⟨j,mem_univ _,congrArg Finset.card (he j hj).symm⟩

open QuerySegmentsLayer (Full)
open QuerySegmentsRows (Stage turn cut Allowed)
open QuerySegmentsRotation (source)
open QueryFlow ElementaryFixed
open InteractionLayerLedger (Tick)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {D w m M : ℕ} {X : Type}

def usesDepth (D e : ℕ) (s : Stage k d) :=
  (e = 0 ∧ ∃ b H, s = turn b H ∧ ∀ i, QueryRotation.Routed (source k) (Nat.clog 2 k)
    (QueryCapacity.zone k b) Prod.fst ((D:ℝ):ℂ)⁻¹ (H i)) ∨
  ∃ xs, s = cut D xs ∧ QueryCutLevelRows.Cuts xs ∧ Level e xs

theorem depth_of_allowed {s : Stage k d} (h : Allowed D s) :
    ∃ e ≤ Nat.clog 2 d, usesDepth D e s := by
  rcases h with h|⟨xs,he,hx⟩
  · exact ⟨0,Nat.zero_le _,Or.inl ⟨rfl,h⟩⟩
  · obtain ⟨e,hb,hl⟩ := hx.2.1
    exact ⟨e,hb,Or.inr ⟨xs,he,hx,hl⟩⟩

def depthTick (D w m e : ℕ) (x y : X → Full k d) : Prop :=
  x = y ∨ ∃ (s : Stage k d) (_ : usesDepth D e s)
      (hi : ∀ i, Preserves (s.T w) (s.H i)) (ha : ∀ i, TransportAdjoint.Adj (s.H i) (s.H i))
      (i : Fin s.q) (t : W m) (_ : |val t| ≤ 1) (u : X → Sector (s.T w)),
    x = (fun a => embed (source k) (s.T w) (u a)) ∧
    y = (fun a => embed (source k) (s.T w) ((pulses s.H hi ha).P i (val t) (u a)))

theorem depth_of_tick {x y : X → Full k d} (h : Tick D w m x y) :
    ∃ e ≤ Nat.clog 2 d, depthTick D w m e x y := by
  rcases h with h|⟨s,hs,he⟩
  · exact ⟨0,Nat.zero_le _,Or.inl h⟩
  · obtain ⟨e,hb,hz⟩ := depth_of_allowed (D:=D) hs
    exact ⟨e,hb,Or.inr ⟨s,hz,he⟩⟩

theorem by_depth {x y : FullFamily M d X}
    (h : ∀ k, Tick D w m (x k) (y k)) :
    ∃ z : ℕ → FullFamily M d X, z 0 = x ∧ z (Nat.clog 2 d+1) = y ∧
      ∀ e k, depthTick D w m e (z e k) (z (e+1) k) := by
  choose r hr ht using fun k => depth_of_tick (D:=D) (h k)
  let z : ℕ → FullFamily M d X := fun e k => if r k < e then y k else x k
  refine ⟨z,by funext k; simp [z],?_,?_⟩
  · funext k
    exact if_pos (Nat.lt_succ_of_le (hr k))
  intro e k
  rcases lt_trichotomy (r k) e with hk|hk|hk
  · exact Or.inl ((if_pos hk).trans (if_pos (hk.trans (Nat.lt_succ_self _))).symm)
  · subst e
    simp only [z,lt_self_iff_false,if_false,Nat.lt_succ_self,if_true]
    exact ht k
  · exact Or.inl ((if_neg (not_lt.mpr hk.le)).trans
      (if_neg (not_lt.mpr (Nat.succ_le_of_lt hk))).symm)

end FourierSchur.InteractionLayerShare

end
end

-- Interaction Layer Dynamic Letters
section

/-! Bounds for interval arithmetic and the clock multiplexer. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.InteractionLayerDynamic
open QueryKey (keyBits bits)
open QueryPulseThreshold (threshold base digits)
open InteractionLayerRoute (chipFee pieceFee digitFee differenceCost testCost downFee)
open BitCircuit
variable {M H d p K N m j L t r : ℕ} {A : ℝ}

theorem interval_room (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) :
    Room M (keyBits (2*M) d) (4*L^t) := by
  have hm' := (digits hL (by simpa using hm : (M:ℝ) ≤ Real.exp (1*L))).1
  have hd' := (digits hL (by simpa using hd : (d:ℝ) ≤ Real.exp (1*L))).1
  have hu : Nat.clog 2 (2*M+1) ≤ Nat.clog 2 M+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have := Nat.le_pow_clog (by decide : 1 < 2) M
    omega
  have hl := (base hL).1
  have hs := (by decide : 16 ≤ 4^2).trans (Nat.pow_le_pow_left hl 2)
  have hq := Nat.pow_le_pow_right (by omega : 0 < L) ht
  refine ⟨hM,?_,by omega⟩
  unfold keyBits bits
  omega

variable (h : Room M (keyBits (2*M) d) H)
include h

theorem Room.letters : bits d + 1 ≤ H ∧ Nat.clog 2 d ≤ H ∧ Nat.clog 2 (d+1) ≤ H := by
  have hc : Nat.clog 2 (d+1) ≤ Nat.clog 2 d + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have := Nat.le_pow_clog (by decide : 1 < 2) d
    have : 0 < 2^Nat.clog 2 d := by positivity
    omega
  have ht := h.key
  unfold keyBits bits at ht
  unfold bits
  omega

theorem Room.keywork (hm : m ≤ Nat.clog 2 d) :
    2*M*QueryKey.rate (2*M) d m ≤ 200*(M*H^3) := by
  have hs : QueryKey.size (2*M) d ≤ H := by
    have ha := h.key
    unfold keyBits bits at ha
    unfold QueryKey.size
    omega
  exact (Nat.mul_le_mul_left _ ((QueryKey.rate_le _ _ _ hm).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 3)))).trans_eq (by ring)

theorem Room.ops :
    testCost d+2 ≤ 60*H^3 ∧ downFee d ≤ 60*H^3 := by
  have he := h.letters.1
  have h₁ := Nat.pow_le_pow_left he 3
  have h₂ := (Nat.pow_le_pow_left he 2).trans
    (Nat.pow_le_pow_right h.scale (by decide : 2 ≤ 3))
  have h₃ : H ≤ H^3 := Nat.le_self_pow (by decide) _
  unfold testCost downFee differenceCost
  omega

theorem Room.chips (hp : p ≤ H) (hj : j ≤ d)
    (hN : N ≤ 4*M) (hK : N*K ≤ 4*M) :
    N*chipFee p K j ≤ 320*(M*H^3) := by
  have hw : width (ElementaryFixed.W p) ≤ 6*H := by
    change 2*p+4 ≤ _
    have := h.scale
    omega
  have hi := (Nat.clog_mono_right 2 hj).trans h.letters.2.1
  have hl := h.scale
  have hs : H ≤ H^3 := Nat.le_self_pow (by decide) _
  have h₁ : N*(4+width (ElementaryFixed.W p)*3) ≤ 88*(M*H^3) :=
    (Nat.mul_le_mul hN (by omega : 4+width (ElementaryFixed.W p)*3 ≤ 22*H^3)).trans_eq (by ring)
  have h₂ : N*K*(4+2*pieceFee j) ≤ 208*(M*H^3) := by
    have hm : 4+2*pieceFee j ≤ 52*H^3 := by
      change 4+2*(1+(9*Nat.clog 2 j+9+2)+Nat.clog 2 j*3) ≤ _
      omega
    exact (Nat.mul_le_mul hK hm).trans_eq (by ring)
  rw [show N*chipFee p K j = N*(4+width (ElementaryFixed.W p)*3) +
    N*K*(4+2*pieceFee j) from by unfold chipFee; ring]
  omega

end FourierSchur.InteractionLayerDynamic

end
end

-- Interaction Layer Dynamic Price
section

/-! Sum the true costs over the dyadic capacity buckets. The number of
coherent branches and the cardinality of the time alphabet do not enter. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.InteractionLayerDynamic
open QueryCapacity (buckets bucket_card)
open BitCircuit
open ElementaryFixed (W)
open QueryPulseThreshold (base threshold digits)
variable {M p d w H L t r : ℕ} {A : ℝ}

theorem charge_bound (h : Room M w H) (hp : p ≤ H)
    (hd : Nat.clog 2 d ≤ 8*H) (K : ℕ) :
    charge p M d w K (4*M/K) ≤ 31000000000000*(M*H^3) := by
  have hw : width (W p) ≤ 8*H := by
    change 2*p+4 ≤ 8*H
    have := h.scale
    omega
  have ht := h.search (Nat.div_le_self (4*M) K) hw
  have hg := (h.table (Nat.div_le_self (4*M) K) (Nat.div_mul_le_self _ _)
    (show width (Fin d) ≤ 8*H from hd)).1
  unfold charge
  omega

theorem fee_bound (h : Room M w H) (hp : p ≤ H)
    (hd : Nat.clog 2 d ≤ 8*H) :
    fee p M d w ≤ 32000000000000*(M*H^4) := by
  have hb : (∑ K ∈ buckets M, charge p M d w K (4*M/K)) ≤ 31000000000000*(M*H^4) := by
    calc
      _ ≤ ∑ _ ∈ buckets M, 31000000000000*(M*H^3) :=
        Finset.sum_le_sum (fun K _ => charge_bound h hp hd K)
      _ = (Nat.clog 2 M+1)*(31000000000000*(M*H^3)) := by
        rw [Finset.sum_const,bucket_card,Nat.nsmul_eq_mul]
      _ ≤ H*(31000000000000*(M*H^3)) := Nat.mul_le_mul_right _ h.size
      _ = _ := by ring
  have ht : 0 < M*H^4 := Nat.mul_pos h.pos (pow_pos h.scale _)
  unfold fee
  omega

theorem fee_power (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : p ≤ L^t) (hw : w ≤ L^t) :
    fee p M d w ≤ M * L^(4*t+23) := by
  have hl := (base hL).1
  have hk := (digits hL (by simpa using hm : (M:ℝ) ≤ Real.exp (1*L))).1
  have hq := (digits hL (by simpa using hd : (d:ℝ) ≤ Real.exp (1*L))).1
  have hu : L^2 ≤ L^t := Nat.pow_le_pow_right (by omega) ht
  have hc : 32000000000000 ≤ L^23 :=
    (by decide : 32000000000000 ≤ 4^23).trans (Nat.pow_le_pow_left hl _)
  refine (fee_bound ⟨hM,hw,hk.trans hu⟩ hp (by omega)).trans ?_
  refine (Nat.mul_le_mul_right _ hc).trans_eq ?_
  rw [pow_add,mul_comm 4 t,pow_mul]
  ring

end FourierSchur.InteractionLayerDynamic

end
end

-- Interaction Layer Return Price
section

/-! A common size bound for unpacking all scales. The bound includes
both arms, all comparisons, fallback registers and the final decoder. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.InteractionLayerReturn
open InteractionLayerDynamic (Room)
open QueryCapacity (bucket_card)
variable {M w H d : ℕ}

theorem stepFee_bound (r : Room M w H) (hd : Nat.clog 2 d ≤ 8*H) (K : ℕ) :
    stepFee M w d K ≤ 12000000000050*(M*H^3) := by
  have hh : 1 ≤ H := (Nat.le_add_left _ _).trans r.size
  have h₀ : 1 ≤ M*H^3 := Nat.mul_pos r.pos (pow_pos hh _)
  have h₁ := (r.table (Nat.div_le_self (4*M) K) (Nat.div_mul_le_self (4*M) K) hd).2
  have h₂ : 2*M*(Nat.clog 2 d*3) ≤ 48*(M*H^3) := by
    calc
      _ ≤ 2*M*(8*(H^3)*3) := by
        have h := hd.trans (Nat.mul_le_mul_left 8 (Nat.le_self_pow (by decide : 3 ≠ 0) H))
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
      _ = _ := by ring
  unfold stepFee
  omega

theorem fee_bound (r : Room M w H) (hd : Nat.clog 2 d ≤ 8*H) :
    fee M w d ≤ 25000000000000*(M*H^4) := by
  have hh : 1 ≤ H := (Nat.le_add_left _ _).trans r.size
  have h₀ : 1 ≤ M*H^4 := Nat.mul_pos r.pos (pow_pos hh _)
  have ha : (arms M).card ≤ H*2 := by
    rw [arms,Finset.card_product,Finset.card_univ,Fintype.card_bool,bucket_card]
    exact Nat.mul_le_mul_right _ r.size
  have h₁ : (∑ a ∈ arms M, stepFee M w d a.1) ≤ 24000000000100*(M*H^4) := by
    calc
      _ ≤ ∑ _a ∈ arms M, 12000000000050*(M*H^3) :=
        Finset.sum_le_sum fun a _ => stepFee_bound r hd a.1
      _ = (arms M).card * (12000000000050*(M*H^3)) := by rw [Finset.sum_const,Nat.nsmul_eq_mul]
      _ ≤ (H*2) * (12000000000050*(M*H^3)) := Nat.mul_le_mul_right _ ha
      _ = _ := by ring
  have h₂ : 2*M*(7*Nat.clog 2 d+9) ≤ 130*(M*H^4) := by
    have hl : H ≤ H^4 := Nat.le_self_pow (by decide) _
    calc
      _ ≤ 2*M*(65*H^4) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  unfold fee
  omega

open QueryPulseThreshold (base threshold digits)

theorem fee_power {A : ℝ} {r L t : ℕ} (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L) (hw : w ≤ L^t) :
    fee M w d ≤ M*L^(4*t+23) := by
  have hl := (base hL).1
  have hk := (digits hL (by simpa using hm : (M:ℝ) ≤ Real.exp (1*L))).1
  have hq := (digits hL (by simpa using hd : (d:ℝ) ≤ Real.exp (1*L))).1
  have hu : L^2 ≤ L^t := Nat.pow_le_pow_right (by omega) ht
  have hc : 25000000000000 ≤ L^23 :=
    (by decide : 25000000000000 ≤ 4^23).trans (Nat.pow_le_pow_left hl _)
  refine (fee_bound ⟨hM,hw,hk.trans hu⟩ (by omega)).trans ?_
  refine (Nat.mul_le_mul_right _ hc).trans_eq ?_
  rw [pow_add,mul_comm 4 t,pow_mul]
  ring

end FourierSchur.InteractionLayerReturn

end
end

-- Interaction Layer Unpack Pick
section

/-! The sorted return joins, followed by a single controlled addition
of the original alphabet offset at each site. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerUnpack
open Finset Model BitCircuit RoutingCircuit QueryKey
open InteractionLayerEvolve InteractionLayerRoute
open QueryCapacityPack (Letters)
open QueryCapacity (buckets)
open QueryScan (len)
open QuerySegmentsStatic (Regular item)
open QueryCutLevel (Level)
open PrefixCoordinates (Sites)
open LabelRankBits (widen)
variable {X : Type} {n m M d p K j : ℕ}
  {e : Fin (2*M) ≃ Sites M} {rs : Layer (Sites M) d} {sizes : Finset ℕ}

abbrev Group := ℕ × ℕ × Bool

def groupAt (d : ℕ) (z : Keys (2*M) d) (l : Fin (2*M)) : Group :=
  (box z l,(parts d z l).2.2.toNat - (parts d z l).2.1.toNat,(z l).2)

def pick (hd : 0 < d) (hj : 0 < j) (a : Fields d) (w : Cell (Nat.clog 2 j))
    (v : Fin d) : Fin d :=
  if fitsCard j a && w.1 then up hd (digit hj w.2) a.2.1 else v

def pickFee (d j : ℕ) := testCost d + 1 + digitFee j + upFee d + width (Fin d)*3

theorem pick_from (hd : 0 < d) (hj : 0 < j) {A : Type} [Encoding A] {f : X → A}
    {a : X → Fields d} {w : X → Cell (Nat.clog 2 j)} {v : X → Fin d}
    (ha : From f a 0) (hw : From f w 0) (hv : From f v 0) :
    From f (fun t => pick hd hj (a t) (w t) (v t)) (pickFee d j) := by
  have hflag := PrefixCircuit.gate (· && ·) (ha.map (fitsCard_cost j d)) hw.fst
  have hu := (((hw.snd.map (digit_cost hj _)).pair ha.snd.fst).map (up_cost hd _))
  exact ((hflag.pair (hu.pair hv)).map (RoutingCircuit.select (Fin d))).weaken
    (by unfold pickFee; omega)

def stepFee (M d K j : ℕ) := 2*M*2 + 4*M/K*K*2 +
  returnFee M (keyBits (2*M) d) K (4*M/K) (Nat.clog 2 j) + 2*M*pickFee d j

def groups (M : ℕ) (sizes : Finset ℕ) : Finset Group :=
  buckets M ×ˢ sizes ×ˢ univ

def fee (M d : ℕ) (sizes : Finset ℕ) := 2 + (2*M*(2+digitFee d) +
    ∑ u ∈ groups M sizes, stepFee M d u.1 u.2.1)

variable {x : Sites M → Fin d} {z : Keys (2*M) d} (hl : Level m rs) (hs : Static rs)
  (hx : fiber e rs m z x) (hz : ∀ i, len z i ≤ M)

include hz in
theorem selected (hk : K ∈ buckets M) (c : Bool) (l : Fin (2*M)) {b : ℕ}
    (w : Letters (4*M/K*K) b) :
    (collectRows z K (4*M/K) c w l).1 = true ↔ box z l = K ∧ (z l).2 = c := by
  by_cases ha : box z l = K
  · by_cases hc : (z l).2 = c
    · subst K c
      let a : Fin (4*M/box z l) := ⟨_,(allotted hz l).2.2⟩
      let q : Fin (box z l) := ⟨_,(QueryCapacityPack.pos_lt z l).trans_le (allotted hz l).2.1⟩
      rw [collect_hit (a:=a) (p:=q) (l:=l) hz hk le_rfl _ rfl rfl rfl]
      simp
    · rw [collect_miss hz hk le_rfl _ (Or.inr hc)]
      simp [hc]
  · rw [collect_miss hz hk le_rfl _ (Or.inl ha)]
    simp [ha]

include hl hs hx hz in
theorem choose_iff (hk : K ∈ buckets M) (hj : j ≤ d) (c : Bool) (l : Fin (2*M))
    (w : Letters (4*M/K*K) (Nat.clog 2 j)) :
    (fitsCard j (parts d z l) && (collectRows z K (4*M/K) c w l).1) = true ↔
      (z l).1 ≠ idle d l ∧ groupAt d z l = (K,j,c) := by
  have he : (parts d z l).1 = true ↔ (z l).1 ≠ idle d l := by
    refine Iff.trans ?_ (not_congr (decoded_idle hl hs hx l))
    change (parts d z l).1 = true ↔ (parts d z l).1 ≠ false
    cases (parts d z l).1 <;> decide
  rw [Bool.and_eq_true,selected hz hk,fitsCard_true hj (range_parts hl hs hx l).2,he]
  simp only [groupAt,Prod.mk.injEq]
  tauto

theorem digit_widen (hj : 0 < j) (q : Fin j) : digit hj (widen q) = q := digit_eq hj _ _ rfl

theorem stripe_at (p M K : ℕ) (hj : 0 < j) (c : Bool) (u : SlotBits p)
    (b : Fin (4*M/K)) (q : Fin K) :
    stripe p M K hj c u (finProdFinEquiv (b,q)) =
      widen ((extract p K hj (u ⟨K,j,b.val⟩)).2 ((lane K).symm (c,q))) := by
  let read (a : Fin (4*M/K) × Fin K) :=
    widen ((extract p K hj (u ⟨K,j,a.1.val⟩)).2 ((lane K).symm (c,a.2)))
  exact congrArg read (finProdFinEquiv.symm_apply_apply (b,q))

include hl hs hx hz in
theorem live_value (hr : Regular Prod.fst rs) (hd : 0 < d) (hj : 0 < j)
    (p : ℕ) (s : Bool → ℝ) (l : Fin (2*M)) (c : Bool) (h : (z l).1 ≠ idle d l)
    (ha : groupAt d z l = (K,j,c)) :
    up hd (digit hj (collectRows z K (4*M/K) c
      (stripe p M K hj c (cutBits p s e Prod.fst rs m z x)) l).2)
      (parts d z l).2.1 = x (e l) := by
  obtain ⟨hK,hj',hc⟩ : box z l = K ∧
      (parts d z l).2.2.toNat - (parts d z l).2.1.toNat = j ∧ (z l).2 = c := by
    simpa only [groupAt,Prod.mk.injEq] using ha
  subst K j c
  obtain ⟨_,hp,a,i,hcard,hi,hk,he⟩ := recover_site hl hs hx hz l h
  let b : Fin (4*M/box z l) := ⟨_,(allotted hz l).2.2⟩
  let q : Fin (box z l) := ⟨_,hp⟩
  rw [collect_hit (a:=b) (p:=q) (l:=l) hz (allotted hz l).1 le_rfl _ rfl rfl rfl]
  rw [stripe_at p M (box z l) hj (z l).2 _ b q]
  have hi' : owner z ⟨box z l,(parts d z l).2.2.toNat - (parts d z l).2.1.toNat,b.val⟩ i := hi
  rw [cutBits_hit p s x hz hl hs hr hj hi' hk hcard,extract_code]
  simp only [digit_widen]
  apply up_eq
  exact he

end FourierSchur.InteractionLayerUnpack

end
end

-- Interaction Layer Route Signals
section

/-! The same joins with a programmable sign per site. The panel and
word have already been loaded once, so additional reads are wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open QueryKey RoutingCircuit BitCircuit RoutingRecord
open QueryCutLevel (Level)
open InteractionLayerEvolve (fiber decodeKey decode_site decode_owner decoded_idle signAt signBit
  lane control cutBits cutTag idleLetter slotChart assigned)
open QuerySegmentsStatic (Regular item)
open QueryCapacityPack (Letters entry)
open QueryScan (len)
open QueryCapacity (buckets)
open Model (Bits)
open ElementaryFixed (quant)
variable {n m d j M K N p : ℕ} {S : Type} [Fintype S] [DecidableEq S]

variable {X A : Type} [Encoding A] {f : X → A} {u v : ℕ}
  {z : X → Keys (2*M) d} {x : X → Fin (2*M) → Fin d}
  {neg : X → Fin (2*M) → Bool}
  (hv : ∀ a i, RectMark.addr (decodeKey (2*M) d (z a i).1) = (z a i).1)
include hv

theorem program_notices (hz : From f z 0) (hn : From f neg 0) (j : ℕ) :
    From f (fun a => notices d j (neg a) (z a)) (2*M*(testCost d+2)) := by
  apply From.tab
  intro i
  have h := ((hz.trans (parts_from hv)).get i).map (fitsCard_cost j d)
  exact ((h.pair (hn.get i)).map switch_cost).weaken (by omega)

theorem program_scan (hz : From f z 0) (hn : From f neg 0) (hx : From f x 0)
    (K N j : ℕ) :
    From f (fun a => scanned K N j (neg a) (z a) (x a)) (scanFee M d K N) := by
  let f₁ := fun a => search (z a) K N (notices d j (neg a) (z a))
  let f₂ := fun a => readRows (z a) K N false (shifts (z a) (x a))
  let f₃ := fun a => readRows (z a) K N true (shifts (z a) (x a))
  have he : From f f₁ (noticesFee M d N) := by
    unfold noticesFee
    exact (pair_free hz (program_notices hv hz hn j)).trans
      ((search_from M (keyBits (2*M) d) K 2 N).restrict
        (fun a => (z a,notices d j (neg a) (z a))))
  have h := hz.pair hx
  have hp := he.pair ((after_free h (arm_from hv K N false)).pair
    (after_free h (arm_from hv K N true)))
  unfold scanFee
  exact wire_after hp ((receive_from K N (bits d)).restrict
    (fun a => (f₁ a,f₂ a,f₃ a)))

theorem program_selected (hz : From f z u) (hx : From f x 0) (hn : From f neg 0)
    {s : X → Bool → ℝ} (ht : From f (fun a => times p (s a)) v)
    (K N : ℕ) (hj : 0 < j) :
    From f (fun a => selected p K N hj (s a) (neg a) (z a) (x a))
      (selectedFee p M d K N j u v) := by
  let r := From.self (fun a => (z a,neg a,x a))
  have hh := (hz.pair (hn.pair hx)).trans
    (program_scan (x:=x) (neg:=neg) hv r.fst r.snd.fst r.snd.snd K N j)
  unfold selectedFee
  exact (ht.pair hh).trans ((each_from p K N (bits d) hj).restrict
    (fun a => (times p (s a),scanned K N j (neg a) (z a) (x a))))

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Route Stamp
section

/-! Exact spectator register and the two branch-dependent clocks.
Only an inactive site retains its original letter as a spectator. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open QueryKey RoutingCircuit BitCircuit RoutingRecord
open QueryCutLevel (Level)
open InteractionLayerEvolve (fiber decodeKey decode_site decode_owner decoded_idle signAt signBit
  lane control cutBits cutTag idleLetter slotChart assigned)
open QuerySegmentsStatic (Regular item)
open QueryCapacityPack (Letters entry)
open QueryScan (len)
open QueryCapacity (buckets)
open Model (Bits)
open ElementaryFixed (quant)
variable {n m d j M K N p : ℕ} {S : Type} [Fintype S] [DecidableEq S]

open InteractionLayerEvolve (Copies)
open InteractionLayerShare (merge wrap)
variable {X : Type} {e : Fin (2*M) ≃ S} {rs : Layer S d}

abbrev SourceTag (n M d : ℕ) := Copies.Reg n × (Fin (2*M) → Fin d)

def branch (e : Fin (2*M) ≃ S) (tag : X → Bits n) (x : X → S → Fin d)
    (a : X) : SourceTag n M d := (Copies.Reg.mk (tag a),x a ∘ e)

def keyFee (M d m : ℕ) := 2*M * QueryKey.rate (2*M) d m

def markFee (d : ℕ) := 2 + digitFee (d+1) + width (Fin (d+1))*3

def watchFee (M d m : ℕ) := keyFee M d m + 2*M*markFee d

theorem raw_from (e : Fin (2*M) ≃ S) (rs : Layer S d) (m : ℕ)
    (tag : X → Bits n) (x : X → S → Fin d) :
    From (branch e tag x) (fun a => encode e rs m (x a ∘ e)) (keyFee M d m) :=
  after_free (From.self (branch e tag x)).snd
    ((QueryKey.encode_cost e rs m).restrict (fun a => x a ∘ e))

theorem cast_letter (d : ℕ) :
    From (fun x : Fin d => x) (fun x => x.castSucc) (digitFee (d+1)) := by
  refine ⟨_,(digit_cost (j:=d+1) (Nat.zero_lt_succ d) _ |>.comp (LabelRankBits.widen_cost d)).mono
    (by simp),?_⟩
  exact fun x => digit_eq _ _ _ rfl

theorem idle_from {layers : X → Layer S d} (hl : ∀ a, Level m (layers a))
    (hs : ∀ a, Static (layers a))
    (x : X → S → Fin d) {z : X → Keys (2*M) d} (hx : ∀ a, fiber e (layers a) m (z a) (x a)) :
    From (fun a => (z a,x a ∘ e)) (fun a => idleLetter e (z a) (x a)) (2*M*markFee d) := by
  let f := fun a => (z a,x a ∘ e)
  let h := From.self f
  have hv := parts_from (z:=z) (fun a => decode_site (hx a))
  apply From.tab
  intro i
  have ha := ((h.fst.trans hv).get i).fst
  have hb := after_free (h.snd.get i) ((cast_letter d).restrict (fun a => x a (e i)))
  have hh := (ha.pair ((LabelRankBits.const f (Fin.last d)).pair hb)).map
    (RoutingCircuit.select (Fin (d+1)))
  refine SparseLookup.from_eq (hh.weaken (by unfold markFee; omega)) ?_
  intro a
  let b := (decodeKey (2*M) d (z a i).1).1.1
  change (if b then Fin.last d else (x a (e i)).castSucc) = _
  simp only [idleLetter,← decoded_idle (hl a) (hs a) (hx a) i]
  change _ = if b = false then (x a (e i)).castSucc else Fin.last d
  cases b <;> rfl

theorem watch_from (e : Fin (2*M) ≃ S) (hl : Level m rs) (hs : Static rs)
    (tag : X → Bits n) (x : X → S → Fin d) :
    From (branch e tag x)
      (fun a => Copies.Reg.mk (cutTag e (encode e rs m (x a ∘ e)) (x a) (tag a))) (watchFee M d m) := by
  let z := fun a => encode e rs m (x a ∘ e)
  let h := From.self (branch e tag x)
  have hr := (raw_from e rs m tag x).pair h.snd
  have hi := idle_from (layers:=fun _ => rs) (fun _ => hl) (fun _ => hs)
    x (z:=z) (e:=e) (fun _ => rfl)
  have hw := hr.trans (pair_free (From.self _).fst hi)
  have hu := merge (y:=tag) h.fst (wrap hw)
  unfold watchFee
  exact hu.weaken (by omega)

omit [Fintype S] [DecidableEq S] in
theorem times_from (p : ℕ) (e : Fin (2*M) ≃ S) (tag : X → Bits n)
    (s : X → Bool → ℝ) (x : X → S → Fin d)
    (hc : ∀ c, Copies tag (fun a => code (quant p (s a c)))) :
    From (branch e tag x) (fun a => times p (s a)) 4 := by
  let : Fintype (BitVec (2*p+4)) := Fintype.ofEquiv _
    (BitVec.equivFin (m:=2*p+4)).toEquiv.symm
  have hb : Function.Surjective (code (A:=ElementaryFixed.W p)) :=
    code_bijective _ (vector_card (2*p+4))
  let h := From.self (branch e tag x)
  exact after_free h.fst (((hc false).decode hb).pair ((hc true).decode hb))

end FourierSchur.InteractionLayerRoute

end
end

-- Interaction Layer Link Layout
section

/-! The two reversible loads and the actual middle schedule give a
layout at the original branch and word encoding. Conjugation charges
the physical site phases on both sides of the middle product. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLink
open Model RoutingCircuit BitCircuit
open PrefixCoordinates (Sites)
open QueryCutLevelRows (Cuts)
open QueryCutLevel (Level)
open QuerySegmentsBank (Layout)
open QuerySegmentsRotation (source)
open QuerySegmentsTemplate (sector)
open InteractionLayerWire (enc raw mid target phaseFee)
open InteractionLayerEvolve (clocks middle_shared)
variable {J X : Type} [Fintype J] {M d p n m a c w D : ℕ}
  {rs : QueryKey.Layer (Sites M) d} {sizes : Finset ℕ} {τ : J → Bits n}

def signed (t : J → ℝ) (j : J) := clocks (-t j)

def middleFee (p M d n b : ℕ) (sizes : Finset ℕ) (a c : ℕ) :=
  loadFee p M d n sizes a c + width (QueryPhysical.Raw (2*M) b)

def cutFee (p M d n b : ℕ) (sizes : Finset ℕ) (a c : ℕ) :=
  phaseFee M d + middleFee p M d n b sizes a c

abbrev input (rs : QueryKey.Layer (Sites M) d)
    (u : X → J → QueryFlow.Sector (sector (source M) rs w)) (x : X) (j : J) :=
  QueryFlow.embed (source M) _ (u x j)

variable (b : ℕ) (hτ : Function.Injective τ)
  (hl : Level m rs) (hr : Cuts rs)
  (hs : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d) (hi : ∀ r ∈ rs, r.1.I.card ∈ sizes)
  (hw : w ≤ D) (t : J → ℝ) (ht : ∀ j, |t j| ≤ 1)
  (hf : From (plain d (source M) τ) (packed p (source M) rs m sizes τ (signed t)) a)
  (hb : From (packed p (source M) rs m sizes τ (signed t)) (plain d (source M) τ) c)
  (u : X → J → QueryFlow.Sector (sector (source M) rs w)) (l : Fin 3)

include hl hr hs hj hi hw ht hf hb
theorem middle_layout_of_from :
    QuerySegmentsBank.Layout p M d D b (middleFee p M d n b sizes a c)
      (enc d hτ (raw rs l (input rs u))) (enc d hτ (mid rs D t l (input rs u))) := by
  refine InteractionLayerLayout.of_schedule hs hj
    (load hτ hf hb (raw rs l (input rs u))) (load hτ hf hb (mid rs D t l (input rs u))) ?_
  exact middle_shared p (source M) hl hr (fun j h => (hj j h).1) hi hw t ht hτ u l

theorem cut_layout_of_from :
    QuerySegmentsBank.Layout p M d D b (cutFee p M d n b sizes a c)
      (enc d hτ (input rs u)) (enc d hτ (target rs D t l (input rs u))) :=
  InteractionLayerWire.cut_layout hτ hr t l (input rs u)
    (middle_layout_of_from b hτ hl hr hs hj hi hw t ht hf hb u l)

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Lookup
section

/-! Lookup of a timing label directly from an arbitrary injective branch
code. This permits an encoding fixed before the pulse list is chosen.
Only the lookup, not the word or slot processing, repeats per label. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLink
open Model RoutingCircuit BitCircuit
open InteractionLayerEvolve.Copies (Reg)
open InteractionLayerRoute (same same_cost same_true)
open GridFlagAux (bitvec code_bitvec)
open QueryCapacityPack (Seq embed Sector)
open PrefixCoordinates (Sites)
open NandCompiler (ket join)
variable {J C X : Type} [Fintype J] [Encoding C]
  {M d n : ℕ} {τ : J → Bits n}

def lookupFee (a n b : ℕ) := 2 + a * (8*n + 17 + b*3)

theorem lookup (hτ : Function.Injective τ) (z : J → C) (y : C) :
    From (fun j => Reg.mk (τ j)) z (lookupFee (Fintype.card J) n (width C)) := by
  let x := fun j => Reg.mk (τ j)
  let f := fun j => bitvec n (τ j)
  have q : From x f 0 :=
    ⟨fun r => bitvec n r.bits,HasCost.rewire (fun i => i) (fun r => (code_bitvec r.bits).symm),
      fun _ => rfl⟩
  let pick (U : Finset J) (j : J) := if j ∈ U then z j else y
  have step (U : Finset J) : From x (pick U) (lookupFee U.card n (width C)) := by
    induction U using Finset.induction_on with
    | empty =>
      simp only [pick,Finset.notMem_empty,if_false,lookupFee,Finset.card_empty,zero_mul,add_zero]
      exact LabelRankBits.const x y
    | @insert i U hi ih =>
      have test := q.map (same_cost n (f i))
      have h := (test.pair ((LabelRankBits.const x (z i)).pair ih)).map (RoutingCircuit.select C)
      refine (SparseLookup.from_eq h ?_).weaken (by
        rw [Finset.card_insert_of_notMem hi]; unfold lookupFee; rw [Nat.succ_mul U.card]; omega)
      intro j
      change (if same (f j) (f i) then z i else pick U j) = pick (Insert.insert i U) j
      have he : same (f j) (f i) = true ↔ j = i := by
        rw [same_true]
        exact ⟨fun h => hτ ((bitvec n).injective (BitVec.eq_of_toNat_eq h)),
          fun h => congrArg (fun u => (f u).toNat) h⟩
      by_cases e : j = i
      · subst j
        simp [he,pick]
      · simp [he,pick,e]
  simpa only [pick,Finset.mem_univ,if_true,Finset.card_univ] using step Finset.univ

def includeTag (τ : J → Bits n) (z : J → C) (j : J) := join (τ j) (code (z j))

def tagFee (M d a n b : ℕ) :=
  192*(lookupFee a n b + 0) +
    3*((n+width (Seq (2*M) d)) + (n+b+width (Seq (2*M) d)))

theorem add_tag (e : Fin (2*M) ≃ Sites M) (hτ : Function.Injective τ)
    (z : J → C) (y : C) (h : Function.Injective (includeTag τ z))
    (v : X → J → Sector (Sites M) d) :
    Reach (fun x => embed d e hτ (WithLp.toLp 2 (v x)))
      (fun x => embed d e h (WithLp.toLp 2 (v x)))
      (tagFee M d (Fintype.card J) n (width C)) := by
  let α := plain d e τ
  let β := fun i : Index J M d => ((Reg.mk (τ i.1),z i.1),i.2 ∘ e)
  have ha := From.self α
  have hb := From.self β
  have hx : From α β (lookupFee (Fintype.card J) n (width C)) := by
    have hv := ha.fst.trans ((lookup hτ z y).restrict (fun i : Index J M d => i.1))
    simpa only [zero_add,add_zero] using! (ha.fst.pair hv).pair ha.snd
  have hy : From β α 0 := hb.fst.fst.pair hb.snd
  have hw := Reach.of_from hx hy
  simp only [α,β,plain,HodgeLift.code_prod] at hw
  obtain ⟨N,h₁,h₂,h₃,h₄,c,hc,he⟩ := hw
  refine ⟨N,h₁,h₂,h₃,h₄,c,hc,?_⟩
  intro x
  change run c (ReachPad h₁ (∑ i : Index J M d, v x i.1 i.2 • ket (QueryCapacityPack.label e τ i))) =
    ReachPad h₂ (∑ i : Index J M d, v x i.1 i.2 • ket (QueryCapacityPack.label e (includeTag τ z) i))
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl (fun i _ => congrArg (fun w => v x i.1 i.2 • w) (he i))

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Sizes
section

/-! Choose the common alphabet depth and retain only sizes occurring in
the cut. In particular no query is allocated to the empty alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLink
open PrefixCoordinates (Sites)
open QueryCutLevelRows (Cuts)
open QueryCutLevel (Level)
open QueryKey (Layer Static)
variable {M d : ℕ} {rs : Layer (Sites M) d}

def depth (rs : Layer (Sites M) d) :=
  if h : ∃ m ≤ Nat.clog 2 d, Level m rs then h.choose else 0

def sizes (rs : Layer (Sites M) d) : Finset ℕ := (rs.map (fun r => r.1.I.card)).toFinset

theorem depth_ok (hr : Cuts rs) : depth rs ≤ Nat.clog 2 d ∧ Level (depth rs) rs := by
  rw [depth,dif_pos hr.2.1]
  exact hr.2.1.choose_spec

theorem static_of_cut (hr : Cuts rs) : Static rs := by
  obtain ⟨_,_,_,hm,hb⟩ := hr.2.2
  exact QueryKey.of_batch hm hb

theorem sizes_card (hr : Cuts rs) : (sizes rs).card ≤ 2 := by
  obtain ⟨B,hB,hc⟩ := hr.sizes
  refine (Finset.card_le_card (show sizes rs ⊆ B from ?_)).trans hB
  intro i hi
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  exact hc r hr

theorem size_ok (hr : Cuts rs) (j : ℕ) (hj : j ∈ sizes rs) : 0 < j ∧ j ≤ d := by
  obtain ⟨r,h,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
  exact ⟨Finset.card_pos.mpr (hr.1.live i).2,
    (Finset.card_le_univ (rs.get i).1.I).trans_eq (Fintype.card_fin d)⟩

theorem size_mem : ∀ r ∈ rs, r.1.I.card ∈ sizes rs :=
  fun _ h => List.mem_toFinset.mpr (List.mem_map_of_mem h)

end FourierSchur.InteractionLayerLink

end
end

-- Small QFT Bounds
section

/-! A.7, quantitative quantum circuit part. The same gate count and
width work for the dagger. Classical uniform generation is a separate
obligation in Definition 2.1. -/
set_option autoImplicit false
set_option maxHeartbeats 710000
noncomputable section
namespace FourierSchur.SmallQFT
open Model
open SmallDigits (precision)
open SmallCost (poly gates memory)
variable {n : ℕ} {δ : ℝ}

def Quantitative : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ (n : ℕ) (δ : ℝ), 2 ≤ n → 0 < δ → δ ≤ 1/2 →
    ∃ N : ℕ, (N:ℝ) ≤ C * ((n:ℝ)*Real.log n + Real.log (n/δ)^d) ∧
      ∃ c : Circuit N, (c.length : ℝ) ≤ C * (n:ℝ)^2 * Real.sqrt n * Real.log (n/δ)^d ∧
        Action n N c δ

theorem memory_le {a q : ℝ} (hn : 2 ≤ n) (hq : 0 ≤ q) (ha : 0 < a)
    (hb : (poly (precision n (accuracy δ)):ℝ) ≤ a*q) :
    (memory n (precision n (accuracy δ)):ℝ) ≤
      (3/Real.log 2+a)*((n:ℝ)*Real.log n + q) := by
  have h₁ := mul_le_mul_of_nonneg_left (bits_real hn) (Nat.cast_nonneg (α:=ℝ) n)
  have h₂ := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))
  have h₃ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold memory
  push_cast
  linarith only [h₁,hb,show 0 ≤ a*n*Real.log n by positivity,show 0 ≤ 3/Real.log 2*q by positivity]

theorem circuit_bounds : Quantitative := by
  obtain ⟨a,ha,d,h⟩ := poly_log
  let w := 4000000000001 * (3/Real.log 2 + a)
  let g := 12000000000000000*a
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨max w g,lt_of_lt_of_le (show 0 < g by unfold g;positivity) (le_max_right _ _),d,?_⟩
  intro n δ hn hd hu
  let t := precision n (accuracy δ)
  let q := Real.log (n/δ)^d
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))
  have hq : 0 ≤ q := pow_nonneg (Real.log_nonneg ((show (1:ℝ) ≤ 2 by norm_num).trans
    (ratio_two hn hd hu))) _
  obtain ⟨N,hN,c,hc,ec⟩ := dyadic (n:=n) (by omega) (digits_ok hd)
  have ht := h n δ hn hd hu
  refine ⟨N,?_,c,hc.trans ?_,ec⟩
  · have hm : (N:ℝ) ≤ 4000000000001*(memory n t:ℝ) := by exact_mod_cast hN
    refine hm.trans ?_
    have he : (memory n t:ℝ) ≤ (3/Real.log 2+a)*((n:ℝ)*Real.log n+q) :=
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

end FourierSchur.SmallQFT

end
end

-- Row Recursion Physical
section

/-! Instantiate the physical extension at the exact height, width and
script in Lemma 5.5. All four charges are counted by occurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPrice
open AppendInsert (parameter)
open GateBounds (narrow)
open RowRecursionChild (Encoder)
open RowRecursion (totalPrice)
variable {L M u s w : ℕ} {A B : ℝ}

def tolerance (A : ℝ) (L : ℕ) := Real.exp (-((A+1)*L))

def Supply (L M u s w : ℕ) (G : Change → ℝ) (δ : ℝ) : Prop :=
  ∀ a ∈ changes L M u s w, ∀ ha : 1 ≤ a.alphabet,
    AppendPort.Change a.cap a.alphabet a.limit ha
      (Real.exp (-Real.pi * deformation L u)) (G a) δ

def cost (L M u s w : ℕ) (G : Change → ℝ) (E g C : ℝ) (c : ℕ) :=
  let v := width M u w
  let d := 2*delta L u
  totalPrice M d (s-u) v (G ⟨M,u,w,false⟩) (G ⟨M,d,v,true⟩)
    (G ⟨M,rows L u s,v,false⟩) (G ⟨M,s,w,true⟩) E g C L c

theorem dimensions (h : Input L M u s w) :
    retained L u + 2*delta L u = u ∧
    2*delta L u + (s-u) = rows L u s ∧
    retained L u + (2*delta L u+(s-u)) = s ∧
    1 ≤ retained L u + 2*delta L u ∧
    1 ≤ retained L u + (2*delta L u+(s-u)) := by
  obtain ⟨_,_,_,hr,hr',he,hf,_⟩ := cut_ok h
  omega

theorem physical (A B : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {L M u s w : ℕ} {g E : ℝ} {G : Change → ℝ},
    ∀ h : Input L M u s w, ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) →
    7 ≤ (L:ℝ) → 840+5*B+(A+1) ≤ (L:ℝ) →
    Supply L M u s w G (tolerance A L) →
    (∀ hp : 1 ≤ rows L u s,
      Encoder M (rows L u s) (width M u w) hp E (tolerance A L)) →
    (narrow Main.data (boundary L M u w) w).has g (tolerance A L/80) →
    AppendPort.Extension M (retained L u) (2*delta L u) (s-u) w
      (dimensions h).2.2.2.1 (dimensions h).2.2.2.2
      (cost L M u s w G E g C c) (Real.exp (-A*L)) := by
  obtain ⟨C,c,hT⟩ := RowRecursion.assembly A B ha
  refine ⟨C,c,?_⟩
  intro L M u s w g E G h hb hl hL supply child hf
  obtain ⟨e₁,e₂,e₃,_,_⟩ := dimensions h
  obtain ⟨_,hΔ,hsize,_⟩ := cut_ok h
  obtain ⟨hv,hvw,_⟩ := width_ok h
  have hcap := (boundary_ok h).2.2
  have hs := h.upper
  have hu := h.site
  let v := width M u w
  let d := 2*delta L u
  let r := retained L u
  have a := supply ⟨M,u,w,false⟩ (by simp [changes])
  have b := supply ⟨M,d,v,true⟩ (by simp [changes,d,v])
  have f := supply ⟨M,rows L u s,v,false⟩ (by simp [changes,v])
  have k := supply ⟨M,s,w,true⟩ (by simp [changes])
  dsimp only at a b f k
  rw [parameter_eq] at a b f k
  have move {x y z : ℕ} {P : ℝ} (e : x = y)
      (p : ∀ hy : 1 ≤ y, AppendPort.Change M y z hy (parameter L (delta L u)) P (tolerance A L)) :
      ∀ hx : 1 ≤ x, AppendPort.Change M x z hx (parameter L (delta L u)) P (tolerance A L) :=
    by subst y; exact p
  have child' : ∀ hx : 1 ≤ d+(s-u), Encoder M (d+(s-u)) v hx E (tolerance A L) := by
    unfold d
    rw [e₂]
    exact child
  have e : CutWidth.cutoff M (r+d) w = width M u w := by
    unfold r d
    rw [e₁]
    rfl
  have q := hT (M:=M) (r:=r) (h:=s-u) (w:=w) (g:=g) (E:=E)
    (G₁:=G ⟨M,u,w,false⟩) (G₂:=G ⟨M,d,v,true⟩)
    (G₃:=G ⟨M,rows L u s,v,false⟩) (G₄:=G ⟨M,s,w,true⟩)
    hl (scale_ok h hb).2.1 hL hΔ (by unfold r; omega) (by unfold r; omega)
  dsimp only at q
  rw [e] at q
  exact q hv hvw hcap (move e₁ a _) (b _) (move e₂ f _) (move e₃ k _) (child' _) hf

end FourierSchur.RowRecursionPrice

end
end

-- Row Halving Scale Bank
section

/-! The same integer precision parameter is valid at the initial alphabet,
the least nontrivial halving and the four calls in the final extension.
The doubled site budget is instantiated for every length from 0 to M. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.RowHalvingScale
open QueryPulseThreshold (callExponent callBits pulseDegree)
open QueryPhysical (accuracy Priced Proposition71)
open InitCapacity (factor)
open InitSchedule (size)
variable {L M r v J b k G R : ℕ} {A C δ : ℝ} {lib : QueryPhysical.Library}

def power (A : ℝ) := A+1+1+4+6
def scale (A C : ℝ) (L : ℕ) := dilation (A+1) C * L
def digits (A C : ℝ) (L : ℕ) := callBits (scale A C L) (power A) 1 10

theorem stage (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hL : 4 ≤ L) (hw : (b:ℝ)+1 ≤ factor A C * L) (he : size (base L r) J + M ≤ 2^b)
    (c : Call) (hc : c ∈ calls L M r v J) : Valid M r (scale A C L) c := by
  refine valid (A:=A+1) h ha hL ?_ he c hc
  exact hw.trans (mul_le_mul_of_nonneg_right (by unfold factor; linarith) (by positivity))

theorem pulse_data (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hA : 0 ≤ A) (hL : 4 ≤ L) (hw : (b:ℝ)+1 ≤ factor A C * L)
    (he : size (base L r) J + M ≤ 2^b) (c : Call) (hc : c ∈ calls L M r v J)
    (hk : k ≤ M) :
    let N := scale A C L
    let a := c.change.alphabet
    QuerySegmentsFlow.Data (2*k) a c.change.limit N 2 10 (1+1) c.D (power A+1) c.z ∧
    ((Nat.clog 2 k + 1:ℕ):ℝ) ≤ (N:ℝ)^2 ∧ (3:ℝ) ≤ (N:ℝ)^2 := by
  intro N a
  obtain ⟨_,_,hm,hr,hp,_,hv,_,hd,hD,h₀,h₁,hz⟩ := stage h ha hL hw he c hc
  have hN := (enlarged (A+1) C (by omega : 1 ≤ L)).1
  have hr' := (data h).2.2.1
  have hmd : (k:ℝ) ≤ (c.D:ℝ)^2 := by exact_mod_cast hk.trans hp
  exact QueryPulseThreshold.data (A:=power A) (C:=1) (r:=10)
    (by unfold power; linarith) le_rfl hN
    (by exact_mod_cast (by omega : 1 ≤ c.D)) hmd (Nat.cast_le.mpr hd) (Nat.cast_le.mpr hv)
    (by rw [one_mul]; exact hD)
    (by rw [one_mul]; exact (Nat.cast_le.mpr hk).trans hm) h₀ h₁ hz

theorem digital_precision (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hL : 4 ≤ L) (hw : (b:ℝ)+1 ≤ factor A C * L) (he : size (base L r) J + M ≤ 2^b)
    (c : Call) (hc : c ∈ calls L M r v J)
    (hδ : δ ≤ Real.exp (-callExponent (power A) 1 10 * scale A C L)) :
    accuracy (digits A C L) M c.change.alphabet c.D δ ≤
      Real.exp (-(power A+1+pulseDegree (power A) 1 10)*scale A C L) := by
  obtain ⟨_,_,hm,hr,_,_,_,_,hd,hD,_⟩ := stage h ha hL hw he c hc
  have hN := (enlarged (A+1) C (by omega : 1 ≤ L)).1
  have hr' := (data h).2.2.1
  exact QueryPulseThreshold.precision (A:=power A) (C:=1) (r:=10) hN
    (by rw [one_mul]; exact hm)
    (by rw [one_mul]; exact (Nat.cast_le.mpr hd).trans hD) (by omega) hδ

theorem bank (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hL : 4 ≤ L) (hw : (b:ℝ)+1 ≤ factor A C * L) (he : size (base L r) J + M ≤ 2^b)
    (c : Call) (hc : c ∈ calls L M r v J)
    (hp : Proposition71 lib (digits A C L) M c.change.alphabet c.D G δ)
    (hr : Priced lib R) (hδ : 0 ≤ δ) :
    QuerySegmentsBank.Bank lib (digits A C L) M c.change.alphabet c.D G R δ := by
  obtain ⟨_,hm,_,_,_,_,_,hd,hD,_⟩ := stage h ha hL hw he c hc
  exact ⟨hp,hr,hδ,hm,hd,hD⟩

end FourierSchur.RowHalvingScale

end
end

-- Row Halving Scale Calls
section

/-! Recover both physical calls of every halving and the four parameters
of the terminal reverse extension from a single chronological call list. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (delta width changes retained parameter_eq)
open InitSchedule (size)
open RowHalving (loss Calls)
variable {L M r v J : ℕ} {A δ ε : ℝ} {G : Call → ℝ}

/-- Each entry requests the forward basis change. Its inverse, if
selected by the direction bit, is the adjoint of this circuit. -/
def Supply (L M r v J : ℕ) (G : Call → ℝ) (δ : ℝ) : Prop :=
  ∀ c ∈ calls L M r v J, ∀ hd : 1 ≤ c.change.alphabet,
    AppendPort.Change c.change.cap c.change.alphabet c.change.limit hd
      (Real.exp (-Real.pi*c.z)) (G c) δ

def top (L M r v : ℕ) (G : Call → ℝ) (i : ℕ) :=
  G (high M v L (size (base L r) i))

def bottom (L M r v : ℕ) (G : Call → ℝ) (i : ℕ) :=
  G (low M v L (size (base L r) i))

theorem pairs (h : Input L M r v) (hε : δ ≤ loss A L) (hs : Supply L M r v J G δ) :
    Calls M v (L^5) (base L r) A L (top L M r v G) (bottom L M r v G) J
      (le_trans (data h).2.2.1 (Nat.le_add_right ..)) := by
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
  have a := hs _ hh (by change 1 ≤ 2*j; omega)
  have b := hs _ hl (by change 1 ≤ j; omega)
  simp only [high,low,hp] at a b
  exact ⟨RectEncoder.weaken a le_rfl hε,RectEncoder.weaken b le_rfl hε⟩

def endCost (L r v : ℕ) (G : Call → ℝ) (M d w : ℕ) (inv : Bool) :=
  G (undo L r v ⟨M,d,w,inv⟩)

/-- Specialize the four invocations to the indices in AppendPort.Extension.
The parameter is negative in the h convention in both directions. -/
theorem terminal (h : Input L M r v) (hs : Supply L M r v J G δ) :
    let t := AppendInsert.parameter L (delta L r)
    let a := retained L r
    let d := 2 * delta L r
    let p := d + delta L r
    let w := width M r v
    let price := endCost L r v G M
    (∀ hd, AppendPort.Change M (a+d) v hd t (price r v false) δ) ∧
    (∀ hd, AppendPort.Change M d w hd t (price d w true) δ) ∧
    (∀ hd, AppendPort.Change M p w hd t (price p w false) δ) ∧
    (∀ hd, AppendPort.Change M (a+p) v hd t (price (base L r) v true) δ) := by
  dsimp only
  have hm (c : RowRecursionPrice.Change) (hc : c ∈ changes L M r (base L r) v) :
      ∀ hd, AppendPort.Change c.cap c.alphabet c.limit hd
        (AppendInsert.parameter L (delta L r)) (G (undo L r v c)) δ := by
    have hh : undo L r v c ∈ calls L M r v J := List.mem_append.mpr
      (Or.inr (List.mem_map.mpr ⟨c,List.mem_reverse.mpr hc,rfl⟩))
    intro hd
    rw [← parameter_eq]
    exact hs _ hh hd
  obtain ⟨hr,hb,hp,_⟩ := cut h
  have ht : RowRecursionPrice.rows L r (base L r) = 2*delta L r+delta L r := by omega
  rw [hr,hb]
  refine ⟨hm ⟨M,r,v,false⟩ (by simp [changes]),
    hm ⟨M,2*delta L r,width M r v,true⟩ (by simp [changes]),?_,
    hm ⟨M,base L r,v,true⟩ (by simp [changes])⟩
  exact hm ⟨M,2*delta L r+delta L r,width M r v,false⟩ (by simp [changes,ht])

end FourierSchur.RowHalvingScale

end
end

-- Recursion Node Tickets
section

/-! Read the site receipts of Proposition 3.2 from the two digital
ticket formats. The local ordinary gate reserve is separate from the
ticket gates, so the surrounding physical wiring can also be billed. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.RecursionNode
open RowRecursionPrice (Ticket Table TableOK)
open QueryPhysical (squares)
variable {L m W s u r v P N a F ext p G H e g J b : ℕ}
  {A C δ : ℝ} {lib : QueryPhysical.Library}

theorem plain_receipt {q : Site} (hg : ext ≤ q.cap m * P) :
    Receipt m P q ⟨q.cap m,q.divisor m,[],ext⟩ :=
  ⟨rfl,rfl,Nat.zero_le _,hg,by simp⟩

theorem receipt_from_list (q : Site) (xs : List ℕ) (k : ℕ)
    (hg : k ≤ q.cap m * N^(a+g))
    (ht : squares xs ≤ q.cap m * N^(a+g))
    (hd : ∀ x ∈ xs, (x:ℝ) ≤ max 1 ((q.cap m:ℝ)/q.divisor m)*(N:ℝ)^g)
    (he : ext ≤ q.cap m * F) (hN : 1 ≤ N) (hp : N^(a+g)+F ≤ P) :
    Receipt m P q ⟨q.cap m,q.divisor m,xs,k+ext⟩ := by
  have hx : N^(a+g) ≤ P := by omega
  refine ⟨rfl,rfl,ht.trans (Nat.mul_le_mul_left _ hx),?_,?_⟩
  · exact (Nat.add_le_add hg he).trans (by rw [← mul_add]; exact Nat.mul_le_mul_left _ hp)
  · intro x h
    have hh : N^g ≤ P := (Nat.pow_le_pow_right hN (Nat.le_add_left g a)).trans hx
    exact (hd x h).trans (mul_le_mul_of_nonneg_left
      (show (N:ℝ)^g ≤ P by exact_mod_cast hh) (by positivity))

theorem row_receipt (h : Site.Valid L m W (.extend u s v))
    (ha : ((s*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hn : (C+1)*L ≤ N) (hN : QueryPulseThreshold.threshold A 1 r ≤ N)
    (hH : H ≤ N^e) (hG : G ≤ N^g)
    {ts : List Table} (ht : List.Forall₂ (TableOK H)
      (RowRecursionPrice.changes L (min m (s*v)) u s v) ts)
    (l : List (Ticket lib p (s+v) G δ))
    (hl : l.map Ticket.key =
      RowRecursionPrice.ledger (RowRecursionPrice.changes L (min m (s*v)) u s v) ts)
    (he : ext ≤ min m (s*v) * F) (hp : N^(5+e+g)+F ≤ P) :
    Receipt m P (.extend u s v) ⟨min m (s*v),s+v,l.flatMap Ticket.calls,
      (l.map Ticket.ordinary).sum+ext⟩ := by
  obtain ⟨_,h₁,h₂,h₃,_⟩ :=
    RowRecursionPrice.tensor_budget h.2.2 ha hn hN hH hG ht l hl
  exact receipt_from_list (m:=m) (.extend u s v) _ _ h₁ h₂ h₃ he
    (le_trans (by decide) (QueryPulseThreshold.base hN).1) hp

open RowHalvingScale (dilation base Item)

theorem half_receipt {inv : Bool} (h : Site.Valid L m W (.perm r v inv))
    (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L)) (hL : 4 ≤ L)
    (hw : (b:ℝ)+1 ≤ InitCapacity.factor A C * L)
    (he : InitSchedule.size (base L r) J + min m (r*v) ≤ 2^b)
    (hj : J ≤ b) {ts : List Table}
    (ht : List.Forall₂ (fun c t => TableOK H c.change t)
      (RowHalvingScale.calls L (min m (r*v)) r v J) ts)
    (hH : H ≤ (dilation A C * L)^e) (hG : G ≤ (dilation A C * L)^g)
    (l : List (Item lib p G δ))
    (hl : l.map RowHalvingScale.key =
      RowHalvingScale.keys (RowHalvingScale.calls L (min m (r*v)) r v J) ts)
    (hx : ext ≤ min m (r*v) * F) (hp : (dilation A C * L)^(6+e+g)+F ≤ P) :
    Receipt m P (.perm r v inv) ⟨min m (r*v),r,l.flatMap (fun a => a.2.calls),
      (l.map fun a => a.2.ordinary).sum+ext⟩ := by
  obtain ⟨_,_,_,h₁,h₂,h₃⟩ := h
  have hi : RowHalvingScale.Input L (min m (r*v)) r v :=
    ⟨by omega,h₁,h₂,h₃,min_le_right _ _⟩
  obtain ⟨_,hg,hs,hb,_⟩ :=
    RowHalvingScale.tensor_budget hi ha hL hw he hj ht hH hG l hl
  have hn : 1 ≤ dilation A C * L := (by omega : 1 ≤ L).trans
    (RowHalvingScale.enlarged A C (by omega : 1 ≤ L)).2.1
  refine receipt_from_list (m:=m) (.perm r v inv) _ _ hg hs ?_ hx hn hp
  intro x hmem
  exact (hb x hmem).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end FourierSchur.RecursionNode

end
end

-- Interaction Layer Ledger Boxes
section

/-! Pay for both copies of the length tag, the adapters and the
controlled sector circuits. This implementation visits every length. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLedger
open Model InteractionLayerLength RectShift
open InteractionLayerPrice (peak)
open QueryPhysical (Library)
open PhaseLogCalls (Query)
open AppendPort (column)
variable {M d w B F : ℕ} {δ ε h H : ℝ} {X : Type} {lib : Library}

def fee (M d B : ℕ) := tagFee M d + (M+1)*(SmallCapacity.fee M +
  22*(adaptFee M d M + B + adaptFee M d M) + SmallCapacity.fee M) + tagFee M d

theorem fee_eq (M d B : ℕ) : (fee M d B:ℝ) = directPrice M d B := by
  simp only [fee,directPrice,blockPrice,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]

theorem boxes (hd : 1 ≤ d) (hδ : 0 ≤ δ) (x y : X → Amps M d)
    (hz : ∀ i (k : Fin (M+1)), k.val = 0 → x i k = y i k)
    (h : ∀ k : Fin (M+1), 0 < k.val →
      InteractionLayerPrice.Paid lib (fun i => small k.val (x i k))
        (fun i => small k.val (y i k)) B F H δ) :
    InteractionLayerPrice.Paid (Guard lib) (fun i => load hd (x i)) (fun i => load hd (y i))
      (fee M d B) ((M+1)*F) H (((M:ℝ)+1)*δ) := by
  have hp (k : Fin (M+1)) :
      InteractionLayerPrice.Paid lib (fun i => box hd (x i) k) (fun i => box hd (y i) k)
        (adaptFee M d M + B + adaptFee M d M) F H δ := by
    by_cases hk : 0 < k.val
    · have hf := adapt_le d (Nat.le_of_lt_succ k.isLt)
      exact surround ((adapt_box hd k x).mono hf) ((adapt_box hd k y).mono hf).symm (h k hk)
    · have e : (fun i => box hd (x i) k) = (fun i => box hd (y i) k) := by
        funext i
        rw [box,box,hz i k (Nat.eq_zero_of_not_pos hk)]
      rw [e]
      exact (InteractionLayerPrice.Paid.ordinary (Reach.refl _).close).mono
        (Nat.zero_le _) (Nat.zero_le _) le_rfl hδ
  exact surround ((tag_all hd).reindex x) ((tag_all hd).reindex y).symm
    (all (fun i => box hd (x i)) (fun i => box hd (y i)) hp)

variable [Nonempty (Fin d)]

theorem direct (hd : 2 ≤ d) (l : List Query) (hδ : 0 ≤ δ)
    (hs : ∀ k : Fin (M+1), 0 < k.val →
      InteractionLayerPrice.Paid lib (fun x : UnitInput M d w => small k.val (encoded 1 (extend x.val) k))
        (fun x => small k.val (applied l (extend x.val) k)) B F H δ)
    (he : Close (result (M:=M) (w:=w) (d:=d) (by omega) l)
      (basis (by omega) (Real.exp (-Real.pi*h))) 0 ε) :
    InteractionLayerPrice.Paid (Guard lib) (basis (M:=M) (w:=w) (d:=d) (by omega) 1)
      (basis (by omega) (Real.exp (-Real.pi*h))) (fee M d B) ((M+1)*F) H
      (((M:ℝ)+1)*δ+ε) := by
  have ha := boxes (by omega : 1 ≤ d) hδ
    (fun x : UnitInput M d w => encoded 1 (extend x.val))
    (fun x => applied l (extend x.val)) (fun x k hk => by rw [applied,if_pos hk]) hs
  have r := ha.trans (InteractionLayerPrice.Paid.ordinary he)
  rw [add_zero,add_zero] at r
  simp only [← column_sum] at r
  exact r

end FourierSchur.InteractionLayerLedger

end
end

-- Interaction Layer Ledger Align
section

/-! The shared length grid can be realized with the prescribed comb
and its exact Hamiltonians. Cut layers retain their site ancestry. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FourierSchur.InteractionLayerLedger.Comb
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed QueryPulse QuerySegments Duhamel
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {X E I : Type} {m n k d w L p r : ℕ} {D A C ε : ℝ}

def Tick (D : ℝ) (w m : ℕ) (x y : X → Full k d) : Prop :=
  x = y ∨ ∃ (s : Stage k d) (_ : Chosen D s)
      (hi : ∀ i, Preserves (s.T w) (s.H i)) (ha : ∀ i, TransportAdjoint.Adj (s.H i) (s.H i))
      (i : Fin s.q) (t : W m) (_ : |val t| ≤ 1) (u : X → Sector (s.T w)),
    x = (fun a => embed (source k) (s.T w) (u a)) ∧
    y = (fun a => embed (source k) (s.T w) ((pulses s.H hi ha).P i (val t) (u a)))

theorem tick_norm {x y : X → Full k d} (h : Tick D w m x y) (a : X) : ‖y a‖ = ‖x a‖ := by
  rcases h with rfl|⟨s,_,hi,ha,i,t,_,u,rfl,rfl⟩
  · rfl
  · rw [LinearIsometry.norm_map,LinearIsometry.norm_map]
    exact (pulses s.H hi ha).norm i _ _

def Row (D : ℝ) (w m n : ℕ) (ε : ℝ) (x y : X → Full k d) : Prop :=
  ∃ z, InteractionLayerLedger.Path (Tick D w m) n x z ∧
    (∀ a, ‖z a - y a‖ ≤ ε * ‖x a‖) ∧ ∀ a, ‖y a‖ = ‖x a‖

theorem row_idle (D : ℝ) (w m n : ℕ) (hε : 0 ≤ ε) (x : X → Full k d) :
    Row D w m n ε x x := by
  refine ⟨x,InteractionLayerLedger.Path.stationary (R:=Tick (k:=k) (d:=d) (X:=X) D w m) (fun _ => Or.inl rfl) n x,?_,fun _ => rfl⟩
  intro a
  rw [sub_self,norm_zero]
  positivity

theorem tick_script (s : Stage k d) (hs : Chosen D s)
    (hi : ∀ i, Preserves (s.T w) (s.H i)) (ha : ∀ i, TransportAdjoint.Adj (s.H i) (s.H i))
    (z : RegisterWord s.q m) (hz : ∀ a ∈ decode z, |a.2| ≤ 1) (u : X → Sector (s.T w)) :
    InteractionLayerLedger.Path (Tick D w m) z.length (fun a => embed (source k) (s.T w) (u a))
      (fun a => embed (source k) (s.T w) (evolve (pulses s.H hi ha) (decode z) 1 (u a))) := by
  induction z generalizing u with
  | nil => rfl
  | cons b z ih =>
    obtain ⟨i,t⟩ := b
    simp only [decode,List.map_cons] at hz
    have ht : |val t| ≤ 1 := hz _ List.mem_cons_self
    have h := ih (fun _ h => hz _ (List.mem_cons_of_mem _ h))
      (fun a => (pulses s.H hi ha).P i (val t) (u a))
    simp only [decode,List.map_cons,evolve,mul_one,Module.End.mul_apply,List.length_cons]
    exact ⟨_,.inr ⟨s,hs,hi,ha,i,t,ht,u,rfl,rfl⟩,h⟩

theorem actual_row (s : Stage k d) (hs : Chosen D s) {T : O k d}
    (hw : Works w L p r (A+1) C s T) (v : X → Full k d)
    (hv : ∀ a, ∃ u, embed (source k) (s.T w) u = v a) :
    Row D w (QuerySegmentsLayer.bits L p r A C) (L^exponent p r A C)
      (2*Real.exp (-(A+1)*L)) v (fun a => T (v a)) := by
  obtain ⟨hu,hi,ha,z,_,hl,_,ht,_,he⟩ := hw
  let j := QuerySegmentsLayer.bits L p r A C
  have hq : decode (encode false j z) = quantize j z := decode_encode false j z ht
  have hh : (encode false j z).length ≤ L^exponent p r A C := by
    simpa only [encode,Bool.false_eq_true,if_false,List.length_map,exponent] using hl
  choose u e using hv
  have ev : v = fun a => embed (source k) (s.T w) (u a) := (funext e).symm
  rw [ev]
  have h := tick_script s hs hi ha (encode false j z) (by rw [hq];exact ht) u
  rw [hq] at h
  refine ⟨_,InteractionLayerLedger.Path.pad (R:=Tick (k:=k) (d:=d) (X:=X) D w j) (fun _ => Or.inl rfl) h hh,?_,?_⟩
  · intro a
    rw [LinearIsometry.norm_map]
    exact (he (u a)).1
  · exact fun _ => ContinuousLinearMap.norm_map_of_mem_unitary hu _

theorem Tick.forget {x y : X → Full k d} (h : Tick D w m x y) :
    InteractionLayerLedger.Tick D w m x y := by
  rcases h with h | ⟨s,hs,hi,ha,i,t,ht,u,e,f⟩
  · exact .inl h
  · exact .inr ⟨s,hs.allowed,hi,ha,i,t,ht,u,e,f⟩

end FourierSchur.InteractionLayerLedger.Comb

namespace FourierSchur.InteractionLayerLedger.Comb
open QueryNarrow
open Finset PrefixCoordinates QuerySegmentsFlow QuerySegmentsRows QuerySegmentsLayer
open QuerySegmentsAncestry QueryCutLevelRows
open QueryCutTemplate (Matches)
open QuerySegmentsRotation (source)
open QueryCapacity (Wire)
open TwoGroupsCoherent (family)

variable {J X : Type} [Fintype J] [Nonempty J] {n k d w L p r : ℕ} {A C D h : ℝ}

omit [Fintype J] [Nonempty J] in
theorem chosen_rows {I : Type} {m : ℕ} (stage : I → Stage k d) (extra : I → O k d → Prop)
    {xs : List I} {ys : List (Layer J k d w m)}
    (hy : List.Forall₂ (BuiltOn stage extra) xs ys)
    (ha : ∀ i ∈ xs, Chosen D (stage i)) :
    ∀ y ∈ ys, Chosen D y.s := by
  induction hy with
  | nil => simp
  | cons h _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · rw [h.1];exact ha _ (by simp)
    · exact ih (fun i hi => ha i (List.mem_cons_of_mem _ hi)) y hy

omit [Fintype J] in
theorem narrow_prepare [Nonempty (Fin d)] (hk : 0 < k) (hd : 0 < d) (hD : 0 < D)
    (h : J → ℝ) (hh : ∀ j, Data (2*k) d w L p r C D (A+1) (h j))
    (hc : Capacity k L p) :
    ∃ ys : List (Layer J k d w (bits L p r A C)),
      ys.length ≤ rounds k d ∧ (∀ y ∈ ys, Chosen D y.s) ∧
      (∀ y ∈ ys, ∀ j, Works w L p r (A+1) C y.s (y.T j)) ∧
      (∀ j, total ys j = op k d (family k d (h j))) ∧
      ∀ v : X → J → Full k d, (∀ x j, Supported w (v x j)) → Width ys v := by
  obtain ⟨rs,rows,heqr,hn,hr,hz,hlev,hl,htime,hf⟩ := Comb.factor_timed k d
  obtain ⟨ss,he,ha,hb⟩ := Comb.rotate hk hd hD rs (fun _ h => heqr ▸ h) hr
  have hcut : ∀ xs ∈ rows, Cuts xs := by
    obtain ⟨_,_,_,hm,hc,_⟩ := hf 0
    exact QueryCutLevelRows.cut_rows hm hc
      (QueryCapacity.plan_width (TwoGroupsCoherent.tree d).2.1 _) hlev
  choose ls zs hrot hm hy hg using (fun j => hf (h j))
  obtain ⟨ts,ht,hvt,het⟩ := InteractionLayerLedger.controlled_rows (w:=w) (p:=p) (r:=r) (A:=A) (C:=C) id (fun _ => Keeps w) ss
    (fun j => (ls j).flatten.reverse.prod) (fun j => hb (hh j) hc (hrot j))
  obtain ⟨cs,hcs,hvc,hec⟩ := InteractionLayerLedger.controlled_rows (w:=w) (p:=p) (r:=r) (A:=A) (C:=C) (cut D) (Protects (source k) Prod.fst w)
    rows (fun j => ((zs j).map fun z => (z.map Prod.snd).prod).reverse.prod)
    (fun j => ⟨_,cut_schedule (hm j) (hy j) (hh j) hc,rfl⟩)
  refine ⟨ts++cs,?_,?_,?_,?_,fun _ hv => QueryNarrow.chain ht (fun s h => (ha s h).2) hcs hcut hl hv⟩
  · rw [List.length_append,← ht.length_eq,← hcs.length_eq,he,hz,rounds]
    exact Nat.add_le_add_right hn _
  · intro y hy
    rcases List.mem_append.mp hy with h|h
    · exact chosen_rows _ _ ht (fun s h => (ha s h).1) _ h
    · exact chosen_rows _ _ hcs (fun xs h => .inr ⟨_,rfl,hcut xs h,htime xs h⟩) _ h
  · intro y hy
    exact (List.mem_append.mp hy).elim (hvt y) (hvc y)
  · intro j
    rw [total,List.map_append,List.reverse_append,List.prod_append]
    exact (congrArg₂ (· * ·) (hec j) (het j)).trans (hg j)

theorem actual_rows {ys : List (Layer Unit k d w (bits L p r A C))}
    (ha : ∀ y ∈ ys, Chosen D y.s) (hy : ∀ y ∈ ys, ∀ j, Works w L p r (A+1) C y.s (y.T j))
    (v : X → Unit → Full k d) (hw : Width ys v) :
    InteractionLayerLedger.Path (Row D w (bits L p r A C) (L^exponent p r A C) (2*Real.exp (-(A+1)*L)))
      ys.length (fun x => v x ()) (fun x => total ys () (v x ())) := by
  induction ys generalizing v with
  | nil => simp [InteractionLayerLedger.Path,total]
  | cons y ys ih =>
    rw [Width] at hw
    have h₁ := actual_row y.s (ha y List.mem_cons_self) (hy y List.mem_cons_self ())
      (fun x => v x ()) (fun x => hw.1 x ())
    have h₂ := ih (fun z hz => ha z (List.mem_cons_of_mem _ hz))
      (fun z hz => hy z (List.mem_cons_of_mem _ hz)) (step y v) hw.2
    have he : total (y :: ys) () = total ys () * y.T () := by simp [total]
    simp only [he,mul_apply_eq_comp,List.length_cons]
    exact ⟨_,h₁,h₂⟩

open QueryPulseThreshold (pulseDegree threshold)

def Grid (D w L r : ℕ) (A : ℝ) (x y : X → Full k d) :=
  InteractionLayerLedger.Path (Row D w (bits L 2 r (A+6) (1+1)) (L^pulseDegree (A+6) 1 r)
    (2*Real.exp (-(A+6+1)*L))) (L^6) x y

theorem grid [Nonempty (Fin d)] {N : ℕ}
    (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hk : 0 < k) (hd : 0 < d) (hdN : d ≤ N) (hkN : k ≤ N^2) (hw : w ≤ N)
    (hk' : (k:ℝ) ≤ Real.exp L) (hN : (N:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ N * |h| ≤ (L:ℝ)^r)
    (v : X → Full k d) (hv : ∀ x, Supported w (v x)) :
    Grid N w L r A v (fun x => op k d (family k d h) (v x)) := by
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hd.trans_le hdN
  have hc := QueryPulseThreshold.data (k:=k) (d:=d) (w:=w)
    (by linarith : 1 ≤ A+6) le_rfl hL h₁ (by exact_mod_cast hkN)
    (Nat.cast_le.mpr hdN) (Nat.cast_le.mpr hw)
    (by simpa using hN) (by simpa using hk') hh.1 hh.2.1 hh.2.2
  obtain ⟨ys,hn,ha,hy,he,hr⟩ := narrow_prepare (X:=X) hk hd
    (by exact_mod_cast hd.trans_le hdN : 0 < (N:ℝ)) (fun _ : Unit => h)
    (fun _ => hc.1) hc.2
  have t := actual_rows ha hy (fun x _ => v x) (hr _ (fun x _ => hv x))
  rw [he] at t
  have hn' : ys.length ≤ L^6 := hn.trans (QuerySegmentsBudget.rounds_bound hL (by simpa using hk')
    (by rw [one_mul]; exact (Nat.cast_le.mpr hdN).trans hN))
  exact InteractionLayerLedger.Path.pad (row_idle _ _ _ _ (by positivity)) t hn'

end FourierSchur.InteractionLayerLedger.Comb

namespace FourierSchur.InteractionLayerLedger.Comb
open InteractionLayerShare (Positive FullFamily)
open QuerySegmentsLayer (Full)
open QueryPulseThreshold (pulseDegree threshold)
open PrefixCoordinates (op)
open TwoGroupsCoherent (family)

variable {X : Type} {M D d w L r : ℕ} {A h : ℝ}

def Aligned (D w L r : ℕ) (A : ℝ) (x y : FullFamily M d X) :=
  InteractionLayerLedger.Path (fun u v : FullFamily M d X =>
    ∀ k, Row D w (digits L r A) (cycles L r A) (err L A) (u k) (v k)) (L^6) x y

theorem align [Nonempty (Fin d)] (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hd : 0 < d) (hdD : d ≤ D) (hMD : M ≤ D^2) (hw : w ≤ D)
    (hM : (M:ℝ) ≤ Real.exp L) (hD : (D:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (v : FullFamily M d X) (hv : ∀ k i, QueryNarrow.Supported w (v k i)) :
    Aligned D w L r A v (evolveAll h v) := by
  apply InteractionLayerLedger.Path.together (V:=fun k : Positive M => X → Full k.val.val d)
    (R:=fun k => Row D w (digits L r A) (cycles L r A) (err L A))
  intro k
  have hk : k.val.val ≤ M := Nat.le_of_lt_succ k.val.isLt
  exact grid hA hL k.property hd hdD (hk.trans hMD) hw ((Nat.cast_le.mpr hk).trans hM)
    hD hh (v k) (hv k)

end FourierSchur.InteractionLayerLedger.Comb

end
end

-- Interaction Layer Ledger Script
section

/-! Phase queries at all positive lengths. The chronology is common, so
each query and its conjugation or inverse contribute exactly one receipt. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLedger
open InteractionLayerShare
open QuerySegmentsFlags PrefixCoordinates
open QueryPhysical (Library)
open InteractionLayerPrice (Paid)
open PhaseLogCalls (Query Inside)
open PhaseLogRetained (scale)
open PhaseLogResult (program)
open TwoGroupsCoherent (family)
open InteractionLayerLength (UnitInput part part_width)

variable {X : Type} {M d w B F L r D : ℕ} {H δ h : ℝ} {lib : Library}
  [Nonempty (Fin d)]

def output (l : List Query) (x : FullFamily M d X) : FullFamily M d X :=
  fun k i => op k.val.val d (PhaseLogCalls.run (family k.val.val d) l) (x k i)

theorem output_nil (x : FullFamily M d X) : output [] x = x := by
  funext k i
  rw [output,PhaseLogCalls.run,map_one]
  rfl

theorem output_cons (q : Query) (l : List Query) (x : FullFamily M d X) :
    output (q::l) x = output l (action q x) := by
  funext k i
  rw [output,PhaseLogCalls.run,map_mul]
  rfl

def Admissible (h : ℝ) (w : ℕ) (l : List Query) (x : FullFamily M d X) :=
  ∀ k : Positive M, Ready (fun _ : Unit => h) (family k.val.val d)
    (QueryNarrow.domain w) l (fun i _ => x k i)

def Forward (lib : Library) (M d w L r D B F : ℕ) (H δ : ℝ) (hd : 1 ≤ d) (X : Type)
    [Nonempty (Fin d)] :=
  ∀ t : ℝ, (-1 ≤ t ∧ t ≤ 0 ∧ D * |t| ≤ (L:ℝ)^r) →
    ∀ (x : FullFamily M d X) (a : X → ℂ),
    (∀ k i, QueryNarrow.Supported w (x k i)) → (∀ i, ‖wave hd a x i‖ ≤ 1) →
    Paid lib (wave hd a x)
      (wave hd a (fun k i => op k.val.val d (family k.val.val d t) (x k i))) B F H δ

theorem program_paid (hd : 2 ≤ d)
    (hc : Forward lib M d w L r D B F H δ (by omega) X)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r) (l : List Query)
    (hl : Inside (-1) l) (x : FullFamily M d X) (a : X → ℂ)
    (hr : Admissible h w l x) (hx : ∀ i, ‖wave (by omega : 1 ≤ d) a x i‖ ≤ 1) :
    Paid lib (wave (by omega : 1 ≤ d) a x)
      (wave (by omega : 1 ≤ d) a (output (l.map (scale (-h))) x))
      (l.length*B) (l.length*F) H (l.length*δ) := by
  induction l generalizing x with
  | nil =>
    rw [List.map_nil,output_nil,List.length_nil,Nat.cast_zero,zero_mul,zero_mul,zero_mul]
    exact Paid.ordinary (Reach.refl _).close
  | cons q l ih =>
    have hq : -1 ≤ (scale (-h) q).parameter ∧ (scale (-h) q).parameter ≤ 0 ∧
        D * |(scale (-h) q).parameter| ≤ (L:ℝ)^r :=
      scaled (h:=fun _ : Unit => h) (fun _ => hh) (hl q List.mem_cons_self) ()
    have hv : ∀ k i, QueryNarrow.Supported w (before (scale (-h) q) x k i) := by
      intro k i
      have hs := hr k
      rw [Ready] at hs
      exact hs.1 i ()
    have ht : Admissible h w l (action (scale (-h) q) x) := by
      intro k
      have hs := hr k
      rw [Ready] at hs
      exact hs.2
    have h₁ := orientation (by omega : 1 ≤ d) (scale (-h) q) a x
      (hc _ hq (before (scale (-h) q) x) (reflect (scale (-h) q).conjugate a)
        hv (fun i => (before_norm hd _ hq.2.1 x a i).trans (hx i)))
    have h₂ := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
      (action (scale (-h) q) x) ht
      (fun i => (wave_norm hd a (action_norm _ hq.2.1 x) i).trans (hx i))
    rw [List.map_cons,output_cons,List.length_cons,Nat.cast_succ,Nat.succ_mul,Nat.succ_mul,
      add_mul,one_mul,add_comm (l.length*B),add_comm (l.length*F),add_comm ((l.length:ℝ)*δ)]
    exact h₁.trans h₂

def data : FullFamily M d (UnitInput M d w) :=
  fun k i => QuerySegmentsTargets.data (fun _ => 0) (part k.val i) ()

omit [Nonempty (Fin d)] in
theorem data_starts (hd : 1 ≤ d) : stacked hd (data (M:=M) (w:=w)) = live hd initial := by
  funext z
  exact starts hd z.2 z.1

theorem data_ends (hd : 1 ≤ d) (l : List Query) :
    stacked hd (output l (data (M:=M) (w:=w))) = live hd (finalAmp l) := by
  funext z
  unfold stacked fullBox live restrict InteractionLayerLength.box
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [output,data,QuerySegmentsTargets.op_data,Equiv.apply_symm_apply,PhaseLogCoherent.Wref,
    PhaseLogHecke.at_zero,finalAmp,InteractionLayerLength.applied,if_neg (ne_of_gt z.2.property)]
  rfl

theorem script {n p : ℕ} (hd : 2 ≤ d)
    (hc : Forward lib M d w L r D B F H δ (by omega) (UnitInput M d w))
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (hl : Inside (-1) (program n p (-1))) :
    Paid lib (collect (M:=M) (X:=UnitInput M d w) weight (live (by omega) initial))
      (collect weight (live (by omega) (finalAmp ((program n p (-1)).map (scale (-h))))))
      ((program n p (-1)).length*B) ((program n p (-1)).length*F) H
      ((program n p (-1)).length*δ) := by
  have hr : Admissible h w (program n p (-1)) (data (M:=M) (d:=d) (w:=w)) := by
    intro k
    exact QueryNarrow.all_queries (fun _ => h) (fun _ => ⟨hh.1,hh.2.1⟩)
      n p (part k.val) (part_width k.val)
  have hx : ∀ i, ‖wave (by omega : 1 ≤ d) weight (data (M:=M) (w:=w)) i‖ ≤ 1 := by
    rw [wave,data_starts]
    exact fun i => (InteractionLayerShare.normalized hd i).le
  have hrun := program_paid hd hc hh _ hl data weight hr hx
  rw [wave,data_starts,wave,data_ends] at hrun
  exact hrun

end FourierSchur.InteractionLayerLedger

end
end

-- Interaction Layer Share Tick
section

/-! Compile a rectangular table of narrow pulse rows. In a column, the
different lengths may use distinct generators, signs or times. Each
column is routed once and incurs a single bank charge. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model QueryPhysical
open InteractionLayerLedger (Tick Row tick_norm)
variable {n m p D M d g w b : ℕ} {X : Type} {ε : ℝ}
  {x y : FullFamily M d X}

def Column (D w m : ℕ) (x y : FullFamily M d X) :=
  ∀ k : Positive M, Tick D w m (x k) (y k)

def RoutedColumns (p D w m M d g : ℕ) (X : Type) (hd : 1 ≤ d) :=
  ∀ x y : FullFamily M d X, Column D w m x y →
    InteractionLayerPrice.Plan p M d D g (stacked hd x) (stacked hd y)

def layerFee (M g : ℕ) := gateCost M g + gateCost M g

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

theorem columns (hd : 1 ≤ d) (hm : 0 < M)
    (hr : RoutedColumns p D w m M d g X hd)
    (h : InteractionLayerLedger.Path (Column D w m) n x y) :
    Path p D M d X (stacked hd x) (stacked hd y)
      (n*layerFee M g) (n*capBill M) 0 := by
  induction n generalizing x with
  | zero =>
    change x = y at h
    subst x
    rw [zero_mul,zero_mul]
    exact .same _
  | succ n ih =>
    obtain ⟨z,hz,hl⟩ := h
    have e := (Path.layout hm (hr x z hz)).trans (ih hl)
    rw [Nat.succ_mul,Nat.succ_mul,add_comm (n*_),add_comm (n*_)]
    simpa only [zero_add,layerFee] using e

def Line (D w m n : ℕ) (ε : ℝ) (x y : FullFamily M d X) :=
  ∀ k : Positive M, Row D w m n ε (x k) (y k)

theorem line (hd : 2 ≤ d) (hm : 0 < M) (he : 0 ≤ ε)
    (hr : RoutedColumns p D w m M d g X (by omega)) (h : Line D w m n ε x y) :
    Path p D M d X (stacked (by omega) x) (stacked (by omega) y)
      (n*layerFee M g) (n*capBill M) ε := by
  unfold Line Row at h
  choose z ht hz hn using h
  have ha : InteractionLayerLedger.Path (Column D w m) n x z :=
    InteractionLayerLedger.Path.together (R:=fun _ => Tick D w m) ht
  have hnorm := columns_norm ha
  have hε := Path.relative (p:=p) (D:=D) hd (x:=z) (y:=y) he
    (fun k i => (hn k i).trans_le (hnorm k i).symm.le)
    (fun k i => by rw [hnorm k i]; exact hz k i)
  simpa only [add_zero,zero_add] using (columns _ hm hr ha).trans hε

theorem table (hd : 2 ≤ d) (hm : 0 < M) (he : 0 ≤ ε)
    (hr : RoutedColumns p D w m M d g X (by omega))
    (h : InteractionLayerLedger.Path (Line D w m n ε) b x y) :
    Path p D M d X (stacked (by omega) x) (stacked (by omega) y)
      (b*(n*layerFee M g)) (b*(n*capBill M)) (b*ε) := by
  induction b generalizing x with
  | zero =>
    change x = y at h
    subst x
    rw [zero_mul,zero_mul,Nat.cast_zero,zero_mul]
    exact .same _
  | succ b ih =>
    obtain ⟨z,hz,hl⟩ := h
    have e := (line hd hm he hr hz).trans (ih hl)
    rw [Nat.succ_mul,Nat.succ_mul,Nat.cast_succ,add_mul,one_mul,
      add_comm (b*_),add_comm (b*_),add_comm ((b:ℝ)*_)]
    exact e

end FourierSchur.InteractionLayerShare

end
end
