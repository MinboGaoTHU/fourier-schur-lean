import FourierSchur.AlphabetCircuits.Generators
import FourierSchur.CircuitPrimitives.SmallUniformBoost
import FourierSchur.PulseGeneration.Flag
import FourierSchur.Hecke.InitialState
import FourierSchur.RowOperations.RowHalvingPaidAssembly
import FourierSchur.RowOperations.RowRecursionSplitLength
import FourierSchur.Recursion.RecursionNodeTreeCost

-- Recursion Node Global Circuit
section

/-! The constants in the physical circuit estimate can be selected once
for the whole recursion. The schedules and their accuracy are then
determined by the parameters at the current node. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursionNode
open RowRecursionChild (Encoder)
open RowRecursionPrice (Supply tolerance boundary rows width Input)
open RecursionNodeRows (localCost)
open GateBounds (narrow)

theorem realize_uniform : ∃ k : Prices, ∀ A : ℝ, 1 ≤ A →
    ∀ {L m W : ℕ}, 100 ≤ L → 855+(A+1) ≤ (L:ℝ) → (m:ℝ) ≤ Real.exp L →
    1 ≤ W → W ≤ m → m ≤ 4^L →
    ∀ q ∈ program L m W, ∀ g, physical L m W A k q g →
      action L m W (Real.exp (-A*L)) q g := by
  obtain ⟨C,c,t⟩ := RecursionNodeRows.node_uniform 3 (by norm_num)
  obtain ⟨K,b,hb⟩ := uniform_terminal
  obtain ⟨p,hp⟩ := uniform_small
  refine ⟨⟨K,b,C,c,p⟩,?_⟩
  intro A ha L m W hl hL hm hw hm' hm'' q hq g h
  have h₄ : 4 ≤ L := by omega
  have h₇ : 7 ≤ (L:ℝ) := by exact_mod_cast (by omega : 7 ≤ L)
  have valid := (schedule h₄ hw hm' hm'').1 q hq
  cases q with
  | small =>
    have e := hp ha h₄ (by linarith) hw hm' hm'' hq
    apply GateBounds.reverse
    refine GateBounds.mono e h ?_
    rw [neg_mul]
    linarith [Real.exp_pos (-(A*L))]
  | leaf s v =>
    obtain ⟨hv,_,ho,hs,harea⟩ := valid
    intro hd
    have b' := hb ha (min m (s*v)) s v L (min_eq_right harea) hd hv ho
      (by linarith) (by linarith) (by exact_mod_cast hs)
    rw [neg_mul]
    exact RectEncoder.weaken b' h le_rfl
  | perm => exact h
  | extend u s v =>
    obtain ⟨hv,_,hi⟩ := valid
    obtain ⟨G,f,hg,hf,price⟩ := h
    have hs : s ≤ 2*m :=
      hi.upper.trans (Nat.mul_le_mul_left 2 (hi.site.trans (min_le_left _ _)))
    have he : ((s*v:ℕ):ℝ) ≤ Real.exp (3*L) := by
      rw [Nat.cast_mul,show 3*(L:ℝ) = L+L+L by ring,Real.exp_add, Real.exp_add]
      have h2 : (2:ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp (L:ℝ)]
      have ht : (s:ℝ) ≤ 2*m := by exact_mod_cast hs
      exact mul_le_mul (ht.trans (mul_le_mul h2 hm (by positivity) (by positivity)))
        ((Nat.cast_le.mpr (hv.trans hm')).trans hm) (by positivity) (by positivity)
    intro U E x y hx hy i j hpos
    have n := t (m:=m) A (by linarith) rfl hi he h₇ (by linarith) hx hy i hg j hf hpos
    exact RectEncoder.weaken n (add_le_add (add_le_add le_rfl price) le_rfl) le_rfl

end FourierSchur.RecursionNode

namespace FourierSchur.RecursionNode
open RowRecursionChild (Encoder)
open GateBounds (narrow)

theorem compile_program_uniform : ∃ k : Prices, ∀ A : ℝ, 0 < A →
    ∀ {L m W : ℕ}, 100 ≤ L → 855+(A+4+1) ≤ (L:ℝ) → (m:ℝ) ≤ Real.exp L →
    1 ≤ W → W ≤ m → m ≤ 4^L →
    ∀ g : Site → ℝ, (∀ q ∈ program L m W, physical L m W (A+4) k q (g q)) →
      (narrow Main.data m W).both ((program L m W).map g).sum (Real.exp (-A*L)) := by
  obtain ⟨k,t⟩ := realize_uniform
  refine ⟨k,?_⟩
  intro A ha L m W hL hb he hw hw' hm g f
  have r := execute (L:=L) (g:=g) (by omega) hw hw' hm (Real.exp_pos _).le
    (fun q hq => t (A+4) (by linarith) hL hb he hw hw' hm q hq _ (f q hq))
  obtain ⟨a,c,hc,hr⟩ := r
  have e := error_sum hL hw hw' hm he A
  exact ⟨a,c,hc,fun x y h n => ⟨(hr x y h n).1.trans e,(hr x y h n).2.trans e⟩⟩

end FourierSchur.RecursionNode

namespace FourierSchur.RecursionNode
open RowHalvingScale (Call tolerance calls base rect Valid scale)
open RowRecursionPrice (changes deformation boundary)
open GateBounds (narrow)
open RowRecursionChild (cap)
open InitSchedule (size fits precision)

theorem instantiate_uniform (p : Prices) :
    ∃ k : Rates, k.node = p ∧ ∀ A : ℝ, 0 ≤ A →
    ∀ {L m W : ℕ}, 100 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    16*(InitCapacity.factor A 2 + 1) ≤ (L:ℝ) → 855+(A+1) ≤ (L:ℝ) →
    ∀ q ∈ program L m W, ∃ J b : ℕ, timed L m A J b q ∧
    ∀ (G : Call → ℝ) (F : ℕ → ℕ → ℝ),
    feed L m J q G (tolerance A L) →
    (∀ i ∈ fourierChildren L m W,
      (narrow Main.data i.1 i.2).has (F i.1 i.2) (tolerance A L / 80)) →
    physical L m W A k.node q (bill L m W A k J b G F q) := by
  obtain ⟨K,C,e,c,t⟩ := perm_assembly_uniform
  refine ⟨⟨p,K,C,e,c⟩,rfl,?_⟩
  intro A ha L m W hL hw hw' hm he hl hb q hq
  cases q with
  | small => exact ⟨0,0,⟨rfl,rfl⟩,fun _ _ _ _ => le_rfl⟩
  | leaf => exact ⟨0,0,⟨rfl,rfl⟩,fun _ _ _ _ => le_rfl⟩
  | perm r v inv =>
    obtain ⟨J,b,hj,hf,hb',ht,hs,hn,hv,a⟩ := t A ha hL hw hw' hm he hl (by linarith) hq
    exact ⟨J,b,⟨hj,hf,hb',ht,hs,hn,hv⟩,a⟩
  | extend u s v =>
    refine ⟨0,0,⟨rfl,rfl⟩,?_⟩
    intro G F hg hF
    let z := boundary L (cap m s v) u v
    refine ⟨fun a => G (row L u s v a),F z (min W z),?_,?_,le_rfl⟩
    · intro a ha' hd
      have r := hg (row L u s v a) (List.mem_map.mpr ⟨a,ha',rfl⟩) hd
      exact RectEncoder.weaken r le_rfl (threshold_le A L)
    · exact GateBounds.mono (request_at hL hw hw' hm F hF _ (row_fourier_mem hq))
        le_rfl (div_le_div_of_nonneg_right (threshold_le A L) (by norm_num))

end FourierSchur.RecursionNode

namespace FourierSchur.RecursionNode
open RowHalvingScale (Call tolerance)
open GateBounds (narrow)

theorem recursive_circuit_uniform :
    ∃ k : Rates, ∀ A : ℝ, 0 < A → ∀ {L m W : ℕ}, 100 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L →
    (m:ℝ) ≤ Real.exp L → 16*(InitCapacity.factor (A+4) 2 + 1) ≤ (L:ℝ) →
    855+(A+4+1) ≤ (L:ℝ) →
    ∃ J b : Site → ℕ,
    (∀ q ∈ program L m W, timed L m (A+4) (J q) (b q) q) ∧
    (∀ i ∈ fourierChildren L m W, 2 ≤ i.1 ∧ i.1 < m ∧
      1 ≤ i.2 ∧ i.2 = min W i.1) ∧
    2 * ((fourierChildren L m W).map Prod.fst).sum ≤ m ∧
    ∀ (G : Site → Call → ℝ) (F : ℕ → ℕ → ℝ),
      (∀ q ∈ program L m W, feed L m (J q) q (G q) (tolerance (A+4) L)) →
      (∀ i ∈ fourierChildren L m W,
        (narrow Main.data i.1 i.2).has (F i.1 i.2) (tolerance (A+4) L / 80)) →
      (narrow Main.data m W).both
        ((program L m W).map (fun q => bill L m W (A+4) k (J q) (b q) (G q) F q)).sum
        (Real.exp (-A*L)) := by
  obtain ⟨p,t⟩ := compile_program_uniform
  obtain ⟨k,hk,r⟩ := instantiate_uniform p
  subst p
  refine ⟨k,?_⟩
  intro A ha L m W hl hw hw' hm he hb hL
  obtain ⟨_,hv,_,hs⟩ := valid_children hl hw hw' hm
  choose! J b hr using r (A+4) (by linarith) hl hw hw' hm he hb hL
  refine ⟨J,b,fun q hq => (hr q hq).1,hv,hs,?_⟩
  intro G F hg hf
  exact t A ha hl hL he hw hw' hm _ fun q hq => (hr q hq).2 (G q) F (hg q hq) hf

end FourierSchur.RecursionNode

/-! Explicit uniform bounds for the per-site overhead. Every coefficient
is independent of the precision exponent A.  The range 0 ≤ A ≤ L
covers every level of the physical recursion. -/
namespace FourierSchur.RecursionNode

def PowerBound (f : ℕ → ℝ → ℝ) : Prop :=
  ∃ c : ℕ, ∀ {L : ℕ} {A : ℝ}, 2 ≤ L → 0 ≤ A → A ≤ (L:ℝ) → |f L A| ≤ (L:ℝ)^c

namespace PowerBound
variable {f g : ℕ → ℝ → ℝ}

theorem fixed (x : ℝ) : PowerBound (fun _ _ => x) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt |x| (show (1:ℝ) < 2 by norm_num)
  exact ⟨n,fun {_ _} hl _ _ => hn.le.trans
    (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hl) _)⟩

theorem size : PowerBound (fun L _ => (L:ℝ)) :=
  ⟨1,fun {_ _} _ _ _ => by simp⟩

theorem precision : PowerBound (fun _ A => A) :=
  ⟨1,fun {_ _} _ ha ht => by simpa only [abs_of_nonneg ha,pow_one] using ht⟩

theorem add (hf : PowerBound f) (hg : PowerBound g) :
    PowerBound (fun L A => f L A + g L A) := by
  obtain ⟨a,h⟩ := hf
  obtain ⟨b,i⟩ := hg
  refine ⟨max a b+1,?_⟩
  intro L A hl ha ht
  have he : (2:ℝ) ≤ L := by exact_mod_cast hl
  have hp : 1 ≤ (L:ℝ) := by linarith
  have hx := (h hl ha ht).trans (pow_le_pow_right₀ hp (le_max_left a b))
  have hy := (i hl ha ht).trans (pow_le_pow_right₀ hp (le_max_right a b))
  rw [pow_succ]
  refine (abs_add_le _ _).trans ((add_le_add hx hy).trans ?_)
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem mul (hf : PowerBound f) (hg : PowerBound g) :
    PowerBound (fun L A => f L A * g L A) := by
  obtain ⟨a,h⟩ := hf
  obtain ⟨b,i⟩ := hg
  refine ⟨a+b,?_⟩
  intro L A hl ha ht
  rw [abs_mul,pow_add]
  exact mul_le_mul (h hl ha ht) (i hl ha ht) (by positivity) (by positivity)

theorem pow (hf : PowerBound f) (k : ℕ) : PowerBound (fun L A => f L A ^ k) := by
  obtain ⟨a,h⟩ := hf
  refine ⟨a*k,?_⟩
  intro L A hl ha ht
  rw [abs_pow,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (h hl ha ht) _

end PowerBound

open PowerBound (fixed size)

theorem raw_power (k : Rates) : PowerBound (fun L A => rawPrice L A k) := by
  have hs := ((fixed 20).mul size).pow k.node.smallPower
  have hl := (fixed |k.node.leaf|).mul (size.pow k.node.leafPower)
  have hr := ((fixed (24 * 15000000 * (2*|(1:ℝ)|+3)^3)).mul (size.pow 3)).add
    ((fixed |k.node.row|).mul (size.pow k.node.rowPower))
  have hf := (((fixed (6*2)).add ((fixed 4).mul PowerBound.precision)).add (fixed 16))
  have h₁ := (fixed (3*10^53*↑(1:ℕ))).mul ((hf.mul size).pow 20)
  have h₂ := (fixed (22*|k.K| *↑(1:ℕ))).mul (size.pow k.e)
  have h₃ := (fixed (22*|k.C| *↑(1:ℕ))).mul (size.pow k.c)
  have h₄ := (fixed (4035000000*(2*|(2:ℝ)|+3)^3*↑(1:ℕ))).mul (size.pow 3)
  exact ((hs.add hl).add hr).add ((((h₁.add h₂).add h₃).add h₄).add (size.pow 9))

theorem rawPrice_le (k : Rates) :
    ∃ c : ℕ, ∀ {L : ℕ} {A : ℝ}, 2 ≤ L → 0 ≤ A → A ≤ (L:ℝ) → rawPrice L A k ≤ (L:ℝ)^c := by
  obtain ⟨c,h⟩ := raw_power k
  exact ⟨c,fun {_ _} hl ha ht => (le_abs_self _).trans (h hl ha ht)⟩

end FourierSchur.RecursionNode
/-! Sum the ordinary-site upper bounds over the actual lists.
No multiplicity assumptions are needed about coincident requests. -/
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call)
variable {L m W : ℕ} {A : ℝ}

def basisInvoice (L m : ℕ) (J : Site → ℕ) (G : Site → Call → ℝ) (xs : List Site) :=
  (xs.map (fun q => ((batch L m (J q) q).map (fun a => |G q a|)).sum)).sum

theorem ordinary_sum (hL : 100 ≤ L) (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hw : W ≤ m) (k : Rates) (J b : Site → ℕ) (G : Site → Call → ℝ)
    (xs : List Site) (hv : ∀ q ∈ xs, q.Valid L m W)
    (ht : ∀ q ∈ xs, timed L m A (J q) (b q) q) :
    (xs.map (fun q => bill L m W A k (J q) (b q) (G q) 0 q)).sum ≤
      load m xs * rawPrice L A k + 22 * basisInvoice L m J G xs := by
  induction xs with
  | nil => simp [load,basisInvoice]
  | cons q xs ih =>
    have hh := ih (fun q' h => hv q' (List.mem_cons_of_mem _ h))
      (fun q' h => ht q' (List.mem_cons_of_mem _ h))
    have hx := bill_zero_le hL hm he hw (hv q List.mem_cons_self)
      (ht q List.mem_cons_self) k (G q)
    simp only [load,basisInvoice,List.map_cons,List.sum_cons,Nat.cast_add] at hh ⊢
    linarith only [hh,hx]

theorem global_sum (hL : 100 ≤ L) (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hw : 1 ≤ W) (hw' : W ≤ m) (k : Rates) (J b : Site → ℕ)
    (G : Site → Call → ℝ) (F : ℕ → ℕ → ℝ)
    (ht : ∀ q ∈ program L m W, timed L m A (J q) (b q) q)
    (hf : ∀ i ∈ fourierChildren L m W, 0 ≤ F i.1 i.2) :
    ((program L m W).map (fun q => bill L m W A k (J q) (b q) (G q) F q)).sum ≤
      m * ((factor L:ℝ)*rawPrice L A k) +
        22 * basisInvoice L m J G (program L m W) +
        22 * ((fourierChildren L m W).map (fun i => F i.1 i.2)).sum := by
  obtain ⟨hv,hb⟩ := schedule (by omega : 4 ≤ L) hw hw' hm
  refine (bill_sum_le A k J b G F hf).trans (add_le_add ?_ le_rfl)
  refine (ordinary_sum hL hm he hw' k J b G _ hv ht).trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (raw_nonneg L A k)).trans_eq ?_
  rw [Nat.cast_mul]
  ring

end FourierSchur.RecursionNode
/-! All ordinary gates are bounded independently of the basis-change
prices. For a fully expanded tree the remaining rate is computed from
the actual list of requested basis changes. -/
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call tolerance)
variable {L m W c : ℕ} {A P : ℝ}

def peakRate (G : Request → ℝ) : List Request → ℝ
  | [] => 0
  | r :: rs => max (|G r| / (r.1.change.cap:ℝ)) (peakRate G rs)

theorem peakRate_nonneg (G : Request → ℝ) (rs : List Request) : 0 ≤ peakRate G rs := by
  cases rs with
  | nil => exact le_rfl
  | cons r rs =>
    exact le_trans (by positivity : 0 ≤ |G r| / (r.1.change.cap:ℝ)) (le_max_left _ _)

theorem peakRate_le (G : Request → ℝ) {rs : List Request} {r : Request} (hr : r ∈ rs) :
    |G r| / (r.1.change.cap:ℝ) ≤ peakRate G rs := by
  induction rs with
  | nil => contradiction
  | cons q rs ih =>
    rw [peakRate]
    rcases List.mem_cons.mp hr with rfl | hr
    · exact le_max_left _ _
    · exact (ih hr).trans (le_max_right _ _)

def treeRate (L c : ℕ) (P : ℝ) := (factor L:ℝ) * ((L:ℝ)^c + 22*((L:ℝ)^2*P))

theorem treeRate_nonneg (L c : ℕ) (hp : 0 ≤ P) : 0 ≤ treeRate L c P := by
  unfold treeRate
  positivity

theorem sum_batch_le {xs : List Call} (g : Call → ℝ) (H : ℝ) (hg : ∀ a ∈ xs, |g a| ≤ H) :
    (xs.map (fun a => |g a|)).sum ≤ (xs.length:ℝ)*H := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm (_*H)]
    exact add_le_add (hg _ List.mem_cons_self) (ih fun z hz => hg z (List.mem_cons_of_mem _ hz))

theorem sum_basis_le (J : Site → ℕ) (G : Site → Call → ℝ)
    (xs : List Site)
    (hh : ∀ q ∈ xs, ((batch L m (J q) q).map fun a => |G q a|).sum ≤
      (q.cap m:ℝ)*((L:ℝ)^2*P)) :
    basisInvoice L m J G xs ≤ (load m xs:ℝ) * ((L:ℝ)^2*P) := by
  induction xs with
  | nil => simp [load,basisInvoice]
  | cons q xs ih =>
    have hx := ih (fun q' hq => hh q' (List.mem_cons_of_mem _ hq))
    simp only [load,basisInvoice,List.map_cons,List.sum_cons,Nat.cast_add,add_mul] at hx ⊢
    exact add_le_add (hh _ List.mem_cons_self) hx

theorem local_ledger (hL : 100 ≤ L) (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hw : 1 ≤ W) (hw' : W ≤ m) (hfactor : 16*(InitCapacity.factor A 2+1) ≤ (L:ℝ))
    (k : Rates) (hk : rawPrice L A k ≤ (L:ℝ)^c)
    (J b : Site → ℕ) (ht : ∀ q ∈ program L m W, timed L m A (J q) (b q) q)
    (G : Request → ℝ) (hp : 0 ≤ P)
    (hg : ∀ q ∈ program L m W, ∀ a ∈ batch L m (J q) q,
      |G (a,tolerance A L)| / (a.change.cap:ℝ) ≤ P) :
    ((program L m W).map (fun q => bill L m W A k (J q) (b q)
      (fun a => G (a,tolerance A L)) 0 q)).sum ≤ treeRate L c P * m := by
  let g := fun (_ : Site) (a : Call) => G (a,tolerance A L)
  obtain ⟨hv,hs⟩ := schedule (by omega : 4 ≤ L) hw hw' hm
  have hb : basisInvoice L m J g (program L m W) ≤
      (load m (program L m W):ℝ) * ((L:ℝ)^2*P) := by
    apply sum_basis_le
    intro q hq
    have hM : 0 < (q.cap m:ℝ) := by
      exact_mod_cast (geometry q (hv _ hq)).2.2.2.2
    have hx : ((batch L m (J q) q).length:ℝ) ≤ (L:ℝ)^2 := by
      exact_mod_cast batch_size hL hfactor (ht _ hq)
    refine (sum_batch_le (g q) (P*q.cap m) ?_).trans ?_
    · intro a ha
      have ha' := hg q hq a ha
      rw [(batch_valid hL hw hw' hm he hq (ht _ hq) a ha).1] at ha'
      exact (div_le_iff₀ hM).mp ha'
    · exact (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ P*q.cap m)).trans_eq (by ring)
  have hy := ordinary_sum hL hm he hw' k J b g _ hv ht
  have hz : (load m (program L m W):ℝ) ≤ factor L * (m:ℝ) := by exact_mod_cast hs
  refine hy.trans ((add_le_add (mul_le_mul_of_nonneg_left hk (by positivity))
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 22))).trans ?_)
  rw [mul_left_comm (22:ℝ) (load m (program L m W):ℝ),← mul_add,treeRate]
  exact (mul_le_mul_of_nonneg_right hz (by positivity)).trans_eq (by ring)

end FourierSchur.RecursionNode

end
end

-- Small Uniform Exchange
section

/-! # A binary wire relabeling exchanging two leading registers and fixing the scratch bank -/
set_option autoImplicit false
set_option maxHeartbeats 230000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open Control (pack)
open NandCompiler (clean_ket)

def shuffleIndex (p : ℕ × ℕ) (j : ℕ) :=
  if j < p.2 then p.1 + j else if j < p.2+p.1 then j-p.2 else j

theorem shuffle_fast : Fast (fun z : (ℕ × ℕ) × ℕ => shuffleIndex z.1 z.2) := by
  have h := fast_id (α:=(ℕ × ℕ) × ℕ)
  have hm := h.fst.snd
  have hn := h.fst.fst
  have hj := h.snd
  exact A2TM.choose (EffectiveLibraryBinary.nat_lt.comp (hj.pair hm)) (nplus hn hj)
    (A2TM.choose (EffectiveLibraryBinary.nat_lt.comp (hj.pair (nplus hm hn)))
      (nat_sub.comp (hj.pair hm)) hj)

theorem exchange_exists (h : n+m ≤ N) :
    ∃ L : Layout N N 0, ∀ j, (L (.inl j)).val = shuffleIndex (n,m) j.val := by
  let w : Fin N ↪ Fin N := {
    toFun := fun j => ⟨shuffleIndex (n,m) j.val,by
      simp only [shuffleIndex]; split_ifs <;> omega⟩
    inj' := by
      intro i j h'
      have e : shuffleIndex (n,m) i.val = shuffleIndex (n,m) j.val := congrArg Fin.val h'
      apply Fin.ext
      simp only [shuffleIndex] at e
      split_ifs at e <;> omega }
  obtain ⟨r,L,hL⟩ := Model.layout_exists w
  have ht := Fintype.card_congr L
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ht
  have hr : r = 0 := by omega
  subst r
  exact ⟨L,fun j => congrArg Fin.val (hL j)⟩

def exchange (h : n+m ≤ N) := (exchange_exists h).choose

theorem exchange_val (h : n+m ≤ N) (j : Fin N) :
    (exchange h (.inl j)).val = shuffleIndex (n,m) j.val := (exchange_exists h).choose_spec j

theorem exchange_word (h : n+m ≤ N) (x : Bits n) (y : Bits m) :
    slot (exchange h) (zeros 0)
      (ReachPad (show m+n ≤ N by omega) (ket (join y x))) =
      ReachPad h (ket (join x y)) := by
  rw [ReachPad_ket,slot_ket,ReachPad_ket]
  congr 1
  funext i
  obtain ⟨j,rfl⟩ := (exchange h).surjective i
  cases j with
  | inr j => exact Fin.elim0 j
  | inl j =>
    rw [pack_left]
    have e := exchange_val h j
    simp only [shuffleIndex] at e
    by_cases hj : j.val < m
    · rw [if_pos hj] at e
      rw [dif_pos (show j.val < m+n by omega),dif_pos (show (exchange h (.inl j)).val < n+m by omega)]
      let r : Fin m := ⟨j.val,hj⟩
      exact (join_left y x r).trans (by
        rw [show (⟨(exchange h (.inl j)).val,by omega⟩ : Fin (n+m)) = right n m r from Fin.ext e,
          join_right])
    rw [if_neg hj] at e
    by_cases hk : j.val < m+n
    · rw [if_pos hk] at e
      rw [dif_pos hk,dif_pos (show (exchange h (.inl j)).val < n+m by omega)]
      let r : Fin n := ⟨j.val-m,by omega⟩
      have he : (⟨j.val,hk⟩ : Fin (m+n)) = right m n r :=
        Fin.ext (show j.val = m + (j.val-m) by omega)
      rw [he,join_right]
      exact (congrArg (join x y) (show (⟨(exchange h (.inl j)).val,by omega⟩ : Fin (n+m))
        = left n m r from Fin.ext e)).trans (join_left _ _ _) |>.symm
    rw [if_neg hk] at e
    rw [dif_neg hk,dif_neg (show ¬(exchange h (.inl j)).val < n+m by omega)]

theorem uniform_exchange {w u v : ℕ → ℕ} {C : ∀ q, Circuit (w q)}
    (hw : Fast w) (hu : Fast u) (hv : Fast v) (h : ∀ q, u q+v q ≤ w q)
    (hc : Uniform parameters w C) :
    Uniform parameters w (fun q => place (exchange (h q)) (C q)) := by
  have hk := binary_k C
  have ht := (fast_unsigned.comp hw).apply (u:=Prod.fst) hk
  have hp := (hu.pair hv).apply (u:=Prod.fst) hk
  exact uniform_place (u:=w) (a:=fun _ => 0) hc (fun q => exchange (h q))
    (fun q => (u q,v q)) shuffleIndex shuffle_fast (fun _ _ => exchange_val _ _) ht hp

end FourierSchur.SmallUniform

end
end

-- Pulse Compact Wires
section

/-! # The actual subword on the physical data, control and flag wires -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseCompact
open Model DigitalPulse BitCircuit SmallCycleControl ShearGatesWords TensorCall
open scoped Classical Matrix
variable {K n m N b d u : ℕ}

abbrev wires (K b d : ℕ) :=
  registers (K+b^2) + (width (Block b (d+3)) + InputWidth (b^2) b)

def port (K : ℕ) (e : Fin u ↪ Fin b) (hb : 2 ≤ b) (h : n ≤ b^2)
    (H : Block b (d+3)) : V n u →ₗ[ℂ] Space (wires K b d) where
  toFun v := tagged (off (k:=K+b^2) ⟨n,by omega⟩)
    (packet hb (l:=b^2) ⟨n,by omega⟩ H (wordInclusion n e *ᵥ v.ofLp))
  map_add' v w := by
    simp only [tagged,packet,fixedSrc,WithLp.ofLp_add,Matrix.mulVec_add,
      Pi.add_apply,add_smul,Finset.sum_add_distrib,map_add]
  map_smul' z v := by
    simp only [tagged,packet,WithLp.ofLp_smul,Matrix.mulVec_smul,
      RingHom.id_apply]
    rw [← map_smul,← map_smul,← fixed_src_smul]

theorem port_norm [NeZero u] (K : ℕ) (e : Fin u ↪ Fin b) (hb : 2 ≤ b) (h : n ≤ b^2)
    (H : Block b (d+3)) (v : V n u) : ‖port K e hb h H v‖ = ‖v‖ := by
  let P := port K e hb h H
  rw [← sub_zero (P v),← P.map_zero]
  change ‖tagged _ _ - tagged _ _‖ = _
  unfold tagged
  rw [← map_sub,LinearIsometry.norm_map,packet_norm]
  simp only [WithLp.ofLp_zero,Matrix.mulVec_zero,sub_zero]
  exact encodeWord_norm e v

theorem extend_error {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P Q : E →ₗ[ℂ] Space n) (h : n ≤ N) (c : Circuit N) (δ : ℝ)
    (he : ∀ x, ‖x‖ = 1 → ‖run c (ReachPad h (P x)) - ReachPad h (Q x)‖ ≤ δ)
    (v : E) : ‖run c (ReachPad h (P v)) - ReachPad h (Q v)‖ ≤ ‖v‖ * δ := by
  let T := (run c).toLinearEquiv.toLinearMap.comp ((ReachPad h).toLinearMap.comp P) -
    (ReachPad h).toLinearMap.comp Q
  exact HaarDynamics.norm_bound_on_unit T he v

end FourierSchur.PulseCompact

end
end

-- Pulse Route Physical
section

/-!
# Clean reversible all-group routing for Algorithm 7.2

The input stores the actual word. For a dense bank the address vector
is synthesized as a constant and erased on return. The sparse interface
also allows the address list in coherent superposition.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
open FourierSchur.PulseSparse (Requests codeQ constant)
namespace FourierSchur.PulseRoute

abbrev Packet (p w k m : ℕ) := (Fin m → Word (p+1)) × Source p w k

def inputWidth (p w k m : ℕ) := m*(p+1)+k*(p+w+1)

def outputWidth (p w k m B : ℕ) := (m*(p+1)+k*(p+(widthN (k+m)+(w+1))))+
  m*(widthN (k+m)+B*(w+1))

def price (p w k m B : ℕ) := 192*(2+forwardCost p w k m B+reverseCost p w k m B) +
  3*(inputWidth p w k m+outputWidth p w k m B)

theorem source_width (p w k : ℕ) : width (Source p w k) = k*(p+w+1) := by
  rw [width_function,Fintype.card_fin]
  change k * Nat.clog 2 (2*(2^p*2^w)) = _
  rw [← pow_add,← pow_succ',Nat.clog_pow _ _ (by decide)]

theorem packet_width (p w k m : ℕ) : width (Packet p w k m) = inputWidth p w k m := by
  rw [width_product,source_width,width_function,Fintype.card_fin,SortedJoin.width_word]
  rfl

theorem output_width (p w k m B : ℕ) : width (Layout p w k m B) = outputWidth p w k m B := by
  simp only [Layout,Count,width_product,width_function,Fintype.card_fin,SortedJoin.width_word,
    outputWidth]

theorem dense_forward (p w k B : ℕ) :
    From (fun x : Source p w k => x) (dense B) (2+forwardCost p w k (2^p) B) := by
  let u := fun x : Source p w k => x
  have h := (constant u (codeQ (allGroups p))).pair (From.self u)
  exact h.trans ((forward p w k (2^p) B).restrict (fun x => (allGroups p,x)))

theorem dense_backward (p w k B : ℕ) :
    From (dense (p:=p) (w:=w) (k:=k) B) (fun x => x) (reverseCost p w k (2^p) B) :=
  ((backward p w k (2^p) B).restrict (fun x => (allGroups p,x))).snd

theorem circuit (p w k m B : ℕ) :
    Reach (fun z : Case p w k m => NandCompiler.ket (code (raw z)))
      (fun z => NandCompiler.ket (code (routed B z))) (price p w k m B) := by
  apply (Reach.of_from (forward p w k m B) (backward p w k m B)).mono
  change _ + 3*(width (Packet p w k m)+width (Layout p w k m B)) ≤ _
  rw [packet_width,output_width]
  unfold price
  omega

theorem dense_circuit (p w k B : ℕ) :
    Reach (fun x : Source p w k => NandCompiler.ket (code x))
      (fun x => NandCompiler.ket (code (dense B x))) (price p w k (2^p) B) := by
  apply (Reach.of_from (dense_forward p w k B) (dense_backward p w k B)).mono
  rw [source_width,output_width]
  unfold price inputWidth
  omega

theorem physical (p w k m B : ℕ) :
    PhysicalRouting.Reversible (raw (p:=p) (w:=w) (k:=k) (m:=m)) (routed B)
      (price p w k m B) := by
  refine PhysicalRouting.realize (forward p w k m B) (backward p w k m B) _ ?_
  change _ + width (Packet p w k m)+width (Layout p w k m B) ≤ _
  rw [packet_width,output_width]
  unfold price
  omega

theorem dense_physical (p w k B : ℕ) :
    PhysicalRouting.Reversible (fun x : Source p w k => x) (dense B) (price p w k (2^p) B) := by
  refine PhysicalRouting.realize (dense_forward p w k B) (dense_backward p w k B) _ ?_
  rw [source_width,output_width]
  unfold price inputWidth
  omega

end FourierSchur.PulseRoute

end
end

-- Original Alphabet Calls
section

/-! # Actual padded-loop calls and their concatenation

All errors are compared in the joint data, seed and oscillator norm.
No moment or support assumption is made on the propagated error vector.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open HaarLoops HaarDynamics HaarFinalParam FockUnitary PaddedPhysical
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {g r n k l j L K d : ℕ} {C A a : ℝ}

section Linear
variable {E W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem isometry_of_unit (T : E →ₗ[ℂ] W) (hT : ∀ x, ‖x‖ = 1 → ‖T x‖ = 1) (x : E) :
    ‖T x‖ = ‖x‖ := by
  by_cases hz : x = 0
  · rw [hz,map_zero,norm_zero,norm_zero]
  have hn := norm_ne_zero_iff.mpr hz
  let c := (‖x‖:ℂ)⁻¹
  have hc : ‖c‖ = ‖x‖⁻¹ := by
    rw [show c = (‖x‖:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  have hu : ‖c • x‖ = 1 := by rw [norm_smul,hc,inv_mul_cancel₀ hn]
  have he := hT _ hu
  rw [map_smul,norm_smul,hc,← div_eq_inv_mul,div_eq_iff hn,one_mul] at he
  exact he

def execute (R : Fin 2 → ℝ → Module.End ℂ W) : Pulse.Word (Fin 2) → Module.End ℂ W
  | [] => 1
  | (i,t) :: p => execute R p * R i t

theorem execute_norm (R : Fin 2 → ℝ → Module.End ℂ W)
    (hR : ∀ i t x, ‖R i t x‖ = ‖x‖) (p : Pulse.Word (Fin 2)) (x : W) :
    ‖execute R p x‖ = ‖x‖ := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨i,t⟩ := a
    rw [execute,Module.End.mul_apply,ih,hR]

theorem compare_calls {X : Fin 2 → Module.End ℂ E} (F : Duhamel.Flow X)
    (R : Fin 2 → ℝ → Module.End ℂ W) (e : E →ₗ[ℂ] W) (P : E → Prop) (ε : ℝ)
    (hR : ∀ i t x, ‖R i t x‖ = ‖x‖) (hP : ∀ i t x, P x → P (F.P i t x))
    (hε : ∀ i t, |t| ≤ 1 → ∀ x, P x → ‖R i t (e x) - e (F.P i t x)‖ ≤ ε)
    (p : Pulse.Word (Fin 2)) (ht : ∀ b ∈ p, |b.2| ≤ 1) (x : E) (hx : P x) :
    ‖execute R p (e x) - e (Duhamel.evolve F p 1 x)‖ ≤ p.length * ε := by
  induction p generalizing x with
  | nil => simp [execute,Duhamel.evolve]
  | cons b p ih =>
    obtain ⟨i,t⟩ := b
    rw [execute,Duhamel.evolve,Module.End.mul_apply,Module.End.mul_apply,mul_one,
      List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (execute R p (e (F.P i t x))) _).trans ?_
    rw [← map_sub,execute_norm R hR]
    exact add_le_add (hε i t (ht (i,t) (by simp)) x hx)
      (ih (fun a ha => ht a (by simp [ha])) _ (hP i t x hx))

end Linear

def blockRun (k l g r n L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool)
    (y : ℝ) : Module.End ℂ (Space k l g r n) :=
  let N := repetitions L A a
  (Duhamel.evolve (E:=Space k l g r n) (flow k l n (chosen r hg dual))
    (schedule L dual y) (PaddedTime.scale y N)) ^ N

theorem pow_norm {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (F : Module.End ℂ W) (hF : ∀ x, ‖F x‖ = ‖x‖) (n : ℕ) (x : W) :
    ‖(F^n) x‖ = ‖x‖ := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ',Module.End.mul_apply,hF,ih]

theorem blockRun_norm (L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (y : ℝ)
    (v : Space k l g r n) : ‖blockRun k l g r n L A a hg dual y v‖ = ‖v‖ :=
  pow_norm (W:=Space k l g r n) _ (Duhamel.evolve_norm (E:=Space k l g r n) _ _ _) _ _

theorem preparation_apply (dual : Bool) (D : Haar.Design (g*r)) (v : States k l g r) :
    preparation k l g r dual D v = prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D v := rfl

theorem preparation_unit (dual : Bool) (D : Haar.Design (g*r)) (v : States k l g r) (hv : ‖v‖ = 1) :
    ‖preparation k l g r dual D v‖ = 1 :=
  prepare_norm (k:=k) (l:=l) (g:=g) (r:=r) dual D v hv

theorem preparation_isometry (dual : Bool) (D : Haar.Design (g*r)) (v : States k l g r) :
    ‖preparation k l g r dual D v‖ = ‖v‖ := by
  by_cases hz : v = 0
  · rw [hz,map_zero,norm_zero,norm_zero]
  have hn := norm_ne_zero_iff.mpr hz
  let c := (‖v‖:ℂ)⁻¹
  have hc : ‖c‖ = ‖v‖⁻¹ := by
    rw [show c = (‖v‖:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  have hu : ‖c • v‖ = 1 := by rw [norm_smul,hc,inv_mul_cancel₀ hn]
  have he := preparation_unit (k:=k) (l:=l) (g:=g) (r:=r) dual D _ hu
  rw [map_smul,norm_smul,hc,← div_eq_inv_mul,div_eq_iff hn,one_mul] at he
  exact he

def call (k l L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b) (h : j ≤ g*r)
    (D : Haar.Design (g*r)) (i : Fin 2) (t : ℝ) : Module.End ℂ (Space k l g r D.n) :=
  let R := blockRun k l g r D.n L A a hg true t
  let U := seedParity (g:=g) (r:=r) k l h D
  if i = 0 then R else U * R * U

theorem call_norm (L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b) (h : j ≤ g*r)
    (D : Haar.Design (g*r)) (i : Fin 2) (t : ℝ) (v : Space k l g r D.n) :
    ‖call k l L A a hg h D i t v‖ = ‖v‖ := by
  rw [call]
  split
  · exact blockRun_norm (k:=k) (l:=l) (g:=g) (r:=r) _ _ _ _ _ _ _
  · rw [Module.End.mul_apply,Module.End.mul_apply,seedParity_norm,blockRun_norm,seedParity_norm]

theorem call_error [NeZero g] [NeZero r]
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (h : j ≤ g*r) (D : Haar.Design (g*r))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (he : (2*(countPower+4+smallPower (A+1) (a+1)*4))^2 ≤ L)
    (i : Fin 2) (t : ℝ) (ht : |t| ≤ 1) (v : States k l g r) (hv : SetZero v ∧ ‖v‖ = 1) :
    let e := preparation k l g r true D
    ‖call k l L A a (chosen_count hg) h D i t (e v) -
      e ((pulseFlow k l h).P i t v)‖ ≤ Real.exp (-A*L) := by
  intro e
  have hs' : d ≤ g*r := by
    rw [hg,hr,Moments.group_partition]
    exact (padded_size hL ha hs).1
  have ht' : |t| ≤ ((g*r:ℕ):ℝ)/d := ht.trans
    ((one_le_div (by exact_mod_cast hd : 0 < (d:ℝ))).mpr (by exact_mod_cast hs'))
  let B := blockRun k l g r D.n L A a (chosen_count hg) true t
  let Q := QueryPrecision.evolution (blockHamiltonian k l (g*r) true) (g*r:ℕ) t
  have hb (x : States k l g r) (hx : SetZero x) (hn : ‖x‖ = 1) :
      ‖B (e x) - e (Q x)‖ ≤ Real.exp (-A*L) := by
    unfold e
    rw [preparation_apply,preparation_apply]
    exact continuous_loop (k:=k) (l:=l) (g:=g) (r:=r) (a:=a) (A:=A) hg hr true t D x hx
      hL ha hl hd hs hC hD hk hk' hn ht' he
  rw [call,pulse_actual]
  split
  · exact hb v hv.1 hv.2
  · let P := parity k l (g*r) (inside h)
    let U := seedParity (g:=g) (r:=r) k l h D
    have hu (x : States k l g r) : U (e x) = e (P x) :=
      seedParity_prepare (g:=g) (r:=r) h D x
    have hn : ‖P v‖ = 1 :=
      (ContinuousLinearMap.norm_map_of_mem_unitary (parity_unitary k l (g*r) (inside h)) v).trans hv.2
    change ‖U (B (U (e v))) - e (P (Q (P v)))‖ ≤ _
    rw [hu,← hu (Q (P v)),← map_sub]
    exact (seedParity_norm (k:=k) (l:=l) (g:=g) (r:=r) h D _).trans_le
      (hb _ (parity_zero h _ hv.1) hn)

end FourierSchur.OriginalAlphabet

end
end

-- Original Alphabet Readout
section

/-! # Applying and reversing the actual controlled basis change

The common work state is the coherent design register tensored with the
oscillator vacuum. It is independent of both words and of the input time.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open HaarLoops HaarPulse FockUnitary HaarDynamics HaarTail
open scoped TensorProduct
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {g r k l : ℕ}

def writeBasis (k l g r : ℕ) (dual : Bool) (D : Haar.Design (g*r)) :
    Module.End ℂ (PaddedPhysical.Space k l g r D.n) :=
  seedData g r (fun z => HaarPair.basisChange k l dual (D.U z))

def readBasis (k l g r : ℕ) (dual : Bool) (D : Haar.Design (g*r)) :
    Module.End ℂ (PaddedPhysical.Space k l g r D.n) :=
  seedData g r (fun z => star (HaarPair.basisChange k l dual (D.U z)))

theorem change_unitary (k l g r : ℕ) (dual : Bool) (D : Haar.Design (g*r)) (z : Fin D.n) :
    HaarPair.basisChange k l dual (D.U z) ∈ unitary (HaarTrace.Op (States k l g r)) :=
  unitary_of_inner _ (HaarPair.basisChange_inner dual (D.U z))

theorem read_norm (dual : Bool) (D : Haar.Design (g*r)) (v : PaddedPhysical.Space k l g r D.n) :
    ‖readBasis k l g r dual D v‖ = ‖v‖ :=
  seedData_norm g r (E:=States k l g r)
    (fun z => star (HaarPair.basisChange k l dual (D.U z)))
    (fun z => Unitary.star_mem (change_unitary k l g r dual D z)) v

theorem seed_undo {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {n : ℕ} (g r : ℕ)
    (U : Fin n → HaarTrace.Op E) (hU : ∀ z, U z ∈ unitary (HaarTrace.Op E))
    (v : Multi (Fin n) (filtration E g r).V) :
    seedData g r (fun z => star (U z)) (seedData g r U v) = v := by
  apply PiLp.ext
  intro z
  let T := liftData E g r
  change T (star (U z)) (T (U z) (v z)) = v z
  rw [← Module.End.mul_apply,← map_mul,Unitary.star_mul_self_of_mem (hU z),map_one,Module.End.one_apply]

theorem read_write (dual : Bool) (D : Haar.Design (g*r)) (v : PaddedPhysical.Space k l g r D.n) :
    readBasis k l g r dual D (writeBasis k l g r dual D v) = v :=
  seed_undo (E:=States k l g r) g r (fun z => HaarPair.basisChange k l dual (D.U z))
    (change_unitary k l g r dual D) v

def ready (k l g r : ℕ) (D : Haar.Design (g*r)) :
    States k l g r →ₗ[ℂ] PaddedPhysical.Space k l g r D.n where
  toFun v := WithLp.toLp 2 fun z => (Pulse.family k l g r).incl (initial g r (retained D v z))
  map_add' v w := by
    apply PiLp.ext
    intro z
    simp only [PiLp.add_apply,initial,retained,smul_add,
      TensorProduct.add_tmul,map_add]
  map_smul' c v := by
    apply PiLp.ext
    intro z
    have he : retained D (c • v) z = c • retained D v z := smul_comm _ _ _
    simp only [PiLp.smul_apply,initial,he,RingHom.id_apply,
      ← TensorProduct.smul_tmul',map_smul]

theorem write_ready (dual : Bool) (D : Haar.Design (g*r)) (v : States k l g r) :
    writeBasis k l g r dual D (ready k l g r D v) = PaddedPhysical.preparation k l g r dual D v := by
  apply PiLp.ext
  intro z
  exact lift_initial (E:=States k l g r) g r (HaarPair.basisChange k l dual (D.U z))
    (retained D v z)

theorem read_preparation (dual : Bool) (D : Haar.Design (g*r)) (v : States k l g r) :
    readBasis k l g r dual D (PaddedPhysical.preparation k l g r dual D v) = ready k l g r D v := by
  rw [← write_ready,read_write]

end FourierSchur.OriginalAlphabet

end
end

-- Recursion Node Batch Deploy
section

/-! Finite device banks for the physical slot interface of Section 7.
The uniform square-price witness exists for every finite alphabet range.
It is never used in place of the actual recursive invoice. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.RecursionNode
open QueryPhysical (Library Priced Proposition71)
open QuerySegmentsBank (Bank)
variable {s k M r D G : ℕ} {B p δ bits ε : ℝ} {g : ℕ → ℕ → ℝ}

def capped (N : ℕ) (lib : Library) : Library :=
  fun n a c => a ≤ N ∧ lib n a c

theorem Weighted.cap {lib : Library} {w : ℕ → ℝ} (h : Weighted lib w) (N : ℕ) :
    Weighted (capped N lib) w := fun _ _ _ hh => h _ _ _ hh.2

theorem devices_priced (N s : ℕ) (B p δ bits : ℝ) (g : ℕ → ℕ → ℝ) :
    ∃ R : ℕ, Priced (capped N (DevicesAt s B p δ bits g)) R := by
  let w := devicePrice s B p g
  refine ⟨∑ i ∈ Finset.range (N+1), ⌈w i⌉₊,?_⟩
  intro n a c h
  have hi := (devices_weighted s B p δ bits g).cap N _ _ _ h
  have hh : c.length ≤ ⌈w a⌉₊ :=
    Nat.cast_le.mp (hi.trans (Nat.le_ceil _))
  have hf := Finset.single_le_sum (f:=fun i => ⌈w i⌉₊)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le h.1))
  obtain ⟨ha,_⟩ := h.2
  exact (hh.trans hf).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))

theorem devices_bank (N s : ℕ) (B p δ bits : ℝ) (g : ℕ → ℕ → ℝ) :
    ∃ R : ℕ, ∀ {k M r D G : ℕ} {ε : ℝ}, 0 ≤ ε → 0 < M → 0 < r → r ≤ D →
      Proposition71 (capped N (DevicesAt s B p δ bits g)) k M r D G ε →
      Bank (capped N (DevicesAt s B p δ bits g)) k M r D G R ε := by
  obtain ⟨R,hp⟩ := devices_priced N s B p δ bits g
  exact ⟨R,fun {_ _ _ _ _ _} he hm hr hd hc => ⟨hc,hp,he,hm,hr,hd⟩⟩

end FourierSchur.RecursionNode
end

/-! Close the controlled basis changes and direct requests against a single
node. Only the admissible local changes are needed, at their true scale D.
The node may record the transcript chosen by the physical implementation.
This is sufficient for the weight induction as its bounds are uniform. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open Recursion
open GateBounds (narrow)
open RowHalvingScale (Call tolerance)
open InteractionLayerLedger (Guard)
variable {L m W P : ℕ} {A B p X : ℝ}

def gateTarget (p B X : ℝ) (m W : ℕ) := weight p m W * (4 * overhead p B X)

theorem weighted_implementation {δ : ℝ} (D : Node m W B) (hp : 0 < p)
    (hx : 1 < X) (hb : 1 ≤ B) (hm : 2 ≤ m) (hw : 1 ≤ W)
    (hd : 16 * B ≤ X ^ (p/2))
    (h : (narrow Main.data m W).both
      (D.work p X + D.children X (gateTarget p B X)) δ) :
    (narrow Main.data m W).both (gateTarget p B X m W) δ := by
  obtain ⟨a,C,hc,he⟩ := h
  refine ⟨a,C,hc.trans ?_,he⟩
  unfold gateTarget
  rw [children_scale]
  have h₁ := contraction D hp hx hd
  have hb' : 0 ≤ B := by linarith
  have hx' : 0 ≤ X := by linarith
  have h₂ := mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ 4 * overhead p B X by unfold overhead; positivity)
  linarith only [h₂,work_bound D hp hx hb hm hw]

theorem deploy :
    ∃ k : Rates, ∀ A : ℝ, 0 < A → ∀ {L m W : ℕ}, 1000 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L →
    (m:ℝ) ≤ Real.exp L → 16*(InitCapacity.factor (A+4) 2 + 1) ≤ (L:ℝ) →
    855+(A+4+1) ≤ (L:ℝ) →
    ∃ J b : Site → ℕ,
    (∀ q ∈ program L m W, timed L m (A+4) (J q) (b q) q) ∧
    ∀ (P : ℕ) (X B p : ℝ) (g : ℕ → ℕ → ℝ) (lib : QueryPhysical.Library),
      Weighted lib (devicePrice (segmentSize (radius m W) X) B p g) →
      (factor L:ℝ)*rawPrice L (A+4) k + controlledBudget L (L^2*P) ≤ B →
      (∀ q ∈ program L m W, ∀ a ∈ batch L m (J q) q,
        Devices (Guard lib)
          P (RowHalvingScale.tolerance (A+4) L) a) →
      (∀ i ∈ fourierChildren L m W, (narrow Main.data i.1 i.2).has
        (g i.1 i.2) (RowHalvingScale.tolerance (A+4) L / 80)) →
      ∃ D : Node m W B, List.ofFn D.d = copies 22 (capacities L m W) ∧
        (narrow Main.data m W).both (D.work p X + D.children X g) (Real.exp (-A*L)) := by
  obtain ⟨k,h⟩ := recursive_circuit_uniform
  refine ⟨k,?_⟩
  intro A ha L m W hL hw hw' hm he hb hl
  obtain ⟨J,b,ht,_,_,run⟩ := h A ha (by omega : 100 ≤ L) hw hw' hm he hb hl
  refine ⟨J,b,ht,?_⟩
  intro P X B p g lib hwgt hB hd hf
  have hi : controlledBudget L (L^2*P) ≤ B :=
    (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (raw_nonneg _ _ _))).trans hB
  obtain ⟨D,hd',hc⟩ := segment_cost hL hw hw' hm he hb ht hd hi
  obtain ⟨G,hG,hg⟩ := hc X p g hwgt
  obtain ⟨a,C,hc',hr⟩ := run G g hG hf
  have hz : ∀ i ∈ fourierChildren L m W, 0 ≤ g i.1 i.2 := by
    intro i hi
    obtain ⟨_,_,hcost,_⟩ := hf i hi
    exact (Nat.cast_nonneg _).trans hcost
  have hs := global_sum (by omega : 100 ≤ L) hm he hw hw' k J b G g ht hz
  refine ⟨D,hd',a,C,(hc'.trans hs).trans (hg ((factor L:ℝ)*rawPrice L (A+4) k) ?_),hr⟩
  have hu : 0 ≤ multiplier L (L^2*P) := by unfold multiplier; positivity
  unfold controlledBudget at hB
  linarith only [hB,hu]

end FourierSchur.RecursionNode
end

/-! Arbitrary coherent superpositions of product columns on the segment
registers. The input includes one copy of the Hamiltonian control and
the local length on each segment. The tail may contain extra spectators.
No promise of orthogonality or linear independence is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open Model Control
open GridFlagAux (turn)
open ShearGatesAccuracy (target)
open TensorCall (transform)
open scoped Classical ShearGatesPhysical Matrix.Norms.L2Operator
variable {X I : Type} {k n t l a b d : ℕ} {ha : 2 ≤ a} {ls : List ℕ}

def combine (e : Layout n k t) (v : X × Bits t → Space k) (i : X) : Space n :=
  (split e).symm (WithLp.toLp 2 (fun s => v (i,s)))

theorem combine_split (e : Layout n k t) (v : X × Bits t → Space k) (i : X) (s : Bits t) :
    split e (combine e v i) s = v (i,s) := by
  rw [combine,LinearIsometryEquiv.apply_symm_apply]

theorem Wiring.combine {x y : X × Bits t → Space k} (h : Wiring b d ha ls x y)
    (e : Layout n k t) :
    Wiring b d ha ls (RecursionNode.combine e x) (RecursionNode.combine e y) := by
  induction h with
  | done x => exact .done _
  | idle h ih => exact .idle ih
  | @next l r ls x y z hl f hs h ih =>
    refine .next hl (e:=nest e f) ?_ ih
    intro i s
    obtain ⟨u,v,rfl⟩ := GridFlagAux.pack_surj (flat r t) s
    rw [split_nest,split_nest,combine_split,combine_split]
    exact hs (i,u) v

def together (x : Space n) (y : Space t) : Space (n+t) :=
  (split (flat n t)).symm (WithLp.toLp 2 (fun s => y s • x))

theorem split_together (x : Space n) (y : Space t) (s : Bits t) :
    split (flat n t) (together x y) s = y s • x := by
  rw [together,LinearIsometryEquiv.apply_symm_apply]

theorem split_together_tail (x : Space n) (y : Space t) (s : Bits n) :
    split (turn (flat n t)) (together x y) s = x s • y := by
  apply PiLp.ext
  intro u
  rw [split_pack,GridFlagAux.pack_turn,← split_pack,split_together,
    PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]

inductive Columns (I : Type) (b d : ℕ) (ha : 2 ≤ a) :
    ∀ {n : ℕ}, List ℕ → (I → Space n) → (I → Space n) → Prop
  | done {n : ℕ} (x : I → Space n) : Columns I b d ha [] x x
  | idle {n : ℕ} {ls : List ℕ} {x y : I → Space n} (h : Columns I b d ha ls x y) :
      Columns I b d ha (0::ls) x y
  | next {n l : ℕ} {ls : List ℕ} {x y : I → Space n} (hl : 0 < l)
      (v : I → Entries l a b) (hv : ∀ i, Supports d (v i)) (h : Columns I b d ha ls x y) :
      Columns I b d ha (l::ls)
        (fun i => together (TensorCall.physical ha BitCircuit.code (v i)) (x i))
        (fun i => together (TensorCall.physical ha BitCircuit.code (transform (target d) (v i))) (y i))

variable [Fintype I]

theorem support_mixed (v : I → Entries l a b) (hv : ∀ i, Supports d (v i)) (r : I → ℂ) :
    Supports d (∑ i, r i • v i) := by
  intro h hn
  have he : ∃ j, v j h ≠ 0 := by
    by_contra! hh
    exact hn (by simp [Finset.sum_apply,hh])
  obtain ⟨j,hj⟩ := he
  exact hv j h hj

theorem transform_mixed (d : ℕ) (v : I → Entries l a b) (r : I → ℂ) :
    transform (target d) (∑ i, r i • v i) = ∑ i, r i • transform (target d) (v i) := by
  funext h k
  simp only [transform,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul]

theorem physical_mixed (ha : 2 ≤ a) (v : I → Entries l a b) (r : I → ℂ) :
    TensorCall.physical ha BitCircuit.code (∑ i, r i • v i) =
      ∑ i, r i • TensorCall.physical ha BitCircuit.code (v i) := by
  let f : Entries l a b →ₗ[ℂ] Space (segmentWires l a b) :=
    { toFun := TensorCall.physical ha BitCircuit.code
      map_add' := by
        intro u w
        simp only [TensorCall.physical,TensorCall.vector,Pi.add_apply,
          add_smul,Finset.sum_add_distrib,map_add]
      map_smul' := fun r v => physical_smul ha r v }
  change f _ = ∑ i, r i • f (v i)
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => map_smul f _ _)

theorem split_mixed (u : I → Space n) (v : I → Space t) (r : I → ℂ) (s : Bits t) :
    split (flat n t) (∑ i, r i • together (u i) (v i)) s =
      ∑ i, (r i * v i s) • u i := by
  simp only [map_sum,map_smul,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,
    split_together,smul_smul]

theorem split_mixed_tail (u : I → Space n) (v : I → Space t) (r : I → ℂ) (s : Bits n) :
    split (turn (flat n t)) (∑ i, r i • together (u i) (v i)) s =
      ∑ i, (r i * u i s) • v i := by
  simp only [map_sum,map_smul,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,
    split_together_tail,smul_smul]

theorem combine_mixed (u : I → Space n) (v : I → Space t) (r : X → I → ℂ) :
    combine (turn (flat n t)) (fun z : X × Bits n => ∑ i, (r z.1 i * u i z.2) • v i) =
      fun j => ∑ i, r j i • together (u i) (v i) := by
  funext j
  apply (split (turn (flat n t))).injective
  apply PiLp.ext
  intro s
  rw [combine_split,split_mixed_tail]

theorem Columns.wiring {x y : I → Space n} (h : Columns I b d ha ls x y)
    (r : X → I → ℂ) :
    Wiring b d ha ls (fun j => ∑ i, r j i • x i) (fun j => ∑ i, r j i • y i) := by
  induction h generalizing X with
  | done x => exact .done _
  | idle h ih => exact .idle (ih r)
  | @next n l ls x y hl v hv h ih =>
    let w := fun i => TensorCall.physical ha BitCircuit.code (transform (target d) (v i))
    let k := segmentWires l a b
    have ht := (ih (fun z : X × Bits k => fun i => r z.1 i * w i z.2)).combine
      (turn (flat k n))
    rw [combine_mixed w x r,combine_mixed w y r] at ht
    refine .next hl (e:=flat k n) ?_ ht
    intro j s
    let m := fun i => r j i * x i s
    have hm := unnormalized ha _ (support_mixed v hv m)
    rw [transform_mixed,physical_mixed,physical_mixed] at hm
    rw [split_mixed,split_mixed]
    exact hm

end FourierSchur.RecursionNode
end

/-! Shared circuits that already handle all length sectors can also be
passed through the guarded interface. This preserves the gate list and
the ordered device requests verbatim. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.RecursionNode
open QueryPhysical (Library Extended Billed)
open InteractionLayerLedger (Guard)
open Model (Circuit)
open RowHalvingScale (Call)
variable {lib : Library} {n k P : ℕ} {δ : ℝ} {c : Circuit n} {t : List ℕ} {a : Call}

theorem include_guard (h : Billed (Extended lib) c k t) :
    Billed (Extended (Guard lib)) c k t := by
  induction h with
  | gates c => exact .gates _
  | call hc => exact .call (.seed (.seed hc))
  | seq _ _ ih ij => exact .seq ih ij

theorem Devices.guard (h : Devices lib P δ a) : Devices (Guard lib) P δ a := by
  intro hd
  obtain ⟨N,hx,hy,hn,hm,c,g,hg,l,hl,hb,hc,he⟩ := h hd
  exact ⟨N,hx,hy,hn,hm,c,g,hg,l,hl,hb,include_guard hc,he⟩

end FourierSchur.RecursionNode
end

/-! Produce actual charged tensor calls from the same recursive Fourier
circuits. This instantiates the exact library used by the local pulse
interface and gives the dagger on the same auxiliary registers. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open Model GateBounds
open QueryPhysical (Billed Priced)
variable {p c : ℝ}

theorem columns_billed (hp : Rank.omega < 2+p) (hc : 0 < c) (X I : Type) [Fintype I] :
    ∃ F : ℝ, ∃ E : ℕ, 0 < F ∧
    ∀ {a b d n s N : ℕ} {L B A : ℝ} {ha : 2 ≤ a} {x y : I → Space n},
      0 < s → F*L^E ≤ B → 1 ≤ L → 0 < A → A+10 ≤ L → (a:ℝ) ≤ Real.exp (c*L) →
      a ≤ N → 1 ≤ b → (b:ℝ) ≤ L^c → d ≤ b →
      Columns I b d ha (segmentList s (a^2)) x y → ∀ r : X → I → ℂ,
      (∀ j, ‖∑ i, r j i • x i‖ ≤ 1) →
      ∀ g : ℕ → ℕ → ℝ,
      (∀ l, 2 ≤ l → l ≤ s → (narrow Main.data l l).has (g l l) (Real.exp (-(A+12)*L))) →
      let δ := Real.exp (-A*L)
      let lib := capped N (DevicesAt s B p δ (L^c) g)
      (∃ R, Priced lib R) ∧ Weighted lib (devicePrice s B p g) ∧
      ∃ w, ∃ hn : n ≤ w, ∃ C : Circuit w, Billed lib C 0 [a] ∧
        (C.length:ℝ) ≤ devicePrice s B p g a ∧
        ∀ j, let u := ReachPad hn (∑ i, r j i • x i)
             let v := ReachPad hn (∑ i, r j i • y i)
             ‖run C u - v‖ ≤ (liveRows s [a]).length * δ ∧
             ‖run (dagger C) v - u‖ ≤ (liveRows s [a]).length * δ := by
  obtain ⟨F,E,hF,h⟩ := Wiring.build (X:=X) hp hc
  refine ⟨F,E,hF,?_⟩
  intro a b d n s N L B A ha x y hs hf hl hA hA' he hN hb hb' hd hw r hn g hrec δ lib
  obtain ⟨w,hx,C,hdev,hprice,hr⟩ := h hs hf hl hA hA' he hb hb' hd (hw.wiring r) hn g hrec
  exact ⟨devices_priced N s B p δ (L^c) g,(devices_weighted _ _ _ _ _ _).cap N,
    w,hx,C,.call ⟨hN,hdev⟩,hprice,hr⟩

end FourierSchur.RecursionNode
end

/-! Polynomial control costs uniformly across the recursion.
For a physical per-call allowance at most L^r the same exponent works
for every A in the precision range. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.RecursionNode
open Recursion

theorem budget_power (k : Rates) (r : ℕ) :
    ∃ e : ℕ, r ≤ e ∧ ∀ {L P : ℕ} {A : ℝ}, 1000 ≤ L → P ≤ L^r → 0 ≤ A → A ≤ (L:ℝ) →
      2 ≤ (L:ℝ)^e ∧
      (factor L:ℝ)*rawPrice L A k + controlledBudget L (L^2*P) ≤ (L:ℝ)^e := by
  obtain ⟨c,hc⟩ := rawPrice_le k
  let f := max (4+c) (8+r)
  refine ⟨f+1,by unfold f; omega,?_⟩
  intro L P A hL hP ha he
  have h100 : 100 ≤ L := by omega
  have hl : 2 ≤ (L:ℝ) := by exact_mod_cast (show 2 ≤ L by omega)
  have hl' : 1 ≤ (L:ℝ) := by linarith
  have hf : (factor L:ℝ) ≤ (L:ℝ)^4 := by
    have hh : 5185 ≤ L^2 := (by decide : 5185 ≤ 100^2).trans (Nat.pow_le_pow_left h100 _)
    have hn : factor L ≤ L^4 := (Nat.mul_le_mul_right (L^2) hh).trans_eq (by ring)
    exact_mod_cast hn
  have ht : (factor L:ℝ)*rawPrice L A k ≤ (L:ℝ)^f := calc
    _ ≤ (L:ℝ)^4*(L:ℝ)^c :=
      mul_le_mul hf (hc (by omega) ha he) (raw_nonneg _ _ _) (by positivity)
    _ ≤ (L:ℝ)^f := by rw [← pow_add]; exact pow_le_pow_right₀ hl' (le_max_left _ _)
  have hp : L^2*P ≤ L^(2+r) := by rw [pow_add]; exact Nat.mul_le_mul_left _ hP
  have hu : controlledBudget L (L^2*P) ≤ (L:ℝ)^f := calc
    _ ≤ (L:ℝ)*(L:ℝ)^(5+(2+r)) := mul_le_mul
      (by exact_mod_cast (show 484 ≤ L by omega)) (multiplier_le h100 hp)
      (by unfold multiplier; positivity) (by positivity)
    _ = (L:ℝ)^(8+r) := by rw [show 8+r = 5+(2+r)+1 by omega,pow_succ,mul_comm]
    _ ≤ (L:ℝ)^f := pow_le_pow_right₀ hl' (le_max_right _ _)
  rw [pow_succ]
  have hi := mul_le_mul_of_nonneg_left hl (show 0 ≤ (L:ℝ)^f by positivity)
  constructor
  · exact (le_mul_of_one_le_left (by norm_num) (one_le_pow₀ hl')).trans hi
  · exact (add_le_add ht hu).trans (by rw [← mul_two]; exact hi)

end FourierSchur.RecursionNode
end

/-! Simultaneous induction for direct and segmented Fourier children.
The supply at each node sees only smaller, full-width Fourier circuits
in addition to the fixed digital parameters. There is no prescribed
transcript. Every controlled request in it is billed after compilation. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open Recursion
open GateBounds (narrow)
open RowHalvingScale (Call)
open QueryPhysical (Library)
variable {L m W d l n : ℕ} {A B p X : ℝ}

theorem half_segment (hx : 2 ≤ X) (hl : 2 ≤ l) (hs : l ≤ segmentSize (radius m W) X) :
    2*l ≤ m := by
  have hu := size_upper (by linarith : 1 < X) ((show 1 < l by omega).trans_le hs)
  have hv := (le_div_iff₀ (by linarith : 0 < X)).mp ((Nat.cast_le.mpr hs).trans hu)
  have ht := (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg l)).trans
    (hv.trans (radius_le m W))
  rw [mul_comm] at ht
  exact_mod_cast ht

def atNode (L m W : ℕ) (A p B X : ℝ) (P : ℕ) (J : Site → ℕ) : Prop :=
  let g := gateTarget p B X
  let s := segmentSize (radius m W) X
  ∃ lib : Library, Weighted lib (devicePrice s B p g) ∧
    ∀ q ∈ program L m W, ∀ a ∈ batch L m (J q) q,
      Devices lib P (RowHalvingScale.tolerance (A+4) L) a

theorem adaptive_tree (r : ℕ) :
    ∃ e : ℕ, r ≤ e ∧ ∀ {L n d P : ℕ} {p X A R : ℝ}, 0 < p → 2 ≤ X →
      16 * (L:ℝ)^e ≤ X^(p/2) → 0 < A → 12 ≤ R → P ≤ L^r →
      1000+64*(A+R*d) ≤ (L:ℝ) → n ≤ 4^L → (n:ℝ) ≤ Real.exp L →
      let B := (L:ℝ)^e
      let g := gateTarget p B X
      (∀ {m W : ℕ} {a : ℝ}, 2 ≤ m → m ≤ n → 1 ≤ W → W ≤ m →
        0 < a → 1000+64*(a+R) ≤ (L:ℝ) →
        ∀ J b : Site → ℕ, (∀ q ∈ program L m W, timed L m (a+4) (J q) (b q) q) →
        (∀ l, 2 ≤ l → l ≤ segmentSize (radius m W) X →
          (narrow Main.data l l).has (g l l) (Real.exp (-(a+R)*L))) →
        atNode L m W a p B X P J) →
      ∀ {m W : ℕ}, 2 ≤ m → m ≤ n → m < 2^d → 1 ≤ W → W ≤ m →
        (narrow Main.data m W).both (g m W) (Real.exp (-A*L)) := by
  obtain ⟨k,run⟩ := deploy
  obtain ⟨e,he',hbudget⟩ := budget_power k r
  refine ⟨e,he',?_⟩
  intro L n d P p X A R hp hx hcost ha hR hP hlarge hn he B g hs m W hm hmn hd hw hw'
  induction d generalizing m W A with
  | zero => simp only [pow_zero] at hd; omega
  | succ d ih =>
    rw [Nat.cast_succ] at hlarge
    have hR' : 0 ≤ R := by linarith
    have hpos : 0 ≤ R*(d:ℝ) := by positivity
    have hwide : 1000+64*(A+R) ≤ (L:ℝ) := by linarith
    have hL : 1000 ≤ L := by exact_mod_cast (show (1000:ℝ) ≤ L by linarith)
    have h100 : 100 ≤ L := by omega
    have hsmall := hmn.trans hn
    have hex := (Nat.cast_le.mpr hmn).trans he
    have hb : 16*(InitCapacity.factor (A+4) 2 + 1) ≤ (L:ℝ) := by
      unfold InitCapacity.factor
      linarith
    obtain ⟨J,b,hj,go⟩ := run A ha hL hw hw' hsmall hex hb (by linarith)
    have rec' {i j : ℕ} (hi : 2 ≤ i) (hi' : i ≤ m) (hi'' : i < 2^d)
        (hj : 1 ≤ j) (hj' : j ≤ i) :
        (narrow Main.data i j).has (g i j) (Real.exp (-(A+R)*L)) := by
      obtain ⟨a,C,hc,hu⟩ := ih (by linarith : 0 < A+R) (by linarith)
        hi (hi'.trans hmn) hi'' hj hj'
      exact ⟨a,C,hc,fun x y hv hx => (hu x y hv hx).1⟩
    have short (l : ℕ) (hl : 2 ≤ l) (hc : l ≤ segmentSize (radius m W) X) :
        (narrow Main.data l l).has (g l l) (Real.exp (-(A+R)*L)) := by
      have ht := half_segment hx hl hc
      rw [pow_succ] at hd
      exact rec' hl (by omega) (by omega) (by omega) le_rfl
    obtain ⟨lib,hprice,hfeed⟩ := hs hm hmn hw hw' ha hwide J b hj short
    obtain ⟨hB,hpaid⟩ := hbudget hL hP (by linarith : 0 ≤ A+4) (by linarith)
    have hfull : ∀ i ∈ fourierChildren L m W, (narrow Main.data i.1 i.2).has
        (g i.1 i.2) (RowHalvingScale.tolerance (A+4) L / 80) := by
      intro i hi
      obtain ⟨hu,hv,hw₁,hw₂⟩ := (valid_children h100 hw hw' hsmall).2.1 i hi
      have ht := rec' hu hv.le (small_children h100 hw hw' hsmall hd i hi)
        hw₁ (hw₂.le.trans (min_le_right _ _))
      exact GateBounds.mono ht le_rfl ((Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith : -(A+R) ≤ -(A+7)) (Nat.cast_nonneg L))).trans
        (child_precision h100 A))
    obtain ⟨D,_,hc⟩ := go P X B p g lib hprice hpaid
      (fun q hq a hq' => (hfeed q hq a hq').guard) hfull
    exact weighted_implementation D hp (by linarith) (one_le_two.trans hB) hm hw hcost hc

end FourierSchur.RecursionNode
end

/-! Join the uniform-length digital compiler to the physical recursion.
The local interface receives a finite library of coherent segmented
products with the primitive price witness required by Proposition 7.1.
All Fourier circuits for that library are built in the induction below. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open Model Recursion
open QueryPhysical (Library Priced Billed)
open QueryPulseThreshold (threshold)
open RowHalvingPaid (Slots polynomial)
variable {p c : ℝ}

def Products (X I : Type) [Fintype I] (lib : Library)
    (s : ℕ) (cap bits δ : ℝ) : Prop :=
  ∀ {a b d n : ℕ} {ha : 2 ≤ a} {x y : I → Space n},
    (a:ℝ) ≤ cap → 1 ≤ b → (b:ℝ) ≤ bits → d ≤ b →
    Columns I b d ha (segmentList s (a^2)) x y → ∀ r : X → I → ℂ,
    (∀ j, ‖∑ i, r j i • x i‖ ≤ 1) →
    ∃ w, ∃ hn : n ≤ w, ∃ C : Circuit w, Billed lib C 0 [a] ∧
      ∀ j, let u := ReachPad hn (∑ i, r j i • x i)
           let v := ReachPad hn (∑ i, r j i • y i)
           ‖run C u - v‖ ≤ δ ∧ ‖run (dagger C) v - u‖ ≤ δ

theorem row_accuracy {s a : ℕ} {A L : ℝ} (ha : (a:ℝ) ≤ Real.exp (c*L)) :
    (liveRows s [a]).length * Real.exp (-((A+2*c)*L)) ≤ Real.exp (-(A*L)) := by
  have hh : ((liveRows s [a]).length:ℝ) ≤ (a:ℝ)^2 := by
    have h := (row_count (tensorRows s [a])).trans_eq (row_sum _ _)
    rw [List.map_singleton,List.sum_singleton] at h
    unfold liveRows
    exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right
    (hh.trans (pow_le_pow_left₀ (by positivity) ha 2)) (Real.exp_pos _).le).trans_eq ?_
  rw [sq,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem supply_products (hp : Rank.omega < 2+p) (hc : 0 < c)
    (X I : Type) [Fintype I] :
    ∃ F : ℝ, ∃ E : ℕ, 0 < F ∧
    ∀ {L B A : ℝ} {s : ℕ}, 0 < s → F*L^E ≤ B → 1 ≤ L → 0 < A →
      A+2*c+10 ≤ L → ∀ g : ℕ → ℕ → ℝ,
      (∀ l, 2 ≤ l → l ≤ s → (GateBounds.narrow Main.data l l).has (g l l)
        (Real.exp (-(A+(2*c+12))*L))) →
      ∃ lib : Library, Weighted lib (devicePrice s B p g) ∧ (∃ R, Priced lib R) ∧
        Products X I lib s (Real.exp (c*L)) (L^c) (Real.exp (-A*L)) := by
  obtain ⟨F,E,hF,h⟩ := columns_billed hp hc X I
  refine ⟨F,E,hF,?_⟩
  intro L B A s hs hf hl ha he g hrec
  let N := ⌈Real.exp (c*L)⌉₊
  let δ := Real.exp (-(A+2*c)*L)
  let lib := capped N (DevicesAt s B p δ (L^c) g)
  refine ⟨lib,(devices_weighted _ _ _ _ _ _).cap N,devices_priced _ _ _ _ _ _ _,?_⟩
  intro a b d n ha' x y hsize hb hb' hd hcols r hn
  have hN : a ≤ N := Nat.cast_le.mp (hsize.trans (Nat.le_ceil _))
  rw [← add_assoc] at hrec
  obtain ⟨_,_,w,hw,C,hbill,_,hacc⟩ :=
    h hs hf hl (by linarith : 0 < A+2*c) he hsize hN hb hb' hd hcols r hn g hrec
  have herr : (liveRows s [a]).length * δ ≤ Real.exp (-A*L) := by
    unfold δ
    simpa only [neg_mul] using (row_accuracy (A:=A) (s:=s) hsize)
  exact ⟨w,hw,C,hbill,fun j => ⟨(hacc j).1.trans herr,(hacc j).2.trans herr⟩⟩

/-- The remaining pulse interface receives entangled tensor products
at the exact exponent paid for by the induction. The exponent of the
ordinary rate can be fixed before choosing the depth or precision. -/
theorem device_tree (hp : Rank.omega < 2+p) (hp' : 0 < p) (hc : 0 < c)
    (X I : Type) [Fintype I] (t : ℕ) (ht : 2 ≤ t) :
    ∃ F : ℝ, ∃ e : ℕ, 0 < F ∧
    ∀ {L n d m W : ℕ} {A Y : ℝ}, 1000 ≤ L → F ≤ (L:ℝ) →
      threshold (1+4+6) 1 10 ≤ L^2 →
      2 ≤ Y → 16 * (L:ℝ)^e ≤ Y^(p/2) → 0 < A →
      1000+64*(A+(2*c+12)*d) ≤ (L:ℝ) → n ≤ 4^L → (n:ℝ) ≤ Real.exp L →
      2 ≤ m → m ≤ n → m < 2^d → 1 ≤ W → W ≤ m →
      (∀ {u v : ℕ} {a : ℝ}, 2 ≤ u → u ≤ n → 1 ≤ v → v ≤ u →
        0 < a → 1000+64*(a+(2*c+12)) ≤ (L:ℝ) →
        ∀ J b : Site → ℕ, (∀ q ∈ program L u v, timed L u (a+4) (J q) (b q) q) →
        ∀ {lib : Library} {R : ℕ}, Priced lib R →
          Products X I lib (segmentSize (radius u v) Y) (Real.exp (c*L)) ((L:ℝ)^c)
            (Real.exp (-a*L)) →
          ∀ q ∈ program L u v, ∀ z ∈ batch L u (J q) q, Slots lib L t z) →
      (GateBounds.narrow Main.data m W).both (gateTarget p ((L:ℝ)^e) Y m W)
        (Real.exp (-A*L)) := by
  obtain ⟨F,E,hF,supply⟩ := supply_products hp hc X I
  obtain ⟨C,hC,compile⟩ := RowHalvingPaid.batch
  let r := max (E+1) (2*RowHalvingPaid.rank 1 10 t)
  obtain ⟨e,he,tree⟩ := adaptive_tree r
  refine ⟨max F C,e,lt_of_lt_of_le hF (le_max_left _ _),?_⟩
  intro L n d m W A Y hL hf hclock hy hbudget ha hlarge hn hex hm hmn hd hw hw' slots
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have h100 : 100 ≤ L := by omega
  have hP : polynomial L t ≤ L^r := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have hC' : C ≤ ((L^2:ℕ):ℝ) := ((le_max_right _ _).trans hf).trans
    (Nat.cast_le.mpr (by nlinarith))
  have hfee : F*(L:ℝ)^E ≤ (L:ℝ)^e := calc
    _ ≤ (L:ℝ)*(L:ℝ)^E := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hf) (by positivity)
    _ = (L:ℝ)^(E+1) := by rw [pow_succ,mul_comm]
    _ ≤ (L:ℝ)^e := pow_le_pow_right₀ hl ((le_max_left _ _).trans he)
  refine tree hp' hy hbudget ha (by linarith : 12 ≤ 2*c+12) hP
    hlarge hn hex ?_ hm hmn hd hw hw'
  intro u v a hu hu' hv hv' ha' hwide J b hj hrec
  let g := gateTarget p ((L:ℝ)^e) Y
  obtain ⟨lib,hprice,⟨R,hR⟩,hprod⟩ := supply (size_pos _ _) hfee hl ha'
    (by linarith) g hrec
  refine ⟨lib,hprice,?_⟩
  intro q hq z hz
  have hh := slots hu hu' hv hv' ha' hwide J b hj hR hprod q hq z hz
  have ht' : 16*(InitCapacity.factor (a+4) 2 + 1) ≤ (L:ℝ) := by
    unfold InitCapacity.factor
    linarith
  exact compile h100 hclock hC' ht hv hv' (hu'.trans hn)
    ((Nat.cast_le.mpr hu').trans hex) ht' q hq (hj q hq) z hz hh

end FourierSchur.RecursionNode
end

end

-- Recursion Node Global Tree
section

/-! Uniform ordinary costs over the full recursively expanded Fourier
tree. The only prices left in the bound are read from the list of
change-of-basis requests, with no hypothesis on the local ledger. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call tolerance)
open GateBounds (narrow)

/-- A single reduction with explicit prices and contracted Fourier mass.
The choice of exponent precedes all sizes and the target error. -/
theorem global_step :
    ∃ e : ℕ, ∀ A : ℝ, 0 < A → ∀ {L m W : ℕ}, 1000 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L →
    (m:ℝ) ≤ Real.exp L → 16*(InitCapacity.factor (A+4) 2 + 1) ≤ (L:ℝ) →
    855+(A+4+1) ≤ (L:ℝ) →
    ∃ J b : Site → ℕ,
    (∀ q ∈ program L m W, timed L m (A+4) (J q) (b q) q) ∧
    (∀ i ∈ fourierChildren L m W, 2 ≤ i.1 ∧ i.1 < m ∧
      1 ≤ i.2 ∧ i.2 = min W i.1) ∧
    44 * ((fourierChildren L m W).map Prod.fst).sum ≤ m ∧
    ∀ (G : Site → Call → ℝ) (F : ℕ → ℕ → ℝ),
      (∀ q ∈ program L m W, feed L m (J q) q (G q) (tolerance (A+4) L)) →
      (∀ i ∈ fourierChildren L m W,
        (narrow Main.data i.1 i.2).has (F i.1 i.2) (tolerance (A+4) L / 80)) →
      (narrow Main.data m W).both
        (m * (L:ℝ)^e + 22 * basisInvoice L m J G (program L m W) +
          22 * ((fourierChildren L m W).map (fun i => F i.1 i.2)).sum)
        (Real.exp (-A*L)) := by
  obtain ⟨k,t⟩ := recursive_circuit_uniform
  obtain ⟨c,hc⟩ := rawPrice_le k
  refine ⟨4+c,?_⟩
  intro A ha L m W hL hw hw' hm he hb hl
  have h100 : 100 ≤ L := by omega
  obtain ⟨J,b,hj,hv,_,run⟩ := t A ha h100 hw hw' hm he hb hl
  refine ⟨J,b,hj,hv,controlled_mass hL hw hw' hm,?_⟩
  intro G F hg hf
  have hp : ∀ i ∈ fourierChildren L m W, 0 ≤ F i.1 i.2 := by
    intro i hi
    obtain ⟨a,C,hC,_⟩ := hf i hi
    exact (Nat.cast_nonneg _).trans hC
  obtain ⟨a,C,hC,hr⟩ := run G F hg hf
  refine ⟨a,C,(hC.trans (global_sum h100 hm he hw hw' k J b G F hj hp)).trans ?_,hr⟩
  have hf' : (factor L:ℝ) ≤ (L:ℝ)^4 := by
    have hh : 5185 ≤ L^2 := (by decide : 5185 ≤ 100^2).trans (Nat.pow_le_pow_left h100 _)
    have hn : factor L ≤ L^4 := (Nat.mul_le_mul_right (L^2) hh).trans_eq (by ring)
    exact_mod_cast hn
  have hraw := hc (by omega : 2 ≤ L) (by linarith : 0 ≤ A+4) (by linarith : A+4 ≤ (L:ℝ))
  rw [pow_add]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul hf'
    hraw (raw_nonneg L (A+4) k) (by positivity))
      (by positivity)) le_rfl) le_rfl

def RateLimit (L c : ℕ) (p : Deck) : Prop :=
  ∀ (G : Request → ℝ) (P : ℝ), 0 ≤ P →
    (∀ r ∈ p.requests, |G r| / (r.1.change.cap:ℝ) ≤ P) →
    ∀ e ∈ p.ledger G, e.2 ≤ treeRate L c P * e.1

theorem expand_priced :
    ∃ c : ℕ, ∀ {L d m W : ℕ} {A : ℝ}, 0 < A → 1000 + 64*(A + 7*d) ≤ (L:ℝ) →
    1 ≤ W → W ≤ m → m < 2^d → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    ∃ p : Deck, Tree L d m W A p ∧ p.correct L m W A ∧ RateLimit L c p := by
  obtain ⟨k,t⟩ := recursive_circuit_uniform
  obtain ⟨c,hc⟩ := rawPrice_le k
  refine ⟨c,?_⟩
  intro L d m W A ha hL hw hw' hd hm he
  induction d generalizing m W A with
  | zero => simp only [pow_zero] at hd; omega
  | succ d ih =>
    rw [Nat.cast_succ] at hL
    have hn : (0:ℝ) ≤ d := by positivity
    have hl : 100 ≤ L := by
      exact_mod_cast (show (100:ℝ) ≤ L by linarith)
    obtain ⟨J,b,ht,hv,_,run⟩ := t A ha hl hw hw' hm he (by unfold InitCapacity.factor; linarith)
      (by linarith)
    have sub (i : ℕ × ℕ) (hi : i ∈ fourierChildren L m W) :
        ∃ p : Deck, Tree L d i.1 i.2 (A+7) p ∧ p.correct L i.1 i.2 (A+7) ∧ RateLimit L c p := by
      obtain ⟨_,hi',hw₁,hw₂⟩ := hv _ hi
      exact ih (by linarith) (by linarith) hw₁ (hw₂.le.trans (min_le_right _ _))
        (small_children hl hw hw' hm hd _ hi) (hi'.le.trans hm) ((Nat.cast_le.mpr hi'.le).trans he)
    choose! p hp using sub
    refine ⟨Deck.merge L m W A k J b p,.grow k J b p ht (fun i hi => (hp i hi).1)
      (fun i hi => (hp i hi).2.1),?_,?_⟩
    · intro G hg
      refine run (fun _ a => G (a,tolerance (A+4) L)) (fun n w => (p (n,w)).fee G) ?_ ?_
      · intro q hq a hx h
        exact hg (a,tolerance (A+4) L)
          (List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr
            ⟨q,hq,List.mem_map.mpr ⟨a,hx,rfl⟩⟩))) h
      · intro i hi
        have hs : (p i).supplied G := by
          intro r hr
          exact hg r (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨i,hi,hr⟩)))
        obtain ⟨a,c,hc,hr⟩ := (hp i hi).2.1 G hs
        exact ⟨a,c,hc,fun x y h h' => (hr x y h h').1.trans (child_precision hl A)⟩
    · intro G P hP hx e hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · have hraw := hc (by omega : 2 ≤ L) (by linarith : 0 ≤ A+4)
          (by linarith : A+4 ≤ (L:ℝ))
        refine local_ledger (A:=A+4) hl hm he hw hw'
          (by unfold InitCapacity.factor; linarith) k hraw J b ht G hP ?_
        intro q hq a ha'
        exact hx (a,tolerance (A+4) L) (List.mem_append.mpr (Or.inl
          (List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨a,ha',rfl⟩⟩)))
      · obtain ⟨i,hi,he'⟩ := List.mem_flatMap.mp hmem
        refine (hp i hi).2.2 G P hP ?_ e he'
        intro r hr
        exact hx r (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨i,hi,hr⟩)))

theorem treeRate_le {L : ℕ} (hL : 1000 ≤ L) (c : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    2*treeRate L c P ≤ (L:ℝ)^(c+6)*(1+P) := by
  have hx : 1000 ≤ (L:ℝ) := by exact_mod_cast hL
  have hl : 1 ≤ (L:ℝ) := by linarith
  have hc : (L:ℝ)^c ≤ (L:ℝ)^(c+2) := pow_le_pow_right₀ hl (by omega)
  have hd : (L:ℝ)^2 ≤ (L:ℝ)^(c+2) := pow_le_pow_right₀ hl (by omega)
  have hk : 2*5185*22 ≤ (L:ℝ)^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hx 2]
  have he : (L:ℝ)^c + 22*((L:ℝ)^2*P) ≤ 22*(L:ℝ)^(c+2)*(1+P) := by
    linarith only [hc,pow_nonneg (show 0 ≤ (L:ℝ) by positivity) (c+2),
      mul_le_mul_of_nonneg_right hd hP]
  unfold treeRate factor
  push_cast
  calc
    _ ≤ 2*(5185*(L:ℝ)^2*(22*(L:ℝ)^(c+2)*(1+P))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) (by norm_num)
    _ = (2*5185*22)*((L:ℝ)^2*(L:ℝ)^(c+2)*(1+P)) := by ring
    _ ≤ (L:ℝ)^2*((L:ℝ)^2*(L:ℝ)^(c+2)*(1+P)) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by rw [pow_add _ c 2,pow_add _ c 6]; ring

theorem priced_at_precision :
    ∃ e : ℕ, ∀ {t n W : ℕ} {ε : ℝ}, 2 ≤ t → 1 ≤ W → W ≤ n →
    0 < ε → ε ≤ 1/10 → Real.log (2*n/ε) ≤ t →
    ∃ p : Deck, Tree (2000*t) (2*t+1) n W 1 p ∧
      ∀ G, p.supplied G →
        (narrow Main.data n W).both (p.fee G) ε ∧
        p.fee G ≤ (n:ℝ)*(2000*(t:ℝ))^e*(1+peakRate G p.requests) := by
  obtain ⟨c,hc⟩ := expand_priced
  refine ⟨c+6,?_⟩
  intro t n W ε ht hw hw' hε hε' hl
  obtain ⟨hL,hlarge,hd,hm,hsize,herr⟩ :=
    internal_precision ht (hw.trans hw') hε hε' hl
  obtain ⟨p,tree,circ,price⟩ := hc (by norm_num : (0:ℝ) < 1) hlarge hw hw' hd hm hsize
  refine ⟨p,tree,?_⟩
  intro G hg
  constructor
  · obtain ⟨a,C,hC,run⟩ := circ G hg
    exact ⟨a,C,hC,fun x y h hn => ⟨(run x y h hn).1.trans herr,(run x y h hn).2.trans herr⟩⟩
  · have hp := peakRate_nonneg G p.requests
    have hx := tree_cost hL (treeRate_nonneg (2000*t) c hp) tree hw hw' hm G hg
      (price G _ hp (fun _ hr => peakRate_le G hr))
    refine hx.trans ((mul_le_mul_of_nonneg_right (treeRate_le hL c hp)
      (Nat.cast_nonneg (α:=ℝ) n)).trans_eq ?_)
    push_cast
    ring

def scaleBits (n : ℕ) (ε : ℝ) := ⌈Real.log (2*n/ε)⌉₊ + 2

theorem scaleBits_bounds {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/10) :
    2 ≤ scaleBits n ε ∧ Real.log (2*n/ε) ≤ scaleBits n ε ∧
    (scaleBits n ε:ℝ) ≤ 4 * Real.log (2*n/ε) := by
  let x := Real.log (2*n/ε)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh : 1 ≤ x := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    apply (le_div_iff₀ he).mpr
    linarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le he.le]
  have hc := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
  have hd := Nat.le_ceil x
  change 2 ≤ ⌈x⌉₊+2 ∧ x ≤ ((⌈x⌉₊+2:ℕ):ℝ) ∧ ((⌈x⌉₊+2:ℕ):ℝ) ≤ 4*x
  refine ⟨Nat.le_add_left _ _,?_⟩
  push_cast
  exact ⟨by linarith,by linarith⟩

/-- The recursive Fourier tree is fully expanded. Its gates outside
the basis-change library are quasilinear, and its complete price uses
the actual peak price per unit capacity of the requested library. -/
theorem global_fourier :
    ∃ e : ℕ, ∀ {n W : ℕ} {ε : ℝ}, 1 ≤ W → W ≤ n → 0 < ε → ε ≤ 1/10 →
    let t := scaleBits n ε
    ∃ p : Deck, Tree (2000*t) (2*t+1) n W 1 p ∧
      ∀ G, p.supplied G →
        (narrow Main.data n W).both (p.fee G) ε ∧
        p.fee G ≤ (n:ℝ)*(8000*Real.log (2*n/ε))^e*(1+peakRate G p.requests) := by
  obtain ⟨e,run⟩ := priced_at_precision
  refine ⟨e,?_⟩
  intro n W ε hw hw' he he' t
  obtain ⟨ht,hl,hu⟩ := scaleBits_bounds (hw.trans hw') he he'
  obtain ⟨p,tree,circ⟩ := run ht hw hw' he he' hl
  refine ⟨p,tree,?_⟩
  intro G hG
  obtain ⟨a,b⟩ := circ G hG
  have hn := peakRate_nonneg G p.requests
  refine ⟨a,b.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity))
    (by positivity))⟩
  linarith only [hu]

open Recursion (radius weight radius_one radius_nonneg)

def volume (xs : List Request) := (xs.map (fun r => r.1.change.cap)).sum

theorem volume_append (xs ys : List Request) : volume (xs ++ ys) = volume xs + volume ys := by
  simp [volume]

theorem volume_flat {α : Type} (xs : List α) (f : α → List Request) (C : ℕ)
    (T : α → ℕ) (h : ∀ i ∈ xs, volume (f i) ≤ C*T i) :
    volume (xs.flatMap f) ≤ C*(xs.map T).sum := by
  induction xs with
  | nil => simp [volume]
  | cons i xs ih =>
    rw [List.flatMap_cons,volume_append,List.map_cons,List.sum_cons,mul_add]
    exact Nat.add_le_add (h i List.mem_cons_self)
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem basis_geometry {L d m W : ℕ} {A : ℝ} {p : Deck} (tree : Tree L d m W A p)
    (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (ha : 0 < A) (hL : 1000 + 64*(A+7*d) ≤ (L:ℝ)) :
    volume p.requests ≤ 2*L^6*m ∧
    ∀ r ∈ p.requests, max 1 ((r.1.change.cap:ℝ) / r.1.D) ≤ radius m W := by
  induction tree with
  | @grow d m W A k J b ps steps children hcorrect ih =>
    rw [Nat.cast_succ] at hL
    have hn := Nat.cast_nonneg (α:=ℝ) d
    have hl : 100 ≤ L := by exact_mod_cast (by linarith : (100:ℝ) ≤ L)
    have hF : 16*(InitCapacity.factor (A+4) 2+1) ≤ (L:ℝ) := by
      unfold InitCapacity.factor
      linarith
    obtain ⟨hv,hs⟩ := schedule (by omega : 4 ≤ L) hw hw' hm
    obtain ⟨_,hc,_,hd⟩ := valid_children hl hw hw' hm
    have ht (i : ℕ × ℕ) (hi : i ∈ fourierChildren L m W) :=
      ih i hi (hc i hi).2.2.1 ((hc i hi).2.2.2.le.trans (min_le_right _ _))
        ((hc i hi).2.1.le.trans hm)
        ((Nat.cast_le.mpr (hc i hi).2.1.le).trans he) (by linarith) (by linarith)
    constructor
    · let f := fun q => (batch L m (J q) q).map fun a => (a,tolerance (A+4) L)
      have hu : volume ((program L m W).flatMap f) ≤ L^2 * load m (program L m W) := by
        apply volume_flat _ _ _ (Site.cap m)
        intro q hq
        have hx : volume (f q) = (batch L m (J q) q).length * q.cap m := by
          unfold volume f
          rw [List.map_map]
          have hh : ((batch L m (J q) q).map fun a => a.change.cap) =
              (batch L m (J q) q).map (fun _ => q.cap m) := by
            exact List.map_congr_left (fun a ha' =>
              (batch_valid hl hw hw' hm he hq (steps q hq) a ha').1)
          change ((batch L m (J q) q).map fun a => a.change.cap).sum = _
          rw [hh,List.map_const',List.sum_replicate,smul_eq_mul]
        rw [hx]
        exact Nat.mul_le_mul_right _ (batch_size hl hF (steps q hq))
      have hf : factor L ≤ L^4 :=
        (Nat.mul_le_mul_right (L^2) ((by decide : 5185 ≤ 100^2).trans
          (Nat.pow_le_pow_left hl _))).trans_eq (by ring)
      have ht' := volume_flat (fourierChildren L m W) (fun i => (ps i).requests)
        (2*L^6) Prod.fst (fun i hi => (ht i hi).1)
      change volume ((program L m W).flatMap f ++
        (fourierChildren L m W).flatMap (fun i => (ps i).requests)) ≤ _
      rw [volume_append]
      refine (Nat.add_le_add hu ht').trans ?_
      have h₁ := Nat.mul_le_mul_left (L^2) (hs.trans (Nat.mul_le_mul_right _ hf))
      have h₂ := Nat.mul_le_mul_left (L^6) hd
      linarith only [h₁,h₂]
    · intro r hr
      rcases List.mem_append.mp hr with h | h
      · obtain ⟨q,hq,hr'⟩ := List.mem_flatMap.mp h
        obtain ⟨a,ha',rfl⟩ := List.mem_map.mp hr'
        obtain ⟨h₁,_,_,h₂,h₃,_⟩ := batch_valid hl hw hw' hm he hq (steps q hq) a ha'
        obtain ⟨hd',hm',hw₁,_⟩ := geometry q (hv _ hq)
        change max 1 ((a.change.cap:ℝ)/a.D) ≤ radius m W
        rw [h₁]
        have hD : (0:ℝ) < a.D := by exact_mod_cast Nat.lt_of_succ_le (hd'.trans h₂)
        refine max_le (radius_one (hw.trans hw') hw) (le_min ?_ ?_)
        · rw [div_le_iff₀ hD,mul_comm]
          exact_mod_cast hw₁.trans (Nat.mul_le_mul_right W h₂)
        · rw [div_le_iff₀ hD]
          apply (sq_le_sq₀ (by positivity) (by positivity)).mp
          rw [mul_pow,Real.sq_sqrt (by positivity),sq (q.cap m:ℝ)]
          exact_mod_cast Nat.mul_le_mul hm' h₃
      · obtain ⟨i,hi,hr'⟩ := List.mem_flatMap.mp h
        refine ((ht i hi).2 r hr').trans (min_le_min ?_ ?_)
        · exact Nat.cast_le.mpr ((hc i hi).2.2.2.le.trans (min_le_left _ _))
        · exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (hc i hi).2.1.le)

def basisArithmetic (p : ℝ) (r : Request) :=
  (r.1.change.cap:ℝ) * max 1 ((r.1.change.cap:ℝ) / r.1.D) ^ p

theorem basis_arithmetic {m W : ℕ} {p : ℝ} (hp : 0 ≤ p) (xs : List Request)
    (hx : ∀ r ∈ xs, max 1 ((r.1.change.cap:ℝ) / r.1.D) ≤ radius m W) :
    (xs.map (basisArithmetic p)).sum ≤ volume xs * radius m W ^ p := by
  induction xs with
  | nil => simp [volume]
  | cons r xs ih =>
    have h := ih (fun i hi => hx i (List.mem_cons_of_mem _ hi))
    have he : basisArithmetic p r ≤ (r.1.change.cap:ℝ) * radius m W ^ p := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (hx r List.mem_cons_self) hp) (by positivity)
    simp only [volume,List.map_cons,List.sum_cons,Nat.cast_add,add_mul] at h ⊢
    exact add_le_add he h

theorem weighted_requests {L d m W : ℕ} {A p : ℝ} {z : Deck} (tree : Tree L d m W A z)
    (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (ha : 0 < A) (hL : 1000 + 64*(A+7*d) ≤ (L:ℝ)) (hp : 0 ≤ p) :
    (z.requests.map (basisArithmetic p)).sum ≤ 2*(L:ℝ)^6 * weight p m W := by
  obtain ⟨hv,hr⟩ := basis_geometry tree hw hw' hm he ha hL
  have h' : (volume z.requests:ℝ) ≤ 2*(L:ℝ)^6*m := by exact_mod_cast hv
  rw [weight,← mul_assoc]
  exact (basis_arithmetic hp _ hr).trans
    (mul_le_mul_of_nonneg_right h' (Real.rpow_nonneg (radius_nonneg m W) _))

end FourierSchur.RecursionNode

end
end

-- Small Uniform Front Bridge
section

/-! # Erase the old register by the adjoint of recovery, then pull the new register to the front -/
set_option autoImplicit false
set_option maxHeartbeats 230000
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

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open GridFlagAux (pack_turn)
open NandCompiler (clean_ket)

def frontBridge (h : n+m ≤ N) (F G : Circuit N) :=
  F ++ dagger (place (exchange h) G) ++ widen h (shift n m)

theorem bridge_length (h : n+m ≤ N) (hn : 0 < n) (F G : Circuit N) :
    (frontBridge h F G).length = F.length + G.length + m := by
  rw [frontBridge,List.length_append,List.length_append,dagger_cost,place_length,widen_length,
    shift,pull_length hn]

theorem bridge_run (h : n+m ≤ N) (hn : 0 < n)
    {F G : Circuit N} {x : Bits n} {y : Bits m}
    (hf : run F (ReachPad (show n ≤ N by omega) (ket x)) = ReachPad h (ket (join x y)))
    (hg : run G (ReachPad (show m ≤ N by omega) (ket y)) =
      ReachPad (show m+n ≤ N by omega) (ket (join y x))) :
    run (frontBridge h F G) (ReachPad (show n ≤ N by omega) (ket x)) =
      ReachPad (show m ≤ N by omega) (ket y) := by
  have hz : ReachPad (show m+n ≤ N by omega) (ket (join y (zeros n))) =
      ReachPad (show m ≤ N by omega) (ket y) := by
    rw [← clean_ket,← ReachPad_add,ReachPad_comp]
  have he : run (dagger (place (exchange h) G)) (ReachPad h (ket (join x y))) =
      ReachPad h (ket (join (zeros n) y)) := by
    rw [run_dagger,LinearIsometryEquiv.symm_apply_eq,← exchange_word h x y,
      ← exchange_word h (zeros n) y,slot_run,hz,hg]
  have hs := shift_run hn (ket y)
  rw [slot_ket,pack_turn] at hs
  rw [frontBridge,run_append,run_append,hf,he,widen_run]
  change run (shift n m) (ket (join (zeros n) y)) = _ at hs
  rw [hs,ReachPad_comp]

theorem uniform_frontBridge {w u v : ℕ → ℕ} {F G : ∀ q, Circuit (w q)}
    (hw : Fast w) (hu : Fast u) (hv : Fast v) (h : ∀ q, u q+v q ≤ w q)
    (hn : ∀ q, 0 < u q) (hf : Uniform parameters w F) (hg : Uniform parameters w G) :
    Uniform parameters w (fun q => frontBridge (h q) (F q) (G q)) := by
  have hi := TMAdjoint.uniform_dagger (uniform_exchange hw hu hv h hg)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hf hi)
    (widen_uniform (uniform_shift hu hv hn) hw h)

end FourierSchur.SmallUniform

end
end

-- Pulse Compact Input
section

/-! # A linear encoding of the compacted group with signed time and cell controls
Only the selected coordinate planes are copied. The matrix workspace
is absent at both ends of the controlled implementation.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseCompact
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open TensorCall (InputWidth fixedSrc fixed_src_smul)
open HaarDynamics HaarPulse PulseCoordinate
open scoped Classical Matrix
variable {K n N b g r q κ τ : ℕ}

abbrev payloadWidth (r b κ τ : ℕ) := width (Input r κ τ) + InputWidth (b^2) b
abbrev totalWidth (K r b κ τ : ℕ) := registers (K+b^2) + payloadWidth r b κ τ

def inlet (K : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : n ≤ b^2)
    (R : Input r κ τ) : V n (2*r) →ₗ[ℂ] Space (totalWidth K r b κ τ) where
  toFun v := tagged (off (k:=K+b^2) ⟨n,by omega⟩) (tagged (code R)
    (fixedSrc hb (l:=b^2) ⟨n,by omega⟩ (wordInclusion n (Fin.castLEEmb hr) *ᵥ v.ofLp)))
  map_add' v w := by
    simp only [tagged,fixedSrc,WithLp.ofLp_add,Matrix.mulVec_add,Pi.add_apply,add_smul,
      Finset.sum_add_distrib,map_add]
  map_smul' z v := by
    simp only [tagged,WithLp.ofLp_smul,Matrix.mulVec_smul,RingHom.id_apply]
    rw [← map_smul,← map_smul,← fixed_src_smul]

theorem inlet_norm [NeZero r] (K : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : n ≤ b^2)
    (R : Input r κ τ) (v : V n (2*r)) : ‖inlet K hr hb h R v‖ = ‖v‖ := by
  have he := port_norm (d:=0) K (Fin.castLEEmb hr) hb h (default : ShearGatesWords.Block b 3) v
  simp only [inlet,port,LinearMap.coe_mk,AddHom.coe_mk,tagged,packet,LinearIsometry.norm_map] at he ⊢
  exact he

def applyTensor (n : ℕ) (p : Pulse g r) (a : Fin g) (t : ℝ) (u : Point g r) :
    V n (2*r) →ₗ[ℂ] V n (2*r) :=
  (tensor n p a t u).toEuclideanLin

def loaded (K : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (out : Bool)
    (x : FlagInput (Frame g r b q κ τ) K b (payloadWidth r b κ τ)) :=
  DigitalPulse.guarded K (fun D : Frame g r b q κ τ => D.k)
    (fun D => if out then D.dst hr hb else D.src hr hb) x

theorem before (K : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (D : Frame g r b q κ τ) :
    loaded K hr hb false (.inl D) =
      inlet K hr hb (Nat.le_of_lt_succ D.k.isLt) D.reg D.x := rfl

theorem after_call (K : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (D : Frame g r b q κ τ) :
    loaded K hr hb true (.inl D) =
      inlet K hr hb (Nat.le_of_lt_succ D.k.isLt) D.reg
        (applyTensor D.k.val D.op D.a (time D.reg) D.u D.x) := by
  unfold applyTensor tensor
  rw [word_target]
  rfl

end FourierSchur.PulseCompact

end
end

-- Pulse Route Mask
section

/-!
# Exact spectator invariance on a compacted fiber

Changes in one short subword affect only its own payload. The compressed
mask, all ordinal numbers, the overflow register, the lengths and every
other row are independent of that subword.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.SiteWidth
open FourierSchur.PulseCompact (letters OutsideOnly)
open FourierSchur.PulseSparse (Requests)
namespace FourierSchur.PulseRoute

variable {k m p w B : ℕ}

theorem routed_inj (p w k m B : ℕ) :
    Function.Injective (routed (p:=p) (w:=w) (k:=k) (m:=m) B) := by
  obtain ⟨f,_,hf⟩ := backward p w k m B
  intro x y e
  have h := (hf x).symm.trans ((congrArg f e).trans (hf y))
  have hq := congrArg Prod.fst h
  have hw := congrArg Prod.snd h
  exact Prod.ext (funext (fun j => PulseSparse.addr_inj (congrFun hq j))) hw

theorem bank_inj (B : ℕ) (q : Requests p m) :
    Function.Injective (bank (k:=k) (w:=w) B q) := by
  intro x y e
  have h := routed_inj p w k m B (a₁:=(q,x)) (a₂:=(q,y)) e
  exact congrArg Prod.snd h

theorem dense_inj (p w k B : ℕ) :
    Function.Injective (dense (k:=k) (w:=w) (p:=p) B) := bank_inj _ _

theorem flag_iff (B : ℕ) (q : Requests p m) (x : Source p w k) (i : Fin k) :
    (back B q x i).1 = true ↔ ∃ t, cells B q x t = index q x i := by
  rw [back]
  rcases lookup_spec (placed B q x) (index q x) i with ⟨he,hn⟩|⟨t,ht,he⟩
  · rw [he]
    exact iff_of_false (by simp) (fun ⟨t,ht⟩ => hn t ht)
  · rw [he]
    exact iff_of_true rfl ⟨t,ht⟩

theorem mask_congr (B : ℕ) (q : Requests p m) {x y : Source p w k} (h : mask x = mask y) :
    position q x = position q y ∧ length q x = length q y ∧
    index q x = index q y ∧ cells B q x = cells B q y := by
  have ht : tape q x = tape q y := by simp only [tape,h]
  have hp : position q x = position q y := by funext i; simp only [position,ht]
  have hl : length q x = length q y := by funext i; simp only [length,ht]
  have hf : fit B q x = fit B q y := by funext i; simp only [fit,hl]
  refine ⟨hp,hl,?_,?_⟩
  · funext i; simp only [index,h,hp]
  · funext j
    simp only [cells,destination,hf]

theorem meta_congr (q : Requests p m) (hu : Unique q) (t : Fin m) (a : Word p)
    (ht : q t = some a) {x y : Source p w k} (hm : mask x = mask y)
    (hs : (packed a x).1.card ≤ B) (hx : ∀ i, mask x i ≠ a → x i = y i) :
    (bank B q x).1 = (bank B q y).1 := by
  obtain ⟨hp,hl,hi,hc⟩ := mask_congr B q hm
  have hs' : (packed a y).1.card ≤ B := by
    rw [← length_exact q hu y t a ht,← hl,length_exact q hu x t a ht]
    exact hs
  have he : spill B q x = spill B q y := by
    funext i
    by_cases hm' : mask x i = a
    · have hy : mask y i = a := by rw [← hm,hm']
      rw [no_spill q hu x t i (by rw [ht,hm']) (by rw [hm']; exact hs),
        no_spill q hu y t i (by rw [ht,hy]) (by rw [hy]; exact hs')]
    · have hf : (back B q x i).1 = (back B q y i).1 := by
        apply Bool.eq_iff_iff.mpr
        rw [flag_iff,flag_iff,hi,hc]
      rw [spill,spill,hf,hx i hm']
  simp only [bank,hp,hm,he]

theorem other_congr (B : ℕ) (q : Requests p m) (hu : Unique q) (t : Fin m)
    (a : Word p) (ht : q t = some a) {x y : Source p w k} (hm : mask x = mask y)
    (hx : ∀ i, mask x i ≠ a → x i = y i) (s : Fin m) (hne : s ≠ t) :
    (bank B q x).2 s = (bank B q y).2 s := by
  obtain ⟨_,hl,hi,hc⟩ := mask_congr B q hm
  refine Prod.ext (congrFun hl s) ?_
  funext j
  let u := finProdFinEquiv (s,j)
  change payload B q x u = payload B q y u
  rcases lookup_spec (original q x) (cells B q x) u with ⟨he,hn⟩|⟨i,hkey,hv⟩
  · have hy (i : Fin k) : (original q y i).1 ≠ cells B q y u := by
      change index q y i ≠ _
      rw [← hi,← hc]
      exact hn i
    rw [payload,he,payload,lookup_miss _ _ _ hy]
  · have h₀ : index q x i = cells B q x u := hkey
    have h₁ : cells B q y u = index q y i := by rw [← hi,← hc,h₀]
    have ham : mask x i ≠ a := by
      intro e
      have h₂ : index q x i = destination q x s j := h₀.trans (cells_at q x s j)
      have h₃ := ((destination_iff _ _ _ _ _).mp h₂).1
      rw [e] at h₃
      exact hne (hu s t a h₃ ht)
    rw [gathered B q x i u h₀.symm,gathered B q y i u h₁,hx i ham]

section Fiber

variable (a : Word p) (S : Finset (Fin k)) (x : Outside S (2*(2^p*2^w)))
  (hx : OutsideOnly (letters (2^w) a) S x)

def family (z : Tableaux.Word S.card (2*2^w)) : Source p w k :=
  PulseCompact.insert (letters (2^w) a) S x z

include hx

theorem family_mask (z : Tableaux.Word S.card (2*2^w)) (i : Fin k) :
    mask (family a S x z) i = a ↔ i ∈ S := by
  have e := PulseCompact.mask_insert _ S x hx z
  have h : i ∈ PulseCompact.mask (letters (2^w) a) (family a S x z) ↔ i ∈ S := by unfold family; rw [e]
  simp only [PulseCompact.mask,Finset.mem_filter,Finset.mem_univ,true_and] at h
  exact (PulseCompact.range_letters a _).symm.trans h

theorem family_size (z : Tableaux.Word S.card (2*2^w)) :
    (packed a (family a S x z)).1 = S := by
  ext i
  exact (packed_mem a _ i).trans (family_mask a S x hx z i)

theorem family_invariant (z v : Tableaux.Word S.card (2*2^w)) :
    mask (family a S x z) = mask (family a S x v) ∧
      ∀ i, mask (family a S x z) i ≠ a → family a S x z i = family a S x v i := by
  have hout (i : Fin k) (hi : i ∉ S) : family a S x z i = family a S x v i :=
    (PulseCompact.outside _ S x z i hi).trans (PulseCompact.outside _ S x v i hi).symm
  refine ⟨?_,fun i h => hout i (fun hi => h ((family_mask _ _ _ hx z i).mpr hi))⟩
  funext i
  by_cases h : i ∈ S
  · exact ((family_mask _ _ _ hx z i).mpr h).trans ((family_mask _ _ _ hx v i).mpr h).symm
  · exact congrArg outer (hout i h)

theorem bank_spectators (q : Requests p m) (hu : Unique q) (t : Fin m) (ht : q t = some a)
    (hs : S.card ≤ B) (z v : Tableaux.Word S.card (2*2^w)) :
    (bank B q (family a S x z)).1 = (bank B q (family a S x v)).1 ∧
    (∀ s, s ≠ t → (bank B q (family a S x z)).2 s = (bank B q (family a S x v)).2 s) ∧
    ((bank B q (family a S x z)).2 t).1 = ((bank B q (family a S x v)).2 t).1 := by
  obtain ⟨hm,he⟩ := family_invariant a S x hx z v
  exact ⟨meta_congr q hu t a ht hm (by rw [family_size _ _ _ hx]; exact hs) he,
    other_congr B q hu t a ht hm he,congrFun (mask_congr B q hm).2.1 t⟩

theorem dense_spectators (hs : S.card ≤ B) (z v : Tableaux.Word S.card (2*2^w)) :
    (dense B (family a S x z)).1 = (dense B (family a S x v)).1 ∧
    (∀ s, s ≠ a → (dense B (family a S x z)).2 s = (dense B (family a S x v)).2 s) ∧
    ((dense B (family a S x z)).2 a).1 = ((dense B (family a S x v)).2 a).1 :=
  bank_spectators a S x hx _ (all_unique p) a rfl hs z v

theorem packed_family (z : Tableaux.Word S.card (2*2^w)) :
    packed a (family a S x z) = ⟨S,⟨x,hx⟩,z⟩ :=
  (PulseCompact.order k (letters (2^w) a)).symm_apply_apply ⟨S,⟨x,hx⟩,z⟩

theorem dense_family (z : Tableaux.Word S.card (2*2^w)) (j : Fin B) :
    (((dense B (family a S x z)).2 a).2 j).val =
      if h : S.card ≤ B ∧ j.val < S.card then (z ⟨j.val,h.2⟩).val else 0 := by
  rw [dense_body,packed_family a S x hx z]

theorem dense_bypass (hs : B < S.card) (z : Tableaux.Word S.card (2*2^w)) :
    (∀ j, ((dense B (family a S x z)).2 a).2 j = 0) ∧
    (∀ i ∈ S, ((dense B (family a S x z)).1.2 i).2.2 = body (family a S x z i)) := by
  constructor
  · intro j
    apply Fin.ext
    rw [dense_body,dif_neg (fun h => hs.not_ge ((congrArg Finset.card
      (family_size _ _ _ hx z)).ge.trans h.1))]
    rfl
  · intro i hi
    exact overflow_spill _ (all_unique p) _ i (by
      rw [(family_mask _ _ _ hx z i).mpr hi,family_size _ _ _ hx z]
      exact hs)

end Fiber

end FourierSchur.PulseRoute

end
end

-- Original Alphabet Sequence
section

/-! # Continuous implementation of the restricted interaction

Lifting the short-word error through the *same* preparation isometry and
summing the pulse errors gives the original target, with all work registers
accounted for. Both branches use a fixed schedule of polynomial length.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open HaarLoops HaarDynamics HaarFinalParam FockUnitary PaddedPhysical
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {g r k l j L K d : ℕ} {C A a x y : ℝ}

def bill (A a : ℝ) := exponent (A+1) (a+1) + QueryPulse.expn 1

theorem bill_exponent (he : (2*bill A a)^2 ≤ L) : (2*exponent (A+1) (a+1))^2 ≤ L := by
  refine le_trans ?_ he
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _

theorem error_sum {m : ℕ} (hL : 240 ≤ L) (he : (2*bill A a)^2 ≤ L)
    (hm : m ≤ L^bill A a) :
    (m:ℝ) * Real.exp (-(A+1+1)*L) + Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by
  have hb : (m:ℝ) ≤ Real.exp L :=
    (show (m:ℝ) ≤ (L:ℝ)^bill A a by exact_mod_cast hm).trans
      (PaddedTime.power_exp (by omega) he)
  have h2 : (2:ℝ) ≤ Real.exp L := by
    linarith [Real.add_one_le_exp L, show (240:ℝ) ≤ L by exact_mod_cast hL]
  have ht (z : ℝ) : Real.exp L * Real.exp (-(z+1)*L) = Real.exp (-z*L) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ Real.exp L * Real.exp (-(A+1+1)*L) + Real.exp (-(A+1)*L) :=
      add_le_add_left (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le) _
    _ = 2 * Real.exp (-(A+1)*L) := by rw [ht,two_mul]
    _ ≤ Real.exp L * Real.exp (-(A+1)*L) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := ht A

def runRestricted (k l L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b)
    (h : j ≤ g*r) (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ) :
    Module.End ℂ (Space k l g r D.n) :=
  if dual then execute (W:=Space k l g r D.n) (call k l L (A+1+1) a hg h D)
    (sequence L (A+1) (a+1) y)
  else blockRun k l g r D.n L (A+1+1) a hg false y

theorem actual_calls_norm (L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b)
    (h : j ≤ g*r) (D : Haar.Design (g*r)) (p : Pulse.Word (Fin 2))
    (v : Space k l g r D.n) :
    ‖execute (W:=Space k l g r D.n) (call k l L A a hg h D) p v‖ = ‖v‖ := by
  induction p generalizing v with
  | nil => rfl
  | cons b p ih =>
    obtain ⟨i,t⟩ := b
    rw [execute,Module.End.mul_apply,ih,call_norm]

theorem runRestricted_norm (L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b)
    (h : j ≤ g*r) (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ)
    (v : Space k l g r D.n) : ‖runRestricted k l L A a hg h dual D y v‖ = ‖v‖ := by
  rw [runRestricted]
  split
  · exact actual_calls_norm (k:=k) (l:=l) (g:=g) (r:=r) L (A+1+1) a hg h D _ v
  · exact blockRun_norm (k:=k) (l:=l) (g:=g) (r:=r) L (A+1+1) a hg false y v

theorem actual_calls_compare (L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b)
    (h : j ≤ g*r) (D : Haar.Design (g*r))
    (hε : ∀ i t, |t| ≤ 1 → ∀ v : States k l g r, SetZero v ∧ ‖v‖ = 1 →
      let e := preparation k l g r true D
      ‖call k l L A a hg h D i t (e v) - e ((pulseFlow k l h).P i t v)‖ ≤ Real.exp (-A*L))
    (p : Pulse.Word (Fin 2)) (ht : ∀ b ∈ p, |b.2| ≤ 1)
    (v : States k l g r) (hv : SetZero v) (hn : ‖v‖ = 1) :
    let e := preparation k l g r true D
    ‖execute (W:=Space k l g r D.n) (call k l L A a hg h D) p (e v) -
      e (Duhamel.evolve (pulseFlow k l h) p 1 v)‖ ≤ p.length * Real.exp (-A*L) := by
  induction p generalizing v with
  | nil => simp [execute,Duhamel.evolve]
  | cons b p ih =>
    obtain ⟨i,t⟩ := b
    intro e
    let f := pulseFlow k l h
    let z := f.P i t v
    let R := execute (W:=Space k l g r D.n) (call k l L A a hg h D) p
    change ‖R (call k l L A a hg h D i t (e v)) -
      e (Duhamel.evolve f p 1 (f.P i (t*1) v))‖ ≤ ((p.length+1:ℕ):ℝ) * Real.exp (-A*L)
    rw [mul_one t]
    conv_rhs => rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (R (e z)) _).trans ?_
    have hR (x : Space k l g r D.n) : ‖R x‖ = ‖x‖ :=
      actual_calls_norm (k:=k) (l:=l) (g:=g) (r:=r) L A a hg h D p x
    have hRS (u w : Space k l g r D.n) : ‖R u - R w‖ = ‖u - w‖ := by
      rw [← map_sub R u w,hR]
    refine add_le_add ?_ (ih (fun a ha => ht a (by simp [ha])) z (pulse_zero h i t v hv)
      ((f.norm i t v).trans hn))
    exact (hRS _ _).trans_le (hε i t (ht (i,t) (by simp)) v ⟨hv,hn⟩)

theorem contraction_loop [NeZero g] [NeZero r]
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (h : j ≤ g*r) (D : Haar.Design (g*r))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (he : (2*(countPower+4+smallPower (A+1+1+1) (a+1)*4))^2 ≤ L)
    (he' : (2*bill A a)^2 ≤ L)
    (hy : |y| ≤ ((g*r:ℕ):ℝ)/d) (v : States k l g r) (hv : SetZero v) (hn : ‖v‖ = 1) :
    let e := preparation k l g r true D
    ‖runRestricted k l L A a (chosen_count hg) h true D y (e v) -
      e (QueryPrecision.evolution (averaged k l h) (g*r:ℕ) y v)‖ ≤ Real.exp (-A*L) := by
  intro e
  let F := pulseFlow k l h
  let p := sequence L (A+1) (a+1) y
  have heq : g*r = 2^bits L countPower d := by rw [hg,hr,Moments.group_partition]
  have hs' := (chosen_regime hL ha hs hg hr).2.1
  obtain ⟨hm,ht,hb⟩ := contraction_program h hL hd heq hs' hy (bill_exponent he') v hn
  have hc := actual_calls_compare (k:=k) (l:=l) (g:=g) (r:=r)
    L (A+1+1) a (chosen_count hg) h D
    (call_error (k:=k) (l:=l) (g:=g) (r:=r) (a:=a) (A:=A+1+1)
      hg hr h D hL ha hl hd hs hC hD hk hk' he) p ht v hv hn
  rw [runRestricted,if_pos rfl]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (e (Duhamel.evolve F p 1 v)) _).trans ?_
  refine (add_le_add hc ?_).trans (error_sum hL he' hm)
  rw [← map_sub]
  exact (preparation_isometry (k:=k) (l:=l) (g:=g) (r:=r) true D _).trans_le hb

end FourierSchur.OriginalAlphabet

end
end

-- Recursion Node Batch Linear
section

/-! A digital schedule at the fixed enlarged clock L² with a separate
linear error term for physical slots. This is needed because recursive
Fourier circuits need not attain the rounding accuracy of the clock.
Only the true capacity m ≤ exp L enters the coefficient of that term. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursionNode.Linear
open InteractionLayerLedger
open InteractionLayerShare
open QueryPhysical (Library Priced)
open QuerySegmentsBank (Bank)
open QueryPulseThreshold (threshold pulseDegree callBits)
open InteractionLayerPrice (Paid peak)
open InteractionLayerLength (UnitInput tagFee basis result common_script)
open RowHalvingPaid (rank polynomial tag_price)
open RowHalvingScale (Call Valid)
open PhaseLogCalls (Inside)
open PhaseLogResult (program)
open PhaseLogRetained (scale)
variable {M d D L N G R t g w : ℕ} {h δ A : ℝ} {lib : Library}

abbrev τ : ℝ := 1+4
abbrev degree := 2 * rank 1 10 2
def extra : ℝ := (degree:ℝ) + 8

abbrev Route := ℕ → ∀ d : ℕ, ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → 1 ≤ d → Type → Prop

def slotsBy (route : Route) (lib : Library) (L t : ℕ) (A : ℝ) (z : Call) :=
  let M := z.change.cap
  let d := z.change.alphabet
  let w := z.change.limit
  let N := L^2
  ∃ G R g : ℕ, ∃ δ : ℝ,
    Bank lib (callBits N (τ+6) 1 10) M d z.D G R δ ∧
    δ ≤ Real.exp (-(A+extra)*L) ∧ G ≤ N^t ∧
    gateCost M g ≤ M*N^t ∧
    ∀ hd : 1 ≤ d, route M d w z.D N 10 g τ hd (UnitInput M d w)

abbrev Slots := slotsBy ColumnRoute

def loss (M N : ℕ) (δ : ℝ) := Real.exp (-τ*N) + priceBound M N 10 2 τ * δ

theorem paid_frame [Nonempty (Fin d)] (hd : 2 ≤ d)
    (hL : threshold (τ+6) 1 10 ≤ N)
    (hM : (M:ℝ) ≤ Real.exp N) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp N)
    (hb : Bank lib (callBits N (τ+6) 1 10) M d D G R δ)
    (ht : 2 ≤ t) (hG : G ≤ N^t) (hg : gateCost M g ≤ M*N^t)
    (hr : ColumnRoute M d w D N 10 g τ (by omega) (UnitInput M d w)) :
    Forward lib M d w N 10 D (priceBound M N 10 t τ) (priceBound M N 10 t τ)
      (peak M D G) (loss M N δ) (by omega) (UnitInput M d w) := by
  intro u hh v a hv hx
  have hs := align (by norm_num [τ] : 0 ≤ τ) hL hb.letters hb.scale hMD hw hM hD hh v hv
  have he : 0 ≤ err N τ := by unfold err; positivity
  have hp := InteractionLayerShare.table (n:=cycles N 10 τ) (b:=N^6) (x:=v) (y:=evolveAll u v)
    hd hb.sites he hr hs
  have hpay := hp.paid hb a hx
  have hg' := frame_price hL hM ht hG hg
  refine hpay.mono hg' (Nat.le_add_left _ _ |>.trans hg') le_rfl ?_
  have hprec := frame_precision hL hM ((Nat.cast_le.mpr hb.scale).trans hD)
    (hb.letters.trans_le hb.scale) (Real.exp_pos _).le
  have hN := (QueryPulseThreshold.base hL).1
  have hfee := frame_price hL hM (le_refl 2)
    (show 1 ≤ N^2 from Nat.one_le_pow _ _ (by omega)) (Nat.zero_le _)
  simp only [zero_add,mul_zero,mul_one] at hfee
  have hδ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfee) hb.tolerance
  rw [zero_add] at hprec
  rw [add_comm δ _,mul_add _ _ δ,← add_assoc]
  exact add_le_add hprec hδ

theorem frame_error {z : ℕ}
    (hL : 100 ≤ L) (hw : A+7 ≤ (L:ℝ)) (hM : (M:ℝ) ≤ Real.exp L)
    (hz : z ≤ (L^2)^3) (hδ : 0 ≤ δ) (hδ' : δ ≤ Real.exp (-(A+extra)*L)) :
    z*loss M (L^2) δ + Real.exp (-((1:ℝ)+1)*(L^2:ℕ)) ≤
      RowHalvingScale.tolerance (A+4) L := by
  have h4 : 4 ≤ L := by omega
  have hN : 4 ≤ L^2 := by nlinarith
  have ht : Real.exp (-(1:ℝ)*(L^2:ℕ)) ≤ Real.exp (-(A+7)*L) := by
    rw [Real.exp_le_exp,Nat.cast_pow,sq,neg_mul,one_mul,neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hw (by positivity))
  have hv : z*Real.exp (-τ*(L^2:ℕ)) ≤ Real.exp (-(1+1)*(L^2:ℕ)) := by
    have hh := QueryPulse.call_tolerance hz (1+1)
    rw [show (1+1:ℝ)+((3:ℕ):ℝ) = τ by norm_num [τ]] at hh
    exact hh
  have ha : z*Real.exp (-τ*(L^2:ℕ)) + Real.exp (-(1+1)*(L^2:ℕ)) ≤
      Real.exp (-(A+7)*L) := by
    refine le_trans ?_ ht
    linarith only [hv,QueryPulse.three_errors hN 1,Real.exp_pos (-(1+1)*(L^2:ℕ))]
  have hr : z * priceBound M (L^2) 10 2 τ ≤ M*L^degree := calc
    _ ≤ (L^2)^3 * priceBound M (L^2) 10 2 τ := Nat.mul_le_mul_right _ hz
    _ ≤ M*L^degree := by
      rw [degree,pow_mul]
      unfold priceBound rank τ
      have ha : 1 ≤ L^2 := by omega
      let u := pulseDegree (1+4+6) 1 10 + 4*2+18
      have hh : (L^2)^(u+3) ≤ (L^2)^(u+4) := Nat.pow_le_pow_right ha (by omega)
      change (L^2)^3 * (M*(L^2)^u) ≤ M*(L^2)^(u+4)
      refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left M hh)
      rw [pow_add (L^2) u 3]
      ring

  have hx : (z:ℝ) * priceBound M (L^2) 10 2 τ ≤ (M:ℝ)*((L^degree:ℕ):ℝ) :=
    by exact_mod_cast hr
  have hy : (z:ℝ) * priceBound M (L^2) 10 2 τ * δ ≤ Real.exp (-(A+7)*L) := calc
    _ ≤ (M:ℝ)*((L^degree:ℕ):ℝ) * Real.exp (-(A+extra)*L) :=
      mul_le_mul hx hδ' hδ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ = M * (((L^degree:ℕ):ℝ) * Real.exp (-(A+8+degree)*L)) := by
      rw [mul_assoc,show A+extra = A+8+degree by unfold extra; ring]
    _ ≤ Real.exp L * Real.exp (-(A+8)*L) := mul_le_mul hM
      (QueryPulse.call_tolerance (L:=L) (d:=degree) le_rfl (A+8))
      (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  unfold loss RowHalvingScale.tolerance
  have hz' := QueryPulse.three_errors h4 (A+6)
  rw [show A+6+1 = A+7 by ring,← show A+4+1+1 = A+6 by ring] at hz'
  rw [neg_mul (A+4+1+1)] at hz'
  linarith only [ha,hy,hz',Real.exp_pos (-(A+7)*L)]

theorem compileBy (route : Route) (pay : ∀ {M d D N G R t g w : ℕ} {δ : ℝ} {lib : Library}
      [Nonempty (Fin d)] (hd : 2 ≤ d)
    (hL : threshold (τ+6) 1 10 ≤ N)
    (hM : (M:ℝ) ≤ Real.exp N) (_hMD : M ≤ D^2) (_hw : w ≤ D) (_hD : (D:ℝ) ≤ Real.exp N)
    (_hb : Bank lib (callBits N (τ+6) 1 10) M d D G R δ)
    (_ht : 2 ≤ t) (_hG : G ≤ N^t) (_hg : gateCost M g ≤ M*N^t)
    (_hr : route M d w D N 10 g τ (by omega) (UnitInput M d w)),
    Forward lib M d w N 10 D (priceBound M N 10 t τ) (priceBound M N 10 t τ)
      (peak M D G) (loss M N δ) (by omega) (UnitInput M d w)) : ∃ C : ℝ, 0 < C ∧
    ∀ {L t : ℕ}, 100 ≤ L → threshold (τ+6) 1 10 ≤ L^2 →
    C ≤ ((L^2:ℕ):ℝ) → 2 ≤ t →
    ∀ {M r : ℕ} {A : ℝ} {z : Call} {lib : Library}, (M:ℝ) ≤ Real.exp L →
    A+7 ≤ (L:ℝ) → Valid M r (L^2) z → 2 ≤ z.change.alphabet →
    slotsBy route lib L t A z → Devices lib (polynomial L t) (RowHalvingScale.tolerance (A+4) L) z := by
  obtain ⟨C,hC,hs⟩ := common_script (A:=1+1) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro L t hL hclock hbound ht M r A z lib hM hw hv hd slots
  have hN := (QueryPulseThreshold.base hclock).1
  obtain ⟨n,p,ho,hn,hi,he⟩ := hs _ (by omega) hbound
  obtain ⟨G,R,g,ε,hbank,hε,hG,hg,hr⟩ := slots
  obtain ⟨hcap,hm,hM',_,hmd,_,hw',hp,hj,hD,hz₁,hz₂,hz₃⟩ := hv
  let _ : Nonempty (Fin z.change.alphabet) := Fin.pos_iff_nonempty.mp hp
  subst M
  let m := z.change.cap
  let d := z.change.alphabet
  let w := z.change.limit
  let N := L^2
  let l := PhaseLogResult.program n p (-1)
  have hd₁ : 1 ≤ d := hp
  have hd' := (Nat.cast_le.mpr hj).trans hD
  have h₀ := pay hd hclock hM' hmd hw' hD hbank ht hG hg (hr hp)
  have h := script hd h₀ (h:=z.z) ⟨hz₁,hz₂,hz₃⟩ hi
  have h₁ := (Paid.ordinary (forward (M:=m) (w:=w) hd₁).close).trans h
  have h₂ := h₁.trans (Paid.ordinary (backward hd₁ _).close)
  have h₃ := h₂.trans (Paid.ordinary (he (w:=w) hd hM' hd' z.z ⟨hz₁,hz₂⟩))
  simp only [add_zero,zero_add] at h₃
  let u := pulseDegree (τ+6) 1 10 + 4*t+21
  have hf : l.length * priceBound m N 10 t τ ≤ m*N^u := by
    refine (Nat.mul_le_mul_right _ hn).trans_eq ?_
    unfold priceBound u N
    ring
  have htag : tagFee m d + tagFee m d ≤ m*N^u :=
    (tag_price (a:=1) (r:=10) hclock hm hM' hd').trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by unfold u; omega)))
  have hx : 2*(m*N^u) ≤ m*N^rank 1 10 t := by
    rw [show rank 1 10 t = u+1 from rfl,pow_succ N u,← Nat.mul_assoc m (N^u) N,Nat.mul_comm 2 (m*N^u)]
    exact Nat.mul_le_mul_left _ (by unfold N; omega)
  have hP : G ≤ N^rank 1 10 t := hG.trans
    (Nat.pow_le_pow_right (by omega) (by unfold rank; omega))
  intro hd₂
  rw [polynomial,pow_mul]
  refine h₃.mono ?_ ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hP) (by positivity))
    (frame_error hL hw hM hn hbank.tolerance hε)
  · change tagFee m d + l.length*priceBound m N 10 t τ + tagFee m d ≤ m*N^rank 1 10 t
    omega
  · change l.length*priceBound m N 10 t τ ≤ m*N^rank 1 10 t
    omega

end FourierSchur.RecursionNode.Linear
end

/-! Combining the physical products with the fixed digital schedule.
Here H is the extra precision used in the implementation of one
pulse, including its repetitions of tensor products. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open Model Recursion
open QueryPhysical (Library Priced)
open QueryPulseThreshold (threshold)
open RowHalvingPaid (polynomial)
variable {p c H : ℝ}

theorem full_schedule (hp : Rank.omega < 2+p) (hp' : 0 < p) (hc : 0 < c)
    (X I : Type) [Fintype I] (t : ℕ) (ht : 2 ≤ t) (hH : 0 ≤ H) :
    ∃ F : ℝ, ∃ e : ℕ, 0 < F ∧ 1 ≤ e ∧
    ∀ {L n d m W : ℕ} {A Y : ℝ}, 1000 ≤ L → F ≤ (L:ℝ) →
      threshold (1+4+6) 1 10 ≤ L^2 →
      2 ≤ Y → 16 * (L:ℝ)^e ≤ Y^(p/2) → 0 < A →
      1000+64*(A+(H+(2*c+12))*d) ≤ (L:ℝ) → n ≤ 4^L → (n:ℝ) ≤ Real.exp L →
      2 ≤ m → m ≤ n → m < 2^d → 1 ≤ W → W ≤ m →
      (∀ {u v : ℕ} {a : ℝ}, 2 ≤ u → u ≤ n → 1 ≤ v → v ≤ u →
        0 < a → 1000+64*(a+(H+(2*c+12))) ≤ (L:ℝ) →
        ∀ J b : Site → ℕ, (∀ q ∈ program L u v, timed L u (a+4) (J q) (b q) q) →
        ∀ {lib : Library} {R : ℕ}, Priced lib R →
          Products X I lib (segmentSize (radius u v) Y) (Real.exp (c*L)) ((L:ℝ)^c)
            (Real.exp (-(a+H)*L)) →
          ∀ q ∈ program L u v, ∀ z ∈ batch L u (J q) q, Linear.Slots lib L t a z) →
      (GateBounds.narrow Main.data m W).both (gateTarget p ((L:ℝ)^e) Y m W)
        (Real.exp (-A*L)) := by
  obtain ⟨F,E,hF,supply⟩ := supply_products hp hc X I
  obtain ⟨C,hC,compile⟩ := Linear.compileBy InteractionLayerLedger.ColumnRoute Linear.paid_frame
  let r := max (E+1) (2*RowHalvingPaid.rank 1 10 t)
  obtain ⟨e,he,tree⟩ := adaptive_tree r
  refine ⟨max F C,e,lt_of_lt_of_le hF (le_max_left _ _),by unfold r at he; omega,?_⟩
  intro L n d m W A Y hL hf hclock hy hbudget ha hlarge hn hex hm hmn hd hw hw' slots
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have h100 : 100 ≤ L := by omega
  have hP : polynomial L t ≤ L^r := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have hC' : C ≤ ((L^2:ℕ):ℝ) := ((le_max_right _ _).trans hf).trans
    (Nat.cast_le.mpr (by nlinarith))
  have hfee : F*(L:ℝ)^E ≤ (L:ℝ)^e := calc
    _ ≤ (L:ℝ)*(L:ℝ)^E := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hf) (by positivity)
    _ = (L:ℝ)^(E+1) := by rw [pow_succ,mul_comm]
    _ ≤ (L:ℝ)^e := pow_le_pow_right₀ hl ((le_max_left _ _).trans he)
  refine tree hp' hy hbudget ha (by linarith : 12 ≤ H+(2*c+12)) hP
    hlarge hn hex ?_ hm hmn hd hw hw'
  intro u v a hu hu' hv hv' ha' hwide J b hj hrec
  let g := gateTarget p ((L:ℝ)^e) Y
  obtain ⟨lib,hprice,⟨R,hR⟩,hprod⟩ := supply (s:=segmentSize (radius u v) Y) (size_pos _ _) hfee hl (by linarith : 0 < a+H)
    (by linarith) g (by rw [add_assoc a H]; exact hrec)
  refine ⟨lib,hprice,?_⟩
  intro q hq z hz
  have hh := slots hu hu' hv hv' ha' hwide J b hj hR hprod q hq z hz
  have ht' : 16*(InitCapacity.factor (a+4) 2 + 1) ≤ (L:ℝ) := by
    unfold InitCapacity.factor
    linarith
  have hu'' := hu'.trans hn
  have hsize := (Nat.cast_le.mpr hu').trans hex
  have hvalid := RowHalvingPaid.batch_clock h100 hv hv' hu'' hsize ht' hq (hj q hq) z hz
  have state := (schedule (by omega : 4 ≤ L) hv hv' hu'').1 q hq
  have hM := (Nat.cast_le.mpr (geometry q state).2.1).trans hsize
  exact compile h100 hclock hC' ht hM (by linarith) hvalid (batch_alphabet h100 state z hz) hh

end FourierSchur.RecursionNode
end

end

-- Recursion Node Batch Segmented
section

/-! Canonical coherent segmentation of a word with a variable cut-off.
Each basis component carries one Hamiltonian and one length, and the same
Hamiltonian label is used on all segments, including the inactive ones.
The layout stores a copy of the label on each live register. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode.Segmented
open scoped Classical ShearGatesPhysical Matrix.Norms.L2Operator
open Model
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open TensorCall (Raw single transform)
open Tableaux (Word)
variable {X I : Type} {a b d n l i k : ℕ}

def used (i k l : ℕ) : Fin (l+1) := ⟨min l (k-i),by omega⟩

def piece (i l : ℕ) (x : Word k a) : Word (used i k l).val a :=
  fun j => x ⟨i+j.val,by have h : j.val < min l (k-i) := j.isLt; omega⟩

def slice (i l : ℕ) (h : Block a b) (x : Word k a) : Entries l a b :=
  Pi.single h (single (used i k l) (fun y => if y = piece i l x then 1 else 0))

theorem slice_support (i l : ℕ) {h : Block a b} (x : Word k a)
    (hh : IsSelfAdjoint (decode d h) ∧ ‖decode d h‖ ≤ 1) : Supports d (slice i l h x) := by
  intro g hg
  by_cases he : g = h
  · exact he.symm ▸ hh
  · exact False.elim (hg (Pi.single_eq_of_ne he _))

def wires (a b : ℕ) : List ℕ → ℕ
  | [] => 0
  | 0 :: ls => wires a b ls
  | (l+1) :: ls => segmentWires (l+1) a b + wires a b ls

def state (ha : 2 ≤ a) (d : ℕ) (out : Bool) (h : Block a b) (x : Word k a)
    : (ls : List ℕ) → ℕ → Space (wires a b ls)
  | [], _ => NandCompiler.ket (NandCompiler.zeros 0)
  | 0 :: ls, i => state ha d out h x ls i
  | (l+1) :: ls, i =>
    let v := slice i (l+1) h x
    let u := if out then transform (target d) v else v
    together (TensorCall.physical ha BitCircuit.code u) (state ha d out h x ls (i+(l+1)))

def sizes (k : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | l::ls, i => (used i k l).val :: sizes k ls (i+l)

theorem sizes_sum (k : ℕ) (ls : List ℕ) (i : ℕ) :
    (sizes k ls i).sum = min ls.sum (k-i) := by
  induction ls generalizing i with
  | nil => simp [sizes]
  | cons l ls ih =>
    simp only [sizes,List.sum_cons,used,ih]
    omega

theorem covers {s : ℕ} (hk : k ≤ a^2) : (sizes k (segmentList s (a^2)) 0).sum = k := by
  rw [sizes_sum,(segment_cover _ _).2,Nat.sub_zero,min_eq_right hk]

theorem state_columns (ha : 2 ≤ a) (h : I → Block a b) {ks : I → ℕ}
    (x : ∀ j, Word (ks j) a) (hh : ∀ j, IsSelfAdjoint (decode d (h j)) ∧ ‖decode d (h j)‖ ≤ 1)
    (ls : List ℕ) (i : ℕ) :
    Columns I b d ha ls (fun j => state ha d false (h j) (x j) ls i)
      (fun j => state ha d true (h j) (x j) ls i) := by
  induction ls generalizing i with
  | nil =>
    simp only [state]
    exact .done _
  | cons l ls ih =>
    cases l with
    | zero =>
      simp only [state]
      exact .idle (ih i)
    | succ l =>
      have hr := Columns.next (ha:=ha) (Nat.succ_pos l) (fun j => slice i (l+1) (h j) (x j))
        (fun j => slice_support i (l+1) (x j) (hh j)) (ih (i+(l+1)))
      simp only [state,Bool.false_eq_true,if_false,if_true]
      exact hr

variable [Fintype I] {lib : QueryPhysical.Library} {cap bits δ : ℝ} {s : ℕ}

theorem run_columns (dev : Products X I lib s cap bits δ)
    (ha : 2 ≤ a) (hsize : (a:ℝ) ≤ cap) (hb : 1 ≤ b) (hb' : (b:ℝ) ≤ bits)
    (hd : d ≤ b) (h : I → Block a b) {ks : I → ℕ} (x : ∀ j, Word (ks j) a)
    (hh : ∀ j, IsSelfAdjoint (decode d (h j)) ∧ ‖decode d (h j)‖ ≤ 1)
    (hk : ∀ j, ks j ≤ a^2) (r : X → I → ℂ) :
    let ls := segmentList s (a^2)
    let u := fun i => ∑ j, r i j • state ha d false (h j) (x j) ls 0
    let v := fun i => ∑ j, r i j • state ha d true (h j) (x j) ls 0
    (∀ i, ‖u i‖ ≤ 1) →
    (∀ j, (sizes (ks j) ls 0).sum = ks j) ∧
    ∃ w, ∃ hn : wires a b ls ≤ w, ∃ C : Circuit w, QueryPhysical.Billed lib C 0 [a] ∧
      ∀ i, ‖run C (ReachPad hn (u i)) - ReachPad hn (v i)‖ ≤ δ ∧
        ‖run (dagger C) (ReachPad hn (v i)) - ReachPad hn (u i)‖ ≤ δ := by
  intro ls u v hu
  exact ⟨fun j => covers (hk j),
    dev hsize hb hb' hd (state_columns ha h x hh ls 0) r hu⟩

end FourierSchur.RecursionNode.Segmented
end

/-! The same matrix acts on each occupied word position. Splitting the
register into any list of capacities and leaving the unused sites empty
gives exactly the requested tensor-power coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.RecursionNode.Segmented
open scoped Classical ShearGatesPhysical
open TensorCall (single transform)
open ShearGatesWords (Block)
open ShearGatesAccuracy (target)
open Tableaux (Word)
open Branching (tensorPower)
variable {a b d k l i s : ℕ}

def entry (U : Matrix (Fin a) (Fin a) ℂ) (x y : Word k a) (i : ℕ) :=
  if hi : i < k then U (x ⟨i,hi⟩) (y ⟨i,hi⟩) else (1:ℂ)

theorem piece_coeff (U : Matrix (Fin a) (Fin a) ℂ) (x y : Word k a) (i l : ℕ) :
    tensorPower U (piece i l x) (piece i l y) =
      ∏ j ∈ Finset.range l, entry U x y (i+j) := by
  let n := (used i k l).val
  have hn : n ≤ l := min_le_left _ _
  have h := Finset.prod_subset (f:=fun j => entry U x y (i+j))
    (Finset.range_mono hn) (by
      intro j hj h'
      rw [Finset.mem_range] at hj h'
      change ¬j < min l (k-i) at h'
      exact dif_neg (show ¬i+j<k by omega))
  rw [← h,← Fin.prod_univ_eq_prod_range]
  unfold tensorPower
  refine Finset.prod_congr rfl ?_
  intro j _
  have hh := j.isLt
  change j.val < min l (k-i) at hh
  rw [entry,dif_pos (show i+j.val<k by omega)]
  rfl

theorem slice_coeff (h : Block a b) (x y : Word k a) (i l : ℕ) (d : ℕ) :
    transform (target d) (slice i l h y) h (used i k l) (piece i l x) =
      ∏ j ∈ Finset.range l, entry (target d h) x y (i+j) := by
  rw [← piece_coeff]
  simp [transform,slice,single,SlotBlocks.tensor,Matrix.toLin'_apply,Matrix.mulVec,dotProduct]

def product (d : ℕ) (h : Block a b) (x y : Word k a) : List ℕ → ℕ → ℂ
  | [], _ => 1
  | l::ls, i => transform (target d) (slice i l h y) h (used i k l) (piece i l x) *
      product d h x y ls (i+l)

theorem product_range (d : ℕ) (h : Block a b) (x y : Word k a) (ls : List ℕ) (i : ℕ) :
    product d h x y ls i = ∏ j ∈ Finset.range ls.sum, entry (target d h) x y (i+j) := by
  induction ls generalizing i with
  | nil => simp [product]
  | cons l ls ih =>
    rw [product,slice_coeff,ih,List.sum_cons,Finset.prod_range_add]
    simp only [Nat.add_assoc]

theorem product_eq (d : ℕ) (h : Block a b) (x y : Word k a) {ls : List ℕ}
    (hk : k ≤ ls.sum) : product d h x y ls 0 = tensorPower (target d h) x y := by
  rw [product_range]
  simp only [Nat.zero_add]
  have ht := Finset.prod_subset (f:=entry (target d h) x y) (Finset.range_mono hk) (by
    intro j _ hj
    rw [Finset.mem_range] at hj
    exact dif_neg hj)
  rw [← ht,← Fin.prod_univ_eq_prod_range]
  unfold tensorPower
  exact Finset.prod_congr rfl fun j _ => dif_pos j.isLt

theorem complete (d : ℕ) (h : Block a b) (x y : Word k a) (hk : k ≤ a^2) :
    product d h x y (segmentList s (a^2)) 0 = tensorPower (target d h) x y :=
  product_eq _ _ _ _ (hk.trans_eq (segment_cover s _).2.symm)

end FourierSchur.RecursionNode.Segmented
end

/-! A single physical device on an entire coherent subspace. Normalize
each input combination before invoking the simultaneous guarantee, then
rescale both inequalities. The circuit and its adjoint work for all
vectors, including dependent column families and zero combinations. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursionNode
open Model
open QueryPhysical (Library Billed)
variable {X I : Type} {n a b d s : ℕ} {ha : 2 ≤ a} {x y : X → Space n}
  {ls : List ℕ} {lib : Library} {cap bits δ : ℝ}

theorem Wiring.norm (h : Wiring b d ha ls x y) (j : X) :
    ‖y j‖ = ‖x j‖ := by
  induction h with
  | done => rfl
  | idle _ ih => exact ih
  | next _ hs _ ih => exact ih.trans (hs.norm j)

variable [Fintype I]

def columnSum (x : I → Space n) (r : I → ℂ) := ∑ j, r j • x j

theorem scale_columns (x : I → Space n) (r : I → ℂ) (t : ℂ) :
    (∑ j, (t*r j) • x j) = t • columnSum x r := by
  simp only [columnSum,Finset.smul_sum,smul_smul]

theorem Products.relative (dev : Products (I → ℂ) I lib s cap bits δ)
    (hs : (a:ℝ) ≤ cap) (hb : 1 ≤ b) (hb' : (b:ℝ) ≤ bits) (hd : d ≤ b)
    {x y : I → Space n} (hc : Columns I b d ha (segmentList s (a^2)) x y) :
    ∃ w, ∃ hn : n ≤ w, ∃ C : Circuit w, Billed lib C 0 [a] ∧
      ∀ r : I → ℂ, let u := columnSum x r
                   let v := columnSum y r
                   ‖run C (ReachPad hn u) - ReachPad hn v‖ ≤ δ*‖u‖ ∧
                   ‖run (dagger C) (ReachPad hn v) - ReachPad hn u‖ ≤ δ*‖v‖ := by
  let t := fun r : I → ℂ => ((‖columnSum x r‖:ℂ)⁻¹)
  have ht (r : I → ℂ) : ‖t r‖ = ‖columnSum x r‖⁻¹ := by
    unfold t
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have hn (r : I → ℂ) : ‖∑ i, (t r*r i) • x i‖ ≤ 1 := by
    rw [scale_columns,norm_smul,ht]
    by_cases hx : ‖columnSum x r‖ = 0
    · simp [hx]
    · exact (inv_mul_cancel₀ hx).le
  obtain ⟨w,hw,C,hbill,hacc⟩ := dev hs hb hb' hd hc (fun r i => t r*r i) hn
  refine ⟨w,hw,C,hbill,?_⟩
  intro r u v
  have he : ‖v‖ = ‖u‖ := (hc.wiring (fun r : I → ℂ => r)).norm r
  by_cases hz : ‖u‖ = 0
  · have h₁ : u = 0 := norm_eq_zero.mp hz
    have h₂ : v = 0 := norm_eq_zero.mp (he.trans hz)
    simp [h₁,h₂]
  have h := hacc r
  dsimp only at h
  simp only [scale_columns,map_smul,← smul_sub,norm_smul,ht] at h
  have hp := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  rw [he,mul_comm δ]
  exact ⟨(inv_mul_le_iff₀ hp).mp h.1,(inv_mul_le_iff₀ hp).mp h.2⟩

end FourierSchur.RecursionNode
end

end

-- Recursion Node Batch Universal
section

/-! One supply of product devices works for arbitrary index sets.
Reindex the input-output graph into a single universal family, putting
zero on unused values. Intermediate states are reindexed by the very
same function so every wire placement is preserved. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursionNode
open Model
open QueryPhysical (Library Billed Priced)
open GateBounds (narrow)
variable {X Y : Type} {n a b d : ℕ} {ha : 2 ≤ a} {x y : X → Space n}
  {ls : List ℕ} {p c : ℝ}

abbrev Universal := Σ d : ℕ, Space d × Space d

def inflate (f : Y → Option X) (x : X → Space n) (j : Y) : Space n :=
  match f j with
  | none => 0
  | some i => x i

theorem Wiring.inflate (h : Wiring b d ha ls x y) (f : Y → Option X) :
    Wiring b d ha ls (RecursionNode.inflate f x) (RecursionNode.inflate f y) := by
  induction h with
  | done => exact .done _
  | idle _ ih => exact .idle ih
  | @next l t ls x y z hl e hs h ih =>
    refine .next hl (e:=e) ?_ ih
    intro j s
    cases he : f j with
    | none =>
      left
      simp [RecursionNode.inflate,he]
    | some i =>
      simpa only [RecursionNode.inflate,he] using hs i s

def graph (x y : X → Space n) (i : X) : Universal := ⟨n,x i,y i⟩

def recover (x y : X → Space n) (u : Universal) : Option X :=
  if h : ∃ i, graph x y i = u then some h.choose else none

theorem recover_graph (x y : X → Space n) (i : X) :
    inflate (recover x y) x (graph x y i) = x i ∧
    inflate (recover x y) y (graph x y i) = y i := by
  have hi : ∃ j, graph x y j = graph x y i := ⟨i,rfl⟩
  have he : (x hi.choose,y hi.choose) = (x i,y i) := by
    exact eq_of_heq (Sigma.mk.inj hi.choose_spec).2
  rw [inflate,inflate,recover,dif_pos hi]
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem inflate_norm (f : Y → Option X) (h : ∀ i, ‖x i‖ ≤ 1) :
    ∀ j, ‖inflate f x j‖ ≤ 1 := by
  intro j
  cases he : f j with
  | none => simp [inflate,he]
  | some i => simpa only [inflate,he] using h i

theorem products_universal (hp : Rank.omega < 2+p) (hc : 0 < c) :
    ∃ F : ℝ, ∃ E : ℕ, 0 < F ∧
    ∀ {L B A : ℝ} {s : ℕ}, 0 < s → F*L^E ≤ B → 1 ≤ L → 0 < A →
      A+2*c+10 ≤ L → ∀ g : ℕ → ℕ → ℝ,
      (∀ l, 2 ≤ l → l ≤ s → (narrow Main.data l l).has (g l l)
        (Real.exp (-(A+(2*c+12))*L))) →
      ∃ lib : Library, Weighted lib (devicePrice s B p g) ∧ (∃ R, Priced lib R) ∧
        ∀ (X I : Type) [Fintype I],
          Products X I lib s (Real.exp (c*L)) (L^c) (Real.exp (-A*L)) := by
  obtain ⟨F,E,hF,h⟩ := Wiring.build (X:=Universal) hp hc
  refine ⟨F,E,hF,?_⟩
  intro L B A s hs hf hl ha he g hrec
  let N := ⌈Real.exp (c*L)⌉₊
  let δ := Real.exp (-(A+2*c)*L)
  let lib := capped N (DevicesAt s B p δ (L^c) g)
  refine ⟨lib,(devices_weighted _ _ _ _ _ _).cap N,devices_priced _ _ _ _ _ _ _,?_⟩
  intro X I inst a b d n ha' x y hsize hb hb' hd hcols r hn
  let u := fun j => ∑ i, r j i • x i
  let v := fun j => ∑ i, r j i • y i
  have hN : a ≤ N := Nat.cast_le.mp (hsize.trans (Nat.le_ceil _))
  rw [← add_assoc] at hrec
  have hw := (hcols.wiring r).inflate (recover u v)
  obtain ⟨w,hx,C,hbill,_,hacc⟩ :=
    h hs hf hl (by linarith : 0 < A+2*c) he hsize hb hb' hd hw
      (inflate_norm _ hn) g hrec
  have herr : (liveRows s [a]).length * δ ≤ Real.exp (-A*L) := by
    unfold δ
    simpa only [neg_mul] using (row_accuracy (A:=A) (s:=s) hsize)
  refine ⟨w,hx,C,.call ⟨hN,hbill⟩,?_⟩
  intro j
  have hh := hacc (graph u v j)
  obtain ⟨h₁,h₂⟩ := recover_graph u v j
  dsimp only [u,v] at h₁ h₂ hh
  rw [h₁,h₂] at hh
  exact ⟨hh.1.trans herr,hh.2.trans herr⟩

end FourierSchur.RecursionNode
end

end

-- Recursion Node Global Budget
section

/-! Uniform choices for the segmentation parameter and depth. An
enlarged multiple of the logarithmic precision pays every additive
increase in the recursive accuracy exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FourierSchur.RecursionNode
open PowerBound (fixed size)
open Recursion (overhead)

def splitDegree (p : ℝ) (e : ℕ) := 1 + ⌈((e:ℝ)+1)/(p/2)⌉₊

theorem split_degree {L : ℕ} (hL : 1000 ≤ L) {p : ℝ} (hp : 0 < p) (e : ℕ) :
    2 ≤ (L:ℝ)^splitDegree p e ∧ 16*(L:ℝ)^e ≤ ((L:ℝ)^splitDegree p e)^(p/2) := by
  have hl : (1000:ℝ) ≤ L := by exact_mod_cast hL
  have hu : 1 ≤ (L:ℝ) := by linarith
  constructor
  · exact (by linarith : (2:ℝ) ≤ L).trans
      (le_self_pow₀ hu (by unfold splitDegree; omega))
  · calc
      _ ≤ (L:ℝ)^(e+1) := by
        rw [pow_succ,mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_natCast,← Real.rpow_natCast_mul (Nat.cast_nonneg L)]
        apply Real.rpow_le_rpow_of_exponent_le hu
        apply (div_le_iff₀ (by positivity : 0 < p/2)).mp
        unfold splitDegree
        push_cast
        exact (Nat.le_ceil _).trans (le_add_of_nonneg_left zero_le_one)

theorem overhead_power (p : ℝ) (e r : ℕ) :
    ∃ c : ℕ, ∀ {L : ℕ}, 2 ≤ L →
    4*overhead p ((L:ℝ)^e) ((L:ℝ)^r) ≤ (L:ℝ)^c := by
  have h : PowerBound (fun L _ => ((L:ℝ)^e)^p) := by
    refine ⟨e*⌈p⌉₊,?_⟩
    intro L A hl _ _
    have hx : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    rw [abs_of_nonneg (by positivity),pow_mul,← Real.rpow_natCast ((L:ℝ)^e) ⌈p⌉₊]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hx) (Nat.le_ceil p)
  have hb := size.pow e
  have ht := (fixed 1).add (((fixed 2).mul (hb.pow 2)).mul (size.pow r))
  obtain ⟨c,hh⟩ := (fixed 4).mul (hb.add ((ht.mul (hb.mul h)).mul hb))
  exact ⟨c,fun {_} hl => (le_abs_self _).trans (hh hl (le_refl 0) (Nat.cast_nonneg _))⟩

def expandedClock (k n : ℕ) (ε : ℝ) := k * (2000 * scaleBits n ε)

theorem enlarged_precision (F R : ℝ) (T : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ {n : ℕ} {ε : ℝ}, 1 ≤ n → 0 < ε → ε ≤ 1/10 →
    let L := expandedClock k n ε
    let d := 2 * scaleBits n ε + 1
    1000 ≤ L ∧ F ≤ (L:ℝ) ∧ T ≤ L^2 ∧ 1000+64*(1+R*d) ≤ (L:ℝ) ∧
    n ≤ 4^L ∧ (n:ℝ) ≤ Real.exp L ∧ n < 2^d ∧ Real.exp (-(1:ℝ)*L) ≤ ε ∧
    (L:ℝ) ≤ (8000*(k:ℝ))*Real.log (2*n/ε) := by
  let k := ⌈F⌉₊ + ⌈R⌉₊ + T + 1
  have hk : 1 ≤ k := by unfold k; omega
  refine ⟨k,hk,?_⟩
  intro n ε hn he he' L d
  obtain ⟨ht,hl,hu⟩ := scaleBits_bounds hn he he'
  obtain ⟨hL,hwide,hd,h₁,h₂,h₃⟩ := internal_precision ht hn he he' hl
  have hx : 2000*scaleBits n ε ≤ L := Nat.le_mul_of_pos_left _ hk
  have hy : k ≤ L := Nat.le_mul_of_pos_right _ (by omega)
  have hx' : (((2000*scaleBits n ε):ℕ):ℝ) ≤ L := Nat.cast_le.mpr hx
  have hF : F ≤ (L:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold k at hy; omega))
  have hT : T ≤ L^2 := (show T ≤ L by unfold k at hy; omega).trans
    (by simpa using Nat.pow_le_pow_right (show 0 < L by omega) (show 1 ≤ 2 by decide))
  refine ⟨hL.trans hx,hF,hT,?_,h₁.trans (Nat.pow_le_pow_right (by decide) hx),
    h₂.trans (Real.exp_le_exp.mpr hx'),hd,
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx' (by norm_num : -(1:ℝ) ≤ 0))).trans h₃,?_⟩
  · have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    have hR : R ≤ (k:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold k; omega))
    have hR' := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α:=ℝ) d)
    have hd' := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_nonneg (α:=ℝ) d)
    have h₄ := mul_le_mul_of_nonneg_left hwide (Nat.cast_nonneg (α:=ℝ) k)
    unfold L expandedClock
    rw [Nat.cast_mul]
    unfold d at *
    linarith only [hR',hd',h₄,hk']
  · unfold L expandedClock
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) k)]

open GateBounds (narrow)
open QueryPulseThreshold (threshold)
open Recursion (weight weight_lower)

theorem schedule_budget {p : ℝ} (hp' : 0 < p) {R F : ℝ} {e : ℕ} (T : ℕ) (work : ℕ → Prop)
    (hrun : ∀ {L n W d : ℕ} {Y : ℝ}, 1000 ≤ L → F ≤ (L:ℝ) →
      threshold (1+4+6) 1 10 ≤ L^2 → 2 ≤ Y → 16*(L:ℝ)^e ≤ Y^(p/2) →
      1000+64*(1+R*d) ≤ (L:ℝ) → n ≤ 4^L → (n:ℝ) ≤ Real.exp L →
      2 ≤ n → n < 2^d → 1 ≤ W → W ≤ n → work L →
      (narrow Main.data n W).both (gateTarget p ((L:ℝ)^e) Y n W)
        (Real.exp (-(1:ℝ)*L))) :
    ∃ k e : ℕ, 1 ≤ k ∧
    ∀ {n W : ℕ} {ε : ℝ}, 1 ≤ W → W ≤ n → 0 < ε → ε ≤ 1/10 →
    let L := expandedClock k n ε
    (n ≤ (L^5)^4 ∨ (T ≤ L → work L)) →
      (narrow Main.data n W).both
        (weight p n W * ((8000*(k:ℝ))*Real.log (2*n/ε))^e) ε := by
  obtain ⟨k,hk,setup⟩ := enlarged_precision (max F (T:ℝ)) R (threshold (1+4+6) 1 10)
  obtain ⟨f,hf⟩ := overhead_power p e (splitDegree p e)
  obtain ⟨b,base⟩ := uniform_small
  obtain ⟨r,hr⟩ := ((PowerBound.fixed 20).mul PowerBound.size).pow b
  refine ⟨k,max f r,hk,?_⟩
  intro n W ε hw hw' he he' L hs
  obtain ⟨hL,hF,hT,hwide,h₁,h₂,hd,he₁,hlim⟩ := setup (hw.trans hw') he he'
  have h2 : 2 ≤ L := by change 1000 ≤ L at hL; omega
  have h1 : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have bound (j : ℕ) (hj : j ≤ max f r) : (L:ℝ)^j ≤
      ((8000*(k:ℝ))*Real.log (2*n/ε))^(max f r) :=
    (pow_le_pow_right₀ h1 hj).trans (pow_le_pow_left₀ (by positivity) hlim _)
  by_cases hsmall : n ≤ (L^5)^4
  · have hq : Site.small ∈ program L n W := by simp [program,hsmall]
    have h4 : 4 ≤ L := by change 1000 ≤ L at hL; omega
    have hb := base (le_refl 1) h4 h1 hw hw' h₁ hq
    apply GateBounds.reverse
    refine GateBounds.mono hb (mul_le_mul (weight_lower hp' (hw.trans hw') hw) ?_
      (by positivity) ((Nat.cast_nonneg _).trans (weight_lower hp' (hw.trans hw') hw))) ?_
    · exact ((le_abs_self _).trans (hr h2 (le_refl 0) (Nat.cast_nonneg _))).trans
        (bound r (le_max_right _ _))
    · rw [← neg_mul]
      exact (div_le_self (Real.exp_pos _).le (by norm_num : (1:ℝ) ≤ 80)).trans he₁
  have hs' := hs.resolve_left hsmall (Nat.cast_le.mp ((le_max_right _ _).trans hF))
  have hm : 2 ≤ n := by
    have hx : 1 ≤ (L^5)^4 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
    omega
  obtain ⟨hy,hcost⟩ := split_degree hL hp' e
  obtain ⟨m,C,hC,ok⟩ := hrun hL ((le_max_left _ _).trans hF) hT hy hcost
    hwide h₁ h₂ hm hd hw hw' hs'
  have hpow := (hf h2).trans (bound f (le_max_left _ _))
  refine ⟨m,C,hC.trans (mul_le_mul_of_nonneg_left hpow
    ((Nat.cast_nonneg _).trans (weight_lower hp' (hw.trans hw') hw))),?_⟩
  intro x y hv hx
  exact ⟨(ok x y hv hx).1.trans he₁,(ok x y hv hx).2.trans he₁⟩

/-! Convert the solved power budget to the four physical gate bounds. -/
open GateBounds Recursion

theorem forward_task {T : Task} {g δ : ℝ} (h : T.both g δ) : T.has g δ := by
  obtain ⟨a,C,hc,hv⟩ := h
  exact ⟨a,C,hc,fun x y h hx => (hv x y h hx).1⟩

theorem third_error {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/10) :
    Real.log (2*n/(ε/3)) ≤ 2*Real.log (2*n/ε) := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hx : 3 ≤ 2*n/ε := (le_div_iff₀ he).mpr (by linarith)
  have hu : 2*n/(ε/3) ≤ (2*n/ε)^2 := by
    rw [show 2*n/(ε/3) = 3*(2*n/ε) by ring,sq]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  have hl := Real.log_le_log (by positivity) hu
  rwa [Real.log_pow,Nat.cast_ofNat] at hl

theorem from_adaptive {τ : ℝ} (hτ : Rank.omega < τ)
    {k e : ℕ} (h : ∀ {n W : ℕ} {ε : ℝ}, 1 ≤ W → W ≤ n → 0 < ε → ε ≤ 1/10 →
      (narrow Main.data n W).both
        (weight (τ-2) n W * ((8000*(k:ℝ))*Real.log (2*n/ε))^e) ε) :
    GateTheorem Main.data τ := by
  obtain ⟨c₀,hc₀,hconv⟩ := MainCircuits.overhead
  let c := max c₀ (e:ℝ)
  let D := (16000*(k:ℝ))^e
  have hD : 0 ≤ D := by unfold D; positivity
  have hp : 0 < τ-2 := by linarith [Rank.two_le_omega]
  have hc : c₀ ≤ c := le_max_left _ _
  refine ⟨D+1,c,by positivity,by linarith,?_⟩
  intro n d w ε hn hd hw he he'
  have hn' : 1 ≤ n := by omega
  have hl := (HeightBudget.scale hn he he').1
  have hl' := (HeightBudget.scale hn (by positivity : 0 < ε/3) (by linarith)).1
  let P := Real.log (2*n/ε)^c
  have hP : 0 ≤ P := Real.rpow_nonneg (by linarith) _
  have hc' : ((8000*(k:ℝ))*Real.log (2*n/(ε/3)))^e ≤ D * P := by
    calc
      _ ≤ ((16000*(k:ℝ))*Real.log (2*n/ε))^e := by
        refine pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) ?_ _
        linarith only [mul_le_mul_of_nonneg_left (third_error hn he he') (Nat.cast_nonneg (α:=ℝ) k)]
      _ ≤ _ := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ hD
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
  have width (v : ℕ) (hv : 1 ≤ v) :
      (narrow Main.data n v).has (weight (τ-2) n v * (D*P)) (ε/3) := by
    apply GateBounds.cap
    rw [← min_weight (τ-2) n v]
    have hmin := le_min hv hn'
    have hh := h hmin (min_le_right _ _) (by positivity : 0 < ε/3) (by linarith)
    exact GateBounds.mono (forward_task hh) (mul_le_mul_of_nonneg_left hc'
      ((Nat.cast_nonneg _).trans (weight_lower hp hn' hmin))) le_rfl
  obtain ⟨hheight,hschur⟩ := hconv c hc n ε hn he he'
  have height (v : ℕ) (hv : 1 ≤ v) :
      (short Main.data n v).has (weight (τ-2) n v * ((D+1)*P)) (ε/3) := by
    refine GateBounds.mono (forward_task (hheight v _ (width v hv))) ?_ le_rfl
    have hv' := mul_le_mul_of_nonneg_right (weight_lower hp hn' hv) hP
    change _ + (n:ℝ)*P ≤ _
    linarith only [hv']
  have hwiden : D*P ≤ (D+1)*P :=
    mul_le_mul_of_nonneg_right (by linarith) hP
  refine ⟨GateBounds.reverse ?_,GateBounds.reverse ?_,GateBounds.reverse ?_,GateBounds.reverse ?_⟩
  · have hf := unrestrict (width n hn')
    rw [weight_full hp] at hf
    exact GateBounds.mono hf (mul_le_mul_of_nonneg_left hwiden (by positivity)) (by linarith)
  · exact GateBounds.mono (width w hw) (mul_le_mul_of_nonneg_left hwiden
      ((Nat.cast_nonneg _).trans (weight_lower hp hn' hw))) (by linarith)
  · exact GateBounds.mono (height w hw) le_rfl (by linarith)
  · refine GateBounds.mono (forward_task (hschur d _ hd (height d (by omega)))) ?_ le_rfl
    change _ + (n:ℝ)*(bits d:ℝ)*P ≤ _ * ((D+1)*P)
    linarith only [show 0 ≤ (n:ℝ)*(bits d:ℝ)*D*P by positivity]

end FourierSchur.RecursionNode

end
end

-- Recursion Node Global Devices
section

/-! The entire direct Fourier recursion fed by a priced tensor library.
Each invocation preserves its own capacity, alphabet and accuracy.
The dimension bound is needed only on devices that actually occur. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call)
open GateBounds (narrow)
open QueryPhysical (Library squares)
open Recursion (radius radius_one radius_nonneg weight)
variable {lib : Library} {P : ℕ} {w : ℕ → ℝ} {R H : ℝ}

theorem request_letters {L d m W : ℕ} {A : ℝ} {p : Deck}
    (tree : Tree L d m W A p) (hl : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) :
    ∀ r ∈ p.requests, 2 ≤ r.1.change.alphabet := by
  induction tree with
  | @grow d m W A k J b ps steps children hcorrect ih =>
    intro r hr
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨q,hq,hr'⟩ := List.mem_flatMap.mp h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr'
      exact batch_alphabet hl ((schedule (by omega : 4 ≤ L) hw hw' hm).1 _ hq) a ha
    · obtain ⟨i,hi,hr'⟩ := List.mem_flatMap.mp h
      obtain ⟨_,hi',hw₁,hw₂⟩ := (valid_children hl hw hw' hm).2.1 i hi
      exact ih i hi hw₁ (hw₂.le.trans (min_le_right _ _)) (hi'.le.trans hm) r hr'

theorem bound_dimension (l : List ℕ)
    (hl : ∀ a ∈ l, (a:ℝ) ≤ H) (hw : ∀ a : ℕ, (a:ℝ) ≤ H → w a ≤ (a:ℝ)^2 * R) :
    (l.map w).sum ≤ (squares l:ℝ) * R := by
  induction l with
  | nil => simp [squares]
  | cons a l ih =>
    have hh := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    simp only [squares,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_pow,add_mul] at hh ⊢
    exact add_le_add (hw a (hl _ List.mem_cons_self)) hh

def uniformFee (P : ℕ) (R : ℝ) (r : Request) := (r.1.change.cap:ℝ) * (P*(1+R))

theorem paid_device {r : Request} (hd : 2 ≤ r.1.change.alphabet)
    (hp : Devices lib P r.2 r.1) (hg : Weighted lib w)
    (hR : 0 ≤ R) (hr : max 1 ((r.1.change.cap:ℝ)/r.1.D) ≤ H)
    (hx : ∀ a : ℕ, (a:ℝ) ≤ H * P → w a ≤ (a:ℝ)^2 * R) :
    available (uniformFee P R) r := by
  obtain ⟨l,hh,shift⟩ := RowHalvingScale.shift hd (Real.exp_pos _) (hp (by omega))
  have hv : ∀ a ∈ l, (a:ℝ) ≤ H * P :=
    fun a ha => (hh.2 a ha).trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))
  have ht := (bound_dimension l hv hx).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh.1) hR)
  intro _
  refine RectEncoder.weaken (hg.move shift) ?_ le_rfl
  unfold uniformFee
  rw [Nat.cast_mul] at ht ⊢
  linarith only [ht]

theorem peakRate_uniform (P : ℕ) (hR : 0 ≤ R) (rs : List Request) :
    peakRate (uniformFee P R) rs ≤ (P:ℝ)*(1+R) := by
  induction rs with
  | nil => rw [peakRate]; positivity
  | cons r rs ih =>
    rw [peakRate]
    refine max_le ?_ ih
    unfold uniformFee
    rw [abs_of_nonneg (by positivity)]
    by_cases hz : r.1.change.cap = 0
    · rw [hz,Nat.cast_zero,zero_mul,zero_div]; positivity
    rw [div_le_iff₀ (by positivity : (0:ℝ) < r.1.change.cap),mul_comm (r.1.change.cap:ℝ)]

/-- The basis-change ledger is discharged by the timed device circuits.
Only the schedule of each call and prices for the actual library matter. -/
theorem devices_at_precision :
    ∃ e : ℕ, ∀ {t n W : ℕ} {ε : ℝ}, 2 ≤ t → 1 ≤ W → W ≤ n → 0 < ε → ε ≤ 1/10 →
    Real.log (2*n/ε) ≤ t →
    let L := 2000*t
    ∃ p : Deck, Tree L (2*t+1) n W 1 p ∧
      volume p.requests ≤ 2*L^6*n ∧
      (∀ v : ℝ, 0 ≤ v → (p.requests.map (basisArithmetic v)).sum ≤
        2*(L:ℝ)^6 * weight v n W) ∧
      ∀ {lib : Library} {P : ℕ} {w : ℕ → ℝ} {R : ℝ}, 0 ≤ R → Weighted lib w →
      (∀ a : ℕ, (a:ℝ) ≤ radius n W * P → w a ≤ (a:ℝ)^2 * R) →
      (∀ r ∈ p.requests, Devices lib P r.2 r.1) →
        (narrow Main.data n W).both
          ((n:ℝ)*(L:ℝ)^e*(1+P*(1+R))) ε := by
  obtain ⟨e,h⟩ := priced_at_precision
  refine ⟨e,?_⟩
  intro t n W ε ht hw hw' he he' hl L
  obtain ⟨hL,hlarge,_,hm,hsize,_⟩ := internal_precision ht (hw.trans hw') he he' hl
  obtain ⟨p,tree,run⟩ := h ht hw hw' he he' hl
  obtain ⟨hv,hr⟩ := basis_geometry tree hw hw' hm hsize (by norm_num) hlarge
  refine ⟨p,tree,hv,fun _ hp => weighted_requests tree hw hw' hm hsize (by norm_num) hlarge hp,?_⟩
  intro lib P w R hR hg hx hd
  have hc := request_letters tree (by omega : 100 ≤ 2000 * t) hw hw' hm
  have supply : p.supplied (uniformFee P R) := fun r hq =>
    paid_device (hc r hq) (hd r hq) hg hR (hr r hq) hx
  obtain ⟨⟨a,C,hC,hx'⟩,hp⟩ := run _ supply
  have hl' : (L:ℝ) = 2000*t := by simp [L]
  rw [hl']
  exact ⟨a,C,hC.trans (hp.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (peakRate_uniform P hR _)) (by positivity))),hx'⟩

end FourierSchur.RecursionNode

end
end

-- Recursion Node Print Global
section

/-! A single request table suffices for every implementation of the changes.
The supply hypothesis and the price both refer to its actual entries. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

open GateBounds (narrow)
open RowHalvingScale (tolerance Valid scale)

def demand (n W r : ℕ) : List RecursionNode.Request :=
  (request (index r n W)).vals.flatMap (read (2000*bits n r))

theorem price_bound (n t e : ℕ) {P K : ℝ}
    (hP : 0 ≤ P) (h : 2000*(t:ℝ) ≤ K) :
    (n:ℝ)*(2000*(t:ℝ))^e*(1+P) ≤ (n:ℝ)*K^e*(1+P) :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) h e)
      (Nat.cast_nonneg n))
    (add_nonneg zero_le_one hP)

theorem generated_requests :
    ∃ e : ℕ, ∀ {n W : ℕ} {ε : ℝ}, 1 ≤ W → W ≤ n → 0 < ε → ε ≤ 1/10 →
    let r := ⌈1/ε⌉₊
    let t := bits n r
    let L := 2000*t
    let req := demand n W r
    (∀ z ∈ req, z.1.change.cap ≤ n ∧
      ∃ i : ℕ, i < 2*t+1 ∧ z.2 = tolerance (1+7*i+4) L ∧
        Valid z.1.change.cap 1 (4*L + scale (1+7*i+4) 2 L) z.1) ∧
    ∀ G, (∀ z ∈ req, available G z) →
      (narrow Main.data n W).both
        ((n:ℝ)*(16000*Real.log (2*n/ε))^e*(1+peakRate G req)) ε := by
  obtain ⟨e,run⟩ := priced_at_precision
  refine ⟨e,?_⟩
  intro n W ε hw hw' he he' r t L req
  obtain ⟨ht,hl,hu⟩ := bits_bounds (hw.trans hw') he he'
  obtain ⟨hL,_,_,hm,hn,_⟩ := internal_precision ht (hw.trans hw') he he' hl
  have h100 := (by decide : 100 ≤ 1000).trans hL
  obtain ⟨p,hp,hc⟩ := run ht hw hw' he he' hl
  have eq : req = p.requests := by
    unfold req demand
    rw [request_eq]
    exact table_reads hp ((usable_iff ..).mpr ⟨h100,hw,hw',hm⟩) 1 (by norm_num)
  rw [eq]
  refine ⟨all_valid h100 hp hw hw' hm hn,?_⟩
  intro G hg
  obtain ⟨⟨a,C,hC,ok⟩,price⟩ := hc G hg
  have hP := peakRate_nonneg G p.requests
  refine ⟨a,C,hC.trans (price.trans ?_),ok⟩
  have ht' : 2000*(t:ℝ) ≤ 16000*Real.log (2*n/ε) := by
    change (t:ℝ) ≤ 8*Real.log (2*n/ε) at hu
    linarith only [hu]
  exact price_bound n t e hP ht'

end FourierSchur.RecursionNodePrint

end
end
