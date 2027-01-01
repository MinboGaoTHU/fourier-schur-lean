import FourierSchur.CircuitAssembly.Budget
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.Workspace.Ledger
import FourierSchur.Interactions.SharePulse
import FourierSchur.TensorPowers.Rate
import FourierSchur.CircuitPrimitives.FockUnitaryPulseFull
import FourierSchur.AlphabetCircuits.GridSurround
import FourierSchur.QueryCircuits.QueryScanSort
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.Interactions.NextPrintGrid

-- Main Tensor Depth
section

/-! Precision of the physical replacement along an entire descent.
Each binary key needs only additively many bits per level. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainTensor
open Model SmallUniform EffectiveLibraryBits A2TM
open LabelConversion (digits)
open Recursion (Node)
open ElementarySize (IsPolynomial index const)
variable {m w a X L v : ℕ} {b : ℝ}

theorem bits_increment (s v : ℕ) (ha : Nat.clog 2 a ≤ L) :
    digits (3*target a s v) ≤ v + (2*L+8) := by
  have ha' : a ≤ 2^L := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp ha
  have ht := (Nat.div_le_self (a^2) (max 1 s)).trans (Nat.pow_le_pow_left ha' 2)
  have h : a^2 / max 1 s + 2 ≤ 3*(2^L)^2 := by
    have hx : 0 < (2^L)^2 := by positivity
    omega
  have he := Nat.mul_le_mul_right (2^v) h
  have hk : 0 < (2^L)^2 * 2^v := by positivity
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [target,pow_add,pow_add 2 (2*L),mul_comm 2 L,pow_mul]
  linarith only [he,hk]

theorem child_half {i : ℕ} (Y : Node m w b) {calls : List (ℕ × ℕ)}
    (hc : List.ofFn Y.d = calls.map Prod.fst) (hi : i ∈ calls.map Prod.fst) : 2*i ≤ m := by
  rw [← hc] at hi
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hi
  have he : (Y.d k:ℝ) ≤ ∑ j, (Y.d j:ℝ) :=
    Finset.single_le_sum (f:=fun j => (Y.d j:ℝ)) (fun _ _ => by positivity)
      (Finset.mem_univ k)
  exact_mod_cast (show 2 * (Y.d k:ℝ) ≤ m from by linarith [Y.half])

theorem key_half {z : FourierSchur.Uniform.Instance} (hX : 2 ≤ X)
    (hz : z ∈ keys a (binarySegment m w X) v) : 2*z.1 ≤ m := by
  obtain ⟨⟨i,j⟩,hi,rfl⟩ := List.mem_map.mp hz
  have h : i = j := square_mem hi
  subst j
  obtain ⟨hl,hu,_⟩ := child_range hi
  unfold binarySegment at hu
  have he : i ≤ min (w^2) m / X := by omega
  change 2*i ≤ m
  rw [mul_comm]
  exact (Nat.mul_le_mul he hX).trans
    ((Nat.div_mul_le_self _ _).trans (min_le_right _ _))

def depthBits (L m : ℕ) := L + (L-Nat.clog 2 m)*(2*L+8)
def totalBits (L : ℕ) := L + L*(2*L+8)

theorem totalBits_poly : IsPolynomial totalBits :=
  index.add (index.mul (((const 2).mul index).add (const 8)))

theorem depthBits_le (L m : ℕ) : depthBits L m ≤ totalBits L :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _

theorem depth_step {i : ℕ} (hm : 2 ≤ m) (hi : 2*i ≤ m) (hL : Nat.clog 2 m ≤ L) :
    depthBits L m + (2*L+8) ≤ depthBits L i := by
  have hh : Nat.clog 2 i < Nat.clog 2 m := by
    rw [Nat.clog_of_two_le (by decide : 1 < 2) hm]
    exact Nat.lt_succ_of_le (Nat.clog_mono_right 2 (by omega))
  have hk : L - Nat.clog 2 m + 1 ≤ L - Nat.clog 2 i := by omega
  have he := Nat.mul_le_mul_right (2*L+8) hk
  rw [Nat.succ_mul] at he
  unfold depthBits
  omega

theorem precision_descent (Y : Node m w b) (hm : 2 ≤ m) (hX : 2 ≤ X)
    (hL : Nat.clog 2 m ≤ L) {calls tensors : List (ℕ × ℕ)}
    (hc : List.ofFn Y.d = calls.map Prod.fst)
    (hd : ∀ z ∈ calls, digits z.2 ≤ depthBits L m + (2*L+8))
    (ht : ∀ z ∈ tensors, Nat.clog 2 z.1 ≤ L ∧ z.2 ≤ depthBits L m)
    {x : FourierSchur.Uniform.Instance} (hx : x ∈ dispatch w (binarySegment m w X) calls tensors) :
    2*x.1 ≤ m ∧ digits x.2.2 ≤ depthBits L x.1 ∧ depthBits L x.1 ≤ totalBits L := by
  suffices h : 2*x.1 ≤ m ∧ digits x.2.2 ≤ depthBits L m + (2*L+8) from
    ⟨h.1,h.2.trans (depth_step hm h.1 hL),depthBits_le _ _⟩
  rw [dispatch,List.mem_append,List.mem_map,List.mem_flatMap] at hx
  rcases hx with ⟨z,hz,rfl⟩|⟨z,hz,he⟩
  · exact ⟨child_half Y hc (List.mem_map_of_mem (f:=Prod.fst) hz),hd z hz⟩
  · refine ⟨key_half hX he,?_⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact (bits_increment _ _ (ht z hz).1).trans (Nat.add_le_add_right (ht z hz).2 _)

end FourierSchur.MainTensor

end
end

-- Main Tensor Binary
section

/-! A binary implementation of the scheduled tensor lookup. The inputs
are the node capacity, width, tariff base, alphabet, precision denominator
and call index in that order. Invalid indices return the zero key. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.MainTensor.Binary
open SmallUniform A2TM EffectiveLibraryBits
open LabelConversion (digits)
open FourierSchur.Uniform (Instance)

def pack (m w b a q j : ℕ) :=
  Nat.pair m (Nat.pair w (Nat.pair b (Nat.pair a (Nat.pair q j))))
def m (z : ℕ) := z.unpair.1
def w (z : ℕ) := z.unpair.2.unpair.1
def b (z : ℕ) := z.unpair.2.unpair.2.unpair.1
def a (z : ℕ) := z.unpair.2.unpair.2.unpair.2.unpair.1
def q (z : ℕ) := z.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1
def j (z : ℕ) := z.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2

def clock (m b a q : ℕ) :=
  Nat.clog 2 m + Nat.clog 2 b + Nat.clog 2 a + digits q

def s (p : ℝ) (z : ℕ) := binarySegment (m z) (w z) (compression p (b z))
def v (z : ℕ) := depthBits (clock (m z) (b z) (a z) (q z)) (m z)
def answer (p : ℝ) (z : ℕ) : ℕ × Instance :=
  (count (a z) (s p z), lookup (a z) (s p z) (v z) (j z))

theorem inputs (p : ℝ) : Fast a ∧ Fast (s p) ∧ Small v ∧ Fast j := by
  have h₁ := TMPair.unpair
  have h₂ := TMPair.unpair.comp h₁.snd
  have h₃ := TMPair.unpair.comp h₂.snd
  have h₄ := TMPair.unpair.comp h₃.snd
  have h₅ := TMPair.unpair.comp h₄.snd
  have hm : Fast m := h₁.fst
  have hw : Fast w := h₂.fst
  have hb : Fast b := h₃.fst
  have ha : Fast a := h₄.fst
  have hq : Fast q := h₅.fst
  have hj : Fast j := h₅.snd
  have hs : Fast (s p) := compression_fast p hm hw hb
  have hL : Small (fun z => clock (m z) (b z) (a z) (q z)) :=
    (((small_index.comp hm).add (small_index.comp hb)).add
      (small_index.comp ha)).add (SmallEraseTM.bits_small.comp hq)
  have hv : Small v :=
    hL.add ((hL.sub (small_index.comp hm)).mul (((Small.const 2).mul hL).add (Small.const 8)))
  exact ⟨ha,hs,hv,hj⟩

theorem answer_fast (p : ℝ) : Fast (answer p) := by
  obtain ⟨ha,hs,hv,hj⟩ := inputs p
  exact (count_fast ha hs).pair (query_fast ha hs hv hj)

theorem answer_at (p : ℝ) (M W B C Q J : ℕ) :
    let out := answer p (pack M W B C Q J)
    let step := binarySegment M W (compression p B)
    let depth := depthBits (clock M B C Q) M
    let stream := keys C step depth
    out.1 = stream.length ∧
    stream[J]? = (if J < out.1 then some out.2 else none) ∧
    (out.1 ≤ J → out.2 = (0,0,0)) := by
  simp only [answer,pack,s,v,m,w,b,a,q,j,Nat.unpair_pair]
  refine ⟨(query_count ..).symm,query_index ..,?_⟩
  intro h
  exact if_neg (Nat.not_lt_of_ge h)

theorem answer_size (z : ℕ) :
    v z ≤ totalBits (clock (m z) (b z) (a z) (q z)) := depthBits_le _ _

theorem answer_depth (z : ℕ) :
    Nat.clog 2 (a z) ≤ v z ∧ digits (q z) ≤ v z := by
  unfold v depthBits clock
  omega

theorem numeric_error {k n : ℕ} (hk : digits n ≤ k) :
    ((2:ℝ)^k)⁻¹ ≤ 1/((n:ℝ)+1) := by
  have h : n+1 ≤ 2^k :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hk
  have hc : (n:ℝ)+1 ≤ 2^k := by exact_mod_cast h
  rw [← one_div]
  exact one_div_le_one_div_of_le (by positivity) hc

theorem answer_error (z : ℕ) :
    ((2:ℝ)^v z)⁻¹ ≤ 1/((q z:ℝ)+1) :=
  numeric_error (n:=q z) (k:=v z) (answer_depth z).2

end FourierSchur.MainTensor.Binary

end
end

-- Main Tensor Grow
section

/-! A single polynomial tariff pays for the node and every tensor site
at every permissible depth of the recursion. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.MainTensor
open Recursion (Node)
open ElementarySize (IsPolynomial const index)
open EffectiveLibraryBits
open SmallUniform (polynomial_fast)
variable {m w : ℕ} {A B : ℝ}

def enlarge (Y : Node m w A) (h : A ≤ B) : Node m w B where
  k := Y.k
  d := Y.d
  j := Y.j
  a := Y.a
  nontrivial := Y.nontrivial
  half := Y.half
  mass := Y.mass.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m))
  bound i := (Y.bound i).trans (mul_le_mul_of_nonneg_left h (Recursion.radius_nonneg ..))

def tariff (P : Polynomial ℕ) (k L : ℕ) := 2 + L^k + P.eval (totalBits L)

theorem tariff_facts (P : Polynomial ℕ) (k L : ℕ) :
    2 ≤ tariff P k L ∧ (L:ℝ)^k ≤ (tariff P k L:ℝ) ∧
    P.eval (totalBits L) ≤ tariff P k L := by
  unfold tariff
  refine ⟨(Nat.le_add_right ..).trans (Nat.le_add_right ..),?_,Nat.le_add_left ..⟩
  rw [← Nat.cast_pow]
  exact Nat.cast_le.mpr ((Nat.le_add_left ..).trans (Nat.le_add_right ..))

theorem tariff_poly (P : Polynomial ℕ) (k : ℕ) : IsPolynomial (tariff P k) :=
  ((const 2).add (index.pow k)).add (SmallCost.compose_poly P totalBits_poly)

theorem tariff_fast (P : Polynomial ℕ) (k : ℕ) : Fast (tariff P k) := by
  obtain ⟨Q,hQ⟩ := tariff_poly P k
  rw [← funext hQ]
  exact polynomial_fast _

theorem allowance_poly (p : ℝ) (P : Polynomial ℕ) (k : ℕ) :
    IsPolynomial (fun L => 16 * (tariff P k L)^ratePower p) :=
  (const 16).mul ((tariff_poly P k).pow _)

theorem tariff_search {M W L : ℕ → ℕ} (p : ℝ) (P : Polynomial ℕ) (k : ℕ)
    (hm : Fast M) (hw : Fast W) (hl : Fast L) :
    Fast (fun i => binarySegment (M i) (W i) (compression p (tariff P k (L i)))) :=
  compression_fast p hm hw ((tariff_fast P k).comp hl)

end FourierSchur.MainTensor

end
end

-- Main Tensor Precision
section

/-! Error recurrence for arbitrary alphabets and actual segment requests.
At a child the precision increases by at most a fixed additive number of
bits per logarithmic scale. In particular there is no multiplication of
the required accuracy exponent at the next tensor step. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.MainTensor
open FourierSchur.Uniform (Instance)
open LabelConversion (digits)
variable {a m w L X v q : ℕ} {A c : ℝ}

def precisionRate (A : ℝ) := ⌈A / Real.log 2⌉₊

theorem precision_rate (hA : 0 ≤ A) :
    A ≤ (precisionRate A : ℝ)*Real.log 2 ∧
    (precisionRate A : ℝ)*Real.log 2 ≤ A + Real.log 2 := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(div_le_iff₀ h).mp (Nat.le_ceil _),?_⟩
  have ht := (Nat.ceil_lt_add_one (div_nonneg hA h.le)).le
  have hu := mul_le_mul_of_nonneg_right ht h.le
  rw [add_mul,div_mul_cancel₀ _ h.ne',one_mul] at hu
  exact hu

theorem precision_error (hA : 0 ≤ A) (L : ℕ) :
    ((2:ℝ)^(precisionRate A*L))⁻¹ ≤ Real.exp (-A*L) := by
  rw [neg_mul,Real.exp_neg]
  apply (inv_le_inv₀ (by positivity) (Real.exp_pos _)).mpr
  have he := mul_le_mul_of_nonneg_right (precision_rate hA).1 (Nat.cast_nonneg (α:=ℝ) L)
  refine (Real.exp_le_exp.mpr he).trans_eq ?_
  rw [mul_right_comm,← Nat.cast_mul,Real.exp_nat_mul,Real.exp_log (by norm_num)]

def increment (c : ℝ) := (2*(rate c:ℝ) + 9)*Real.log 2

theorem segment_suffices (hA : 0 ≤ A) (hL : 1 ≤ L) (ha : (a:ℝ) ≤ Real.exp (c*L))
    (s : ℕ) :
    Real.exp (-(A + increment c)*L) ≤ 1/((3*target a s (precisionRate A*L):ℕ):ℝ) := by
  have hn := target_large a s (precisionRate A*L)
  have hn' : 0 < target a s (precisionRate A*L) := by omega
  have hd := bits_increment s (precisionRate A*L) (dim_bits ha)
  have hc := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hd
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [neg_mul,Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  refine le_trans (b:=(2:ℝ)^(precisionRate A*L+(2*(rate c*L)+8))) ?_ ?_
  · exact_mod_cast (Nat.le_succ _).trans hc
  · rw [← Real.exp_log (by norm_num : (0:ℝ) < 2), ← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    unfold increment
    have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
    linarith only [mul_le_mul_of_nonneg_right (precision_rate hA).2 (Nat.cast_nonneg (α:=ℝ) L),
      mul_le_mul_of_nonneg_right hl hp.le]

theorem digits_error (hq : 0 < q) (hv : digits q ≤ v) :
    ((2:ℝ)^v)⁻¹ ≤ 1/(q:ℝ) := by
  rw [← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by
    exact_mod_cast (Nat.le_succ _).trans ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hv))

theorem child_error {z : Instance} (hm : 2 ≤ m) (hX : 2 ≤ X)
    (hL : Nat.clog 2 m ≤ L) (ha : Nat.clog 2 a ≤ L)
    (hz : z ∈ keys a (binarySegment m w X) (depthBits L m)) :
    ((2:ℝ)^depthBits L z.1)⁻¹ ≤ 1/(z.2.2:ℝ) := by
  have hs := depth_step hm (key_half hX hz) hL
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
  apply digits_error
  · have := target_large a (binarySegment m w X) (depthBits L m)
    dsimp only
    omega
  · exact (bits_increment _ _ ha).trans hs

end FourierSchur.MainTensor

end
end

-- Exterior Sparse Header
section

/-! Clean preparation of a one-bit exterior directory. One NOT per
vacant row writes the high address bit. The slot count and prefix
length are binary parameters of the generating machine. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open Model Model.Generation
open SmallUniform (bitNot not_run uniform_not uniform_range)
open Toffoli (flipAt flip_same flip_other)
open NandCompiler (ket zeros)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical
variable {N m r : ℕ}

def offset (s p j : ℕ) := s + j*(p+1) + p

def high (s p m N : ℕ) : Bits N :=
  fun i => decide (∃ j < m, i.val = offset s p j)

theorem high_at (s p m : ℕ) (i : Fin N) :
    high s p m N i = true ↔ ∃ j < m, i.val = offset s p j := by
  simp only [high,decide_eq_true_eq]

def pin (s p : ℕ) (h : 0 < N) (j : ℕ) : Fin N :=
  ⟨offset s p j % N,Nat.mod_lt _ h⟩

theorem pin_val {s p i : ℕ} (h : 0 < N) (hc : s+m*(p+1) ≤ N) (hi : i < m) :
    (pin s p h i).val = offset s p i := by
  apply Nat.mod_eq_of_lt
  have ht := Nat.mul_le_mul_right (p+1) hi
  rw [Nat.succ_mul] at ht
  unfold offset
  omega

theorem high_update {s p : ℕ} (h : 0 < N) (hc : s+m*(p+1) ≤ N) (hr : r < m) :
    flipAt (pin s p h r) (high s p r N) = high s p (r+1) N := by
  funext i
  by_cases hi : i = pin s p h r
  · subst i
    have h₀ : high s p r N (pin s p h r) = false := by
      rw [← Bool.not_eq_true,high_at,pin_val h hc hr]
      rintro ⟨j,hj,e⟩
      have ht : j*(p+1) < r*(p+1) := Nat.mul_lt_mul_of_pos_right hj (Nat.succ_pos p)
      unfold offset at e
      omega
    rw [flip_same,h₀,Bool.not_false,eq_comm,high_at,pin_val h hc hr]
    exact ⟨r,Nat.lt_succ_self _,rfl⟩
  rw [flip_other hi,Bool.eq_iff_iff,high_at,high_at]
  constructor
  · rintro ⟨j,hj,e⟩
    exact ⟨j,Nat.lt_succ_of_lt hj,e⟩
  rintro ⟨j,hj,e⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with h'|h'
  · subst j
    exact False.elim (hi (Fin.ext (e.trans (pin_val h hc hr).symm)))
  exact ⟨j,h',e⟩

def stage (s p m : ℕ) (h : 0 < N) : Circuit N :=
  (List.range m).flatMap fun j => [bitNot (pin s p h j)]

theorem stage_length (s p m : ℕ) (h : 0 < N) : (stage s p m h).length = m := by
  simp [stage]

theorem stage_run (s p : ℕ) (h : 0 < N) (hc : s+m*(p+1) ≤ N) :
    run (stage s p m h) (ket (zeros N)) = ket (high s p m N) := by
  induction m with
  | zero =>
    have he : high s p 0 N = zeros _ := by funext i; simp [high,zeros]
    rw [he]
    rfl
  | succ m ih =>
    have he : stage s p (m+1) h = stage s p m h ++ [bitNot (pin s p h m)] := by
      simp [stage,List.range_succ]
    have hm : s+m*(p+1) ≤ N := by rw [Nat.succ_mul] at hc; omega
    rw [he,run_append,ih hm,not_run,high_update h hc (Nat.lt_succ_self m)]

variable {S P M A : ℕ → ℕ}

attribute [local irreducible] EffectiveLibraryBits.Fast
theorem stage_uniform (hs : Fast S) (hp : Fast P) (hm : Fast M) (ha : Fast A)
    (h : ∀ z, 0 < A z) :
    Uniform parameters A (fun z => stage (S z) (P z) (M z) (h z)) := by
  let f := fun z j => pin (S z) (P z) (h z) j
  have hi : Fast (fun z : ℕ => (f z.unpair.1 z.unpair.2).val) :=
    TMDiv.nat_mod.comp ((fadd (fadd (hs.comp TMPair.unpair.fst)
      (fmul TMPair.unpair.snd ((fadd hp (fast_const 1)).comp TMPair.unpair.fst)))
      (hp.comp TMPair.unpair.fst)).pair (ha.comp TMPair.unpair.fst))
  exact uniform_range (fun z j => [bitNot (f z j)]) ha hm
    (fun z => (stage_length (S z) (P z) (M z) (h z)).ge)
    (uniform_not (i:=fun z => f z.unpair.1 z.unpair.2) (ha.comp TMPair.unpair.fst) hi)

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Main Space Print Batch
section

/-! # Output-sensitive row generation with independently indexed subregisters -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5900
noncomputable section
namespace FourierSchur.MainInstall.Sequencer
open Model Model.Generation QueryPhysical EffectiveLibraryBits
open SmallUniform SmallEraseTM
open InteractionLayerNext (Printed Installed Receipt reserve reserve_uniform reserve_eq slotLibrary)
variable {W K A : ℕ → ℕ} {n m M N d D G R a r : ℕ} {δ : ℝ}
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
variable {F : ℕ → ℕ → Σ n, Circuit n} {B : ℕ → ℕ → ℕ}

def row (n a : ℕ) (v : Σ n, Circuit n) : Circuit n :=
  reserve ⟨a+v.1,SchurControl.carry a v.2⟩ n

theorem row_eq (v : Σ n, Circuit n) (h : a+v.1 ≤ n) :
    row n a v = block a h v.2 :=
  reserve_eq ⟨a+v.1,SchurControl.carry a v.2⟩ h

theorem row_length (v : Σ n, Circuit n) (h : a+v.1 ≤ n) :
    (row n a v).length = v.2.length := by
  rw [row_eq v h,block_length]

theorem row_uniform (hw : Fast W) (ha : Fast A) (hv : Printed V) :
    Uniform parameters W (fun q => row (W q) (A q) (V q)) := by
  have hu := carry_uniform hv.2.1 ha
  exact reserve_uniform (V:=fun q => ⟨A q+(V q).1,SchurControl.carry (A q) (V q).2⟩)
    ⟨nplus ha hv.1,hu,TMAdjoint.uniform_dagger hu⟩ hw

def tape (n r : ℕ) (off : ℕ → ℕ) (cells : ℕ → Σ n, Circuit n) : Circuit n :=
  (List.range r).flatMap fun i => row n (off i) (cells i)

theorem tape_length (off : ℕ → ℕ) (cells : ℕ → Σ n, Circuit n)
    (h : ∀ i<r, off i+(cells i).1 ≤ n) :
    (tape n r off cells).length =
      ((List.range r).map (fun i => (cells i).2.length)).sum := by
  unfold tape
  rw [List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  exact row_length (cells i) (h i (List.mem_range.mp hi))

theorem emits (off : ℕ → ℕ) (cells : ℕ → Σ n, Circuit n)
    (h : ∀ i<r, off i+(cells i).1 ≤ n) (hp : ∀ i<r, 0<(cells i).2.length) :
    r ≤ (tape n r off cells).length := by
  rw [tape_length off cells h]
  clear h
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    exact Nat.add_le_add (ih fun i hi => hp i (Nat.lt_succ_of_lt hi)) (hp r (Nat.lt_succ_self r))

def atIndex {α : Type} (f : ℕ → ℕ → α) (z : ℕ) := f z.unpair.1 z.unpair.2

theorem printed (hw : Fast W) (hk : Fast K)
    (ha : Fast (atIndex B)) (hf : Printed (atIndex F))
    (h : ∀ q, ∀ i<K q, B q i + (F q i).1 ≤ W q)
    (hp : ∀ q, ∀ i<K q, 0<(F q i).2.length) :
    Printed (fun q => ⟨W q,tape (W q) (K q) (B q) (F q)⟩) := by
  let D := fun q i => row (W q) (B q i) (F q i)
  have hu : Uniform parameters W (rows D K) :=
    uniform_range D hw hk (fun q => emits (B q) (F q) (h q) (hp q))
      (row_uniform (hw.comp TMPair.unpair.fst) ha hf)
  exact ⟨hw,hu,TMAdjoint.uniform_dagger hu⟩

theorem bill (off : ℕ → ℕ) (cells : ℕ → Σ n, Circuit n)
    (price : ℕ → ℕ) (calls : ℕ → List ℕ)
    (h : ∀ i<r, off i+(cells i).1 ≤ n)
    (hc : ∀ i<r, Billed (Extended lib) (cells i).2 (price i) (calls i)) :
    Billed (Extended lib) (tape n r off cells)
      ((List.range r).map price).sum ((List.range r).flatMap calls) := by
  apply InteractionLayerNext.Outer.many
  intro i hi
  have hl := List.mem_range.mp hi
  rw [row_eq _ (h i hl)]
  exact ((hc i hl).place (GridFlagAux.turn (Control.flat (off i) (cells i).1))).place
    (widenLayout (h i hl))

theorem receipt (hi : Installed V lib N M D G R δ) (hd : d ≤ D)
    (off : ℕ → ℕ) (cells : ℕ → Σ n, Circuit n)
    (price : ℕ → ℕ) (calls : ℕ → List ℕ)
    (h : ∀ i<r, off i+(cells i).1 ≤ n)
    (hc : ∀ i<r, Billed (Extended (slotLibrary V N M d D)) (cells i).2 (price i) (calls i)) :
    let indices := List.range r
    let k := (indices.map price).sum
    let ks := indices.flatMap calls
    ∃ g ≤ k + ks.sum*G, ∃ l : List ℕ, squares l ≤ ks.sum*G ∧
      Receipt V lib N M d D (max 1 ((M:ℝ)/D)*G) (tape n r off cells) k g ks l :=
  hi.outer_receipt hd (bill off cells price calls h hc)

end FourierSchur.MainInstall.Sequencer

end
end

-- Main Space Print Total
section

/-! # Total printing for an unbounded binary number of possibly empty calls

A cancelling two-gate pair pays for each index. On valid calls the action is
unchanged, even in superposition, and both bills include the extra gates. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainInstall.Sequencer
open Model Model.Generation QueryPhysical EffectiveLibraryBits
open SmallUniform SmallEraseTM
open InteractionLayerNext (Printed Installed Receipt slotLibrary)
open InteractionLayerNext.Slot (stamp stamp_length stamp_run stamp_uniform)
variable {W K : ℕ → ℕ} {n M N d D G R r : ℕ} {δ : ℝ}
variable {V : ℕ → Σ n, Circuit n} {lib : Library}
variable {F : ℕ → ℕ → Σ n, Circuit n} {B : ℕ → ℕ → ℕ}

def marked (h : 0<n) (r : ℕ) (off : ℕ → ℕ) (cells : ℕ → Σ n, Circuit n) : Circuit n :=
  (List.range r).flatMap fun i => row n (off i) (cells i) ++ stamp h

theorem marked_length (hn : 0<n) (r : ℕ) (off : ℕ → ℕ) (cells : ℕ → Σ n, Circuit n) :
    (marked hn r off cells).length = (tape n r off cells).length + 2*r := by
  induction r with
  | zero => simp [marked,tape]
  | succ r ih =>
    unfold marked tape at *
    rw [List.range_succ,List.flatMap_append,List.flatMap_append,List.flatMap_singleton,
      List.flatMap_singleton,Model.append_cost,Model.append_cost,Model.append_cost,
      stamp_length,ih]
    omega

theorem marked_run (hn : 0<n) (r : ℕ) (off : ℕ → ℕ)
    (cells : ℕ → Σ n, Circuit n) (x : Space n) :
    run (marked hn r off cells) x = run (tape n r off cells) x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    unfold marked tape at *
    rw [List.range_succ,List.flatMap_append,List.flatMap_append,List.flatMap_singleton,
      List.flatMap_singleton,Model.run_append,Model.run_append,Model.run_append,stamp_run,ih]

theorem marked_printed (hw : Fast W) (hn : ∀ q, 0<W q) (hk : Fast K)
    (ha : Fast (atIndex B)) (hf : Printed (atIndex F)) :
    Printed (fun q => ⟨W q,marked (hn q) (K q) (B q) (F q)⟩) := by
  let D := fun q i => row (W q) (B q i) (F q i) ++ stamp (hn q)
  have hu : Uniform parameters W (rows D K) := by
    refine uniform_range D hw hk ?_ ?_
    · intro q
      change K q ≤ (marked (hn q) (K q) (B q) (F q)).length
      rw [marked_length]
      omega
    · have hw' := hw.comp TMPair.unpair.fst
      exact TMAdjoint.uniform_append (row_uniform hw' ha hf)
        (stamp_uniform hw' (fun z => hn z.unpair.1))
  exact ⟨hw,hu,TMAdjoint.uniform_dagger hu⟩

theorem marked_bill (hn : 0<n) (off : ℕ → ℕ) (cells : ℕ → Σ n, Circuit n)
    (price : ℕ → ℕ) (calls : ℕ → List ℕ)
    (h : ∀ i<r, off i+(cells i).1 ≤ n)
    (hc : ∀ i<r, Billed (Extended lib) (cells i).2 (price i) (calls i)) :
    Billed (Extended lib) (marked hn r off cells)
      (((List.range r).map price).sum + 2*r) ((List.range r).flatMap calls) := by
  induction r with
  | zero => exact .gates []
  | succ r ih =>
    have he := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      (fun i hi => hc i (Nat.lt_succ_of_lt hi))
    have hr := h r (Nat.lt_succ_self r)
    have hf : Billed (Extended lib) (row n (off r) (cells r)) (price r) (calls r) := by
      rw [row_eq (cells r) hr]
      exact ((hc r (Nat.lt_succ_self r)).place
        (GridFlagAux.turn (Control.flat (off r) (cells r).1))).place (widenLayout hr)
    have hm := he.seq (hf.seq (Billed.gates (stamp hn)))
    rw [stamp_length,List.append_nil] at hm
    unfold marked at hm ⊢
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.map_append,
      List.map_singleton,List.sum_append,List.sum_singleton,List.flatMap_append,List.flatMap_singleton]
    convert hm using 1
    omega

theorem marked_receipt (hi : Installed V lib N M D G R δ) (hd : d ≤ D)
    (hn : 0<n) (off : ℕ → ℕ) (cells : ℕ → Σ n, Circuit n)
    (price : ℕ → ℕ) (calls : ℕ → List ℕ)
    (h : ∀ i<r, off i+(cells i).1 ≤ n)
    (hc : ∀ i<r, Billed (Extended (slotLibrary V N M d D)) (cells i).2 (price i) (calls i)) :
    let indices := List.range r
    let k := (indices.map price).sum + 2*r
    let ks := indices.flatMap calls
    ∃ g ≤ k + ks.sum*G, ∃ l : List ℕ, squares l ≤ ks.sum*G ∧
      Receipt V lib N M d D (max 1 ((M:ℝ)/D)*G) (marked hn r off cells) k g ks l :=
  hi.outer_receipt hd (marked_bill hn off cells price calls h hc)

end FourierSchur.MainInstall.Sequencer

end
end

-- Main Space Print Budget
section

/-! Exact accounting for the two orientations of each controlled call,
including the two identity gates reserved by the binary enumerator. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
noncomputable section
namespace FourierSchur.MainInstall.Sequencer

def twiceKeys (r : ℕ) (K : ℕ → ℕ) :=
  (List.range r).flatMap (fun j => [K j,K j])

def volume (r : ℕ) (K : ℕ → ℕ) :=
  ((List.range r).map K).sum

theorem twice_sum (r : ℕ) (K : ℕ → ℕ) :
    (twiceKeys r K).sum = 2*volume r K := by
  induction r with
  | zero => simp [volume,twiceKeys]
  | succ r ih =>
    unfold twiceKeys volume at ih ⊢
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.sum_append,
      List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega

theorem price_bound {r G : ℕ} {K w : ℕ → ℕ}
    (hb : ∀ j<r, 0<K j ∧ w j ≤ K j*G) :
    ((List.range r).map (fun j => 14*(w j+1))).sum + 2*r + (twiceKeys r K).sum*G ≤
      volume r K * (16*G+16) := by
  rw [twice_sum,mul_assoc]
  induction r with
  | zero => simp [volume]
  | succ r ih =>
    have h := ih (fun j hj => hb j (Nat.lt_succ_of_lt hj))
    obtain ⟨hp,hw⟩ := hb r (Nat.lt_succ_self r)
    unfold volume at h ⊢
    rw [List.range_succ,List.map_append,List.sum_append,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    rw [Nat.add_mul,Nat.add_mul]
    rw [show K r * (16*G+16) = 16*(K r*G) + 16*K r by ring]
    omega

end FourierSchur.MainInstall.Sequencer

end
end

-- Main Space Print Slots
section

/-! Binary requests with variable orientation, capacity and address.
No lower bound on the number of gates emitted by the recursive call
is needed for generation. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainInstall.Sequencer
open Model Model.Generation QueryPhysical EffectiveLibraryBits
open InteractionLayerNext (slotKey slotKey_fast Printed Installed slotLibrary Receipt single_bill)
open InteractionLayerNext.Rows (directed printed_signed)
variable {N M d D G R n r : ℕ} {V : ℕ → Σ n, Circuit n} {lib : Library} {δ : ℝ}
variable {W K H Y : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

abbrev Item := ℕ × ℕ × Bool

def cell (V : ℕ → Σ n, Circuit n) (N D : ℕ) (x : Item) :=
  directed (V (slotKey N x.1 D x.2.1)) x.2.2

def load (V : ℕ → Σ n, Circuit n) (N D : ℕ)
    (hn : 0<n) (r : ℕ) (off : ℕ → ℕ) (x : ℕ → Item) :=
  marked hn r off (fun j => cell V N D (x j))

theorem load_printed {x : ℕ → ℕ → Item}
    (hv : Printed V) (hh : Fast H) (hy : Fast Y)
    (hw : Fast W) (hn : ∀ q, 0<W q) (hk : Fast K)
    (ha : Fast (atIndex B)) (hx : Fast (atIndex x)) :
    Printed (fun q => ⟨W q,load V (H q) (Y q) (hn q) (K q) (B q) (x q)⟩) := by
  have hi := TMPair.unpair.fst
  have hs := slotKey_fast (hh.comp hi) hx.fst (hy.comp hi) hx.snd.fst
  exact marked_printed (F:=fun q j => cell V (H q) (Y q) (x q j)) hw hn hk ha
    (printed_signed hv hs hx.snd.snd)

def eligible (M d : ℕ) (x : Item) :=
  0 < x.1 ∧ x.1 ≤ M ∧ 0 < x.2.1 ∧ x.2.1 ≤ d

theorem cell_bill {x : Item} (hx : eligible M d x) :
    Billed (Extended (slotLibrary V N M d D)) (cell V N D x).2 0 [x.1] := by
  obtain ⟨ha,hb,hc,hd⟩ := hx
  have hs := single_bill (V:=V) (N:=N) (D:=D) ha hb hc hd
  unfold cell directed
  dsimp only
  split
  · exact hs.dagger
  · exact hs

theorem cell_length (V : ℕ → Σ n, Circuit n) (N D : ℕ) (x : Item) :
    (cell V N D x).2.length = (V (slotKey N x.1 D x.2.1)).2.length := by
  unfold cell directed
  dsimp only
  split
  · exact Model.dagger_cost _
  · rfl

theorem load_verified (h : Installed V lib N M D G R δ) (hd : d ≤ D)
    (hn : 0<n) {off : ℕ → ℕ} {x : ℕ → Item}
    (hx : ∀ j<r, eligible M d (x j)) (ho : ∀ j<r, off j + (x j).1*G ≤ n) :
    let ks := (List.range r).map (fun j => (x j).1)
    let c := load V N D hn r off x
    (∀ z, run c z = run (tape n r off (fun j => cell V N D (x j))) z) ∧
    c.length = ((List.range r).map (fun j =>
      (V (slotKey N (x j).1 D (x j).2.1)).2.length)).sum + 2*r ∧
    ∃ g ≤ 2*r + ks.sum*G, ∃ l : List ℕ, squares l ≤ ks.sum*G ∧
      Receipt V lib N M d D (max 1 ((M:ℝ)/D)*G) c (2*r) g ks l := by
  intro ks c
  have hf : ∀ j<r, off j + (cell V N D (x j)).1 ≤ n := by
    intro j hj
    obtain ⟨ha,hb,hc,he⟩ := hx j hj
    exact (Nat.add_le_add_left (h.slot_receipt ha hb hc he hd).1 _).trans (ho j hj)
  refine ⟨marked_run hn r off _,?_,?_⟩
  · unfold c load
    rw [marked_length,tape_length _ _ hf]
    simp only [cell_length]
  · have ht := marked_receipt h hd hn off (fun j => cell V N D (x j)) (fun _ => 0)
      (fun j => [(x j).1]) hf (fun j hj => cell_bill (hx j hj))
    have hm (l : List ℕ) : l.flatMap (fun j => [(x j).1]) = l.map (fun j => (x j).1) := by
      induction l with
      | nil => rfl
      | cons j l ih => simp [ih]
    simpa [ks,c,load,hm] using ht

end FourierSchur.MainInstall.Sequencer

end
end
