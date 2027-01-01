import FourierSchur.MainResults.RecursiveConstruction
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.Workspace.StackSweep
import FourierSchur.Recursion.MarketByCapInduct
import FourierSchur.MainResults.TensorTree
import FourierSchur.Recursion.MarketSize
import FourierSchur.Uniformity.PositiveVariableMiddleSplit
import FourierSchur.Workspace.Rate

-- Main Install Root
section

/-! The concrete root Fourier circuit is a generated narrow family.
This establishes the substitution invariant at the seed, including
its width bound at every legal binary key. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7200
noncomputable section
namespace FourierSchur.MainInstall.Recursive
open Model SmallUniform MainTensor
open PulseSlot.Variable.Physical.Digit.Unified (growthRate)
open LabelConversion (digits)
open Ticket (Tariff)
variable {i q R : ℕ}

theorem narrow_of_short {b : ℕ} {C : Circuit (SchurSlice.W i+b)} {δ : ℝ}
    (h : psRestricted i C δ) : narrowAt i C δ := by
  rintro x y ⟨r,_,hx,hy⟩
  exact h x y ⟨r,fun l hl => (hl ((InitOverlap.height_le_size l.2.1).trans (Nat.le_of_lt_succ l.1.isLt))).elim,hx,hy⟩

theorem root_valid (hi : 2 ≤ i) (hq : 10 ≤ q) :
    narrowAt i (psRoot (i,i,q)) (1/(q:ℝ)) := by
  exact narrow_of_short (C:=psRoot (i,i,q)) (psRoot_at hi i hq)

theorem root_tape (hi : 2 ≤ i) (hq : 10 ≤ q) (hR : Nat.clog 2 (2*i*q) ≤ R) :
    psRootExtra (i,i,q) ≤ i * rootSpaceFee R := by
  let r := SmallValid.bits (denom i q)
  have h₀ : i+1 ≤ 2*i := by omega
  have hd : digits i ≤ R :=
    (Nat.clog_mono_right 2 (h₀.trans (Nat.le_mul_of_pos_right (2*i) (by omega : 0 < q)))).trans hR
  have hh : SmallValid.bits i ≤ R :=
    (Nat.clog_mono_right 2 (Nat.le_succ i)).trans hd
  have hr : r ≤ R :=
    (Nat.clog_mono_right 2 (Nat.mul_le_mul_right q h₀)).trans hR
  have hp : SmallDigits.precision i r ≤ 11*R+17 := by
    change Nat.clog 2 i ≤ R at hh
    unfold SmallDigits.precision
    omega
  have h₁ : digits i + 1 ≤ 2*R+2 := by omega
  have h₂ : SmallValid.bits i + 1 ≤ 2*R+2 := by omega
  have h₃ : SmallCost.poly (SmallDigits.precision i r) ≤ i * SmallCost.poly (11*R+17) :=
    (poly_monotone SmallCost.polynomial hp).trans (Nat.le_mul_of_pos_left _ (by omega))
  have h₄ := (front_space hi).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₁))
  have h₅ : allot i r ≤ 4000000000001 * (i*(2*R+2) + i * SmallCost.poly (11*R+17)) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ h₂) h₃)
  change baseExtra (i,i,q) ≤ i * rootSpaceFee R
  rw [raw_layout hi]
  refine le_trans (b:=i * (100*(2*R+2)) +
    4000000000001 * (i*(2*R+2) + i * SmallCost.poly (11*R+17))) ?_ ?_
  · unfold r at h₅
    omega
  · exact le_of_eq (by unfold rootSpaceFee; ring)

attribute [local irreducible] psRoot psRootExtra rootSpaceFee EffectiveLibraryBits.Fast growthRate
theorem root_narrow : ∃ P, Narrow psRoot P := by
  obtain ⟨P,hP⟩ := rootSpaceFee_poly
  refine ⟨P,psRootExtra_fast,psRoot_uniform,fun _ _ hi hq => root_valid hi hq,?_⟩
  intro i q hi hq
  exact (root_tape hi hq le_rfl).trans_eq (congrArg (i * ·) (hP _).symm)

theorem start_and_replace {p : ℝ} (hp : Rank.omega < 2+p) :
    ∃ (F : Shears (2+p)) (D : MainCount.Driver) (Q : Polynomial ℕ),
      F.Compact D ∧ Tariff F D 1 10 growthRate Q ∧
      (∃ P, Narrow psRoot P) ∧
      ∀ {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (SchurSlice.W x.1+B x)}
        {P : Polynomial ℕ}, Narrow U P →
        ∀ {m w : ℕ} {X : ℝ}, 2 ≤ m → 1 ≤ w → 1 < X → Family.Stage F D U Q m w X := by
  obtain ⟨F,D,Q,hF,hQ,_⟩ := Family.at_node hp
  refine ⟨F,D,Q,hF,hQ,root_narrow,?_⟩
  intro B U P h m w X hm hw hx
  exact h.step F D hF hQ hm hw hx

end FourierSchur.MainInstall.Recursive

end
end

-- Main Tensor Live Output
section

/-! Reuse an actual public machine in the next tensor stage. The new
binary-computable linear workspace depends on a polynomial of just the
binary instance length. The same gate list witnesses cost and accuracy. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor.Live
open Model QueryPhysical
open TransformReduction (Machine)
open InteractionLayerNext (Layer61)
open MainSwap.Direct (Source)
open MainInstall.Recursive (Output Narrow Rate)
open FourierSchur.Uniform (Instance)
open SchurSlice (W)

variable {T V : Machine} {lib : ℕ → Library} {K e t r : ℕ} {p v : ℝ}

theorem output (w : MainSpacePrint.Whole T K e p) (load : Load T K e) : Output p := by
  obtain ⟨P,D,J,c,hJ,hc,hD,h⟩ := translate (issue w load)
  exact ⟨budget P,D,P,J,c,hJ,hc,budget_fast P,hD,h⟩

theorem from_program (layer : Layer61 V T t K e) (hv : 0 ≤ v)
    (src : Source V lib t K v r) (w : MainSpacePrint.Whole T K e p) : Output p :=
  output w (load_of_source layer hv src)

theorem propagate (layer : Layer61 V T t K e) (hv : 0 ≤ v)
    (src : Source V lib t K v r) (w : MainSpacePrint.Whole T K e p) (hp : 0 < p) :
    ∃ (B : Instance → ℕ) (U : ∀ x, Circuit (W x.1+B x)) (P Q : Polynomial ℕ),
      Narrow U P ∧ Rate p U Q := by
  obtain ⟨B,U,P,Q,hb,hu,_,h⟩ := generated layer hv src w hp
  refine ⟨B,U,P,Q,⟨hb,hu,?_,?_⟩,?_⟩
  · intro i q hi hq y z hy hn
    exact ((h i q hi hq).2.2.2 y z hy hn).1
  · exact fun i q hi hq => (h i q hi hq).1
  · exact fun i q hi hq => (h i q hi hq).2.1

end FourierSchur.MainTensor.Live

end
end

-- Recursive Compiler Tensor Radix
section

/-! A binary algorithm for a dyadic fractional power with downward rounding. The iteration depth is a constant of the chosen exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open OriginalAlphabet EffectiveLibraryBits
open ClockLift.Request (capacity capacity_fast)
variable {a k s : ℕ} {p q x : ℝ}

def radical (k a : ℕ) : ℕ :=
  Nat.rec (motive:=fun _ => ℕ) a (fun _ b => Nat.sqrt b) k

def slope (k : ℕ) : ℝ := 1 / ((2^k : ℕ) : ℝ)

def step (k a : ℕ) := a*a / radical k a

def splitAt (k z : ℕ) := step k (capacity z)

theorem compute (k : ℕ) : Fast (splitAt k) := by
  have hr : Fast (fun z => radical k (capacity z)) := by
    induction k with
    | zero => exact capacity_fast
    | succ i h => exact TMPair.nat_sqrt.comp h
  exact PulseAddress.fdiv (GridPrinter.fmul capacity_fast capacity_fast) hr

theorem powers (k a : ℕ) :
    radical k a ^ (2^k) ≤ a ∧ a < (radical k a + 1) ^ (2^k) := by
  induction k with
  | zero => simp [radical]
  | succ k h =>
    rw [show radical (k+1) a = Nat.sqrt (radical k a) from rfl,pow_succ',pow_mul,pow_mul]
    exact ⟨(Nat.pow_le_pow_left (Nat.sqrt_le' _) _).trans h.1,
      h.2.trans_le (Nat.pow_le_pow_left (Nat.lt_succ_sqrt' _) _)⟩

theorem range_root (k : ℕ) (ha : 1≤a) : 1 ≤ radical k a ∧ radical k a ≤ a := by
  induction k with
  | zero => exact ⟨ha,le_rfl⟩
  | succ k h =>
    have t := Nat.lt_succ_sqrt' (radical k a)
    rw [show radical (k+1) a = Nat.sqrt (radical k a) from rfl]
    refine ⟨?_,(Nat.sqrt_le_self _).trans h.2⟩
    by_contra! hf
    rw [show Nat.sqrt (radical k a) = 0 by omega] at t
    norm_num at t
    omega

theorem slope_interval (k : ℕ) : 0<slope k ∧ slope k≤1 := by
  have h : 1 ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ (2:ℕ)^k by exact Nat.one_le_pow _ _ (by decide))
  unfold slope
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by simpa only [one_mul])⟩

theorem radical_bound (k : ℕ) (ha : 1≤a) :
    (radical k a:ℝ) ≤ (a:ℝ)^slope k ∧ (a:ℝ)^slope k ≤ 2*(radical k a:ℝ) := by
  let h := (2:ℕ)^k
  have hn : h ≠ 0 := by unfold h;positivity
  have he : ((a:ℝ)^slope k)^h = (a:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),show slope k*(h:ℝ) = 1 by
      unfold slope h
      exact one_div_mul_cancel (by positivity),Real.rpow_one]
  have h₁ : (radical k a:ℝ)^h ≤ (a:ℝ) := by exact_mod_cast (powers k a).1
  have h₂ : (a:ℝ) < ((radical k a:ℝ)+1)^h := by exact_mod_cast (powers k a).2
  have hr : 1 ≤ (radical k a:ℝ) := by exact_mod_cast (range_root k ha).1
  constructor
  · by_contra! hc
    exact not_lt_of_ge (h₁.trans_eq he.symm) (pow_lt_pow_left₀ hc (by positivity) hn)
  · apply le_trans _ (show (radical k a:ℝ)+1 ≤ 2*(radical k a:ℝ) by linarith)
    by_contra! hc
    exact not_lt_of_ge (he.le.trans h₂.le) (pow_lt_pow_left₀ hc (by positivity) hn)

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Step
section

/-! The segment count and maximum size include the short segment, even in the divisible case. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open OriginalAlphabet EffectiveLibraryBits
open ClockLift.Request (capacity capacity_fast)
variable {a k s : ℕ} {p q x : ℝ}

theorem rounding {r b : ℕ} (hr : 1≤r) (hb : r≤b) :
    1≤b/r ∧ b/(b/r)+1 ≤ 3*r := by
  have h : 1≤b/r := (Nat.le_div_iff_mul_le hr).mpr (by simpa)
  have he : b < (b/r+1)*r := (Nat.div_lt_iff_lt_mul hr).mp (by omega)
  have ht : b/(b/r) < 2*r := by
    apply (Nat.div_lt_iff_lt_mul h).mpr
    exact he.trans_le ((Nat.mul_le_mul_right r (by omega : b/r+1 ≤ 2*(b/r))).trans_eq (by ring))
  exact ⟨h,by omega⟩

theorem step_bound (k : ℕ) (ha : 1≤a) :
    1 ≤ step k a ∧ ((a^2 / step k a + 1 : ℕ):ℝ) ≤ 3*(a:ℝ)^slope k ∧
    (step k a:ℝ) ≤ 2*(a:ℝ)^(2-slope k) := by
  obtain ⟨hr,hr'⟩ := range_root k ha
  obtain ⟨hl,hu⟩ := radical_bound k ha
  obtain ⟨hs,hn⟩ := rounding hr (hr'.trans (Nat.le_mul_of_pos_right a ha))
  refine ⟨hs,?_,?_⟩
  · rw [sq]
    exact (show ((a*a / step k a + 1 : ℕ):ℝ) ≤ 3*(radical k a:ℝ) by exact_mod_cast hn).trans
      (mul_le_mul_of_nonneg_left hl (by norm_num))
  have had : 0<(a:ℝ) := by positivity
  have hf : (step k a:ℝ) * (radical k a:ℝ) ≤ (a:ℝ)^2 := by
    rw [sq]
    exact_mod_cast Nat.div_mul_le_self (a*a) (radical k a)
  rw [Real.rpow_sub had,Real.rpow_two,← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (step k a:ℝ)*(2*radical k a) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ 2*(a:ℝ)^2 := by linarith

theorem child_power (k : ℕ) (ha : 1≤a) (hp : 0<p)
    (hx : (2-slope k)*(p/2) ≤ x) :
    (step k a:ℝ)^(p/2) ≤ 2^(p/2)*(a:ℝ)^x := by
  have hu := (step_bound k ha).2.2
  refine (Real.rpow_le_rpow (by positivity) hu (by positivity : 0≤p/2)).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity),← Real.rpow_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha) hx) (by positivity)

theorem residue_power (k : ℕ) (ha : 1≤a) (hx : q+slope k ≤ x) :
    RecursionNode.residueCost q (step k a) a ≤ 3*((a:ℝ)^2 * (a:ℝ)^x) := by
  unfold RecursionNode.residueCost
  rw [(RecursionNode.segment_cover _ _).1]
  refine (mul_le_mul_of_nonneg_right (step_bound k ha).2.1 (by positivity)).trans ?_
  have ha' : 0 < (a:ℝ) := by positivity
  have h := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha : 1≤(a:ℝ)) hx
  rw [mul_assoc,← Real.rpow_add ha',show slope k+(2+q) = 2+(q+slope k) by ring,
    Real.rpow_add ha',Real.rpow_two]
  gcongr

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Invoice
section

/-! The length of the four Fourier calls on a short final segment is charged using its actual size. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open Digit.Unified (growthRate poolWith)
open Query.Wire (fan fanAccuracy)
open SmallUniform (pvParameter)
open SchurSlice (W)
open MainInstall MainInstall.Ticket
open MainInstall.Recursive (Rate Narrow)
open MainTensor (Shears)
open Vacua.Print (registerRule)
open RecursionNode (invoice tensorCalls charges)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {Q P : Polynomial ℕ} {k a s M d L z : ℕ} {x p q : ℝ}
variable {S : ℕ → ℕ} {F : Shears (2+q)} {D : MainCount.Driver}

theorem line (a s : ℕ) {J : ℝ} (h : 0 ≤ J) :
    invoice (fun i _ => (i:ℝ)*J) (tensorCalls s a) ≤ 4*((a:ℝ)^2*J) := by
  have he : ((a^2/s:ℕ):ℝ) * (s:ℝ) + ((a^2%s:ℕ):ℝ) = (a:ℝ)^2 := by
    exact_mod_cast Nat.div_add_mod' (a^2) s
  have cut (i : ℕ) : (if i ≤ 1 then 0 else (i:ℝ)*J) ≤ (i:ℝ)*J := by
    split
    · positivity
    · exact le_rfl
  rw [RecursionNode.invoice_tensor,Recursion.packed]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (add_le_add (mul_le_mul_of_nonneg_left (cut s) (Nat.cast_nonneg (a^2/s))) (cut _)).trans_eq ?_
  rw [← mul_assoc,← add_mul,he]

def room := registerRule (fanAccuracy 1 10) growthRate
def inflated (Q : Polynomial ℕ) := (rescale Q).comp room

theorem per_key (hp : 0<p) (h : Rate p U Q)
    (hz : Digit.active 1 10 growthRate M d L z)
    {y : pvParameter} (hy : y ∈ hops S 1 10 growthRate z) :
    ((U y).length:ℝ) ≤ (y.1:ℝ) *
      (((max 1 (S (fan z)):ℕ):ℝ)^(p/2) * ((inflated Q).eval L:ℕ)) := by
  obtain ⟨i,j,v⟩ := y
  obtain ⟨_,e,hi,hs,ha,hv⟩ := key_range hy
  change i=j at e
  subst j
  obtain ⟨hb,hu⟩ := room_bound zero_le_one le_rfl hz
  have hh : 10 ≤ v ∧ v ≤ 2^(3*room.eval L+8) := by
    change v = _ at hv
    rw [hv]
    exact precision_cap (S (fan z)) (hb.trans hu) hu
  have hc := index_digits (hb.trans hu) ha hh.2
  have hn := h i v hi hh.1
  rw [Recursion.weight_full hp,show (2+p)/2 = 1+p/2 by ring,
    Real.rpow_add (by positivity : 0<(i:ℝ)),Real.rpow_one,mul_assoc] at hn
  refine (Nat.cast_le.mpr (Nat.le_add_left ..)).trans (hn.trans ?_)
  have ht : Q.eval (Nat.clog 2 (2*i*v)) ≤ (inflated Q).eval L := by
    rw [inflated,Polynomial.eval_comp,rescale_eval]
    exact SmallCost.eval_mono _ hc
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hs) (by positivity : 0≤p/2))
    (Nat.cast_le.mpr ht) (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _)

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Children
section

/-! Both directions of all calls, including the remainder. The bound on the child family is used at the binary precision actually printed. -/
set_option autoImplicit false
set_option maxHeartbeats 192000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open Digit.Unified (growthRate poolWith)
open Query.Wire (fan fanAccuracy)
open SmallUniform (pvParameter)
open SchurSlice (W)
open MainInstall MainInstall.Ticket
open MainInstall.Recursive (Rate Narrow)
open MainTensor (Shears)
open Vacua.Print (registerRule)
open RecursionNode (invoice tensorCalls charges)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {Q P : Polynomial ℕ} {k a s M d L z : ℕ} {x p q : ℝ}
variable {S : ℕ → ℕ} {F : Shears (2+q)} {D : MainCount.Driver}

def Allow (S : ℕ → ℕ) (U : ∀ y : pvParameter, Circuit (W y.1+B y)) (q x : ℝ)
    (P : Polynomial ℕ) :=
  ∀ {M d L z : ℕ}, Digit.active 1 10 growthRate M d L z →
    RecursionNode.residueCost q (max 1 (S (fan z))) (sizeCall z) ≤
      3*((sizeCall z:ℝ)^2*(sizeCall z:ℝ)^x) ∧
    (childFee U (hops S 1 10 growthRate z):ℝ) ≤ charges x (P.eval L:ℕ) (sizeCall z)

theorem one_le (z : ℕ) : 1≤sizeCall z :=
  le_trans (by decide : 1≤2) (Device.cap (fan z))

def multiple (p : ℝ) (Q : Polynomial ℕ) :=
  Polynomial.C ⌈4*(2:ℝ)^(p/2)⌉₊ * inflated Q

attribute [local irreducible] growthRate Query.Wire.fan
theorem multiple_bound (L : ℕ) (Q : Polynomial ℕ) (hs : max 1 s = s)
    (hchild : (s:ℝ)^(p/2) ≤ 2^(p/2)*(a:ℝ)^x) :
    let J := ((max 1 s:ℕ):ℝ)^(p/2) * ((inflated Q).eval L:ℕ)
    4*((a:ℝ)^2*J) ≤ charges x ((multiple p Q).eval L:ℕ) a := by
  intro J
  unfold charges
  have ht : (s:ℝ)^(p/2) ≤ 2^(p/2)*(a:ℝ)^x := hchild
  have hj : 4*J ≤ (a:ℝ)^x * ((multiple p Q).eval L:ℕ) := by
    rw [multiple,Polynomial.eval_mul,Polynomial.eval_C,Nat.cast_mul]
    unfold J
    rw [hs]
    calc
      _ ≤ 4*((2^(p/2)*(a:ℝ)^x)*((inflated Q).eval L:ℕ)) := by gcongr
      _ = (a:ℝ)^x*((4*2^(p/2))*((inflated Q).eval L:ℕ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)) (by positivity)
  rw [mul_left_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left hj (sq_nonneg _)

theorem family_sum (xs : List pvParameter) (a s : ℕ) (J : ℝ) (hj : 0 ≤ J)
    (hh : ∀ y ∈ xs, ((U y).length:ℝ) ≤ (y.1:ℝ)*J)
    (hm : xs.map MainInstall.Ticket.pair = tensorCalls (max 1 s) a) :
    (childFee U xs:ℝ) ≤ 4*((a:ℝ)^2*J) := by
  have hi := child_sum (U:=U) (xs:=xs) (f:=fun i _ => (i:ℝ)*J) hh
  rw [hm] at hi
  exact hi.trans (line a _ hj)

theorem improve (hp : 0<p) (h : Rate p U Q)
    (hr : q+slope k ≤ x) (hc : (2-slope k)*(p/2) ≤ x) :
    Allow (splitAt k) U q x (multiple p Q) := by
  intro M d L z hz
  let a := sizeCall z
  let s := splitAt k (fan z)
  have ha := one_le z
  have hs : max 1 s = s := max_eq_right (step_bound k ha).1
  constructor
  · rw [hs]
    exact residue_power k ha hr
  let J := ((max 1 s:ℕ):ℝ)^(p/2) * ((inflated Q).eval L:ℕ)
  have hd : dense z := (Digit.inputs hz).2.2.2.2
  have hm : (hops (splitAt k) 1 10 growthRate z).map MainInstall.Ticket.pair =
      tensorCalls (max 1 s) a := by
    rw [hops,if_pos hd,key_pairs]
  have hj : 0 ≤ J := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
  have H := family_sum (U:=U) (hops (splitAt k) 1 10 growthRate z) a s J hj
    (fun _ hy => per_key (S:=splitAt k) hp h hz hy) hm
  exact H.trans (multiple_bound L Q hs (child_power k ha hp hc))

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Base
section

/-! The initial rate requires no previous length theorem. Segments of size one make all subsidiary calls empty. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open Digit.Unified (growthRate poolWith)
open Query.Wire (fan fanAccuracy)
open SmallUniform (pvParameter)
open SchurSlice (W)
open MainInstall MainInstall.Ticket
open MainInstall.Recursive (Rate Narrow)
open MainTensor (Shears)
open Vacua.Print (registerRule)
open RecursionNode (invoice tensorCalls charges)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {Q P : Polynomial ℕ} {k a s M d L z : ℕ} {x p q : ℝ}
variable {S : ℕ → ℕ} {F : Shears (2+q)} {D : MainCount.Driver}

theorem empty (a : ℕ) : tensorCalls 1 a = [] := by
  unfold tensorCalls
  apply List.flatMap_eq_nil_iff.mpr
  intro i hi
  exact if_pos (RecursionNode.segment_fit (by decide : 0<1) hi).1

theorem base_allow (U : ∀ y : pvParameter, Circuit (W y.1+B y)) (q x : ℝ) (hx : q+2 ≤ x) :
    Allow (fun _ => 1) U q x 0 := by
  intro M d L z hz
  have hd : dense z := (Digit.inputs hz).2.2.2.2
  constructor
  · let a := sizeCall z
    have ha : 1 ≤ (a:ℝ) := by exact_mod_cast one_le z
    have hp : 0 < (a:ℝ) := by linarith
    have h₀ : (a:ℝ)^2 + 1 ≤ 3*(a:ℝ)^2 := by nlinarith
    have h₁ : (a:ℝ)^(2+q) ≤ (a:ℝ)^x :=
      Real.rpow_le_rpow_of_exponent_le ha (by linarith)
    change RecursionNode.residueCost q 1 a ≤ 3*((a:ℝ)^2*(a:ℝ)^x)
    rw [RecursionNode.residueCost,(RecursionNode.segment_cover _ _).1,Nat.div_one,Nat.cast_add,
      Nat.cast_one,Nat.cast_pow,← mul_assoc]
    exact mul_le_mul h₀ h₁ (by positivity) (by positivity)
  · simp only [hops,if_pos hd,MainTensor.keys,max_self,empty,List.map_nil,childFee,List.sum_nil,
      Nat.cast_zero,charges,Polynomial.eval_zero,mul_zero]
    exact le_rfl

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Price
section

/-! Individual slot bounds for tokens recovered from the common library. The coarse finite installation price never enters these estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open Digit.Unified (growthRate poolWith)
open Query.Wire (fan fanAccuracy)
open SmallUniform (pvParameter)
open SchurSlice (W)
open MainInstall MainInstall.Ticket
open MainInstall.Recursive (Rate Narrow)
open MainTensor (Shears)
open Vacua.Print (registerRule)
open RecursionNode (invoice tensorCalls charges)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {Q P : Polynomial ℕ} {k a s M d L z : ℕ} {x p q : ℝ}
variable {S : ℕ → ℕ} {F : Shears (2+q)} {D : MainCount.Driver}

variable {E : Source} {R : Polynomial ℕ}
open Polynomial (eval_mul eval_add eval_ofNat)
def account (Q P : Polynomial ℕ) :=
  90*Q + 30*P + SparseFees.fanPrice 1 10 growthRate

theorem account_eval (Q P R : Polynomial ℕ) (L : ℕ) :
    90*Q.eval L + 30*P.eval L ≤ (90*Q+30*P+R).eval L := by
  simp only [eval_add,eval_mul,eval_ofNat]
  exact Nat.le_add_right ..

theorem sparse_le (Q P R : Polynomial ℕ) (L : ℕ) :
    R.eval L ≤ (90*Q+30*P+R).eval L := by
  rw [eval_add]
  exact Nat.le_add_left _ _

theorem account_arith (z L : ℕ) (Q P : Polynomial ℕ) (x : ℝ) :
    30*(3*((z:ℝ)^2*(z:ℝ)^x)) * (Q.eval L:ℕ) + 30*charges x (P.eval L:ℕ) z ≤
      charges x ((90*Q+30*P+SparseFees.fanPrice 1 10 growthRate : Polynomial ℕ).eval L:ℕ) z := by
  have he : 90*Q.eval L + 30*P.eval L ≤ (90*Q+30*P+SparseFees.fanPrice 1 10 growthRate : Polynomial ℕ).eval L :=
    account_eval Q P (SparseFees.fanPrice 1 10 growthRate) L
  unfold charges
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr he) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (sq_nonneg _))
  push_cast
  exact le_of_eq (by ring)

theorem growth_bound : (HaarFinalParam.power PaddedPhysical.countPower:ℝ) ≤ growthRate := le_rfl
attribute [local irreducible] growthRate ordinary wordLength charges
theorem dense_price (ht : Tariff F D 1 10 growthRate Q)
    (hi : Ticket.Installed E F D U S R) (h : Allow S U q x P)
    (hz : Digit.active 1 10 growthRate M d L z) :
    (wordLength (e:=E) 1 10 growthRate z:ℝ) ≤ charges x ((90*Q+30*P+SparseFees.fanPrice 1 10 growthRate : Polynomial ℕ).eval L:ℕ) (sizeCall z) := by
  obtain ⟨hr,hc⟩ := h hz
  have hf := ht S hz
  have hp := price_one (r:=10) hi zero_le_one (a:=growthRate) growth_bound (Or.inr hz)
  have hw := (Nat.cast_le (α:=ℝ)).mpr hp
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hw
  have h₀ := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ)≤30))
    (Nat.cast_nonneg (α:=ℝ) (Q.eval L)))
  refine hw.trans ((add_le_add (hf.trans h₀) (mul_le_mul_of_nonneg_left hc (by norm_num))).trans ?_)
  exact account_arith (sizeCall z) L Q P x

theorem price_bank (hx : 0<x) (ht : Tariff F D 1 10 growthRate Q)
    (hi : Ticket.Installed E F D U S R) (h : Allow S U q x P) (L : ℕ) :
    RecursionNode.Weighted (MainPhysical.joinBank (stock (engine:=E)) L)
      (charges x ((90*Q+30*P+SparseFees.fanPrice 1 10 growthRate : Polynomial ℕ).eval L:ℕ)) := by
  rintro n b C ⟨M,d,_,_,_,_,hf⟩
  obtain ⟨z,rfl,hz⟩ := Ticket.recover (e:=E) hf
  rw [Ticket.length (Extended.seed hz)]
  rcases Ticket.entry (Extended.seed hz) with hs|hd
  · have hv := price_one (r:=10) hi zero_le_one (a:=growthRate) growth_bound (Or.inl hs)
    have hn : ¬dense z := not_le.mpr (SparseFees.inputs hs).2.2.2.2
    simp only [ordinary,hops,if_neg hn,childFee,List.map_nil,List.sum_nil,mul_zero,add_zero] at hv
    refine (Nat.cast_le.mpr hv).trans ?_
    rw [Nat.cast_mul,Nat.cast_pow,charges]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hu : (SparseFees.fanPrice 1 10 growthRate).eval L ≤ (90*Q+30*P+SparseFees.fanPrice 1 10 growthRate : Polynomial ℕ).eval L :=
      sparse_le Q P _ _
    exact (Nat.cast_le.mpr hu).trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (Real.one_le_rpow (by exact_mod_cast one_le z) hx.le))
  · exact dense_price ht hi h hd

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Live
section

/-! A linear bound on the number of wire indices used by the released gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical SmallUniform
open FourierSchur.Uniform (Instance params)
open TransformReduction (Machine)
open InteractionLayerNext (Printed)
open MainPhysical (joinBank)
open RowCircuitGenerator (valid eps clock natural)
open Tree (degree multiplier)
open RecursionNode (charges Weighted)
open Substitution (budget adjusted selected release paid_selected costPower release_cost release_action)
open MainTensor.Live (Active canonical canonical_valid canonical_wires)
open ElementarySize (IsPolynomial const index)
variable {x : Instance} {K U P g e t r C c : ℕ} {V T : Machine}
variable {table : ℕ → ℕ → ℕ → Library} {z : ℝ}

def volumeRule (U P g i : ℕ) := 5+4*P*(2000*(i+2+U))^g

theorem volumeRule_poly (U P g : ℕ) : IsPolynomial (volumeRule U P g) :=
  (const 5).add ((const (4*P)).mul (((const 2000).mul ((index.add (const 2)).add (const U))).pow g))

theorem released (hx : valid x)
    (hf : Cost T (Substitution.selected T U x).2 (2*(P*clock U x^g)*x.1)) :
    ∃ b, Active (release (Substitution.selected T U) x) b ∧
      b+1 ≤ x.1*volumeRule U P g (Nat.clog 2 (2*x.1*x.2.2)) := by
  have h := (Cost.gates T (RowCircuitGenerator.padding (Substitution.pad_fit (Substitution.selected T U) x)
    (natural x))).append (hf.layout (widenLayout (Substitution.source_fit (Substitution.selected T U) x)))
  have hc : natural x = x.1 := if_pos hx
  have hn := (RowCircuitGenerator.valid_iff x).mp hx
  have he : 2000*(Nat.clog 2 (2*x.1*x.2.2)+2+U) = clock U x := by
    simp [clock, RowCircuitGenerator.ticks, RecursionNodePrint.bits, natural, RowCircuitGenerator.reciprocal,hx]
  refine ⟨_,h.active,?_⟩
  unfold volumeRule
  rw [he,RowCircuitGenerator.padding_size,hc]
  apply le_trans (Nat.add_le_add_left (by omega : 1≤x.1) _)
  exact le_of_eq (by ring)

theorem selected_width (hi : ∀ {L m : ℕ}, 100≤L → K≤L^2 → 1≤m → (m:ℝ)≤Real.exp L → Substitution.Selective.InstalledAt V table t L m)
    (hr : MainPhysical.Digital.row_program V T t K e) (hc : Splice.cheap C c) (h : 10≤c)
    (hx : valid x) :
    let P := 5185*multiplier C
    let U := budget K P
    ∃ b, Active (release (Substitution.selected T U) x) b ∧
      b+1 ≤ x.1*volumeRule U P (degree e c+2) (Nat.clog 2 (2*x.1*x.2.2)) := by
  intro P U
  obtain ⟨hl,hm,he,_⟩ := adjusted (show U=budget K P from rfl) hx
  obtain ⟨hn,hw,_⟩ := (RowCircuitGenerator.valid_iff x).mp hx
  have hd : 1≤RowCircuitGenerator.width x := by
    unfold RowCircuitGenerator.width
    rw [if_pos hx]
    exact le_min hw (by omega)
  have hb : RowCircuitGenerator.width x ≤ x.1 := by
    unfold RowCircuitGenerator.width
    rw [if_pos hx]
    exact min_le_right ..
  apply released hx
  unfold Substitution.selected
  rw [show natural x=x.1 from if_pos hx]
  exact tree_cost hi hr hc h zero_lt_one hl hm hd hb he

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Repack
section

/-! Compact the very same printed list after bounding its support. This makes the family reusable at a later tensor stage. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical SmallUniform
open FourierSchur.Uniform (Instance params)
open TransformReduction (Machine)
open InteractionLayerNext (Printed)
open MainPhysical (joinBank)
open RowCircuitGenerator (valid eps clock natural)
open Tree (degree multiplier)
open RecursionNode (charges Weighted)
open Substitution (budget adjusted selected release paid_selected costPower release_cost release_action)
open MainTensor.Live (Active canonical canonical_valid canonical_wires)
open ElementarySize (IsPolynomial const index)
variable {x : Instance} {K U P g e t r C c : ℕ} {V T : Machine}
variable {table : ℕ → ℕ → ℕ → Library} {z : ℝ}

open MainInstall.Recursive (Output Narrow Rate)

theorem compact (hi : ∀ {L m : ℕ}, 100≤L → K≤L^2 → 1≤m → (m:ℝ)≤Real.exp L → Substitution.Selective.InstalledAt V table t L m)
    (hr : MainPhysical.Digital.row_program V T t K e) (hc : Splice.cheap C c) (h : 10≤c)
    (hz : 0≤z)
    (hb : ∀ L : ℕ, 100≤L → K≤L^2 → Weighted (joinBank table (L^2)) (charges z ((L:ℝ)^r))) :
    MainTensor.Live.Issued z := by
  let P := 5185*multiplier C
  let U := budget K P
  let g := degree e c+2
  let j := costPower e g r z
  obtain ⟨Q,hQ⟩ := volumeRule_poly U P g
  have f := RowCircuitGenerator.factor_pos U
  have step : Substitution.Device T table K e P g := Substitution.Selective.install le_rfl hi hr hc h
  have hu := Substitution.Listing.output hr.1 (Substitution.Listing.affordable hz step hb)
  refine ⟨Q,Substitution.span (Substitution.selected T U),release (Substitution.selected T U),
    2+RowCircuitGenerator.factor U^j,j,by positivity,?_,hu,?_,?_,?_⟩
  · have hj : 0<j := by unfold j costPower; omega
    exact_mod_cast hj
  · intro x
    exact (canonical_wires x).trans (Nat.le_add_right _ _)
  · intro x
    unfold MainTensor.Live.budget
    dsimp only
    rw [hQ]
    exact selected_width hi hr hc h (canonical_valid x)
  intro i q h₁ h₂ x
  have hx : valid x := (RowCircuitGenerator.valid_iff _).mpr ⟨h₁,by dsimp [x];omega,h₂⟩
  obtain ⟨hs,hg⟩ := paid_selected hz step hb hx
  refine ⟨release_cost hz hx j U hg,?_⟩
  intro _ y v hv hn
  have hclean := release_action hx hs y v hv hn
  rw [← ReachPad_add] at hclean
  exact hclean

theorem reuse (hi : ∀ {L m : ℕ}, 100≤L → K≤L^2 → 1≤m → (m:ℝ)≤Real.exp L → Substitution.Selective.InstalledAt V table t L m)
    (hr : MainPhysical.Digital.row_program V T t K e) (hc : Splice.cheap C c) (h : 10≤c)
    (hz : 0<z)
    (hb : ∀ L : ℕ, 100≤L → K≤L^2 → Weighted (joinBank table (L^2)) (charges z ((L:ℝ)^r))) :
    ∃ (B : Instance → ℕ) (U : ∀ x, Circuit (SchurSlice.W x.1+B x)) (P Q : Polynomial ℕ),
      Narrow U P ∧ Rate z U Q := by
  obtain ⟨P,D,J,b,hJ,hb',hD,hv⟩ := MainTensor.Live.translate (compact hi hr hc h hz.le hb)
  have f : Output z :=
    ⟨MainTensor.Live.budget P,D,P,J,b,hJ,hb',MainTensor.Live.budget_fast P,hD,hv⟩
  exact f.finish hz

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Replace
section

/-! One substitution yields both the four generated families and a reusable compact family. The auxiliary exponent is arbitrary and positive. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open Digit.Unified (growthRate poolWith)
open Query.Wire (fan fanAccuracy)
open SmallUniform (pvParameter)
open SchurSlice (W)
open MainInstall MainInstall.Ticket
open MainInstall.Recursive (Rate Narrow)
open MainTensor (Shears)
open Vacua.Print (registerRule)
open RecursionNode (invoice tensorCalls charges)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {Q P : Polynomial ℕ} {k a s M d L z : ℕ} {x p q : ℝ}
variable {S : ℕ → ℕ} {F : Shears (2+q)} {D : MainCount.Driver}

def Outcome (x : ℝ) :=
  (∃ (B : pvParameter → ℕ) (U : ∀ y, Circuit (W y.1+B y)) (P Q : Polynomial ℕ),
    Narrow U P ∧ Rate x U Q) ∧ FourierSchur.Uniform.statement Main.data (2+x)

theorem amortize {E : Source} (G : Polynomial ℕ)
    (hp : ∀ L : ℕ, RecursionNode.Weighted (MainPhysical.joinBank (stock (engine:=E)) L)
        (charges x (G.eval L:ℕ))) :
    ∃ l r : ℕ, ∀ L : ℕ, 100≤L → l≤L^2 →
      RecursionNode.Weighted (MainPhysical.joinBank (stock (engine:=E)) (L^2))
        (charges x ((L:ℝ)^r)) := by
  obtain ⟨l,t,_,f⟩ := polynomial_rates G G
  refine ⟨l,2*t,?_⟩
  intro L _ hL n b C hc
  refine (hp _ n b C hc).trans ?_
  have hb : (G.eval (L^2):ℕ) ≤ (L:ℝ)^(2*t) := by
    rw [pow_mul]
    exact_mod_cast (f _ hL).2.1
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (sq_nonneg _)

theorem use_bank {E : Source} {R : Polynomial ℕ}
    (hx : 0<x) (ht : Tariff F D 1 10 growthRate Q)
    (hi : Ticket.Installed E F D U S R) (h : Allow S U q x P) :
    ∃ l r : ℕ, ∀ L : ℕ, 100≤L → l≤L^2 →
      RecursionNode.Weighted (MainPhysical.joinBank (stock (engine:=E)) (L^2))
        (charges x ((L:ℝ)^r)) := by
  exact amortize (E:=E) (90*Q+30*P+SparseFees.fanPrice 1 10 growthRate)
    (fun L => price_bank hx ht hi h L)

theorem replace {R : Polynomial ℕ} (hx : 0<x) (hn : Narrow U R) (hs : Fast S)
    (hf : F.Compact D) (ht : Tariff F D 1 10 growthRate Q) (h : Allow S U q x P) :
    Outcome x := by
  obtain ⟨E,H,V,G,hi,_,_,hp,_⟩ := hn.replace F D hf hs zero_le_one 10 (a:=growthRate) le_rfl
  obtain ⟨l,r,b⟩ := use_bank hx ht hi h
  obtain ⟨T,t,K,e,hK,hr,hu⟩ := provisioned l hp
  have hb : ∀ L : ℕ, 100≤L → K≤L^2 →
      RecursionNode.Weighted (MainPhysical.joinBank (stock (engine:=E)) (L^2))
        (charges x ((L:ℝ)^r)) := fun L hl hk => b L hl (hK.trans hk)
  obtain ⟨C,c,_,hc,hf'⟩ := Splice.small_fee
  refine ⟨reuse hu hr hf' hc hx hb,?_⟩
  have hdev : Substitution.Device T (stock (engine:=E)) K e (5185*Tree.multiplier C) (Tree.degree e c+2) := Substitution.Selective.install le_rfl hu hr hf' hc
  obtain ⟨A,a,hA,ha,hg⟩ := Substitution.Listing.uniform_width hx.le hr.1 hdev hb
  apply MainSwap.all_generated (by linarith : 2 ≤ 2+x) hA ha
  rw [show 2+x-2=x by ring]
  exact hg

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Induction
section

/-! Finitely many substitutions suffice. Each step reduces the exponent by a constant chosen from the original gap, independently of the input and its requested accuracy. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Model QueryPhysical EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseSlot.Variable.Physical PulseSlot.Variable.Physical.Digit
open Digit.Unified (growthRate poolWith)
open Query.Wire (fan fanAccuracy)
open SmallUniform (pvParameter)
open SchurSlice (W)
open MainInstall MainInstall.Ticket
open MainInstall.Recursive (Rate Narrow)
open MainTensor (Shears)
open Vacua.Print (registerRule)
open RecursionNode (invoice tensorCalls charges)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {Q P : Polynomial ℕ} {k a s M d L z : ℕ} {x p q : ℝ}
variable {S : ℕ → ℕ} {F : Shears (2+q)} {D : MainCount.Driver}

theorem dyadic_gap (h : q<x) : ∃ k : ℕ, q+slope k ≤ x := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/(x-q)) (by norm_num : (1:ℝ)<2)
  have hv := (div_lt_iff₀ (by linarith : 0<x-q)).mp hk
  refine ⟨k,?_⟩
  unfold slope
  push_cast
  have hf : 1/(2:ℝ)^k ≤ x-q := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  linarith

theorem ascend (h : Rank.omega < 2+q) (hx : 0<x) (hs : q+slope k ≤ x) :
    Outcome x := by
  obtain ⟨F,D,Q,hF,hQ,⟨P,hn⟩,_⟩ := MainInstall.Recursive.start_and_replace h
  have hk := (slope_interval k).1
  let b := slope k*x/2
  have hb : 0 < b := by unfold b;positivity
  have aux (n : ℕ) : ∀ y : ℝ, x ≤ y → q+2 ≤ y+n*b → Outcome y := by
    induction n with
    | zero =>
      intro y hy hu
      have ht : q+2 ≤ y := by simpa using hu
      exact replace (hx.trans_le hy) hn (fast_const 1) hF hQ (base_allow _ _ _ ht)
    | succ n ih =>
      intro y hy hu
      have h₁ : 0<y+b := add_pos (hx.trans_le hy) hb
      have h₂ : q+2 ≤ (y+b)+n*b := by push_cast at hu; linarith
      obtain ⟨⟨B,U,P',Q',hr,hg⟩,_⟩ := ih (y+b) (by linarith) h₂
      have dc : (2-slope k)*((y+b)/2) ≤ y := by
        have hu := mul_le_mul_of_nonneg_left (show x≤y+b by linarith) hk.le
        have he : 2*b = slope k*x := by unfold b;ring
        linarith
      exact replace (hx.trans_le hy) hr (compute k) hF hQ
        (improve h₁ hg (hs.trans hy) dc)
  obtain ⟨n,h₀⟩ := exists_nat_gt ((q+2-x)/b)
  exact aux n x le_rfl (by linarith [(div_lt_iff₀ hb).mp h₀])

end FourierSchur.RecursiveCompiler.TensorLive

end
end

-- Recursive Compiler Tensor Theorem
section

/-! The four families with a single pair of constants for each real exponent above omega. -/
set_option autoImplicit false
set_option maxHeartbeats 390000
noncomputable section
namespace FourierSchur.Main
open RecursiveCompiler.TensorLive (dyadic_gap ascend)

theorem theorem_1_1 : Theorem_1_1 := by
  intro τ hτ
  let q := (Rank.omega + τ)/2 - 2
  have h : Rank.omega < 2+q := by unfold q; linarith
  have ht : q < τ-2 := by unfold q; linarith
  have hx : 0 < τ-2 := by linarith [Rank.two_le_omega]
  obtain ⟨k,hk⟩ := dyadic_gap ht
  simpa only [show 2+(τ-2) = τ by ring] using (ascend h hx hk).2

end FourierSchur.Main

end
end

-- Recursive Compiler Tensor Consequences
section

/-! Section 1.1 including arbitrary real accuracies and the occupied-level array. -/
set_option autoImplicit false
noncomputable section
open FourierSchur.GateBounds FourierSchur.Tableaux FourierSchur.Recursion
namespace FourierSchur.Main

theorem paper_instances {τ : ℝ} (hτ : Rank.omega < τ) :
    GateTheorem data τ :=
  instances theorem_1_1 hτ

theorem paper_numerical_bounds
    {η : ℝ} (hη : 0 < η) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n d w : ℕ, ∀ ε : ℝ,
      2 ≤ n → 2 ≤ d → 1 ≤ w → 0 < ε → ε ≤ 1/10 →
        (full data n).both ((n:ℝ)^(9/8 + η) * (C * Real.log (2*n/ε)^c)) ε ∧
        (narrow data n w).both (weight (1/4+η) n w * (C * Real.log (2*n/ε)^c)) ε ∧
        (short data n w).both (weight (1/4+η) n w * (C * Real.log (2*n/ε)^c)) ε ∧
        (schur data n d).both (((n:ℝ)*bits d + weight (1/4+η) n d) *
          (C * Real.log (2*n/ε)^c)) ε :=
  numerical_bounds theorem_1_1 NineQuarters.nine_quarters hη

theorem paper_fixed_dimension (d : ℕ) (hd : 2 ≤ d) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, ∀ ε : ℝ,
      2 ≤ n → 0 < ε → ε ≤ 1/10 →
        (schur data n d).both ((n:ℝ) * (C * Real.log (2*n/ε)^c)) ε :=
  fixed_dimension theorem_1_1 d hd

end FourierSchur.Main

namespace FourierSchur.MainNumerical
variable {η τ : ℝ}

theorem generated_width : Width :=
  width_iff.mp Main.theorem_1_1

theorem paper_generated (hη : 0<η) : Families η :=
  numerical_generated generated_width hη

theorem paper_numerical_bounds (hη : 0<η) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧
      Printed (fun n _ => full Main.data n) (fun n v => 2≤n ∧ v=0)
        (fun n _ => (n:ℝ)^(9/8+η)) C c ∧
      Printed (narrow Main.data) (fun n v => 2≤n ∧ 1≤v) (weight (1/4+η)) C c ∧
      Printed (short Main.data) (fun n v => 2≤n ∧ 1≤v) (weight (1/4+η)) C c ∧
      Printed (schur Main.data) (fun n d => 2≤n ∧ 2≤d)
        (fun n d => (n:ℝ)*GateBounds.bits d + weight (1/4+η) n d) C c ∧
      ArrayPrinted (fun n d => (n:ℝ)*GateBounds.bits d+weight (1/4+η) n d) C c :=
  numerical_bounds generated_width hη

theorem paper_occupied_bounds (hτ : Rank.omega < τ) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧
      ArrayPrinted (fun n d => (n:ℝ)*GateBounds.bits d+weight (τ-2) n d) C c :=
  occupied_bounds generated_width hτ

end FourierSchur.MainNumerical

end
end
