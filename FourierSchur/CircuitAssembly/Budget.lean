import FourierSchur.Workspace.Ledger
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.Workspace.Core
import FourierSchur.CircuitPrimitives.SmallUniformPathUpdate
import FourierSchur.Gaussian.Sign
import FourierSchur.RowOperations.RowCircuitGeneratorInput
import FourierSchur.ExteriorPowers.WireOperations
import FourierSchur.Workspace.PrintDraw
import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.AlphabetCircuits.GridSurround
import FourierSchur.RowOperations.RowHalvingPaidAssembly
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Dedup
import FourierSchur.CollectiveSwaps.Outer
import FourierSchur.CircuitAssembly.StablePrint

-- Main Install Budget
section

/-! Scale a transcript to the coefficient in the recurrence, and bound
the reciprocal accuracy parameter on its actual recursive keys. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.MainInstall.Ticket
open Recursion QueryPhysical
variable {m w z a u R g H : ℕ} {l : List ℕ}

def factor (H T Y : ℕ) := 30*H+H+H*T+Y

theorem factor_poly (H T Y : Polynomial ℕ) (L : ℕ) :
    factor (H.eval L) (T.eval L) (Y.eval L) = (30*H+H+H*T+Y).eval L := by
  simp only [factor,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat]

theorem reserve_mass (T Y : ℕ)
    (hg : g ≤ m*H) (hs : squares l ≤ m*H)
    (hr : ∀ b ∈ l, (b:ℝ) ≤ radius m w * (H:ℝ)) :
    let J := (factor H T Y : ℝ)
    30*(squares l:ℝ) ≤ (m:ℝ)*J ∧
    (∀ b ∈ l, (b:ℝ) ≤ radius m w * J) ∧
    (Y:ℝ) ≤ J ∧
    (g:ℝ) + ((squares l*T:ℕ):ℝ) ≤ (m:ℝ)*J := by
  intro J
  have h₁ : 30*H ≤ factor H T Y := by unfold factor; omega
  have h₂ : H ≤ factor H T Y := by unfold factor; omega
  have h₃ : Y ≤ factor H T Y := Nat.le_add_left ..
  have h₄ : H+H*T ≤ factor H T Y := by unfold factor; omega
  refine ⟨?_,?_,Nat.cast_le.mpr h₃,?_⟩
  · have he := (Nat.mul_le_mul_left 30 hs).trans_eq (show 30*(m*H)=m*(30*H) by ring)
    unfold J
    exact_mod_cast he.trans (Nat.mul_le_mul_left _ h₁)
  · intro b hb
    exact (hr b hb).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₂) (radius_nonneg _ _))
  · have he := Nat.add_le_add hg (Nat.mul_le_mul_right T hs)
    rw [Nat.mul_assoc,← Nat.mul_add] at he
    unfold J
    exact_mod_cast he.trans (Nat.mul_le_mul_left _ h₄)

theorem precision_cap (s : ℕ) (ha : Nat.clog 2 a ≤ R) (hu : u ≤ R) :
    10 ≤ 3*MainTensor.target a s u ∧ 3*MainTensor.target a s u ≤ 2^(3*R+8) := by
  have h : MainTensor.target a s u + 1 ≤ 2^(3*R+6) :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (MainTensor.target_digits s ha hu)
  have hi := MainTensor.target_large a s u
  rw [show 3*R+8 = (3*R+6)+2 by omega,pow_add]
  omega

theorem full_weight {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hi : 2 ≤ z) (hs : z ≤ a^2) :
    weight p z z ≤ (a:ℝ)^3 := by
  rw [weight_full hp]
  have hi' : (1:ℝ) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
  have hb : (z:ℝ) ≤ (a:ℝ)^2 := by exact_mod_cast hs
  refine (Real.rpow_le_rpow_of_exponent_le hi' (show (2+p)/2 ≤ 3/2 by linarith)).trans ?_
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hb (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq ?_
  rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _),
    show ((2:ℕ):ℝ)*(3/2) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]

end FourierSchur.MainInstall.Ticket

end
end

-- Main Install Window
section

/-! Every generated child consumes a precision with a logarithm linear
in the parent's address size. This gives the two natural-number bounds
for printing and pricing a recursive substitution. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.MainInstall.Ticket
open Recursion MainTensor
variable {a i q R v s : ℕ} {p : ℝ}

def rescale (P : Polynomial ℕ) := P.comp (5*Polynomial.X+9)

theorem rescale_eval (P : Polynomial ℕ) (R : ℕ) :
    (rescale P).eval R = P.eval (5*R+9) := by
  simp only [rescale,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_ofNat,Polynomial.eval_X]

theorem index_digits (hm : Nat.clog 2 a ≤ R) (hi : i ≤ a^2) (hq : q ≤ 2^(3*R+8)) :
    Nat.clog 2 (2*i*q) ≤ 5*R+9 := by
  have ha := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hm
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  have hb : i ≤ 2^(R*2) := by
    rw [pow_mul]
    exact hi.trans (Nat.pow_le_pow_left ha _)
  rw [show 5*R+9 = 1+R*2+(3*R+8) by omega,pow_add,pow_add,pow_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb) hq

theorem window {c : ℕ} {P : Polynomial ℕ} (hm : Nat.clog 2 a ≤ R) (hv : v ≤ R)
    (hi : (i,i) ∈ RecursionNode.tensorCalls (max 1 s) a)
    (h : c ≤ i * P.eval (Nat.clog 2 (2*i*(3*target a s v)))) :
    c ≤ a^2 * (rescale P).eval R := by
  rw [rescale_eval]
  have ht := (child_range hi).2.2
  have hq := (precision_cap s hm hv).2
  exact h.trans (Nat.mul_le_mul ht (SmallCost.eval_mono _ (index_digits hm ht hq)))

theorem window_cost {c : ℕ} {P : Polynomial ℕ} (hp : 0 < p) (hp' : p ≤ 1)
    (hm : Nat.clog 2 a ≤ R) (hv : v ≤ R)
    (hi : (i,i) ∈ RecursionNode.tensorCalls (max 1 s) a)
    (h : (c:ℝ) ≤ weight p i i * ((P.eval (Nat.clog 2 (2*i*(3*target a s v))):ℕ):ℝ)) :
    c ≤ a^3 * (rescale P).eval R := by
  rw [rescale_eval]
  obtain ⟨h₁,_,ht⟩ := child_range hi
  have hq := (precision_cap s hm hv).2
  have hw := full_weight hp hp' h₁ ht
  have hr := SmallCost.eval_mono P (index_digits hm ht hq)
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_pow]
  exact h.trans (mul_le_mul hw (Nat.cast_le.mpr hr) (Nat.cast_nonneg _) (by positivity))

end FourierSchur.MainInstall.Ticket

end
end

-- Main Tensor Segment Size
section

/-! The exponent used in the segment size is rounded once, independently
of the binary input. This avoids having to evaluate real powers on a TM.
The rounded parameter retains the contractive tariff on the actual keys. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainTensor
open Model SmallUniform EffectiveLibraryBits A2TM
open Recursion (radius segmentSize weight overhead)
variable {p : ℝ} {b m w : ℕ}

def compression (p : ℝ) (b : ℕ) := b ^ ⌈10/p⌉₊

theorem compression_fast {M H B : ℕ → ℕ} (p : ℝ)
    (hm : Fast M) (hw : Fast H) (hb : Fast B) :
    Fast (fun i => binarySegment (M i) (H i) (compression p (B i))) :=
  binary_segment_fast hm hw (npow hb _)

theorem compression_valid (hp : 0 < p) (hb : 2 ≤ b) :
    1 < (compression p b:ℝ) ∧
      16*(b:ℝ) ≤ (compression p b:ℝ)^(p/2) := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨h₁,h₂⟩ := Recursion.divisor_bounds hp hb'
  have h : Recursion.divisor p b ≤ (compression p b:ℝ) := by
    rw [Recursion.divisor, compression, Nat.cast_pow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
  exact ⟨h₁.trans_le h,h₂.trans (Real.rpow_le_rpow (by linarith) h (by positivity))⟩

def ratePower (p : ℝ) := 4 + ⌈p⌉₊ + ⌈10/p⌉₊

theorem rounded_overhead (hp : 0 < p) (hb : 2 ≤ b) :
    overhead p b (compression p b) ≤ 4*(b:ℝ)^ratePower p := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hx := (compression_valid hp hb).1
  have h₁ : 1 ≤ (b:ℝ)^2 * compression p b :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb') hx.le
  have h₂ : (b:ℝ) ≤ (b:ℝ)^ratePower p := by
    exact le_self_pow₀ hb' (by unfold ratePower; omega)
  have h₃ : (b:ℝ)^2 * compression p b * ((b:ℝ)*(b:ℝ)^p)*b ≤ (b:ℝ)^ratePower p := by
    have he : (b:ℝ)^p ≤ (b:ℝ)^⌈p⌉₊ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hb' (Nat.le_ceil p)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (b:ℝ)))
      (by positivity : 0 ≤ (b:ℝ)^2 * compression p b))
      (by positivity : 0 ≤ (b:ℝ))).trans_eq ?_
    rw [compression,Nat.cast_pow,ratePower,pow_add,pow_add]
    ring
  have h₄ := mul_le_mul_of_nonneg_right h₁
    (by positivity : 0 ≤ ((b:ℝ)*(b:ℝ)^p)*b)
  unfold overhead
  linarith only [h₂,h₃,h₄]

def allowance (p : ℝ) (b m w : ℕ) := weight p m w * (16*(b:ℝ)^ratePower p)

end FourierSchur.MainTensor

end
end

-- Main Tensor Allowance
section

/-! Local and recursive spending on the actual list of binary keys. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.MainTensor
open Recursion (Node weight radius segmentSize)
variable {p : ℝ} {b m w : ℕ}

theorem fixed_step (Y : Node m w b) (hp : 0 < p) (hm : 2 ≤ m)
    (hw : 1 ≤ w) (hb : 2 ≤ b) :
    Y.work p (compression p b) + Y.children (compression p b) (allowance p b) ≤
      allowance p b m w := by
  have hb₁ : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hpos : 0 ≤ weight p m w :=
    le_trans (Nat.cast_nonneg m) (Recursion.weight_lower hp (by omega : 1 ≤ m) hw)
  obtain ⟨hx,hd⟩ := compression_valid hp hb
  have ho := (Recursion.work_bound Y hp hx hb₁ hm hw).trans
    (mul_le_mul_of_nonneg_left (rounded_overhead hp hb) hpos)
  have hs : Y.children (compression p b) (allowance p b) =
      Y.children (compression p b) (weight p) * (16*(b:ℝ)^ratePower p) :=
    Recursion.children_scale Y _ _ _
  rw [hs,allowance]
  have hg := mul_le_mul_of_nonneg_right (Recursion.contraction Y hp hx hd)
    (by positivity : 0 ≤ 16*(b:ℝ)^ratePower p)
  linarith only [ho,hg]

theorem keyed_step (Y : Node m w b) (hp : 0 < p) (hm : 2 ≤ m)
    (hw : 1 ≤ w) (hb : 2 ≤ b) {calls tensors : List (ℕ × ℕ)}
    (hc : List.ofFn Y.d = calls.map Prod.fst) (ht : List.ofFn Y.a = tensors.map Prod.fst) :
    let s := binarySegment m w (compression p b)
    Y.work p (compression p b) +
      ((dispatch w s calls tensors).map (fun z => allowance p b z.1 z.2.1)).sum ≤
        allowance p b m w := by
  have he := RecursionNode.child_equation Y (compression p b) (allowance p b) hc ht
  rw [← dispatch_shape _ _ (Recursion.size_pos _ _) calls tensors,
    RecursionNode.invoice,List.map_map] at he
  rw [binary_segment_eq]
  exact (congrArg (Y.work p (compression p b) + ·) he).trans_le (fixed_step Y hp hm hw hb)

end FourierSchur.MainTensor

end
end

-- Main Install Purse
section

/-! Choose one polynomial coefficient before choosing the split. Use the
same rounded divisor for charging the level and printing its child keys. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.MainInstall.Ticket
open MainTensor (allowance binarySegment binary_segment_eq compression compression_valid fixed_step)
open QueryPhysical Recursion
variable {m w b K g H : ℕ} {l : List ℕ} {p : ℝ}

def purse (G T Q : Polynomial ℕ) : Polynomial ℕ :=
  let H := 2*G
  2 + (30*H+H+H*T+Q)

theorem purse_eval (G T Q : Polynomial ℕ) (L : ℕ) :
    (purse G T Q).eval L = 2 + factor (2*G.eval L) (T.eval L) (Q.eval L) := by
  simp only [purse,factor,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat]

theorem purse_mass (T Y : ℕ) (hh : factor H T Y ≤ b)
    (hg : g ≤ m*H) (hs : squares l ≤ m*H)
    (hr : ∀ a ∈ l, (a:ℝ) ≤ radius m w * (H:ℝ)) :
    30*(squares l:ℝ) ≤ (m:ℝ)*b ∧
    (∀ a ∈ l, (a:ℝ) ≤ radius m w * (b:ℝ)) ∧
    (Y:ℝ) ≤ b ∧
    (g:ℝ) + ((squares l*T:ℕ):ℝ) ≤ (m:ℝ)*b := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := reserve_mass T Y hg hs hr
  have ht := (Nat.cast_le (α:=ℝ)).mpr hh
  have he := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) m)
  exact ⟨h₁.trans he,fun a ha =>
    (h₂ a ha).trans (mul_le_mul_of_nonneg_left ht (radius_nonneg _ _)),h₃.trans ht,h₄.trans he⟩

theorem clip (hp : 0 < p) (hb : 2 ≤ b) (hm : 2 ≤ m) :
    binarySegment m w (compression p b) < m := by
  rw [binary_segment_eq]
  exact size_lt hm (compression_valid hp hb).1

theorem short_split (h : min (w^2) m ≤ compression p b) :
    binarySegment m w (compression p b) = 1 := by
  have h₁ := Nat.div_le_div_right (c:=compression p b) h
  have h₂ : compression p b / compression p b ≤ 1 := by
    by_cases h₀ : compression p b = 0
    · simp [h₀]
    rw [Nat.div_self (Nat.pos_of_ne_zero h₀)]
  exact max_eq_left (h₁.trans h₂)

theorem settle {c : ℝ} (Y : Node m w b) (hp : 0 < p) (hm : 2 ≤ m)
    (hw : 1 ≤ w) (hb : 2 ≤ b)
    (hc : c + RecursionNode.invoice (allowance p b) [] ≤
       Y.work p (compression p b) + Y.children (compression p b) (allowance p b)) :
    c ≤ allowance p b m w := by
  simpa only [RecursionNode.invoice,List.map_nil,List.sum_nil,add_zero]
    using hc.trans (fixed_step Y hp hm hw hb)

end FourierSchur.MainInstall.Ticket

end
end

-- Main Xor Eval
section

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainXor
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryBinary A2TM
open NandCompiler (join ket)
variable {n m r a b c N u v k : ℕ} {f g h l : ℕ → ℕ}

/-- Package a proof before instantiating the ambient window. This keeps
componentwise evaluation of long composite programs independent of the
eventual placement of the enclosing algorithm. -/
structure Evaluates (F : Map n m) (x : Bits n) (y : Bits m) : Prop where
  run : Computes F x y

theorem Evaluates.comp {F : Map n r} {G : Map r m} {x : Bits n} {z : Bits r} {y : Bits m}
    (hg : Evaluates G z y) (hf : Evaluates F x z) : Evaluates (G.comp F) x y :=
  ⟨Computes.comp hg.run hf.run⟩

theorem Evaluates.pair {F : Map n r} {G : Map n m} {x : Bits n} {z : Bits r} {y : Bits m}
    (hf : Evaluates F x z) (hg : Evaluates G x y) : Evaluates (F.pair G) x (join z y) :=
  ⟨Computes.pair hf.run hg.run⟩

theorem Evaluates.chain {d s : ℕ} {T : ℕ → Map r r} {Z : Map r m}
    {x : ℕ → Bits r} {y : Bits m} (ht : ∀ i < d, Evaluates (T i) (x i) (x (i+1)))
    (he : Evaluates Z (x d) y) (h : ∀ i, (T i).scratch ≤ s) (hz : Z.scratch ≤ s) :
    Evaluates (Map.chain T Z d s h hz) (x 0) y :=
  ⟨Computes.chain (T:=T) (x:=x) (fun i hi => (ht i hi).run) he.run h hz⟩

end FourierSchur.MainXor

end
end

-- Main Xor Stack
section

/-! Reversible block recursion. The preprocessed pair and the R results stay
on this frame. A single deeper frame serves all R calls in both passes. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainXor.Stack
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryBinary A2TM
open scoped Classical
variable {R w k n a b c N : ℕ} {K W A B C : ℕ → ℕ}

variable (hR : 0<R) (M : ℕ → ℕ → ℕ)
  (base : ∀ {w : ℕ}, 0<w → Map (M w 0 + M w 0) (M w 0))
  (pre : ∀ {w : ℕ}, 0<w → ∀ k, Map (M w (k+1) + M w (k+1)) (R*M w k + R*M w k))
  (post : ∀ {w : ℕ}, 0<w → ∀ k, Map (R*M w k) (M w (k+1)))
  (read : ∀ {w : ℕ}, 0<w → ∀ k, Fin R → Map (R*M w k + R*M w k) (M w k + M w k))

def step (hw : 0<w) (k : ℕ) : Map (M w k + M w k) (M w k) :=
  Nat.rec (motive:=fun d => Map (M w d + M w d) (M w d)) (base hw)
    (fun d X => ((post hw d).comp (Map.repeatPair hR
      (fun i => X.comp (read hw d i)))).comp (pre hw d)) k

theorem step_zero (hw : 0<w) : step hR M base pre post read hw 0 = base hw := rfl

theorem step_succ (hw : 0<w) (k : ℕ) :
    step hR M base pre post read hw (k+1) =
      ((post hw k).comp (Map.repeatPair hR (fun i =>
        (step hR M base pre post read hw k).comp (read hw k i)))).comp (pre hw k) := rfl

end FourierSchur.MainXor.Stack

namespace FourierSchur.MainXor.Stack

def off (M : ℕ → ℕ → ℕ) (R w k : ℕ) :=
  ∑ i ∈ Finset.range k, ((R*M w i + R*M w i) + R*M w i + (M w i + M w i))

theorem off_succ (M : ℕ → ℕ → ℕ) (R w k : ℕ) :
    off M R w (k+1) = off M R w k +
      ((R*M w k + R*M w k) + R*M w k + (M w k + M w k)) :=
  Finset.sum_range_succ _ _

end FourierSchur.MainXor.Stack

end
end

-- Main Xor Stack Rows
section

/-! A binary generator for a depth-first traversal. The total row count
may be exponential in the binary request length. Every row contains a
nonempty base call, so it is affordable under output-sensitive generation.
The height of an individual row is charged to the request itself. -/
set_option autoImplicit false
set_option maxHeartbeats 74000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainXor.Stack
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryBinary A2TM
open scoped Classical
variable {R w k n a b c N : ℕ} {K W A B C : ℕ → ℕ}

open OriginalAlphabet.WalkPrinter (power_fast)

theorem when_eq {D : ∀ i, Circuit (W i)} (hw : Fast W) (ha : Fast A) (hb : Fast B)
    (hd : Uniform parameters W D) :
    Uniform parameters W (fun i => if A i=B i then D i else []) := by
  simpa only [decide_eq_true_eq] using guard (nat_eq.comp (ha.pair hb)) hw hd

attribute [local irreducible] EffectiveLibraryBits.Fast A2TM.Small
theorem print_up (D : ∀ i, ℕ → Circuit (W i)) (hW : Fast W) (hK : A2TM.Small K)
    (hD : ∀ (u v : ℕ → ℕ), Fast u → A2TM.Small v →
      Uniform parameters (fun q => W (u q)) (fun q => D (u q) (v q))) :
    Uniform parameters W (fun q => (List.range (K q)).flatMap (D q)) := by
  let G := fun i j => D i (min j (K i))
  have he : (fun q => (List.range (K q)).flatMap (D q)) = rows G K := by
    funext i
    unfold rows
    apply List.flatMap_congr
    intro j hj
    simp only [G,min_eq_left (List.mem_range.mp hj).le]
  rw [he]
  refine uniform_range_small G hW hK ?_
  have hk := hK.comp TMPair.unpair.fst
  have hs : A2TM.Small (fun i : ℕ => min i.unpair.2 (K i.unpair.1)) := by
    have aux {x y : ℕ → ℕ} (hx : Fast x) (hy : A2TM.Small y) :
        A2TM.Small (fun i => min (x i) (y i)) :=
      small_of_cap (f:=fun i => min (x i) (y i)) (g:=y) (min_fast.comp (hx.pair hy.binary)) hy (fun _ => min_le_right _ _)
    exact aux TMPair.unpair.snd hk
  have H := hD _ _ TMPair.unpair.fst hs
  dsimp only [indexed,G]
  exact H

theorem print_down (D : ∀ i, ℕ → Circuit (W i)) (hW : Fast W) (hK : A2TM.Small K)
    (hD : ∀ (u v : ℕ → ℕ), Fast u → A2TM.Small v →
      Uniform parameters (fun q => W (u q)) (fun q => D (u q) (v q))) :
    Uniform parameters W (fun q => (List.range (K q)).reverse.flatMap (D q)) := by
  let G := fun i j => D i (K i - 1 - j)
  have he : (fun q => (List.range (K q)).reverse.flatMap (D q)) = rows G K := by
    funext i
    have hr : (List.range (K i)).reverse = (List.range (K i)).map (fun j => K i - 1 - j) := by
      apply List.ext_getElem
      · simp
      intro j hj hj'
      simp [List.getElem_reverse]
      <;> omega
    rw [hr,List.flatMap_map]
    rfl
  rw [he]
  refine uniform_range_small G hW hK ?_
  have hk := hK.comp TMPair.unpair.fst
  have hs : A2TM.Small (fun i : ℕ => K i.unpair.1 - 1 - i.unpair.2) := by
    have aux {x y : ℕ → ℕ} (hx : Fast x) (hy : A2TM.Small y) :
        A2TM.Small (fun i => y i - 1 - x i) :=
      small_of_cap (f:=fun i => y i - 1 - x i) (g:=y) (nat_sub.comp ((nat_sub.comp (hy.binary.pair (fast_const 1))).pair hx))
        hy (fun _ => (Nat.sub_le _ _).trans (Nat.sub_le _ _))
    exact aux TMPair.unpair.snd hk
  have H := hD _ _ TMPair.unpair.fst hs
  dsimp only [indexed,G]
  exact H

structure Generated (D : ∀ q, Words (Gate (W q))) : Prop where
  leaf : ∀ (u x : ℕ → ℕ), Fast u → Fast x →
    Uniform parameters (fun q => W (u q)) (fun q => (D (u q)).leaf (x q))
  before : ∀ (u k x r : ℕ → ℕ), Fast u → A2TM.Small k → Fast x → Fast r →
    Uniform parameters (fun q => W (u q)) (fun q => (D (u q)).before (k q) (x q) (r q))
  after : ∀ (u k x r : ℕ → ℕ), Fast u → A2TM.Small k → Fast x → Fast r →
    Uniform parameters (fun q => W (u q)) (fun q => (D (u q)).after (k q) (x q) (r q))

theorem print_walk {D : ∀ q, Words (Gate (W q))} (radix : ℕ) (hW : Fast W) (hK : A2TM.Small K)
    (h : Generated D) (hb : ∀ i x, 0 < ((D i).leaf x).length) :
    Uniform parameters W (fun i =>
      (List.range (radix^(K i))).flatMap ((D i).row radix (K i))) := by
  refine uniform_range (fun q => (D q).row radix (K q)) hW
    (power_fast (fast_const radix) hK) (fun i => (D i).room (hb i) _ _ _) ?_
  let u := fun z : ℕ => z.unpair.1
  let x := fun z : ℕ => z.unpair.2
  have hu : Fast u := TMPair.unpair.fst
  have hx : Fast x := TMPair.unpair.snd
  have h₁ : Uniform parameters (fun z => W (u z))
      (fun z => (List.range (K (u z))).reverse.flatMap ((D (u z)).enter radix (x z))) := by
    refine print_down (fun z => (D (u z)).enter radix (x z)) (hW.comp hu) (hK.comp hu) ?_
    intro v k hv hk
    have hp := power_fast (fast_const radix) hk
    have ht := TMDiv.nat_div.comp ((hx.comp hv).pair hp)
    exact when_eq (hW.comp (hu.comp hv)) (TMDiv.nat_mod.comp ((hx.comp hv).pair hp)) (fast_const 0)
      (h.before _ _ _ _ (hu.comp hv) hk (TMDiv.nat_div.comp (ht.pair (fast_const radix)))
        (TMDiv.nat_mod.comp (ht.pair (fast_const radix))))
  have h₂ : Uniform parameters (fun z => W (u z))
      (fun z => (List.range (K (u z))).flatMap ((D (u z)).leave radix (x z))) := by
    refine print_up (fun z => (D (u z)).leave radix (x z)) (hW.comp hu) (hK.comp hu) ?_
    intro v k hv hk
    have hp := power_fast (fast_const radix) hk
    have ht := TMDiv.nat_div.comp ((hx.comp hv).pair hp)
    exact when_eq (hW.comp (hu.comp hv))
      (nplus (TMDiv.nat_mod.comp ((hx.comp hv).pair hp)) (fast_const 1)) hp
      (h.after _ _ _ _ (hu.comp hv) hk (TMDiv.nat_div.comp (ht.pair (fast_const radix)))
        (TMDiv.nat_mod.comp (ht.pair (fast_const radix))))
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append h₁ (h.leaf u x hu hx)) h₂

end FourierSchur.MainXor.Stack

end
end

-- Main Xor Stack Layout
section

/-! Direct addresses for the pre-order and post-order traversal. The child
reads its input from the shared pair buffer. Its output is the corresponding
component of the persistent tensor, independent of which pass invokes it. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainXor.Stack
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryBinary A2TM
open scoped Classical
variable {R w k n a b c N : ℕ} {K W A B C : ℕ → ℕ}

structure Loc where
  a : ℕ
  b : ℕ
  c : ℕ

def child (c R m j : ℕ) : Loc :=
  let p := (R*m + R*m)
  ⟨c+p+R*m, c+p+j*m, c+p+R*m+(m+m)⟩

def addr (M : ℕ → ℕ → ℕ) (R w : ℕ) (top : Loc) (d k x : ℕ) : Loc :=
  if k=d then top else
    child (top.c + (off M R w d - off M R w (k+1))) R (M w k) (x%R)

theorem off_le (M : ℕ → ℕ → ℕ) (R w : ℕ) : Monotone (off M R w) :=
  monotone_nat_of_le_succ fun i => by rw [off_succ]; exact Nat.le_add_right _ _

theorem addr_c (M : ℕ → ℕ → ℕ) (R w : ℕ) (top : Loc) (d k x : ℕ) (hk : k≤d) :
    (addr M R w top d k x).c = top.c + (off M R w d - off M R w k) := by
  unfold addr
  split
  · subst k
    simp
  · have h := off_le M R w (show k+1≤d by omega)
    rw [off_succ] at h
    simp only [child,off_succ]
    omega

theorem addr_child (M : ℕ → ℕ → ℕ) (R w : ℕ) (top : Loc) (d k x r : ℕ) (hk : k<d) :
    addr M R w top d k (x*(2*R)+r) =
       child (addr M R w top d (k+1) x).c R (M w k) (r%R) := by
  rw [addr_c _ _ _ _ _ _ _ hk,← Nat.mul_assoc]
  simp only [addr,if_neg (ne_of_lt hk),Nat.mul_add_mod_self_right]

def slot (hR : 0<R) (t : ℕ) : Fin R := ⟨t%R,Nat.mod_lt _ hR⟩

theorem slot_val (hR : 0<R) (j : Fin R) : slot hR j.val = j :=
  Fin.ext (Nat.mod_eq_of_lt j.isLt)

theorem slot_add (hR : 0<R) (j : ℕ) : slot hR (R+j) = slot hR j :=
  Fin.ext (by simp [slot])

theorem slot_list {α : Type} (hR : 0<R) (F : Fin R → List α) :
    (List.range R).flatMap (fun i => F (slot hR i)) = (List.finRange R).flatMap F := by
  have hr : (List.finRange R).map Fin.val = List.range R := by apply List.ext_getElem <;> simp
  rw [← hr,List.flatMap_map]
  simp only [slot_val]

theorem pair_list {α : Type} (hR : 0<R) (P Q : List α) (F : Fin R → List α) :
    (List.range (2*R)).flatMap (fun i => (if i=0 then P else []) ++
      ((if i=R then Q else []) ++ F (slot hR i)) ++ (if i+1=2*R then P else [])) =
    P ++ ((List.finRange R).flatMap F ++ Q ++ (List.finRange R).flatMap F) ++ P := by
  rw [Words.frame _ _ _ (by omega : 0<2*R),two_mul,List.range_add,List.flatMap_append,
    List.flatMap_map]
  have h : (List.range R).flatMap (fun i =>
      (if i=R then Q else []) ++ F (slot hR i)) = (List.finRange R).flatMap F := by
    rw [← slot_list hR F]
    apply List.flatMap_congr
    intro i hi
    rw [if_neg (ne_of_lt (List.mem_range.mp hi)),List.nil_append]
  have h' : (List.range R).flatMap (fun i =>
      (if R+i=R then Q else []) ++ F (slot hR (R+i))) = Q ++ (List.finRange R).flatMap F := by
    rw [← slot_list hR F]
    simp only [slot_add]
    rcases R with _|R
    · omega
    simp [List.range_succ_eq_map,List.flatMap_map]
  simp only [h,h',List.append_assoc]

end FourierSchur.MainXor.Stack

end
end

-- Main Tensor Root Layout
section

/-! Direct estimates using the wire layout and generated list lengths
of the actual Fourier child. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor
open Model SmallUniform EffectiveLibraryBits
open SchurSlice (W)
open RecursionNode (tensorCalls)
open ElementarySize (IsPolynomial const index)
open LabelConversion (digits)
open scoped Classical
variable {a i d v s R : ℕ} {f : ℕ → ℕ}

def baseExtra (x : FourierSchur.Uniform.Instance) := rootWidth x - W x.1

theorem poly_monotone (hf : IsPolynomial f) : Monotone f := by
  obtain ⟨P,hP⟩ := hf
  intro x y h
  rw [← hP,← hP]
  exact SmallCost.eval_mono P h

theorem baseExtra_fast : Fast (fun z => baseExtra (callParse z)) := by
  have hw : Fast (fun z : ℕ => rootWidth (callParse z)) := uniform_root_bounds.1
  have hm : Fast (fun z : ℕ => W z.unpair.1) := recordSize_fast.comp TMPair.unpair.fst
  have he := EffectiveLibraryBinary.nat_sub.comp (hw.pair hm)
  simpa only [baseExtra, callParse] using he

theorem digit_space (i : ℕ) : SmallDigits.size i ≤ i*(digits i+1) := by
  induction i with
  | zero => simp [SmallDigits.size]
  | succ j ih =>
    cases j with
    | zero => simp [SmallDigits.size]
    | succ k =>
      rw [SmallDigits.size]
      have h : digits (k+1)+1 ≤ digits (k+2)+1 :=
        Nat.succ_le_succ (split_mono (Nat.le_succ (k+1)))
      rw [Nat.succ_mul]
      exact (Nat.add_le_add h (ih.trans (Nat.mul_le_mul_left _ h))).trans_eq (Nat.add_comm _ _)

theorem raw_layout (hi : 2 ≤ i) (a t : ℕ) :
    baseExtra (i,a,t) =
      frameRoom i + (SmallDigits.size i + splitRoom i) +
        allot i (SmallValid.bits (denom i t)) + 3 + skipFee (digits i) + 1 := by
  let r := SmallValid.bits (denom i t)
  have he : capRequest (rootKey (i,a,t)) = request i r := by
    simp only [capRequest,rootKey,coherentRequest,Nat.unpair_pair,r]
  have he' := SmallUniform.decode hi r
  have hh : rootWidth (i,a,t) = capacityWidth i r := by
    unfold rootWidth rawWidth capWidth
    rw [he,he'.1,he'.2]
  rw [baseExtra,hh]
  change skipWidth (frameWidth i (request i r)) (digits i) - W i = _
  unfold skipWidth frameWidth frameExtra peelRoom
  rw [he'.1,(generatedQFT_dyadic hi r).1]
  change W i + (frameRoom i + (SmallDigits.size i+splitRoom i) + allot i r) +
    3 + skipFee (digits i) + 1 - W i =
    frameRoom i + (SmallDigits.size i+splitRoom i) + allot i r + 3 + skipFee (digits i) + 1
  omega

theorem front_space (hi : 2 ≤ i) :
    frameRoom i + (SmallDigits.size i + splitRoom i) + 3 + skipFee (digits i) + 1 ≤
      i * (100 * (digits i + 1)) := by
  have hw : W i = (i*4+1)*digits i := rfl
  unfold frameRoom splitRoom cosetBatch cosetFee sumFee skipFee missSize exactCost
  rw [hw]
  have hb : SmallCycleControl.bits i = digits i := rfl
  have he : SmallCycleControl.registers i = digits i + 1 := rfl
  rw [he,hb]
  have hm : digits i ≤ i * digits i := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith only [hm,hi,digit_space i,Nat.zero_le (digits i)]

theorem root_precision (s : ℕ) (hm : Nat.clog 2 a ≤ R) (hr : v ≤ R) (hi : i ≤ a^2) :
    SmallDigits.precision i (SmallValid.bits (denom i (3*target a s v))) ≤ 11*R+17 := by
  have h₁ : Nat.clog 2 i ≤ 2*R := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [mul_comm 2 R,pow_mul]
    exact hi.trans (Nat.pow_le_pow_left ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hm) 2)
  have h₂ : i+1 ≤ 2^(2*R+1) :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (square_digits hm hi)
  have h₃ : target a s v + 1 ≤ 2^(3*R+6) :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (target_digits s hm hr)
  have h₄ : 3*target a s v ≤ 2^(3*R+8) := by
    rw [show 3*R+8 = (3*R+6)+2 by omega,pow_add]
    omega
  have h₅ : SmallValid.bits (denom i (3*target a s v)) ≤ (2*R+1)+(3*R+8) := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add]
    exact Nat.mul_le_mul h₂ h₄
  unfold SmallDigits.precision
  omega

def rootSpaceFee (r : ℕ) :=
  100 * (2*r + 2) + 4000000000001 * ((2*r+2) + SmallCost.poly (11*r+17))

theorem rootSpaceFee_poly : IsPolynomial rootSpaceFee := by
  have h : IsPolynomial (fun r => SmallCost.poly (11*r+17)) := by
    obtain ⟨P,hP⟩ := SmallCost.polynomial
    simp only [← hP]
    exact SmallCost.compose_poly P (((const 11).mul index).add (const 17))
  have he := ((const 2).mul index).add (const 2)
  exact ((const 100).mul he).add ((const 4000000000001).mul (he.add h))

theorem base_space (hi : 2 ≤ i) (ht : i ≤ a^2) (s : ℕ)
    (hm : Nat.clog 2 a ≤ R) (hr : v ≤ R) :
    baseExtra (i,a,3*target a s v) ≤ i * rootSpaceFee R := by
  let r := SmallValid.bits (denom i (3*target a s v))
  have h₁ : digits i + 1 ≤ 2*R+2 := Nat.succ_le_succ (square_digits hm ht)
  have h₂ : SmallValid.bits i + 1 ≤ 2*R+2 :=
    le_trans (Nat.succ_le_succ (Nat.clog_mono_right 2 (Nat.le_succ i))) h₁
  have h₃ : SmallCost.poly (SmallDigits.precision i r) ≤ i * SmallCost.poly (11*R+17) :=
    (poly_monotone SmallCost.polynomial (root_precision s hm hr ht)).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  have h₄ := (front_space hi).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₁))
  have h₅ : allot i r ≤ 4000000000001 * (i*(2*R+2) + i * SmallCost.poly (11*R+17)) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ h₂) h₃)
  rw [raw_layout hi]
  refine le_trans (b:=i * (100*(2*R+2)) +
    4000000000001 * (i*(2*R+2) + i * SmallCost.poly (11*R+17))) ?_ ?_
  · unfold r at h₅
    omega
  · exact le_of_eq (by unfold rootSpaceFee; ring)

theorem base_child_space (hm : Nat.clog 2 a ≤ R) (hr : v ≤ R)
    (hi : (i,i) ∈ tensorCalls (max 1 s) a) :
    baseExtra (i,a,3*target a s v) ≤ a^2 * rootSpaceFee R :=
  (base_space (child_range hi).1 (child_range hi).2.2 s hm hr).trans
    (Nat.mul_le_mul_right _ (child_range hi).2.2)

end FourierSchur.MainTensor

end
end

-- Main Tensor Root Tally
section

/-! Direct estimates using the wire layout and generated list lengths
of the actual Fourier child. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor
open Model SmallUniform EffectiveLibraryBits
open SchurSlice (W)
open RecursionNode (tensorCalls)
open ElementarySize (IsPolynomial const index)
open LabelConversion (digits)
open scoped Classical
variable {a i d v s R : ℕ} {f : ℕ → ℕ}

theorem cast_length {n m : ℕ} (e : n = m) (T : Circuit n) :
    (cast (congrArg Circuit e) T).length = T.length := by
  subst m
  rfl

theorem raw_gate :
    ∃ G, IsPolynomial G ∧ ∀ {a i v R : ℕ} (s : ℕ), 2 ≤ i → i ≤ a^2 →
      Nat.clog 2 a ≤ R → v ≤ R →
      (rootQFT (i,a,3*target a s v)).length ≤ i^4 * G R := by
  obtain ⟨_,_,_,K,c,hK,hc,h⟩ := uniform_root_bounds
  refine ⟨fun r => ⌈K⌉₊ * (5*r+9)^⌈c⌉₊,
    (const _).mul ((((const 5).mul index).add (const 9)).pow _),?_⟩
  intro a i v R s hi ht hm hr
  have hq : 10 ≤ 3*target a s v := by have := target_large a s v; omega
  have hj := (h (i,a,3*target a s v) hi hq).1
  let t := 3*target a s v
  change ((rootQFT (i,a,t)).length:ℝ) ≤
    (i:ℝ)^4 * (K * Real.log (2*(i:ℝ)*(t:ℝ)) ^ c) at hj
  have hi' : 0 < i := by omega
  have ht' : 0 < t := by unfold t; omega
  have h₀ : 0 ≤ Real.log (2 * (i:ℝ) * (t:ℝ)) := by
    refine Real.log_nonneg ?_
    exact_mod_cast (show 1 ≤ 2*i*t from Nat.one_le_iff_ne_zero.mpr (by positivity))
  have h₁ : (1:ℝ) ≤ ((5*R+9:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 5*R+9)
  have h₂ : Real.log (2*(i:ℝ)*(t:ℝ)) ^ c ≤ (((5*R+9:ℕ):ℝ))^⌈c⌉₊ := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow h₀ (child_log hi s hm hr ht) hc.le).trans
      (Real.rpow_le_rpow_of_exponent_le h₁ (Nat.le_ceil _))
  apply (Nat.cast_le (α:=ℝ)).mp
  refine hj.trans ?_
  conv_rhs => rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (Nat.le_ceil _) h₂ (by positivity) (by positivity)) (by positivity)

end FourierSchur.MainTensor

end
end

-- Main Tensor Live Shape
section

/-! Integer workspace for the public binary schedule. Canonicalization on
arbitrary input preserves every diagonal query, including its precision. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor.Live
open Model QueryPhysical
open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (valid)
open TransformReduction (Machine)
open RowEncoding (Lock names count)
open SmallUniform (targetCost)
open SchurSlice (W)

def canonical (x : Instance) : Instance := (max 2 x.1,max 2 x.1,max 10 x.2.2)

theorem canonical_valid (x : Instance) : RowCircuitGenerator.valid (canonical x) :=
  (RowCircuitGenerator.valid_iff _).mpr ⟨le_max_left ..,
    Nat.le_trans (by decide : 1 ≤ 2) (le_max_left ..),le_max_left ..⟩

theorem canonical_eq {n q : ℕ} (hn : 2 ≤ n) (hq : 10 ≤ q) :
    canonical (n,n,q) = (n,n,q) := by
  simp [canonical,max_eq_right hn,max_eq_right hq]

theorem canonical_wires (x : Instance) : W x.1 ≤ W (canonical x).1 := by
  have h : x.1 ≤ (canonical x).1 := le_max_right ..
  exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_right 4 h) 1)
    (Nat.clog_mono_right 2 (Nat.add_le_add_right h 1))

def budget (P : Polynomial ℕ) (x : Instance) : ℕ :=
  let z := canonical x
  z.1 * P.eval (Nat.clog 2 (2*z.1*z.2.2))

def Issued (p : ℝ) : Prop :=
  ∃ (P : Polynomial ℕ) (N : Instance → ℕ)
      (U : ∀ x, Circuit (N x)) (J c : ℝ),
    0 < J ∧ 0 < c ∧ Generation.Uniform params N U ∧
    (∀ x, W x.1 ≤ N (canonical x)) ∧
    (∀ x, ∃ b, Active (U (canonical x)) b ∧ b+1 ≤ budget P x) ∧
    ∀ i q : ℕ, 2 ≤ i → 10 ≤ q →
      let x : Instance := (i,i,q)
      ((U x).length:ℝ) ≤ targetCost (Recursion.weight p) J c x ∧
      ∀ h : W i ≤ N x, ∀ y z, (GateBounds.narrow Main.data i i).valid y z → ‖y‖ = 1 →
        ‖run (U x) (ReachPad h y) - ReachPad h z‖ ≤ 1/(q:ℝ)

theorem issue {p : ℝ} {T : Machine} {K e : ℕ}
    (w : MainSpacePrint.Whole T K e p) (hLoad : Load T K e) : Issued p := by
  obtain ⟨N,U,c,J,b,hJ,hb,hU,h⟩ := w
  obtain ⟨P,hP⟩ := coefficient_poly K c e
  refine ⟨P,N,U,J,b,hJ,hb,hU,?_,?_,?_⟩
  · intro x
    obtain ⟨hw,_⟩ := h (canonical x) (canonical_valid x)
    exact (canonical_wires x).trans hw
  · intro x
    obtain ⟨_,k,ha,hk,_⟩ := h (canonical x) (canonical_valid x)
    dsimp only [budget]
    rw [hP]
    exact width_charge hLoad (canonical_valid x) ha hk
  intro i q hi hq x
  have hx : RowCircuitGenerator.valid x := (RowCircuitGenerator.valid_iff _).mpr ⟨hi,by dsimp [x]; omega,hq⟩
  obtain ⟨_,_,_,_,_,hg,ha⟩ := h x hx
  exact ⟨hg,fun _ => ha⟩

end FourierSchur.MainTensor.Live

end
end

-- Main Tensor Live Directory
section

/-! Size of the distinct binary address list and a polynomial-time
binary implementation of the allocated auxiliary width. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainTensor.Live
open Model EffectiveLibraryBits A2TM SmallUniform

def labels {n : ℕ} (U : Circuit n) :=
  ((U.map fun g => TMParse.wire g 0) ++ (U.map fun g => TMParse.wire g 1)).dedup

theorem labels_le {n b : ℕ} {U : Circuit n} (h : Active U b) :
    (labels U).length ≤ b+1 := by
  obtain ⟨xs,hx,hg⟩ := h
  have one (G : Gate n) (hG : G ∈ U) (i : ℕ) : TMParse.wire G i ∈ 0::xs := by
    unfold TMParse.wire
    split
    · exact List.mem_cons_of_mem _ (hg _ hG _)
    · exact List.mem_cons_self
  have ht : labels U ⊆ 0::xs := by
    intro j hj
    rw [labels,List.mem_dedup,List.mem_append] at hj
    rcases hj with h|h
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
      exact one _ hg _
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
      exact one _ hg _
  have hh : (labels U).Nodup := List.nodup_dedup _
  exact (hh.subperm ht).length_le.trans (Nat.add_le_add_right hx 1)

theorem budget_fast (P : Polynomial ℕ) : Fast (fun j => budget P (callParse j)) := by
  have hn := max_fast (fast_const 2) TMPair.unpair.fst
  have hq := max_fast (fast_const 10) (TMPair.unpair.snd.comp TMPair.unpair.snd)
  have h := nprod (nprod (fast_const 2) hn) hq
  exact nprod hn ((polynomial_fast P).comp (small_index.binary.comp h))

end FourierSchur.MainTensor.Live

end
end

-- Main Tensor Live Source
section

/-! A native layer source supplies the width of every repeated seed in
the printed table. No bound on the parent circuit width is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainTensor.Live
open Model QueryPhysical
open TransformReduction (Machine)
open InteractionLayerNext (Layer61)
open MainSwap.Direct (Source)
variable {T V : Machine} {lib : ℕ → Library} {K e t r : ℕ} {p v : ℝ}

theorem load_of_source (layer : Layer61 V T t K e)
    (hv : 0 ≤ v) (src : Source V lib t K v r) : Load T K e := by
  obtain ⟨_,h⟩ := MainSwap.Direct.identified layer hv src
  intro x hx
  obtain ⟨_,_,_,_,_,_,ht,hp,_⟩ := h hx
  exact load_bound hx hp ht

theorem issue_of_source (layer : Layer61 V T t K e)
    (hv : 0 ≤ v) (src : Source V lib t K v r)
    (w : MainSpacePrint.Whole T K e p) : Issued p :=
  issue w (load_of_source layer hv src)

end FourierSchur.MainTensor.Live

end
end

-- Main Space Layer
section

/-! # One level of the integer bilinear identity -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.MainSpace
open MainShear
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM SmallUniform
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open SchurCode (pack)
open Rank (ZMat)
open scoped Classical
variable {v R d n w p m k t i j : ℕ} {τ : ℝ}
variable {f g h l e u z : ℕ → ℕ}
open OriginalAlphabet.WalkPrinter (power_fast)
variable {I : Type} {M : ℕ} {F : ℕ → ℕ} {a : ℕ → ℤ}

abbrev cap (v k : ℕ) := (v^k)^2
abbrev size (v w k : ℕ) := cap v k * w
theorem pos (hv : 0<v) (k : ℕ) : 0<cap v k := pow_pos (pow_pos hv k) 2

theorem view_group (hm : 0<m) (hR : 0<R) (X : Bank (R*m^2) w) (r : Fin R) :
    view (pow_pos hm 2) m 0 (groupBank X r) =
    view (Nat.mul_pos hR (pow_pos hm 2)) m r.val X := by
  funext i j
  have h := addr_lt (show 0<1 by decide) i j
  rw [one_mul] at h
  have h' := addr_lt r.isLt i j
  apply congrArg X
  apply Fin.ext
  change (addr m 0 i.val j.val)%m^2 + m^2*r.val = (addr m r.val i.val j.val) % (R*m^2)
  rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt h',addr,addr]
  ring

def split (hv : 0<v) (hR : 0<R) (a : Fin R → ZMat v)
    (X : Bank (cap v (k+1)) w) (r : Fin R) : Bank (cap v k) w :=
  groupBank (applyFeed (pos hv (k+1)) (R*cap v k) (branch hR a (v^k)) X) r

def combine (hv : 0<v) (hR : 0<R) (c : Fin R → ZMat v)
    (X : Fin R → Bank (cap v k) w) : Bank (cap v (k+1)) w :=
  applyFeed (Nat.mul_pos hR (pos hv k)) (cap v (k+1)) (collect hv c (v^k)) (ungroupBank X)

theorem view_split (hv : 0<v) (hR : 0<R) (a : Fin R → ZMat v)
    (X : Bank (cap v (k+1)) w) (r : Fin R) :
    view (pos hv k) (v^k) 0 (split hv hR a X r) =
      ModularProduct.block (a r) (view (pos hv (k+1)) (v^(k+1)) 0 X) := by
  unfold split
  rw [view_group (pow_pos hv k) hR]
  funext i j
  simp only [view,applyFeed,branch,lookup (m:=v^k) (Nat.mul_pos hR (pos hv k)) r.isLt (le_refl _),board_eq,row_eq,col_eq,
    Nat.div_eq_of_lt r.isLt,ModularProduct.block,prod_value,clip_val,pow_succ]

theorem view_combine (hv : 0<v) (hR : 0<R) (c : Fin R → ZMat v)
    (X : Fin R → Bank (cap v k) w) :
    view (pos hv (k+1)) (v^(k+1)) 0 (combine hv hR c X) =
      ModularProduct.merge c (fun r => view (pos hv k) (v^k) 0 (X r)) := by
  have he (r : Fin R) := view_group (pow_pos hv k) hR (ungroupBank X) r
  simp only [group_ungroup] at he
  simp_rw [he]
  funext i j
  obtain ⟨⟨s,i⟩,rfl⟩ := (Rank.indexEquiv v k).surjective i
  obtain ⟨⟨u,j⟩,rfl⟩ := (Rank.indexEquiv v k).surjective j
  have hb : 1*(v^(k+1))^2 ≤ cap v (k+1) := by rw [one_mul]
  simp only [view,combine,applyFeed,collect,lookup (pos hv (k+1)) (show 0<1 by decide) hb,← pow_succ,
    board_eq,row_eq,col_eq,ModularProduct.merge,Equiv.symm_apply_apply,Nat.mul_zero,Nat.zero_add]
  have ht : 0<v^k := pow_pos hv _
  simp only [prod_value,Nat.add_comm i.val,Nat.add_comm j.val,Nat.mul_add_div ht,
    Nat.div_eq_of_lt i.isLt,Nat.div_eq_of_lt j.isLt,Nat.add_zero,clip_val,Nat.mul_add_mod,
    Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt]

def product (hv : 0<v) (hR : 0<R) (a b c : Fin R → ZMat v) (w k : ℕ) :
    Bank (cap v k) w → Bank (cap v k) w → Bank (cap v k) w :=
  Nat.rec (motive:=fun d => Bank (cap v d) w → Bank (cap v d) w → Bank (cap v d) w)
    (fun X Y i => X i * Y i)
    (fun _ f X Y => combine hv hR c (fun r =>
      f (split hv hR a X r) (split hv hR b Y r))) k

theorem product_zero (hv : 0<v) (hR : 0<R) (a b c : Fin R → ZMat v) (w : ℕ)
    (X Y : Bank (cap v 0) w) :
    product hv hR a b c w 0 X Y = fun i => X i * Y i := rfl

theorem product_succ (hv : 0<v) (hR : 0<R) (a b c : Fin R → ZMat v) (w k : ℕ)
    (X Y : Bank (cap v (k+1)) w) :
    product hv hR a b c w (k+1) X Y = combine hv hR c (fun r =>
      product hv hR a b c w k (split hv hR a X r) (split hv hR b Y r)) := rfl

theorem view_product (hv : 0<v) (hR : 0<R) (a b c : Fin R → ZMat v)
    (X Y : Bank (cap v k) w) :
    view (pos hv k) (v^k) 0 (product hv hR a b c w k X Y) =
      ModularProduct.recursive a b c w k
        (view (pos hv k) (v^k) 0 X, view (pos hv k) (v^k) 0 Y) := by
  induction k with
  | zero => rw [product_zero,ModularProduct.recursive]; rfl
  | succ k ih =>
    rw [product_succ,view_combine,ModularProduct.recursive]
    apply congrArg (ModularProduct.merge c)
    funext r
    rw [ih,view_split,view_split]

def slice (hR : 0<R) (hm : 0<m) (r : Fin R) :
    BinaryMap (R*m+R*m) (m+m) :=
  let e := BinaryMap.entry hm r
  (e.comp (BinaryMap.fst (Nat.mul_pos hR hm) (R*m))).pair
    (e.comp (BinaryMap.snd (R*m) (Nat.mul_pos hR hm)))

theorem slice_run (hR : 0<R) (hm : 0<m) (r : Fin R) (X Y : Fin R → Bits m) :
    ComputesBits (slice hR hm r) (join (pack X) (pack Y)) (join (X r) (Y r)) :=
  ((ComputesBits.entry hm r X).comp
    (ComputesBits.fst (Nat.mul_pos hR hm) (pack X) (pack Y))).pair
    ((ComputesBits.entry hm r Y).comp
      (ComputesBits.snd (Nat.mul_pos hR hm) (pack X) (pack Y)))

def enter (hv : 0<v) (hR : 0<R) (a : Fin R → ZMat v) (hw : 0<w) (k : ℕ) :
    BinaryMap (size v w (k+1)) (R*size v w k) :=
  (group hR (pos hv k) hw).comp
    (feed (pos hv (k+1)) (Nat.mul_pos hR (pos hv k)) hw (branch hR a (v^k)))

def beginLayer (hv : 0<v) (hR : 0<R) (a b : Fin R → ZMat v) (hw : 0<w) (k : ℕ) :
    BinaryMap (size v w (k+1)+size v w (k+1)) (R*size v w k+R*size v w k) :=
  let hm := Nat.mul_pos (pos hv (k+1)) hw
  ((enter hv hR a hw k).comp (BinaryMap.fst hm (size v w (k+1)))).pair
    ((enter hv hR b hw k).comp (BinaryMap.snd (size v w (k+1)) hm))

def endLayer (hv : 0<v) (hR : 0<R) (c : Fin R → ZMat v) (hw : 0<w) (k : ℕ) :
    BinaryMap (R*size v w k) (size v w (k+1)) :=
  (feed (Nat.mul_pos hR (pos hv k)) (pos hv (k+1)) hw (collect hv c (v^k))).comp
    (ungroup hR (pos hv k) hw)

theorem enter_run (hv : 0<v) (hR : 0<R) (a : Fin R → ZMat v)
    (hw : 0<w) (X : Bank (cap v (k+1)) w) :
    ComputesBits (enter hv hR a hw k) (frame X) (pack (fun r => frame (split hv hR a X r))) :=
  (group_run hR (pos hv k) hw _).comp
    (feed_run (pos hv (k+1)) (Nat.mul_pos hR (pos hv k)) hw (branch hR a (v^k)) X)

theorem begin_run (hv : 0<v) (hR : 0<R) (a b : Fin R → ZMat v)
    (hw : 0<w) (X Y : Bank (cap v (k+1)) w) :
    ComputesBits (beginLayer hv hR a b hw k) (join (frame X) (frame Y))
      (join (pack (fun r => frame (split hv hR a X r))) (pack (fun r => frame (split hv hR b Y r)))) :=
  ((enter_run hv hR a hw X).comp
    (ComputesBits.fst (Nat.mul_pos (pos hv (k+1)) hw) (frame X) (frame Y))).pair
    ((enter_run hv hR b hw Y).comp
      (ComputesBits.snd (Nat.mul_pos (pos hv (k+1)) hw) (frame X) (frame Y)))

theorem end_run (hv : 0<v) (hR : 0<R) (c : Fin R → ZMat v)
    (hw : 0<w) (X : Fin R → Bank (cap v k) w) :
    ComputesBits (endLayer hv hR c hw k) (pack (fun r => frame (X r))) (frame (combine hv hR c X)) :=
  (feed_run (Nat.mul_pos hR (pos hv k)) (pos hv (k+1)) hw (collect hv c (v^k)) _).comp
    (ungroup_run hR (pos hv k) hw X)

end FourierSchur.MainSpace

end
end

-- Main Horner Compact Blocks
section

/-! # Complex matrix multiplication with reusable workspace -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainHorner.Compact
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open MainShear hiding Family
open SmallUniform hiding work
open NandCompiler (ket join)
open BitCircuit (code)
open ModularProduct (Words Inputs)
open ShearGatesWords ShearGatesHorner ShearGatesTaylor ShearGatesNumbers
open scoped Classical
variable {n w p q b d κ m k t : ℕ} {τ : ℝ}
variable {f g h l e u z r : ℕ → ℕ}
open ShearGatesCost (Reg execute push pull)
open ShearGatesPhysical (relative)
open ShearGatesBudget (work parameter)

theorem eval_lift {A : BinaryMap n m} {x : Bits n} {y : Bits m} (h : ComputesBits A x y) :
    MainXor.Evaluates (MainXor.Map.lift A) x y := ⟨MainXor.Computes.lift h⟩

theorem eval_product (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (x : Inputs n w) :
    MainXor.Evaluates (F.low hn hw) (join (table x.1) (table x.2)) (table (lowProduct x)) :=
  ⟨F.run hn hw x⟩

def mult (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) : MainXor.Map (size n w + size n w) (size n w) :=
  let R := BinaryMap.fst (sp hn hw) (span n w)
  let I := BinaryMap.snd (span n w) (sp hn hw)
  let J := fun A B => (F.low hn hw).comp (MainXor.Map.lift (duo (sz hn hw) (sz hn hw) A B))
  ((MainXor.Map.lift (arith .diff hn hw)).comp ((J R R).pair (J I I))).pair
    ((MainXor.Map.lift (arith .plus hn hw)).comp ((J R I).pair (J I R)))

theorem mult_run (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (x y : Block n w) :
    MainXor.Evaluates (mult F hn hw) (join (block x) (block y)) (block (bmul x y)) := by
  have R := fun z : Block n w => ComputesBits.fst (sp hn hw) (table z.1) (table z.2)
  have I := fun z : Block n w => ComputesBits.snd (sp hn hw) (table z.1) (table z.2)
  have h := sz hn hw
  exact ((eval_lift (arith_run .diff hn hw _ _)).comp
    (((eval_product F hn hw (x.1,y.1)).comp (eval_lift (duo_run h h (R x) (R y)))).pair
      ((eval_product F hn hw (x.2,y.2)).comp (eval_lift (duo_run h h (I x) (I y)))))).pair
    ((eval_lift (arith_run .plus hn hw _ _)).comp
      (((eval_product F hn hw (x.1,y.2)).comp (eval_lift (duo_run h h (R x) (I y)))).pair
        ((eval_product F hn hw (x.2,y.1)).comp (eval_lift (duo_run h h (I x) (R y))))))

theorem mult_print (F : MainSpace.Family τ) (hf : Fast f) (hg : Small g) (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) :
    MainXor.Printed (fun a => mult F (hn a) (hw a)) := by
  have hs := sf hf hg.binary
  have hc := F.print hf hg hn hw
  have R := WordPrinted.fst hs hs (fun a => sp (hn a) (hw a))
  have I := WordPrinted.snd hs hs (fun a => sp (hn a) (hw a))
  have h : ∀ a, 0 < size (f a) (g a) := fun a => sz (hn a) (hw a)
  exact ((MainXor.Printed.lift (arith_print .diff hf hg.binary hn hw)).comp
    ((hc.comp (MainXor.Printed.lift (duo_print h h R R))).pair (hc.comp (MainXor.Printed.lift (duo_print h h I I))))).pair
    ((MainXor.Printed.lift (arith_print .plus hf hg.binary hn hw)).comp
      ((hc.comp (MainXor.Printed.lift (duo_print h h R I))).pair (hc.comp (MainXor.Printed.lift (duo_print h h I R)))))

end FourierSchur.MainHorner.Compact

end
end
