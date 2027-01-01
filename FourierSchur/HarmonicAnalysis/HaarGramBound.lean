import FourierSchur.HarmonicAnalysis.HaarBound
import FourierSchur.HarmonicAnalysis.HaarDesign
import Mathlib.Data.Matrix.Basis
import FourierSchur.HarmonicAnalysis.FockUnitaryFlow
import Mathlib.Tactic.FinCases

-- Haar Gram Bound
section

/-! # Initial norm bound for open products on the word–oscillator domain -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops.OpenProduct
open FourierSchur.Haar HaarTrace Assignment Finset
open scoped Classical Matrix.Norms.L2Operator

attribute [local instance 9000] space_complete

variable {b c g r n k l d m u : ℕ}
variable (P : OpenProduct b c g r n)

/-- The entry of the open product on the algebraic tensor domain.
Every internal alphabet index is summed and both outer indices are free. -/
def matrix (k l : ℕ) (U : Group (g*r)) :=
  Term.matrix (Packet.term ∘ P.packet k l U)

def dagger (k l : ℕ) (U : Group (g*r)) :=
  Term.dagger (Packet.term ∘ P.packet k l U)

theorem matrix_adjoint (k l : ℕ) (U : Group (g*r)) (i j : Alphabet g r)
    (x y : Domain (States k l g r) g r) :
    inner ℂ x (P.dagger k l U i j y) = inner ℂ (P.matrix k l U j i x) y :=
  Term.adjoint (Packet.term ∘ P.packet k l U) i j x y

theorem norm_trace (D : Design (g*r)) (ψ : States k l g r) :
    (∑ i, ∑ j, ∑ z, ‖P.matrix k l (D.U z) i j (initial g r (retained D ψ z))‖ ^ 2) =
      (∑ z, inner ℂ (initial g r (retained D ψ z))
        (Matrix.trace (P.dagger k l (D.U z) * P.matrix k l (D.U z))
          (initial g r (retained D ψ z)))).re :=
  Term.norm_trace (fun z => Packet.term ∘ P.packet k l (D.U z))
    (fun z => initial g r (retained D ψ z))

theorem trace_cycle (U : Group (g*r)) (ψ : States k l g r) :
    inner ℂ (initial g r ψ) (Matrix.trace (P.dagger k l U * P.matrix k l U) (initial g r ψ)) =
      inner ℂ ψ (P.closed.expanded U k l ψ) := by
  rw [P.gram_cycle k l U]
  exact Packet.trace_eq (P.packet k l U) ψ

theorem norm_cycle (D : Design (g*r)) (ψ : States k l g r) :
    (∑ i, ∑ j, ∑ z, ‖P.matrix k l (D.U z) i j (initial g r (retained D ψ z))‖ ^ 2) =
      (∑ z, inner ℂ (retained D ψ z) (P.closed.expanded (D.U z) k l (retained D ψ z))).re := by
  rw [P.norm_trace]
  exact congrArg Complex.re <| sum_congr rfl fun z _ => P.trace_cycle (D.U z) (retained D ψ z)

/-- (H.1), in the common random basis of the data blocks. The coherent
seed is retained in every matrix entry. -/
theorem estimate [NeZero g] [NeZero r]
    (hd : 0 < d) (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ d) (hn : n ≤ u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 32*a ≤ C)
    {D : Design (g*r)} (hD : D.Good (4*m) (Real.exp (-(C*m*L))))
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (∑ i, ∑ j, ∑ z, ‖P.matrix k l (D.U z) i j (initial g r (retained D ψ z))‖ ^ 2) ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) := by
  rw [P.norm_cycle]
  exact P.closed.estimate hd hm hs hdm (by omega) (by omega) hk hl hL hlog hc hD ψ hψ

end FourierSchur.HaarLoops.OpenProduct

end
end

-- Haar Physical
section

/-! # Restoring the physical paired input of (7.6) in the norm estimate -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Classical Matrix.Norms.L2Operator

variable {b c g r n k l d m u : ℕ}

theorem ordered_move {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : Op H) (F G : Fin b → Op H) (h : ∀ i x, F i (B x) = B (G i x)) (x : H) :
    ordered F (B x) = B (ordered G x) := by
  induction b with
  | zero => simp [ordered]
  | succ b ih =>
    rw [ordered_cons,ordered_cons G]
    exact (congrArg (F 0) (ih (fun j => F j.succ) (fun j => G j.succ) (fun j => h j.succ))).trans
      (h 0 _)

theorem trivial_block {s : ℕ} {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    (A : Fin s → Fin s → E) (i j : Fin s) : conjugateBlock 1 A i j = A i j := by
  change (∑ x, (1 : Mat s) i x • ∑ y, star ((1 : Mat s) j y) • A x y) = _
  simp [Matrix.one_apply,ite_smul]

namespace Closed
variable (Q : Closed b c g r n) (U : Group (g*r)) (ψ : States k l g r)

theorem data_move (z : Sets b c) (i o : Labels b c g r) :
    Q.dataProduct 1 z k l i o (HaarPair.basisChange k l Q.dual U ψ) =
      HaarPair.basisChange k l Q.dual U (Q.dataProduct U z k l i o ψ) := by
  unfold dataProduct
  apply ordered_move
  intro j x
  rw [trivial_block]
  exact HaarPair.scaled_move r Q.dual (Q.which j) U _ _ _ _ x

theorem expanded_move :
    Q.expanded 1 k l (HaarPair.basisChange k l Q.dual U ψ) =
      HaarPair.basisChange k l Q.dual U (Q.expanded U k l ψ) := by
  simp only [expanded,_root_.sum_apply,map_sum]
  apply sum_congr rfl
  intro z _
  split
  · simp only [_root_.sum_apply,map_sum]
    apply sum_congr rfl
    intro o _
    apply sum_congr rfl
    intro i _
    split
    · simp only [_root_.smul_apply,Q.data_move,map_smul]
    · simp
  · simp

end Closed

namespace OpenProduct
variable (P : OpenProduct b c g r n)

/-- Initial state in each retained seed coordinate of (7.6). -/
def physical (dual : Bool) (D : Design (g*r)) (ψ : States k l g r) (z : Fin D.n) :=
  initial g r (HaarPair.basisChange k l dual (D.U z) (retained D ψ z))

theorem physical_trace (D : Design (g*r)) (ψ : States k l g r) :
    (∑ i, ∑ j, ∑ z, ‖P.matrix k l 1 i j (physical P.dual D ψ z)‖ ^ 2) =
      (∑ z, inner ℂ (physical P.dual D ψ z)
        (Matrix.trace (P.dagger k l 1 * P.matrix k l 1) (physical P.dual D ψ z))).re :=
  Term.norm_trace (fun _ => Packet.term ∘ P.packet k l 1) (physical P.dual D ψ)

theorem physical_cycle (D : Design (g*r)) (ψ : States k l g r) :
    (∑ i, ∑ j, ∑ z, ‖P.matrix k l 1 i j (physical P.dual D ψ z)‖ ^ 2) =
      (∑ z, inner ℂ (retained D ψ z) (P.closed.expanded (D.U z) k l (retained D ψ z))).re := by
  rw [P.physical_trace]
  apply congrArg Complex.re
  apply sum_congr rfl
  intro z _
  rw [physical,P.trace_cycle]
  change inner ℂ (HaarPair.basisChange k l P.closed.dual (D.U z) (retained D ψ z))
    (P.closed.expanded 1 k l
      (HaarPair.basisChange k l P.closed.dual (D.U z) (retained D ψ z))) = _
  rw [P.closed.expanded_move,HaarPair.basisChange_inner]

/-- (H.1) for the seed-independent matrix on the actual paired seed state. -/
theorem physical_estimate [NeZero g] [NeZero r]
    (hd : 0 < d) (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ d) (hn : n ≤ u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 32*a ≤ C)
    {D : Design (g*r)} (hD : D.Good (4*m) (Real.exp (-(C*m*L))))
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (∑ i, ∑ j, ∑ z, ‖P.matrix k l 1 i j (physical P.dual D ψ z)‖ ^ 2) ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) := by
  rw [P.physical_cycle]
  exact P.closed.estimate hd hm hs hdm (by omega) (by omega) hk hl hL hlog hc hD ψ hψ

theorem physical_padded [NeZero g] [NeZero r]
    (hd : 0 < d) (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ 3*d) (hb : b ≤ d) (hn : n ≤ u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 128*a ≤ C)
    {D : Design (g*r)} (hD : D.Good (4*m) (Real.exp (-(C*m*L))))
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (∑ i, ∑ j, ∑ z, ‖P.matrix k l 1 i j (physical P.dual D ψ z)‖ ^ 2) ≤
      2 * ((g*r:ℕ):ℝ) * (48*d:ℝ)^(48*d) * (g:ℝ)^(2*u) := by
  rw [P.physical_cycle]
  have hd' : 0 < 3*d := by omega
  have ht : b+b+(c+c) ≤ 2*(3*d) := by omega
  have hm' := padded_mass_budget hm hs (by omega : 3*d ≤ 3*(m+1)) ht
  have ha := P.closed.estimate_of_mass hd' hs (by omega) ht (by omega : n+n ≤ 2*u)
    hk hl hD (by positivity) ((mul_le_mul_of_nonneg_right hm' (by positivity)).trans
      (padded_exponential_budget (NeZero.pos _) hL hlog hc)) ψ hψ
  rw [show 16*(3*d) = 48*d by omega] at ha
  rw [Nat.cast_mul (3:ℕ) d,Nat.cast_ofNat] at ha
  rwa [show 16*((3:ℝ)*d) = 48*d by ring] at ha

end OpenProduct
end FourierSchur.HaarLoops

end
end

-- Haar Splice Data
section

/-! # Internal index expansion of a product with a numerical connector -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset Assignment
open scoped Classical Matrix.Norms.L2Operator
variable {a b c d n m g r k l : ℕ}

theorem halves_cases {p : Fin (a+b) → Prop}
    (h : ∀ x : Fin a, p (x.castAdd b)) (h' : ∀ y : Fin b, p (y.natAdd a)) : ∀ z, p z := by
  intro z
  obtain ⟨w,rfl⟩ := (finSumFinEquiv (m:=a) (n:=b)).surjective z
  exact Sum.rec h h' w

theorem ordered_join {E : Type*} [Monoid E] (f : Fin a → E) (h : Fin b → E)
    (r : Fin (a+b) → E) (hf : ∀ i, r (i.castAdd b) = f i)
    (hh : ∀ i, r (i.natAdd a) = h i) :
    ordered r = ordered f * ordered h := by
  have he : r = Fin.append f h := by
    funext z
    revert z
    apply halves_cases
    · intro i; rw [hf,Fin.append_left]
    · intro i; rw [hh,Fin.append_right]
  rw [he,ordered,List.ofFn_fin_append,List.prod_append]
  rfl

theorem inl_lhs (i : Fin a) :
    (Sum.inl (i.castAdd b) : Ports (a+b) (c+d)) = lhs b d (c:=c) (.inl i) := by rfl

theorem inl_rhs (i : Fin b) :
    (Sum.inl (i.natAdd a) : Ports (a+b) (c+d)) = rhs a c (d:=d) (.inl i) := by rfl

theorem inr_lhs (i : Fin c) :
    (Sum.inr (i.castAdd d) : Ports (a+b) (c+d)) = lhs b d (a:=a) (.inr i) := by rfl

theorem inr_rhs (i : Fin d) :
    (Sum.inr (i.natAdd c) : Ports (a+b) (c+d)) = rhs a c (b:=b) (.inr i) := by rfl

namespace OpenProduct

variable (P : OpenProduct a c g r n) (Q : OpenProduct b d g r m)
  (A : Numerical g r) (u : Assignment a c g r) (v : Assignment b d g r)

def join : OpenProduct (a+b) (c+d) g r (n+m) where
  plan := P.plan.splice Q.plan
  path := P.path.map (lhs b d) ++ Q.path.map (rhs a c)
  chain := P.plan.read_splice Q.plan P.chain Q.chain
  full := forall_ports
    (fun x => List.mem_append.mpr (.inl (List.mem_map_of_mem (P.full x))))
    (fun y => List.mem_append.mpr (.inr (List.mem_map_of_mem (Q.full y))))
  N := combine (fun x => if x = P.plan.last then A else P.N x) Q.N
  dual := P.dual
  which := Fin.append P.which Q.which
  momentum := Fin.append P.momentum Q.momentum
  adjoint := Fin.append P.adjoint Q.adjoint
  array := Fin.append P.array Q.array
  idle := Fin.append P.idle Q.idle

def pin (h : n ≤ 1) : OpenProduct a c g r 0 :=
  {P with plan := P.plan.pin, chain := P.plan.read_pin P.chain h}

theorem join_row : (P.join Q A).row (splice u v) = P.row u := by
  simp only [row,join,Schedule.splice,splice,combine_lhs]

theorem join_col : (P.join Q A).col (splice u v) = Q.col v := by
  simp only [col,join,Schedule.splice_last,splice,combine_rhs]

theorem join_data (hd : P.dual = Q.dual) :
    (P.join Q A).data (splice u v) k l 1 = P.data u k l 1 * Q.data v k l 1 := by
  apply ordered_join
  · intro i
    simp only [join,splice,inl_lhs,Fin.append_left,combine_lhs]
  · intro i
    simp only [join,splice,inl_rhs,Fin.append_right,combine_rhs,hd]

theorem join_aux :
    (P.join Q A).aux (splice u v) = P.aux u * Q.aux v := by
  apply ordered_join
  · intro i
    simp only [join,splice,inr_lhs,Fin.append_left,combine_lhs]
  · intro i
    simp only [join,splice,inr_rhs,Fin.append_right,combine_rhs]

theorem join_sets :
    (P.join Q A).setOK (splice u v) ↔ P.setOK u ∧ Q.setOK v := by
  constructor
  · intro h
    constructor
    · intro i
      simpa only [join,splice,sets,inr_lhs,Fin.append_left,combine_lhs] using h (i.castAdd d)
    · intro i
      simpa only [join,splice,sets,inr_rhs,Fin.append_right,combine_rhs] using h (i.natAdd c)
  · intro h
    apply halves_cases
    · intro i
      simpa only [join,splice,sets,inr_lhs,Fin.append_left,combine_lhs] using h.1 i
    · intro i
      simpa only [join,splice,sets,inr_rhs,Fin.append_right,combine_rhs] using h.2 i

theorem join_local : localOK (splice u v) ↔ localOK u ∧ localOK v := by
  constructor
  · intro h
    exact ⟨fun i => by simpa only [splice,inr_lhs,combine_lhs] using h (i.castAdd d),
      fun i => by simpa only [splice,inr_rhs,combine_rhs] using h (i.natAdd c)⟩
  · intro h
    apply halves_cases
    · intro i; simpa only [splice,inr_lhs,combine_lhs] using h.1 i
    · intro i; simpa only [splice,inr_rhs,combine_rhs] using h.2 i

theorem join_pins :
    (P.join Q A).pinOK (splice u v) ↔ P.pinOK u ∧ Q.pinOK v := by
  simp only [pinOK,join,Schedule.splice,List.forall_mem_append,List.forall_mem_map,splice,
    combine_lhs,combine_rhs]

theorem join_permits :
    (P.join Q A).permits (splice u v) ↔ P.permits u ∧ Q.permits v := by
  unfold permits
  rw [join_sets,join_pins,join_local]
  tauto

theorem pin_permits (h : n ≤ 1) :
    (P.pin h).permits u ↔ P.permits u ∧ (P.row u).2.1 = (P.col u).2.1 := by
  simp only [permits,pin,pinOK,setOK,Schedule.pin,List.forall_mem_cons,row,col]
  tauto

theorem join_left (x : Ports a c) :
    (P.join Q A).cost (splice u v) (lhs b d x) =
      (if x = P.plan.last then A.matrix (P.col u) (Q.row v) else 1) * P.cost u x := by
  simp only [join,cost,Schedule.splice_last,if_neg (lhs_ne_rhs x _),combine_lhs,splice]
  by_cases h : x = P.plan.last
  · subst x
    rw [if_pos rfl,if_pos rfl,if_pos rfl,Schedule.splice_middle,combine_rhs,mul_one]
    rfl
  · rw [if_neg h,if_neg h,if_neg h,Schedule.splice_left _ _ h,combine_lhs,one_mul]

theorem join_right (y : Ports b d) :
    (P.join Q A).cost (splice u v) (rhs a c y) = Q.cost v y := by
  simp only [join,cost,Schedule.splice_last,rhs_inj,combine_rhs,splice]
  by_cases h : y = Q.plan.last
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h,Schedule.splice_right _ _ h,combine_rhs]

theorem join_weight :
    (P.join Q A).weight (splice u v) =
      A.matrix (P.col u) (Q.row v) * P.weight u * Q.weight v := by
  rw [weight,← Equiv.prod_comp (portsSum a b c d) ((P.join Q A).cost (splice u v)),
    Fintype.prod_sum_type]
  change (∏ x, (P.join Q A).cost (splice u v) (lhs b d x)) *
    (∏ y, (P.join Q A).cost (splice u v) (rhs a c y)) = _
  simp only [join_left,join_right,prod_mul_distrib,Fintype.prod_ite_eq',weight]

end OpenProduct
end FourierSchur.HaarLoops

end
end

-- Haar Initial Norm
section

/-! # The initial weighted Hilbert-sum and trace estimates for Appendix H.3 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar Finset
open scoped Classical

variable {b c g r n k l d m u : ℕ}

def radius (m : ℕ) : ℝ := (16*((m:ℝ)+1))^8

theorem radius_bound (h : d ≤ m+1) :
    (16*d:ℝ)^(16*d) ≤ (radius m ^ d) ^ 2 := by
  unfold radius
  rw [← pow_mul,← pow_mul,show 8*(d*2) = 16*d by omega]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)) _

def momentWeight (m g d u : ℕ) : ℝ := radius m ^ d * (g:ℝ)^u

theorem weight_nonneg (m g d u : ℕ) : 0 ≤ momentWeight m g d u := by
  unfold momentWeight radius
  positivity

theorem weight_mul (m g a b i j : ℕ) :
    momentWeight m g (a+b) (i+j) = momentWeight m g a i * momentWeight m g b j := by
  simp only [momentWeight,pow_add]
  ring

theorem weight_pinched (m g a : ℕ) :
    momentWeight m g a 1 = g * momentWeight m g a 0 := by simp [momentWeight,mul_comm]

namespace OpenProduct

abbrev Seed (k l g r : ℕ) (D : Design (g*r)) :=
  PiLp 2 (fun _ : Fin D.n => Domain (States k l g r) g r)

variable (P : OpenProduct b c g r n)
    (A B : Numerical g r) (D : Design (g*r)) (ψ : States k l g r)

/-- A complete open product, including independent numerical strings on
each side. The vector in each entry retains all seed coordinates. -/
def entries (i j : Alphabet g r) : Seed k l g r D :=
  WithLp.toLp 2 (Numerical.sandwich A B
    (fun x y z => P.matrix k l 1 x y (physical P.dual D ψ z)) i j)

def E : PiLp 2 (fun _ : Alphabet g r × Alphabet g r => Seed k l g r D) :=
  WithLp.toLp 2 (fun p => P.entries A B D ψ p.1 p.2)

def trace : Seed k l g r D := ∑ i, P.entries A B D ψ i i

theorem energy_eq :
    ‖P.E A B D ψ‖ ^ 2 = ∑ i, ∑ j, ‖P.entries A B D ψ i j‖ ^ 2 := by
  refine (PiLp.norm_sq_eq_of_L2 _ (P.E A B D ψ)).trans ?_
  rw [Fintype.sum_prod_type]
  rfl

theorem energy_trace :
    ‖P.trace A B D ψ‖ ^ 2 ≤ (2 * ((g*r:ℕ):ℝ)) * ‖P.E A B D ψ‖ ^ 2 := by
  rw [P.energy_eq]
  simpa only [trace,Alphabet,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    using Moments.trace_energy (P.entries A B D ψ)

variable [NeZero g] [NeZero r]

theorem h_one
    (hd : 0 < d) (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ d) (hn : n ≤ u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 32*a ≤ C)
    (hD : D.Good (4*m) (Real.exp (-(C*m*L)))) (hψ : ‖ψ‖ = 1) :
    ‖P.E A B D ψ‖ ^ 2 ≤ 2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) := by
  rw [P.energy_eq]
  refine le_trans (le_of_eq ?_) ((Numerical.sandwich_bound A B (fun x y z => P.matrix k l 1 x y
    (physical P.dual D ψ z))).trans (P.physical_estimate hd hm hs hdm hdeg hn hk hl
      hL hlog hc hD ψ hψ))
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    PiLp.norm_sq_eq_of_L2 _ (P.entries A B D ψ i j)

theorem h_one_padded
    (hd : 0 < d) (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ 3*d) (hb : b ≤ d) (hn : n ≤ u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 128*a ≤ C)
    (hD : D.Good (4*m) (Real.exp (-(C*m*L)))) (hψ : ‖ψ‖ = 1) :
    ‖P.E A B D ψ‖ ^ 2 ≤ 2 * ((g*r:ℕ):ℝ) * (48*d:ℝ)^(48*d) * (g:ℝ)^(2*u) := by
  rw [P.energy_eq]
  refine le_trans (le_of_eq ?_) ((Numerical.sandwich_bound A B (fun x y z => P.matrix k l 1 x y
    (physical P.dual D ψ z))).trans (P.physical_padded hd hm hs hdm hdeg hb hn hk hl
      hL hlog hc hD ψ hψ))
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    PiLp.norm_sq_eq_of_L2 _ (P.entries A B D ψ i j)

theorem initial_weight
    (hd : 0 < d) (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ d) (hn : n ≤ u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 32*a ≤ C)
    (hD : D.Good (4*m) (Real.exp (-(C*m*L)))) (hψ : ‖ψ‖ = 1) :
    ‖P.E A B D ψ‖ ≤ Real.sqrt (2 * ((g*r:ℕ):ℝ)) * momentWeight m g d u ∧
    ‖P.trace A B D ψ‖ ≤ 2 * ((g*r:ℕ):ℝ) * momentWeight m g d u := by
  have he : ‖P.E A B D ψ‖ ^ 2 ≤ 2 * ((g*r:ℕ):ℝ) * (momentWeight m g d u)^2 := by
    apply (P.h_one A B D ψ hd hm hs hdm hdeg hn hk hl hL hlog hc hD hψ).trans
    rw [momentWeight,mul_pow (radius m ^ d) ((g:ℝ)^u),← pow_mul (g:ℝ),mul_assoc (2 * ((g*r:ℕ):ℝ)),show 2*u = u*2 by omega]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (radius_bound hdm) (by positivity)) (by positivity)
  have hw := weight_nonneg m g d u
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact he
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq (2 * _),mul_assoc (2 * ((g*r:ℕ):ℝ))]
    exact (P.energy_trace A B D ψ).trans (mul_le_mul_of_nonneg_left he (by positivity))

end OpenProduct
end FourierSchur.HaarLoops

end
end

-- Haar Zero
section

/-! # The purely numerical case of H.1, including nested numerical pinchings -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Classical Matrix TensorProduct

variable {k l g r s : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem norm_smul_inner (a : ℂ) (x : H) : ‖a • x‖ = ‖a‖ * ‖x‖ := norm_smul a x

theorem ket_norm {X : Type*} (x : X) :
    ‖FockDomain.inclusion _ (Fock.basis x)‖ = 1 := by
  rw [Fock.basis,FockDomain.inclusion_single,lp.norm_single (by norm_num),norm_one]

theorem initial_norm (g r : ℕ) (ψ : H) : ‖initial g r ψ‖ = ‖ψ‖ := by
  rw [initial,TensorProduct.norm_tmul]
  change ‖ψ‖ * ‖FockDomain.inclusion _ (Fock.basis (ground g r))‖ = ‖ψ‖
  rw [ket_norm,mul_one]

theorem physical_energy (D : Design (g*r)) (dual : Bool) (ψ : States k l g r) (h : ‖ψ‖ = 1) :
    (∑ z, ‖OpenProduct.physical dual D ψ z‖^2) = 1 := by
  refine Eq.trans ?_ (retained_unit D ψ h)
  apply sum_congr rfl
  intro z _
  rw [OpenProduct.physical,initial_norm,norm_sq_eq_re_inner (𝕜:=ℂ),
    HaarPair.basisChange_inner,← norm_sq_eq_re_inner]

theorem diagonal_bound {A : Mat s} (h : IsContraction A) :
    IsContraction (Matrix.diagonal (fun i => A i i)) := by
  intro v
  apply sum_le_sum
  intro i _
  let e : Fin s → ℂ := fun j => if i = j then 1 else 0
  have ha := (single_le_sum (f:=fun j => ‖mix A e j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans (h e)
  have hd : ‖A i i‖ ^ 2 ≤ 1 := by
    simpa [mix,e,energy,ite_smul,apply_ite (fun z : ℂ => ‖z‖),ite_pow] using ha
  have he : mix (Matrix.diagonal (fun i => A i i)) v i = A i i * v i := by
    simp [mix,Matrix.diagonal_apply]
  rw [he,norm_mul,mul_pow]
  exact (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans_eq (one_mul _)

namespace Numerical

def pinch (A : Numerical g r) : Numerical g r where
  next := A.next
  A i := Matrix.diagonal (fun x => A.A i x x)
  B := A.B
  ha i := diagonal_bound (A.ha i)
  hb := A.hb

theorem pinch_matrix (A : Numerical g r) (x y : Alphabet g r) :
    A.pinch.matrix x y = if x.2.1 = y.2.1 then A.matrix x y else 0 := by
  by_cases h : x.2.1 = y.2.1 <;> simp [pinch,matrix,Matrix.diagonal_apply,h]

theorem frobenius (A : Numerical g r) :
    (∑ i, ∑ j, ‖A.matrix i j‖ ^ 2) ≤ 2 * ((g*r:ℕ):ℝ) := by
  rw [sum_comm]
  have he : (∑ _ : Alphabet g r, (1:ℝ)) = 2 * ((g*r:ℕ):ℝ) := by simp [Alphabet]
  rw [← he]
  apply sum_le_sum
  intro j _
  let e : Alphabet g r → ℂ := fun k => if j = k then 1 else 0
  have hv : energy e = 1 := by
    unfold energy
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · simp [e]
    · intro i _ h; simp [e,Ne.symm h]
  have he' (i) : A.run e i = A.matrix i j := by simp [run,e]
  simpa only [energy,he'] using (A.run_bound e).trans_eq hv

theorem empty_estimate (A : Numerical g r) (D : Design (g*r)) (dual : Bool)
    (ψ : States k l g r) (h : ‖ψ‖ = 1) :
    (∑ i, ∑ j, ∑ z, ‖A.matrix i j • OpenProduct.physical dual D ψ z‖ ^ 2) ≤
      2 * ((g*r:ℕ):ℝ) := by
  refine le_trans (le_of_eq ?_) A.frobenius
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ z, ‖A.matrix i j‖^2 * ‖OpenProduct.physical dual D ψ z‖^2 := by
      exact sum_congr rfl fun z _ => (congrArg (· ^ 2)
        (norm_smul_inner (H:=Domain (States k l g r) g r) (A.matrix i j) (OpenProduct.physical dual D ψ z))).trans (mul_pow _ _ _)
    _ = _ := by rw [← mul_sum,physical_energy D dual ψ h,mul_one]

end Numerical
end FourierSchur.HaarLoops

end
end

-- Haar Splice Matrix
section

/-! # Matrix semantics of adjoining a numerical string and of pinching -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset Assignment
open scoped Classical Matrix.Norms.L2Operator TensorProduct
variable {a b c d n m g r k l : ℕ}

abbrev Register (k l g r : ℕ) := Domain (States k l g r) g r

abbrev Form (k l g r : ℕ) :=
  Matrix (Alphabet g r) (Alphabet g r) (Module.End ℂ (Register k l g r))

def Numerical.lift (A : Numerical g r) (k l : ℕ) : Form k l g r :=
  Matrix.of fun x y => A.matrix x y • (1 : Module.End ℂ (Register k l g r))

theorem Numerical.lift_unit : (Numerical.unit g r).lift k l = 1 := by
  apply Matrix.ext
  intro i j
  simp [lift,unit_matrix,Matrix.one_apply,ite_smul]

theorem Numerical.lift_append (A B : Numerical g r) :
    (A.append B).lift k l = A.lift k l * B.lift k l := by
  apply Matrix.ext
  intro i j
  simp only [lift,append_matrix,Matrix.of_apply,Matrix.mul_apply,sum_smul,
    smul_mul_assoc,mul_smul_comm,one_mul,smul_smul]
  exact sum_congr rfl fun x _ => by rw [mul_comm (A.matrix i x)]

def pinchForm (M : Form k l g r) : Form k l g r :=
  Matrix.of fun x y => if x.2.1 = y.2.1 then M x y else 0

theorem applyPair_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A C : Op H) (B D : Fock.Op (Joint g r)) :
    applyPair (A * C) (B * D) = applyPair A B * applyPair C D := by
  apply TensorProduct.ext'
  intro x y
  simp only [Module.End.mul_apply,applyPair,TensorProduct.map_tmul,FockDomain.restrict,
    LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    Fock.act_mul]
  rfl

theorem applyPair_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    applyPair (1 : Op H) (1 : Fock.Op (Joint g r)) = 1 := by
  apply TensorProduct.ext'
  intro x y
  simp [applyPair,FockDomain.restrict,Fock.act_one]

theorem applyPair_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : Op H) :
    applyPair A (0 : Fock.Op (Joint g r)) = 0 := by
  apply TensorProduct.ext'
  intro x y
  simp [applyPair,FockDomain.restrict,Fock.act_zero]

namespace OpenProduct

variable (P : OpenProduct a c g r n) (Q : OpenProduct b d g r m)
  (A : Numerical g r) (u : Assignment a c g r) (v : Assignment b d g r)

def value (u : Assignment a c g r) (k l : ℕ) : Module.End ℂ (Register k l g r) :=
  (if P.permits u then P.weight u else 0) • applyPair (P.data u k l 1) (P.aux u)

theorem matrix_apply (i j : Alphabet g r) :
    P.matrix k l 1 i j = ∑ u, if P.row u = i ∧ P.col u = j then P.value u k l else 0 := by
  simp only [matrix,Term.matrix,Matrix.of_apply,Function.comp_apply,Packet.term,packet,value]
  exact sum_congr rfl fun _ _ => by congr 1

theorem matrix_single :
    P.matrix k l 1 = ∑ u, Matrix.single (P.row u) (P.col u) (P.value u k l) := by
  apply Matrix.ext
  intro i j
  rw [P.matrix_apply,Matrix.sum_apply]
  simp only [Matrix.single_apply]

theorem join_value (hd : P.dual = Q.dual) :
    (P.join Q A).value (splice u v) k l =
      P.value u k l * (A.lift k l (P.col u) (Q.row v)) * Q.value v k l := by
  simp only [value,join_permits,join_weight,join_data _ _ _ _ _ hd,join_aux,applyPair_mul,
    Numerical.lift,Matrix.of_apply]
  by_cases hu : P.permits u <;> by_cases hv : Q.permits v <;>
    simp only [hu,hv,and_self,false_and,and_false,if_true,if_false,zero_smul,smul_zero,zero_mul,
      mul_zero,smul_mul_assoc,mul_smul_comm,mul_one,smul_smul]
  congr 1
  ring

theorem join_matrix (hd : P.dual = Q.dual) :
    (P.join Q A).matrix k l 1 = P.matrix k l 1 * A.lift k l * Q.matrix k l 1 := by
  rw [matrix_single,P.matrix_single,Q.matrix_single,← Equiv.sum_comp (spliceEquiv a b c d g r)
    (fun z => Matrix.single ((P.join Q A).row z) ((P.join Q A).col z)
      ((P.join Q A).value z k l)),Fintype.sum_prod_type,sum_mul,sum_mul]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [spliceEquiv,Equiv.coe_fn_mk,join_row,join_col,join_value _ _ _ _ _ hd,
    Matrix.single_mul_mul_single]

theorem pin_value (h : n ≤ 1) :
    (P.pin h).value u k l =
    if (P.row u).2.1 = (P.col u).2.1 then P.value u k l else 0 := by
  rw [value,P.pin_permits]
  by_cases he : (P.row u).2.1 = (P.col u).2.1
  · rw [if_pos he, and_iff_left he]
    rfl
  · rw [if_neg he,if_neg (fun hh => he hh.2),zero_smul]

theorem pin_matrix (h : n ≤ 1) : (P.pin h).matrix k l 1 = pinchForm (P.matrix k l 1) := by
  apply Matrix.ext
  intro i j
  simp only [matrix_apply,pinchForm,Matrix.of_apply]
  change (∑ u, if P.row u = i ∧ P.col u = j then (P.pin h).value u k l else 0) = _
  by_cases hij : i.2.1 = j.2.1
  · rw [if_pos hij]
    apply sum_congr rfl
    intro u _
    by_cases he : P.row u = i ∧ P.col u = j
    · rw [if_pos he,if_pos he,P.pin_value,he.1,he.2,if_pos hij]
    · simp [he]
  · rw [if_neg hij]
    apply sum_eq_zero
    intro u _
    by_cases he : P.row u = i ∧ P.col u = j
    · rw [if_pos he,P.pin_value,he.1,he.2,if_neg hij]
    · simp [he]

end OpenProduct
end FourierSchur.HaarLoops

end
end

-- Haar Derivative Norm
section

/-! # A common bound on all coordinate commutators in Appendix H.3 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse
open Haar HaarLoops HaarTrace Collective
open scoped Matrix.Norms.L2Operator Classical TensorProduct

attribute [local instance 9000] space_complete

variable {g r k l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem tensor_bound {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (A : Op H) (v : H ⊗[ℂ] K) :
    ‖A.rTensor K v‖ ≤ ‖A‖ * ‖v‖ := by
  have h : ‖A.rTensor K‖ ≤ ‖A‖ := ContinuousLinearMap.norm_rTensor_le K A
  exact ((A.rTensor K).le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))

theorem map_bound (g r : ℕ) (A : Op H) (v : Domain H g r) :
    ‖dataMap H g r A v‖ ≤ ‖A‖ * ‖v‖ := by
  exact tensor_bound (K:=↥(FockDomain.domain (Joint g r))) A v

namespace Pulse
variable [NeZero g] [NeZero r] (p : Pulse g r)

theorem collective_bound (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (i j : Letter g r) :
    ‖p.inBasis k l i j‖ ≤ 3 * ((g*r:ℕ):ℝ) := by
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ r)
  have hlen : (HaarPair.length k l p.which:ℝ) ≤ ((g*r:ℕ):ℝ)*r := by
    cases p.which
    · exact_mod_cast hk
    · exact_mod_cast hl
  have he := (HaarPair.sectors k l (2*(g*r)) (g*r) p.which).full hr hlen (p.which && p.dual)
  exact block_entry (by positivity) (rotate_bound p.change he.2.1) j i

theorem entry_bound (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (i j : Letter g r)
    (v : D k l g r) : ‖p.T' k l i j v‖ ≤ 3 * ((g*r:ℕ):ℝ) * ‖v‖ := by
  have he : p.T' k l i j = dataMap (States k l g r) g r ((r:ℂ)⁻¹ • p.inBasis k l j i) := by
    rw [map_smul]; rfl
  rw [he]
  refine (map_bound _ _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ r)
  simpa only [Complex.ofReal_natCast] using
    reduce_scale (H:=States k l g r) (p.collective_bound hk hl j i) hr

theorem coordinate_bound (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (ha : ‖p.phase‖ ≤ 1)
    (t : Bool) (x : Mode g r) (v : D k l g r) :
    ‖(Complex.I • bracket (p.H k l) (X k l t x)) v‖ ≤ 3 * ((g*r:ℕ):ℝ) * ‖v‖ := by
  rw [p.field_derivative,LinearMap.smul_apply]
  let c : ℂ := if p.momentum = t then 0 else if p.momentum then star (select p.array p.phase x)
    else -star (select p.array p.phase x)
  have hc : ‖c‖ ≤ 1 := by
    unfold c select
    split_ifs <;> simp [ha]
  refine le_trans (le_of_eq (norm_smul_inner c (p.T' k l (src x) (dst x) v))) ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (p.entry_bound hk hl _ _ _)

end Pulse
end FourierSchur.HaarPulse

end
end

-- Haar Leaves
section

/-! # The three one-occurrence matrices in the normal form -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Classical Matrix.Norms.L2Operator
variable {a b c d n m g r k l : ℕ}

def dataForm (k l g r : ℕ) (dual which : Bool) : Form k l g r :=
  Matrix.of fun x y => applyPair (letter k l 1 dual which x y) 1

def fieldForm (k l g r : ℕ) (q t h : Bool) : Form k l g r :=
  Matrix.of fun x y =>
    if blockOK false t (x.1,y.1) ∧ x.2.1 = y.2.1 then
      applyPair 1 (oscillator q t h x y) else 0

namespace OpenProduct

def singleData (g r : ℕ) (dual which : Bool) : OpenProduct 1 0 g r 1 where
  plan := ⟨1,.inl 0,[]⟩
  path := [.inl 0]
  chain := .data 0
  full := by
    rintro (x|x)
    · simp [Subsingleton.elim x 0]
    · exact x.elim0
  N _ := Numerical.unit g r
  dual := dual
  which _ := which
  momentum := Fin.elim0
  adjoint := Fin.elim0
  array := Fin.elim0

def singleAux (g r : ℕ) (dual q t h free : Bool) : OpenProduct 0 1 g r 0 where
  plan := ⟨1,.inr 0,[]⟩
  path := [.inr 0]
  chain := .auxiliary 0
  full := by
    rintro (x|x)
    · exact x.elim0
    · simp [Subsingleton.elim x 0]
  N _ := Numerical.unit g r
  dual := dual
  which := Fin.elim0
  momentum _ := q
  adjoint _ := t
  array _ := h
  idle _ := free

def identity (g r : ℕ) (dual : Bool) : OpenProduct 0 1 g r 0 :=
  singleAux g r dual false false false true

def constant (b c : ℕ) (x y : Alphabet g r) : Assignment b c g r := (fun _ => x, fun _ => y)

theorem lone (P : OpenProduct b c g r n) (h : P.path = [P.plan.first]) (x y : Alphabet g r) :
    P.matrix k l 1 x y =
      if P.permits (constant b c x y) then
        applyPair (P.data (constant b c x y) k l 1) (P.aux (constant b c x y)) else 0 := by
  have hx (z : Ports b c) : z = P.plan.first := List.mem_singleton.mp (h ▸ P.full z)
  have hw (u : Assignment b c g r) : P.weight u = 1 := by
    apply prod_eq_one
    intro z _
    exact if_pos ((hx z).trans (hx _).symm)
  rw [P.matrix_apply,sum_eq_single_of_mem (constant b c x y) (mem_univ _)]
  · rw [if_pos ⟨rfl,rfl⟩,value,hw]
    split <;> simp
  · intro u _ hu
    refine if_neg fun he => hu ?_
    apply Prod.ext
    · funext i
      rw [hx i]
      exact he.1
    · funext i
      rw [show i = P.plan.last from (hx i).trans (hx _).symm]
      exact he.2

theorem lone_data (dual w : Bool) :
    (singleData g r dual w).matrix k l 1 = dataForm k l g r dual w := by
  apply Matrix.ext
  intro x y
  rw [lone _ rfl]
  have hp : (singleData g r dual w).permits (constant 1 0 x y) := by
    refine ⟨fun i => i.elim0,?_,fun i => i.elim0⟩
    simp [pinOK,singleData]
  rw [if_pos hp]
  simp [dataForm,data,aux,ordered,singleData,constant]

theorem lone_aux (dual q t h free : Bool) (x y : Alphabet g r) :
    (singleAux g r dual q t h free).matrix k l 1 x y =
      if blockOK free t (x.1,y.1) ∧ x.2.1 = y.2.1 then
        applyPair 1 (oscillatorOrId q t h free x y) else 0 := by
  rw [lone _ rfl]
  have hp : (singleAux g r dual q t h free).permits (constant 0 1 x y) ↔
      blockOK free t (x.1,y.1) ∧ x.2.1 = y.2.1 := by
    simp [permits,pinOK,setOK,localOK,Assignment.sets,singleAux,constant]
  simp only [hp]
  simp [data,aux,ordered,singleAux,constant]

theorem lone_field (dual q t h : Bool) :
    (singleAux g r dual q t h false).matrix k l 1 = fieldForm k l g r q t h := by
  apply Matrix.ext
  intro x y
  rw [lone_aux]
  rfl

theorem lone_identity (dual : Bool) : (identity g r dual).matrix k l 1 = 1 := by
  apply Matrix.ext
  rintro ⟨i,x,p⟩ ⟨j,y,q⟩
  rw [identity,lone_aux,Matrix.one_apply]
  by_cases hi : i = j <;> by_cases hx : x = y <;> by_cases hp : p = q <;>
    simp [blockOK,oscillatorOrId,hi,hx,hp,applyPair_one,applyPair_zero]

end OpenProduct
end FourierSchur.HaarLoops

end
end

-- Haar Pinches
section

/-! # Eliminating pinches which expose no data occurrence

An exact finite average suffices. The two signs at the endpoints always
use the same table, independently of the seed.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Classical
variable {g r k l : ℕ}

def Numerical.signs (σ : Signs g) (r : ℕ) : Numerical g r where
  next := 1
  A _ := Matrix.diagonal (sign σ)
  B _ := 1
  ha _ := by
    intro v
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    simp [mix,Matrix.diagonal_apply,sign_norm]
  hb _ v := by rw [mix_one]

theorem Numerical.lift_signs (σ : Signs g) (i j : Alphabet g r) :
    (signs σ r).lift k l i j =
      if i = j then sign σ i.2.1 • (1 : Module.End ℂ (Register k l g r)) else 0 := by
  rcases i with ⟨i,x,p⟩
  rcases j with ⟨j,y,q⟩
  by_cases hi : i = j <;> by_cases hx : x = y <;> by_cases hp : p = q <;>
    simp [lift,signs,matrix,Matrix.diagonal_apply,Matrix.one_apply,hi,hx,hp]

def meanForm (F : Signs g → Form k l g r) : Form k l g r :=
  (Fintype.card (Signs g):ℂ)⁻¹ • ∑ σ, F σ

theorem meanForm_apply (F : Signs g → Form k l g r) (i j : Alphabet g r) :
    meanForm F i j = (Fintype.card (Signs g):ℂ)⁻¹ • ∑ σ, F σ i j := by
  rw [meanForm,Matrix.smul_apply,Matrix.sum_apply]

theorem meanForm_mul (F : Signs g → Form k l g r) (M : Form k l g r) :
    meanForm F * M = meanForm (fun σ => F σ * M) := by
  rw [meanForm,smul_mul_assoc,sum_mul]
  rfl

theorem mul_meanForm (M : Form k l g r) (F : Signs g → Form k l g r) :
    M * meanForm F = meanForm (fun σ => M * F σ) := by
  rw [meanForm,mul_smul_comm,mul_sum]
  rfl

theorem pinch_meanForm (F : Signs g → Form k l g r) :
    pinchForm (meanForm F) = meanForm (fun σ => pinchForm (F σ)) := by
  apply Matrix.ext
  intro i j
  by_cases h : i.2.1 = j.2.1 <;> simp [pinchForm,meanForm_apply,h]

theorem signs_conjugate (M : Form k l g r) (σ : Signs g) (i j : Alphabet g r) :
    ((Numerical.signs σ r).lift k l * M * (Numerical.signs σ r).lift k l) i j =
    (sign σ i.2.1 * sign σ j.2.1) • M i j := by
  simp only [Matrix.mul_apply,Numerical.lift_signs,ite_mul,zero_mul,mul_ite,mul_zero,
    sum_ite_eq',sum_ite_eq,mem_univ,if_true,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,
    smul_smul]
  rw [mul_comm (sign σ j.2.1)]

theorem pinch_average (M : Form k l g r) :
    pinchForm M = meanForm (fun σ => (Numerical.signs σ r).lift k l * M *
      (Numerical.signs σ r).lift k l) := by
  apply Matrix.ext
  intro i j
  rw [pinchForm,Matrix.of_apply,meanForm_apply]
  simp only [signs_conjugate,← sum_smul,sign_identity]
  by_cases h : i.2.1 = j.2.1 <;> simp [h]

end FourierSchur.HaarLoops

end
end

-- Haar Product Response
section

/-! # Bounding each summand of a differentiated quadrature string -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse.Pulse
open HaarLoops HaarTrace Collective
open scoped Classical
variable {g r k l : ℕ} (p : Pulse g r)

abbrev Index (g r : ℕ) := Bool × Mode g r

def letter (k l : ℕ) (i : Index g r) := X k l i.1 i.2

theorem commute_deriv (i j : Index g r) :
    Commute (derive (p.H k l) (letter k l i)) (letter k l j) := by
  rw [derive,letter,p.field_derivative,T',T]
  apply Commute.smul_left
  apply Commute.smul_left
  exact independent_map _ _

def product (k l : ℕ) {d : ℕ} (a : Fin d → Index g r) := Haar.ordered (fun i => letter k l (a i))

theorem derivative_summands [NeZero g] [NeZero r]
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (ha : ‖p.phase‖ ≤ 1)
    (d : ℕ) (a : Fin (d+1) → Index g r) (v : D k l g r) :
    ∃ w : Fin (d+1) → D k l g r,
      derive (p.H k l) (product k l a) v = ∑ i, w i ∧
      ∀ i, ‖w i‖ ≤ 3 * ((g*r:ℕ):ℝ) * ‖product k l (a ∘ i.succAbove) v‖ := by
  refine ⟨fun i => derive (p.H k l) (letter k l (a i)) (product k l (a ∘ i.succAbove) v),
    ?_,fun i => ?_⟩
  · rw [product,derive_term _ _ (p.commute_deriv (k:=k) (l:=l)),LinearMap.sum_apply]
    rfl
  · exact p.coordinate_bound hk hl ha (a i).1 (a i).2 _

end FourierSchur.HaarPulse.Pulse

end
end

-- Haar Pulse Growth
section

/-! # H.3. Symmetry on the common algebraic domain

The two orientations of every active mode form an adjoint pair. The
calculation takes place on arbitrary finite-occupation superpositions.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.HaarPulse
open Collective HaarQuadrature HaarLoops HaarTrace Haar Finset

variable {I : Type*} [DecidableEq I] [Fintype I]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {g r : ℕ}

theorem mode_sum (A : I → I → Op E) (q : Bool)
    (a : Mode g r → ℂ) (s t : Mode g r → I) :
    J (units g r A) (field r q a s t (fockMap E g r)) =
      ∑ m, (a m • applyPair (A (s m) (t m)) (entry r q false m) +
        star (a m) • applyPair (A (t m) (s m)) (entry r q true m)) := by
  simp only [J,field,mul_sum]
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  simp [units,mul_add,mul_ite,ite_and,sum_add_distrib,(product_map _ _).1]

omit [DecidableEq I] [Fintype I] in
theorem oriented_star [CompleteSpace E] (b : Bool) (A : I → I → Op E)
    (h : ∀ i j, star (A i j) = A j i) (i j : I) :
    star (oriented b A i j) = oriented b A j i := by
  unfold oriented
  split <;> simp only [Collective.dual,star_neg,h]

theorem moved_star [CompleteSpace E] {s : ℕ} (U : Haar.Group s) (A : Fin s → Fin s → Op E)
    (h : ∀ i j, star (A i j) = A j i) (i j : Fin s) :
    star (moved U A i j) = moved U A j i := by
  simp only [moved,conjugateBlock,star_sum,star_smul,star_star,h,smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [smul_comm]

theorem collective_star (k l : ℕ) (dual which : Bool) (i j : Letter g r) :
    star (collective k l g r dual which i j) = collective k l g r dual which j i :=
  oriented_star _ _ (HaarPair.sectors k l (2*(g*r)) (g*r) which).adjoint i j

theorem symmetrized {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (A B : ι → Module.End ℂ (Domain E g r))
    (h : ∀ i (x y : Domain E g r), inner ℂ x (B i y) = inner ℂ (A i x) y)
    (h' : ∀ i (x y : Domain E g r), inner ℂ x (A i y) = inner ℂ (B i x) y)
    (x y : Domain E g r) :
    inner ℂ ((∑ i, (z i • A i + star (z i) • B i)) x) y =
    inner ℂ x ((∑ i, (z i • A i + star (z i) • B i)) y) := by
  have ls (f : ι → Domain E g r) (w : Domain E g r) :
      inner ℂ (∑ i, f i) w = ∑ i, inner ℂ (f i) w := sum_inner (𝕜:=ℂ) univ f w
  have rs (f : ι → Domain E g r) (w : Domain E g r) :
      inner ℂ w (∑ i, f i) = ∑ i, inner ℂ w (f i) := inner_sum (𝕜:=ℂ) univ f w
  have la (u v w : Domain E g r) :
      inner ℂ (u+v) w = inner ℂ u w + inner ℂ v w := inner_add_left (𝕜:=ℂ) u v w
  have ra (u v w : Domain E g r) :
      inner ℂ u (v+w) = inner ℂ u v + inner ℂ u w := inner_add_right (𝕜:=ℂ) u v w
  have lm (u v : Domain E g r) (c : ℂ) :
      inner ℂ (c • u) v = star c * inner ℂ u v := inner_smul_left u v c
  have rm (u v : Domain E g r) (c : ℂ) :
      inner ℂ u (c • v) = c * inner ℂ u v := inner_smul_right u v c
  rw [LinearMap.sum_apply,LinearMap.sum_apply,ls,rs]
  apply sum_congr rfl
  intro i _
  simp only [LinearMap.add_apply,LinearMap.smul_apply,la,ra,lm,rm,h,h',star_star]
  exact add_comm _ _

namespace Pulse
variable (p : Pulse g r) (k l : ℕ)

theorem inBasis_star (i j : Letter g r) :
    star (p.inBasis k l i j) = p.inBasis k l j i :=
  moved_star p.change _ (collective_star k l p.dual p.which) i j

theorem H_expansion :
    p.H k l = ∑ m : Mode g r,
      (select p.array p.phase m • applyPair (p.inBasis k l (src m) (dst m))
        (entry r p.momentum false m) +
      star (select p.array p.phase m) • applyPair (p.inBasis k l (dst m) (src m))
        (entry r p.momentum true m)) := by
  rw [moving]
  exact mode_sum _ _ _ _ _

theorem H_symmetric : LinearMap.IsSymmetric (𝕜:=ℂ) (E:=D k l g r) (p.H k l) := by
  intro u v
  change inner ℂ (p.H k l u) v = inner ℂ u (p.H k l v)
  rw [H_expansion]
  refine symmetrized (E:=States k l g r) (select p.array p.phase)
    (fun m => applyPair (p.inBasis k l (src m) (dst m)) (entry r p.momentum false m))
    (fun m => applyPair (p.inBasis k l (dst m) (src m)) (entry r p.momentum true m)) ?_ ?_ u v
  · intro m x y
    have h := adjoint_pair (p.inBasis k l (src m) (dst m)) (entry r p.momentum false m) x y
    have e : star (entry (X:=Unit) r p.momentum false m) =
        entry r p.momentum true m := star_entry _ _ true _
    rw [p.inBasis_star,e] at h
    exact h
  · intro m x y
    have h := adjoint_pair (p.inBasis k l (dst m) (src m)) (entry r p.momentum true m) x y
    have e : star (entry (X:=Unit) r p.momentum true m) =
        entry r p.momentum false m := star_entry _ _ false _
    rw [p.inBasis_star,e] at h
    exact h

end Pulse
end FourierSchur.HaarPulse
end

/-! # H.3. The common occupation filtration

Each Cartesian occupation is bounded by n separately. The bound applies
to arbitrary entangled vectors, and every finite superposition belongs
to one of the levels.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.HaarPulse
open HaarLoops HaarTrace FockUnitary Finset
open scoped TensorProduct Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {g r : ℕ}

def cutoff (g r n : ℕ) : Fock.Op (Joint g r) :=
  Fock.project (fun z => ∀ i, z.2 i ≤ n)

theorem cutoff_mul {n m : ℕ} (h : n ≤ m) :
    cutoff g r m * cutoff g r n = cutoff g r n := by
  apply Fock.op_ext
  intro z
  rw [Fock.act_mul,cutoff,cutoff,Fock.project_basis]
  split
  · next hz => rw [Fock.project_basis,if_pos (fun i => (hz i).trans h)]
  · exact map_zero _

def level (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (g r n : ℕ) :
    Submodule ℂ (Domain E g r) := LinearMap.ker (fockMap E g r (cutoff g r n) - 1)

theorem mem_level (n : ℕ) (x : Domain E g r) :
    x ∈ level E g r n ↔ fockMap E g r (cutoff g r n) x = x := by
  rw [level,LinearMap.mem_ker,LinearMap.sub_apply,Module.End.one_apply,sub_eq_zero]

theorem level_mono : Monotone (level E g r) := by
  intro n m h x hx
  rw [mem_level] at hx ⊢
  have h' := congrArg (fockMap E g r) (cutoff_mul (g:=g) (r:=r) h)
  rw [map_mul] at h'
  calc
    _ = (fockMap E g r (cutoff g r m) * fockMap E g r (cutoff g r n)) x := by
      rw [Module.End.mul_apply,hx]
    _ = x := by rw [h',hx]

theorem fock_tmul (B : Fock.Op (Joint g r)) (x : E) (z : Fock.Vec (Joint g r)) :
    fockMap E g r B (x ⊗ₜ[ℂ] FockDomain.ontoDomain _ z) =
      x ⊗ₜ[ℂ] FockDomain.ontoDomain _ (Fock.act B z) := by
  change TensorProduct.map LinearMap.id (FockDomain.restrict B) _ = _
  rw [TensorProduct.map_tmul]
  simp only [FockDomain.restrict,LinearEquiv.conj_apply,LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,LinearMap.id_apply]

theorem cover_sum {x y : Domain E g r} (hx : ∃ n, x ∈ level E g r n)
    (hy : ∃ n, y ∈ level E g r n) : ∃ n, x + y ∈ level E g r n := by
  obtain ⟨n,hx⟩ := hx
  obtain ⟨m,hy⟩ := hy
  exact ⟨max n m,Submodule.add_mem _ (level_mono (le_max_left _ _) hx)
    (level_mono (le_max_right _ _) hy)⟩

theorem level_covers (v : Domain E g r) : ∃ n, v ∈ level E g r n := by
  induction v using TensorProduct.induction_on with
  | zero => exact ⟨0,Submodule.zero_mem _⟩
  | add x y hx hy => exact cover_sum hx hy
  | tmul x z =>
    obtain ⟨z,rfl⟩ := (FockDomain.ontoDomain _).surjective z
    induction z using Finsupp.induction_linear with
    | zero => exact ⟨0,by rw [map_zero,TensorProduct.tmul_zero]; exact Submodule.zero_mem _⟩
    | add u v hu hv =>
      rw [map_add,TensorProduct.tmul_add]
      exact cover_sum hu hv
    | single z c =>
      refine ⟨univ.sup z.2,?_⟩
      have hz : ∀ i, z.2 i ≤ univ.sup z.2 := fun i => le_sup (f:=z.2) (mem_univ i)
      rw [mem_level,fock_tmul,← Finsupp.smul_single_one]
      change x ⊗ₜ[ℂ] FockDomain.ontoDomain _ (Fock.act _ (c • Fock.basis z)) = _
      rw [map_smul,cutoff,Fock.project_basis,if_pos hz]
      rfl

def filtration (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (g r : ℕ) :
    Family (Domain E g r) := ⟨level E g r,level_mono,level_covers⟩

abbrev Pulse.family (k l g r : ℕ) := filtration (States k l g r) g r

theorem initial_mem (g r : ℕ) (x : E) :
    initial g r x ∈ (filtration E g r).level 0 := by
  change initial g r x ∈ level E g r 0
  rw [mem_level,initial,fock_tmul,cutoff,Fock.project_basis,if_pos]
  exact fun _ => le_rfl

end FourierSchur.HaarPulse
end

/-! # H.3. Square-root growth of the creation and annihilation operators

A diagonal square completes the truncated creation form to (n+1) times
the identity. The commutation relation then bounds the lowering form.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.HaarPulse
open HaarLoops HaarTrace FockUnitary Finset Oscillator
open scoped TensorProduct Classical Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {g r : ℕ}

def slack (i : Mode g r × Bool) (n : ℕ) : Fock.Op (HaarLoops.Joint g r) :=
  let f := Fock.columns (fun z : HaarLoops.Joint g r =>
    (↑(√((n:ℝ) - z.2 i)) : ℂ) • Fock.basis z)
  ⟨f,f,by
    intro x y
    unfold f
    rw [Fock.columns_basis,Fock.columns_basis]
    by_cases h : x = y
    · simp [h,Fock.basis]
    · simp [Fock.basis,h,Ne.symm h]⟩

theorem slack_act (i : Mode g r × Bool) (n : ℕ) (z : HaarLoops.Joint g r) :
    Fock.act (slack i n) (Fock.basis z) = (↑(√((n:ℝ) - z.2 i)) : ℂ) • Fock.basis z :=
  Fock.columns_basis _ _

theorem slack_star (i : Mode g r × Bool) (n : ℕ) : star (slack i n) = slack i n := by
  apply Fock.star_eq
  intro x y
  rw [slack_act,slack_act]
  by_cases h : x = y
  · simp [h,Fock.basis]
  · simp [Fock.basis,h,Ne.symm h]

theorem complete_square (i : Mode g r × Bool) (n : ℕ) :
    (star (create i) * create i + star (slack i n) * slack i n) * cutoff g r n =
    (↑((n:ℝ)+1) : ℂ) • cutoff g r n := by
  apply Fock.op_ext
  rintro ⟨x,z⟩
  rw [Fock.act_mul,Fock.act_smul,cutoff,Fock.project_basis]
  split
  · next hz =>
    have hi : (z i : ℝ) ≤ n := by exact_mod_cast (show z i ≤ n from hz i)
    have hu : up i z i = z i + 1 := by simp [up]
    rw [Fock.act_add,Fock.act_mul,Fock.act_mul,slack_star,
      create_basis,map_smul,annihilate_basis,hu,lower_up,slack_act,map_smul,slack_act]
    simp only [Nat.cast_add,Nat.cast_one,smul_smul,coeff_square (by positivity : 0 ≤ (z i:ℝ)+1),
      coeff_square (sub_nonneg.mpr hi),← add_smul,← Complex.ofReal_add]
    congr 2
    ring
  · rw [map_zero,smul_zero]

theorem support_raise (i : Mode g r × Bool) (n : ℕ) :
    cutoff g r (n+1) * create i * cutoff g r n = create i * cutoff g r n := by
  apply Fock.op_ext
  rintro ⟨x,z⟩
  simp only [Fock.act_mul]
  rw [cutoff,cutoff,Fock.project_basis]
  split
  · next hz =>
    rw [create_basis,map_smul,Fock.project_basis,if_pos]
    intro j
    change up i z j ≤ n+1
    by_cases h : j = i
    · subst j; simpa [up] using hz i
    · rw [up,Function.update_of_ne h]
      exact Nat.le_succ_of_le (hz j)
  · rw [map_zero,map_zero]

theorem support_lower (i : Mode g r × Bool) (n : ℕ) :
    cutoff g r (n+1) * star (create i) * cutoff g r n = star (create i) * cutoff g r n := by
  apply Fock.op_ext
  rintro ⟨x,z⟩
  simp only [Fock.act_mul]
  rw [cutoff,cutoff,Fock.project_basis]
  split
  · next hz =>
    rw [annihilate_basis,map_smul,Fock.project_basis,if_pos]
    intro j
    change down i z j ≤ n+1
    by_cases h : j = i
    · subst j
      rw [down,Function.update_self]
      exact (Nat.sub_le _ _).trans (Nat.le_succ_of_le (hz i))
    · rw [down,Function.update_of_ne h]
      exact Nat.le_succ_of_le (hz j)
  · rw [map_zero,map_zero]

theorem map_support {B : Fock.Op (HaarLoops.Joint g r)} {n : ℕ}
    (h : cutoff g r (n+1) * B * cutoff g r n = B * cutoff g r n)
    (x : Domain E g r) (hx : x ∈ level E g r n) :
    fockMap E g r B x ∈ level E g r (n+1) := by
  rw [mem_level] at hx ⊢
  have hh := DFunLike.congr_fun (congrArg (fockMap E g r) h) x
  simpa only [map_mul,Module.End.mul_apply,hx] using hh

theorem scalar_norm_form (x : E) : ‖x‖^2 = (inner ℂ x x).re :=
  norm_sq_eq_re_inner (𝕜:=ℂ) x

theorem add_re_form (x y z : E) (c : ℝ) (h : y + z = (c:ℂ) • x) :
    (inner ℂ x y).re + (inner ℂ x z).re = c * ‖x‖^2 := by
  have he : (inner ℂ x x).re = ‖x‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) x).symm
  rw [← Complex.add_re,← inner_add_right,h,inner_smul_right]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,he]

theorem add_self_re (x y : E) : (inner ℂ x y).re ≤ (inner ℂ x (y+x)).re := by
  rw [inner_add_right,Complex.add_re]
  exact le_add_of_nonneg_right (inner_self_nonneg (𝕜:=ℂ))

variable [CompleteSpace E]

theorem fock_adj (B : Fock.Op (HaarLoops.Joint g r)) (x y : Domain E g r) :
    inner ℂ (fockMap E g r B x) y = inner ℂ x (fockMap E g r (star B) y) := by
  have he (C : Fock.Op (HaarLoops.Joint g r)) :
      fockMap E g r C = applyPair (1 : Op E) C := by
    simpa only [map_one,one_mul] using (product_map (1 : Op E) C).1
  rw [he,he,← adjoint_pair,star_one]

theorem square_norm (B : Fock.Op (HaarLoops.Joint g r)) (x : Domain E g r) :
    ‖fockMap E g r B x‖^2 =
      (inner ℂ x (fockMap E g r (star B * B) x)).re := by
  rw [map_mul,Module.End.mul_apply,← fock_adj]
  have h := scalar_norm_form (E:=Domain E g r) (fockMap E g r B x)
  exact h

theorem creation_bound (i : Mode g r × Bool) {n : ℕ} (x : Domain E g r)
    (hx : x ∈ level E g r n) :
    ‖fockMap E g r (create i) x‖ ≤ √((n:ℝ)+1) * ‖x‖ := by
  have he := DFunLike.congr_fun (congrArg (fockMap E g r) (complete_square i n)) x
  rw [mem_level] at hx
  simp only [map_mul,map_smul,map_add,Module.End.mul_apply,LinearMap.add_apply,
    LinearMap.smul_apply,hx] at he
  have hs : ‖fockMap E g r (create i) x‖^2 + ‖fockMap E g r (slack i n) x‖^2 =
      ((n:ℝ)+1)*‖x‖^2 := by
    rw [square_norm,square_norm,map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply]
    exact add_re_form x _ _ ((n:ℝ)+1) he
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),← hs]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem annihilation_bound (i : Mode g r × Bool) {n : ℕ} (x : Domain E g r)
    (hx : x ∈ level E g r n) :
    ‖fockMap E g r (star (create i)) x‖ ≤ √((n:ℝ)+1) * ‖x‖ := by
  refine le_trans ?_ (creation_bound i x hx)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [square_norm,square_norm,star_star,canonical_relation,map_add,map_one,
    LinearMap.add_apply,Module.End.one_apply]
  exact add_self_re x (fockMap E g r (create i * star (create i)) x)

theorem create_ready (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (i : Mode g r × Bool) :
    (filtration E g r).Ready (fockMap E g r (create i)) := by
  refine ⟨⟨_,fock_adj _⟩,1,le_rfl,fun n x hx => ⟨map_support (support_raise i n) x hx,?_⟩⟩
  rw [one_mul]
  exact creation_bound i x hx

theorem annihilate_ready (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (i : Mode g r × Bool) :
    (filtration E g r).Ready (fockMap E g r (star (create i))) := by
  refine ⟨⟨_,fock_adj _⟩,1,le_rfl,fun n x hx => ⟨map_support (support_lower i n) x hx,?_⟩⟩
  rw [one_mul]
  exact annihilation_bound i x hx

end FourierSchur.HaarPulse
end

/-! # H.3. All pulse letters on one occupation filtration -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.HaarPulse
open HaarLoops HaarTrace FockUnitary Finset HaarQuadrature
open scoped TensorProduct Classical Real

attribute [local instance 9000] space_complete

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {g r : ℕ}

theorem ready_add {F : Family E} {A B : Module.End ℂ E}
    (hA : F.Ready A) (hB : F.Ready B) : F.Ready (A+B) := by
  obtain ⟨C,hC⟩ := hA.adjoint
  obtain ⟨D,hD⟩ := hB.adjoint
  obtain ⟨a,ha,ga⟩ := hA.growth
  obtain ⟨b,hb,gb⟩ := hB.growth
  refine ⟨⟨C+D,fun x y => ?_⟩,a+b,by linarith,fun n v hv => ?_⟩
  · rw [LinearMap.add_apply,LinearMap.add_apply,inner_add_left,inner_add_right,hC,hD]
  · obtain ⟨ma,ea⟩ := ga n v hv
    obtain ⟨mb,eb⟩ := gb n v hv
    rw [LinearMap.add_apply,add_mul,add_mul]
    exact ⟨Submodule.add_mem _ ma mb,(norm_add_le _ _).trans (add_le_add ea eb)⟩

theorem ready_zero (F : Family E) : F.Ready 0 := by
  refine ⟨⟨0,fun _ _ => by simp⟩,1,le_rfl,fun n v _ => ?_⟩
  rw [LinearMap.zero_apply,norm_zero]
  exact ⟨Submodule.zero_mem _,by positivity⟩

theorem ready_sum {F : Family E} {ι : Type} [Fintype ι] {A : ι → Module.End ℂ E}
    (h : ∀ i, F.Ready (A i)) : F.Ready (∑ i, A i) := by
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => rw [sum_empty]; exact ready_zero _
  | insert i s hi ih => rw [sum_insert hi]; exact ready_add (h i) ih

theorem data_preserves (A : Op E) {n : ℕ} (x : Domain E g r) (hx : x ∈ level E g r n) :
    dataMap E g r A x ∈ level E g r n := by
  rw [mem_level] at hx ⊢
  have h := DFunLike.congr_fun (independent_map A (cutoff g r n)).eq x
  rw [Module.End.mul_apply,Module.End.mul_apply,hx] at h
  exact h.symm

variable [CompleteSpace E]

theorem data_adjoint (g r : ℕ) (A : Op E) (x y : Domain E g r) :
    inner ℂ (dataMap E g r A x) y = inner ℂ x (dataMap E g r (star A) y) := by
  have he (C : Op E) : dataMap E g r C = applyPair C 1 := by
    simpa only [map_one,mul_one] using (product_map C (1 : Fock.Op (Joint g r))).1
  rw [he,he,← adjoint_pair,star_one]

theorem data_ready (g r : ℕ) (A : Op E) :
    (filtration E g r).Ready (dataMap E g r A) := by
  refine ⟨⟨_,data_adjoint g r A⟩,max 1 ‖A‖,le_max_left _ _,fun n x hx => ?_⟩
  refine ⟨level_mono (Nat.le_succ n) (data_preserves A x hx),?_⟩
  refine (map_bound _ _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hs : 1 ≤ √((n:ℝ)+1) := Real.one_le_sqrt.mpr (by simp)
  exact (le_max_right 1 ‖A‖).trans (le_mul_of_one_le_right (by positivity) hs)

theorem pair_ready (A : Op E) {B : Fock.Op (Joint g r)}
    (hB : (filtration E g r).Ready (fockMap E g r B)) :
    (filtration E g r).Ready (applyPair A B) := by
  obtain ⟨C,hC,h⟩ := hB.growth
  refine ⟨⟨_,fun x y => (adjoint_pair A B x y).symm⟩,max 1 ‖A‖ * C,
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) hC,fun n x hx => ?_⟩
  obtain ⟨hm,hn⟩ := h n x hx
  rw [← (product_map A B).1,Module.End.mul_apply]
  refine ⟨data_preserves A _ hm,?_⟩
  rw [mul_assoc _ C,mul_assoc (max 1 ‖A‖)]
  exact (map_bound _ _ _ _).trans (mul_le_mul (le_max_right _ _) hn
    (norm_nonneg _) (by positivity))

theorem Q_ready (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (q : Bool) (i : Mode g r × Bool) :
    (filtration E g r).Ready (fockMap E g r (Q q i)) := by
  rw [split_Q,low,map_add,map_smul,map_smul]
  exact ready_add ((create_ready E i).smul _) ((annihilate_ready E i).smul _)

theorem entry_ready (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (q b : Bool) (m : Mode g r) :
    (filtration E g r).Ready (fockMap E g r (entry r q b m)) := by
  rw [entry,map_smul,map_add,map_smul]
  exact (ready_add (Q_ready E q (m,false)) ((Q_ready E q (m,true)).smul _)).smul _

namespace Pulse
variable (p : Pulse g r) (k l : ℕ)

theorem T_ready (i j : Letter g r) : (family k l g r).Ready (p.T' k l i j) :=
  (data_ready g r (p.inBasis k l j i)).smul (r:ℂ)⁻¹

theorem X_ready (q : Bool) (m : Mode g r) : (family k l g r).Ready (X k l q m) :=
  entry_ready _ _ _ _

theorem Z_ready (i j : Letter g r) : (family k l g r).Ready (p.Z k l i j) := by
  unfold Z field
  apply ready_sum
  intro m
  apply ready_add
  · split
    · exact (entry_ready (States k l g r) _ false m).smul _
    · exact ready_zero _
  · split
    · exact (entry_ready (States k l g r) _ true m).smul _
    · exact ready_zero _

theorem H_ready : (family k l g r).Ready (p.H k l) := by
  rw [H_expansion]
  apply ready_sum
  intro m
  exact ready_add ((pair_ready _ (entry_ready _ _ false m)).smul _)
    ((pair_ready _ (entry_ready _ _ true m)).smul _)

end Pulse
end FourierSchur.HaarPulse
end

end

-- Haar Normal
section

/-! # Normalization of arbitrary nested, pinched matrix expressions

A retained pinch consumes one unpinched data occurrence. Consequently
there are at most two auxiliary identity markers per data occurrence,
even when either boundary lies inside a numerical string. The other
pinches are represented by finite averages of independent signs.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Classical Matrix.Norms.L2Operator
variable {g r k l n m a b c d u v : ℕ} {dual : Bool}
  {X Y : Form k l g r}

/-- Products generated by the allowed factors in (H.1). In the type
indices, d counts data and field factors and u counts the exposed data.
Numerical matrices do not contribute to either count. -/
inductive Product (dual : Bool) : ℕ → ℕ → Form k l g r → Prop where
  | numerical (A : Numerical g r) : Product dual 0 0 (A.lift k l)
  | data (w : Bool) : Product dual 1 1 (dataForm k l g r dual w)
  | field (q t h : Bool) : Product dual 1 0 (fieldForm k l g r q t h)
  | mul {d u n m : ℕ} {X Y : Form k l g r} :
      Product dual d u X → Product dual n m Y → Product dual (d+n) (u+m) (X*Y)
  | pinch {d u : ℕ} {X : Form k l g r} :
      Product dual d u X → u ≤ 1 → Product dual d 0 (pinchForm X)

/-- d ≥ b and the two-marker charge d + 2*(d-u) control the number
of expanded vertices. No constraint is placed on the numerical strings. -/
inductive Reduced (dual : Bool) : ℕ → ℕ → Form k l g r → Prop where
  | numerical (A : Numerical g r) : Reduced dual 0 0 (A.lift k l)
  | indexed {b c d u : ℕ} (A : Numerical g r) (P : OpenProduct b c g r u)
      (B : Numerical g r) (h : P.dual = dual) (hd : 0 < d) (hb : b ≤ d)
      (ht : b+c+2*u ≤ 3*d) :
      Reduced dual d u (A.lift k l * P.matrix k l 1 * B.lift k l)

inductive Normal (dual : Bool) (d u : ℕ) : Form k l g r → Prop where
  | base {X : Form k l g r} : Reduced dual d u X → Normal dual d u X
  | mean (F : Signs g → Form k l g r) : (∀ σ, Normal dual d u (F σ)) →
      Normal dual d u (meanForm F)

theorem Reduced.mul (hx : Reduced dual d u X) (hy : Reduced dual n m Y) :
    Reduced dual (d+n) (u+m) (X*Y) := by
  cases hx with
  | numerical A =>
    rw [zero_add,zero_add]
    cases hy with
    | numerical B =>
      rw [← Numerical.lift_append]
      exact .numerical _
    | indexed B P C hp hd hb ht =>
      rw [← mul_assoc (A.lift k l),← mul_assoc (A.lift k l),← Numerical.lift_append]
      exact .indexed _ P _ hp hd hb ht
  | indexed A P B hp hd hb ht =>
    cases hy with
    | numerical C =>
      rw [mul_assoc,← Numerical.lift_append]
      exact .indexed _ P _ hp hd hb ht
    | indexed C Q D hq hn ha hu =>
      have hh := hp.trans hq.symm
      have hi : (P.join Q (B.append C)).dual = dual := hp
      have hr : Reduced dual _ _ _ :=
        Reduced.indexed (k:=k) (l:=l) (d:=_+_) A (P.join Q (B.append C)) D hi
          (Nat.add_pos_left hd _) (Nat.add_le_add hb ha) (by omega)
      rw [OpenProduct.join_matrix _ _ _ hh,Numerical.lift_append] at hr
      simpa only [mul_assoc] using hr

theorem Normal.mul (hx : Normal dual d u X) (hy : Normal dual n m Y) :
    Normal dual (d+n) (u+m) (X*Y) := by
  induction hx with
  | mean F _ ih =>
    rw [meanForm_mul]
    exact .mean _ ih
  | base hx =>
    induction hy with
    | mean F _ ih =>
      rw [mul_meanForm]
      exact .mean _ ih
    | base hy => exact .base (hx.mul hy)

theorem Reduced.pin_one (hx : Reduced dual d 1 X) :
    Reduced dual d 0 (pinchForm X) := by
  cases hx with
  | indexed A P B hp hd hb ht =>
    let I := OpenProduct.identity g r dual
    have hi : I.dual = dual := rfl
    let Q := (I.join P A).join I B
    have he : Q.matrix k l 1 = A.lift k l * P.matrix k l 1 * B.lift k l := by
      dsimp only [Q]
      rw [OpenProduct.join_matrix _ _ _ (show (I.join P A).dual = I.dual from rfl),
        OpenProduct.join_matrix _ _ _ (hi.trans hp.symm)]
      simp only [I,OpenProduct.lone_identity,one_mul,mul_one]
    have hQ : Q.dual = dual := rfl
    let R := Q.pin (by decide)
    have hr := Reduced.indexed (k:=k) (l:=l) (d:=d) (Numerical.unit g r) R
      (Numerical.unit g r) (show R.dual = dual from hQ) hd (by omega) (by omega)
    simpa only [R,Numerical.lift_unit,one_mul,mul_one,OpenProduct.pin_matrix,he] using hr

theorem Normal.pin (hx : Normal dual d u X) (hu : u ≤ 1) :
    Normal dual d 0 (pinchForm X) := by
  induction hx with
  | mean F _ ih =>
    rw [pinch_meanForm]
    exact .mean _ ih
  | @base M hx =>
    rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl
    · rw [pinch_average]
      apply Normal.mean
      intro σ
      have hn : Reduced dual 0 0 ((Numerical.signs σ r).lift k l) := .numerical _
      simpa only [zero_add,add_zero] using Normal.base ((hn.mul hx).mul hn)
    · exact .base hx.pin_one

theorem Product.normalize (h : Product dual d u X) : Normal dual d u X := by
  induction h with
  | numerical A => exact .base (.numerical A)
  | data w =>
    have hp := Reduced.indexed (k:=k) (l:=l) (d:=1) (Numerical.unit g r)
      (OpenProduct.singleData g r dual w) (Numerical.unit g r) (dual:=dual)
      rfl (by decide) (by decide) (by decide)
    simpa only [Numerical.lift_unit,OpenProduct.lone_data,one_mul,mul_one] using Normal.base hp
  | field q t h =>
    have hp := Reduced.indexed (k:=k) (l:=l) (d:=1) (Numerical.unit g r)
      (OpenProduct.singleAux g r dual q t h false) (Numerical.unit g r) (dual:=dual)
      rfl (by decide) (by decide) (by decide)
    simpa only [Numerical.lift_unit,OpenProduct.lone_field,one_mul,mul_one] using Normal.base hp
  | mul _ _ ih ih' => exact ih.mul ih'
  | pinch _ hu ih => exact ih.pin hu

end FourierSchur.HaarLoops

end
end

-- Haar Crude Atoms
section

/-! # H.3. Scalar strings and both orientations of their commutators

Every bound below is passed to the common graph domain by closedness.
In particular the estimate applies to vectors outside the algebraic span.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.HaarPulse.Pulse
open HaarLoops HaarTrace FockUnitary HaarExpand Collective Finset
open scoped Classical

attribute [local instance 9000] space_complete

theorem graph_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (F : Family E)
    (P : F.poly) (C : ℝ) (h : ∀ x : E, ‖P.val x‖ ≤ C * ‖x‖) (x : F.V) :
    ‖F.lift P x‖ ≤ C * ‖x‖ := by
  change ‖(F.lift P x).val‖ ≤ C * ‖x.val‖
  rw [Family.lift_coe,← F.coords_one x]
  refine Family.on_graph (F.graph_coords x) (P:=fun w => ‖w P‖ ≤ C * ‖w 1‖)
    (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro y
  rw [Family.jet_apply,Family.jet_one,UniformSpace.Completion.norm_coe,
    UniformSpace.Completion.norm_coe]
  exact h y

variable {g r k l d : ℕ}

def coordOp (k l : ℕ) (a : Coordinate g r) : (family k l g r).poly :=
  (entry_ready (States k l g r) a.1 a.2.1 a.2.2).op

def physicalX (k l : ℕ) (a : Coordinate g r) :=
  (family k l g r).lift (coordOp k l a)

def chain (k l : ℕ) (a : Fin d → Coordinate g r) :=
  Haar.ordered (fun i => physicalX k l (a i))

def chainPoly (k l : ℕ) (a : Fin d → Coordinate g r) : (family k l g r).poly :=
  Haar.ordered (fun i => coordOp k l (a i))

theorem chain_cons (k l : ℕ) (a : Fin (d+1) → Coordinate g r) :
    chain k l a = physicalX k l (a 0) * chain k l (a ∘ Fin.succ) :=
  Haar.ordered_cons _

theorem chain_zero (k l : ℕ) (a : Fin 0 → Coordinate g r) : chain k l a = 1 := by
  simp [chain,Haar.ordered]

theorem chain_lift (k l : ℕ) (a : Fin d → Coordinate g r) :
    chain k l a = (family k l g r).lift (chainPoly k l a) := by
  induction d with
  | zero => simp [chain,Haar.ordered,chainPoly]
  | succ d ih =>
    have he : chainPoly k l a = coordOp k l (a 0) * chainPoly k l (a ∘ Fin.succ) :=
      Haar.ordered_cons _
    rw [chain_cons,ih,he,map_mul]
    rfl

theorem coord_val (k l : ℕ) (a : Coordinate g r) :
    (coordOp k l a).val = applyPair 1 (HaarQuadrature.entry r a.1 a.2.1 a.2.2) := by
  have he := (product_map (1 : Op (States k l g r)) (g:=g) (r:=r)
    (HaarQuadrature.entry r a.1 a.2.1 a.2.2)).1
  rw [map_one,one_mul] at he
  exact he

theorem chain_val (k l : ℕ) (a : Fin d → Coordinate g r) :
    (chainPoly k l a).val = fockMap (States k l g r) g r
      (HaarQuadrature.ordered r (fun i => (a i).1) (fun i => (a i).2.1)
        (fun i => (a i).2.2)) := by
  induction d with
  | zero => simp [chainPoly,Haar.ordered,HaarQuadrature.ordered]
  | succ d ih =>
    have he : chainPoly k l a = coordOp k l (a 0) * chainPoly k l (a ∘ Fin.succ) :=
      Haar.ordered_cons _
    rw [he,Subalgebra.coe_mul,ih,HaarQuadrature.ordered,HaarQuadrature.ordered,
      List.ofFn_succ,List.prod_cons,map_mul]
    rfl

theorem chain_initial (ψ : States k l g r) (a : Fin d → Coordinate g r) :
    chain k l a ((family k l g r).incl (initial g r ψ)) =
      (family k l g r).incl (string ψ d a) := by
  rw [chain_lift,Family.lift_incl,chain_val,string,← (product_map _ _).1,map_one,one_mul]

variable (p : Pulse g r)

def response (k l : ℕ) (a : Coordinate g r) : (family k l g r).poly :=
  derive (p.H_ready k l).op (coordOp k l a)

theorem response_val (k l : ℕ) (a : Coordinate g r) :
    (p.response k l a).val = (Complex.I * fieldCoeff p a.1 a.2.1 a.2.2.1) •
      p.T' k l (if a.2.1 then dst a.2.2 else src a.2.2)
        (if a.2.1 then src a.2.2 else dst a.2.2) := by
  change Complex.I • bracket (p.H k l) (coordOp k l a).val = _
  rw [coord_val,field_response,smul_smul]

theorem response_commutes (k l : ℕ) (a b : Coordinate g r) :
    Commute (p.response k l a) (coordOp k l b) := by
  apply Subtype.ext
  change (p.response k l a).val * (coordOp k l b).val =
    (coordOp k l b).val * (p.response k l a).val
  rw [response_val,T',T]
  apply Commute.smul_left
  apply Commute.smul_left
  exact independent_map _ _

theorem response_bound [NeZero g] [NeZero r]
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (ha : ‖p.phase‖ ≤ 1)
    (a : Coordinate g r) (x : (family k l g r).V) :
    ‖(family k l g r).lift (p.response k l a) x‖ ≤ 3*((g*r:ℕ):ℝ) * ‖x‖ := by
  apply graph_bound
  intro y
  rw [response_val,LinearMap.smul_apply,norm_smul_inner (H:=D k l g r)]
  rw [norm_mul,Complex.norm_I,one_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (fieldCoeff_bound p ha _ _ _)).trans
    (p.entry_bound hk hl _ _ _)

theorem switch_order {R : Type} [Ring R] [Algebra ℂ R] (A B : R) :
    B * ((-Complex.I) • A) - ((-Complex.I) • A) * B = Complex.I • (A * B - B * A) := by
  rw [mul_smul_comm,smul_mul_assoc,neg_smul,neg_smul,neg_sub_neg,smul_sub]

theorem chain_derivative (k l : ℕ) (a : Fin (d+1) → Coordinate g r) :
    chain k l a * ((-Complex.I) • (family k l g r).lift (p.H_ready k l).op) -
      ((-Complex.I) • (family k l g r).lift (p.H_ready k l).op) * chain k l a =
      ∑ i, (family k l g r).lift (p.response k l (a i)) * chain k l (a ∘ i.succAbove) := by
  have he : derive (p.H_ready k l).op (chainPoly k l a) =
      ∑ i, p.response k l (a i) * chainPoly k l (a ∘ i.succAbove) :=
    derive_term _ (coordOp k l) (p.response_commutes k l) d a
  have hh := congrArg (family k l g r).lift he
  simp only [derive,bracket,map_smul,map_sub,map_mul,map_sum,← chain_lift] at hh
  exact (switch_order _ _).trans hh

end FourierSchur.HaarPulse.Pulse

end
end

-- Haar All
section

/-! # Initial moments for the entire product grammar in Lemma H.1 -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Classical Matrix.Norms.L2Operator
variable {g r k l d m u : ℕ} {dual : Bool} {X : Form k l g r}

abbrev Total (k l g r : ℕ) (D : Design (g*r)) :=
  PiLp 2 (fun _ : Alphabet g r × Alphabet g r => OpenProduct.Seed k l g r D)

def evaluate (dual : Bool) (D : Design (g*r)) (ψ : States k l g r) (X : Form k l g r) :
    Total k l g r D :=
  WithLp.toLp 2 (fun ij => WithLp.toLp 2 (fun z =>
    X ij.1 ij.2 (OpenProduct.physical dual D ψ z)))

theorem evaluate_energy (dual : Bool) (D : Design (g*r)) (ψ : States k l g r)
    (X : Form k l g r) :
    ‖evaluate dual D ψ X‖ ^ 2 =
      ∑ i, ∑ j, ∑ z, ‖X i j (OpenProduct.physical dual D ψ z)‖ ^ 2 := by
  refine (PiLp.norm_sq_eq_of_L2 _ (evaluate dual D ψ X)).trans ?_
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    PiLp.norm_sq_eq_of_L2 _ ((evaluate dual D ψ X) (i,j))

theorem evaluate_numerical (dual : Bool) (D : Design (g*r)) (ψ : States k l g r)
    (hψ : ‖ψ‖ = 1) (A : Numerical g r) :
    ‖evaluate dual D ψ (A.lift k l)‖ ^ 2 ≤ 2 * ((g*r:ℕ):ℝ) := by
  rw [evaluate_energy]
  simpa only [Numerical.lift,Matrix.of_apply,LinearMap.smul_apply,Module.End.one_apply]
    using A.empty_estimate D dual ψ hψ

theorem sandwich_op {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℂ V]
    (A B : Matrix I I ℂ) (M : Matrix I I (Module.End ℂ V)) (x y : I) (v : V) :
    (Matrix.of (fun i j => A i j • (1 : Module.End ℂ V)) * M *
      Matrix.of (fun i j => B i j • (1 : Module.End ℂ V))) x y v =
      ∑ i, ∑ j, (A x i * B j y) • M i j v := by
  simp only [Matrix.mul_apply,Matrix.of_apply,LinearMap.sum_apply,Module.End.mul_apply,
    LinearMap.smul_apply,Module.End.one_apply,map_smul,smul_sum,smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (B j y)]

theorem evaluate_sandwich {b c : ℕ} (P : OpenProduct b c g r u)
    (A B : Numerical g r) (D : Design (g*r)) (ψ : States k l g r) :
    evaluate P.dual D ψ (A.lift k l * P.matrix k l 1 * B.lift k l) = P.E A B D ψ := by
  apply PiLp.ext
  rintro ⟨x,y⟩
  apply PiLp.ext
  intro z
  exact sandwich_op A.matrix B.matrix (P.matrix k l 1) x y
    (OpenProduct.physical P.dual D ψ z)

theorem evaluate_mean (dual : Bool) (D : Design (g*r)) (ψ : States k l g r)
    (F : Signs g → Form k l g r) :
    evaluate dual D ψ (meanForm F) =
    (Fintype.card (Signs g):ℂ)⁻¹ • ∑ σ, evaluate dual D ψ (F σ) := by
  apply PiLp.ext
  intro ij
  apply PiLp.ext
  intro z
  simp only [evaluate,PiLp.toLp_apply,WithLp.ofLp_smul,Pi.smul_apply,WithLp.ofLp_sum,Finset.sum_apply,meanForm_apply,
    LinearMap.smul_apply,LinearMap.sum_apply]

theorem mean_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {K : ℝ}
    (F : Signs g → E) (hK : 0 ≤ K) (h : ∀ σ, ‖F σ‖ ^ 2 ≤ K) :
    ‖(Fintype.card (Signs g):ℂ)⁻¹ • ∑ σ, F σ‖ ^ 2 ≤ K := by
  apply (Real.le_sqrt (by positivity) hK).mp
  rw [norm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀
    (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card (Signs g):ℝ))]
  apply (norm_sum_le _ _).trans
  have hh := sum_le_sum (s:=univ) (fun σ _ => (Real.le_sqrt (norm_nonneg _) hK).mpr (h σ))
  simpa using hh

theorem Product.h_one [NeZero g] [NeZero r] (h : Product dual d u X)
    (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 128*a ≤ C)
    {D : Design (g*r)} (hD : D.Good (4*m) (Real.exp (-(C*m*L))))
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    ‖evaluate dual D ψ X‖ ^ 2 ≤ 2 * ((g*r:ℕ):ℝ) * (48*d:ℝ)^(48*d) * (g:ℝ)^(2*u) := by
  have hn := h.normalize
  clear h
  induction hn with
  | mean F _ ih =>
    rw [evaluate_mean]
    exact mean_bound (E:=Total k l g r D) (fun σ => evaluate dual D ψ (F σ)) (by positivity) ih
  | base hx =>
    cases hx with
    | numerical A => simpa using evaluate_numerical dual D ψ hψ A
    | indexed A P B hp hd hb ht =>
      subst dual
      rw [evaluate_sandwich]
      exact P.h_one_padded A B D ψ hd hm hs hdm (by omega) hb le_rfl hk hl hL hlog hc hD hψ

end FourierSchur.HaarLoops

end
end

-- Haar Partial
section

/-! # Partial set permutations and projections on the alphabet of §7.1 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Classical Matrix.Norms.L2Operator
variable {g r k l d u : ℕ} {dual : Bool}

namespace Numerical

/-- Restricting a set permutation to any subset is allowed, including
both single blocks and the zero matrix. -/
def Partial (f : Fin 2 → Option (Fin 2)) : Prop :=
  ∀ i j k, f i = some k → f j = some k → i = j

theorem extend {f : Fin 2 → Option (Fin 2)} (h : Partial f) :
    ∃ p : Equiv.Perm (Fin 2), ∀ i j, f i = some j → p i = j := by
  by_cases hf : f 0 = some 0 ∨ f 1 = some 1
  · refine ⟨1,fun i j hij => ?_⟩
    change i = j
    fin_cases i <;> fin_cases j
    · rfl
    · rcases hf with hh|hh
      · exact Option.some.inj (hh.symm.trans hij)
      · exact h 0 1 1 hij hh
    · rcases hf with hh|hh
      · exact h 1 0 0 hij hh
      · exact Option.some.inj (hh.symm.trans hij)
    · rfl
  · refine ⟨Equiv.swap 0 1,fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j
    · exact (hf (.inl hij)).elim
    · exact Equiv.swap_apply_left _ _
    · exact Equiv.swap_apply_right _ _
    · exact (hf (.inr hij)).elim

def partialBlock (f : Fin 2 → Option (Fin 2)) (A : Fin 2 → Mat g) (B : Fin 2 → Mat r) :
    Matrix (Alphabet g r) (Alphabet g r) ℂ :=
  Matrix.of fun i j =>
    if f i.1 = some j.1 then A i.1 i.2.1 j.2.1 * B i.1 i.2.2 j.2.2 else 0

theorem realize {f : Fin 2 → Option (Fin 2)} (hf : Partial f)
    (A : Fin 2 → Mat g) (B : Fin 2 → Mat r)
    (ha : ∀ i j, f i = some j → IsContraction (A i))
    (hb : ∀ i j, f i = some j → IsContraction (B i)) :
    ∃ M : Numerical g r, M.matrix = partialBlock f A B := by
  obtain ⟨p,hp⟩ := extend hf
  have hz (s : ℕ) : IsContraction (0 : Mat s) := by
    intro v
    simpa [mix,energy] using energy_nonneg v
  let M : Numerical g r :=
    ⟨p,fun i => if f i = none then 0 else A i,fun i => if f i = none then 0 else B i,
      fun i => by
        cases hi : f i with
        | none => exact hz _
        | some j => exact ha i j hi,
      fun i => by
        cases hi : f i with
        | none => exact hz _
        | some j => exact hb i j hi⟩
  refine ⟨M,?_⟩
  apply Matrix.ext
  intro i j
  cases hi : f i.1 with
  | none => simp [partialBlock,M,matrix,hi]
  | some a => simp [partialBlock,M,matrix,hi,hp _ _ hi]

end Numerical

theorem Product.empty (dual : Bool) : Product dual 0 0 (1 : Form k l g r) := by
  rw [← Numerical.lift_unit]
  exact .numerical _

theorem Product.partial_block {f : Fin 2 → Option (Fin 2)} (hf : Numerical.Partial f)
    (A : Fin 2 → Mat g) (B : Fin 2 → Mat r)
    (ha : ∀ i j, f i = some j → IsContraction (A i))
    (hb : ∀ i j, f i = some j → IsContraction (B i)) :
    Product dual 0 0 (Matrix.of (fun i j => Numerical.partialBlock f A B i j • 1) : Form k l g r) := by
  obtain ⟨M,hM⟩ := Numerical.realize hf A B ha hb
  rw [← hM]
  exact .numerical M

def groupProjection (k l r : ℕ) (a : Fin g) : Form k l g r :=
  Matrix.diagonal fun i => if i.2.1 = a then 1 else 0

theorem pinch_projection (X : Form k l g r) :
    pinchForm X = ∑ a : Fin g, groupProjection k l r a * X * groupProjection k l r a := by
  apply Matrix.ext
  intro i j
  simp only [pinchForm,Matrix.of_apply,Matrix.sum_apply,groupProjection,Matrix.diagonal_mul,
    Matrix.mul_diagonal,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero]
  rw [sum_eq_single_of_mem j.2.1 (mem_univ _)]
  · simp
  · intro a _ h
    simp [Ne.symm h]

/-- Full alphabet coordinates of the two transposed data matrices. -/
def letterIndex (x : Alphabet g r) : Fin (2*(g*r)) :=
  finProdFinEquiv (x.1,finProdFinEquiv x.2)

theorem data_entry (dual w : Bool) (i j : Alphabet g r) :
    dataForm k l g r dual w i j =
      applyPair ((r:ℂ)⁻¹ • oriented (w && dual) (HaarPair.ops k l (2*(g*r)) (g*r) w)
        (letterIndex j) (letterIndex i)) 1 := by
  rw [dataForm,Matrix.of_apply,letter,rotated,Matrix.of_apply]
  have he := trivial_block (s:=g*r) (E:=Op (States k l g r))
    (block k l (g*r) r dual w i.1 j.1) (finProdFinEquiv i.2) (finProdFinEquiv j.2)
  erw [he]
  simp only [block,Matrix.of_apply,letters,Complex.ofReal_natCast]
  rfl

theorem field_entry (q h : Bool) (i j : Alphabet g r) :
    fieldForm k l g r q false h i j =
    if (i.1 = 1 ∧ j.1 = 0) ∧ i.2.1 = j.2.1 then
      applyPair 1 (if q then FockFields.momentumEntry r (h,j.2.1,i.2.2,j.2.2) else
        FockFields.positionEntry r (h,j.2.1,i.2.2,j.2.2)) else 0 := by
  simp [fieldForm,blockOK,oscillator,HaarQuadrature.actual,HaarQuadrature.mode]

end FourierSchur.HaarLoops

end
end

-- Haar All Trace
section

/-! # The adjoint and the complete norm–trace statement of Lemma H.1 -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Classical Matrix.Norms.L2Operator
variable {g r k l d m u : ℕ} {dual : Bool} {X Y Z W : Form k l g r}

attribute [local instance 9000] space_complete

/-- Adjoint on the invariant common domain. -/
def AdjointPair (X Y : Form k l g r) : Prop :=
  ∀ i j x y, inner ℂ x (Y i j y) = inner ℂ (X j i x) y

namespace AdjointPair

section
variable {I V T : Type*} [Fintype I] [Fintype T]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem scalar_inner (z : ℂ) (x y : V) :
    inner ℂ x (star z • y) = inner ℂ (z • x) y := by
  rw [inner_smul_left,inner_smul_right]
  rfl

theorem zero_inner (x y : V) : inner ℂ x 0 = inner ℂ 0 y := by simp

theorem sum_pair (f g : I → V) (x y : V)
    (h : ∀ i, inner ℂ x (f i) = inner ℂ (g i) y) :
    inner ℂ x (∑ i, f i) = inner ℂ (∑ i, g i) y := by
  rw [inner_sum,sum_inner]
  exact sum_congr rfl fun i _ => h i

theorem trace_inner (A B : I → I → V → V)
    (h : ∀ i j x y, inner ℂ x (B i j y) = inner ℂ (A j i x) y) (ψ : T → V) :
    (∑ i, ∑ j, ∑ z, ‖A i j (ψ z)‖ ^ 2) =
      (∑ z, inner ℂ (ψ z) (∑ j, ∑ i, B j i (A i j (ψ z)))).re := by
  simp only [inner_sum,h,Complex.re_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun i _ => norm_sq_eq_re_inner (𝕜:=ℂ) _

end

theorem numerical (A : Numerical g r) :
    AdjointPair (A.lift k l) (A.dagger.lift k l) := by
  intro i j x y
  simp [Numerical.lift,Numerical.dagger_matrix]
  exact scalar_inner (V:=Register k l g r) (A.matrix j i) x y

theorem data (dual w : Bool) :
    AdjointPair (dataForm k l g r dual w) (dataForm k l g r dual w) := by
  intro i j x y
  simp only [dataForm,Matrix.of_apply]
  have h := adjoint_pair (letter k l 1 dual w j i) (1 : Fock.Op (Joint g r)) x y
  rwa [← letter_star,star_one] at h

theorem field (q t h : Bool) :
    AdjointPair (fieldForm k l g r q t h) (fieldForm k l g r q (!t) h) := by
  intro i j x y
  have he : (blockOK false (!t) (i.1,j.1) ∧ i.2.1 = j.2.1) ↔
      (blockOK false t (j.1,i.1) ∧ j.2.1 = i.2.1) := by
    cases t <;> simp [blockOK,and_comm,eq_comm]
  simp only [fieldForm,Matrix.of_apply,he]
  by_cases hp : blockOK false t (j.1,i.1) ∧ j.2.1 = i.2.1
  · rw [if_pos hp,if_pos hp,oscillator_star _ _ _ _ _ hp.2]
    have hh := adjoint_pair (1 : Op (States k l g r)) (oscillator q t h j i) x y
    have hs : star (1 : Op (States k l g r)) = 1 := star_one (R:=Op (States k l g r))
    erw [hs] at hh
    exact hh
  · simp [hp]
    exact zero_inner (V:=Register k l g r) x y

theorem mul (hx : AdjointPair X Y) (hz : AdjointPair Z W) : AdjointPair (X*Z) (W*Y) := by
  intro i j x y
  simp only [Matrix.mul_apply,LinearMap.sum_apply,Module.End.mul_apply]
  exact sum_pair (I:=Alphabet g r) (V:=Register k l g r)
    (fun a => W i a (Y a j y)) (fun a => X j a (Z a i x)) x y
    (fun a => (hz i a x (Y a j y)).trans (hx a j (Z a i x) y))

theorem pinch (hx : AdjointPair X Y) : AdjointPair (pinchForm X) (pinchForm Y) := by
  intro i j x y
  by_cases h : i.2.1 = j.2.1
  · simp only [pinchForm,Matrix.of_apply,if_pos h,if_pos h.symm]
    exact hx _ _ _ _
  · simp [pinchForm,h,Ne.symm h]
    exact zero_inner (V:=Register k l g r) x y

theorem unique (h : AdjointPair X Y) (h' : AdjointPair X Z) : Y = Z := by
  apply Matrix.ext
  intro i j
  apply LinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [h,h']

end AdjointPair

theorem Product.has_adjoint (h : Product dual d u X) :
    ∃ Y, Product dual d u Y ∧ AdjointPair X Y := by
  induction h with
  | numerical A => exact ⟨_,.numerical A.dagger,.numerical A⟩
  | data w => exact ⟨_,.data w,.data _ _⟩
  | field q t b => exact ⟨_,.field q (!t) b,.field _ _ _⟩
  | @mul d u n m _ _ _ _ ih ih' =>
    obtain ⟨Y,hy,ha⟩ := ih
    obtain ⟨W,hw,hb⟩ := ih'
    exact ⟨_,by rw [Nat.add_comm d n,Nat.add_comm u m]; exact hw.mul hy,ha.mul hb⟩
  | pinch _ hu ih =>
    obtain ⟨Y,hy,ha⟩ := ih
    exact ⟨_,hy.pinch hu,ha.pinch⟩

theorem Product.adjoint (h : Product dual d u X) (hp : AdjointPair X Y) :
    Product dual d u Y := by
  obtain ⟨Z,hz,hz'⟩ := h.has_adjoint
  rwa [hp.unique hz']

theorem AdjointPair.evaluate_trace (hx : AdjointPair X Y)
    (dual : Bool) (D : Design (g*r)) (ψ : States k l g r) :
    ‖evaluate dual D ψ X‖ ^ 2 =
    (∑ z, inner ℂ (OpenProduct.physical dual D ψ z)
      (Matrix.trace (Y*X) (OpenProduct.physical dual D ψ z))).re := by
  rw [evaluate_energy]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,LinearMap.sum_apply,Module.End.mul_apply]
  exact trace_inner (I:=Alphabet g r) (V:=Register k l g r) (T:=Fin D.n)
    (fun i j x => X i j x) (fun i j x => Y i j x) (fun i j x y => hx i j x y)
    (OpenProduct.physical dual D ψ)

/-- Both the norm–trace equality and the estimate (H.1). The grammar
includes the empty matrix product through the numerical identity and is
closed under adjoints, unrestricted numerical factors and nested pinching. -/
theorem Product.h_one_trace [NeZero g] [NeZero r] (h : Product dual d u X)
    (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 128*a ≤ C)
    {D : Design (g*r)} (hD : D.Good (4*m) (Real.exp (-(C*m*L))))
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    ∃ Y, Product dual d u Y ∧ AdjointPair X Y ∧
      ‖evaluate dual D ψ X‖ ^ 2 = (∑ z, inner ℂ (OpenProduct.physical dual D ψ z)
        (Matrix.trace (Y*X) (OpenProduct.physical dual D ψ z))).re ∧
      (∑ z, inner ℂ (OpenProduct.physical dual D ψ z)
        (Matrix.trace (Y*X) (OpenProduct.physical dual D ψ z))).re ≤
        2 * ((g*r:ℕ):ℝ) * (48*d:ℝ)^(48*d) * (g:ℝ)^(2*u) := by
  obtain ⟨Y,hy,ha⟩ := h.has_adjoint
  refine ⟨Y,hy,ha,ha.evaluate_trace dual D ψ,?_⟩
  rw [← ha.evaluate_trace]
  exact h.h_one hm hs hdm hk hl hL hlog hc hD ψ hψ

end FourierSchur.HaarLoops

end
end

-- Haar All Weight
section

/-! # The weighted initial bound for arbitrary products and references -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Classical Matrix.Norms.L2Operator
variable {g r k l d m u : ℕ} {dual : Bool} {X : Form k l g r}

def evaluatedTrace (dual : Bool) (D : Design (g*r)) (ψ : States k l g r)
    (X : Form k l g r) : OpenProduct.Seed k l g r D :=
  ∑ i, evaluate dual D ψ X (i,i)

theorem evaluatedTrace_energy (dual : Bool) (D : Design (g*r)) (ψ : States k l g r)
    (X : Form k l g r) :
    ‖evaluatedTrace dual D ψ X‖ ^ 2 ≤ 2 * ((g*r:ℕ):ℝ) * ‖evaluate dual D ψ X‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 _ (evaluate dual D ψ X),Fintype.sum_prod_type]
  simpa only [evaluatedTrace,Alphabet,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_ofNat] using Moments.trace_energy (fun i j => evaluate dual D ψ X (i,j))

def fullRadius (m : ℕ) := (48*((m:ℝ)+1))^24

theorem full_radius_bound (h : d ≤ m+1) :
    (48*d:ℝ)^(48*d) ≤ (fullRadius m ^ d) ^ 2 := by
  rw [fullRadius,← pow_mul,← pow_mul,show 24*(d*2) = 48*d by omega]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)) _

variable [NeZero g] [NeZero r]

structure FullRegime (m : ℕ) (D : Design (g*r)) : Prop where
  hm : 1 ≤ m
  hs : 4*m ≤ g*r
  design : ∃ L a C : ℝ, 0 ≤ L ∧ Real.log ((g*r:ℕ):ℝ) ≤ a * L ∧ 128*a ≤ C ∧
    D.Good (4*m) (Real.exp (-(C*m*L)))

variable {D : Design (g*r)}

theorem Product.initial_weight (h : Product dual d u X) (hR : FullRegime m D)
    (hd : d ≤ m+1) (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    ‖evaluate dual D ψ X‖ ≤ Real.sqrt (2 * ((g*r:ℕ):ℝ)) * (fullRadius m ^ d * (g:ℝ)^u) ∧
    ‖evaluatedTrace dual D ψ X‖ ≤ 2 * ((g*r:ℕ):ℝ) * (fullRadius m ^ d * (g:ℝ)^u) := by
  obtain ⟨L,a,C,hL,hlog,hC,hD⟩ := hR.design
  have he : ‖evaluate dual D ψ X‖ ^ 2 ≤
      2 * ((g*r:ℕ):ℝ) * (fullRadius m ^ d * (g:ℝ)^u)^2 := by
    apply (h.h_one hR.hm hR.hs hd hk hl hL hlog hC hD ψ hψ).trans
    rw [mul_pow (fullRadius m ^ d) ((g:ℝ)^u),← pow_mul (g:ℝ),
      mul_assoc (2 * ((g*r:ℕ):ℝ)),show 2*u = u*2 by omega]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (full_radius_bound hd) (by positivity)) (by positivity)
  have hw : 0 ≤ fullRadius m := by unfold fullRadius; positivity
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact he
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq (2 * _),mul_assoc (2 * ((g*r:ℕ):ℝ))]
    exact (evaluatedTrace_energy dual D ψ X).trans (mul_le_mul_of_nonneg_left he (by positivity))

omit [NeZero g] [NeZero r] in
theorem evaluate_smul (dual : Bool) (D : Design (g*r)) (ψ : States k l g r)
    (X : Form k l g r) (z : ℂ) :
    evaluate dual D (z • ψ) X = z • evaluate dual D ψ X := by
  apply PiLp.ext
  intro ij
  apply PiLp.ext
  intro s
  have hs : retained D (z • ψ) s = z • retained D ψ s := smul_comm _ _ _
  change X ij.1 ij.2 (OpenProduct.physical dual D (z • ψ) s) =
    z • X ij.1 ij.2 (OpenProduct.physical dual D ψ s)
  rw [OpenProduct.physical,hs,map_smul]
  exact (X ij.1 ij.2).map_smul z (OpenProduct.physical dual D ψ s)

theorem zero_norm (V : Type*) [NormedAddCommGroup V] : ‖(0:V)‖ = 0 := by simp

theorem Product.reference_bound {I : Type*} [Fintype I] (h : Product dual d u X)
    (hR : FullRegime m D) (hd : d ≤ m+1) (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (ψ : I → States k l g r) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) :
    (∑ i, ‖evaluate dual D (ψ i) X‖ ^ 2) ≤
      2 * ((g*r:ℕ):ℝ) * (48*d:ℝ)^(48*d) * (g:ℝ)^(2*u) := by
  obtain ⟨L,a,C,hL,hlog,hC,hD⟩ := hR.design
  let K := 2 * ((g*r:ℕ):ℝ) * (48*d:ℝ)^(48*d) * (g:ℝ)^(2*u)
  calc
    _ ≤ ∑ i, ‖ψ i‖ ^ 2 * K := by
      apply sum_le_sum
      intro i _
      by_cases hi : ψ i = 0
      · have hz := evaluate_smul dual D (ψ i) X (0:ℂ)
        simp only [zero_smul] at hz
        rw [hi,hz,norm_zero]
        erw [zero_norm (Total k l g r D)]
        simp
      have hn : (‖ψ i‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hi
      let v := (‖ψ i‖:ℂ)⁻¹ • ψ i
      have hv : ‖v‖ = 1 := by
        unfold v
        rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
          abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)]
      have he : evaluate dual D (ψ i) X = (‖ψ i‖:ℂ) • evaluate dual D v X := by
        rw [← evaluate_smul,show (‖ψ i‖:ℂ) • v = ψ i from smul_inv_smul₀ hn _]
      rw [he,norm_smul_inner (H:=Total k l g r D),Complex.norm_real,Real.norm_eq_abs,abs_norm,mul_pow]
      exact mul_le_mul_of_nonneg_left (h.h_one hR.hm hR.hs hd hk hl hL hlog hC hD v hv)
        (sq_nonneg _)
    _ = _ := by rw [← sum_mul,hψ,one_mul]

end FourierSchur.HaarLoops

end
end

-- Haar Expand Atoms
section

/-! # Lemma 7.4. Pulse matrices in set, group and position coordinates -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarExpand
open HaarLoops HaarPulse
open scoped Classical
variable {k l g r : ℕ}

def ad (H : Module.End ℂ (Register k l g r)) (X : Form k l g r) : Form k l g r :=
  Matrix.of fun i j => Collective.bracket H (X i j)

def lift (k l : ℕ) (M : Letter g r → Letter g r → Module.End ℂ (Register k l g r)) :
    Form k l g r := Matrix.of fun i j => M (letterIndex i) (letterIndex j)

def U (k l : ℕ) (p : Pulse g r) : Form k l g r :=
  Matrix.of fun i j => p.change.val (letterIndex i) (letterIndex j) • 1

def V (k l : ℕ) (p : Pulse g r) : Form k l g r :=
  Matrix.of fun i j => star (p.change.val (letterIndex j) (letterIndex i)) • 1

def Z (k l : ℕ) (p : Pulse g r) := lift k l (p.Z k l)
def T' (k l : ℕ) (p : Pulse g r) := lift k l (p.T' k l)
def W (k l : ℕ) (p : Pulse g r) := lift k l (pullback p.change (p.Z k l))

def alphabet (g r : ℕ) : Alphabet g r ≃ Letter g r :=
  ((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv).trans finProdFinEquiv

theorem alphabet_apply (i : Alphabet g r) : alphabet g r i = letterIndex i := rfl

end FourierSchur.HaarExpand

end
end

-- Haar Action Eval
section

/-! # Seed evaluation as a linear map to the common column space -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.HaarAction
open HaarLoops FockUnitary Finset
open scoped Classical
variable {g r n k l : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

variable (incl : Register k l g r →ₗᵢ[ℂ] W) (dual : Bool) (D : Haar.Design (g*r))
  (ψ : States k l g r)

def L : Form k l g r →ₗ[ℂ] Space g r D.n W where
  toFun X := WithLp.toLp 2 fun h => WithLp.toLp 2 fun i =>
    incl (X i h.2 (OpenProduct.physical dual D ψ h.1))
  map_add' X Y := by
    apply PiLp.ext
    intro h
    apply PiLp.ext
    intro i
    simp only [Matrix.add_apply,LinearMap.add_apply,map_add,PiLp.add_apply]
  map_smul' z X := by
    apply PiLp.ext
    intro h
    apply PiLp.ext
    intro i
    simp only [Matrix.smul_apply,LinearMap.smul_apply,map_smul,
      PiLp.smul_apply,RingHom.id_apply]

theorem L_apply (X : Form k l g r) (h : Fin D.n × Alphabet g r) (i : Alphabet g r) :
    L incl dual D ψ X h i = incl (X i h.2 (OpenProduct.physical dual D ψ h.1)) := rfl

theorem norm_L (X : Form k l g r) : ‖L incl dual D ψ X‖ = ‖evaluate dual D ψ X‖ := by
  refine (sq_eq_sq₀ (norm_nonneg (L incl dual D ψ X)) (norm_nonneg (evaluate dual D ψ X))).mp ?_
  rw [norm_sq,Fintype.sum_prod_type,evaluate_energy]
  simp only [L_apply,LinearIsometry.norm_map]
  rw [sum_comm]
  conv_lhs =>
    enter [2,j]
    rw [sum_comm]
  rw [sum_comm]

theorem act_L (A : Mat g r W) (Y : Form k l g r)
    (hY : ∀ i j v, A i j (incl v) = incl (Y i j v)) (X : Form k l g r) :
    act D.n A (L incl dual D ψ X) = L incl dual D ψ (Y * X) := by
  apply PiLp.ext
  intro h
  apply PiLp.ext
  intro i
  simp only [act_entry,L_apply,hY,Matrix.mul_apply,LinearMap.sum_apply,
    Module.End.mul_apply]
  exact (map_sum incl.toLinearMap (fun j => Y i j (X j h.2
    (OpenProduct.physical dual D ψ h.1))) univ).symm

def trace (g r n : ℕ) (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] :
    Space g r n W →ₗ[ℂ] Multi (Fin n) W where
  toFun x := WithLp.toLp 2 fun z => ∑ i, x (z,i) i
  map_add' x y := by
    apply PiLp.ext
    intro z
    simp only [PiLp.add_apply,sum_add_distrib]
  map_smul' a x := by
    apply PiLp.ext
    intro z
    simp only [RingHom.id_apply,PiLp.smul_apply,smul_sum]

theorem trace_apply (x : Space g r n W) (z : Fin n) :
    trace g r n W x z = ∑ i, x (z,i) i := rfl

theorem trace_L (X : Form k l g r) (z : Fin D.n) :
    trace g r D.n W (L incl dual D ψ X) z = incl (evaluatedTrace dual D ψ X z) := by
  simp only [trace_apply,L_apply,evaluatedTrace,evaluate,WithLp.ofLp_sum,Finset.sum_apply,
    PiLp.toLp_apply]
  exact (map_sum incl.toLinearMap (fun i => X i i (OpenProduct.physical dual D ψ z)) univ).symm

theorem norm_trace (X : Form k l g r) :
    ‖trace g r D.n W (L incl dual D ψ X)‖ = ‖evaluatedTrace dual D ψ X‖ := by
  refine (sq_eq_sq₀ (norm_nonneg (trace g r D.n W (L incl dual D ψ X))) (norm_nonneg (evaluatedTrace dual D ψ X))).mp ?_
  rw [PiLp.norm_sq_eq_of_L2 _ (trace _ _ _ _ _),PiLp.norm_sq_eq_of_L2 _ (evaluatedTrace _ _ _ _)]
  exact sum_congr rfl fun z _ => by rw [trace_L,LinearIsometry.norm_map]

theorem trace_energy (x : Space g r n W) :
    ‖trace g r n W x‖^2 ≤ 2 * ((g*r:ℕ):ℝ) * ‖x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2 _ (trace _ _ _ _ _),norm_sq,Fintype.sum_prod_type,mul_sum]
  apply sum_le_sum
  intro z _
  rw [trace_apply]
  simpa only [Alphabet,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    using Moments.trace_energy (fun i j => x (z,i) j)

theorem trace_bound (x : Space g r n W) :
    ‖trace g r n W x‖ ≤ Real.sqrt (2 * ((g*r:ℕ):ℝ)) * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact trace_energy x

end FourierSchur.HaarAction

end
end
