import FourierSchur.Arithmetic.ModularOperations
import FourierSchur.Interactions.AlphabetTransport
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.Interactions.QueryCapacity
import FourierSchur.Interactions.PriceChecked
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.Interactions.ShareNarrow
import FourierSchur.SchurTransform.RefinementCircuit
import FourierSchur.Gaussian.Sign
import Mathlib.Logic.Equiv.Fin.Rotate
import FourierSchur.Interactions.NextBandFinish
import FourierSchur.AlphabetCircuits.ScheduleCutoff
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.Interactions.LedgerNarrow
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.Recursion.RecursionNodeBatch
import FourierSchur.TensorPowers.ControlledTransform
import Mathlib.Analysis.Real.Pi.Bounds
import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.AlphabetCircuits.GridSurround
import FourierSchur.Interactions.NextPrintGrid
import FourierSchur.Interactions.NextTracePlan
import FourierSchur.Interactions.LinkPlan
import FourierSchur.CircuitPrimitives.SmallQFTLog

-- Register Bus Program
section

/-! Explicit program certificates retain the actual profile, amplitude,
frequency and signed gain for every short interval. The list is in the
execution order of the circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.RegisterBus.Program
open QueryCoefficients QuerySegments Set NormedSpace

structure Segment (q : ℕ) where
  g : Fin q → Profile
  amp : Fin q → ℝ
  freq : ℝ
  gain : ℝ

variable {R : Type*} [CStarAlgebra R] {q n : ℕ} {ε : ℝ}

def Good (ε : ℝ) (s : Segment q) :=
  (∀ i, Valid (s.g i)) ∧ (∀ i, |s.amp i| ≤ 1) ∧ 0 ≤ s.freq ∧ |s.gain| ≤ ε

def signal (Z : Fin q → R) (s : Segment q) (t : ℝ) :=
  s.gain • ∑ i, (s.amp i * value (s.g i) t (s.freq*t)) • Z i

def word (L p : ℕ) (s : Segment q) :=
  QueryPulse.word L p s.g s.amp s.freq s.gain

def compile (L p : ℕ) (xs : List (Segment q)) := xs.flatMap (word L p)

inductive Run (Z : Fin q → R) (ε : ℝ) : List (Segment q) → R → Prop
| empty : Run Z ε [] 1
| one (s : Segment q) (V : ℝ → R) (hk : Good ε s) (h0 : V 0 = 1)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, V t ∈ unitary R)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt V (signal Z s t * V t) t) :
    Run Z ε [s] (V 1)
| join {u v : List (Segment q)} {U V : R} (hu : Run Z ε u U) (hv : Run Z ε v V) :
    Run Z ε (v++u) (U*V)

namespace Run
variable {Z : Fin q → R} {X W : R} {xs : List (Segment q)} {s : Segment q}

theorem uses (h : Run Z ε xs W) : Uses (Signal Z ε) xs.length W := by
  induction h with
  | empty => exact .empty
  | one s V hk h0 hu hd =>
    exact .one _ _ ⟨s.g,s.amp,s.freq,s.gain,hk.1,hk.2.1,hk.2.2.1,hk.2.2.2,fun _ => rfl⟩
      h0 hu hd
  | join _ _ ih ik =>
    rw [List.length_append,Nat.add_comm]
    exact ih.join ik

theorem good (h : Run Z ε xs W) : ∀ s ∈ xs, Good ε s := by
  induction h with
  | empty => simp
  | one _ _ hk _ _ _ => simpa using hk
  | join _ _ ih ik =>
    intro s hs
    exact (List.mem_append.mp hs).elim (ik _) (ih _)

theorem orbit {U : ℝ → R} (hk : Good ε s)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, U t ∈ unitary R)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt U (signal Z s t * U t) t) :
    Run Z ε [s] (U 1 * star (U 0)) := by
  have h0 := hu 0 ⟨le_rfl,zero_le_one⟩
  refine .one s (fun t => U t * star (U 0)) hk (Unitary.mul_star_self_of_mem h0)
    (fun t ht => (unitary R).mul_mem (hu t ht) (Unitary.star_mem h0)) ?_
  intro t ht
  simpa only [mul_assoc] using (hd t ht).mul_const (star (U 0))

theorem subdivision (U : ℕ → ℝ → R) (S : ℕ → Segment q)
    (hk : ∀ i < n, Good ε (S i))
    (hu : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, U i t ∈ unitary R)
    (hd : ∀ i < n, ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (U i) (signal Z (S i) t * U i t) t)
    (hc : ∀ i, U i 1 = U (i+1) 0) :
    Run Z ε ((List.range n).map S) (U n 0 * star (U 0 0)) := by
  induction n with
  | zero =>
    rw [Unitary.mul_star_self_of_mem (hu 0 0 ⟨le_rfl,zero_le_one⟩)]
    exact .empty
  | succ n ih =>
    have step := orbit (hk n (Nat.lt_succ_self _)) (hu n) (hd n (Nat.lt_succ_self _))
    have j := step.join (ih (fun i hi => hk i (Nat.lt_succ_of_lt hi))
      (fun i hi => hd i (Nat.lt_succ_of_lt hi)))
    rw [hc,mul_assoc,← mul_assoc (star (U n 0)),
      Unitary.star_mul_self_of_mem (hu n 0 ⟨le_rfl,zero_le_one⟩),one_mul] at j
    rw [List.range_succ,List.map_append,List.map_singleton]
    exact j

theorem constant (hX : star X = -X) (hg : Good ε s) (hs : ∀ t, signal Z s t = X) :
    Run Z ε [s] (exp X) := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ ℂ R
  have h0 : exp ((0:ℝ) • X) = 1 := by rw [zero_smul,exp_zero]
  have h1 : exp ((1:ℝ) • X) = exp X := by rw [one_smul]
  rw [← h1]
  refine .one _ (fun t : ℝ => exp (t • X)) hg h0 ?_ ?_
  · intro t _
    apply exp_mem_unitary_of_mem_skewAdjoint
    change star (t • X) = -(t • X)
    rw [star_smul,star_trivial,hX,smul_neg]
  · intro t _
    rw [hs]
    exact hasDerivAt_exp_smul_const' X t

theorem repeat_frame (hX : star X = -X) {r : ℝ} (hg : Good ε s)
    (hs : ∀ t, signal Z s t = r • X) (n : ℕ) :
    Run Z ε (List.replicate n s) (exp (((n:ℝ)*r) • X)) := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ ℂ R
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,zero_smul,exp_zero]
    exact .empty
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_smul,
      exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _),List.replicate_succ]
    exact ih.join (constant (by rw [star_smul,star_trivial,hX,smul_neg]) hg hs)

theorem frame (hn : 0 < n) (hX : star X = -X) {r : ℝ} (hg : Good ε s)
    (hs : ∀ t, signal Z s t = (r / n) • X) :
    Run Z ε (List.replicate n s) (exp (r • X)) := by
  simpa only [mul_div_cancel₀ _ (show (n : ℝ) ≠ 0 by positivity)] using repeat_frame hX hg hs n

end Run

def flat (a : Fin q → ℝ) (b : ℝ) : Segment q := ⟨fun _ => .constant,a,0,b⟩

theorem flat_good (a : Fin q → ℝ) (ha : ∀ i, |a i| ≤ 1) {b : ℝ} (hb : |b| ≤ ε) :
    Good ε (flat a b) := ⟨fun _ => trivial,ha,le_rfl,hb⟩

theorem flat_value (Z : Fin q → R) (a : Fin q → ℝ) (b t : ℝ) :
    signal Z (flat a b) t = b • ∑ i, a i • Z i := by
  simp only [signal,flat,value,mul_one]

end FourierSchur.RegisterBus.Program

end
end

-- Retained Registers Rounding
section

/-! # Lemma 6.1. A single angle grid works under every admissible rescaling -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.RetainedRegisters
open QueryPulse

open GridSymbol QueryCoefficients Pulse Duhamel DuhamelTangent Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q L p m : ℕ}
  {Y : Fin q → End E} {A Z ν s : ℝ}

open QueryPrecision

theorem grid_error {f : ℝ} (hf : |f| ≤ 1) (F : Flow Y)
    (h : DuhamelComparison.Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m))
    (w : Pulse.Word (Fin q)) (hw : ∀ a ∈ w, |a.2| ≤ 1) (B : ℝ) (v : E) (hv : ‖v‖ = 1) :
    ‖evolve F (quantize (bits B L) w) f v - evolve F w f v‖ ≤
      w.length * (Real.exp (Z*L) * (L:ℝ)^m * Real.exp (-B*L)) := by
  induction w generalizing v with
  | nil => simp [quantize,evolve]
  | cons x w ih =>
    obtain ⟨i,a⟩ := x
    let b := time (bits B L) a
    have ha : |a| ≤ 1 := hw _ List.mem_cons_self
    have ht := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      (F.P i (b*f) v) ((F.norm ..).trans hv)
    have hh : ‖F.P i (b*f) v - F.P i (a*f) v‖ ≤ Real.exp (Z*L) * (L:ℝ)^m * Real.exp (-B*L) :=
      by
        refine (one_lipschitz F h i v hv (a*f) (b*f)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [← sub_mul,abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) hf).trans
          ((time_error _ ha).trans (precision B L))
    simp only [quantize, List.map_cons, evolve, Module.End.mul_apply, List.length_cons,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (evolve F w f (F.P i (b*f) v)) _).trans
      (add_le_add ht ?_)
    rw [← map_sub,evolve_norm]
    exact hh

theorem common_grid {f : ℝ} (hf : |f| ≤ 1) (F : Flow Y)
    (h : DuhamelComparison.Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m))
    (w : Pulse.Word (Fin q)) (hw : ∀ a ∈ w, |a.2| ≤ 1)
    (d : ℕ) (hl : w.length ≤ L^d) (A : ℝ) (v : E) (hv : ‖v‖ = 1) :
    ‖evolve F (quantize (angleBits L d m A Z) w) f v - evolve F w f v‖ ≤
      Real.exp (-A*L) := by
  have hc : (w.length:ℝ) ≤ (L:ℝ)^d := by exact_mod_cast hl
  refine (grid_error hf F h w hw (A + Z + m + d) v hv).trans ?_
  refine (mul_le_mul (hc.trans (power_cost L d)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (power_cost L m) (Real.exp_pos _).le)
    (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

end FourierSchur.RetainedRegisters

end
end

-- Register Bus Finite
section

/-! Three arrays of finite-chart segments, including both endpoint corrections.
Their order and all coefficients are fixed by the mesh and the scale. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.RegisterBus.Program
open Set NormedSpace Filter Topology Connection ConnectionCommute QueryCoefficients
open QuerySegments (Mesh edge cutoff location logisticField logistic_derivative edge_left
  edge_right logistic_mem scale_bound strip_star regularized_value)

variable {R : Type*} [CStarAlgebra R] {X Y W : R} {T δ ε b : ℝ} {n q : ℕ}
  {Z : Fin (q+1) → R}

def finiteEntry (q n : ℕ) (T b : ℝ) : Segment (q+1) :=
  flat (fun i => if i=0 then 0 else 1) ((-T / n)*b)

def finiteExit (q n : ℕ) (T b : ℝ) : Segment (q+1) :=
  flat (fun i => if i=0 then 1 else 0) ((T / n)*b)

def finiteCell (q n : ℕ) (T b : ℝ) (i : ℕ) : Segment (q+1) :=
  ⟨fun j => .finite (decide (j ≠ 0)) (location T n i) (2*edge T/n),
    fun _ => 1,0,(2*edge T/n)*b⟩

def finitePlan (q n : ℕ) (T b : ℝ) :=
  List.replicate n (finiteEntry q n T b) ++
    ((List.range n).map (finiteCell q n T b) ++ List.replicate n (finiteExit q n T b))

theorem finite_length (q n : ℕ) (T b : ℝ) :
    (finitePlan q n T b).length = 3*n := by
  simp only [finitePlan,List.length_append,List.length_replicate,List.length_map,List.length_range]
  omega

theorem finite_good (h : Mesh T δ n) (hs : δ*|b| ≤ ε) (q i : ℕ) :
    Good ε (finiteCell q n T b i) :=
  ⟨fun _ => h.step.trans h.short,fun _ => abs_one.le,le_rfl,scale_bound h.step hs⟩

theorem finite_signal (hX : X = b • ∑ j : Fin q, Z j.succ) (hY : Y = b • Z 0)
    (T : ℝ) (n i : ℕ) (t : ℝ) :
    signal Z (finiteCell q n T b i) t = logisticField X Y (location T n i) (2*edge T/n) t := by
  symm
  simp only [signal,finiteCell,logisticField,hX,hY,Fin.sum_univ_succ,value,ne_eq,not_true_eq_false,
    decide_false,Fin.succ_ne_zero,not_false_eq_true,decide_true,Bool.false_eq_true,
    ite_false,ite_true,one_mul,← Finset.smul_sum]
  rw [add_comm,smul_add,smul_add,smul_comm _ b,smul_comm (1-_) b,← smul_smul _ b,← smul_smul _ b]

theorem finite_interior (h : Mesh T δ n) (hs : δ*|b| ≤ ε)
    (hX : X = b • ∑ j : Fin q, Z j.succ) (hY : Y = b • Z 0) {U : ℝ → R}
    (hu : ∀ x ∈ Ioo (0:ℝ) 1, U x ∈ unitary R)
    (hd : ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt U (phi X Y y * U y) y) :
    Run Z ε ((List.range n).map (finiteCell q n T b))
      (U (1-cutoff T) * star (U (cutoff T))) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast ne_of_gt h.nonzero
  have j := Run.subdivision (n:=n) (Z:=Z)
    (fun i t => U (logistic (location T n i + (2*edge T/n)*t)))
    (finiteCell q n T b)
    (fun i _ => finite_good h hs q i)
    (fun _ _ _ => hu _ (logistic_mem _))
    (fun i _ t _ => by rw [finite_signal hX hY]; exact logistic_derivative _ _ t hd)
    (fun i => by
      simp only [location,Nat.cast_succ]
      congr 2
      ring)
  have he : location T n n = edge T := by
    rw [location,div_mul_cancel₀ _ hn]
    ring
  have h₀ : location T n 0 = -edge T := by simp [location]
  simpa only [mul_zero,add_zero,he,h₀,edge_left h,edge_right h] using j

theorem finite (h : Mesh T δ n) (hs : δ*|b| ≤ ε)
    (hX : X = b • ∑ j : Fin q, Z j.succ) (hY : Y = b • Z 0) (hw : Phi X Y W) :
    ∃ V, Run Z ε (finitePlan q n T b) V ∧ ‖V-W‖ ≤ (2*‖Y‖+2*‖X‖) * cutoff T := by
  obtain ⟨hx,hy,_,U,h0,hd,hl⟩ := hw
  have hu := (show TwistSites.Solution X Y U from ⟨hx,hy,h0,hd⟩).unit
  refine ⟨_,?_,regularized_value ?_ hl h.cut⟩
  · have hg : |-T/n| ≤ δ := by simpa only [cutoff,Real.log_exp] using h.log_cut
    have hg' : |T/n| ≤ δ := by simpa only [neg_div,abs_neg] using hg
    have hv : Run Z ε (List.replicate n (finiteEntry q n T b))
        (exp (Real.log (cutoff T) • X)) := by
      refine Run.frame h.nonzero hx (flat_good _ (fun i => by split <;> norm_num)
        (scale_bound hg hs)) ?_
      intro t
      simp only [finiteEntry,flat_value,hX,Fin.sum_univ_succ,ite_true,Fin.succ_ne_zero,
        ite_false,zero_smul,zero_add,one_smul,smul_smul,cutoff,Real.log_exp]
    have hv' : Run Z ε (List.replicate n (finiteExit q n T b))
        (exp ((-Real.log (cutoff T)) • Y)) := by
      refine Run.frame h.nonzero hy (flat_good _ (fun i => by split <;> norm_num)
        (scale_bound hg' hs)) ?_
      intro t
      simp [finiteExit,flat_value,hY,smul_smul,cutoff]
    rw [transport,strip_star hx,stripped,← mul_assoc,mul_assoc _ (U _)]
    exact (hv'.join (finite_interior h hs hX hY hu hd)).join hv
  refine combine_limits ?_ (phi_finite X Y U hx hu hd)
    (phi_finite Y X (fun t => U (1-t)) hy ?_ (reflected_phi X Y U hd))
  · intro t ht
    exact stripped_unitary X U hx (hu t ⟨ht.1,by linarith [ht.2]⟩)
  · intro t ht
    exact hu (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩

end FourierSchur.RegisterBus.Program

end
end

-- Register Bus Split
section

/-! Four arrays for the oscillatory chart. The two central arrays form one
geometric progression of twice the mesh length. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.RegisterBus.Program
open Set NormedSpace Filter Topology Connection ConnectionCommute QueryCoefficients
open QuerySegments (Mesh cutoff start stretch oscillatory oscillatory_deriv sample
  interpolate average scale_bound strip_star regularized_value stretch_end)
open Transport (cis)
variable {R : Type*} [CStarAlgebra R] {B P Q W : R} {T δ ε b : ℝ} {n : ℕ}
  {Z : Fin 3 → R}

def splitEntry (n : ℕ) (T b : ℝ) : Segment 3 :=
  flat (fun i => if i=0 then 1 else 0) ((-T / n)*b)

def splitExit (n : ℕ) (T b : ℝ) : Segment 3 :=
  flat (fun _ => 1/3) ((-T / n)*b)

def splitCell (n : ℕ) (T b : ℝ) (i : ℕ) : Segment 3 :=
  ⟨fun j => .infinite (start T n i) (sample j) (stretch T n),
    fun _ => 1,start T n i*stretch T n,stretch T n*b⟩

def splitPlan (n : ℕ) (T b : ℝ) :=
  List.replicate n (splitEntry n T b) ++
    ((List.range (2*n)).map (splitCell n T b) ++ List.replicate n (splitExit n T b))

theorem split_length (n : ℕ) (T b : ℝ) :
    (splitPlan n T b).length = 4*n := by
  simp only [splitPlan,List.length_append,List.length_replicate,List.length_map,List.length_range]
  omega

theorem split_good (h : Mesh T δ n) (hs : δ*|b| ≤ ε) (i : ℕ) :
    Good ε (splitCell n T b i) := by
  have hd := h.stretch_bounds
  have hp : |stretch T n| ≤ δ := by rw [abs_of_nonneg hd.1]; exact hd.2
  exact ⟨fun _ => hp.trans h.short,fun _ => abs_one.le,
    mul_nonneg (h.start_pos i).le hd.1,scale_bound hp hs⟩

theorem split_signal (hZ : ∀ i, Infinity.field B P Q (sample i) = b • Z i)
    (T : ℝ) (n i : ℕ) (t : ℝ) :
    signal Z (splitCell n T b i) t = oscillatory B P Q (start T n i) (stretch T n) t := by
  symm
  simp only [signal,splitCell]
  rw [oscillatory,QuerySegments.interpolate,Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hZ,infinite_value,one_mul,smul_smul]
  congr 1
  ring

theorem split_interior (h : Mesh T δ n) (hs : δ*|b| ≤ ε)
    (hZ : ∀ i, Infinity.field B P Q (sample i) = b • Z i) {U : ℝ → R}
    (hu : ∀ x > 0, U x ∈ unitary R)
    (hd : ∀ y > 0, HasDerivAt U (twist B P Q y * U y) y) :
    Run Z ε ((List.range (2*n)).map (splitCell n T b))
      (U (cutoff T)⁻¹ * star (U (cutoff T))) := by
  have hd₀ := h.stretch_bounds.1
  have j := Run.subdivision (n:=2*n) (Z:=Z)
    (fun i t => U (start T n i * (1 + stretch T n*t)))
    (splitCell n T b)
    (fun i _ => split_good h hs i)
    (fun i t ht => hu _ (mul_pos (h.start_pos i) (by have := ht.1; positivity)))
    (fun i _ t ht => by
      rw [split_signal hZ]
      exact oscillatory_deriv (h.start_pos i) hd₀ ht.1 hd)
    (fun i => by simp only [start,mul_one,mul_zero,add_zero,pow_succ,mul_assoc])
  simpa only [start,mul_zero,add_zero,mul_one,pow_zero,stretch_end h] using j

theorem split_plan (h : Mesh T δ n) (hs : δ*|b| ≤ ε)
    (hZ : ∀ i, Infinity.field B P Q (sample i) = b • Z i) (hw : Split B P Q W) :
    ∃ V, Run Z ε (splitPlan n T b) V ∧ ‖V-W‖ ≤ twistCost B P Q * cutoff T := by
  obtain ⟨hb,hp,_,U,h0,hd,hl⟩ := hw
  have hq : star Q = -P := by
    have he := congrArg star hp
    rw [star_star,star_neg] at he
    rw [he,neg_neg]
  have hsum : star (B+P+Q) = -(B+P+Q) := by rw [star_add,star_add,hb,hp,hq]; abel
  have hu : ∀ x > 0, U x ∈ unitary R := propagator_unitary isOpen_Ioi isPreconnected_Ioi
    (fun t _ => twist_skew B P Q hb hp t) hd (by norm_num : (1:ℝ) ∈ Ioi (0:ℝ)) h0
  have hi := Infinity.infinite_endpoint B P Q U hb hu
    (fun t ht => by simpa only [twist,smul_mul_assoc] using hd t ht)
  refine ⟨_,?_,regularized_value ?_ hl h.cut⟩
  · have hg : |-T/n| ≤ δ := by simpa only [cutoff,Real.log_exp] using h.log_cut
    have hv : Run Z ε (List.replicate n (splitEntry n T b))
        (exp (Real.log (cutoff T) • (B+P+Q))) := by
      refine Run.frame h.nonzero hsum (flat_good _ (fun i => by split <;> norm_num)
        (scale_bound hg hs)) ?_
      intro t
      have he : B+P+Q = b • Z 0 := by simpa [sample,Infinity.field,cis] using hZ 0
      simp [splitEntry,flat_value,he,smul_smul,cutoff]
    have hv' : Run Z ε (List.replicate n (splitExit n T b))
        (exp (Real.log (cutoff T) • B)) := by
      refine Run.frame h.nonzero hb (flat_good _ (fun _ => by norm_num)
        (scale_bound hg hs)) ?_
      intro t
      have he : B = b • ∑ i, (1/3:ℝ) • Z i := by
        rw [average B P Q,Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hZ,smul_comm]
      simp only [splitExit,flat_value,he,smul_smul,cutoff,Real.log_exp]
    rw [transport,strip_star hsum,Infinity.framed,Infinity.frame,← mul_assoc,mul_assoc _ (U _)]
    exact (hv'.join (split_interior h hs hZ hu hd)).join hv
  refine combine_limits (C := ‖P‖ + ‖Q‖)
    (fun t ht => stripped_unitary (B+P+Q) U hsum (hu t ht.1)) ?_ hi
  refine stripped_limit _ _ hsum (by norm_num) (by positivity) (fun t ht => hu t ht.1) ?_
  intro t ht
  refine ⟨_,twist_remainder B P Q ht.1,?_⟩
  rw [show t⁻¹ • (B+P+Q) + (twist B P Q t - t⁻¹ • (B+P+Q)) = twist B P Q t by abel]
  exact hd _ ht.1

end FourierSchur.RegisterBus.Program

end
end

-- Retained Registers Product
section

/-! All legal clock labels can be treated at once in a finite product
C*-algebra. This synchronizes connection subdivision before a word is
chosen and never amounts to a separate physical program per value. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open Set Filter Connection ConnectionCommute
open scoped Topology
variable {J A : Type} [Fintype J] [CStarAlgebra A] {X Y W B P Q : J → A}

theorem exp_apply (x : J → A) (j : J) :
    (NormedSpace.exp x) j = NormedSpace.exp (x j) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (J → A) := .restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (Pi.evalAlgHom ℂ (fun _ : J => A) j) (continuous_apply j) x

omit [Fintype J] in
theorem joint_unit (h : ∀ j, W j ∈ unitary A) : W ∈ unitary (J → A) :=
  ⟨funext fun j => (h j).1,funext fun j => (h j).2⟩

omit [Fintype J] in
theorem eval_unit (h : W ∈ unitary (J → A)) (j : J) : W j ∈ unitary A :=
  ⟨congrFun h.1 j,congrFun h.2 j⟩

theorem joint_phi (h : ∀ j, Phi (X j) (Y j) (W j)) : Phi X Y W := by
  choose U hu hd hl using fun j => (h j).2.2.2
  refine ⟨funext fun j => (h j).1,funext fun j => (h j).2.1,
    joint_unit fun j => (h j).2.2.1,fun t j => U j t,funext hu,
    fun t ht => hasDerivAt_pi.mpr fun j => hd j t ht,?_⟩
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [transport,stripped,Pi.mul_apply,Pi.star_apply,exp_apply,Pi.smul_apply]
  exact hl j

theorem joint_split (h : ∀ j, Split (B j) (P j) (Q j) (W j)) : Split B P Q W := by
  choose U hu hd hl using fun j => (h j).2.2.2
  refine ⟨funext fun j => (h j).1,funext fun j => (h j).2.1,
    joint_unit fun j => (h j).2.2.1,fun t j => U j t,funext hu,
    fun t ht => hasDerivAt_pi.mpr fun j => hd j t ht,?_⟩
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [transport,stripped,Infinity.framed,Infinity.frame,Pi.mul_apply,Pi.star_apply,
    exp_apply,Pi.smul_apply,Pi.add_apply]
  exact hl j

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Segments
section

/-! Synchronization of the G.1 pulse formula. A single unrounded word
is selected before quantifying over the digital input. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QueryPulse QuerySegments QueryCoefficients Pulse Duhamel DuhamelTangent Set
variable {E U J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Fintype J] [CompleteSpace U]
    {q L p m n : ℕ} {Y : Fin q → End E} {A C : ℝ}
    {Z : Fin q → (U →L[ℂ] U)} {W : J → (U →L[ℂ] U)}
    {e : E →ₗᵢ[ℂ] U} {f : J → ℝ}

def batch (f : J → ℝ) (Z : Fin q → (U →L[ℂ] U)) (i : Fin q) (j : J) :=
  f j • Z i

omit [Fintype J] in
theorem speed (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z Y)
    (g : Fin q → Profile) (α : Fin q → ℝ) (ν s : ℝ) (j : J) (t : ℝ) (v : E) :
    ((s • ∑ i, (α i * value (g i) t (ν*t)) • batch f Z i) j) (e v) =
      e (((f j*s:ℝ):ℂ) • velocity Y g α ν t v) := by
  have he : ∀ i v, Z i (e v) = e (Y i v) := hr
  simp only [batch,Pi.smul_apply,Finset.sum_apply]
  have ha (c : Fin q → ℝ) : (∑ i, c i • (f j • Z i)) = f j • (∑ i, c i • Z i) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [ha,smul_smul,mul_comm s]
  simp only [velocity,← Complex.coe_smul,ContinuousLinearMap.sum_apply,
    LinearMap.sum_apply,map_sum,map_smul,ContinuousLinearMap.smul_apply,LinearMap.smul_apply,he]

variable [CompleteSpace E]

theorem analog (F : Flow Y) (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (h : DuhamelComparison.Uniform Y L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z Y) (hf : ∀ j, |f j| ≤ 1)
    (g : Fin q → Profile) (α : Fin q → ℝ) (ν s : ℝ)
    (hg : ∀ i, Valid (g i)) (ha : ∀ i, |α i| ≤ 1)
    (hν : 0 ≤ ν) (hs : |s| ≤ allowance L p m A C)
    {H V : ℝ → J → (U →L[ℂ] U)}
    (hi : ∀ t, H t = s • ∑ i, (α i * value (g i) t (ν*t)) • batch f Z i)
    (h0 : V 0 = 1) (hV : ∀ t ∈ Icc (0:ℝ) 1, V t ∈ unitary (J → (U →L[ℂ] U)))
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt V (H t * V t) t)
    (j : J) (v : E) (hv : ‖v‖ = 1) :
    ‖e (evolve F (QueryPulse.word L p g α ν s) (f j) v) - V 1 j (e v)‖ ≤
      Real.exp (-A*L) := by
  let ρ := Pi.evalAlgHom ℂ (fun _ : J => U →L[ℂ] U) j
  have hn : ∀ W ∈ unitary (J → (U →L[ℂ] U)), ∀ x : U, ‖ρ W x‖ = ‖x‖ :=
    fun _ hw x => ContinuousLinearMap.norm_map_of_mem_unitary (eval_unit hw j) x
  let y := fun t => pin e (ρ (V t) (e v))
  let B := fun t => ((f j*s:ℝ):ℂ) • velocity Y g α ν t
  have hi' : ∀ t ∈ Icc (0:ℝ) 1, ∀ v, ρ (H t) (e v) = e (B t v) := by
    intro t _ u
    rw [hi]
    exact speed (f:=f) hr g α ν s j t u
  obtain ⟨hy₀,he,hy⟩ := restricted_orbit ρ e (continuous_apply j) hn h0 hV hd hi' v
  have cy : ContinuousOn y (Icc 0 1) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have hy' : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt y ((f j*s) • velocity Y g α ν t (y t)) t := by
    intro t ht
    simpa only [B,LinearMap.smul_apply,Complex.coe_smul] using hy t ⟨ht.1,ht.2.le⟩
  have hs' : |f j*s| ≤ ((L:ℝ)^small p m A C)⁻¹ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf j)).trans hs
  have ep := (piece F hL hq g hg α ha hν hs' y cy hy' (by rw [show y 0 = _ from hy₀,hv]) h).2.2
  change y 0 = v at hy₀
  rw [hy₀,QueryPulse.word,evolve_scaled,one_mul] at ep
  change ‖_ - ρ (V 1) (e v)‖ ≤ _
  rw [← he 1 ⟨zero_le_one,le_rfl⟩,← map_sub,e.norm_map,QueryPulse.word,evolve_scaled]
  exact ep

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Program
section

/-! Bounds for the program before and after rounding. The same concrete
list of coefficient profiles works simultaneously for all signs and
clock labels, including the zero value. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QueryPulse QuerySegments QueryCoefficients Pulse Duhamel DuhamelTangent Set
open RegisterBus
open RegisterBus.Program (Segment Run)
variable {E U J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Fintype J] [CompleteSpace U]
    {q L p m n : ℕ} {Y : Fin q → End E} {A C : ℝ}
    {Z : Fin q → (U →L[ℂ] U)} {W : J → (U →L[ℂ] U)}
    {e : E →ₗᵢ[ℂ] U} {f : J → ℝ} {xs : List (Segment q)}

theorem precise (F : Flow Y) (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (h : DuhamelComparison.Uniform Y L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z Y) (hf : ∀ j, |f j| ≤ 1)
    (hu : Run (batch f Z) (allowance L p m A C) xs W) :
    let w := Program.compile L p xs
    w.map Prod.fst = pattern L p q xs.length ∧
    w.length ≤ xs.length * L^(expn p) ∧ (∀ a ∈ w, |a.2| ≤ 1) ∧
    ∀ j v, ‖v‖ = 1 →
      ‖e (evolve F w (f j) v) - W j (e v)‖ ≤ (xs.length:ℝ) * Real.exp (-A*L) := by
  induction hu with
  | empty => exact ⟨rfl,by simp [Program.compile],by simp [Program.compile],
      by simp [Program.compile,evolve]⟩
  | one s V hk h0 hV hd =>
    obtain ⟨hg,ha,hν,hs⟩ := hk
    have ht : |s.gain| ≤ ((L:ℝ)^small p m A C)⁻¹ := hs
    obtain ⟨hl,hw⟩ := word_bounds hL hq s.g hg s.amp ha hν ht
    simp only [Program.compile,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Program.word,List.length_cons,List.length_nil,zero_add,one_mul,Nat.cast_one]
    refine ⟨?_,hl,hw,?_⟩
    · simp only [pattern,List.replicate_one,List.flatten_cons,List.flatten_nil,List.append_nil]
      exact schedule L p _ _ _ _ _ _ _ _
    · exact analog F hL hq h hr hf s.g s.amp s.freq s.gain hg ha hν hs
        (H:=Program.signal (batch f Z) s) (fun _ => rfl) h0 hV hd
  | @join u v X V hx hV ih ik =>
    obtain ⟨hu,lu,au,eu⟩ := ih
    obtain ⟨hw,lw,aw,ew⟩ := ik
    have hc : Program.compile L p (v++u) =
        Program.compile L p v ++ Program.compile L p u := List.flatMap_append
    rw [hc,List.length_append]
    refine ⟨by rw [List.map_append,hw,hu,add_comm,pattern_add],?_,?_,?_⟩
    · rw [List.length_append,add_mul]
      exact Nat.add_le_add lw lu
    · intro a ha
      exact (List.mem_append.mp ha).elim (aw a) (au a)
    · intro j x hv
      rw [evolve_append,Module.End.mul_apply,Pi.mul_apply,mul_apply_eq_comp,
        add_comm v.length,Nat.cast_add,add_mul]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (X j (e (evolve F
          (Program.compile L p v) (f j) x))) _).trans
        (add_le_add (eu j _ ((evolve_norm ..).trans hv)) ?_)
      rw [← map_sub,ContinuousLinearMap.norm_map_of_mem_unitary (eval_unit hx.uses.unit j)]
      exact ew j x hv

theorem backwards (r : ℝ) (w : Pulse.Word (Fin q)) :
    reverseWord (scaled r w) = scaled r (reverseWord w) := by
  simp [reverseWord,DuhamelTangent.scaled,List.map_reverse,Function.comp_def]

theorem rounded (F : Flow Y) (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (h : DuhamelComparison.Uniform Y L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z Y) (hf : ∀ j, |f j| ≤ 1)
    (hu : Run (batch f Z) (allowance L p m (A+1) C) xs W)
    (hd : xs.length ≤ L^n) (ht : 2 * Nat.factorial (n+1) ≤ L) :
    let w := Program.compile L p xs
    w.map Prod.fst = pattern L p q xs.length ∧
    w.length ≤ L^(n + expn p) ∧ (∀ a ∈ w, |a.2| ≤ 1) ∧
    let z := quantize (angleBits L (n + expn p) m (A+1) C) w
    (∀ a ∈ z, |a.2| ≤ 1) ∧ (∀ a ∈ reverseWord z, |a.2| ≤ 1) ∧
    ∀ j v, ‖e (evolve F z (f j) v) - W j (e v)‖ ≤ Real.exp (-A*L) * ‖v‖ ∧
      ‖e (evolve F (reverseWord z) (f j) v) - star (W j) (e v)‖ ≤
        Real.exp (-A*L) * ‖v‖ := by
  obtain ⟨hw,hl,ha,he⟩ := precise F hL hq h hr hf hu
  let w := Program.compile L p xs
  have hw' : w.length ≤ L^(n + expn p) := by
    rw [pow_add]
    exact hl.trans (Nat.mul_le_mul_right _ hd)
  let z := quantize (angleBits L (n + expn p) m (A+1) C) w
  have hz : ∀ a ∈ z, |a.2| ≤ 1 := quantize_angles _ _ ha
  refine ⟨hw,hw',ha,hz,inverse_angles z hz,?_⟩
  intro j v
  have est : ∀ x : E, ‖x‖ = 1 →
      ‖e (evolve F (scaled (f j) z) 1 x) - W j (e x)‖ ≤ Real.exp (-A*L) := by
    intro x hx
    rw [evolve_scaled,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (e (evolve F w (f j) x)) _).trans ?_
    rw [← map_sub,e.norm_map]
    exact (add_le_add (common_grid (hf j) F h w ha _ hw' (A+1) x hx)
      (he j x hx)).trans (segment_tolerance hL hd ht A)
  have hb := forward_inverse (AlgHom.id ℂ (U →L[ℂ] U)) e
    (fun _ hu x => ContinuousLinearMap.norm_map_of_mem_unitary hu x)
    F (eval_unit hu.uses.unit j) (scaled (f j) z) est v
  simpa only [backwards,evolve_scaled,one_mul,AlgHom.id_apply] using hb

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Grid
section

/-! A polynomial bound for the common register word and its inverse,
including the endpoint tail of the connection. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QueryPulse QuerySegments Pulse Duhamel RegisterBus
open RegisterBus.Program (Segment Run)
variable {E U J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Fintype J] [CompleteSpace U]
    {q L p m n r : ℕ} {Y : Fin q → End E} {A C K : ℝ}
    {Z : Fin q → (U →L[ℂ] U)} {W V : J → (U →L[ℂ] U)}
    {e : E →ₗᵢ[ℂ] U} {f : J → ℝ} {xs : List (Segment q)}

def Grid (f : J → ℝ) (e : E →ₗᵢ[ℂ] U) {Y : Fin q → End E}
    (F : Flow Y) (L p m r n : ℕ) (A C : ℝ) (W : J → (U →L[ℂ] U))
    (w : Pulse.Word (Fin q)) : Prop :=
  w.map Prod.fst = pattern L p q (n * meshSize L p m r A C) ∧
  w.length ≤ L^lengthExponent p m r A C ∧ (∀ a ∈ w, |a.2| ≤ 1) ∧
  let z := quantize (angleBits L (lengthExponent p m r A C) m (A+1) C) w
  (∀ a ∈ z, |a.2| ≤ 1) ∧ (∀ a ∈ reverseWord z, |a.2| ≤ 1) ∧
  ∀ j v, ‖e (evolve F z (f j) v) - W j (e v)‖ ≤ 2 * Real.exp (-A*L) * ‖v‖ ∧
    ‖e (evolve F (reverseWord z) (f j) v) - star (W j) (e v)‖ ≤
      2 * Real.exp (-A*L) * ‖v‖

theorem finish (F : Flow Y) (hl : Parameters L p m r A C K) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (h : DuhamelComparison.Uniform Y L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z Y) (hf : ∀ j, |f j| ≤ 1)
    (hu : Run (batch f Z) (allowance L p m (A+1) C) xs V)
    (hn : n ≤ 4) (hd : xs.length = n * meshSize L p m r A C)
    (he : ‖V-W‖ ≤ Real.exp (-(A+1)*L)) :
    Grid f e F L p m r n A C W (Program.compile L p xs) := by
  have hb := hd.le.trans (count p m r A C hl.long hn)
  obtain ⟨hs,hw,ha,hz,hz',hy⟩ := rounded F hl.long hq h hr hf hu hb hl.tolerance
  refine ⟨hs.trans (by rw [hd]),hw,ha,hz,hz',fun j v => ?_⟩
  have h₁ : ‖V j-W j‖ ≤ Real.exp (-(A+1)*L) := (norm_le_pi_norm (V-W) j).trans he
  have h₂ : ‖star (V j) - star (W j)‖ ≤ Real.exp (-(A+1)*L) := by
    rw [← star_sub,norm_star]
    exact h₁
  exact ⟨residual h₁ v (hy j v).1,residual h₂ v (hy j v).2⟩

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Plan
section

/-! Explicit profile arrays and certified common-angle grids for (6.2)
and (6.3) with a coherent retained clock label. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QuerySegments Connection ConnectionCommute Pulse Duhamel RegisterBus
variable {E U J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Fintype J] [CompleteSpace U]
    {q L p m r : ℕ} {A C K b : ℝ} {X Y B P Q : J → (U →L[ℂ] U)}
    {W : J → (U →L[ℂ] U)} {e : E →ₗᵢ[ℂ] U} {f : J → ℝ}

def finiteWord (q L p m r : ℕ) (A C K b : ℝ) :=
  Program.compile L p
    (Program.finitePlan q (meshSize L p m r A C) (horizon L A K) b)

def splitWord (L p m r : ℕ) (A C K b : ℝ) :=
  Program.compile L p (Program.splitPlan (meshSize L p m r A C) (horizon L A K) b)

theorem finite_grid {Z : Fin (q+1) → (U →L[ℂ] U)} {G : Fin (q+1) → End E}
    (F : Flow G) (hl : Parameters L p m r A C K)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z G) (hf : ∀ j, |f j| ≤ 1)
    (hb : |b| ≤ (L:ℝ)^r) (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp (K*L))
    (hX : X = b • ∑ i : Fin q, batch f Z i.succ) (hY : Y = b • batch f Z 0)
    (hw : ∀ j, Phi (X j) (Y j) (W j)) :
    Grid f e F L p m r 3 A C W (finiteWord q L p m r A C K b) := by
  obtain ⟨V,hv,he⟩ := Program.finite (mesh p m r C hl.long hl.accuracy hl.tail hl.horizon)
    (scaled hl.long hb p m A C) hX hY (joint_phi hw)
  exact finish F hl hq hg hr hf hv (by decide) (Program.finite_length ..)
    (he.trans (tail_error ht A))

theorem split_grid {Z : Fin 3 → (U →L[ℂ] U)} {G : Fin 3 → End E}
    (F : Flow G) (hl : Parameters L p m r A C K)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform G L (Real.exp (C*L)) ((L:ℝ)^m))
    (hr : Realizes (AlgHom.id ℂ (U →L[ℂ] U)) e Z G) (hf : ∀ j, |f j| ≤ 1)
    (hb : |b| ≤ (L:ℝ)^r) (ht : twistCost B P Q ≤ Real.exp (K*L))
    (hZ : ∀ i, Infinity.field B P Q (sample i) = b • batch f Z i)
    (hw : ∀ j, Split (B j) (P j) (Q j) (W j)) :
    Grid f e F L p m r 4 A C W (splitWord L p m r A C K b) := by
  obtain ⟨V,hv,he⟩ := Program.split_plan (mesh p m r C hl.long hl.accuracy hl.tail hl.horizon)
    (scaled hl.long hb p m A C) hZ (joint_split hw)
  exact finish F hl (by simpa using hq) hg hr hf hv (by decide)
    (Program.split_length ..) (he.trans (tail_error ht A))

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Form
section

/-! Specialize the product estimate before instantiating generators. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QueryFlow QuerySegments QuerySegmentsFlow MixedConnection WordCasimir
open ConnectionCommute Connection
attribute [local instance 2500] InnerProductSpace.toNormedSpace

variable {J S : Type} [Fintype J] [Fintype S] [DecidableEq S]
    {k d q w L p r : ℕ} {C D A h : ℝ}
    {f : J → ℝ} {X Y B P Q W : J → HilbertConnection.Op (Space S (Fin d))}

theorem finite_form {T : Submodule ℂ (V k d)}
    (e : Sector T →ₗᵢ[ℂ] Space S (Fin d))
    (G : Fin (q+1) → Duhamel.End (Sector T)) (F : Duhamel.Flow G)
    (Z : Fin (q+1) → HilbertConnection.Op (Space S (Fin d)))
    (hd : Data k d w L p r C D A h)
    (hq : ((q+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform (E:=Sector T) G L
      (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (hr : Realizes (E:=Sector T) (U:=Space S (Fin d))
      (AlgHom.id ℂ (HilbertConnection.Op (Space S (Fin d)))) e Z G)
    (hf : ∀ j, |f j| ≤ 1)
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp ((1+12*C)*L))
    (hx : X = (-D*h) • ∑ i : Fin q, batch f Z i.succ)
    (hy : Y = (-D*h) • batch f Z 0)
    (hw : ∀ j, Phi (X j) (Y j) (W j)) :
    Grid (E:=Sector T) (U:=Space S (Fin d)) (Y:=G)
      f e F L p 9 r 3 A (5*C+1) W (finiteWord q L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by
  let _ := QueryFlow.complete T
  have hc := finite_grid (q:=q) (L:=L) (A:=A) (C:=5*C+1) (K:=1+12*C) (p:=p)
    (m:=9) (r:=r) (W:=W) (X:=X) (Y:=Y) (E:=Sector T) (U:=Space S (Fin d))
    (G:=G) (e:=e) (Z:=Z) (f:=f) (b:=-D*h)
    F hd.params hq hg hr hf hd.scale ht hx hy hw
  exact hc

theorem split_form {T : Submodule ℂ (V k d)}
    (e : Sector T →ₗᵢ[ℂ] Space S (Fin d))
    (G : Fin 3 → Duhamel.End (Sector T)) (F : Duhamel.Flow G)
    (Z : Fin 3 → HilbertConnection.Op (Space S (Fin d)))
    (hd : Data k d w L p r C D A h)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hg : DuhamelComparison.Uniform (E:=Sector T) G L
      (Real.exp ((5*C+1)*L)) ((L:ℝ)^9))
    (hr : Realizes (E:=Sector T) (U:=Space S (Fin d))
      (AlgHom.id ℂ (HilbertConnection.Op (Space S (Fin d)))) e Z G)
    (hf : ∀ j, |f j| ≤ 1)
    (ht : twistCost B P Q ≤ Real.exp ((1+12*C)*L))
    (hz : ∀ i, Infinity.field B P Q (sample i) = (-D*h) • batch f Z i)
    (hw : ∀ j, Split (B j) (P j) (Q j) (W j)) :
    Grid (E:=Sector T) (U:=Space S (Fin d)) (Y:=G)
      f e F L p 9 r 4 A (5*C+1) W (splitWord L p 9 r A (5*C+1) (1+12*C) (-D*h)) := by
  let _ := QueryFlow.complete T
  have hc := split_grid (L:=L) (A:=A) (C:=5*C+1) (K:=1+12*C) (p:=p)
    (m:=9) (r:=r) (W:=W) (B:=B) (P:=P) (Q:=Q) (E:=Sector T) (U:=Space S (Fin d))
    (G:=G) (e:=e) (Z:=Z) (f:=f) (b:=-D*h)
    F hd.params hq hg hr hf hd.scale ht hz hw
  exact hc

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Bit
section

/-! A single selected wire controls an entire physically billed pulse.
Its query list occurs once, independently of the number of labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model Control GridFlagAux SchurControl ShuffleLift
open QueryPhysical (Library Extended Billed)
open InteractionLayerLedger (Guard control)
open InteractionLayerPrice (Paid)
open SmallCycleControl (tagged)
variable {n N a B F g : ℕ} {X J : Type} [Fintype J] {H δ : ℝ}
  {lib : Library} {l : List ℕ} {τ : J → Bits a}

theorem wire (i : Fin a) {c : Circuit N} (hc : Billed (Extended lib) c g l) :
    ∃ d : Circuit (a+N), ∃ f ≤ 22*g, Billed (Extended (Guard lib)) d f l ∧
    ∀ (u : Bits a) (x : Space N),
      run d (tagged u x) = tagged u (if u i then run c x else x) := by
  let e := turn (flat a N)
  obtain ⟨d,f,hf,hd,ed⟩ := control hc
  refine ⟨place (promote e (bitLayout i)) d,f,hf,hd.place _,?_⟩
  intro u x
  apply (Model.split e).injective
  apply PiLp.ext
  intro v
  rw [promote_control e (bitLayout i) _ _ d ed,bitLayout_index]
  simp only [e,tagged,slot_block]
  by_cases hv : v = u
  · subst v
    simp
  · simp [hv]

def choose (τ : J → Bits a) (i : Fin a) (x y : X → J → Space n) (z : X) (j : J) :=
  if τ j i then y z j else x z j

theorem wire_error (ht : Function.Injective τ) (i : Fin a) (h : n ≤ N)
    {c : Circuit N} {d : Circuit (a+N)}
    (hw : ∀ (u : Bits a) (x : Space N),
      run d (tagged u x) = tagged u (if u i then run c x else x))
    (x y : J → Space n) (he : ∀ j, τ j i = true →
      ‖run c (ReachPad h (x j)) - ReachPad h (y j)‖ ≤ δ * ‖x j‖)
    (hδ : 0 ≤ δ) (hx : ‖store τ x‖ ≤ 1) :
    ‖run d (ReachPad (Nat.add_le_add_left h a) (store τ x)) -
      ReachPad (Nat.add_le_add_left h a)
        (store τ (fun j => if τ j i then y j else x j))‖ ≤ δ := by
  let err (j : J) := if τ j i then run c (ReachPad h (x j)) - ReachPad h (y j) else 0
  have eq : run d (ReachPad (Nat.add_le_add_left h a) (store τ x)) -
      ReachPad (Nat.add_le_add_left h a)
        (store τ (fun j => if τ j i then y j else x j)) = store τ err := by
    unfold store
    simp only [map_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Reach.pad_front h,Reach.pad_front h]
    unfold tagged at hw
    rw [hw]
    by_cases b : τ j i = true <;> simp [err,b]
  rw [eq]
  apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
  rw [energy τ ht]
  calc
    _ ≤ ∑ j, (δ * ‖x j‖)^2 := Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (by
        unfold err
        split
        · exact he j ‹_›
        · rw [norm_zero]; positivity) _
    _ = δ^2 * ‖store τ x‖^2 := by simp only [mul_pow,Finset.mul_sum,energy τ ht]
    _ ≤ δ^2 := mul_le_of_le_one_right (sq_nonneg _) (by simpa using pow_le_pow_left₀ (norm_nonneg _) hx 2)

def weight (x : Space n) : ℂ := (‖x‖ : ℂ)

theorem restore (x y : Space n) (h : ‖y‖ ≤ ‖x‖) :
    weight x • ((weight x)⁻¹ • y) = y := by
  by_cases hx : x = 0
  · subst x
    rw [norm_zero] at h
    rw [norm_le_zero_iff.mp h,smul_zero,smul_zero]
  · have hn : weight x ≠ 0 := by simp [weight,hx]
    rw [smul_smul,mul_inv_cancel₀ hn,one_smul]

theorem normalized (x : Space n) : ‖(weight x)⁻¹ • x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [norm_smul,norm_inv,weight,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem one (ht : Function.Injective τ) (i : Fin a) (x y : X → J → Space n)
    (hδ : 0 ≤ δ) (hx : ∀ z, ‖store τ (x z)‖ ≤ 1)
    (hy : ∀ z j, ‖y z j‖ ≤ ‖x z j‖)
    (hp : Paid lib (fun z : X × J => (weight (x z.1 z.2))⁻¹ • x z.1 z.2)
      (fun z => (weight (x z.1 z.2))⁻¹ • y z.1 z.2) B F H δ) :
    Paid (Guard lib) (fun z => store τ (x z))
      (fun z => store τ (choose τ i x y z)) (22*B) F H δ := by
  obtain ⟨N,h,_,hN,_,c,g,hg,l,hl,hm,hc,he⟩ := hp
  obtain ⟨d,f,hf,hd,hw⟩ := wire i hc
  refine ⟨_,Nat.add_le_add_left h _,Nat.add_le_add_left h _,by omega,by omega,
    d,f,by omega,l,hl,hm,hd,fun z => wire_error ht i h hw (x z) (y z) ?_ hδ (hx z)⟩
  intro j _
  have e := he (z,j)
  have hs := mul_le_mul_of_nonneg_left e (norm_nonneg (weight (x z j)))
  rw [← norm_smul,smul_sub,← map_smul,← map_smul,← map_smul,
    restore _ _ le_rfl,restore _ _ (hy z j),mul_comm] at hs
  simpa only [weight,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] using hs

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Regroup
section

/-! Equality of physically padded vectors under the two parenthesizations
of the same bit string. No implicit casts of kets. -/
set_option autoImplicit false
set_option maxHeartbeats 360000
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model InteractionLayerNext
open NandCompiler (ket join join_left join_right left right)
variable {a b c d n : ℕ}

def readAt (x : Bits a) (j : ℕ) := if h : j < a then x ⟨j,h⟩ else false

theorem read_join (x : Bits a) (y : Bits b) (i : ℕ) :
    readAt (join x y) i = if i < a then readAt x i else readAt y (i-a) := by
  by_cases h : i < a
  · rw [if_pos h,readAt,readAt,dif_pos (by omega),dif_pos h]
    exact join_left x y ⟨i,h⟩
  rw [if_neg h,readAt,readAt]
  by_cases hi : i < a+b
  · rw [dif_pos hi,dif_pos (by omega)]
    have e : (⟨i,hi⟩ : Fin (a+b)) = right a b ⟨i-a,by omega⟩ := by
      apply Fin.ext
      change i = a+(i-a)
      omega
    rw [e,join_right]
  rw [dif_neg hi,dif_neg (by omega)]

theorem regroup (s : Bits a) (x : Bits b) (y : Bits c) (z : Bits d)
    (h : ((a+b)+c)+d ≤ n) (h' : a+((b+c)+d) ≤ n) :
    ReachPad h (ket (join (join (join s x) y) z)) =
      ReachPad h' (ket (join s (join (join x y) z))) := by
  rw [ReachPad_ket,ReachPad_ket]
  congr 1
  funext j
  change readAt (join (join (join s x) y) z) j.val =
    readAt (join s (join (join x y) z)) j.val
  simp only [read_join]
  split_ifs <;> first | rfl | omega | congr 1; omega

end FourierSchur.RetainedRegisters

end
end

-- Register Bus Fire
section

/-! Indexed action of one band. The predicate remembers the enabled flag
and the exact numerical value encoded in both signed time fields. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.RegisterBus
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed
open InteractionLayerLedger.Comb (Band Dyadic rotations tree turnAt)
open InteractionLayerNext.BandTree (Complete)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {M k d : ℕ} {X : Type}

def Action (w m : ℕ) (s : Stage k d) (i : Fin s.q) (τ : ℝ) (x y : X → Full k d) :=
  ∃ (hi : ∀ j, Preserves (s.T w) (s.H j)) (ha : ∀ j, TransportAdjoint.Adj (s.H j) (s.H j))
      (t : W m) (_ : val t = τ) (_ : |val t| ≤ 1) (u : X → Sector (s.T w)),
    x = (fun a => embed (source k) (s.T w) (u a)) ∧
    y = (fun a => embed (source k) (s.T w) ((pulses s.H hi ha).P i (val t) (u a)))

def Turn (D w m : ℕ) (b : Bool) (e j : ℕ) (τ : ℝ) (x y : X → Full k d) :=
  ∃ z ∈ rotations k, ∃ hl : z.n ≤ 2^Nat.clog 2 k, z.Valid (QueryCapacity.zone k z.b) ∧
    z.b = b ∧ Dyadic z e ∧
    ∃ i : Fin (Nat.clog 2 k + 1), i.val = j ∧ Action w m (turnAt D d z hl) i τ x y

def Cut (D w m i : ℕ) (j : Fin 3) (τ : ℝ) (x y : X → Full k d) :=
  ∃ xs, QueryCutLevelRows.Cuts xs ∧ i < (Nat.clog 2 k+2)*Nat.clog 2 d ∧
    Complete (tree k) (Nat.clog 2 d) i xs ∧ Action w m (cut D xs) j τ x y

def Fired (D w m : ℕ) (b : Band M d) (on : Bool) (τ : ℝ) (x y : X → Full k d) :=
  if on then Nat.clog 2 k = b.1.val ∧
    match b.2 with
    | .inl (side,e,j) => Turn D w m side e.val j.val τ x y
    | .inr (i,j) => Cut D w m i.val j τ x y
  else x = y

variable {D w m : ℕ} {b : Band M d} {on : Bool} {τ : ℝ} {x y : X → Full k d}

theorem Action.norm {s : Stage k d} {i : Fin s.q} (h : Action w m s i τ x y) (a : X) :
    ‖y a‖ = ‖x a‖ := by
  rcases h with ⟨hi,ha,t,_,_,u,rfl,rfl⟩
  rw [LinearIsometry.norm_map,LinearIsometry.norm_map]
  exact (pulses s.H hi ha).norm i _ _

theorem Action.forget {s : Stage k d} {i : Fin s.q} (h : Action w m s i τ x y) :
    InteractionLayerLedger.Comb.Run w m s i x y := by
  rcases h with ⟨hi,ha,t,_,ht,u,hx,hy⟩
  exact ⟨hi,ha,t,ht,u,hx,hy⟩

theorem Fired.norm (h : Fired D w m b on τ x y) (a : X) : ‖y a‖ = ‖x a‖ := by
  unfold Fired at h
  split at h
  · obtain ⟨_,h⟩ := h
    split at h
    · rcases h with ⟨_,_,_,_,_,_,_,_,h⟩
      exact h.norm a
    · rcases h with ⟨_,_,_,_,h⟩
      exact h.norm a
  rw [h]

theorem Fired.forget (h : Fired D w m b on τ x y) :
    InteractionLayerNext.BandTree.Slot D w m b x y := by
  unfold Fired at h
  split at h
  · refine Or.inr ⟨h.1,?_⟩
    obtain ⟨_,h⟩ := h
    rcases b with ⟨_,⟨_,_,_⟩|⟨_,_⟩⟩
    · rcases h with ⟨z,hz,hl,hv,he,hd,i,hi,ha⟩
      exact ⟨z,hz,hl,hv,he,hd,i,hi,ha.forget⟩
    · rcases h with ⟨xs,hc,hi,hz,ha⟩
      exact ⟨xs,hc,hi,hz,ha.forget⟩
  exact Or.inl h

end FourierSchur.RegisterBus

end
end

-- Register Bus Rows
section

/-! Deterministic row positions. Both the side and dyadic scale are fixed
by the row number. Every cut row is timed at its own list index. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.InteractionLayerLedger.Comb
open Finset TwistTree TwistSites PrefixCoordinates QueryCapacity

variable {k n e : ℕ} {b : Bool} {xs : List (Site (Sites k))}

theorem row_count (xs : List (Site (Sites k))) (b : Bool) (n : ℕ) :
    (balance b xs n).length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => rw [balance,List.length_cons,ih]

theorem level_at (h : Chunks b xs e) (n i : ℕ) (hi : i < (balance b xs n).length) :
    (balance b xs n)[i].b = b ∧ Dyadic (balance b xs n)[i] (e+i) := by
  induction n generalizing xs e i with
  | zero => simp [balance] at hi
  | succ n ih =>
    cases i with
    | zero => exact ⟨(row_info b xs).2.1,h.dyadic⟩
    | succ i =>
      rw [balance,List.length_cons] at hi
      have he := ih h.next i (Nat.lt_of_succ_lt_succ hi)
      rw [show e+1+i = e+i.succ by omega] at he
      exact he

theorem arm_count (k : ℕ) (b : Bool) : (armRows k b).length = Nat.clog 2 k :=
  row_count _ _ _

theorem rotation_count (k : ℕ) : (rotations k).length = 2*Nat.clog 2 k := by
  rw [rotations,List.length_append,arm_count,arm_count,two_mul]

theorem arm_at (k : ℕ) (b : Bool) (i : ℕ) (hi : i < (armRows k b).length) :
    (armRows k b)[i].b = b ∧ Dyadic (armRows k b)[i] i := by
  have h := level_at (chunks_word k b) (Nat.clog 2 k) i hi
  rw [Nat.zero_add] at h
  exact h

theorem rotation_at (k i : ℕ) (hi : i < (rotations k).length) :
    let g := Nat.clog 2 k
    let z := (rotations k)[i]
    ∃ e < g, i = (finTwoEquiv.symm z.b).val*g+e ∧ Dyadic z e := by
  dsimp only
  have hi' := hi.trans_eq (rotation_count k)
  by_cases h : i < Nat.clog 2 k
  · have ha := h.trans_eq (arm_count k false).symm
    have he : (rotations k)[i] = (armRows k false)[i] := List.getElem_append_left ha
    obtain ⟨hb,hd⟩ := arm_at k false i ha
    rw [he]
    refine ⟨i,h,?_,hd⟩
    rw [hb,show (finTwoEquiv.symm false).val = 0 from rfl,zero_mul,zero_add]
  have ha : (armRows k false).length ≤ i := (arm_count _ _).trans_le (le_of_not_gt h)
  have hg : i-(armRows k false).length < (armRows k true).length := by
    rw [arm_count,arm_count]
    omega
  have he : (rotations k)[i] = (armRows k true)[i-(armRows k false).length] :=
    List.getElem_append_right ha

  obtain ⟨hb,hd⟩ := arm_at k true _ hg
  rw [he]
  refine ⟨_,hg.trans_eq (arm_count _ _),?_,hd⟩
  rw [hb,show (finTwoEquiv.symm true).val = 1 from rfl,one_mul,arm_count]
  omega

end FourierSchur.InteractionLayerLedger.Comb

namespace FourierSchur.InteractionLayerNext.BandTree
open InteractionLayerLedger.Comb (tree template rotations)
open QuerySegmentsAncestry
open Finset PrefixCoordinates TwistTree QueryCutLevel
open QueryCapacity (Rect Wire plan plan_length zone)
open QueryCutTemplate (Matches)
open TwoGroupsCoherent (canonical family)

theorem factor_at (k d : ℕ) [Nonempty (Fin d)] :
    ∃ (rs : List (QueryCapacity.Row (Sites k))) (rows : List (QueryCutLevel.Row (Sites k) d)),
      rs = rotations k ∧ rs.length = 2 * Nat.clog 2 k ∧
      (∀ r ∈ rs, r.n ≤ 2^Nat.clog 2 k ∧ r.Valid (zone k r.b)) ∧
      rows.length = (Nat.clog 2 k+2) * Nat.clog 2 d ∧
      (∀ row ∈ rows, ∃ n ≤ Nat.clog 2 d, Level n row) ∧ Later rows ∧
      (∀ i (hi : i < rows.length), Complete (tree k) (Nat.clog 2 d) i rows[i]) ∧
      ∀ h : ℝ, ∃ (ls : List (List (O k d))) (zs : List (List (Wire (Sites k) (Fin d)))),
        List.Forall₂ (QueryCapacity.Row.matches Prod.fst univ h) rs ls ∧
        List.Forall₂ (List.Forall₂ (Matches Prod.fst h)) rows zs ∧
        List.Forall₂ (QueryCut.Batch Prod.fst h univ univ) (plan (canonical d) (Nat.clog 2 k+2)) zs ∧
        (zs.map fun row => (row.map Prod.snd).prod).reverse.prod * ls.flatten.reverse.prod =
          op k d (family k d h) := by
  obtain ⟨s,rs,heqr,heqs,hv,ha,he,ht,_,hr,hs⟩ := template k (univ : Finset (Fin d))
  have hu : s.support = univ := (congrArg List.toFinset he).trans (comb_support k)
  have hx := (schedule_complete Prod.fst (canonical d) (TwoGroupsCoherent.tree d).1
    (TwoGroupsCoherent.tree d).2.1 hv ha (Nat.clog 2 k+2) ht).rows
  rw [hu] at hx
  obtain ⟨rows,hlev,hrows⟩ := hx
  simp only [Nat.zero_add,(TwoGroupsCoherent.tree d).2.2] at hlev
  have hlen : rows.length = (Nat.clog 2 k+2) * Nat.clog 2 d := by
    obtain ⟨zs,hm,hb,_⟩ := hrows 0
    rw [hm.length_eq,← hb.length_eq,plan_length,(TwoGroupsCoherent.tree d).2.2]
  refine ⟨rs,rows,heqr,heqr ▸ InteractionLayerLedger.Comb.rotation_count k,hr,hlen,?_,chronological (k := Nat.clog 2 d) hv (fun i hi => (hlev i hi).timed.2),?_,?_⟩
  · intro row hrow
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hrow
    have hd : 0 < Nat.clog 2 d := Nat.pos_of_ne_zero (by
      intro hz
      rw [hz,mul_zero] at hlen
      omega)
    exact ⟨_,(Nat.mod_lt i hd).le,(hlev i hi).level⟩
  · intro i hi
    rw [← heqs]
    exact hlev i hi
  · intro h
    obtain ⟨ls,hl,hm⟩ := hs h
    obtain ⟨zs,hz,hb,hp⟩ := hrows h
    refine ⟨ls,zs,hl,hz,hb,?_⟩
    rw [hp,family,TwoGroupsConclusion.S,(op k d).apply_symm_apply]
    exact hm.correct (canonical d) (comb_valid k)

end FourierSchur.InteractionLayerNext.BandTree

end
end

-- Retained Registers Digit
section

/-! Exact binary splitting of a single already-rounded pulse time.
The extra fractional places allow each bit slice to be exact, including
the negative endpoint. No digital input precision is charged per value. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model ElementaryFixed QueryFlow
open InteractionLayerNext.BandTree (Tick Chosen)
open QuerySegmentsRotation (source)
open QuerySegmentsLayer (Full)
open QuerySegmentsRows (Stage)
open TransportAdjoint (Adj)
variable {a m n d w : ℕ} {X J : Type} {D : ℝ}

def placeValue (i : Fin a) := ((2:ℝ)^i.val)⁻¹

def digit (t : W m) (i : Fin a) : W (m+a) :=
  BitVec.ofInt (2*(m+a)+4) (t.toInt * 2^(a-i.val))

theorem fraction (i : Fin a) : 0 ≤ placeValue i ∧ placeValue i ≤ 1 :=
  ⟨by unfold placeValue; positivity,
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ)))⟩

theorem digit_value {t : W m} (h : |val t| ≤ 1) (i : Fin a) :
    val (digit t i) = placeValue i * val t ∧ |val (digit t i)| ≤ 1 := by
  have ee : ((t.toInt * 2^(a-i.val) : ℤ):ℝ) / 2^(m+a) = placeValue i * val t := by
    push_cast
    unfold placeValue val
    have hp : (2:ℝ)^(m+a) = 2^i.val * 2^m * 2^(a-i.val) := by
      rw [← pow_add,← pow_add]
      congr 1
      omega
    rw [hp]
    field_simp
  have hb : |placeValue i * val t| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (fraction i).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (fraction i).2).trans h
  have he := val_int (p:=m+a) (x:=t.toInt * 2^(a-i.val))
    (by rw [ee]; exact hb.trans (by linarith [one_le_pow₀ (n:=m+a) (by norm_num : 1 ≤ (2:ℝ))]))
  rw [digit,he,ee]
  exact ⟨rfl,hb⟩

theorem pulse_add {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) (t u : ℝ) :
    pulse A t * pulse A u = pulse A (t+u) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have hc : Commute (t • A) (u • A) := by
    change _ * _ = _ * _
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_comm t u]
  have he : NormedSpace.exp (t • A) * NormedSpace.exp (u • A) =
      NormedSpace.exp ((t+u) • A) := by
    rw [add_smul,NormedSpace.exp_add_of_commute hc]
  exact congrArg ContinuousLinearMap.toLinearMap he

def frac (τ : J → Bits a) (j : J) (S : Finset (Fin a)) : ℝ :=
  ∑ i ∈ S, if τ j i then placeValue i else 0

attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

def ScaledTick (τ : J → Bits a) (D : ℝ) (w m : ℕ) (x y : X × J → Full n d) : Prop :=
  x = y ∨ ∃ (s : Stage n d) (_ : Chosen D s)
      (hi : ∀ i, Preserves (s.T w) (s.H i)) (ha : ∀ i, Adj (s.H i) (s.H i))
      (i : Fin s.q) (t : W m) (_ : |val t| ≤ 1) (u : X × J → Sector (s.T w)),
    x = (fun z => embed (source n) (s.T w) (u z)) ∧
    y = (fun z => embed (source n) (s.T w)
      ((pulses s.H hi ha).P i (frac τ z.2 Finset.univ * val t) (u z)))

theorem expand {τ : J → Bits a} {x y : X × J → Full n d}
    (h : ScaledTick τ D w m x y) :
    ∃ v : Finset (Fin a) → X × J → Full n d,
    v ∅ = x ∧ v Finset.univ = y ∧
    ∀ (S : Finset (Fin a)) (i : Fin a), i ∉ S →
      ∃ z, Tick D w (m+a) (v S) z ∧
      v (insert i S) = (fun b => if τ b.2 i then z b else v S b) := by
  rcases h with rfl|⟨s,hs,hi,ha,k,t,ht,u,rfl,rfl⟩
  · exact ⟨fun _ => x,rfl,rfl,fun _ _ _ => ⟨x,.inl rfl,by simp⟩⟩
  let f := pulses s.H hi ha
  let r := fun S (b : X × J) => f.P k (frac τ b.2 S * val t) (u b)
  refine ⟨fun S b => embed (source n) (s.T w) (r S b),?_,rfl,?_⟩
  · funext b
    simp only [r,frac,Finset.sum_empty,zero_mul,f.zero,Module.End.one_apply]
  intro S i hiS
  obtain ⟨he,hb⟩ := digit_value ht i
  refine ⟨_,.inr ⟨s,hs,hi,ha,k,digit t i,hb,r S,rfl,rfl⟩,?_⟩
  funext b
  cases hb : τ b.2 i <;> simp only [r,f,frac,Finset.sum_insert hiS,hb,if_true,
    if_false,Bool.false_eq_true,zero_add]
  rw [add_mul,he,pulses_apply,pulses_apply,pulses_apply,← Module.End.mul_apply,pulse_add]

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Scale
section

/-! The permitted magnitudes of h can occupy only a short initial
interval. A cyclic permutation of the wires removes the common zero
prefix, so the reference amplitude also meets the time bound. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model
variable {J : Type} {a : ℕ} {τ : J → Bits a}

def magnitude (τ : J → Bits a) (j : J) := frac τ j Finset.univ

theorem magnitude_pos (τ : J → Bits a) (j : J) : 0 ≤ magnitude τ j := by
  unfold magnitude frac
  exact Finset.sum_nonneg fun i _ => by split <;> [exact (fraction i).1; exact le_rfl]

theorem roll (j : J) (h : magnitude τ j < 1) :
    magnitude (fun z => τ z ∘ finRotate a) j = 2 * magnitude τ j := by
  cases a with
  | zero => simp [magnitude,frac]
  | succ a =>
    have h0 : τ j 0 ≠ true := by
      intro he
      have hle : (if τ j 0 then placeValue 0 else 0) ≤ magnitude τ j :=
        Finset.single_le_sum (f:=fun i => if τ j i then placeValue i else 0)
          (fun i _ => by split <;> [exact (fraction i).1;exact le_rfl]) (Finset.mem_univ _)
      simp [he,placeValue] at hle
      exact not_lt_of_ge hle h
    unfold magnitude frac
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (finRotate (a+1)) _ _ (fun i => ?_)
    obtain ⟨i,hi⟩ := i
    change (if τ j (finRotate (a+1) ⟨i,hi⟩) then placeValue (⟨i,hi⟩ : Fin (a+1)) else 0) = _
    by_cases hl : i < a
    · rw [finRotate_of_lt hl]
      split
      · unfold placeValue
        simp only [pow_succ]
        field_simp
      · simp
    · have ee : i = a := by omega
      subst i
      rw [finRotate_last']
      change (if τ j 0 then _ else _) = 2 * (if τ j 0 then _ else _)
      simp [h0]

theorem reference {q B : ℝ} {n : ℕ} (hq : 0 ≤ q) (hB : 0 < B)
    (hn : q ≤ 2^n * B) :
    ∃ (σ : Equiv.Perm (Fin a)) (u : ℝ), 0 < u ∧ u ≤ 1 ∧ q*u ≤ 2*B ∧
      ∀ (τ : J → Bits a), (∀ j, magnitude τ j ≤ 1) →
      (∀ j, q * magnitude τ j ≤ B) → ∀ j,
        magnitude (fun z => τ z ∘ σ) j ≤ 1 ∧
        u * magnitude (fun z => τ z ∘ σ) j = magnitude τ j := by
  induction n generalizing q with
  | zero =>
    rw [pow_zero,one_mul] at hn
    exact ⟨Equiv.refl _,1,zero_lt_one,le_rfl,by linarith,
      fun _ ha _ j => ⟨ha j,one_mul _⟩⟩
  | succ n ih =>
    by_cases ht : q ≤ 2*B
    · exact ⟨Equiv.refl _,1,zero_lt_one,le_rfl,by simpa using ht,
        fun _ ha _ j => ⟨ha j,one_mul _⟩⟩
    have hq' : q/2 ≤ 2^n * B := by rw [pow_succ] at hn; linarith
    obtain ⟨σ,u,hu,hu',he,hr⟩ := ih (show 0 ≤ q/2 by positivity) hq'
    refine ⟨σ.trans (finRotate a),u/2,by positivity,by linarith,by linarith,?_⟩
    intro τ _ hb j
    have hq'' : 0 < q := by linarith
    have hv (i : J) : magnitude τ i < 1/2 := by
      apply (mul_lt_mul_iff_right₀ hq'').mp
      linarith [hb i]
    have ee (i : J) := roll i ((hv i).trans (by norm_num : (1:ℝ)/2 < 1))
    obtain ⟨hp,hm⟩ := hr (fun z => τ z ∘ finRotate a)
      (fun i => by rw [ee]; linarith [hv i])
      (fun i => by rw [ee]; linarith [hb i]) j
    rw [ee] at hm
    refine ⟨hp,?_⟩
    change u/2 * magnitude (fun z => (τ z ∘ finRotate a) ∘ σ) j = _
    linarith

theorem perm_inj (hτ : Function.Injective τ) (σ : Equiv.Perm (Fin a)) :
    Function.Injective (fun z => τ z ∘ σ) := by
  intro j k h
  apply hτ
  funext i
  obtain ⟨x,rfl⟩ := σ.surjective i
  exact congrFun h x

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Row
section

/-! A single concrete register word, with both directions available,
feeds the bitwise execution relation for all digital labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation
open InteractionLayerLedger (Path)
open InteractionLayerNext.BandTree (Chosen)
open QueryFlow QueryPulse QuerySegments Duhamel
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {X J : Type} {a m n k d w L p r : ℕ} {D A C : ℝ}
    {τ : J → Bits a}

def clock (τ : J → Bits a) (j : J) := frac τ j Finset.univ

theorem tick_script (τ : J → Bits a) (s : Stage k d) (hs : Chosen D s)
    (hi : ∀ i, Preserves (s.T w) (s.H i)) (ha : ∀ i, TransportAdjoint.Adj (s.H i) (s.H i))
    (z : RegisterWord s.q m) (hz : ∀ a ∈ decode z, |a.2| ≤ 1)
    (u : X × J → Sector (s.T w)) :
    Path (ScaledTick τ D w m) z.length (fun a => embed (source k) (s.T w) (u a))
      (fun a => embed (source k) (s.T w)
        (evolve (pulses s.H hi ha) (decode z) (clock τ a.2) (u a))) := by
  induction z generalizing u with
  | nil => rfl
  | cons b z ih =>
    obtain ⟨i,t⟩ := b
    simp only [decode,List.map_cons] at hz
    have ht : |ElementaryFixed.val t| ≤ 1 := hz _ List.mem_cons_self
    have h := ih (fun _ h => hz _ (List.mem_cons_of_mem _ h))
      (fun a => (pulses s.H hi ha).P i (clock τ a.2 * ElementaryFixed.val t) (u a))
    simp only [decode,List.map_cons,evolve,mul_comm (ElementaryFixed.val t),
      Module.End.mul_apply,List.length_cons]
    exact ⟨_,.inr ⟨s,hs,hi,ha,i,t,ht,u,rfl,rfl⟩,h⟩

def ClockRow (τ : J → Bits a) (D : ℝ) (w m n : ℕ) (ε : ℝ)
    (x y : X × J → Full k d) : Prop :=
  ∃ z, Path (ScaledTick τ D w m) n x z ∧
    (∀ a, ‖z a - y a‖ ≤ ε * ‖x a‖) ∧ ∀ a, ‖y a‖ = ‖x a‖

def Ready (τ : J → Bits a) (w L p r : ℕ) (A C : ℝ)
    (s : Stage k d) (T : J → Full k d →L[ℂ] Full k d) : Prop :=
  (∀ j, T j ∈ unitary (Full k d →L[ℂ] Full k d)) ∧
  ∃ (hi : ∀ i, Preserves (s.T w) (s.H i)) (ha : ∀ i, TransportAdjoint.Adj (s.H i) (s.H i))
    (z : Pulse.Word (Fin s.q)),
    Grid (E:=Sector (s.T w)) (U:=Full k d) (Y:=QueryFlow.Y s.H hi)
      (clock τ) (embed (source k) (s.T w)) (pulses s.H hi ha)
      L p 9 r s.g A (5*C+1) T z

theorem actual_row (s : Stage k d) (hs : Chosen D s)
    {T : J → Full k d →L[ℂ] Full k d} (hw : Ready τ w L p r (A+1) C s T)
    (v : X × J → Full k d) (hv : ∀ a, ∃ u, embed (source k) (s.T w) u = v a) :
    ClockRow τ D w (QuerySegmentsLayer.bits L p r A C) (L^exponent p r A C)
      (2*Real.exp (-(A+1)*L)) v (fun a => T a.2 (v a)) := by
  obtain ⟨hu,hi,ha,z,_,hl,_,ht,_,he⟩ := hw
  let j := QuerySegmentsLayer.bits L p r A C
  have hq : decode (encode false j z) = quantize j z := decode_encode false j z ht
  have hh : (encode false j z).length ≤ L^exponent p r A C := by
    simpa only [encode,Bool.false_eq_true,if_false,List.length_map,exponent] using hl
  choose u e using hv
  have ev : v = fun a => embed (source k) (s.T w) (u a) := (funext e).symm
  rw [ev]
  have h := tick_script τ s hs hi ha (encode false j z) (by rw [hq];exact ht) u
  rw [hq] at h
  refine ⟨_,Path.pad (R:=ScaledTick (n:=k) (d:=d) (X:=X) τ D w j)
    (fun _ => Or.inl rfl) h hh,?_,?_⟩
  · intro a
    rw [LinearIsometry.norm_map]
    exact (he a.2 (u a)).1
  · exact fun a => ContinuousLinearMap.norm_map_of_mem_unitary (hu a.2) _

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Sector
section

/-! Transfer the synchronized program to the promised word sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open Model QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation QuerySegmentsFlow
open QueryFlow QuerySegments TransportBlocks TransportLevel TransportAdjoint
open ConnectionCommute Connection TransportRectangles WordCasimir
open QueryCapacity (zone)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {J : Type} [Fintype J] {a k d w L p r : ℕ} {C D A h : ℝ}
    {τ : J → Bits a} {X Y B P Q W : J → Full k d →L[ℂ] Full k d}

theorem turn_grid (z : Bool) {H : Fin (Nat.clog 2 k+1) → Module.End ℂ (V (2*k) d)}
    (hd : Data (2*k) d w L p r C D A h) (htime : ∀ j, |clock τ j| ≤ 1)
    (hq : ((Nat.clog 2 k+1:ℕ):ℝ) ≤ (L:ℝ)^p)
    (hf : ∀ j, Fixed ((zone k z).map (source k).symm.toEmbedding)
      (Prod.fst ∘ source k) (D:ℂ)⁻¹ (H j))
    (ht : 2*‖Y‖+2*‖X‖ ≤ Real.exp ((1+12*C)*L))
    (hx : X = (-D*h) • ∑ i : Fin (Nat.clog 2 k),
      batch (clock τ) (fun j => Complex.I • global (source k) (H j)) i.succ)
    (hy : Y = (-D*h) • batch (clock τ) (fun j => Complex.I • global (source k) (H j)) 0)
    (hw : ∀ j, Phi (X j) (Y j) (W j)) :
    Ready τ w L p r A C (turn z H) W := by
  let s := (zone k z).map (source k).symm.toEmbedding
  let T := pairSpace s d w
  have hi : ∀ j, Preserves T (H j) := fun j => fixed_invariant (hf j)
  have ha : ∀ j, Adj (H j) (H j) := fun j => (hf j).1
  have hg := uniform_rotations (L := L) (C := C) (D := D) (s := s) (w := w)
    (b := Prod.fst ∘ source k) H hi hd.params.long hd.positive hd.letters hd.width hd.bound
    (fun j => fixed_generator (hf j))
  refine ⟨fun j => (hw j).2.2.1,hi,ha,finiteWord (Nat.clog 2 k) L p 9 r A
    (5*C+1) (1+12*C) (-D*h),?_⟩
  exact finite_form (T:=T) (q:=Nat.clog 2 k) (f:=clock τ) (W:=W) (X:=X) (Y:=Y)
    (embed (source k) T) (QueryFlow.Y H hi) (pulses H hi ha)
    (fun j => Complex.I • global (source k) (H j)) hd hq hg
    (realizes_global (source k) H hi) htime ht hx hy hw

theorem cut_grid {ι I : Type} [Fintype ι] [Fintype I]
    {T : ι → Finset (Fin (2*k))} {o : ι → Bool}
    {U : I → Finset ι} {Z : I → Set (Fin d)}
    {H : Fin 3 → Module.End ℂ (V (2*k) d)}
    (hd : Data (2*k) d w L p r C D A h) (htime : ∀ j, |clock τ j| ≤ 1)
    (hq : (3:ℝ) ≤ (L:ℝ)^p)
    (hst : Separate T) (hpart : partitioned U Z) (hsize : ∀ j, (U j).card ≤ 4)
    (hne : ∀ j, ∃ a ∈ U j, (T a).Nonempty ∧ (Z j).Nonempty)
    (hf : ∀ j, Adj (H j) (H j) ∧ Group (parts T o) (D:ℂ)⁻¹ U Z (H j))
    (ht : twistCost B P Q ≤ Real.exp ((1+12*C)*L))
    (hz : ∀ i, Infinity.field B P Q (sample i) =
      (-D*h) • batch (clock τ) (fun j => Complex.I • global (source k) (H j)) i)
    (hw : ∀ j, Split (B j) (P j) (Q j) (W j)) :
    Ready τ w L p r A C ⟨3,4,familySpace T d,H⟩ W := by
  have hi := alphabet_invariant (D := D) (b := o) (w := w) H hst (fun j => (hf j).2)
  have ha : ∀ j, Adj (H j) (H j) := fun j => (hf j).1
  have hg := uniform_alphabet (L := L) (C := C) (D := D) (w := w) (b := o) H hst hpart
    hsize hne hd.params.long hd.positive hd.letters hd.width hd.bound hd.capacity (fun j => (hf j).2)
  refine ⟨fun j => (hw j).2.2.1,hi,ha,
    splitWord L p 9 r A (5*C+1) (1+12*C) (-D*h),?_⟩
  exact split_form (T:=familySpace T d w) (f:=clock τ) (W:=W) (B:=B) (P:=P) (Q:=Q)
    (embed (source k) _) (QueryFlow.Y H hi) (pulses H hi ha)
    (fun j => Complex.I • global (source k) (H j)) hd hq hg
    (realizes_global (source k) H hi) htime ht hz hw

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Delay
section

/-! Splitting a coherent, signed pulse into a chronological sequence of
bit-controlled pulses leaves the slot and its two arms unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters.Selection
open Model QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation
open QueryFlow ElementaryFixed RegisterBus
open InteractionLayerLedger.Comb (Band)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

def delay (s : Bool) (l : ℕ) (r : ℝ) := if s then ((2:ℝ)^l)⁻¹ * r else 0

variable {X J : Type} {M k d D w a m q : ℕ} {τ : J → Bits a}
  {x y : X → Full k d} {t : ℝ} {on : Bool}

def seen (a i : ℕ) := Finset.univ.filter (fun j : Fin a => j.val < i)

theorem initial (a : ℕ) : seen a 0 = ∅ := by simp [seen]

theorem terminal (a : ℕ) : seen a a = Finset.univ := by
  ext j
  simp [seen,j.isLt]

theorem more (i : Fin a) : seen a (i.val+1) = insert i (seen a i.val) := by
  ext j
  simp only [seen,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
  omega

theorem delay_word (z : W m) (i : Fin a) (s : Bool) (hz : |val z| ≤ 1) :
    ∃ b : W (m+a), val b = delay s i.val (val z) ∧ |val b| ≤ 1 := by
  cases s
  · exact ⟨0,by simp [val,delay],by simp [val]⟩
  · exact ⟨digit z i,(digit_value hz i).1,(digit_value hz i).2⟩

theorem more_time (τ : J → Bits a) (j : J) (i : Fin a) (t : ℝ) :
    frac τ j (seen a (i.val+1)) * t =
      delay (τ j i) i.val t + frac τ j (seen a i.val) * t := by
  have hi : i ∉ seen a i.val := by simp [seen]
  rw [more,frac,Finset.sum_insert hi,add_mul]
  cases he : τ j i <;> simp [delay,frac,placeValue]

theorem split_action {s : Stage k d} {p : Fin s.q} (j : J)
    (hs : Action w q s p (clock τ j * t) x y)
    (hz : ∃ z : W m, val z = t ∧ |t| ≤ 1) :
    ∃ f : ℕ → X → Full k d, f 0 = x ∧ f a = y ∧
      ∀ i : Fin a, Action w (m+a) s p (delay (τ j i) i.val t) (f i.val) (f (i.val+1)) := by
  obtain ⟨z,rfl,hz⟩ := hz
  obtain ⟨hi,ha,b,hb,_,u,rfl,rfl⟩ := hs
  let F := pulses s.H hi ha
  let v := fun r l => F.P p (frac τ j (seen a r) * val z) (u l)
  refine ⟨fun r l => embed (source k) (s.T w) (v r l),?_,?_,?_⟩
  · funext l
    simp only [v,initial,frac,Finset.sum_empty,zero_mul,F.zero,Module.End.one_apply]
  · funext l
    rw [hb]
    simp only [v,terminal,F,clock]
  intro i
  obtain ⟨c,hc,he⟩ := delay_word z i (τ j i) hz
  refine ⟨hi,ha,c,hc,he,v i.val,rfl,?_⟩
  funext l
  simp only [v,F,hc,more_time,pulses_apply,← Module.End.mul_apply,pulse_add]

theorem split_fired {b : Band M d} (j : J)
    (h : Fired D w q b on (clock τ j * t) x y)
    (hz : on = true → ∃ z : W m, val z = t ∧ |t| ≤ 1) :
    ∃ f : ℕ → X → Full k d, f 0 = x ∧ f a = y ∧
      ∀ i : Fin a, Fired D w (m+a) b on (delay (τ j i) i.val t) (f i.val) (f (i.val+1)) := by
  cases on
  · exact ⟨fun _ => x,rfl,h,fun _ => rfl⟩
  obtain ⟨hl,h⟩ := h
  rcases b with ⟨g,⟨b,e,l⟩|⟨l,p⟩⟩
  · obtain ⟨z,hz',hb,hv,he,hd,p,hp,h⟩ := h
    obtain ⟨f,hf,hg,hs⟩ := split_action j h (hz rfl)
    exact ⟨f,hf,hg,fun i => ⟨hl,z,hz',hb,hv,he,hd,p,hp,hs i⟩⟩
  · obtain ⟨zs,hc,hi,hs,h⟩ := h
    obtain ⟨f,hf,hg,ha⟩ := split_action j h (hz rfl)
    exact ⟨f,hf,hg,fun i => ⟨hl,zs,hc,hi,hs,ha i⟩⟩

end FourierSchur.RetainedRegisters.Selection

end
end

-- Exact Panel
section

/-! The instruction at a wire is a lookup in the stack of actual joins.
An unpaired tail is passed through without adding a stack frame. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.ExactPanel
open InteractionLayerRoute (Instruction)
open InteractionLayerPanel (offset)

abbrev Code := ℕ × Bool × Bool × Bool

def val {n : ℕ} (v : Instruction n) : Code := (v.1.val,v.2)

def empty (M : ℕ) : Code := (2*M,false,false,false)

noncomputable def stack (M k x : ℕ) (b : Bool) : ℕ → ℕ → Code
  | 0,_ => empty M
  | e+1,d =>
    if (2*(x/2^(e+1))+1)*2^e < k then
      if d=0 then
        (offset M b (2*(x/2^(e+1))*2^e),true,decide (x/2^e=2*(x/2^(e+1))+1) ^^ b,false)
      else stack M k x b e (d-1)
    else stack M k x b e d

def eval (M k x : ℕ) (b : Bool) (n d : ℕ) : Code :=
  if x < k then
    if d=0 then (0,true,b,true)
    else if d=1 then empty M else stack M k x b n (d-2)
  else empty M

end FourierSchur.ExactPanel

end
end

-- Retained Registers Turn
section

/-! A concrete balancing rotation for the retained digital parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QuerySegmentsRotation (source rescale)
open QuerySegmentsRows QueryCapacity QuerySegmentsTail QuerySegmentsFlow PrefixCoordinates
open Finset MixedConnection WordCasimir TwistSites InteractionLayerLedger
open InteractionLayerNext.BandTree (Chosen)
open QuerySegmentsLayer (Full)
variable {J : Type} [Fintype J] {a k d w L p r : ℕ}
    {C D A h : ℝ} {τ : J → Model.Bits a}

omit [Fintype J] in
theorem times {s : ℝ} (hs : |s| ≤ 1) (ht : ∀ j, |clock τ j| ≤ 1) (j : J) :
    |s*clock τ j| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (ht j)).trans hs

theorem turn_ready (hk : 0 < k) (hd' : 0 < d) (hd : Data (2*k) d w L p r C D A h)
    (ht : ∀ j, |clock τ j| ≤ 1) (cap : Capacity k L p)
    (z : QueryCapacity.Row (Sites k)) (hz : z ∈ Comb.rotations k)
    (hl : z.n ≤ 2^Nat.clog 2 k) (hv : z.Valid (zone k z.b))
    {fs : J → List (Full k d →L[ℂ] Full k d)}
    (hfs : ∀ j, z.matches Prod.fst univ (h * clock τ j) (fs j)) :
    Chosen D (Comb.turnAt D d z hl) ∧
    Ready τ w L p r A C (Comb.turnAt D d z hl) (fun j => (fs j).reverse.prod) := by
  obtain ⟨hu,he,hp⟩ := hv
  have hzone : ∀ i ∈ zone k z.b, ∀ j ∈ zone k z.b, i.1 = j.1 := by
    intro i hi j hj
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  obtain ⟨H,hEq,hH,hX,hY,hR⟩ := Comb.global_routed (source k) (b := Prod.fst)
    (lt_of_lt_of_le zero_lt_one hd.positive) hzone d 1 hl hu he hp
  subst H
  refine ⟨.inl ⟨z,hz,hl,⟨hu,he,hp⟩,rfl,hR⟩,?_⟩
  let X := fun j => ∑ i, pole Prod.fst (before ∅ z.A z.B i) (z.A i)
    (univ : Finset (Fin d)) (h * clock τ j)
  let Y := fun j => ∑ i, pole Prod.fst (z.A i) (z.B i)
    (univ : Finset (Fin d)) (h * clock τ j)
  refine turn_grid (X:=X) (Y:=Y) z.b hd ht cap.1 hH ?_ ?_ ?_ (fun j => (hfs j).2.2)
  · have hc : (Fintype.card (Sites k):ℝ) ≤ Real.exp (C*L) := by
      rw [← Fintype.card_congr (source k),Fintype.card_fin]; exact hd.sites
    have hc' : (Fintype.card (Fin d):ℝ) ≤ Real.exp (C*L) := by
      rw [Fintype.card_fin]; exact hd.letters.trans hd.bound
    obtain ⟨hp',hp1,hp2⟩ := budget hd.nonnegative hd.params.long hc hc'
    have hv : (Fintype.card (Fin z.n):ℝ) ≤ volume (Sites k) (Fin d) := by
      unfold volume
      rw [← Fintype.card_congr (source k),Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
      exact_mod_cast (hl.trans (QuerySegmentsRotation.power hk)).trans (Nat.le_mul_of_pos_left _ hd')
    have hn := QuerySegmentsTail.nonnegative (Sites k) (Fin d)
    have h1 : ‖X‖ ≤ volume (Sites k) (Fin d)^3 :=
      (pi_norm_le_iff_of_nonneg (pow_nonneg hn _)).mpr fun j =>
        pole_bound Prod.fst (before ∅ z.A z.B) z.A (univ : Finset (Fin d))
          (times hd.parameter ht j) hv
    have h2 : ‖Y‖ ≤ volume (Sites k) (Fin d)^3 :=
      (pi_norm_le_iff_of_nonneg (pow_nonneg hn _)).mpr fun j =>
        pole_bound Prod.fst z.A z.B (univ : Finset (Fin d)) (times hd.parameter ht j) hv
    have h3 := pow_le_pow_left₀ hn hp' 3
    have h4 := pow_le_pow_right₀ hp1 (by decide : (3:ℕ) ≤ 6)
    exact le_trans (by linarith [one_le_pow₀ (n := 3) hp1]) hp2
  · funext j
    simp only [X,batch,Pi.smul_apply,Finset.sum_apply,← Finset.smul_sum]
    rw [rescale _ _ _ hX,← mul_assoc,smul_smul]
    simp only [Finset.smul_sum]
  · funext j
    simp only [Y,batch,Pi.smul_apply]
    rw [rescale _ _ _ hY,← mul_assoc,smul_smul]

end FourierSchur.RetainedRegisters

end
end

-- Exact Panel Step
section

/-! Invariant for a partially folded side of the tree. The only
possible view at each depth comes from the wire's own child. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical
namespace FourierSchur.ExactPanel
open Finset TwistTree
open PrefixCoordinates (Sites)
open InteractionLayerShare (Clock addSites)
open InteractionLayerRoute (Instruction)
open InteractionLayerPanel
open InteractionLayerLedger.Comb (Chunks)
variable {M e i d : ℕ} {k : Clock M} {a : Sites M} {b : Bool}
  {s t : Site (Sites k.val)} {xs : List (Site (Sites k.val))} {u : Code}

def Witness (k : Clock M) (a : Sites M) (s : Site (Sites k.val)) (d : ℕ) (u : Code) :=
  (u = empty M ∧ ∀ v, ¬ View k a s d v) ∨
    ∃ v, View k a s d v ∧ val v = u

theorem Witness.change {j : ℕ} (h : Witness k a s d u)
    (he : ∀ v, View k a t j v ↔ View k a s d v) : Witness k a t j u := by
  simpa only [Witness,he] using h

theorem no_view (ha : a ∉ addSites k s.support) (d : ℕ) (v : Instruction (2*M)) :
    ¬ View k a s d v := fun h => ha h.supported

theorem siblings {v : Instruction (2*M)} :
    View k a (joinSide b s t) (d+1) v ↔ View k a s d v ∨ View k a t d v := by
  cases b <;> simp [joinSide,view_next,or_comm]

theorem halves {x : ℕ} (hi : x/2^(e+1) = i) :
    x/2^e = 2*i ∨ x/2^e = 2*i+1 := by
  rw [pow_succ,← Nat.div_div_eq_div_mul] at hi
  omega

theorem joined (ha : a.2.val < k.val) (hb : a.1 = b)
    (hi : a.2.val/2^(e+1) = i)
    (hs : Cell b e (2*i) s) (ht : Cell b e (2*i+1) t)
    (hk : (2*i+1)*2^e < k.val) :
    Witness k a (joinSide b s t) 0
      (offset M b (2*i*2^e),true,decide (a.2.val/2^e=2*i+1) ^^ b,false) := by
  have hk' := (Nat.mul_le_mul_right (2^e) (Nat.le_succ (2*i))).trans_lt hk
  have ne₀ := cell_ne hs hk'
  have ne₁ := cell_ne ht hk
  have hmem : a ∈ addSites k s.support ∨ a ∈ addSites k t.support := by
    rw [widen_cell hs,widen_cell ht]
    exact (halves hi).imp (fun h => ⟨ha,hb,h⟩) (fun h => ⟨ha,hb,h⟩)
  have sh₀ : shade s.support = b := has_tone hs hk'
  have sh₁ : shade t.support = b := has_tone ht hk
  have hi' := pair_min hs ht hk
  right
  cases b with
  | false =>
    refine ⟨value k a s.support t.support,(view_zero ..).mpr ⟨ne₀,ne₁,hmem,rfl⟩,?_⟩
    simp [val,value,hi',sh₀,sh₁,widen_cell ht,ha,hb]
  | true =>
    refine ⟨value k a t.support s.support,(view_zero ..).mpr ⟨ne₁,ne₀,hmem.symm,rfl⟩,?_⟩
    have he : (a ∈ addSites k s.support) ↔ ¬ (a.2.val/2^e=2*i+1) := by
      rw [widen_cell hs]
      have hq := halves hi
      simp only [ha,hb,true_and]
      omega
    simp [val,value,union_comm t.support,hi',sh₀,sh₁,he]

def Tracks (k : Clock M) (a : Sites M) (b : Bool) (e : ℕ) (xs : List (Site (Sites k.val))) :=
  ∀ i, a.2.val / 2^e = i → ∀ s, xs[i]? = some s → ∀ d,
    Witness k a s d (stack M k.val a.2.val b e d)

theorem stack_succ (M k x : ℕ) (b : Bool) (e d : ℕ) :
    stack M k x b (e+1) d =
    if (2*(x/2^(e+1))+1)*2^e < k then
      if d=0 then
        (offset M b (2*(x/2^(e+1))*2^e),true,decide (x/2^e=2*(x/2^(e+1))+1) ^^ b,false)
      else stack M k x b e (d-1)
    else stack M k x b e d := rfl

theorem Tracks.pair (h : Tracks k a b e xs) (hx : Chunks b xs e)
    (ha : a.2.val < k.val) (hb : a.1 = b) :
    Tracks k a b (e+1) (pairSites b xs) := by
  intro i hi p hp d
  have hk : 2*i*2^e < k.val := by
    rw [show 2*i*2^e = i*2^(e+1) by ring,← hx.next.1]
    exact (List.getElem?_eq_some_iff.mp hp).choose
  obtain ⟨s,hs,cs⟩ := get_cell hx hk
  rw [pair_at,hs] at hp
  rw [stack_succ,hi]
  by_cases hr : (2*i+1)*2^e < k.val
  · obtain ⟨t,ht,ct⟩ := get_cell hx hr
    rw [ht,combine,Option.some.injEq] at hp
    rw [← hp,if_pos hr]
    cases d with
    | zero =>
      rw [if_pos rfl]
      exact joined ha hb hi cs ct hr
    | succ d =>
      rw [if_neg (Nat.succ_ne_zero d),Nat.succ_sub_one]
      rcases halves hi with hl | hl
      · have hn : a ∉ addSites k t.support := by
          rw [widen_cell ct]
          simp [hl]
        apply (h _ hl s hs d).change
        intro v
        rw [siblings,or_iff_left (no_view hn _ _)]
      · have hn : a ∉ addSites k s.support := by
          rw [widen_cell cs]
          simp [hl]
        apply (h _ hl t ht d).change
        intro v
        rw [siblings,or_iff_right (no_view hn _ _)]
  · rw [no_cell hx (not_lt.mp hr),combine,Option.some.injEq] at hp
    rw [← hp,if_neg hr]
    refine h _ ?_ s hs d
    rcases halves hi with hl | hl
    · exact hl
    · have hle := Nat.div_mul_le_self a.2.val (2^e)
      rw [hl] at hle
      exact (hr (hle.trans_lt ha)).elim

end FourierSchur.ExactPanel

end
end

-- Retained Registers Cut
section

/-! Static masks, common grouping and product-norm tails for each
alphabet cut across all coherent values of h. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QuerySegmentsStatic QueryCapacity QuerySegmentsWire QuerySegmentsTail QuerySegmentsParents
open Finset TwistSites MixedConnection ModeDecomposition QueryCut QuerySegmentsTemplate
open QuerySegmentsFlow QuerySegments TransportBlocks PrefixCoordinates QuerySegmentsRows
open QuerySegmentsRotation (source)
open QueryCutTemplate (Matches)
open QueryCutLevelRows (Cuts)
variable {J : Type} [Fintype J] {a k d w L p r : ℕ}
  {C D A h : ℝ} {τ : J → Model.Bits a}

theorem cut_ready (hd : Data (2*k) d w L p r C D A h)
    (htime : ∀ j, |clock τ j| ≤ 1) (hcapa : Capacity k L p)
    {xs : List (Tile k d)} (hcuts : Cuts xs)
    {ys : J → List (Wire (Sites k) (Fin d))} {sizes : J → Finset ℕ}
    (hm : ∀ j, List.Forall₂ (Matches Prod.fst (h * clock τ j)) xs (ys j))
    (hy : ∀ j, QueryCut.Batch Prod.fst (h * clock τ j) univ univ (sizes j) (ys j)) :
    Ready τ w L p r A C (cut D xs) (fun j => ((ys j).map Prod.snd).prod) := by
  let e := source k
  let o : Sites k → Bool := Prod.fst
  have hx := hcuts.1
  have hT := QuerySegmentsParents.unique (lhs xs) (rhs xs) e hx.pulse.1 hx.aligned
  have ha (i : Fin xs.length) : (lhs xs i).Nonempty := (hx.sides i).1
  have hb (i : Fin xs.length) : (rhs xs i).Nonempty := (hx.sides i).2
  have hi (i : Fin xs.length) : (interval xs i).Nonempty := (hx.live i).2
  have hc : (Fintype.card (Sites k):ℝ) ≤ Real.exp (C*L) := by
    rw [← Fintype.card_congr e,Fintype.card_fin]
    exact hd.sites
  have hc' : (Fintype.card (Fin d):ℝ) ≤ Real.exp (C*L) := by
    rw [Fintype.card_fin]
    exact hd.letters.trans hd.bound
  obtain ⟨hp,hp1,hp2⟩ := budget hd.nonnegative hd.params.long hc hc'
  choose X hX hv using fun j => QuerySegmentsStatic.signal (hm j) (hy j).base
  let B := fun j => (X j).b
  let P := fun j => (X j).p
  let Q := fun j => (X j).q
  have ht : Connection.twistCost B P Q ≤ Real.exp ((1+12*C)*L) := by
    refine (split_bound hp1 (fun t => ?_)).trans hp2
    refine (pi_norm_le_iff_of_nonneg (pow_nonneg (by linarith) _)).mpr ?_
    intro j
    change ‖(X j).wave t‖ ≤ _
    rw [hv]
    exact field_estimate hx (times hd.parameter htime j) hp t
  have hp' := partition _ _ (interval xs) ha hb hx.pulse.2
  have hne := live (lhs xs) (rhs xs) e (interval xs) ha hi
  have hf (j : Fin 3) := level_fixed (lhs xs) (rhs xs) e o hT hx.pulse.1 ha D
    (interval xs) (child xs) (sample j)
  refine cut_grid (H := bank e o xs D) (B := B) (P := P) (Q := Q)
    (o := tone (lhs xs) (rhs xs) o) hd htime hcapa.2 hT hp' (small (lhs xs) (rhs xs))
    hne hf ht ?_ hX
  intro i
  funext j
  change (X j).wave (sample i) = (-D*h) • (clock τ j •
    (Complex.I • QueryFlow.global e (bank e o xs D i)))
  rw [hv,map_current,
    level_action (lhs xs) (rhs xs) e o (fun j => (hx.solid j).1) (fun j => (hx.solid j).2)
      (lt_of_lt_of_le zero_lt_one hd.positive) (interval xs) (child xs) (h * clock τ j) (sample i),
    ← mul_assoc,smul_smul]
  rfl

end FourierSchur.RetainedRegisters

end
end

-- Exact Panel Read
section

/-! The root separates the two arms. Each arm has an empty stem before
the genuine joins. Every complete wide cut reads the resulting stack. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.ExactPanel
open Finset TwistTree
open PrefixCoordinates (Sites)
open InteractionLayerShare (Clock addSites)
open InteractionLayerRoute (Instruction)
open InteractionLayerPanel
open InteractionLayerLedger.Comb (Chunks chunks_word root branch tree branch_zone)
open InteractionLayerNext.BandTree (Complete)
open QueryCapacity (zone)
open QueryKey (Layer interval)
open QueryCutLevelRows (Cuts)
variable {M e d m n i : ℕ} {k : Clock M} {a : Sites M} {b : Bool}
  {s : Site (Sites k.val)} {xs : List (Site (Sites k.val))}
  {rs : Layer (Sites k.val) d}

theorem stem_view (h : ∀ j, Witness k a s j (stack M k.val a.2.val b e j)) (j : ℕ) :
    Witness k a (joinSide b .empty s) j
      (if j=0 then empty M else stack M k.val a.2.val b e (j-1)) := by
  cases j with
  | zero =>
    left
    refine ⟨rfl,fun v => ?_⟩
    cases b <;> simp [joinSide,view_zero]
  | succ j =>
    rw [if_neg (Nat.succ_ne_zero j),Nat.succ_sub_one]
    apply (h j).change
    intro v
    rw [siblings,or_iff_right]
    simp [View,InteractionLayerNext.BandTree.Sibling]

theorem Tracks.finish (h : Tracks k a b e xs) (hx : Chunks b xs e)
    (ha : a.2.val < k.val) (hb : a.1 = b) (hn : xs.length ≤ 2^n)
    (j : ℕ) : Witness k a (root b xs n) j
      (if j=0 then empty M else stack M k.val a.2.val b (e+n) (j-1)) := by
  induction n generalizing e xs with
  | zero =>
    have h₀ : 0 < xs.length := (hx.1 0).mpr (by simpa using (Nat.zero_le _).trans_lt ha)
    have h₁ : a.2.val / 2^e < xs.length :=
      (hx.1 _).mpr ((Nat.div_mul_le_self _ _).trans_lt ha)
    rw [pow_zero] at hn
    have hi : a.2.val / 2^e = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (h₁.trans_le hn))
    match xs with
    | [] => simp at h₀
    | [s] => exact stem_view (h 0 hi s rfl) j
    | _::_::_ => simp at hn
  | succ n ih =>
    rw [root,show e+(n+1) = e+1+n by omega]
    apply ih (h.pair hx ha hb) hx.next
    rw [pow_succ] at hn
    rw [pair_count]
    omega

theorem branch_eval (ha : a.2.val < k.val) (hb : a.1 = b)
    (hn : Nat.clog 2 k.val = n) (j : ℕ) :
    Witness k a (branch k.val b) j
      (if j=0 then empty M else stack M k.val a.2.val b n (j-1)) := by
  have h : Tracks k a b 0 ((word k.val b).map Site.leaf) := by
    intro i _ s hs z
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp hs
    left
    exact ⟨rfl,fun v => by simp [List.getElem_map,View,InteractionLayerNext.BandTree.Sibling]⟩
  have hx := h.finish (chunks_word k.val b) ha hb (n:=n)
    (by simpa only [word,List.length_map,List.length_finRange,hn] using
      Nat.le_pow_clog (by decide : 1 < 2) k.val) j
  simpa only [branch,hn,Nat.zero_add] using hx

theorem other (hb : a.1 ≠ b) (j : ℕ) (v : Instruction (2*M)) :
    ¬ View k a (branch k.val b) j v := by
  apply no_view
  rw [branch_zone,zone_mem]
  exact fun h => hb h.2

theorem tree_eval (hk : 0 < k.val) (hn : Nat.clog 2 k.val = n) (a : Sites M) (j : ℕ) :
    Witness k a (tree k.val) j (eval M k.val a.2.val a.1 n j) := by
  unfold eval
  by_cases ha : a.2.val < k.val
  · rw [if_pos ha]
    cases j with
    | zero =>
      have ne (b : Bool) : (zone k.val b).Nonempty :=
        ⟨(b,⟨0,hk⟩),mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
      right
      refine ⟨value k a (zone k.val false) (zone k.val true),?_,?_⟩
      · rw [tree,view_zero,branch_zone,branch_zone,zone_mem,zone_mem]
        exact ⟨ne _,ne _,by cases h : a.1 <;> simp [ha],rfl⟩
      · simp [val,value,zone_first hk,zone_shade hk,zone_mem,ha]
    | succ j =>
      rw [if_neg (Nat.succ_ne_zero _),show j+1-2=j-1 by omega]
      simp only [Nat.succ.injEq]
      apply (branch_eval ha rfl hn j).change
      intro v
      rw [tree,view_next]
      cases h : a.1 with
      | false =>
        exact or_iff_left (other (by simp [h]) j v)
      | true =>
        exact or_iff_right (other (by simp [h]) j v)
  · left
    refine ⟨if_neg ha,?_⟩
    apply no_view
    intro hx
    obtain ⟨x,_,rfl⟩ := mem_map.mp hx
    exact ha x.2.isLt

theorem read_eq (hk : 0 < k.val) (hn : Nat.clog 2 k.val = n)
    (ht : Complete (tree k.val) m i rs) (hc : Cuts rs)
    (hw : ∃ j : Fin d, 2 ≤ (interval (i%m) j).card) (a : Sites M) :
    val (read k rs a) = eval M k.val a.2.val a.1 n (i/m) := by
  have hv (v : Instruction (2*M)) :
      read k rs a ≠ idle M ∧ read k rs a = v ↔ View k a (tree k.val) (i/m) v := by
    rw [read_iff ht hc hw]
    simp only [View,Live,and_assoc]
  rcases tree_eval hk hn a (i/m) with ⟨he,h⟩ | ⟨v,h,he⟩
  · have hi : read k rs a = idle M := by
      by_contra hne
      exact h _ ((hv _).mp ⟨hne,rfl⟩)
    rw [hi,he]
    rfl
  · rw [((hv v).mpr h).2,he]

end FourierSchur.ExactPanel

end
end

-- Retained Registers Arrange
section

/-! Bundle the exact row operators over a single parameter-independent
factorization. The bundled Layer is used for exact supports only.
Its common register word is certified by Ready. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QueryNarrow
open Finset PrefixCoordinates QuerySegmentsFlow QuerySegmentsRows QuerySegmentsLayer
open QuerySegmentsAncestry QueryCutLevelRows
open QueryCutTemplate (Matches)
open QuerySegmentsRotation (source)
open QueryCapacity (Wire)
open InteractionLayerLedger.Comb (rotations turnAt)
open InteractionLayerNext.BandTree (Chosen)
variable {J X : Type} [Fintype J] {a n k d w L p r : ℕ} {A C D h : ℝ}
    {τ : J → Model.Bits a}

theorem arrange_turns (hk : 0 < k) (hd' : 0 < d)
    (hd : Data (2*k) d w L p r C D (A+1) h)
    (ht : ∀ j, |clock τ j| ≤ 1) (hc : Capacity k L p)
    {rs : List (QueryCapacity.Row (Sites k))}
    (hz : ∀ z ∈ rs, z ∈ rotations k)
    (hr : ∀ z ∈ rs, z.n ≤ 2^Nat.clog 2 k ∧ z.Valid (QueryCapacity.zone k z.b))
    {ls : J → List (List (O k d))}
    (hl : ∀ j, List.Forall₂ (QueryCapacity.Row.matches Prod.fst univ (h*clock τ j)) rs (ls j)) :
    ∃ (ss : List (Stage k d)) (ys : List (Layer J k d w (bits L p r A C))),
      ss.length = rs.length ∧ List.Forall₂ (BuiltOn id (fun _ => Keeps w)) ss ys ∧
      (∀ s ∈ ss, IsTurn s ∧ Chosen D s) ∧
      (∀ y ∈ ys, Ready τ w L p r (A+1) C y.s y.T) ∧
      ∀ j, total ys j = (ls j).flatten.reverse.prod := by
  induction rs generalizing ls with
  | nil =>
    refine ⟨[],[],rfl,.nil,by simp,by simp,?_⟩
    intro j
    have he : ls j = [] := List.eq_nil_of_length_eq_zero (hl j).length_eq.symm
    simp [total,he]
  | cons z rs ih =>
    choose fs vs hfs hv he using fun j => List.forall₂_cons_left_iff.mp (hl j)
    obtain ⟨ss,ys,hs,hb,ha,hw,hy⟩ := ih
      (fun _ h => hz _ (List.mem_cons_of_mem _ h))
      (fun _ h => hr _ (List.mem_cons_of_mem _ h)) hv
    obtain ⟨hn,hvalid⟩ := hr z (by simp)
    obtain ⟨hch,hg⟩ := turn_ready hk hd' hd ht hc z (hz _ (by simp)) hn hvalid hfs
    obtain ⟨hi,hu,_⟩ := hg.2
    let y : Layer J k d w (bits L p r A C) :=
      ⟨turnAt D d z hn,fun j => (fs j).reverse.prod,hg.1,hi,hu,fun _ => []⟩
    refine ⟨turnAt D d z hn::ss,y::ys,by simp [hs],.cons ⟨rfl,?_⟩ hb,?_,?_,?_⟩
    · intro j
      exact rotation_keeps (lt_of_lt_of_le zero_lt_one hd.positive) hn hvalid.1
        hvalid.2.1 hvalid.2.2 (hfs j).2.2
    · intro s h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨⟨_,_,rfl⟩,hch⟩
      · exact ha _ h
    · intro s h
      rcases List.mem_cons.mp h with rfl|h
      · exact hg
      · exact hw _ h
    · intro j
      specialize hy j
      unfold total at hy ⊢
      simp [y,hy,he j]

theorem arrange_cuts (hd : Data (2*k) d w L p r C D (A+1) h)
    (ht : ∀ j, |clock τ j| ≤ 1) (hc : Capacity k L p)
    {rows : List (List (Tile k d))}
    (hcuts : ∀ xs ∈ rows, Cuts xs)
    {zs : J → List (List (Wire (Sites k) (Fin d)))} {sizes : J → List (Finset ℕ)}
    (hm : ∀ j, List.Forall₂ (List.Forall₂ (Matches Prod.fst (h*clock τ j))) rows (zs j))
    (hb : ∀ j, List.Forall₂ (QueryCut.Batch Prod.fst (h*clock τ j) univ univ) (sizes j) (zs j)) :
    ∃ ys : List (Layer J k d w (bits L p r A C)),
      List.Forall₂ (BuiltOn (cut D) (Protects (source k) Prod.fst w)) rows ys ∧
      (∀ y ∈ ys, Ready τ w L p r (A+1) C y.s y.T) ∧
      ∀ j, total ys j = ((zs j).map fun z => (z.map Prod.snd).prod).reverse.prod := by
  induction rows generalizing zs sizes with
  | nil =>
    refine ⟨[],.nil,by simp,?_⟩
    intro j
    have he : zs j = [] := List.eq_nil_of_length_eq_zero (hm j).length_eq.symm
    simp [total,he]
  | cons xs rows ih =>
    choose fs vs hfs hv he using fun j => List.forall₂_cons_left_iff.mp (hm j)
    have hb' (j : J) : List.Forall₂
        (QueryCut.Batch Prod.fst (h*clock τ j) univ univ) (sizes j) (fs j :: vs j) :=
      he j ▸ hb j
    choose bs rs hbs hr _ using fun j => List.forall₂_cons_right_iff.mp (hb' j)
    obtain ⟨ys,hs,hw,hy⟩ := ih (fun _ h => hcuts _ (List.mem_cons_of_mem _ h)) hv hr
    have hg := cut_ready hd ht hc (hcuts _ (by simp)) hfs hbs
    obtain ⟨hi,hu,_⟩ := hg.2
    let y : Layer J k d w (bits L p r A C) :=
      ⟨cut D xs,fun j => ((fs j).map Prod.snd).prod,hg.1,hi,hu,fun _ => []⟩
    refine ⟨y::ys,.cons ⟨rfl,fun j => row_protects _ _ (hfs j) (hbs j).base⟩ hs,?_,?_⟩
    · intro s h
      rcases List.mem_cons.mp h with rfl|h
      · exact hg
      · exact hw _ h
    · intro j
      specialize hy j
      unfold total at hy ⊢
      simp [y,hy,he j]

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Execute
section

/-! The original connection, on the entire promised sector of each
positive length and all legal clock labels at once. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RetainedRegisters
open QueryNarrow
open Finset PrefixCoordinates QuerySegmentsFlow QuerySegmentsRows QuerySegmentsLayer
open QuerySegmentsAncestry QueryCutLevelRows
open QuerySegmentsRotation (source)
open TwoGroupsCoherent (family)
open InteractionLayerNext.BandTree (Chosen factor_complete chosen_rows)
open InteractionLayerLedger (Path)
open QueryPulseThreshold (pulseDegree threshold)
variable {J X : Type} [Fintype J] {a n k d w L p r : ℕ}
    {A C D h : ℝ} {τ : J → Model.Bits a}

omit [Fintype J] in
theorem execute_rows {ys : List (Layer J k d w (bits L p r A C))}
    (ha : ∀ y ∈ ys, Chosen D y.s)
    (hy : ∀ y ∈ ys, Ready τ w L p r (A+1) C y.s y.T)
    (v : X → J → Full k d) (hw : Width ys v) :
    Path (ClockRow τ D w (bits L p r A C) (L^exponent p r A C) (2*Real.exp (-(A+1)*L)))
      ys.length (fun x => v x.1 x.2) (fun x => total ys x.2 (v x.1 x.2)) := by
  induction ys generalizing v with
  | nil => simp [InteractionLayerLedger.Path,total]
  | cons y ys ih =>
    rw [Width] at hw
    have h₁ := actual_row y.s (ha y List.mem_cons_self) (hy y List.mem_cons_self)
      (fun x : X × J => v x.1 x.2) (fun x => hw.1 x.1 x.2)
    have h₂ := ih (fun z hz => ha z (List.mem_cons_of_mem _ hz))
      (fun z hz => hy z (List.mem_cons_of_mem _ hz)) (step y v) hw.2
    have he (j) : total (y :: ys) j = total ys j * y.T j := by simp [total]
    simp only [he,mul_apply_eq_comp,List.length_cons]
    exact ⟨_,h₁,h₂⟩

omit [Fintype J] in
theorem idle (τ : J → Model.Bits a) (D : ℝ) (w m n : ℕ) {ε : ℝ} (he : 0 ≤ ε)
    (x : X × J → Full k d) : ClockRow τ D w m n ε x x := by
  refine ⟨x,Path.stationary (R:=ScaledTick (n:=k) (d:=d) (X:=X) τ D w m)
    (fun _ => Or.inl rfl) n x,?_,fun _ => rfl⟩
  intro i
  rw [sub_self,norm_zero]
  positivity

theorem execute [Nonempty (Fin d)] (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    {N : ℕ} (hk : 0 < k) (hd : 0 < d) (hdN : d ≤ N) (hkN : k ≤ N^2) (hw : w ≤ N)
    (hk' : (k:ℝ) ≤ Real.exp L) (hN : (N:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ N * |h| ≤ (L:ℝ)^r) (ht : ∀ j, |clock τ j| ≤ 1)
    (v : X × J → Full k d) (hv : ∀ x, Supported w (v x)) :
    Path (ClockRow τ N w (bits L 2 r (A+6) (1+1)) (L^pulseDegree (A+6) 1 r)
        (2*Real.exp (-(A+6+1)*L))) (L^6) v
      (fun x => op k d (family k d (h * clock τ x.2)) (v x)) := by
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hd.trans_le hdN
  have hc := QueryPulseThreshold.data (k:=k) (d:=d) (w:=w)
    (by linarith : 1 ≤ A+6) le_rfl hL h₁ (by exact_mod_cast hkN)
    (Nat.cast_le.mpr hdN) (Nat.cast_le.mpr hw)
    (by simpa using hN) (by simpa using hk') hh.1 hh.2.1 hh.2.2
  obtain ⟨rs,rows,heqr,hn,hr,hz,hlev,hl,htime,hf⟩ := factor_complete k d
  have hcut : ∀ xs ∈ rows, Cuts xs := by
    obtain ⟨_,_,_,hm,hc,_⟩ := hf 0
    exact QueryCutLevelRows.cut_rows hm hc
      (QueryCapacity.plan_width (TwoGroupsCoherent.tree d).2.1 _) hlev
  choose ls zs hrot hm hy hg using fun j => hf (h * clock τ j)
  obtain ⟨ss,ys,he,ha,hb,hw',hty⟩ :=
    arrange_turns hk hd hc.1 ht hc.2 (fun _ h => heqr ▸ h) hr hrot
  obtain ⟨cs,hcs,hvc,hec⟩ := arrange_cuts hc.1 ht hc.2 hcut hm
    (sizes:=fun _ => _) hy
  have hchosen : ∀ y ∈ ys ++ cs, Chosen N y.s := by
    intro y h
    rcases List.mem_append.mp h with h|h
    · exact chosen_rows _ _ ha (fun s h => (hb s h).2) _ h
    · exact chosen_rows _ _ hcs (fun xs h => .inr ⟨_,rfl,hcut xs h,htime xs h⟩) _ h
  have hready : ∀ y ∈ ys ++ cs, Ready τ w L 2 r (A+6+1) (1+1) y.s y.T :=
    fun y h => (List.mem_append.mp h).elim (hw' y) (hvc y)
  have htotal (j : J) : total (ys ++ cs) j = op k d (family k d (h * clock τ j)) := by
    rw [total,List.map_append,List.reverse_append,List.prod_append]
    exact (congrArg₂ (· * ·) (hec j) (hty j)).trans (hg j)
  have hh' : Width (ys ++ cs) (fun x j => v (x,j)) :=
    QueryNarrow.chain ha (fun s h => (hb s h).1) hcs hcut hl (fun x j => hv (x,j))
  have t := execute_rows hchosen hready _ hh'
  simp only [htotal] at t
  have hrounds : (ys++cs).length ≤ rounds k d := by
    rw [List.length_append,← ha.length_eq,← hcs.length_eq,he,hz,rounds]
    exact Nat.add_le_add_right hn _
  have hn' : (ys++cs).length ≤ L^6 :=
    hrounds.trans (QuerySegmentsBudget.rounds_bound hL (by simpa using hk')
      (by rw [one_mul]; exact (Nat.cast_le.mpr hdN).trans hN))
  exact Path.pad (idle _ _ _ _ _ (by positivity)) t hn'

end FourierSchur.RetainedRegisters

end
end

-- Register Bus Pulse
section

/-! Direct binary addressing of Algorithm G.1 in a regularized query
segment. Both orders of traversal and both signs are resolved before the
retained scale is supplied. No seed value is used to choose the index. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RegisterBus.PulseTable
open GridSymbol Pulse DuhamelTangent
open OriginalAlphabet.PulseAddress (reverseIndex endpoint returning reflect startsAtOne
  row_size row_at paired reflected_lt reverse_append reverse_twice reversed_size right_pos)
open QueryCoefficients (Profile)

variable {L p q i J : ℕ}

def zeta (L p : ℕ) := ((L:ℝ)^(gridExponent (p+4)))⁻¹
def iterations (L p : ℕ) := 2*(L^2 * L^(gridExponent (p+4)))^2
def width (J q : ℕ) := J*q + J*q
def total (L p q : ℕ) := (2*L-1)*width (iterations L p) q
def vertex (L p j : ℕ) := scale L (j+1) (zeta L p)

theorem iterations_eq (L p : ℕ) : steps L 1 (zeta L p) = iterations L p := by
  unfold steps zeta iterations
  rw [div_inv_eq_mul]
  exact (congrArg (fun z : ℝ => ⌈z⌉₊) (by push_cast; rfl :
    2*((L:ℝ)^2 * (L:ℝ)^(gridExponent (p+4)))^(1+1) =
      ((2*(L^2 * L^(gridExponent (p+4)))^2 : ℕ):ℝ))).trans (Nat.ceil_natCast _)

def x (ν w : ℝ) := 1/(1+ν) + w
def arg (e : Bool) (ν w : ℝ) (m : ℕ) :=
  max (-1) ((if e then 1 else 0) - (m+1:ℝ)*w*x ν w)
def theta (e : Bool) (ν w : ℝ) (m : ℕ) :=
  ν*(if e then 1 else 0) - (m+1:ℝ)*w*(ν/(1+ν))

def seed (L : ℕ) (g : Fin q → Profile) (a : Fin q → ℝ) :=
  linearSeed (GridCutoff.g L) (QueryPulse.signal g a) (indices q)
def part (L : ℕ) (g : Fin q → Profile) (a : Fin q → ℝ) (ν w : ℝ) (e : Bool) (m : ℕ) :=
  seed L g a (arg e ν w m) (theta e ν w m) (x ν w) w
def segment (L J : ℕ) (g : Fin q → Profile) (a : Fin q → ℝ) (ν w : ℝ) (e : Bool) :=
  gridWord (seed L g a) J 1 ν (if e then 1 else 0) w
def roundWord (L p : ℕ) (g : Fin q → Profile) (a : Fin q → ℝ) (ν : ℝ) (j : ℕ) :=
  let G := segment L (iterations L p) g a ν (vertex L p j)
  G (startsAtOne j) ++ reverseWord (G (!startsAtOne j))

variable (g : Fin q → Profile) (a : Fin q → ℝ)

theorem part_len (L : ℕ) (ν w : ℝ) (e : Bool) (m : ℕ) :
    (part L g a ν w e m).length = q := by
  simp only [part,seed,linearSeed,indices,List.length_map,List.length_ofFn]

theorem segment_eq (L J : ℕ) (ν w : ℝ) (e : Bool) :
    segment L J g a ν w e = (List.range J).flatMap (part L g a ν w e) := by
  simp only [segment,gridWord,pow_one]
  rfl

theorem segment_len (L J : ℕ) (ν w : ℝ) (e : Bool) :
    (segment L J g a ν w e).length = J*q := by
  rw [segment_eq,row_size _ (part_len g a L ν w e)]

theorem round_len (L p : ℕ) (ν : ℝ) (j : ℕ) :
    (roundWord L p g a ν j).length = width (iterations L p) q := by
  rw [roundWord,List.length_append,reversed_size,segment_len,segment_len]
  rfl

theorem expansion (L p : ℕ) (ν s : ℝ) :
    QueryPulse.word L p g a ν s =
      scaled s ((List.range (2*L-1)).flatMap (roundWord L p g a ν)).reverse := by
  change scaled s (pulseWord (seed L g a) L 1 ν (zeta L p)).reverse = _
  rw [pulseWord,iterations_eq]
  apply congrArg (scaled s)
  apply congrArg List.reverse
  apply congrArg (fun f => (List.range (2*L-1)).flatMap f)
  funext j
  dsimp only
  by_cases h : (j+1)%2 = 0
  · rw [if_pos h,ratioWord,reverse_append,reverse_twice]
    simp only [roundWord,startsAtOne,decide_eq_true h,Bool.not_true,Bool.not_false]
    rfl
  · rw [if_neg h,ratioWord]
    simp only [roundWord,startsAtOne,decide_eq_false h,Bool.not_false,Bool.not_true]
    rfl

theorem count (L p : ℕ) (g : Fin q → Profile) (a : Fin q → ℝ) (ν s : ℝ) :
    (QueryPulse.word L p g a ν s).length = total L p q := by
  rw [expansion,scaled,List.length_map,List.length_reverse,row_size _ (round_len g a L p ν)]
  rfl

abbrev Address := ℕ × ℕ × Bool × Bool × ℕ

def item (J q j i : ℕ) : Address :=
  let r := reverseIndex (J*q) i
  (j,r/q,endpoint (startsAtOne j) (J*q) i,returning (J*q) i,r%q)

def select (L p q i : ℕ) : Address :=
  let z := total L p q-1-i
  let J := iterations L p
  item J q (z/width J q) (z%width J q)

def letter (hq : 0 < q) (u : Address) : Fin q :=
  ⟨u.2.2.2.2 % q,Nat.mod_lt _ hq⟩

def duration (L p : ℕ) (g : Fin q → Profile) (a : Fin q → ℝ)
    (ν : ℝ) (hq : 0 < q) (u : Address) : ℝ :=
  let w := vertex L p u.1
  let t := arg u.2.2.1 ν w u.2.1
  let θ := theta u.2.2.1 ν w u.2.1
  let b := x ν w * w * GridCutoff.g L t * QueryPulse.signal g a (letter hq u) t θ
  if u.2.2.2.1 then -b else b

theorem part_at (L : ℕ) (ν w : ℝ) (e : Bool) (m : ℕ) (hi : i < q) :
    (part L g a ν w e m)[i]? =
      some (⟨i,hi⟩,x ν w * w * GridCutoff.g L (arg e ν w m) *
        QueryPulse.signal g a ⟨i,hi⟩ (arg e ν w m) (theta e ν w m)) := by
  have ht : i < (indices q).length := by simpa only [indices,List.length_ofFn] using hi
  rw [part,seed,linearSeed,List.getElem?_map,List.getElem?_eq_getElem ht]
  simp only [indices,List.getElem_ofFn]
  rfl

theorem round_at (L p j : ℕ) (ν : ℝ) (hq : 0 < q) (hi : i < width (iterations L p) q) :
    let u := item (iterations L p) q j i
    (roundWord L p g a ν j)[i]? = some (letter hq u,duration L p g a ν hq u) := by
  let n := iterations L p*q
  have ht : reverseIndex n i < n := reflected_lt hi
  have hr := Nat.mod_lt (reverseIndex n i) hq
  dsimp only [roundWord]
  rw [paired _ (segment_len g a _ _ _ _) _ hi,segment_eq,
    row_at _ (part_len g a _ _ _ _) ht,part_at g a _ _ _ _ _ hr]
  simp only [duration,item,letter,Nat.mod_mod,Option.map_some]
  cases returning (iterations L p*q) i <;> rfl

theorem at_slot (hq : 0 < q) (g : Fin q → Profile) (a : Fin q → ℝ) (ν s : ℝ)
    (hi : i < total L p q) :
    (QueryPulse.word L p g a ν s)[i]? = some (letter hq (select L p q i),
      duration L p g a ν hq (select L p q i) * s) := by
  let P := (List.range (2*L-1)).flatMap (roundWord L p g a ν)
  have hp : P.length = total L p q := row_size _ (round_len g a L p ν) _
  have hr : i < P.reverse.length := by rw [List.length_reverse,hp]; exact hi
  have hz : total L p q-1-i < total L p q := by omega
  have hb := right_pos (a:=2*L-1) (b:=width (iterations L p) q) hi
  have hr' : P.reverse[i]? = P[P.length-1-i]? := by
    rw [List.getElem?_eq_getElem hr,List.getElem_reverse,
      List.getElem?_eq_getElem (by omega : P.length-1-i < P.length)]
  rw [expansion,scaled,List.getElem?_map,hr',hp]
  unfold P
  rw [row_at _ (round_len g a L p ν) hz,round_at _ _ _ _ _ _ hq (Nat.mod_lt _ hb)]
  rfl

end FourierSchur.RegisterBus.PulseTable

end
end

-- Register Bus Program Read
section

/-! The pulse address determines both the generator and the exact, unrounded
coefficient of the lemma. The same formulas include the entrance and exit
frames. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RegisterBus.Program
open OriginalAlphabet.PulseAddress (row_size row_at right_pos)
variable {q L p i n m : ℕ}

def piece (n m : ℕ) (a : Segment q) (mid : ℕ → Segment q) (b : Segment q)
    (i : ℕ) : Segment q :=
  if i < n then a else if i-n < m then mid (min (i-n) (m-1)) else b

def finiteAt (q n : ℕ) (T b : ℝ) :=
  piece n n (finiteEntry q n T b) (finiteCell q n T b) (finiteExit q n T b)

def splitAt (n : ℕ) (T b : ℝ) :=
  piece n (2*n) (splitEntry n T b) (splitCell n T b) (splitExit n T b)

theorem pieces (n m : ℕ) (a : Segment q) (mid : ℕ → Segment q) (b : Segment q) :
    List.replicate n a ++ ((List.range m).map mid ++ List.replicate n b) =
      (List.range (n+(m+n))).map (piece n m a mid b) := by
  apply List.ext_getElem
  · simp only [List.length_append,List.length_replicate,List.length_map,List.length_range]
  intro i h₁ h₂
  rw [List.getElem_map,List.getElem_range,piece]
  by_cases hi : i < n
  · rw [List.getElem_append_left (by simpa),List.getElem_replicate,if_pos hi]
  rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt hi),if_neg hi]
  simp only [List.length_replicate]
  by_cases hj : i-n < m
  · rw [List.getElem_append_left (by simpa),List.getElem_map,List.getElem_range,
      if_pos hj,min_eq_left (by omega)]
  rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt hj),List.getElem_replicate,
    if_neg hj]

theorem finite_eq (q n : ℕ) (T b : ℝ) :
    finitePlan q n T b = (List.range (3*n)).map (finiteAt q n T b) := by
  unfold finitePlan
  rw [pieces,show n+(n+n) = 3*n by omega]
  rfl

theorem split_eq (n : ℕ) (T b : ℝ) :
    splitPlan n T b = (List.range (4*n)).map (splitAt n T b) := by
  unfold splitPlan
  rw [pieces,show n+(2*n+n) = 4*n by omega]
  rfl

def order (L p q i : ℕ) := i / PulseTable.total L p q
def offset (L p q i : ℕ) := i % PulseTable.total L p q

def direction (L p : ℕ) (hq : 0 < q) (i : ℕ) :=
  PulseTable.letter hq (PulseTable.select L p q (offset L p q i))

def factor (L p : ℕ) (hq : 0 < q) (i : ℕ) (s : Segment q) :=
  PulseTable.duration L p s.g s.amp s.freq hq (PulseTable.select L p q (offset L p q i)) *
    s.gain

def clock (L p : ℕ) (hq : 0 < q) (S : ℕ → Segment q) (i : ℕ) :=
  factor L p hq i (S (order L p q i))

theorem compile_count (L p n : ℕ) (S : ℕ → Segment q) :
    (compile L p ((List.range n).map S)).length = n*PulseTable.total L p q := by
  rw [compile,List.flatMap_map]
  exact row_size _ (fun _ => PulseTable.count _ _ _ _ _ _) _

theorem compile_at (hq : 0 < q) (S : ℕ → Segment q) (hi : i < n*PulseTable.total L p q) :
    (compile L p ((List.range n).map S))[i]? =
      some (direction L p hq i,clock L p hq S i) := by
  have h (j : ℕ) : (word L p (S j)).length = PulseTable.total L p q :=
    PulseTable.count _ _ _ _ _ _
  rw [compile,List.flatMap_map,row_at _ h hi]
  exact PulseTable.at_slot hq _ _ _ _ (Nat.mod_lt _ (right_pos hi))

theorem finite_at (T b : ℝ) (hi : i < 3*n*PulseTable.total L p (q+1)) :
    let hq := Nat.succ_pos q
    (compile L p (finitePlan q n T b))[i]? =
      some (direction L p hq i,clock L p hq (finiteAt q n T b) i) := by
  rw [finite_eq]
  exact compile_at _ _ hi

theorem split_at (T b : ℝ) (hi : i < 4*n*PulseTable.total L p 3) :
    let hq := Nat.succ_pos 2
    (compile L p (splitPlan n T b))[i]? =
      some (direction L p hq i,clock L p hq (splitAt n T b) i) := by
  rw [split_eq]
  exact compile_at _ _ hi

end FourierSchur.RegisterBus.Program

end
end

-- Register Loading Retain
section

/-! The two spectator arrays are transferred to ordinary physical rows
by a fixed relabelling. Neither the logical action nor the site ordering
depends on the arbitrary enumeration of the function encoding. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.RegisterLoading
open Model NandCompiler Control OriginalAlphabet
open InteractionLayerNext.Slot (stack stack_pair rowOrder row_bits)
open InteractionLayerEvolve (cutWidth cutTag idleLetter)
open InteractionLayerRoute (Keys)
open BitCircuit (code width)
open QueryKey (keyBits)
variable {S : Type} {n M d a b : ℕ}

theorem stack_join (f : Fin a ≃ Fin b) (t : Bits n) (x : Bits b) :
    join t x ∘ stack (Equiv.refl _) f = join t (x ∘ f) := by
  funext i
  obtain ⟨i,rfl⟩ := (flat n a).surjective i
  cases i with
  | inl i =>
    simp only [Function.comp_apply,stack,Equiv.trans_apply,Equiv.symm_apply_apply,
      Equiv.sumCongr_apply,Sum.map_inl,Equiv.refl_apply]
    exact (join_left _ _ i).trans (join_left _ _ i).symm
  | inr i =>
    simp only [Function.comp_apply,stack,Equiv.trans_apply,Equiv.symm_apply_apply,
      Equiv.sumCongr_apply,Sum.map_inr]
    exact (join_right t x (f i)).trans (join_right t (x ∘ f) i).symm

abbrev SiteKey (M d : ℕ) := RoutingRecord.Word (keyBits (2*M) d) × Bool
def visible (n M d : ℕ) :=
  n + (2*M*width (SiteKey M d) + 2*M*width (Fin (d+1)))

def roll (n M d : ℕ) : Fin (visible n M d) ≃ Fin (cutWidth n M d) :=
  stack (Equiv.refl (Fin n)) (stack (rowOrder (SiteKey M d) (2*M)) (rowOrder (Fin (d+1)) (2*M)))

theorem visible_eq (n M d : ℕ) : visible n M d = cutWidth n M d :=
  by simpa only [Fintype.card_fin] using Fintype.card_congr (roll n M d)

def hotTag (e : Fin (2*M) ≃ S) (z : Keys (2*M) d) (x : S → Fin d) (t : Bits n) :
    Bits (visible n M d) :=
  join t (join
    ((GridTensorCore.read (Hot.rows (2*M) (width (SiteKey M d)))).symm (fun i => code (z i)))
    ((GridTensorCore.read (Hot.rows (2*M) (width (Fin (d+1))))).symm
      (fun i => code (idleLetter e z x i))))

theorem cutTag_roll (e : Fin (2*M) ≃ S) (z : Keys (2*M) d) (x : S → Fin d) (t : Bits n) :
    cutTag e z x t ∘ roll n M d = hotTag e z x t := by
  let A := rowOrder (SiteKey M d) (2*M)
  let B := rowOrder (Fin (d+1)) (2*M)
  refine (stack_join (stack A B) t (code (z,idleLetter e z x))).trans ?_
  apply congrArg (join t)
  exact (stack_pair A B z (idleLetter e z x)).trans
    (congrArg₂ join (row_bits z) (row_bits (idleLetter e z x)))

end FourierSchur.RegisterLoading

end
end

-- Ordering Circuit Spectator
section

/-! The compact length field is an untouched spectator between the packed
alphabet and fresh workspace. The installed transformation is exact on the
entire tensor product with the spectator. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.InteractionLayerNext.Order
open Model Control ShuffleLift
open NandCompiler (ket join zeros clean_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters)
open SmallUniform (nplus uniform_place binary_k)
open scoped Classical
variable {n t a : ℕ}

def spectator (n t a : ℕ) : Layout (n+t+a) (n+a) t :=
  QueryPhysical.wires (flat n t) a

def spectatorAt (n t i : ℕ) : ℕ := if i < n then i else n+t+(i-n)

theorem spectator_at (i : Fin (n+a)) :
    (spectator n t a (.inl i)).val = spectatorAt n t i.val := by
  have e : spectator n t a = Slot.widen (flat n t) (a:=a) rfl := by
    apply Equiv.ext
    intro j
    cases j <;> rfl
  rw [e,Slot.widen_active,spectatorAt]
  split <;> rfl

theorem spectatorAt_fast {N T : ℕ → ℕ} (hn : Fast N) (ht : Fast T) :
    Fast (fun z : ℕ × ℕ => spectatorAt (N z.1) (T z.1) z.2) := by
  have h := fast_id (α:=ℕ × ℕ)
  have hn' := hn.comp h.fst
  exact A2TM.choose (p:=fun z : ℕ × ℕ => z.2 < N z.1)
    (EffectiveLibraryBinary.nat_lt.comp (h.snd.pair hn')) h.snd
    (nplus (nplus hn' (ht.comp h.fst)) (EffectiveLibraryBinary.nat_sub.comp (h.snd.pair hn')))

def install (t : ℕ) (c : Circuit (n+a)) : Circuit (n+t+a) :=
  place (spectator n t a) c

theorem install_printed {N T A : ℕ → ℕ} {C : ∀ q, Circuit (N q + A q)}
    (hn : Fast N) (ht : Fast T) (ha : Fast A)
    (hc : Model.Generation.Uniform parameters (fun q => N q + A q) C) :
    Printed (fun q => ⟨N q + T q + A q,install (n:=N q) (a:=A q) (T q) (C q)⟩) := by
  have hw := nplus (nplus hn ht) ha
  have hk := binary_k C
  have hu := (TMPlaceCore.fast_unsigned.comp hw).apply (u:=Prod.fst) hk
  have hp := uniform_place (u:=fun q => N q + T q + A q) (a:=T) hc
    (fun q => spectator (N q) (T q) (A q)) id
    (fun q => spectatorAt (N q) (T q)) (spectatorAt_fast hn ht)
    (fun _ _ => spectator_at _) hu hk
  exact ⟨hw,hp,TMAdjoint.uniform_dagger hp⟩

theorem spectator_clean (x : Bits n) (b : Bits t) :
    clean (n+t) a (ket (join x b)) = slot (spectator n t a) b (ket (join x (zeros a))) := by
  have e : ket (join x b) = slot (flat n t) b (ket x) := (slot_ket _ _ _).symm
  rw [e,← clean_ket]
  apply (split (spectator n t a)).injective
  apply PiLp.ext
  intro j
  rw [slot_block,spectator,QueryPhysical.split_clean,slot_block]
  split <;> simp

theorem install_run (x : Bits n) (b : Bits t) (c : Circuit (n+a)) :
    run (install (n:=n) (a:=a) t c)
      (ReachPad (Nat.le_add_right (n+t) a) (ket (join x b))) =
    slot (spectator n t a) b (run c (ket (join x (zeros a)))) := by
  rw [ReachPad_add,spectator_clean,install,slot_run]

end FourierSchur.InteractionLayerNext.Order

end
end

-- Register Bus Pulse TM
section

/-! Binary decoding uses a constant number of integer operations for a
fixed grid exponent, even if the total number of pulses is large. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace FourierSchur.RegisterBus.PulseTable
open EffectiveLibraryBits EffectiveLibraryBinary A2TM GridSymbol
open SmallUniform (nplus nprod npow)
open TMDiv (nat_div nat_mod)
open OriginalAlphabet.PulseAddress (startsAtOne reverseIndex endpoint)

section
variable {α : Type} [Data α] {i n : α → ℕ} {q : α → Bool}

theorem sub_fast (hn : Fast n) (hi : Fast i) : Fast (fun z => n z - i z) :=
  nat_sub.comp (hn.pair hi)

theorem flip_fast (hq : Fast q) : Fast (fun x => !(q x)) := by
  have he : (fun x => !(q x)) = fun x => if q x then false else true := by
    funext x
    cases q x <;> rfl
  rw [he]
  exact hq.branch (fast_const false) (fast_const true)

theorem fast_first : Fast startsAtOne := by
  have hs := nplus (fast_id (α:=ℕ)) (fast_const 1)
  exact flip_fast (nat_eq.comp ((nat_mod.comp (hs.pair (fast_const 2))).pair (fast_const 0)))

theorem fast_reverse (hn : Fast n) (hi : Fast i) :
    Fast (fun x => reverseIndex (n x) (i x)) :=
  A2TM.choose (nat_lt.comp (hi.pair hn)) hi
    (sub_fast (sub_fast hn (fast_const 1)) (sub_fast hi hn))

theorem fast_endpoint (hq : Fast q) (hn : Fast n) (hi : Fast i) :
    Fast (fun x => endpoint (q x) (n x) (i x)) :=
  A2TM.choose (nat_lt.comp (hi.pair hn)) hq (flip_fast hq)

theorem fdiv (hi : Fast i) (hn : Fast n) : Fast (fun x => i x / n x) :=
  nat_div.comp (hi.pair hn)

theorem fmod (hi : Fast i) (hn : Fast n) : Fast (fun x => i x % n x) :=
  nat_mod.comp (hi.pair hn)

end

variable {α : Type} [Data α] {L q i j J : α → ℕ} {u : α → Address}

theorem iterations_fast (p : ℕ) (hl : Fast L) :
    Fast (fun z => iterations (L z) p) := by
  have hw := nprod (npow hl 2)
    (npow hl (gridExponent (p+4)))
  exact nprod (fast_const 2) (npow hw 2)

theorem width_fast (hJ : Fast J) (hq : Fast q) :
    Fast (fun z => width (J z) (q z)) := nplus (nprod hJ hq) (nprod hJ hq)

theorem total_fast (p : ℕ) (hl : Fast L) (hq : Fast q) :
    Fast (fun z => total (L z) p (q z)) :=
  nprod (sub_fast (nprod (fast_const 2) hl) (fast_const 1))
    (width_fast (iterations_fast p hl) hq)

theorem item_fast (hJ : Fast J) (hq : Fast q) (hj : Fast j) (hi : Fast i) :
    Fast (fun z => item (J z) (q z) (j z) (i z)) := by
  have hn := nprod hJ hq
  have hr := fast_reverse hn hi
  have he := fast_endpoint (fast_first.comp hj) hn hi
  have ht := nat_le.comp (hn.pair hi)
  exact hj.pair ((fdiv hr hq).pair (he.pair (ht.pair (fmod hr hq))))

theorem select_fast (p : ℕ) (hl : Fast L) (hq : Fast q) (hi : Fast i) :
    Fast (fun z => select (L z) p (q z) (i z)) := by
  have hJ := iterations_fast p hl
  have hn := sub_fast (sub_fast (total_fast p hl hq) (fast_const 1)) hi
  have hw := width_fast hJ hq
  exact item_fast hJ hq (fdiv hn hw) (fmod hn hw)

theorem letter_fast (hq : Fast q) (hu : Fast u) (hp : ∀ z, 0 < q z) :
    Fast (fun z => (letter (hp z) (u z)).val) :=
  fmod hu.snd.snd.snd.snd hq

theorem vertex_index {L : ℕ} (hl : 1 ≤ L) (p q i : ℕ) :
    (select L p q i).1+1 ≤ 2*L := by
  let n := width (iterations L p) q
  change (total L p q-1-i)/n + 1 ≤ 2*L
  by_cases h : n = 0
  · rw [h,Nat.div_zero]
    omega
  have hp : 0 < n := by omega
  have ht : total L p q = (2*L-1)*n := rfl
  have hs : total L p q ≤ 2*L*n := ht.trans_le (Nat.mul_le_mul_right _ (by omega))
  have hb : 0 < 2*L*n := Nat.mul_pos (by omega) hp
  exact (Nat.div_lt_iff_lt_mul hp).mpr (by omega)

end FourierSchur.RegisterBus.PulseTable

end
end

-- Register Bus Numbers
section

/-! The arithmetic used below is independent of the alphabet shuffle.
As in OriginalAlphabetScheduleRealTM, one coarse absolute approximation
bounds the cancellation loss when printing a real product. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace FourierSchur.RegisterBus.Numerics
open EffectiveLibraryBits EffectiveLibraryBinary A2TM SmallEraseTM
open scoped Real
variable {α : Type} [Data α] {f g : α → ℝ} {n : α → ℕ} {b : α → Bool}

theorem natural (hn : Fast n) : Exact (fun i => (n i:ℝ)) := by
  simpa using Exact.integer (nat_cast.comp hn)

theorem exact_bound (hf : Exact f) :
    ∃ m : α → ℕ, Small m ∧ ∀ i, |f i| ≤ 2^m i := by
  obtain ⟨r,hr,he⟩ := hf
  refine ⟨_,InteractionLayerNext.bandLog_small (magnitude.comp hr.fst),fun i => ?_⟩
  obtain ⟨hd,hy⟩ := he i
  rw [hy,abs_div]
  have hh : (1:ℝ) ≤ (r i).2 := by exact_mod_cast (by omega : (1:ℤ) ≤ (r i).2)
  refine (div_le_self (abs_nonneg _) (hh.trans (le_abs_self _))).trans ?_
  have hn := Nat.le_pow_clog (by decide : 1 < 2) (r i).1.natAbs
  rw [← Int.cast_abs,← Int.natCast_natAbs]
  exact_mod_cast hn

theorem bound (hf : Printable f) :
    ∃ m : α → ℕ, Small m ∧ ∀ i, |f i| ≤ 2^m i := by
  obtain ⟨y,hy,he⟩ := hf (Small.const 0)
  obtain ⟨m,hm,hb⟩ := exact_bound hy
  refine ⟨_,hm.add (Small.const 1),fun i => ?_⟩
  have ht := abs_sub_le (f i) (y i) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at ht
  have h₁ := (he i).trans (err_one _)
  rw [pow_succ]
  linarith [hb i,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=m i)]

theorem mul (hf : Printable f) (hg : Printable g) :
    Printable (fun i => f i * g i) := by
  obtain ⟨m,hm,hf'⟩ := bound hf
  obtain ⟨n,hn,hg'⟩ := bound hg
  exact hf.mul hg (hm.add hn)
    (fun i => (hf' i).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)))
    (fun i => (hg' i).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)))

theorem pow (hf : Printable f) (k : ℕ) :
    Printable (fun i => f i ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact printable_exact Exact.one
  | succ k ih => simp only [pow_succ]; exact mul ih hf

theorem neg (hf : Printable f) : Printable (fun i => -f i) := hf.neg

theorem add (hf : Printable f) (hg : Printable g) : Printable (fun i => f i + g i) := by
  have h : (fun i => f i + g i) = fun i => f i - -g i := by simp
  rw [h]
  intro p hp
  exact hf.sub (neg hg) hp

theorem branch (hb : Fast b) (hf : Printable f) (hg : Printable g) :
    Printable (fun i => if b i then f i else g i) := by
  intro p hp
  obtain ⟨x,hx,ex⟩ := hf hp
  obtain ⟨y,hy,ey⟩ := hg hp
  have hh : Fast (fun i => decide (b i = true)) := by simpa using hb
  refine ⟨_,Exact.branch hh hx hy,fun i => ?_⟩
  dsimp only
  split <;> first | exact ex i | exact ey i

theorem angle_bound {L j : ℕ} (hL : 1 ≤ L) (hj : j+1 ≤ 2*L) :
    |π * ((j+1:ℕ):ℝ)/(2*L)| ≤ 4 := by
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  have hj' : ((j+1:ℕ):ℝ) ≤ 2*L := by exact_mod_cast hj
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  exact mul_le_mul Real.pi_le_four hj' (by positivity) (by norm_num)

end FourierSchur.RegisterBus.Numerics

end
end

-- Register Bus Turn
section

/-! The turn consumes the negative signed time register. Its masks
use precisely the enabled bit, including an enabled identity pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RegisterBus
open QuerySegmentsRotation (source)
open QuerySegmentsLayer (Full Layer)
open InteractionLayerNext (bandCount)
open InteractionLayerLedger.Comb (turnAt)
open InteractionLayerAddress (left right blankArm read_disabled read_enabled)
open InteractionLayerRoute (total)
open InteractionLayerCommon (Branch vacant index_hit)
open InteractionLayerEvolve (rects)
open InteractionLayerShare
open ElementaryFixed (val)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {M d w D m n e j : ℕ} {b on : Bool} {X : Type} {τ : ℝ}

theorem turn_branch (hd : 1 ≤ d) (k : Positive M) {x y : X → Full k.val.val d}
    (h : if on then Nat.clog 2 k.val.val = n ∧ Turn D w m b e j τ x y else x = y) :
    ∃ r : Branch hd D w n e j b k x y, r.en = on ∧ r.t = if on then -τ else 0 := by
  cases on
  · have he : x = y := h
    subst y
    refine ⟨⟨false,0,blankArm M (2^n),blankArm M (2^n),by simp,?_,?_,
      read_disabled _ _ _ _ _,?_,?_⟩,rfl,rfl⟩
    · refine ⟨fun _ => Finset.disjoint_empty_left _,fun _ _ _ => Or.inl ?_⟩
      simp [QueryCapacity.Rect.sites,rects,blankArm]

    · simp [blankArm]
    · exact fun _ _ _ => ⟨vacant _,vacant _⟩
    · intro a
      simp [total,QueryPrecision.evolution,ModeDecomposition.rotation,NormedSpace.exp_zero]
  rw [if_pos rfl] at h
  rcases h with ⟨hn,z,_,hl,hz,hb,he,i,hj,hi,ha,t,htime,ht,u,hx,hy⟩
  subst n
  subst b
  subst τ
  let R := active D d z hl hz i t ht
  refine ⟨⟨true,R.t,expandArm k.val R.P,expandArm k.val R.Q,R.ht,
    grow_pulse (k:=k.val) R.pulse,grow_zone (k:=k.val) R.zone,?_,?_,?_⟩,rfl,rfl⟩
  · rw [index_hit i hj]
    exact read_enabled (ordering M) k.val he hl i
  · intro a U
    apply guard_short (k:=k.val) hd R.pulse R.zone D R.t U
    rw [hx]
    exact Or.inr ⟨u a,rfl⟩
  intro a
  have hv : y a = total R.P R.Q d D R.t (x a) := by
    rw [hx,hy]
    let L : Layer Unit k.val.val d w m :=
      ⟨turnAt D d z hl,fun _ => 1,fun _ => one_mem _,hi,ha,fun _ => []⟩
    have hu := InteractionLayerWire.ambient L i (val t) (u a)
    have hgen : InteractionLayerWire.operator L i =
        ((D:ℝ):ℂ)⁻¹ • ∑ l, MixedConnection.coupling Prod.fst
          (left hl z.A z.B i l) (right hl z.A z.B i l) (Finset.univ : Finset (Fin d)) :=
      (InteractionLayerAddress.realize (source _) Prod.fst ((D:ℝ):ℂ)⁻¹ d hl hz.1 hz.2.1 hz.2.2 i).2.2

    rw [hgen,InteractionLayerWire.scaled] at hu
    exact hu
  rw [hv]
  exact grow_run (k:=k.val) hd R.pulse R.zone D R.t Finset.univ (x a)

theorem turn_rows {g e j : Fin (bandCount M)} {en : ℕ → Bool}
    {x y : FullFamily M d X}
    (h : ∀ k : Positive M, Fired D w m (g,.inl (b,e,j)) (en k.val.val) τ (x k) (y k))
    (hd : 1 ≤ d) :
    ∃ r : ∀ k, Branch hd D w g.val e.val j.val b k (x k) (y k),
      ∀ k, (r k).en = en k.val.val ∧ (r k).t = if en k.val.val then -τ else 0 := by
  choose r hr using fun k : Positive M =>
    turn_branch (D:=D) (w:=w) (m:=m) (b:=b) (n:=g.val) (e:=e.val) (j:=j.val)
      (x:=x k) (y:=y k) (τ:=τ) (on:=en k.val.val) hd k (h k)
  exact ⟨r,hr⟩

end FourierSchur.RegisterBus

end
end

-- Register Loading Retag
section

/-! The physical relabelling is a total equivalence of the spectator
register, also outside the span of valid key or letter words. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RegisterLoading
open Model NandCompiler
open InteractionLayerEvolve (cutWidth cutTag idleLetter)
open InteractionLayerRoute (Keys)
open BitCircuit (code)
variable {S : Type} {n M d : ℕ}

def retag (n M d : ℕ) : Bits (cutWidth n M d) ≃ Bits (cutWidth n M d) :=
  Equiv.arrowCongr ((roll n M d).symm.trans (finCongr (visible_eq n M d))) (Equiv.refl Bool)

def tag (t : Bits n) (z : Keys (2*M) d) (w : Fin (2*M) → Fin (d+1)) : Bits (cutWidth n M d) :=
  retag n M d (join t (code (z,w)))

theorem tag_eq (e : Fin (2*M) ≃ S) (z : Keys (2*M) d) (x : S → Fin d) (t : Bits n) :
    tag t z (idleLetter e z x) =
      hotTag e z x t ∘ (finCongr (visible_eq n M d)).symm := by
  rw [← cutTag_roll]
  rfl

end FourierSchur.RegisterLoading

end
end

-- Register Bus Real
section

/-! Rational approximation of the query profile functions. In particular a
large oscillatory argument is reduced using a computed integer, and the cost of
the trigonometric call is independent of the magnitude of the frequency. -/
set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RegisterBus.RealMachine
open EffectiveLibraryBits A2TM SmallEraseTM
open Numerics (add mul pow)
open scoped Real
variable {α : Type} [Data α] {f g : α → ℝ} {R : α → ℕ}

theorem e_shift (p b : ℕ) : err (p+b) * (2:ℝ)^b = err p := by
  rw [err,err,pow_add]
  field_simp

theorem reciprocal (hf : Printable f) (hb : ∀ i, 1/2 ≤ f i) :
    Printable (fun i => (f i)⁻¹) := by
  intro p hp
  obtain ⟨x,hx,he⟩ := hf (hp.add (Small.const 3))
  refine ⟨_,hx.inv,fun i => ?_⟩
  have hi : |x i - f i| ≤ err (p i+3) := he i
  have hv := e_shift (p i) 3
  have ht : 1/4 ≤ x i := by
    linarith [(abs_le.mp hi).1, err_one (p i), hb i]
  have hx₀ : 0 < x i := by linarith
  have hf₀ : 0 < f i := by linarith [hb i]
  have hy : 1/8 ≤ x i * f i := by nlinarith [hb i]
  rw [show (x i)⁻¹ - (f i)⁻¹ = (f i-x i)/(x i*f i) by field_simp,
    abs_div,abs_of_pos (mul_pos hx₀ hf₀),abs_sub_comm,div_le_iff₀ (mul_pos hx₀ hf₀)]
  have hn : 0 ≤ err (p i) := by unfold err; positivity
  linarith [mul_le_mul_of_nonneg_left hy hn]

theorem divide (hf : Printable f) (hg : Printable g) (hb : ∀ i, 1/2 ≤ g i) :
    Printable (fun i => f i / g i) := by
  simp only [div_eq_mul_inv]
  exact mul hf (reciprocal hg hb)

theorem clip (hf : Printable f) (hg : Printable g) :
    Printable (fun i => max (f i) (g i)) := by
  have he (x y : ℝ) : max x y = (x+y+Real.sqrt ((x-y)^2))/2 := by
    rw [Real.sqrt_sq_eq_abs]
    rcases le_total x y with h|h
    · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp only [he]
  intro p hp
  exact Printable.divide (add (add hf hg) (Printable.sqrt (pow (hf.sub hg) 2))) Exact.two (fun _ => by norm_num) hp

theorem cosine (hf : Printable f) : Printable (fun i => Real.cos (f i)) := by
  have hτ : Printable (fun _ : α => 2*π) := mul (printable_exact Exact.two) printable_pi
  have hp := Real.pi_pos
  have hb : (1:ℝ)/2 ≤ 2*π := by linarith [Real.pi_gt_three]
  obtain ⟨y,hy,he⟩ := divide hf hτ (fun _ => hb) (Small.const 4)
  have hn : Fast (fun i => round (y i)) := by
    simp only [round_eq]
    exact (hy.add (Exact.one.div Exact.two)).floor
  have hs : Printable (fun i => f i - round (y i) * (2*π)) := hf.sub (mul (printable_exact (Exact.integer hn)) hτ)
  have h (i : α) : |f i - round (y i) * (2*π)| ≤ 4 := by
    have hyi : |y i - f i/(2*π)| ≤ ((2:ℝ)^4)⁻¹ := he i
    have hl : |f i/(2*π) - round (y i)| ≤ (9:ℝ)/16 := by
      rw [abs_sub_comm] at hyi
      exact (abs_sub_le _ (y i) _).trans ((add_le_add hyi (abs_sub_round (y i))).trans
        (by norm_num))
    have hg : f i - round (y i) * (2*π) =
        (f i/(2*π) - round (y i)) * (2*π) := by
      rw [sub_mul,div_mul_cancel₀ _ (by positivity : (2:ℝ)*π ≠ 0)]
    rw [hg,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)*π)]
    exact (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (2:ℝ)*π)).trans
      (by linarith [Real.pi_lt_d2])
  intro p hp
  simpa only [Real.cos_sub_int_mul_two_pi] using Printable.cosine hs h hp

theorem exp_change (p R : ℕ) {x y : ℝ} (hy : |y| ≤ R)
    (hx : |x-y| ≤ err (p+(2*R+1))) : |Real.exp x - Real.exp y| ≤ err p := by
  have hy' : Real.exp y ≤ 2^(2*R) := by
    have hm : Real.exp 1 ≤ 2^2 := by
      have h := Real.abs_exp_sub_one_le (show |(1:ℝ)| ≤ 1 by norm_num)
      linarith [le_abs_self (Real.exp 1 - 1), abs_one (α:=ℝ)]
    refine (Real.exp_le_exp.mpr (le_trans (le_abs_self _) hy)).trans ?_
    simpa only [← Real.exp_nat_mul,Nat.cast_mul,Nat.cast_ofNat,mul_one,← pow_mul]
      using pow_le_pow_left₀ (Real.exp_pos 1).le hm R
  have ht := Real.abs_exp_sub_one_le (hx.trans (err_one _))
  rw [show Real.exp x - Real.exp y = (Real.exp (x-y)-1)*Real.exp y by
    rw [sub_mul,← Real.exp_add,sub_add_cancel,one_mul],abs_mul,abs_of_pos (Real.exp_pos y)]
  refine (mul_le_mul (ht.trans (mul_le_mul_of_nonneg_left hx (by norm_num))) hy'
    (Real.exp_pos _).le (by linarith [abs_nonneg (x-y)])).trans_eq ?_
  rw [← e_shift p (2*R+1),pow_succ]
  ring

theorem exponential (hf : Printable f) (hr : Small R) (hb : ∀ i, |f i| ≤ R i) :
    Printable (fun i => Real.exp (f i)) := by
  intro p hp
  obtain ⟨F,hF,h⟩ := exp_machine
  have hq := hp.add (Small.const 1)
  let m (i : α) := p i+1 + (2*R i+1)
  have hm : Small m := hq.add (((Small.const 2).mul hr).add (Small.const 1))
  obtain ⟨z,hz,he⟩ := hf.dyadic hm
  have hd := hm.add (Small.const 1)
  have ht : Fast (fun i => F (request (m i+1) (p i+1) (R i+1) (z i))) :=
    by
      have hR := hr.add (Small.const 1)
      unfold A2TM.Small at hd hq hR
      exact hF.comp ((hd.pair (hq.pair hR)).pair hz)
  refine ⟨_,exact_dyad (hq.add (Small.const 1)) ht,fun i => ?_⟩
  let x := dyad (m i+1) (z i)
  have hx : |x - f i| ≤ err (m i) := he i
  have hR : radius (R i+1) x := by
    have hv := abs_add_le (x - f i) (f i)
    rw [sub_add_cancel] at hv
    unfold radius
    push_cast
    linarith [hb i,err_one (m i)]
  refine (abs_sub_le _ (Real.exp x) _).trans ?_
  exact (add_le_add ((h (m i+1) (p i+1) (R i+1) (z i)).1 hR)
    (exp_change (p i+1) (R i) (hb i) hx)).trans_eq (err_add _)

theorem log_one_side {x y t : ℝ} (hx : 0 < x) (hy : 1/2 ≤ y) (ht : 0 ≤ t)
    (he : x - y ≤ t) : Real.log x - Real.log y ≤ 2*t := by
  have hy' : 0 < y := by linarith
  rw [← Real.log_div hx.ne' hy'.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx hy')).trans ?_
  rw [div_sub_one hy'.ne',div_le_iff₀ hy']
  nlinarith

theorem logarithm (hf : Printable f) (hb : ∀ i, 1 ≤ f i) :
    Printable (fun i => Real.log (f i)) := by
  intro p hp
  obtain ⟨F,hF,h⟩ := log_machine
  have hq := hp.add (Small.const 1)
  have hm := hq.add (Small.const 1)
  have hd := hm.add (Small.const 1)
  obtain ⟨z,hz,he⟩ := hf.dyadic hm
  have ht := fast_call hF hd hq 0 hz
  refine ⟨_,exact_dyad hm ht,fun i => ?_⟩
  let x := dyad (p i+1+1+1) (z i)
  have hx : |x - f i| ≤ err (p i+1+1) := he i
  have hs := err_add (p i+1)
  have hu := err_one (p i+1)
  have h₁ : 1/2 ≤ x := by linarith [(abs_le.mp hx).1,hb i]
  have h₂ : 1/2 ≤ f i := by linarith [hb i]
  have ha : 0 < x := by linarith
  have hd' : 0 < f i := by linarith
  have hn : 0 ≤ err (p i+1+1) := (abs_nonneg _).trans hx
  have hm' : |Real.log x - Real.log (f i)| ≤ err (p i+1) := by
    rw [abs_le]
    have h₃ := log_one_side ha h₂ hn (abs_le.mp hx).2
    have h₄ := log_one_side hd' h₁ hn ((abs_le.mp ((abs_sub_comm (f i) x).trans_le hx)).2)
    constructor <;> linarith
  refine (abs_sub_le _ (Real.log x) _).trans ?_
  exact (add_le_add ((h (p i+1+1+1) (p i+1) 0 (z i)).1 ha) hm').trans_eq (err_add _)

end FourierSchur.RegisterBus.RealMachine

end
end

-- Main Physical Store
section

set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open Model Control NandCompiler SchurControl PulseRoutePlace GridFlagAux
open ShuffleLift (slot slot_ket)
open InteractionLayerNext.Slot (stack)
open QueryPhysical
variable {n m a : ℕ}

theorem bits_perm (σ : Equiv.Perm (Fin a)) (r : Bits a) (x : Bits n) :
    pack (turn (flat a n)) (r ∘ σ) x ∘ (stack σ (Equiv.refl (Fin n))).symm =
      pack (turn (flat a n)) r x := by
  rw [pack_turn,pack_turn]
  funext i
  obtain ⟨j,rfl⟩ := (stack σ (Equiv.refl (Fin n))).surjective i
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  obtain ⟨i,rfl⟩ := (flat a n).surjective j
  cases i <;> simp only [stack,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,
    Sum.map_inl,Sum.map_inr,Equiv.refl_apply,pack_left,pack_right,Function.comp_apply]

theorem slot_perm (σ : Equiv.Perm (Fin a)) (r : Bits a) (v : Space n) :
    transport (stack σ (Equiv.refl (Fin n))) (slot (turn (flat a n)) (r ∘ σ) v) =
      slot (turn (flat a n)) r v := by
  rw [← NandCompiler.expand v]
  simp only [map_sum,map_smul,slot_ket,transport_ket,bits_perm]

theorem store_perm {J : Type} [Fintype J] (σ : Equiv.Perm (Fin a))
    (τ : J → Bits a) (v : J → Space n) :
    transport (stack σ (Equiv.refl (Fin n))) (store (fun j => τ j ∘ σ) v) =
      store τ v := by
  unfold store
  rw [map_sum]
  exact Finset.sum_congr rfl (fun j _ => slot_perm σ _ _)

theorem relabel_price {g : ℕ} {l : List ℕ} {lib : Library} {c : Circuit n}
    (hp : Billed (Extended lib) c g l) (σ : Equiv.Perm (Fin n)) :
    Billed (Extended lib) (relabel σ c) g l := by
  rw [← InteractionLayerNext.Order.placed]
  exact hp.place _

end FourierSchur.MainPhysical.Digital

end
end

-- Register Bus Profile
section

/-! Actual functions of the finite and oscillatory charts at the address
of a query pulse. The geometric mesh is computed by a single exponential,
including when its position is far from the origin. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RegisterBus.RealMachine
open EffectiveLibraryBits A2TM SmallEraseTM
open Numerics (add mul neg branch natural)
open QuerySegments (Mesh location edge stretch start cutoff sample)
open QueryCoefficients (Profile logistic value)
open scoped Real
variable {α : Type} [Data α] {T d δ t θ u z : α → ℝ} {R n i : α → ℕ} {b : α → Bool}

theorem logistic_printable (hu : Printable u) (hr : Small R) (hb : ∀ i, |u i| ≤ R i) :
    Printable (fun i => logistic (u i)) := by
  have hx : Printable _ := exponential (neg hu) hr (fun i => by rw [abs_neg]; exact hb i)
  unfold logistic
  intro idx hf₂
  exact reciprocal (add (printable_exact Exact.one) hx)
    (fun i => by linarith [Real.exp_pos (-u i)]) hf₂

theorem finite_printable (hb : Fast b) (hu : Printable u) (hd : Printable d)
    (ht : Printable t) (hr : Small R)
    (h₁ : ∀ i, |u i| ≤ R i) (h₂ : ∀ i, |d i| ≤ 1/2) (h₃ : ∀ i, |t i| ≤ 1) :
    Printable (fun i => value (.finite (b i) (u i) (d i)) (t i) (θ i)) := by
  have h : Printable (fun i => logistic (u i + d i * t i)) := by
    refine logistic_printable (add hu (mul hd ht)) (hr.add (Small.const 1)) ?_
    intro i
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,Nat.cast_add,Nat.cast_one]
    exact add_le_add (h₁ i) ((mul_le_mul (h₂ i) (h₃ i) (abs_nonneg _) (by norm_num)).trans
      (by norm_num))
  intro idx hf₂
  exact branch hb (Printable.sub (printable_exact Exact.one) h) (neg h) hf₂

theorem three : Exact (fun _ : α => (3:ℝ)) := by
  simpa using (Small.const (α:=α) 3).exact

theorem sample_printable {s : α → Fin 3} (hs : Fast (fun i => (s i).val)) :
    Printable (fun i => sample (s i)) := by
  have h : Printable _ := mul (printable_exact Exact.two) (printable_pi (α:=α))
  intro idx hf₂
  exact mul (printable_exact (natural hs)) (h.divide three (fun _ => by norm_num)) hf₂

theorem infinite_printable (hz : Printable z) (hu : Printable u) (hd : Printable d)
    (ht : Printable t) (hθ : Printable θ) (h₂ : ∀ i, |d i| ≤ 1/2) (h₃ : ∀ i, |t i| ≤ 1) :
    Printable (fun i => value (.infinite (z i) (u i) (d i)) (t i) (θ i)) := by
  have hc : Printable _ := cosine (Printable.sub (add hz hθ) hu)
  have hw : Printable _ := add (printable_exact Exact.one) (mul (printable_exact Exact.two) hc)
  have hf : Printable _ := hw.divide three (fun _ => by norm_num)
  intro idx hf₂
  refine divide hf (add (printable_exact Exact.one) (mul hd ht)) ?_ hf₂
  intro i
  have ha : |d i*t i| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul (h₂ i) (h₃ i) (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
  linarith [(abs_le.mp ha).1]

theorem edge_printable (ht : Printable T) (hr : Small R)
    (h₀ : ∀ i, 1 ≤ T i) (h₁ : ∀ i, T i ≤ R i) :
    Printable (fun i => edge (T i)) := by
  have he : Printable _ := exponential ht hr (fun i => by rw [abs_of_nonneg (zero_le_one.trans (h₀ i))]; exact h₁ i)
  intro idx hf₂
  exact logarithm (he.sub (printable_exact Exact.one))
    (fun i => by linarith [Real.add_one_le_exp (T i),h₀ i]) hf₂

theorem hstep_printable (ht : Printable T) (hr : Small R) (hn : Fast n)
    (hm : ∀ i, Mesh (T i) (δ i) (n i)) (h₁ : ∀ i, T i ≤ R i) :
    Printable (fun i => 2*edge (T i)/n i) := by
  have he : Printable _ := edge_printable ht hr (fun i => (hm i).long) h₁
  intro idx hf₂
  exact Printable.divide (mul (printable_exact Exact.two) he) (natural hn) (fun i => by
    exact_mod_cast (show 1 ≤ n i from (hm i).nonzero)) hf₂

theorem location_printable (ht : Printable T) (hr : Small R) (hn : Fast n) (hi : Fast i)
    (hm : ∀ i, Mesh (T i) (δ i) (n i)) (h₁ : ∀ i, T i ≤ R i) :
    Printable (fun j => location (T j) (n j) (i j)) := by
  have he : Printable _ := edge_printable ht hr (fun i => (hm i).long) h₁
  intro idx hf₂
  exact add (neg he) (mul (hstep_printable ht hr hn hm h₁) (printable_exact (natural hi))) hf₂

theorem stretch_printable (ht : Printable T) (hr : Small R) (hn : Fast n)
    (hm : ∀ i, Mesh (T i) (δ i) (n i)) (h₁ : ∀ i, T i ≤ R i) :
    Printable (fun i => stretch (T i) (n i)) := by
  have hp (i : α) : (1:ℝ) ≤ n i := by exact_mod_cast (show 1 ≤ n i from (hm i).nonzero)
  have he : Printable _ := ht.divide (natural hn) hp
  have hv (i : α) : |T i/(n i:ℝ)| ≤ R i := by
    have hl := zero_le_one.trans (hm i).long
    rw [abs_of_nonneg (div_nonneg hl (Nat.cast_nonneg _))]
    exact (div_le_self hl (hp i)).trans (h₁ i)
  intro idx hf₂
  exact Printable.sub (exponential he hr hv) (printable_exact Exact.one) hf₂

theorem start_eq (T : ℝ) (n i : ℕ) :
    start T n i = Real.exp (-T + (i:ℝ)*(T/n)) := by
  rw [start,cutoff,stretch,Real.exp_add,Real.exp_nat_mul,show 1+(Real.exp (T/n)-1) = Real.exp (T/n) by ring]

theorem start_printable (ht : Printable T) (hr : Small R) (hn : Fast n) (hi : Fast i)
    (hm : ∀ i, Mesh (T i) (δ i) (n i)) (h₁ : ∀ i, T i ≤ R i)
    (h₂ : ∀ j, i j < 2*n j) :
    Printable (fun j => start (T j) (n j) (i j)) := by
  have hp (i : α) : (1:ℝ) ≤ n i := by exact_mod_cast (show 1 ≤ n i from (hm i).nonzero)
  have he : Printable _ := ht.divide (natural hn) hp
  simp only [start_eq]
  intro idx hf₂
  refine exponential (add (neg ht) (mul (printable_exact (natural hi)) he)) hr ?_ hf₂
  intro j
  have hh := ((hm j).start_mem (i j) (h₂ j)).2
  rw [start_eq,Real.exp_le_exp] at hh
  have ht₀ := zero_le_one.trans (hm j).long
  have hp₀ : 0 ≤ (i j:ℝ)*(T j/n j) := by positivity
  rw [abs_le]
  constructor <;> linarith [h₁ j]

end FourierSchur.RegisterBus.RealMachine

end
end

-- Register Bus Pulse Read
section

/-! Evaluation of a single linear seed at a binary address. The full frequency
enters the phase, whereas the envelope is evaluated at the clipped time. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RegisterBus.PulseTable
open EffectiveLibraryBits A2TM GridSymbol SmallEraseTM
open SmallUniform (nplus)
open OriginalAlphabet.PulseAddress.Cutoff (printable_g)
open Numerics (add mul neg pow natural branch angle_bound)
open QueryCoefficients (Profile value)
open scoped Real
variable {α : Type} [Data α] {L j m i q : α → ℕ} {e : α → Bool} {u : α → Address}
  {ν w : α → ℝ}

theorem vertex_printable (p : ℕ) (hl : Small L) (hp : ∀ i, 1 ≤ L i)
    (hf : Fast j) (hj : ∀ i, j i+1 ≤ 2*L i) :
    Printable (fun i => vertex (L i) p (j i)) := by
  have hz : Exact (fun i => zeta (L i) p) :=
    (hl.exact.pow (Small.const (gridExponent (p+4)))).inv
  have hπ : Printable (fun i => π * ((j i+1:ℕ):ℝ)) :=
    mul printable_pi (printable_exact (natural (nplus hf (fast_const 1))))
  have hh (i : α) : (1:ℝ) ≤ 2*L i := by
    exact_mod_cast (show 1 ≤ 2*L i by have := hp i; omega)
  have ht : Printable (fun i => π*((j i+1:ℕ):ℝ)/(2*L i)) :=
    hπ.divide (Exact.two.mul hl.exact) hh
  intro r hr
  exact mul (printable_exact hz) (pow (ht.sine (fun i => angle_bound (hp i) (hj i))) 2) hr

theorem vertex_nonneg (L p j : ℕ) : 0 ≤ vertex L p j := by
  unfold vertex Pulse.scale zeta
  positivity

theorem arg_abs {ν w : ℝ} (hν : 0 ≤ ν) (hw : 0 ≤ w) (e : Bool) (m : ℕ) :
    |arg e ν w m| ≤ 1 := by
  rw [arg,abs_le]
  refine ⟨le_max_left _ _,max_le (by norm_num) ?_⟩
  have h : 0 ≤ x ν w := by unfold x; positivity
  refine (sub_le_self _ (by positivity : 0 ≤ (m+1:ℝ)*w*x ν w)).trans ?_
  split <;> norm_num

theorem x_printable (hn : Printable ν) (hp : ∀ i, 0 ≤ ν i) (hw : Printable w) :
    Printable (fun i => x (ν i) (w i)) := by
  have h : Printable _ := add (printable_exact Exact.one) hn
  intro idx hf₂
  exact add (RealMachine.divide (printable_exact Exact.one) h
    (fun i => by linarith [hp i])) hw hf₂

theorem arg_printable (hn : Printable ν) (hp : ∀ i, 0 ≤ ν i) (hw : Printable w)
    (he : Fast e) (hm : Fast m) :
    Printable (fun i => arg (e i) (ν i) (w i) (m i)) := by
  have ha : Printable (fun i => if e i then (1:ℝ) else 0) :=
    branch he (printable_exact Exact.one) (printable_exact Exact.zero)
  have hb : Printable (fun i => (m i:ℝ)+1) := printable_exact ((natural hm).add Exact.one)
  intro idx hf₂
  exact RealMachine.clip (neg (printable_exact Exact.one))
    (ha.sub (mul (mul hb hw) (x_printable hn hp hw))) hf₂

theorem theta_printable (hn : Printable ν) (hp : ∀ i, 0 ≤ ν i) (hw : Printable w)
    (he : Fast e) (hm : Fast m) :
    Printable (fun i => theta (e i) (ν i) (w i) (m i)) := by
  have ha : Printable (fun i => if e i then (1:ℝ) else 0) :=
    branch he (printable_exact Exact.one) (printable_exact Exact.zero)
  have hb : Printable (fun i => (m i:ℝ)+1) := printable_exact ((natural hm).add Exact.one)
  have hc : Printable _ := RealMachine.divide hn (add (printable_exact Exact.one) hn)
    (fun i => by linarith [hp i])
  intro idx hf₂
  exact Printable.sub (mul hn ha) (mul (mul hb hw) hc) hf₂

def Readable (g : α → Profile) :=
  ∀ {t θ : α → ℝ}, Printable t → Printable θ → (∀ i, |t i| ≤ 1) →
    Printable (fun i => value (g i) (t i) (θ i))

theorem read_constant : Readable (fun _ : α => .constant) :=
  fun {_ _} _ _ _ => printable_exact Exact.one

theorem read_finite {d : α → ℝ} {R : α → ℕ} (he : Fast e) (hw : Printable w)
    (hd : Printable d) (hr : Small R) (hb : ∀ i, |w i| ≤ R i) (hs : ∀ i, |d i| ≤ 1/2) :
    Readable (fun i => .finite (e i) (w i) (d i)) :=
  fun {_ θ} ht _ h => RealMachine.finite_printable (θ:=θ) he hw hd ht hr hb hs h

theorem read_infinite {d : α → ℝ} {s : α → Fin 3} (hw : Printable w)
    (he : Fast (fun i => (s i).val)) (hd : Printable d) (hs : ∀ i, |d i| ≤ 1/2) :
    Readable (fun i => .infinite (w i) (QuerySegments.sample (s i)) (d i)) :=
  fun {_ _} ht hθ h => RealMachine.infinite_printable hw
    (RealMachine.sample_printable (s:=s) he) hd ht hθ hs h

theorem duration_printable (p : ℕ)
    (g : ∀ i, Fin (q i) → Profile) (a : ∀ i, Fin (q i) → ℝ) (hq : ∀ i, 0 < q i)
    (hl : Small L) (hp : ∀ i, 1 ≤ L i)
    (hn : Printable ν) (hν : ∀ i, 0 ≤ ν i) (hu : Fast u) (hj : ∀ i, (u i).1+1 ≤ 2*L i)
    (hg : Readable (fun i => g i (letter (hq i) (u i))))
    (ha : Printable (fun i => a i (letter (hq i) (u i)))) :
    Printable (fun i => duration (L i) p (g i) (a i) (ν i) (hq i) (u i)) := by
  let w := fun i => vertex (L i) p (u i).1
  have hw : Printable w := vertex_printable p hl hp hu.fst hj
  have he := hu.snd.snd.fst
  have hm := hu.snd.fst
  have ht : Printable _ := arg_printable hn hν hw he hm
  have hθ : Printable _ := theta_printable hn hν hw he hm
  have hv : Printable _ := hg ht hθ (fun i => arg_abs (hν i) (vertex_nonneg _ _ _) _ _)
  have hG : Printable _ := printable_g hl hp ht
  have h : Printable _ := mul (mul (mul (x_printable hn hν hw) hw) hG) (mul ha hv)
  intro idx hf₂
  exact branch hu.snd.snd.snd.fst (neg h) h hf₂

theorem slot_printable (p : ℕ)
    (g : ∀ z, Fin (q z) → Profile) (a : ∀ z, Fin (q z) → ℝ)
    (hq : ∀ z, 0 < q z) (hb : Fast q) (hl : Small L) (hp : ∀ z, 1 ≤ L z)
    (hn : Printable ν) (hν : ∀ z, 0 ≤ ν z) (hi : Fast i)
    (hg : Readable (fun z => g z (letter (hq z) (select (L z) p (q z) (i z)))))
    (ha : Printable (fun z => a z (letter (hq z) (select (L z) p (q z) (i z))))) :
    Printable (fun z => duration (L z) p (g z) (a z) (ν z) (hq z)
      (select (L z) p (q z) (i z))) :=
  duration_printable p g a hq hl hp hn hν (select_fast p hl.binary hb hi)
    (fun z => vertex_index (hp z) _ _ _) hg ha

end FourierSchur.RegisterBus.PulseTable

end
end

-- Register Bus Program TM
section

/-! Binary segment selection and polynomial time approximation of the
actual coefficient at every finite and oscillatory program address. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.RegisterBus.Program
open EffectiveLibraryBits EffectiveLibraryBinary A2TM SmallEraseTM
open SmallUniform (min_binary)
open SmallUniform (nplus nprod)
open Numerics (add mul neg natural branch)
open PulseTable (fdiv fmod sub_fast)
open QuerySegments (Mesh location start stretch edge)
open QueryCoefficients (Profile)
variable {α : Type} [Data α] {L q i n m j R : α → ℕ} {T b δ : α → ℝ} {p : ℕ}

theorem branch_if {f g : α → ℝ} {P : α → Prop} [DecidablePred P]
    (hb : Fast (fun z => decide (P z))) (hf : Printable f) (hg : Printable g) :
    Printable (fun z => if P z then f z else g z) := by
  intro idx hf₂
  simpa only [decide_eq_true_eq] using branch hb hf hg hf₂

theorem order_fast (p : ℕ) (hl : Fast L) (hq : Fast q) (hi : Fast i) :
    Fast (fun z => order (L z) p (q z) (i z)) :=
  fdiv hi (PulseTable.total_fast p hl hq)

theorem offset_fast (p : ℕ) (hl : Fast L) (hq : Fast q) (hi : Fast i) :
    Fast (fun z => offset (L z) p (q z) (i z)) :=
  fmod hi (PulseTable.total_fast p hl hq)

theorem direction_fast (p : ℕ) (hl : Fast L) (hq : Fast q) (hi : Fast i)
    (hp : ∀ z, 0 < q z) :
    Fast (fun z => (direction (L z) p (hp z) (i z)).val) :=
  PulseTable.letter_fast hq (PulseTable.select_fast p hl hq (offset_fast p hl hq hi)) hp

theorem factor_printable (p : ℕ) (S : ∀ z, Segment (q z))
    (hl : Small L) (hp : ∀ z, 1 ≤ L z)
    (hq : Fast q) (hq₀ : ∀ z, 0 < q z) (hi : Fast i)
    (hg : PulseTable.Readable (fun z => (S z).g (direction (L z) p (hq₀ z) (i z))))
    (ha : Printable (fun z => (S z).amp (direction (L z) p (hq₀ z) (i z))))
    (hn : Printable (fun z => (S z).freq)) (hν : ∀ z, 0 ≤ (S z).freq)
    (hs : Printable (fun z => (S z).gain)) :
    Printable (fun z => factor (L z) p (hq₀ z) (i z) (S z)) :=
  mul (PulseTable.slot_printable p (fun z => (S z).g) (fun z => (S z).amp)
    hq₀ hq hl hp hn hν (offset_fast p hl.binary hq hi) hg ha) hs

theorem flat_printable (p : ℕ) (a : ∀ z, Fin (q z) → ℝ)
    (hl : Small L) (hp : ∀ z, 1 ≤ L z) (hq : Fast q) (hq₀ : ∀ z, 0 < q z)
    (hi : Fast i) (ha : Printable (fun z => a z (direction (L z) p (hq₀ z) (i z))))
    (hb : Printable b) :
    Printable (fun z => factor (L z) p (hq₀ z) (i z) (flat (a z) (b z))) :=
  factor_printable p (fun z => flat (a z) (b z)) hl hp hq hq₀ hi
    PulseTable.read_constant ha (printable_exact Exact.zero) (fun _ => le_rfl) hb

theorem piece_printable (p : ℕ) (a b : ∀ z, Segment (q z))
    (mid : ∀ z, ℕ → Segment (q z)) (hl : Fast L) (hq : Fast q)
    (hq₀ : ∀ z, 0 < q z) (hi : Fast i) (hn : Fast n) (hm : Fast m) (hm₀ : ∀ z, 0 < m z)
    (ha : Printable (fun z => factor (L z) p (hq₀ z) (i z) (a z)))
    (hb : Printable (fun z => factor (L z) p (hq₀ z) (i z) (b z)))
    (hc : ∀ j : α → ℕ, Fast j → (∀ z, j z < m z) →
      Printable (fun z => factor (L z) p (hq₀ z) (i z) (mid z (j z)))) :
    Printable (fun z => clock (L z) p (hq₀ z) (piece (n z) (m z) (a z) (mid z) (b z)) (i z)) := by
  have hu := order_fast p hl hq hi
  have hj := sub_fast hu hn
  have hk := min_binary hj (sub_fast hm (fast_const 1))
  simp only [clock,piece,apply_ite (factor _ _ _ _)]
  intro idx hf₂
  exact branch_if (nat_lt.comp (hu.pair hn)) ha
    (branch_if (nat_lt.comp (hj.pair hm))
      (hc _ hk (fun z => (min_le_right _ _).trans_lt (by have := hm₀ z; omega))) hb) hf₂

theorem first_scale (ht : Printable T) (hn : Fast n) (hn₀ : ∀ i, 0 < n i)
    (hb : Printable b) : Printable (fun i => (-T i / n i)*b i) :=
  mul (Printable.divide (neg ht) (natural hn) (fun i => by exact_mod_cast (show 1 ≤ n i from hn₀ i))) hb

theorem fin_zero {v : ∀ z, Fin (q z + 1)} (hv : Fast (fun z => (v z).val)) :
    Fast (fun z => decide (v z = 0)) := by
  simp only [Fin.ext_iff,Fin.val_zero]
  exact nat_eq.comp (hv.pair (fast_const 0))

theorem finite_printable (p : ℕ) (hl : Small L) (hp : ∀ z, 1 ≤ L z) (hq : Fast q)
    (hi : Fast i) (hn : Fast n) (ht : Printable T) (hb : Printable b)
    (hr : Small R) (hu : ∀ z, T z ≤ R z) (hm : ∀ z, Mesh (T z) (δ z) (n z)) :
    Printable (fun z => clock (L z) p (Nat.succ_pos (q z))
      (finiteAt (q z) (n z) (T z) (b z)) (i z)) := by
  have hv := nplus hq (fast_const 1)
  have hq₀ (z : α) := Nat.succ_pos (q z)
  have hn₀ (z : α) := (hm z).nonzero
  have hd := direction_fast p hl.binary hv hi hq₀
  have he := fin_zero (q:=q) (v:=fun z => direction (L z) p (hq₀ z) (i z)) hd
  have h₁ : Printable _ := printable_exact (Exact.one (α:=α))
  have h₀ : Printable _ := printable_exact (Exact.zero (α:=α))
  intro idx hf₂
  refine piece_printable p (fun z => finiteEntry (q z) (n z) (T z) (b z))
    (fun z => finiteExit (q z) (n z) (T z) (b z))
    (fun z => finiteCell (q z) (n z) (T z) (b z))
    hl.binary hv hq₀ hi hn hn hn₀ ?_ ?_ ?_ hf₂
  · intro idx hf₂
    exact flat_printable p (fun _ i => if i = 0 then 0 else 1) hl hp hv hq₀ hi
      (branch_if he h₀ h₁) (first_scale ht hn hn₀ hb) hf₂
  · have hs : Printable _ := ht.divide (natural hn) (fun z => by exact_mod_cast (show 1 ≤ n z from hn₀ z))
    intro idx hf₂
    exact flat_printable p (fun _ i => if i = 0 then 1 else 0) hl hp hv hq₀ hi
      (branch_if he h₁ h₀) (mul hs hb) hf₂
  · intro j hj hj₀
    have hs : Printable _ := RealMachine.hstep_printable ht hr hn hm hu
    have hc : Printable _ := RealMachine.location_printable ht hr hn hj hm hu
    intro idx hf₂
    refine factor_printable p (fun z => finiteCell (q z) (n z) (T z) (b z) (j z))
      hl hp hv hq₀ hi ?_ h₁ h₀ (fun _ => le_rfl) (mul hs hb) hf₂
    have he' : Fast (fun z => decide (direction (L z) p (hq₀ z) (i z) ≠ 0)) := by
      simpa only [ne_eq,decide_not] using PulseTable.flip_fast he
    intro t θ ht' hθ hh idx' hidx'
    exact PulseTable.read_finite he' hc hs hr
      (fun z => ((hm z).location_bound (j z) (hj₀ z)).trans (hu z))
      (fun z => (hm z).step.trans (hm z).short) ht' hθ hh hidx'

theorem oscillatory_printable (p : ℕ) (hl : Small L) (hp : ∀ z, 1 ≤ L z)
    (hi : Fast i) (hn : Fast n) (ht : Printable T) (hb : Printable b)
    (hr : Small R) (hu : ∀ z, T z ≤ R z) (hm : ∀ z, Mesh (T z) (δ z) (n z)) :
    Printable (fun z => clock (L z) p (Nat.succ_pos 2)
      (splitAt (n z) (T z) (b z)) (i z)) := by
  have hv := fast_const (α:=α) 3
  have hq₀ (_ : α) := Nat.succ_pos 2
  have hn₀ (z : α) := (hm z).nonzero
  have hd := direction_fast p hl.binary hv hi hq₀
  have he := fin_zero (q:=fun _ => 2) (v:=fun z => direction (L z) p (hq₀ z) (i z)) hd
  have h₁ : Printable _ := printable_exact (Exact.one (α:=α))
  have h₀ : Printable _ := printable_exact (Exact.zero (α:=α))
  have hf : Printable _ := first_scale ht hn hn₀ hb
  intro idx hf₂
  refine piece_printable p (fun z => splitEntry (n z) (T z) (b z))
    (fun z => splitExit (n z) (T z) (b z)) (fun z => splitCell (n z) (T z) (b z))
    hl.binary hv hq₀ hi hn (nprod (fast_const 2) hn)
    (fun z => Nat.mul_pos (by decide) (hn₀ z)) ?_ ?_ ?_ hf₂
  · intro idx hf₂
    exact flat_printable p (fun _ i => if i = 0 then 1 else 0) hl hp hv hq₀ hi
      (branch_if he h₁ h₀) hf hf₂
  · intro idx hf₂
    exact flat_printable p (fun _ _ => 1/3) hl hp hv hq₀ hi
      (printable_exact (Exact.one.div RealMachine.three)) hf hf₂
  · intro j hj hj₀
    have hs : Printable _ := RealMachine.stretch_printable ht hr hn hm hu
    have hc : Printable _ := RealMachine.start_printable ht hr hn hj hm hu hj₀
    intro idx hf₂
    refine factor_printable p (fun z => splitCell (n z) (T z) (b z) (j z))
      hl hp hv hq₀ hi ?_ h₁ (mul hc hs)
      (fun z => mul_nonneg ((hm z).start_pos (j z)).le (hm z).stretch_bounds.1)
      (mul hs hb) hf₂
    refine PulseTable.read_infinite
      (s:=fun z => direction (L z) p (hq₀ z) (i z)) hc hd hs ?_
    intro z
    rw [abs_of_nonneg (hm z).stretch_bounds.1]
    exact (hm z).stretch_bounds.2.trans (hm z).short

end FourierSchur.RegisterBus.Program

end
end

-- Interaction Layer General Retag
section

/-! A permutation of the retained tag induces the same permutation of
the external registers of each job. No implementation of the abstract
permutation is needed. The load network may use its own row order. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Slot
open Model Control QueryPhysical OriginalAlphabet
open NandCompiler (ket)
open InteractionLayerRoute (SlotBits)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {M n p D : ℕ} {l : List Item} {X : Type}

theorem permute_exists (p : ℕ) (hd : l.Nodup) (f : Bits n ≃ Bits n) :
    ∃ g : Bits (span p n l) ≃ Bits (span p n l), ∀ u : SlotBits p, ∀ z,
      g (rows₀ p (payload u) z l) = rows₀ p (payload u) (f z) l := by
  choose U Z hw using physical_full p n hd
  let F := fun x => rows₀ p (payload (U x)) (f (Z x)) l
  have he (u : SlotBits p) (z : Bits n) :
      F (rows₀ p (payload u) z l) = rows₀ p (payload u) (f z) l := by
    obtain ⟨h,h'⟩ := (physical_eq _ _ _ _ _).mp (hw (rows₀ p (payload u) z l))
    exact (physical_eq _ _ _ _ _).mpr ⟨congrArg f h,h'⟩
  have ha : Function.Injective F := by
    intro x y h
    obtain ⟨hz,hu⟩ := (physical_eq _ _ _ _ _).mp h
    exact (hw x).symm.trans (((physical_eq _ _ _ _ _).mpr ⟨f.injective hz,hu⟩).trans (hw y))
  have hb : Function.Surjective F := by
    intro x
    obtain ⟨u,z,rfl⟩ := physical_full p n hd x
    exact ⟨_,(he u (f.symm z)).trans (by rw [Equiv.apply_symm_apply])⟩
  exact ⟨Equiv.ofBijective F ⟨ha,hb⟩,he⟩

def relocate (p : ℕ) (hd : l.Nodup) (f : Bits n ≃ Bits n) :=
  (permute_exists p hd f).choose

def retag (p : ℕ) (hd : l.Nodup) (f : Bits n ≃ Bits n) :
    Space (span p n l) ≃ₗᵢ[ℂ] Space (span p n l) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (relocate p hd f)

theorem retag_rows (hd : l.Nodup) (f : Bits n ≃ Bits n) (u : SlotBits p) (z : Bits n) :
    retag p hd f (ket (rows₀ p (payload u) z l)) = ket (rows₀ p (payload u) (f z) l) := by
  rw [← (permute_exists p hd f).choose_spec u z]
  exact EuclideanSpace.piLpCongrLeft_single (relocate p hd f) _ 1

theorem retag_entry (p : ℕ) (hd : l.Nodup) (f : Bits n ≃ Bits n) (g : {g // g ∈ l})
    (z : Bits (entry p n hd g).t) :
    ∃ w, ∀ x : Space (span p n l),
      split (entry p n hd g).e (retag p hd f x) z = split (entry p n hd g).e x w := by
  obtain ⟨R,hR,hR'⟩ := entry_rest p n hd g
  obtain ⟨u,b,hb⟩ := physical_full p n hd (pack (entry p n hd g).e z (fun _ => false))
  erw [hR,GridFlagAux.pack_eq] at hb
  refine ⟨R (payload u) (f.symm b),fun x => ?_⟩
  apply PiLp.ext
  intro y
  rw [split_pack,split_pack]
  let v : SlotBits p := Function.update u g.val (y ∘ (order p g.val.K g.val.j).symm)
  have hne : ∀ h, h ≠ g.val → v h = u h := fun _ hh => Function.update_of_ne hh _ _
  have hy : payload v g.val = y := by
    funext j
    simp [payload,v]
    exact congrArg y ((order p g.val.K g.val.j).symm_apply_apply j)
  have hr (a : Bits n) : R (payload v) a = R (payload u) a :=
    hR' _ _ a (fun h _ hh => (payload_eq _ _ _).mpr (hne h hh))
  have h := (permute_exists p hd f).choose_spec v (f.symm b)
  erw [Equiv.apply_symm_apply,hR,hR,hy,hr,hr,hb.1] at h
  erw [← h]
  change x ((relocate p hd f).symm ((relocate p hd f) _)) = _
  rw [Equiv.symm_apply_apply]

theorem retag_job (hd : l.Nodup) (f : Bits n ≃ Bits n) (g : {g // g ∈ l})
    {x y : X → Space (span p n l)} (h : (entry p n hd g).acts D x y) :
    (entry p n hd g).acts D (fun i => retag p hd f (x i)) (fun i => retag p hd f (y i)) := by
  intro i z
  obtain ⟨w,hw⟩ := retag_entry p hd f g z
  let u := entry p n hd g
  have h' (v : Space (span p n l)) :
      split (view u.e (order p u.K u.j)) (retag p hd f v) z =
      split (view u.e (order p u.K u.j)) v w := by
    apply (roll (order p u.K u.j)).injective
    rw [← split_view,← split_view]
    exact hw v
  rw [h',h']
  exact h i w

theorem retag_runs (hd : l.Nodup) (f : Bits n ≃ Bits n)
    {x y : X → Space (span p n l)} (h : Runs D (tableJobs p n hd) x y) :
    Runs D (tableJobs p n hd) (fun i => retag p hd f (x i)) (fun i => retag p hd f (y i)) := by
  unfold tableJobs at *
  generalize l.attach = s at *
  induction s generalizing x with
  | nil =>
    change x = y at h
    subst x
    exact Eq.refl _
  | cons g s ih =>
    obtain ⟨z,hz,hu⟩ := h
    exact ⟨_,retag_job hd f g hz,ih hu⟩

end FourierSchur.InteractionLayerNext.Slot

end
end

-- Retained Registers Column
section

/-! A coherent digit of h selects the actual common band circuit, including
all lengths, all zero and idle slots and the length-zero vacuum. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RetainedRegisters
open Model SchurControl
open QuerySegmentsLayer (Full)
open QueryPhysical (Library capBill roundoff)
open InteractionLayerShare (Positive FullFamily collect stacked fullBox layerFee)
open InteractionLayerLedger (Guard)
open InteractionLayerLedger.Comb (Band)
open InteractionLayerNext (Installed slotBits)
open InteractionLayerNext.BandTree (Bus Tick Column tick_norm panel_column)
open InteractionLayerPrice (Paid)
open InteractionLayerVoucher (book cap path)
variable {n a M k d m w D p G R g : ℕ} {X J : Type} [Fintype J]
  {δ : ℝ} {V : ℕ → Σ n, Circuit n} {lib : Library} {τ : J → Bits a}

theorem scale_tick {x y : X → Full k d} (h : Tick D w m x y) (b : X → ℂ) :
    Tick D w m (fun z => b z • x z) (fun z => b z • y z) := by
  rcases h with rfl|⟨s,hs,hi,ha,i,t,ht,u,rfl,rfl⟩
  · exact .inl rfl
  refine .inr ⟨s,hs,hi,ha,i,t,ht,fun z => b z • u z,?_,?_⟩
  · exact funext fun z => (map_smul _ _ _).symm
  · funext z
    simp only [map_smul]

def state (hd : 1 ≤ d) (b : X → ℂ) (u : FullFamily M d X) :=
  collect b (stacked hd u)

theorem state_scale (hd : 1 ≤ d) (u : FullFamily M d X) (b f : X → ℂ) :
    state hd (fun z => f z * b z) (M:=M) (fun k z => f z • u k z) =
      fun z => f z • state hd b u z := by
  funext z
  unfold state collect store
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_smul]
  by_cases hk : 0 < k.val
  · simp only [InteractionLayerShare.insert,dif_pos hk,stacked,fullBox,PiLp.smul_apply,
      smul_eq_mul,Finset.smul_sum,mul_smul]
  · simp only [InteractionLayerShare.insert,dif_neg hk,mul_smul]

theorem state_norm (hd : 2 ≤ d) {u v : FullFamily M d X} (b : X → ℂ)
    (hv : ∀ k z, ‖v k z‖ = ‖u k z‖) (z : X) :
    ‖state (by omega : 1 ≤ d) b v z‖ = ‖state (by omega : 1 ≤ d) b u z‖ := by
  let hd' : 1 ≤ d := by omega
  have e : ∀ i, ‖stacked hd' v i‖ = ‖stacked hd' u i‖ := by
    intro i
    simp only [stacked,InteractionLayerShare.fullBox_norm hd,hv]
  exact le_antisymm (InteractionLayerShare.collect_mono b (fun i => (e i).le) z)
    (InteractionLayerShare.collect_mono b (fun i => (e i).ge) z)

def work (M d : ℕ) := Fintype.card (Band M d) * capBill M
def fee (M d g G : ℕ) := Fintype.card (Band M d) * layerFee M g + work M d * G
def loss (p D M d : ℕ) (δ : ℝ) :=
  (work M d:ℝ) * (δ + roundoff p M d D)

theorem physical (hd : 2 ≤ d) (hm : 0 < M) (hdD : d ≤ D)
    (hb : Bus (slotBits p) D w m M d g X (by omega))
    (hi : Installed V lib p M D G R δ)
    {u v : FullFamily M d X} (h : Column D w m u v) (b : X → ℂ)
    (hn : ∀ z, ‖state (by omega : 1 ≤ d) b u z‖ ≤ 1) :
    Paid (book V p M d D G) (state (by omega) b u) (state (by omega) b v)
      (fee M d g G) (work M d * G) (cap M G) (loss (slotBits p) D M d δ) := by
  have hc := panel_column (by omega) hm hb h
  simpa only [zero_add,fee,work,loss,state] using path hc hi (by omega) hdD b hn

def bus (τ : J → Bits a) (hd : 1 ≤ d) (b : X × J → ℂ) (u : FullFamily M d (X × J)) :=
  fun z : X => store τ (fun j => state hd b u (z,j))

def switch (τ : J → Bits a) (i : Fin a)
    (u v : FullFamily M d (X × J)) : FullFamily M d (X × J) :=
  fun k z => if τ z.2 i then v k z else u k z

omit [Fintype J] in
theorem switch_state (i : Fin a) (hd : 1 ≤ d) (b : X × J → ℂ)
    (u v : FullFamily M d (X × J)) (z : X × J) :
    state hd b (switch τ i u v) z =
      if τ z.2 i then state hd b v z else state hd b u z := by
  by_cases h : τ z.2 i = true <;>
    simp only [state,collect,store,InteractionLayerShare.insert,stacked,switch,h,Bool.false_eq_true,if_true,if_false]

theorem column (ht : Function.Injective τ) (i : Fin a) (hd : 2 ≤ d)
    (hm : 0 < M) (hdD : d ≤ D)
    (hb : Bus (slotBits p) D w m M d g (X × J) (by omega))
    (hi : Installed V lib p M D G R δ)
    {u v : FullFamily M d (X × J)} (h : Column D w m u v) (b : X × J → ℂ)
    (hn : ∀ z, ‖bus τ (by omega : 1 ≤ d) b u z‖ ≤ 1) :
    Paid (Guard (book V p M d D G)) (bus τ (by omega) b u)
      (bus τ (by omega) b (switch τ i u v))
      (22*fee M d g G) (work M d * G) (cap M G) (loss (slotBits p) D M d δ) := by
  let hd' : 1 ≤ d := by omega
  let f := fun z => (weight (state hd' b u z))⁻¹
  have hc : Column D w m (M:=M) (d:=d)
      (fun k z => f z • u k z) (fun k z => f z • v k z) :=
    fun k => scale_tick (h k) f
  have hx := physical hd hm hdD hb hi hc (fun z => f z * b z)
    (by rw [state_scale]; exact fun z => normalized _)
  rw [state_scale,state_scale] at hx
  have hy := state_norm hd (u:=u) (v:=v) b (fun k => tick_norm (h k))
  have hδ := (hi.2.2.1 d hd' hdD).tolerance
  unfold bus
  simp only [switch_state]
  exact one ht i (fun z j => state hd' b u (z,j)) (fun z j => state hd' b v (z,j))
    (by unfold loss roundoff; positivity) hn (fun z j => (hy (z,j)).le) hx

end FourierSchur.RetainedRegisters

end
end

-- Retained Registers Orient
section

/-! Every retained clock uses the same orientation flags. Conjugation
is performed on the whole tagged state, including vacuum amplitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ComplexConjugate
namespace FourierSchur.RetainedRegisters
open Model InteractionLayerShare QuerySegmentsConjugate
open QueryCapacityPack (bar_sum)
open QuerySegmentsFlags PrefixCoordinates
open QueryPhysical (Library)
open InteractionLayerPrice (Paid)
open InteractionLayerLedger (bar_slot bar_wave reflect)
open PhaseLogCalls (Query)
open PhaseLogRetained (scale)
open TwoGroupsCoherent (family)
variable {X J : Type} [Fintype J] {M d a n B F : ℕ} {H δ : ℝ} {lib : Library}
    {τ : J → Bits a}

theorem bus_bar (τ : J → Bits a) (hd : 1 ≤ d) (b : X × J → ℂ)
    (x : FullFamily M d (X × J)) (i : X) :
    bar (bus τ hd b x i) = bus τ hd (fun z => conj (b z)) (fun k z => bar (x k z)) i := by
  unfold bus state
  change bar (SchurControl.store τ (fun j => InteractionLayerLedger.wave hd b x (i,j))) = _
  simp only [SchurControl.store,bar_sum,bar_slot,bar_wave]
  rfl

theorem reflect_bus (τ : J → Bits a) (hd : 1 ≤ d) (r : Bool) (b : X × J → ℂ)
    (x y : FullFamily M d (X × J))
    (h : Paid lib (bus τ hd (reflect r b) (fun k z => mirror r (x k z)))
      (bus τ hd (reflect r b) (fun k z => mirror r (y k z))) B F H δ) :
    Paid lib (bus τ hd b x) (bus τ hd b y) B F H δ := by
  cases r
  · exact h
  · have hc := h.conjugated
    simp only [reflect,mirror,if_true,bus_bar,bar_twice,starRingEnd_apply,star_star] at hc
    exact hc

variable [Nonempty (Fin d)]

def rotated (f : J → ℝ) (q : Query) (x : FullFamily M d (X × J)) :
    FullFamily M d (X × J) :=
  fun k z => InteractionLayerLedger.action (branch f q z.2) x k z

def starting (f : J → ℝ) (q : Query) (x : FullFamily M d (X × J)) :
    FullFamily M d (X × J) :=
  fun k z => InteractionLayerLedger.before (branch f q z.2) x k z

omit [Fintype J] [Nonempty (Fin d)] in
theorem state_congr (hd : 1 ≤ d)
    {u v : FullFamily M d X} (b : X → ℂ) (i : X) (h : ∀ k, u k i = v k i) :
    state hd b u i = state hd b v i := by
  unfold state collect SchurControl.store
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases hk : 0 < k.val
  · simp only [InteractionLayerShare.insert,dif_pos hk,stacked,h]
  · simp only [InteractionLayerShare.insert,dif_neg hk]

theorem begin_norm (ht : Function.Injective τ) (hd : 2 ≤ d) (f : J → ℝ) (q : Query)
    (hq : ∀ j, (branch f q j).parameter ≤ 0)
    (x : FullFamily M d (X × J)) (b : X × J → ℂ) (i : X) :
    ‖bus τ (by omega : 1 ≤ d) (reflect q.conjugate b) (starting f q x) i‖ ≤
      ‖bus τ (by omega : 1 ≤ d) b x i‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [bus,bus,SchurControl.energy τ ht,SchurControl.energy τ ht]
  refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  let q' := branch f q j
  have e : state (by omega : 1 ≤ d) (reflect q.conjugate b) (starting f q x) (i,j) =
      state (by omega : 1 ≤ d) (reflect q.conjugate b) (InteractionLayerLedger.before q' x)
        (i,j) := state_congr _ _ _ (fun _ => rfl)
  rw [e]
  have hj := InteractionLayerLedger.before_norm hd q' (hq j) x b (i,j)
  have hc : q'.conjugate = q.conjugate := rfl
  rw [hc] at hj
  exact hj

theorem orient (τ : J → Bits a) (hd : 1 ≤ d) (f : J → ℝ) (q : Query)
    (b : X × J → ℂ) (x : FullFamily M d (X × J))
    (h : Paid lib (bus τ hd (reflect q.conjugate b) (starting f q x))
      (bus τ hd (reflect q.conjugate b)
        (fun k z => op k.val.val d (family k.val.val d (branch f q z.2).parameter)
           (starting f q x k z))) B F H δ) :
    Paid lib (bus τ hd b x) (bus τ hd b (rotated f q x)) B F H δ := by
  have e : starting f q x =
      fun k z => mirror q.conjugate (if q.inverse then rotated f q x k z else x k z) := rfl
  have h₁ : (fun (k : Positive M) (z : X × J) => op k.val.val d (family k.val.val d (branch f q z.2).parameter)
           (starting f q x k z)) =
      fun k z => mirror q.conjugate (if q.inverse then x k z else rotated f q x k z) := by
    funext k z
    exact gate_start (branch f q z.2) _ (family_unitary _ _ _) _
  rw [h₁,e] at h
  cases hq : q.inverse
  · simp only [hq,Bool.false_eq_true,if_false] at h
    exact reflect_bus τ hd q.conjugate b x (rotated f q x) h
  · simp only [hq,if_true] at h
    exact (reflect_bus τ hd q.conjugate b (rotated f q x) x h).symm

end FourierSchur.RetainedRegisters

end
end
