import FourierSchur.CircuitPrimitives.ShearGatesDigits
import FourierSchur.MainResults.TransformDefinitions
import FourierSchur.Arithmetic.FisherSampling
import FourierSchur.CircuitPrimitives.TwistFlatChart
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.RepresentationTheory.TableauTransposition
import FourierSchur.Interactions.CommutatorIdentity
import FourierSchur.Synthesis.PhaseObstruction
import FourierSchur.RepresentationTheory.YoungClassification
import FourierSchur.RepresentationTheory.ExteriorRepresentation
import FourierSchur.CircuitPrimitives.CFourBlocks
import FourierSchur.Foundations.MatrixMultiplication
import FourierSchur.Foundations.CircuitModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

-- Dyadic Flag
section

/-! E.1. A signed complex dyadic as an exact initialized-block amplitude.
The retained data determines the phase predicate coherently. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.DyadicFlag
open Model NandCompiler ElementaryFixed
open BitCircuit (code Encoding)
open DyadicSign (R predicate)
open FlagFourier (state)
open scoped Classical DyadicSign

variable {n p u : ℕ}

abbrev ndata (p : ℕ) := (2*p+4)+(2*p+4)
abbrev ndigit (p : ℕ) := (p+1)+1

def encode (z : C p) : Bits (ndata p) := code z

def digit (r : R p) : Bits (ndigit p) := code r

theorem code_pair {A B : Type} [Encoding A] [Encoding B] (x : A) (y : B) :
    code (x,y) = join (code x) (code y) := by
  change Fin.append (code x) (code y) = _
  apply bits_ext
  · intro i
    change Fin.append (code x) (code y) (Fin.castAdd (BitCircuit.width B) i) = _
    rw [Fin.append_left,join_left]
  · intro i
    change Fin.append (code x) (code y) (Fin.natAdd (BitCircuit.width A) i) = _
    rw [Fin.append_right,join_right]

theorem digit_bijective (p : ℕ) : Function.Bijective (digit (p := p)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun _ _ h => BitCircuit.Encoding.inj h,?_⟩
  simp [R,Bits,ndigit,pow_succ,DyadicSign.card]

def digitEquiv (p : ℕ) := Equiv.ofBijective _ (digit_bijective p)

def signGate (i : Fin n) (b : Bool) (z : ℂ) (hz : ‖z‖ = 1) : Gate n :=
  BinaryQFT.localGate (BinaryQFT.oneWire i) (.inl rfl)
    (LinearIsometryEquiv.piLpCongrRight 2 (fun j : Bits 1 =>
      if j 0 = b then Control.scalar z hz else LinearIsometryEquiv.refl ℂ ℂ))

theorem sign_at (i : Fin n) (b : Bool) (z : ℂ) (hz : ‖z‖ = 1) (ψ : Space n) (x : Bits n) :
    (signGate i b z hz).act ψ x = (if x i = b then z else 1) * ψ x := by
  rw [signGate,BinaryQFT.localGate_apply]
  change (if x i = b then Control.scalar z hz else LinearIsometryEquiv.refl ℂ ℂ)
    (BinaryQFT.slice (BinaryQFT.oneWire i) ψ x (x ∘ BinaryQFT.oneWire i)) = _
  rw [BinaryQFT.slice_self]
  split <;> simp [Control.scalar]

theorem sign_on (i : Fin n) (b : Bool) (z : ℂ) (hz : ‖z‖ = 1) (x : Bits n) :
    (signGate i b z hz).act (ket x) = (if x i = b then z else 1) • ket x := by
  apply PiLp.ext
  intro j
  rw [sign_at,PiLp.smul_apply,smul_eq_mul]
  by_cases h : j = x <;> simp [h,ket]

abbrev total (p u : ℕ) := FlagFourier.width (ndata p) (ndigit p) u

def flagWire (p u : ℕ) : Fin (total p u) :=
  left (ndata p+ndigit p+1) u (right (ndata p+ndigit p) 1 0)

def selector (p u : ℕ) : Fin (total p u) :=
  left (ndata p+ndigit p+1) u
    (left (ndata p+ndigit p) 1 (right (ndata p) (ndigit p) (right (p+1) 1 0)))

def marks (p u : ℕ) : Circuit (total p u) :=
  [signGate (flagWire p u) false (-1) (by simp),
   signGate (selector p u) true Complex.I Complex.norm_I]

def marked (z : C p) (r : R p) (u : ℕ) :=
  state (encode z) (digit r) (fun _ => predicate (z,r)) (zeros u)

theorem mark_action (z : C p) (r : R p) (u : ℕ) :
    run (marks p u) (ket (marked z r u)) = DyadicSign.phase z r • ket (marked z r u) := by
  have hf : marked z r u (flagWire p u) = predicate (z,r) := by
    simp only [marked,state,flagWire,join_left,join_right]
  have hs : marked z r u (selector p u) = r.2 := by
    simp only [marked,state,selector,join_left,join_right]
    change code (r.1,r.2) (right _ _ 0) = _
    rw [code_pair,join_right]
    rfl
  simp only [marks,run,LinearIsometryEquiv.trans_apply]
  rw [sign_on,map_smul,sign_on,hf,hs,smul_smul,mul_comm]
  unfold DyadicSign.phase
  cases predicate (z,r) <;> simp

theorem compute (p : ℕ) :
    ∃ u, u ≤ 1600*(p+1) ∧ ∃ c : Circuit (total p u), c.length ≤ 19200*(p+1)+1 ∧
    ∀ (z : C p) (r : R p),
      run c (ket (state (encode z) (digit r) (zeros 1) (zeros u))) = ket (marked z r u) := by
  obtain ⟨u,hu,c,hc,h⟩ := (DyadicSign.cost p).physical
  refine ⟨u,by omega,c,?_,?_⟩
  · change c.length ≤ 192*(100*(p+1))+1 at hc
    omega
  intro z r
  have e := h (z,r) (zeros 1)
  simp only [code_pair,zeros,Bool.false_xor] at e
  exact e

theorem oracle (p : ℕ) :
    ∃ u, u ≤ 1600*(p+1) ∧ ∃ c : Circuit (total p u), c.length ≤ 38400*(p+1)+4 ∧
    ∀ (z : C p) (r : R p),
      let s := state (encode z) (digit r) (zeros 1) (zeros u)
      run c (ket s) = DyadicSign.phase z r • ket s := by
  obtain ⟨u,hu,c,hc,h⟩ := compute p
  refine ⟨u,hu,c ++ marks p u ++ dagger c,?_,?_⟩
  · rw [List.length_append,List.length_append,dagger_cost,show (marks p u).length = 2 from rfl]
    omega
  intro z r s
  have he : run c (ket s) = ket (marked z r u) := h z r
  rw [run_append,run_append,he,mark_action,map_smul,← he,run_dagger,
    LinearIsometryEquiv.symm_apply_apply]

def scalePhase (z : C p) (j : Bits (ndigit p)) :=
  DyadicSign.phase z ((digitEquiv p).symm j)

theorem digit_sum (z : C p) (hz : ‖cv z‖ ≤ 1) :
    (∑ i, scalePhase z i) / (2:ℂ)^ndigit p = cv z / 2 := by
  rw [← Equiv.sum_comp (digitEquiv p) (scalePhase z)]
  simp only [scalePhase,Equiv.symm_apply_apply]
  exact DyadicSign.average z hz

theorem prepare (p : ℕ) :
    ∃ a : ℕ, a ≤ 1000000*(p+1)^3 ∧ ∃ c : Circuit ((2*p+4)+(2*p+4)+a),
      c.length ≤ 1000000*(p+1)^3 ∧
      ∀ (z : C p), ‖cv z‖ ≤ 1 → ∀ (y : Bits ((2*p+4)+(2*p+4))) (t : Bits a),
        (y ≠ encode z → run c (ket (join (encode z) (zeros a))) (join y t) = 0) ∧
        (y = encode z → t = zeros a →
          run c (ket (join (encode z) (zeros a))) (join y t) = cv z/2) := by
  obtain ⟨u,hu,c,hc,h⟩ := oracle p
  let d := FlagFourier.sandwich (n := ndata p) (k := ndigit p) (u := u) c
  have he : total p u = ndata p+(ndigit p+1+u) := by unfold total FlagFourier.width; omega
  refine ⟨ndigit p+1+u,?_,FlagFourier.castCircuit he d,?_,?_⟩
  · unfold ndigit
    nlinarith [Nat.zero_le (p^3)]
  · rw [FlagFourier.cast_length]
    refine (FlagFourier.cost (n := ndata p) (k := ndigit p) (u := u) c).trans ?_
    unfold ndigit
    nlinarith [Nat.zero_le (p^3)]
  intro z hz y t
  have hg (j : Bits (ndigit p)) :
      run c (ket (state (encode z) j (zeros 1) (zeros u))) =
      scalePhase z j • ket (state (encode z) j (zeros 1) (zeros u)) := by
    obtain ⟨r,rfl⟩ := (digitEquiv p).surjective j
    rw [scalePhase,Equiv.symm_apply_apply]
    exact h z r
  have e := FlagFourier.project (encode z) (scalePhase z) c hg y t
  rw [digit_sum z hz] at e
  exact e

end FourierSchur.DyadicFlag

end
end

-- Capacity Circuit
section

/-! Fixed Boolean circuitry for assigning the carriers to dyadic scales.
The input address map is only used in the specification of a packed input,
never as a wire selection operation. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.Capacity FourierSchur.StableRouting FourierSchur.RoutingRecord
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingNetwork
namespace FourierSchur.CapacityCircuit

variable {m b : ℕ}

def bits (m : ℕ) := Nat.clog 2 (2*m+1)

theorem word_width (b : ℕ) : width (Word b) = b := Nat.clog_pow 2 b (by decide)

theorem header_width (m : ℕ) : width (Header m) = 4*bits m := by
  change bits m+(bits m+(bits m+bits m)) = _
  ring

theorem token_width (m b : ℕ) : width (Token m b) = 1+2*bits m+b := by
  change 1+(bits m+(bits m+width (Word b))) = _
  rw [word_width]
  ring

theorem token_compare (m b : ℕ) :
    Compare (Token m b) (16*bits m + 4*b + 33) := by
  have h : Compare Bool 1 := HasCost.binary (fun a b => decide (b < a))
  have h₁ := fin_compare (2*m+1)
  have hc := lex_compare h (lex_compare h₁ (lex_compare h₁ (fin_compare (2^b))))
  rw [Nat.clog_pow 2 b (by decide)] at hc
  unfold Compare at hc ⊢
  exact hc.mono (by unfold bits; omega)

theorem lt_fixed (m t : ℕ) :
    HasCost (fun i : Index m => decide (i.val < t)) (4*bits m+7) := by
  by_cases ht : t < 2*m+1
  · have h := fin_compare (2*m+1)
    unfold Compare at h
    exact (h.comp ((HasCost.const (Index m) (⟨t,ht⟩ : Index m)).pair
      (HasCost.id _))).mono (by unfold bits; omega)
  · have he : (fun i : Index m => decide (i.val < t)) = fun _ => true := by
      funext i
      exact decide_eq_true (by omega)
    rw [he]
    exact (HasCost.const _ true).mono (by omega)

theorem bin_cost (m u : ℕ) :
    HasCost (fun i : Index m => Primitives.inBin u i.val) (8*bits m+15) := by
  have he : (fun i : Index m => Primitives.inBin u i.val) =
      fun i => (!decide (i.val < u/2+1) && decide (i.val < u+1)) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [Primitives.inBin,decide_eq_true_eq,Bool.and_eq_true,
      Bool.not_eq_true',decide_eq_false_iff_not]
    omega
  rw [he]
  exact (BitArithmetic.gate (fun a b => !a && b) (lt_fixed m (u/2+1))
    (lt_fixed m (u+1))).mono (by omega)

def position (d : Bool) (r : Carrier m b) := if d then r.1.2.2.2 else r.1.2.2.1

theorem position_cost (m b : ℕ) (d : Bool) :
    HasCost (fun r : Carrier m b => position d r) 0 := by
  have h := HasCost.fst (Header m) (Word b)
  have k := (HasCost.snd _ _).comp ((HasCost.snd _ _).comp h)
  cases d
  · exact (HasCost.fst _ _).comp k
  · exact (HasCost.snd _ _).comp k

theorem active_cost (m b u : ℕ) (d : Bool) :
    HasCost (fun r : Carrier m b => active u d r) (12*bits m+23) := by
  have h := HasCost.fst (Header m) (Word b)
  have n := (HasCost.fst _ _).comp ((HasCost.snd _ _).comp h)
  exact (BitArithmetic.gate (· && ·) ((bin_cost m u).comp n)
    ((lt_fixed m u).comp (position_cost m b d))).mono (by omega)

def price (m b : ℕ) := 24*bits m+3*b+55

theorem token_cost (m b u : ℕ) (d : Bool) :
    HasCost (fun r : Carrier m b => token u d r) (price m b) := by
  have a := active_cost m b u d
  have r := HasCost.fst (Header m) (Word b)
  have id := (HasCost.fst _ _).comp r
  have k := BitArithmetic.gate (fun v _ => !v) a (HasCost.const _ false)
  have f := BitArithmetic.gate (fun v _ => v && !d) a (HasCost.const _ false)
  have v := (select (Word b)).comp (f.pair ((HasCost.snd _ _).pair
    (HasCost.const _ (0 : Word b))))
  have z := (asLex _ _).comp ((position_cost m b d).pair v)
  have y := (asLex _ _).comp (id.pair z)
  exact ((asLex _ _).comp (k.pair y)).mono (by rw [word_width]; unfold price; omega)

abbrev N (m : ℕ) := count (2*m)
abbrev Q (m : ℕ) := (network (2*m)).cost
def scales (m : ℕ) := Nat.clog 2 m + 1

def original (u : ℕ) (x : Layout m b) := take (N m) (stream u x)

def sorted (u : ℕ) (x : Layout m b) :=
  (take (N m) ((network (2*m)).run (stream u x)),(network (2*m)).trace (stream u x))

def routing (x : Layout m b) :=
  (fun i => (packed x i).1,fun k : Fin (scales m) => sorted (2^k.val) x)

def prior (x : Layout m b) :=
  (fun i => (packed x i).1,fun k : Fin (scales m) => original (2^k.val) x)

theorem initial (m b u : ℕ) :
    From (packed (m := m) (b := b)) (original u) (N m*price m b) := by
  apply From.tab
  intro i
  have h := From.self (packed (m := m) (b := b))
  by_cases hi : i.val < m
  · simp only [original,take,stream,dif_pos hi]
    exact ((h.get ⟨i.val,hi⟩).map (token_cost m b u false)).weaken (by omega)
  · by_cases hi' : i.val < 2*m
    · simp only [original,take,stream,dif_neg hi,dif_pos hi']
      exact ((h.get ⟨i.val-m,by omega⟩).map (token_cost m b u true)).weaken (by omega)
    · simp only [original,take,stream,dif_neg hi,dif_neg hi']
      exact ⟨_,(HasCost.const _ (token u false (blank m b))).mono (by unfold price; omega),
        fun _ => rfl⟩

def forwardCost (m b : ℕ) :=
  N m*price m b + Q m*(5*((16*bits m+4*b+33)+(1+2*bits m+b)*3))

def reverseCost (m b : ℕ) := Q m*(4*((1+2*bits m+b)*3))

theorem first_sort (m b u : ℕ) :
    From (packed (m := m) (b := b)) (sorted u) (forwardCost m b) := by
  have h := (both (network (2*m)) (token_compare m b)).1
  rw [token_width] at h
  exact (initial m b u).trans (h.restrict (stream u))

theorem final_unsort (m b u : ℕ) :
    From (sorted (m := m) (b := b) u) (original u) (reverseCost m b) := by
  have h := (both (network (2*m)) (token_compare m b)).2
  rw [token_width] at h
  exact h.restrict (stream u)

theorem route_cost (m b : ℕ) :
    From (packed (m := m) (b := b)) routing (scales m * forwardCost m b) := by
  have h : From (packed (m := m) (b := b)) (fun x i => (packed x i).1) 0 :=
    From.wires (fun i => ((From.self _).get i).fst)
  unfold routing
  refine (h.pair (From.tab (s := forwardCost m b) ?_)).weaken (by omega)
  exact fun k => first_sort m b (2^k.val)

theorem unsort_cost (m b : ℕ) :
    From (routing (m := m) (b := b)) prior (scales m * reverseCost m b) := by
  have h := From.self (routing (m := m) (b := b))
  unfold prior
  refine (h.fst.pair (From.tab (s := reverseCost m b) ?_)).weaken (by omega)
  intro k
  exact ((h.snd.get k).trans (final_unsort m b (2^k.val))).weaken (by omega)

end FourierSchur.CapacityCircuit

end
end

-- Capacity Order
section

/-! The active prefix consists of entire length-u slots. Its first
coordinate is the list rank in the scale and its second is the position
within that list. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.Capacity FourierSchur.StableRouting FourierSchur.Primitives
namespace FourierSchur.CapacityOrder

variable {m b u p q : ℕ}

def score (t : Bool) (c y : Token m b) : ℕ :=
  if (if t then y ≤ c else y < c) then 1 else 0

def rank (x : Layout m b) (u : ℕ) (i : Fin m) :=
  ∑ j : Fin m, if eligible x u j = true ∧ j < i then 1 else 0

def slots (x : Layout m b) (u : ℕ) := ∑ j : Fin m, if eligible x u j then 1 else 0

theorem slots_le (x : Layout m b) (u : ℕ) : slots x u * u ≤ 2*m := by
  calc
    _ ≤ ∑ j : Fin m, 2*x.len j := by
      rw [slots,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      split
      · rename_i h
        simp only [eligible,inBin,decide_eq_true_eq] at h
        simpa using h.1.le
      · simp
    _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ x.total

theorem rank_lt_slots (x : Layout m b) (i : Fin m) (he : eligible x u i = true) :
    rank x u i < slots x u := by
  apply Finset.sum_lt_sum
  · intro j _
    by_cases h : eligible x u j = true <;> simp [h]
    split <;> omega
  · exact ⟨i,Finset.mem_univ i,by simp [he]⟩

theorem score_slot (x : Layout m b) (i j : Fin m) (t : Bool)
    (hp : p < u) (hq : q < u) (hu : u ≤ 2*m) :
    score t (slot x i q) (slot x j p) =
      if j < i then 1 else if j = i ∧ p < q+t.toNat then 1 else 0 := by
  by_cases h : j = i
  · subst j
    rcases lt_trichotomy p q with h|h|h
    · have e : slot x i p < slot x i q := by
        simp [slot,Prod.Lex.toLex_lt_toLex,(idx_lt (m := m) (by omega : p ≤ 2*m)
          (by omega : q ≤ 2*m)).mpr h]
      cases t <;> simp [score,e,e.le,h,show p < q+1 by omega]
    · subst p
      cases t <;> simp [score]
    · have e : slot x i q < slot x i p := by
        simp [slot,Prod.Lex.toLex_lt_toLex,(idx_lt (m := m) (by omega : q ≤ 2*m)
          (by omega : p ≤ 2*m)).mpr h]
      cases t <;> simp [score,not_le.mpr e,not_lt.mpr e.le,not_lt.mpr h.le,
        show ¬ p < q+1 by omega]
  · rcases lt_or_gt_of_ne h with h'|h'
    · have e : slot x j p < slot x i q := by
        simp [slot,Prod.Lex.toLex_lt_toLex,(idx_lt (m := m) (by omega : j.val ≤ 2*m)
          (by omega : i.val ≤ 2*m)).mpr h']
      cases t <;> simp [score,e,e.le,h']
    · have e : slot x i q < slot x j p := by
        simp [slot,Prod.Lex.toLex_lt_toLex,(idx_lt (m := m) (by omega : i.val ≤ 2*m)
          (by omega : j.val ≤ 2*m)).mpr h']
      cases t <;> simp [score,h,not_le.mpr e,not_lt.mpr e.le,not_lt.mpr h'.le]

theorem score_dead (x : Layout m b) (i : Fin m) (q : ℕ) (t : Bool)
    (y : Token m b) (hy : (ofLex y).1 = true) : score t (slot x i q) y = 0 := by
  have e : slot x i q < y := Prod.Lex.lt_iff.mpr (Or.inl (by rw [hy]; exact Bool.false_lt_true))
  cases t <;> simp [score,not_le.mpr e,not_lt.mpr e.le]

theorem prefix_size (d u : ℕ) (h : d ≤ u) :
    (∑ p ∈ Finset.range u, if p < d then 1 else 0) = d := by
  conv_lhs => rw [← Nat.add_sub_of_le h,Finset.sum_range_add]
  have h₀ : ∀ i, (if d+i < d then 1 else 0) = 0 := fun i => if_neg (by omega)
  simp only [h₀,Finset.sum_const_zero,add_zero]
  rw [Finset.sum_congr rfl (g := fun _ => 1)
    (fun i hi => if_pos (Finset.mem_range.mp hi))]
  simp

theorem score_prefix (x : Layout m b) (i : Fin m) (t : Bool)
    (hi : eligible x u i = true) (hq : q < u) (hu : u ≤ 2*m) :
    ∑ r ∈ Finset.range (count (2*m)), score t (slot x i q) (stream u x r) =
      rank x u i * u + (q+t.toNat) := by
  rw [stream_sum x u _ (score_dead x i q t),rank,Finset.sum_mul]
  have hd : q + t.toNat ≤ u := by cases t <;> simp <;> omega
  have he : (q+t.toNat) = ∑ j : Fin m, if j = i then q+t.toNat else 0 := by simp
  conv_rhs => rhs; rw [he]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_congr rfl (fun p hp => score_slot x i j t (Finset.mem_range.mp hp) hq hu)]
  by_cases h : j = i
  · subst j
    simp [hi,prefix_size _ _ hd]
  · by_cases hj : j < i
    · by_cases hj' : eligible x u j = true <;> simp [hj,h,hj']
    · simp [hj,h]

def output (u : ℕ) (x : Layout m b) := (network (2*m)).run (stream u x)

/-- Every list occupies its own fixed-size block. Original values
occupy the prefix, followed by blanks up to the next slot boundary. -/
theorem routed (x : Layout m b) (i : Fin m)
    (hi : eligible x u i = true) (hq : q < u) (hu : u ≤ 2*m) :
    rank x u i < 2*m/u ∧ output u x (rank x u i * u + q) = slot x i q := by
  have hr := rank_lt_slots x i hi
  have hs := slots_le x u
  have hpos : 0 < u := by omega
  refine ⟨hr.trans_le ((Nat.le_div_iff_mul_le hpos).mpr hs),?_⟩
  let r := rank x u i*u+q
  let c := slot x i q
  have hl : r < count (2*m) := by
    have e := Nat.mul_le_mul_right u hr
    rw [Nat.succ_mul] at e
    exact lt_of_lt_of_le (by unfold r; omega) (capacity_le m)
  have hle : output u x r ≤ c := by
    apply (sorter_prefix _ _ _ r hl).mpr
    have e := score_prefix x i true hi hq hu
    simp only [score,if_true,Bool.toNat_true] at e
    unfold lowCount c
    rw [e]
    unfold r
    omega
  apply eq_of_le_of_not_lt hle
  intro hlt
  have hc := (sorter_prefix (Nat.clog 2 (2*m)) (stream u x) (output u x r) r hl).mp le_rfl
  have hsum : lowCount (count (2*m)) (stream u x) (output u x r) ≤
      ∑ j ∈ Finset.range (count (2*m)), score false c (stream u x j) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases h : stream u x j ≤ output u x r
    · simp only [if_pos h,score,Bool.false_eq_true,if_false,if_pos (lt_of_le_of_lt h hlt)]
      exact le_rfl
    · rw [if_neg h]
      exact Nat.zero_le _
  have e := score_prefix x i false hi hq hu
  simp only [Bool.toNat_false,Nat.add_zero] at e
  exact (Nat.not_lt_of_le (hsum.trans_eq e)) hc

end FourierSchur.CapacityOrder

end
end

-- Append Route Bill
section

/-! # Cost of the two stable routing passes in Algorithm 5.2 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.AppendRoute
open StableRouting
open LinearOccupationSort (sortBill front back)
variable {M : ℕ}

def size (M : ℕ) := Nat.clog 2 (2*M+1)
def branch (M : ℕ) := 20*(size M+1)
def charge (M : ℕ) := 10000*M*(Nat.clog 2 (M+1)+1)^3
def fee (M : ℕ) := 15000000*M*(Nat.clog 2 (M+1)+1)^3

theorem size_le (M : ℕ) : size M ≤ Nat.clog 2 (M+1)+1 := by
  unfold size
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2),pow_succ]
  have h := Nat.le_pow_clog (by decide : 1 < 2) (M+1)
  omega

theorem sort_le (hM : 0 < M) {q : ℕ} (hq : q ≤ Nat.clog 2 (M+1)+1) :
    front M q (size M) ≤ 1000*M*(Nat.clog 2 (M+1)+1)^3 := by
  let b := Nat.clog 2 (M+1)+1
  have hl : Nat.clog 2 M ≤ b :=
    (Nat.clog_mono_right 2 (Nat.le_succ M)).trans (Nat.le_succ _)
  have hw : count M ≤ 2*M := by
    by_cases hm : 1 < M
    · exact (Primitives.width_clog_lt M hm).le
    have h : M = 1 := by omega
    subst M
    rw [count,Nat.clog_one_right]
    exact (by decide : 1 ≤ 2*1)
  have hk : (network M).cost ≤ 2*M*b^2 := by
    refine (Primitives.sorter_cost _).trans ?_
    rw [mul_comm]
    exact Nat.mul_le_mul hw (Nat.pow_le_pow_left hl _)
  have hs : 5*((2*1+(2*(4*q+5)+(2*(4*Nat.clog 2 (M+1)+5)+(4*size M+5)+2)+2)+2)+
      (1+(q+(Nat.clog 2 (M+1)+size M)))*3) ≤ 400*b := by
    have := size_le M
    unfold b
    omega
  have hb : M ≤ M*b^3 := Nat.le_mul_of_pos_right _ (by unfold b; positivity)
  unfold front sortBill
  change _ ≤ 1000*M*b^3
  nlinarith only [hw,Nat.mul_le_mul hk hs,hb,Nat.zero_le M]

theorem budget (hM : 0 < M) :
    front M (size M) (size M) + back M (size M) + 3*(M*branch M) ≤ charge M := by
  have hf := sort_le hM (size_le M)
  have hg : back M (size M) ≤ 1000*M*(Nat.clog 2 (M+1)+1)^3 :=
    sort_le hM (Nat.le_succ _)
  have ht : branch M ≤ 40*(Nat.clog 2 (M+1)+1)^3 := by
    unfold branch
    have := size_le M
    have ht' : Nat.clog 2 (M+1)+1 ≤ (Nat.clog 2 (M+1)+1)^3 := Nat.le_self_pow (by decide) _
    omega
  unfold charge
  nlinarith only [hf,hg,Nat.mul_le_mul_left M ht,Nat.zero_le (M*(Nat.clog 2 (M+1)+1)^3)]

theorem bill_le (M : ℕ) :
    192*((charge M + charge M) + ((charge M + charge M)+(charge M + charge M))) +
      3*((M*size M + M*size M + (M*size M + M*size M)) +
        (M*size M + M*size M)) ≤ fee M := by
  have h : size M ≤ (Nat.clog 2 (M+1)+1)^3 := (size_le M).trans (Nat.le_self_pow (by decide) _)
  unfold fee
  unfold charge
  nlinarith only [Nat.mul_le_mul_left M h,Nat.zero_le (M*size M)]

end FourierSchur.AppendRoute

end
end

-- Refine Sort Bill
section

/-! # Cost of sorting strip records with arbitrary encoded payloads -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.RefineSort
open GateBounds (bits)
open BitCircuit RoutingCircuit StableRouting
open LinearOccupationSort (sortBill)

variable {n d h b : ℕ}

def cost (n d h b : ℕ) := n*(bits d+b+1)*100000000*(bits n+h+1)^5

def fee (n d h : ℕ) := 2*(4*bits d+5)+(2*(4*h+5)+(4*bits n+5)+2)+2

theorem pass_bill (hn : 2 ≤ n) {p a : ℕ}
    (hp : p ≤ 40*(bits d+bits n+h+1)) (ha : a ≤ 4*(bits d+bits n+h+1)) :
    sortBill n p (4*b+5) a b ≤ n*(bits d+b+1)*1000000*(bits n+h+1)^5 := by
  let D := bits d+b+1
  let J := bits n+h+1
  have hD : 1 ≤ D := by unfold D; omega
  have hJ : 1 ≤ J := by unfold J; omega
  have h₁ : D ≤ D*J := Nat.le_mul_of_pos_right D hJ
  have h₂ : J ≤ D*J := Nat.le_mul_of_pos_left J hD
  have hl : Nat.clog 2 (n+1) ≤ bits n+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have : n ≤ 2^bits n := Nat.le_pow_clog (by decide) _
    omega
  have hs : 5*((2*1+(2*p+(2*(4*Nat.clog 2 (n+1)+5)+(4*b+5)+2)+2)+2)+
      (1+(a+(Nat.clog 2 (n+1)+b)))*3) ≤ 2000*(D*J) := by
    unfold D J at *
    omega
  have hn' : count n < 2*n := Primitives.width_clog_lt n hn
  have hq : (network n).cost ≤ 2*n*(bits n)^2 := (Primitives.sorting_network (α:=ℕ) n hn).1
  have hq' := hq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show bits n ≤ J by unfold J; omega) 2))
  have h₃ : n ≤ n*D*J^3 := (Nat.le_mul_of_pos_right n hD).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  have h₄ : n*D*J^3 ≤ n*D*J^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hJ (by decide))
  unfold sortBill
  change _ ≤ n*D*1000000*J^5
  nlinarith only [hn',Nat.mul_le_mul hq' hs,h₃,h₄,Nat.zero_le n]

theorem double_bill (hn : 2 ≤ n) (d h b : ℕ) :
    sortBill n (fee n d h) (4*b+5) (bits d+(h+bits n)) b +
      sortBill n (4*Nat.clog 2 (n+1)+5) (4*b+5) (Nat.clog 2 (n+1)) b ≤ cost n d h b := by
  have hl : Nat.clog 2 (n+1) ≤ bits n+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have : n ≤ 2^bits n := Nat.le_pow_clog (by decide) _
    omega
  refine (Nat.add_le_add (pass_bill hn (d:=d) (h:=h) (by unfold fee; omega) (by omega))
    (pass_bill hn (d:=d) (h:=h) (by omega) (by omega))).trans ?_
  unfold cost
  rw [← add_mul,← mul_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))

theorem addr_bill (hn : 2 ≤ n) (d h b : ℕ) :
    sortBill n (2*(4*bits n+5)+(4*bits n+5)+2) (4*b+5) (bits n+bits n) b ≤
      cost n d h b := by
  refine (pass_bill hn (d:=d) (h:=h) (by omega) (by omega)).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))

end FourierSchur.RefineSort

end
end

-- Refine Sort Route
section

/-! # Stable payload routing for preparation and unpreparation

Every encoding has an induced order by its physical bits. It is used
solely after the original record address in the comparison network.
Consequently no property of that order enters the routing semantics.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.RefineSort
open BitCircuit RoutingCircuit
open LinearOccupationSort (sortBill arrange route recover)

variable {X A P : Type} [Encoding A] [Encoding P] {n p : ℕ}

def finEquiv (n : ℕ) : BitVec n ≃ Fin (2^n) where
  toFun x := x.toFin
  invFun x := BitVec.ofFin x
  left_inv _ := rfl
  right_inv _ := rfl

def packed (n : ℕ) : BitVec n ≃ Model.Bits n := by
  letI := Fintype.ofEquiv (Fin (2^n)) (finEquiv n).symm
  refine Equiv.ofBijective (code (A := BitVec n))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨Encoding.inj,?_⟩)
  rw [Fintype.card_congr (finEquiv n)]
  simp [Model.Bits]

def payload (x : P) : BitVec (width P) := (packed _).symm (code x)

abbrev payloadOrder (P : Type) [Encoding P] : LinearOrder P :=
  LinearOrder.lift' (fun x : P => (payload x).toNat) (by
    intro x y h
    exact Encoding.inj ((packed _).symm.injective (BitVec.toNat_inj.mp h)))

theorem payloadCompare (P : Type) [Encoding P] : let _ := payloadOrder P
    Compare P (4*width P+5) := by
  let _ := payloadOrder P
  have h : HasCost (payload (P:=P)) 0 := by
    refine HasCost.rewire (f := payload (P:=P)) (fun i => i) ?_
    intro x
    exact ((packed _).apply_symm_apply (code x)).symm
  have h' := (unsigned _).comp ((h.comp (HasCost.fst _ _)).pair (h.comp (HasCost.snd _ _)))
  unfold Compare
  have he : (fun z : P × P => decide (z.2 < z.1)) =
      fun z => (payload z.2).ult (payload z.1) := by
    funext z
    rw [BitVec.ult_eq_decide]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rfl
  dsimp only
  rw [he]
  simpa only [Nat.zero_add] using h'

variable [LinearOrder A] [Inhabited A] [Inhabited P]

theorem pass (hn : 0 < n) (ha : Compare A p) (a : X → Fin n → A) (v : X → Fin n → P) :
    From (fun x => (v x,a x)) (fun x => v x ∘ Tuple.sort (a x))
      (sortBill n p (4*width P+5) (width A) (width P)) := by
  let _ := payloadOrder P
  exact ((route hn ha (payloadCompare P)).restrict (fun x => (v x,a x))).fst.fst

theorem undo (hn : 0 < n) (ha : Compare A p) (a : X → Fin n → A) (v : X → Fin n → P) :
    From (fun x => (v x,a x)) (fun x => v x ∘ (Tuple.sort (a x)).symm)
      (sortBill n p (4*width P+5) (width A) (width P) +
        sortBill n (4*Nat.clog 2 (n+1)+5) (4*width P+5) (Nat.clog 2 (n+1)) (width P)) := by
  let _ := payloadOrder P
  let u := fun x => (v x,a x)
  let d := fun x i => (Tuple.sort (a x) i).castSucc
  have q := ((route hn ha (payloadCompare P)).restrict u).snd
  have w := (From.self u).fst.pair q
  rw [Nat.zero_add] at w
  have h := w.trans (pass hn (fin_compare (n+1)) d v)
  have e (x : X) : Tuple.sort (d x) = (Tuple.sort (a x)).symm := recover _
  simp only [e] at h
  exact h

end FourierSchur.RefineSort

end
end

-- Sorted Join
section

/-!
# Lemma A.5. Sorted joins

An update at key k is tagged 2k, a query at k is tagged 2k+1. Both may
appear anywhere in the input. The output includes the predecessor and an
exact-match bit. Among repeated updates at a key, the last input wins.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingNetwork
open FourierSchur.PhysicalRouting FourierSchur.RoutingRecord FourierSchur.StableRouting
open FourierSchur.PrefixCircuit FourierSchur.RestoreRouting
namespace FourierSchur.SortedJoin

variable {a b m : ℕ}

abbrev Input (a b m : ℕ) := Data (a+1) b m
abbrev Row (a b : ℕ) := Word (a+1) × Word b
abbrev Found (a b : ℕ) := Bool × Word a × Word b

def updateBit (k : Word (a+1)) : Bool := !k.val.testBit 0

def key (k : Word (a+1)) : Word a :=
  ⟨k.val / 2, by have h := k.isLt.trans_eq (pow_succ 2 a); omega⟩

def pack (k : Word a) (query : Bool) : Word (a+1) :=
  ⟨2*k.val + query.toNat,by rw [pow_succ]; cases query <;> simp <;> omega⟩

theorem key_pack (k : Word a) (q : Bool) : key (pack k q) = k := by
  apply Fin.ext
  cases q <;> simp [pack,key]
  omega

theorem update_pack (k : Word a) (q : Bool) : updateBit (pack k q) = !q := by
  cases q <;> simp [pack,updateBit]

theorem code_word (k : Word a) (i : Fin (width (Word a))) :
    code k i = k.val.testBit i.val := by
  change (toBits k).getLsbD _ = _
  rw [← BitVec.testBit_toNat, toBits_val]

theorem width_word (a : ℕ) : width (Word a) = a :=
  Nat.clog_pow 2 a (by decide)

theorem key_cost (a : ℕ) : HasCost (fun x : Word (a+1) => key x) 0 := by
  refine HasCost.rewire (fun i => ⟨i.val+1,?_⟩) ?_
  · exact (Nat.succ_lt_succ (i.isLt.trans_eq (width_word a))).trans_eq (width_word (a+1)).symm
  · intro x
    funext i
    rw [Function.comp_apply, code_word, code_word]
    exact (Nat.testBit_div_two _ _).symm

theorem update_cost (a : ℕ) : HasCost (fun x : Word (a+1) => updateBit x) 1 := by
  have h : HasCost (fun x : Word (a+1) => x.val.testBit 0) 0 := by
    refine HasCost.rewire (fun _ => ⟨0,by rw [width_word]; omega⟩) ?_
    intro x
    funext i
    exact code_word x ⟨0,by rw [width_word]; omega⟩
  exact (HasCost.binary (fun v _ => !v)).comp (h.pair h)

def row (r : Row a b) : Found a b := (updateBit r.1,key r.1,r.2)

def empty (a b : ℕ) : Found a b := (false,0,0)

def strip (y : WithTop (Cell (a+1) b m)) : Row a b :=
  ((ofLex (ofLex (unpack y)).2).1,(ofLex (ofLex (ofLex (unpack y)).2).2).2)

def stream (x : Input a b m) (i : ℕ) : Bool × Found a b :=
  let r := row (strip ((network m).run (padded x) i))
  (r.1, r)

def scanAt (x : Input a b m) (i : ℕ) : Found a b :=
  recent (empty a b) (stream x) (i+1)

theorem row_cost (a b : ℕ) : HasCost (fun r : Row a b => ((row r).1,row r)) 2 := by
  have k := HasCost.fst (Word (a+1)) (Word b)
  have v := HasCost.snd (Word (a+1)) (Word b)
  have t := (update_cost a).comp k
  exact t.pair (t.pair (((key_cost a).comp k).pair v))

theorem stream_cost (a b m : ℕ) :
    From (fun x : Input a b m => result x) (fun x => take (count m) (stream x))
      (count m * 2) := by
  apply From.tab
  intro i
  have h := (From.self (fun x : Input a b m => result x)).fst.get i
  exact (h.map (untag_cost (a+1) b m)).map (row_cost a b)

theorem width_found (a b : ℕ) : width (Found a b) = 1+(a+b) := by
  rw [width_product,width_product,width_word,width_word]
  rfl

theorem scan_cost (a b m : ℕ) :
    From (fun x : Input a b m => result x) (fun x => take (count m) (scanAt x))
      (count m * 2 + (2 + count m * ((1+(a+b))*3))) := by
  have hs := accumulate (count m) update (empty a b) (PrefixCircuit.update_cost (Found a b))
  rw [width_found] at hs
  have h := (stream_cost a b m).trans (hs.restrict (fun x : Input a b m => stream x))
  refine (h.trans (t := 0) ?_).weaken (by omega)
  apply From.wires
  intro i
  exact (From.self _).get (⟨i.val+1,by omega⟩ : Fin (count m + 1))

theorem stream_tag (x : Input a b m) (i j : Fin m)
    (h : (result x).1 ⟨i.val,i.isLt.trans_le (Primitives.width_clog m)⟩ =
      ↑(tag x j.val)) :
    stream x i.val = (updateBit (x j).1,row (x j)) := by
  change (network m).run (padded x) i.val = _ at h
  simp only [stream,h,tag,dif_pos j.isLt]
  rfl

/-- Prefix evaluation either found no update, or the maximal update position. -/
theorem recent_spec {B : Type} (init : B) (u : ℕ → Bool × B) (k : ℕ) :
    (recent init u k = init ∧ ∀ i, i < k → (u i).1 = false) ∨
    ∃ j, j < k ∧ (u j).1 = true ∧ recent init u k = (u j).2 ∧
      ∀ i, i < k → (u i).1 = true → i ≤ j := by
  induction k with
  | zero => exact Or.inl ⟨rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ k ih =>
    cases h : (u k).1 with
    | true =>
      exact Or.inr ⟨k,by omega,h,by simp [recent,accumulated,update,h],fun i hi _ => by omega⟩
    | false =>
      have e : recent init u (k+1) = recent init u k := by
        simp [recent,accumulated,update,h]
      rw [e]
      rcases ih with ⟨he,hn⟩|⟨j,hj,ht,he,hm⟩
      · refine Or.inl ⟨he,fun i hi => ?_⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
        · exact hn _ hl
        · exact h
      · refine Or.inr ⟨j,by omega,ht,he,fun i hi hu => ?_⟩
        have hn : i ≠ k := by rintro rfl; simp [h] at hu
        exact hm i (by omega) hu

def same (k : Word a) (y : Found a b) := y.1 && decide (y.2.1 = k)

theorem same_cost (a b : ℕ) :
    HasCost (fun v : Row a b × Found a b => same (key v.1.1) v.2) (2*(4*a+5)+2) := by
  have t := HasCost.fst (Row a b) (Found a b)
  have k := (key_cost a).comp ((HasCost.fst _ _).comp t)
  have s := HasCost.snd (Row a b) (Found a b)
  have u := (HasCost.fst _ _).comp s
  have r := (HasCost.fst _ _).comp ((HasCost.snd _ _).comp s)
  have hf := fin_compare (2^a)
  rw [Nat.clog_pow 2 a (by decide)] at hf
  unfold Compare at hf
  have h := BitArithmetic.gate (· && ·) u
    (BitArithmetic.gate (fun l r => !(l || r)) (hf.comp (k.pair r)) (hf.comp (r.pair k)))
  have he (x y : Word a) :
      decide (x = y) = !(decide (x < y) || decide (y < x)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff,
      decide_eq_false_iff_not, not_lt]
    exact ⟨fun e => ⟨e.ge,e.le⟩,fun ⟨hl,hr⟩ => le_antisymm hr hl⟩
  simp only [same,he]
  exact h.mono (by omega)

def predecessor (x : Input a b m) := restore x (scanAt x)

def answer (x : Input a b m) (i : Fin m) : Bool × Found a b :=
  (same (key (x i).1) (predecessor x i),predecessor x i)

def Eligible (x : Input a b m) (i j : Fin m) : Prop :=
  updateBit (x j).1 = true ∧ key (x j).1 ≤ key (x i).1

def Match (x : Input a b m) (i j : Fin m) : Prop :=
  updateBit (x j).1 = true ∧ key (x j).1 = key (x i).1

theorem update_iff (v : Word (a+1)) : updateBit v = true ↔ v.val % 2 = 0 := by
  simp only [updateBit,Bool.not_eq_true',← Nat.mod_two_eq_zero_iff_testBit_zero]

theorem query_iff (v : Word (a+1)) : updateBit v = false ↔ v.val % 2 = 1 := by
  simp only [updateBit,Bool.not_eq_false',← Nat.mod_two_eq_one_iff_testBit_zero]

theorem updates_order {u v : Word (a+1)} (hu : updateBit u = true) (hv : updateBit v = true) :
    (u < v ↔ key u < key v) ∧ (u = v ↔ key u = key v) := by
  rw [update_iff] at hu hv
  simp only [Fin.lt_def,Fin.ext_iff,key]
  omega

theorem query_order {u v : Word (a+1)} (hu : updateBit u = true) (hv : updateBit v = false) :
    (u < v ↔ key u ≤ key v) := by
  rw [update_iff] at hu
  rw [query_iff] at hv
  simp only [Fin.lt_def,Fin.le_def,key]
  omega

theorem stable_all (x : Data a b m) :
    ∃ σ : Equiv.Perm (Fin m),
      (∀ i : Fin m, (result x).1 ⟨i.val, i.isLt.trans_le (Primitives.width_clog m)⟩ =
        ↑(tag x (σ i).val)) ∧
      (∀ i j, i ≤ j → (x (σ i)).1 ≤ (x (σ j)).1) ∧
      (∀ i j, i ≤ j → (x (σ i)).1 = (x (σ j)).1 → σ i ≤ σ j) := by
  by_cases hm : 1 < m
  · exact stable x hm
  refine ⟨Equiv.refl _,?_,?_,fun _ _ h _ => h⟩
  · intro i
    change (Primitives.sorter (Nat.clog 2 m)).run (padded x) i.val = ↑(tag x i.val)
    rw [Nat.clog_of_right_le_one (by omega : m ≤ 1)]
    exact if_pos i.isLt
  · intro i j _
    rw [show i = j from Fin.ext (by omega)]

/-- A query returns the last update at the greatest key below or equal to
its own. The first alternative covers the empty eligible set. -/
theorem predecessor_spec (x : Input a b m) (i : Fin m)
    (hi : updateBit (x i).1 = false) :
    (predecessor x i = empty a b ∧ ∀ k, ¬ Eligible x i k) ∨
    ∃ j, Eligible x i j ∧ predecessor x i = row (x j) ∧
      ∀ k, Eligible x i k →
        key (x k).1 < key (x j).1 ∨ key (x k).1 = key (x j).1 ∧ k ≤ j := by
  obtain ⟨σ,hσ,ho,hs⟩ := stable_all x
  obtain ⟨t,rfl⟩ := σ.surjective i
  have he (k : Fin m) : Eligible x (σ t) (σ k) ↔
      (stream x k.val).1 = true ∧ k.val < t.val+1 := by
    rw [Eligible,stream_tag x k (σ k) (hσ k)]
    refine and_congr_right fun hk => ?_
    rw [← query_order hk hi]
    constructor
    · intro hlt
      by_contra hn
      exact hlt.not_ge (ho t k (Fin.le_def.mpr (by omega)))
    · intro hle
      refine lt_of_le_of_ne (ho k t (Fin.le_def.mpr (by omega))) ?_
      intro heq
      rw [heq,hi] at hk
      contradiction
  rw [predecessor,restore_perm x _ σ hσ t,scanAt]
  rcases recent_spec (empty a b) (stream x) (t.val+1) with ⟨h,h₀⟩|⟨j,hj,ht,hr,hmax⟩
  · refine Or.inl ⟨h,fun k hk => ?_⟩
    obtain ⟨l,rfl⟩ := σ.surjective k
    obtain ⟨ha,hb⟩ := (he l).mp hk
    rw [h₀ l hb] at ha
    contradiction
  · let p : Fin m := ⟨j,by omega⟩
    have hp : Eligible x (σ t) (σ p) := (he p).mpr ⟨ht,hj⟩
    refine Or.inr ⟨σ p,hp,hr.trans (congrArg Prod.snd (stream_tag x p _ (hσ p))),?_⟩
    intro k hk
    obtain ⟨l,rfl⟩ := σ.surjective k
    obtain ⟨ha,hb⟩ := (he l).mp hk
    have hl : l ≤ p := hmax l.val hb ha
    have H := updates_order hk.1 hp.1
    rcases lt_or_eq_of_le (ho l p hl) with hlt|heq
    · exact Or.inl (H.1.mp hlt)
    · exact Or.inr ⟨H.2.mp heq,hs _ _ hl heq⟩

/-- In particular the exact-match bit detects missing keys. Duplicates
are resolved by greatest original position, even if the query came first. -/
theorem exact_spec (x : Input a b m) (i : Fin m)
    (hi : updateBit (x i).1 = false) :
    ((answer x i).1 = false ∧ ∀ k, ¬ Match x i k) ∨
    ∃ j, Match x i j ∧ (∀ k, Match x i k → k ≤ j) ∧
      answer x i = (true,true,key (x i).1,(x j).2) := by
  rcases predecessor_spec x i hi with ⟨h,h₀⟩|⟨j,hj,he,hmax⟩
  · refine Or.inl ⟨by simp [answer,h,same,empty],fun k hk => h₀ k ⟨hk.1,hk.2.le⟩⟩
  · by_cases h : key (x j).1 = key (x i).1
    · refine Or.inr ⟨j,⟨hj.1,h⟩,fun k hk => ?_,by simp [answer,he,row,same,hj.1,h]⟩
      exact (hmax k ⟨hk.1,hk.2.le⟩).elim (fun hlt => (hlt.ne (hk.2.trans h.symm)).elim)
        And.right
    · refine Or.inl ⟨by simp [answer,he,row,same,h],fun k hk => ?_⟩
      have hh := hmax k ⟨hk.1,hk.2.le⟩
      exact hh.elim (fun hlt => (hlt.not_ge (hj.2.trans hk.2.ge)).elim)
        (fun heq => h (heq.1.symm.trans hk.2))

def comparator (a b m : ℕ) :=
  2*1+(2*(4*(a+1)+5)+(2*(4*Nat.clog 2 (m+1)+5)+(4*b+5)+2)+2)+2

def taggedWidth (a b m : ℕ) := 1+(a+1+(Nat.clog 2 (m+1)+b))

def sortNodes (a b m : ℕ) :=
  count m * 4 + (network m).cost * (5*(comparator a b m + taggedWidth a b m*3))

def scanNodes (a b m : ℕ) :=
  count m * 2 + (2 + count m * ((1+(a+b))*3))

def restoreNodes (a b m : ℕ) :=
  (network m).cost * (4*((1+(a+b))*3))

def nodes (a b m : ℕ) :=
  sortNodes a b m + (scanNodes a b m + restoreNodes a b m) + m*(2*(4*a+5)+2)

theorem sort_cost (a b m : ℕ) :
    From (fun x : Input a b m => x) result (sortNodes a b m) := by
  have h := (both (network m) (cell_compare (a+1) b m)).1
  rw [cell_width] at h
  exact (pad_cost (a+1) b m (count m)).trans (h.restrict (fun x : Input a b m => padded x))

theorem predecessor_cost (a b m : ℕ) :
    From (fun x : Input a b m => result x) predecessor
      (scanNodes a b m + restoreNodes a b m) := by
  let u := fun x : Input a b m => (take (count m) (scanAt x),(result x).2)
  have hu := From.self u
  have hr := restore_cost u scanAt hu.fst hu.snd
  rw [width_found] at hr
  exact ((scan_cost a b m).pair (From.self _).snd).trans hr

theorem answer_cost (a b m : ℕ) :
    From (fun x : Input a b m => x) answer (nodes a b m) := by
  have h := (sort_cost a b m).trans (predecessor_cost a b m)
  refine (h.pair (From.self _)).trans (t := m*(2*(4*a+5)+2)) ?_
  apply From.tab
  intro i
  have u := From.self (fun x : Input a b m => (predecessor x,x))
  have r := u.fst.get i
  exact ((((u.snd.get i).pair r).map (same_cost a b)).pair r).weaken (by omega)

def budget (a b m : ℕ) := 130000*m*(a+b+Nat.clog 2 (2*m))*(Nat.clog 2 (2*m))^2

theorem bound (n q m c r a b K R : ℕ)
    (hn : n ≤ 2*K) (hq : q ≤ 2*K) (hm : m ≤ K) (hK : 1 ≤ K)
    (hc : c ≤ 50*R) (hr : r ≤ 3*R) (ha : a+b+1 ≤ R) :
    192 * (n * 4 + q * (5*(c + r*3)) +
      (n * 2 + (2 + n * ((1+(a+b))*3)) + q * (4*((1+(a+b))*3))) +
      m*(2*(4*a+5)+2)) + m*(a+1+b) + (m*(a+1+b)+m*(1+(1+(a+b)))) ≤
      130000*K*R := by
  have hp : 1 ≤ R := by omega
  have h₀ : K ≤ K*R := Nat.le_mul_of_pos_right _ hp
  have h₁ := Nat.mul_le_mul hq hr
  have h₂ := Nat.mul_le_mul hq hc
  have h₃ := Nat.mul_le_mul hn ha
  have h₄ := Nat.mul_le_mul hm ha
  have h₅ := Nat.mul_le_mul hq ha
  nlinarith only [hK,h₀,h₁,h₂,h₃,h₄,h₅,hn,hm,Nat.zero_le (m*b)]

theorem budget_bound (a b m : ℕ) (hm : 0 < m) :
    192 * nodes a b m + m*(a+1+b) + (m*(a+1+b)+m*(1+(1+(a+b)))) ≤ budget a b m := by
  let L := Nat.clog 2 (2*m)
  let K := m*L^2
  let R := a+b+L
  have hL : 1 ≤ L := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hK : m ≤ K := Nat.le_mul_of_pos_right _ (by exact pow_pos hL _)
  have hn : count m ≤ 2*K := by
    apply le_trans _ (Nat.mul_le_mul_left 2 hK)
    rcases lt_or_eq_of_le (show 1 ≤ m from hm) with h|h
    · exact (Primitives.width_clog_lt m h).le
    · subst m
      rw [count,Nat.clog_one_right,Primitives.width]
      exact le_rfl.trans (by decide : 1 ≤ 2*1)
  have hq : (network m).cost ≤ 2*K := by
    by_cases h : 1 < m
    · refine (Primitives.sorting_network (α := ℕ) m h).1.trans ?_
      unfold K
      rw [← mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.clog_mono_right 2 (by omega)) _)
    · rw [network,Nat.clog_of_right_le_one (by omega : m ≤ 1)]
      exact Nat.zero_le _
  have hl : Nat.clog 2 (m+1) ≤ L := Nat.clog_mono_right 2 (by omega)
  have he : budget a b m = 130000*K*R := by
    unfold budget K R L
    ring
  rw [he]
  exact bound (count m) (network m).cost m (comparator a b m) (taggedWidth a b m)
    a b K R hn hq hK (by omega) (by unfold comparator R; omega)
      (by unfold taggedWidth R; omega) (by unfold R; omega)

/-- Clean reversible evaluation of all predecessor and exact matches
in the original record order. The same gate bound holds for the adjoint. -/
theorem physical (a b m : ℕ) :
    Reversible (fun x : Input a b m => x) (fun x => (x,answer x)) (budget a b m) := by
  by_cases hm : 0 < m
  · refine realize ((From.self _).pair (answer_cost a b m)) (From.self _).fst _ ?_
    rw [Nat.zero_add,Nat.add_zero,width_product,input_width,width_function,Fintype.card_fin,
      width_product,width_found]
    exact budget_bound a b m hm
  · have h : From (fun x : Input a b m => x) answer 0 := by
      apply From.wires
      intro i
      exact (hm (Nat.zero_lt_of_lt i.isLt)).elim
    refine realize ((From.self _).pair h) (From.self _).fst _ ?_
    simp [Input,Data,budget,show m = 0 by omega]

end FourierSchur.SortedJoin

end
end

-- Sign Post Keys
section

/-! # Lemma 5.4. Generating row-major sort keys

Live entries have key (row, column). Inactive entries have key (n, position),
so every valid live entry precedes every inactive entry even for empty shapes.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SignPostKeys
open Model GateBounds FourierCode RoutingCircuit Tableaux Transpose
open BitCircuit (HasCost)

variable {n w : ℕ}

abbrev keySize (n : ℕ) := Nat.clog 2 (n+1) + Nat.clog 2 (n+1)
def keyCost (n : ℕ) := n * (10*bits (n+1)+9)

def fid (i : Fin n) (z : Fin 4) : Fin (n*4+1) := (finProdFinEquiv (i,z)).succ

def live (b : Bool) (p : Pairs n) (i : Fin n) : BitVec (keySize n) :=
  toBits (fields (pairs p) (fid i (if b then 2 else 0))) ++
  toBits (fields (pairs p) (fid i (if b then 3 else 1)))

def dead (i : Fin n) : BitVec (keySize n) :=
  toBits (Fin.last n) ++ toBits i.castSucc

def keys (b : Bool) (p : Pairs n) (i : Fin n) : BitVec (keySize n) :=
  if i.val < p.1.val then live b p i else dead i

theorem append_cost (w : ℕ) :
    HasCost (fun z : BitVec w × BitVec w => z.1 ++ z.2) 0 := by
  refine (HasCost.ofBits (f := fun z : BitVec w × BitVec w => z.1 ++ z.2)
    (s := 0) ?_).mono (by simp)
  intro j
  by_cases h : j.val < w
  · simp only [BitVec.getLsbD_append,if_pos h]
    exact (HasCost.snd _ _).bit ⟨j.val,h⟩
  · simp only [BitVec.getLsbD_append,if_neg h]
    exact (HasCost.fst _ _).bit ⟨j.val-w,by omega⟩

theorem live_cost (b : Bool) (i : Fin n) :
    From (code n).output (fun p => live b p i) 0 :=
  ((SignPostRead.read pairs (fid i (if b then 2 else 0))).pair
    (SignPostRead.read pairs (fid i (if b then 3 else 1)))).map (append_cost _)

theorem flag_cost (i : Fin n) :
    From (code n).output (fun p => decide (i.val < p.1.val)) (4*bits (n+1)+7) := by
  have hc : From (code n).output (fun _ => toBits i.castSucc) 2 :=
    ⟨_,HasCost.const _ _, fun _ => rfl⟩
  have h := ((SignPostRead.read (pairs (n := n)) 0).pair hc).map (unsigned _)
  have e : (fun p : Pairs n => (toBits i.castSucc).ult (toBits (fields (pairs p) 0))) =
      fun p => decide (i.val < p.1.val) := by
    funext p
    rw [BitVec.ult_eq_decide,toBits_val,toBits_val,first]
    rfl
  rw [← e]
  exact h.weaken (by unfold bits; omega)

theorem keys_cost (n : ℕ) (b : Bool) :
    From (code n).output (keys b) (keyCost n) := by
  apply From.tab
  intro i
  have hd : From (code n).output (fun _ => dead i) 2 :=
    ⟨_,HasCost.const _ _,fun _ => rfl⟩
  have h := ((flag_cost i).pair ((live_cost b i).pair hd)).map (RoutingCircuit.select _)
  simp only [decide_eq_true_eq] at h
  exact h.weaken (by rw [BitCircuit.width_bitvec]; unfold keySize bits; omega)

def chosen (p : Pairs n) (b : Bool) : SYT p.2.1 :=
  if b then p.2.2.2 else p.2.2.1

def order (p : Pairs n) (b : Bool) : Perm p.1.val :=
  (rowOrder _).trans (chosen p b).val

theorem append_val (x y : BitVec w) : (x ++ y).toNat = x.toNat * 2^w + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem live_val (b : Bool) (p : Pairs n) (i : Fin n) (h : i.val < p.1.val) :
    (keys b p i).toNat =
      (row ((chosen p b).val.symm ⟨i.val,h⟩)).val * 2^bits (n+1) +
      (col ((chosen p b).val.symm ⟨i.val,h⟩)).val := by
  rw [keys,if_pos h,live,append_val,toBits_val,toBits_val,fid,fid,
    record (pairs p) i _ h,record (pairs p) i _ h]
  cases b <;> rfl

theorem dead_val (b : Bool) (p : Pairs n) (i : Fin n) (h : ¬ i.val < p.1.val) :
    (keys b p i).toNat = n * 2^bits (n+1) + i.val := by
  rw [keys,if_neg h,dead,append_val,toBits_val,toBits_val]
  rfl

theorem sorted_val (b : Bool) (p : Pairs n) (i j : Fin n) (hi : i.val < p.1.val)
    (e : j.val = (order p b ⟨i.val,hi⟩).val) :
    (keys b p j).toNat =
      (row (rowOrder p.2.1 ⟨i.val,hi⟩)).val * 2^bits (n+1) +
      (col (rowOrder p.2.1 ⟨i.val,hi⟩)).val := by
  have hj : j.val < p.1.val := e.symm ▸ (order p b ⟨i.val,hi⟩).isLt
  have he : (⟨j.val,hj⟩ : Fin p.1.val) = (chosen p b).val (rowOrder _ ⟨i.val,hi⟩) := Fin.ext e
  rw [live_val b p j hj,he,Equiv.symm_apply_apply]

theorem more {a b i j D : ℕ} (h : a < b) (hi : i < D) :
    a*D + i < b*D + j := by
  have hm := Nat.mul_le_mul_right D (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at hm
  omega

theorem order_strict {k : ℕ} (s : Shape k) :
    StrictMono (fun i => toLex (rowOrder s i).val) := by
  apply (rowOrder_spec s).strictMono_of_injective
  intro i j h
  exact (rowOrder s).injective (Subtype.ext (toLex.injective h))

theorem strict (b : Bool) (p : Pairs n) (π : Perm n)
    (ha : ∀ (i : Fin n) (hi : i.val < p.1.val), (π i).val = (order p b ⟨i.val,hi⟩).val)
    (hd : ∀ (i : Fin n), ¬ i.val < p.1.val → π i = i) :
    StrictMono (fun i => (keys b p (π i)).toNat) := by
  intro i j hij
  change (keys b p (π i)).toNat < (keys b p (π j)).toNat
  have hh : i.val < j.val := hij
  by_cases hi : i.val < p.1.val
  · rw [sorted_val b p i _ hi (ha i hi)]
    have hc : (col (rowOrder p.2.1 ⟨i.val,hi⟩)).val < 2^bits (n+1) :=
      (col (rowOrder p.2.1 ⟨i.val,hi⟩)).isLt.trans
        (p.1.isLt.trans_le (Nat.le_pow_clog (by decide) (n+1)))
    by_cases hj : j.val < p.1.val
    · rw [sorted_val b p j _ hj (ha j hj)]
      rcases Prod.Lex.toLex_lt_toLex.mp (order_strict p.2.1
        (show (⟨i.val,hi⟩ : Fin p.1.val) < ⟨j.val,hj⟩ from hh)) with h | ⟨h,h'⟩
      · exact more h hc
      · unfold row
        rw [h]
        exact Nat.add_lt_add_left h' _
    · rw [hd j hj,dead_val b p j hj]
      exact more ((row (rowOrder p.2.1 ⟨i.val,hi⟩)).isLt.trans_le
        (Nat.le_of_lt_succ p.1.isLt)) hc
  · have hj : ¬ j.val < p.1.val := by omega
    rw [hd i hi,hd j hj,dead_val b p i hi,dead_val b p j hj]
    exact Nat.add_lt_add_left hh _

end FourierSchur.SignPostKeys

end
end

-- Uniform Digit Compare
section

/-! Conditional phases for two little-endian registers. The equality
pattern and all possible highest differing positions are disjoint. No
ancilla bits are needed even when the spectator is not initialized. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.UniformDigitPhase
open Model NandCompiler RoutingRecord UniformPattern
open scoped Classical

variable {w m : ℕ}

abbrev N (w m : ℕ) := w+w+w+m

def X (w m : ℕ) := left (w+w+w) m ∘ left (w+w) w ∘ left w w
def Y (w m : ℕ) := left (w+w+w) m ∘ right (w+w) w
def T (w m : ℕ) := right (w+w+w) m

def pack (x flag y : Bits w) (t : Bits m) : Bits (N w m) :=
  join (join (join x flag) y) t

theorem readX (x f y : Bits w) (t : Bits m) (i : Fin w) :
    pack x f y t (X w m i) = x i := by simp [pack,X,join_left]

theorem readY (x f y : Bits w) (t : Bits m) (i : Fin w) :
    pack x f y t (Y w m i) = y i := by simp [pack,Y,join_left,join_right]

theorem readT (x f y : Bits w) (t : Bits m) (i : Fin m) :
    pack x f y t (T w m i) = t i := by simp [pack,T,join_right]

def test (s : Bits (N w m)) (i : Option (Fin w)) : Prop :=
  s ∘ T w m = zeros m ∧ match i with
  | none => s ∘ Y w m = zeros w
  | some k => s (X w m k) = true ∧ s (Y w m k) = true ∧
      ∀ j, k < j → s (Y w m j) = false

theorem pattern_none (w m : ℕ) (hw : 0 < w) (z : ℂ) (hz : ‖z‖ = 1) :
    Realizes (fun s : Bits (N w m) => test (w := w) (m := m) s none) z (4*(N w m)^4) := by
  let A := fun i => i ∈ Set.range (T w m) ∨ i ∈ Set.range (Y w m)
  have ha : ∃ i, A i := ⟨_,Or.inr ⟨⟨0,hw⟩,rfl⟩⟩
  refine pattern A ha (zeros _) _ ?_ z hz
  intro s
  constructor
  · rintro ⟨h,g⟩ i (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact congrFun h j
    · exact congrFun g j
  · exact fun h => ⟨funext fun j => h _ (Or.inl ⟨j,rfl⟩),
      funext fun j => h _ (Or.inr ⟨j,rfl⟩)⟩

theorem pattern_some (w m : ℕ) (i : Fin w) (z : ℂ) (hz : ‖z‖ = 1) :
    Realizes (fun s : Bits (N w m) => test (w := w) (m := m) s (some i)) z (4*(N w m)^4) := by
  let A := fun j => j ∈ Set.range (T w m) ∨ j = X w m i ∨ j = Y w m i ∨
    ∃ k, i < k ∧ j = Y w m k
  let v := pack (fun _ : Fin w => true) (zeros w) (fun k => decide (k = i)) (zeros m)
  refine pattern A ⟨_,Or.inr (Or.inl rfl)⟩ v _ ?_ z hz
  intro s
  constructor
  · rintro ⟨ht,hx,hy,hr⟩ j (⟨k,rfl⟩|rfl|rfl|⟨k,hk,rfl⟩)
    · exact (congrFun ht k).trans (readT _ _ _ _ _).symm
    · simp only [v,readX,hx]
    · simp [v,readY,hy]
    · simp [v,readY,hr k hk,hk.ne']
  · intro h
    refine ⟨funext fun j => (h _ (Or.inl ⟨j,rfl⟩)).trans (readT _ _ _ _ _),?_,?_,?_⟩
    · exact (h _ (Or.inr (Or.inl rfl))).trans (readX _ _ _ _ _)
    · rw [h _ (Or.inr (Or.inr (Or.inl rfl)))]
      simp [v,readY]
    · intro k hk
      rw [h _ (Or.inr (Or.inr (Or.inr ⟨k,hk,rfl⟩)))]
      simp [v,readY,hk.ne']

theorem unique (i j : Option (Fin w)) (s : Bits (N w m))
    (hi : test (m := m) s i) (hj : test (m := m) s j) : i = j := by
  cases i <;> cases j
  · rfl
  · rename_i j
    exact False.elim (Bool.false_ne_true ((congrFun hi.2 j).symm.trans hj.2.2.1))
  · rename_i i
    exact False.elim (Bool.false_ne_true ((congrFun hj.2 i).symm.trans hi.2.2.1))
  · rename_i i j
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (Bool.false_ne_true ((hi.2.2.2 j h).symm.trans hj.2.2.1))
    · exact congrArg some h
    · exact False.elim (Bool.false_ne_true ((hj.2.2.2 i h).symm.trans hi.2.2.1))

def accepts (s : Bits (N w m)) : Prop :=
  ∃ i : Option (Fin w), test (m := m) s i

theorem compare_pattern (w m : ℕ) (hw : 0 < w) (z : ℂ) (hz : ‖z‖ = 1) :
    Realizes (accepts (w := w) (m := m)) z ((w+1)*(4*(N w m)^4)) := by
  have h := UniformPattern.union
    (fun i : Option (Fin w) => fun s : Bits (N w m) => test (m := m) s i) z (4*(N w m)^4)
    (unique (m := m)) (fun
      | none => pattern_none w m hw z hz
      | some i => pattern_some w m i z hz) Finset.univ
  simpa using! h

def compared (s : Bits (N w m)) : Prop :=
  s ∘ T w m = zeros m ∧
    (s ∘ X w m = s ∘ Y w m ∨ ∃ i, higher (s ∘ X w m) (s ∘ Y w m) i)

theorem xor_eq (x y : Bool) : (y ^^ x) = false ↔ x = y := by
  cases x <;> cases y <;> decide

theorem xor_high (x y : Bool) : (x = true ∧ (y ^^ x) = true) ↔ (x = true ∧ y = false) := by
  cases x <;> cases y <;> decide

theorem compare_correct (s r : Bits (N w m))
    (hx : r ∘ X w m = s ∘ X w m)
    (ht : r ∘ T w m = s ∘ T w m)
    (hy : ∀ i, r (Y w m i) = (s (Y w m i) ^^ s (X w m i))) :
    accepts (w := w) (m := m) r ↔ compared (w := w) (m := m) s := by
  have hx' (i : Fin w) : r (X w m i) = s (X w m i) := congrFun hx i
  have e : r ∘ Y w m = zeros w ↔ s ∘ X w m = s ∘ Y w m := by
    simp only [funext_iff,Function.comp_apply,zeros,hy,xor_eq]
  have h (i : Fin w) : test (m := m) r (some i) ↔
      s ∘ T w m = zeros m ∧ higher (s ∘ X w m) (s ∘ Y w m) i := by
    simp only [test,higher,ht,hx',hy,Function.comp_apply,xor_eq]
    rw [← and_assoc (a := s (X w m i) = true),xor_high,and_assoc]
  constructor
  · rintro ⟨_|i,hi⟩
    · exact ⟨ht ▸ hi.1,Or.inl (e.mp hi.2)⟩
    · exact ⟨((h i).mp hi).1,Or.inr ⟨i,((h i).mp hi).2⟩⟩
  · rintro ⟨hs,h₁|⟨i,h₁⟩⟩
    · exact ⟨none,ht.trans hs,e.mpr h₁⟩
    · exact ⟨some i,(h i).mpr ⟨hs,h₁⟩⟩

theorem comparator (w m : ℕ) (hw : 0 < w) (z : ℂ) (hz : ‖z‖ = 1) :
    Realizes (compared (w := w) (m := m)) z ((w+1)*(4*(N w m)^4)+2*w) := by
  have hi : Function.Injective (Y w m) := (left_inj _ _).comp (right_inj _ _)
  have hx : Apart (X w m) (Y w m) := fun i j => (left_inj _ _).ne (separate _ _ _ _)
  have ht : Apart (T w m) (Y w m) := fun i j => (separate _ _ _ _).symm
  obtain ⟨c,hc,e⟩ := (Bennett.physical_library _).copy _ _ hi hx
  have h : ∀ s, ∃ r, run c (ket s) = ket r ∧
      (accepts (w := w) (m := m) r ↔ compared (w := w) (m := m) s) := by
    intro s
    obtain ⟨r,hr,hy,hf⟩ := e s
    exact ⟨r,hr,compare_correct s r (hf.read hx) (hf.read ht) hy⟩
  obtain ⟨d,hd,ed⟩ := conjugate c h (compare_pattern w m hw z hz)
  exact ⟨d,by omega,ed⟩

theorem estimate (w m : ℕ) :
    (w+1)*(4*(N w m)^4)+2*w ≤ 1000*(w+m+1)^6 := by
  let L := w+m+1
  have h₁ : N w m ≤ 3*L := by unfold N L; omega
  have h₂ : L ≤ L^6 := Nat.le_self_pow (by decide) _
  have h₃ : L^5 ≤ L^6 := Nat.pow_le_pow_right (by unfold L; omega) (by decide)
  have h₄ := Nat.mul_le_mul (show w+1 ≤ L by unfold L; omega)
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h₁ 4))
  rw [show L*(4*(3*L)^4) = 324*L^5 by ring] at h₄
  change _ ≤ 1000*L^6
  omega

theorem phase (w m : ℕ) (hw : 0 < w) (z : ℂ) (hz : ‖z‖ = 1) (good : Bool) :
    ∃ c : Circuit (w+w+w+m), c.length ≤ 1000*(w+m+1)^6 ∧
      ∀ (ψ : Space (w+w+w+m)) (x : Word w) (flag : Bits w) (y : Word w) (t : Bits m),
        run c ψ (key x flag y t) =
          if (t = zeros m ∧ (if good then y ≤ x else y.val = 0))
          then z * ψ (key x flag y t) else ψ (key x flag y t) := by
  have hx (x : Word w) (f : Bits w) (y : Word w) (t : Bits m) :
      key x f y t ∘ X w m = bits x := funext (readX _ _ _ _)
  have hy (x : Word w) (f : Bits w) (y : Word w) (t : Bits m) :
      key x f y t ∘ Y w m = bits y := funext (readY _ _ _ _)
  have ht (x : Word w) (f : Bits w) (y : Word w) (t : Bits m) :
      key x f y t ∘ T w m = t := funext (readT _ _ _ _)
  cases good
  · obtain ⟨c,hc,e⟩ := pattern_none w m hw z hz
    have hl : 4*(N w m)^4 ≤ (w+1)*(4*(N w m)^4)+2*w :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _)
    refine ⟨c,hc.trans (hl.trans (estimate _ _)),?_⟩
    intro ψ x f y t
    have he : bits y = zeros w ↔ y.val = 0 := by
      let a : Word w := ⟨0,by positivity⟩
      have h : bits a = zeros w := by funext i; simp [bits,a,zeros]
      rw [← h,(bits_bijective w).injective.eq_iff,Fin.ext_iff]
    rw [e]
    simp only [test,hy,ht,he,Bool.false_eq_true,if_false]
  · obtain ⟨c,hc,e⟩ := comparator w m hw z hz
    refine ⟨c,hc.trans (estimate _ _),?_⟩
    intro ψ x f y t
    have he : x = y ∨ y < x ↔ y ≤ x := by rw [eq_comm,or_comm,← le_iff_lt_or_eq]
    rw [e]
    simp only [compared,hx,hy,ht,(bits_bijective w).injective.eq_iff,higher_iff,he,if_true]

end FourierSchur.UniformDigitPhase

end
end

-- SK Step
section

/-! # A.6. One Solovay–Kitaev refinement of allowed gate words

For any fixed number of wires, the circuit adds one correction for each
non-pivot spectral coordinate. Up to three wires this gives a single
recurrence independent of the dimension.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKStep
open Model Library LibrarySynthesis SpecialLibrary SKStepCore

variable {G : Alphabet} {n b : ℕ} {δ : ℝ}

/-- The exact dimension factor in the refinement, before rounding the
constants for the register sizes used in synthesis. -/
theorem dimension_bound (hG : Closed G) (hs : Special G)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (h : Budget G n (δ ^ 2) b) :
    Budget G n ((↑(2 ^ n - 1 : ℕ) : ℝ) * (120 * δ ^ 3)) ((1 + 4 * (2 ^ n - 1)) * b) := by
  intro U hU
  obtain ⟨C, hC, lc, eC⟩ := h U hU
  obtain ⟨l, ll, hl, he⟩ := SKDecompose.decompose_exact_count ((run C).symm.trans U)
    (residual_det hs hC U hU) hδ hδ' (residual_error (V := run C) (U := U) eC)
  rw [← ll] at he
  obtain ⟨D, hD, ld, eD⟩ := postcorrect hG hδ hδ' h hC lc U l hl he
  rw [ll] at ld eD
  exact ⟨C ++ D, hD, ld, eD⟩

theorem upgrade (hG : Closed G) (hs : Special G) (hn : 1 ≤ n) (hn' : n ≤ 3)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (h : Budget G n (δ ^ 2) b) :
    Budget G n (2000 * δ ^ 3) (33 * b) :=
  small_registers hn hn' hδ (dimension_bound hG hs hδ hδ' h)

end FourierSchur.SKStep

end
end

-- Effective Library Output
section

/-! # Fixed outputs and polynomial running times for the library printer -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FourierSchur.EffectiveLibraryOutput
open Computability Turing Model.Generation EffectiveLibraryFrame
open Polynomial

abbrev Letters (_ : Unit) := Γ'
abbrev Cmd := TM2.Stmt Letters Unit Bool
abbrev Cfg := TM2.Cfg Letters Unit Bool

def literal : Tape → Cmd → Cmd
  | [], q => q
  | b::bs, q => literal bs (.push () (fun _ => b) q)

def program (s : Tape) (_ : Unit) : Cmd :=
  .pop () (fun _ x => x.isSome) (.branch id (.load (fun _ => false) (.goto (fun _ => ())))
    (literal s .halt))

def machine (s : Tape) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := Letters
  Γk₀Fin := inferInstanceAs (Fintype Γ')
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m := program s

def printer (s : Tape) : Machine where
  tm := machine s
  inputAlphabet := Equiv.refl Γ'
  outputAlphabet := Equiv.refl Γ'

def contents (s : Tape) : Stack Letters := fun _ => s

theorem update (s t : Tape) : Function.update (contents s) () t = contents t := by
  funext i
  cases i
  exact Function.update_self _ _ _

theorem literal_run (s : Tape) (q : Cmd) :
    TM2.stepAux (literal s q) false (contents []) = TM2.stepAux q false (contents s) := by
  induction s generalizing q with
  | nil => rfl
  | cons b s ih => rw [literal,ih,TM2.stepAux,update]; rfl

def start (x : Tape) : Cfg := ⟨some (),false,contents x⟩
def stop (s : Tape) : Cfg := ⟨none,false,contents s⟩

theorem constant_run (x s : Tape) : Runs (TM2.step (program s)) (x.length+1) (start x) (stop s) := by
  induction x with
  | nil =>
    apply Runs.step
    rw [start,TM2.step,program,TM2.stepAux,update]
    change some (TM2.stepAux (literal s .halt) false (contents [])) = _
    rw [literal_run]; rfl
  | cons a x ih =>
    have h : Runs (TM2.step (program s)) 1 (start (a::x)) (start x) := by
      apply Runs.step
      rw [start,TM2.step,program,TM2.stepAux,update]; rfl
    rw [List.length_cons,Nat.add_comm (x.length+1)]
    exact h.trans ih

theorem output (x s : Tape) : Prints (printer s) x s (x.length+1) := by
  have ht : (initList (machine s) x : Cfg) = start x := by
    have h : (initList (machine s) x : Cfg).stk = contents x := by
      funext i; cases i; rfl
    exact congrArg (fun t => (⟨some (),false,t⟩ : Cfg)) h
  have he : (haltList (machine s) s : Cfg) = stop s := by
    have h : (haltList (machine s) s : Cfg).stk = contents s := by
      funext i; cases i; rfl
    exact congrArg (fun t => (⟨none,false,t⟩ : Cfg)) h
  change Runs (TM2.step (program s)) (x.length+1)
    (initList (machine s) (x.map (id : Γ' → Γ'))) (haltList (machine s) (s.map (id : Γ' → Γ')))
  rw [List.map_id,List.map_id,ht,he]
  exact constant_run x s

theorem extend_time {x y : Tape} {M : Machine} {m n : ℕ}
    (h : Prints M x y m) (hm : m ≤ n) : Prints M x y n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans hm⟩⟩

def request (p : ℕ) : Tape := [Γ'.comma] ++ unsigned p

theorem request_length (p : ℕ) : (request p).length ≤ p + 2 := by
  have hh := (FlipTM.value_nat p).2
  simp [request,unsigned]
  omega

theorem poly_mono (P : Polynomial ℕ) {p q : ℕ} (h : p ≤ q) : P.eval p ≤ P.eval q := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => rw [eval_add,eval_add]; exact Nat.add_le_add hf hg
  | monomial n a =>
    rw [eval_monomial,eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

open Model Library EffectiveLibrary

variable {n k : ℕ} {G : Alphabet}

/-- A fixed word, with its own machine working at all precisions. -/
def Fixed (D : Circuit n) : Prop :=
  Generation.Uniform FlipTM.unitParams (fun _ => n) (fun _ => D)

/-- Unpack the Unit-domain interface, including its ordinary gate-count clock. -/
theorem fixed_iff (D : Circuit n) :
    Fixed D ↔ ∃ (M : Machine) (P : Polynomial ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ p, ∃ ts : List Tape, List.Forall₂ (Describes p) D ts ∧
        Prints M (request p) (unsigned n ++ ts.flatten) (P.eval (D.length+p)) := by
  constructor
  · rintro ⟨M,P,hf,h⟩
    exact ⟨M,P,hf,h ()⟩
  · rintro ⟨M,P,hf,h⟩
    exact ⟨M,P,hf,fun _ => h⟩

theorem fixed_empty (n : ℕ) : Fixed ([] : Circuit n) := by
  refine (fixed_iff _).mpr ⟨printer (unsigned n),X+3,fun _ => inferInstanceAs (Finite Γ'),?_⟩
  intro p
  refine ⟨[],.nil,?_⟩
  rw [List.flatten_nil,List.append_nil]
  refine extend_time (output _ _) ?_
  have h := request_length p
  simp
  omega

def heading (g : Gate n) : Tape :=
  [Γ'.bra] ++ unsigned g.active ++
    (List.finRange g.active).flatMap (fun i => unsigned (g.wires (.inl i)).val)

def entries (A : Numerators k) : Tape :=
  (bitOrder k).flatMap (fun i => (bitOrder k).flatMap (fun j =>
    signed (A i j).1 ++ signed (A i j).2)) ++ [Γ'.ket]

theorem record_eq (g : Gate n) (A : Numerators g.active) :
    Generation.record g A = heading g ++ entries A := by
  simp only [Generation.record,heading,entries,List.append_assoc]

/-- A canonical singleton printer separates into a constant header and a matrix body. -/
theorem gate_writer (hG : Efficient G) (g : Gate n) (hg : g.U ∈ G g.active) :
    ∃ (M : Machine) (P : Polynomial ℕ) (a : Tape), (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ p, ∃ A : Numerators g.active, Accurate g.U A p ∧
        Prints M (request p) (a ++ entries A) (P.eval (1+p)) := by
  obtain ⟨M,P,hf,h⟩ := (fixed_iff [canonical g.arity g.U]).mp (hG _ g.arity _ hg)
  refine ⟨M,P,unsigned g.active ++ heading (canonical g.arity g.U),hf,?_⟩
  intro p
  obtain ⟨ts,hs,ht⟩ := h p
  cases hs with
  | cons h₁ h₂ =>
    cases h₂
    obtain ⟨A,hA,rfl⟩ := h₁
    refine ⟨A,hA,?_⟩
    rw [List.flatten_cons,List.flatten_nil,List.append_nil,record_eq,← List.append_assoc] at ht
    exact ht

def clock (M N : Machine) (P Q : Polynomial ℕ) : Polynomial ℕ :=
  C (2 * pace M.tm + 1) * P + C (2 * pace N.tm + 1) * Q + 6 * X + 18

theorem time_bound {M N : Machine} {P Q : Polynomial ℕ} {a b y z : Tape} {p r : ℕ}
    (ha : Prints M (request p) (a ++ y) (P.eval r))
    (hb : Prints N (request p) (b ++ z) (Q.eval r)) (hr : p ≤ r) :
    2*(request p).length + P.eval r + Q.eval r + 2*y.length + 2*z.length + 6 ≤
      (clock M N P Q).eval r := by
  have h₁ := ha.length
  have h₂ := hb.length
  rw [List.length_append] at h₁ h₂
  simp only [clock,eval_add,eval_mul,eval_C,eval_X,eval_ofNat]
  nlinarith [request_length p]

/-- Print a new gate on arbitrary wires and a previously generated tail.
The caller copies the real precision request. Each of the two finite
machines is invoked once, with no advice depending on p. -/
theorem fixed_cons (hG : Efficient G) (g : Gate n) (hg : g.U ∈ G g.active)
    {D : Circuit n} (hD : Fixed D) : Fixed (g::D) := by
  obtain ⟨M,P,a,hM,h⟩ := gate_writer hG g hg
  obtain ⟨N,Q,hN,h'⟩ := (fixed_iff D).mp hD
  let pre := unsigned n ++ heading g
  refine (fixed_iff _).mpr ⟨EffectiveLibraryJoin.joined M N a.length (unsigned n).length pre,
    clock M N P Q, EffectiveLibraryJoin.joined_finite _ _ hM hN _ _ _,?_⟩
  intro p
  obtain ⟨A,hA,ha⟩ := h p
  obtain ⟨ts,hs,hb⟩ := h' p
  let r := (g::D).length + p
  have ha' := extend_time ha (poly_mono P (show 1+p ≤ r by simp [r]))
  have hb' := extend_time hb (poly_mono Q (show D.length+p ≤ r by simp [r]))
  have hw := EffectiveLibraryJoin.concat M N pre ha' hb'
  refine ⟨Generation.record g A :: ts, .cons ⟨A,hA,rfl⟩ hs, ?_⟩
  rw [List.flatten_cons,record_eq,List.append_assoc,← List.append_assoc]
  exact extend_time hw (time_bound ha' hb' (by unfold r; omega))

/-- Every fixed finite word over an efficient library has one
polynomial-time machine producing its entire physical list at all precisions. -/
theorem every_word (hG : Efficient G) (D : Circuit n) (hD : Allowed G D) : Fixed D := by
  induction D with
  | nil => exact fixed_empty n
  | cons g D ih =>
    exact fixed_cons hG g (hD _ List.mem_cons_self)
      (ih (fun v hv => hD _ (List.mem_cons_of_mem _ hv)))

theorem coded (hG : Efficient G) (D : Circuit n) (hD : Allowed G D) :
    run D ∈ Coded.coded n := by
  exact Coded.uniform_mem (every_word hG D hD) ()

/-- A genuine positive synthesis result with a machine per word. -/
theorem per_target (hG : Good G) (T : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℕ, ∀ (m : ℕ) (C : Circuit m), C.length ≤ T →
      ∃ D : Circuit (m+1), Allowed G D ∧ Fixed D ∧ D.length ≤ C.length * b ∧
        Model.Implements D (clean m 1) ((clean m 1).comp (run C).toLinearIsometry) ε := by
  obtain ⟨b,h⟩ := LibrarySynthesis.qualitative_target hG.2.2.1 T ε hε
  refine ⟨b,?_⟩
  intro m C hC
  obtain ⟨D,hD,hl,he⟩ := h m C hC
  exact ⟨D,hD,every_word hG.2.2.2 D hD,hl,he⟩

theorem per_request (hG : Efficient G) (hl : GateBound G) :
    ∃ c d : ℕ, ∀ (n r : ℕ) (C : Circuit n),
      ∃ D : Circuit (n+1), Fixed D ∧ Witness G c d r C D := by
  obtain ⟨c,d,h⟩ := hl
  refine ⟨c,d,?_⟩
  intro n r C
  obtain ⟨D,hD⟩ := h n r C
  exact ⟨D,every_word hG D hD.1,hD⟩

theorem can_synthesize_flip (h : Universal G) (hG : Efficient G) :
    SynthesisFailure.CanSynthesizeFlip G := by
  obtain ⟨_,h₁⟩ := LibrarySynthesis.qualitative_target h 1 (1/4) (by norm_num)
  obtain ⟨D,hD,_,he⟩ := h₁ 1 Flip.circuit Flip.circuit_length.le
  exact ⟨1,D,hD,every_word hG D hD,he⟩

theorem excludes_separation (hG : Efficient G) : ¬ StrictSU.Separation G := by
  rintro ⟨_,_,_,_,hd,_,_,hf⟩
  exact hf (can_synthesize_flip (SpecialLibrary.universal hd) hG)

theorem excludes_twist (hu : Universal G) {z : Circle}
    (hz : (z : ℂ) ∉ Obstruction.exceptional G) :
    ¬ Efficient (TwistedLibrary.changeBasis z G) := by
  intro hg
  obtain ⟨a,D,hD,hf,he⟩ := can_synthesize_flip (TwistedLibrary.universal_change z hu) hg
  exact hz (Obstruction.exceptional_of_nonzero hD (Coded.uniform_mem hf ())
    (Amplitude.necessary D (by norm_num : (1/4:ℝ) < 1) he))

end FourierSchur.EffectiveLibraryOutput

end
end

-- Phase Log Hecke
section

/-!
# Section 6.4 on arbitrary superpositions of tableau pairs

The line hypothesis is exactly the pointwise conclusion of 6.3. Every
column has a canonical real orientation via the positive normalization
of the weighted Hecke matrix units.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.PhaseLogHecke
open Tableaux HeckeTensor HeckeEncoding PhaseTaylorHecke Transport PhaseLogLine Set Matrix

abbrev Register (k d : ℕ) := Word k d × Word k d

variable {k d : ℕ} {T : Realization k d} {S : ℂ → Matrix (Register k d) (Register k d) ℂ}

def atParameter (T : Realization k d) (h : ℝ) : Matrix (Register k d) (Labels k d) ℂ :=
  W T (Real.exp (-Real.pi*h)) (principal (Real.exp (-Real.pi*h)) d)

theorem at_zero (T : Realization k d) : atParameter T 0 = W T 1 (principal 1 d) := by
  simp [atParameter]

def CarriesLines (T : Realization k d) (S : ℂ → Matrix (Register k d) (Register k d) ℂ) : Prop :=
  ∀ a ∈ Icc (-1:ℝ) 0, ∀ x : Labels k d, ∃ r : ℝ,
    S a *ᵥ (fun i => atParameter T 0 i x) = cis r • (fun i => atParameter T a i x)

theorem label_line (h : CarriesLines T S) (x : Labels k d) :
    Line S (fun i => atParameter T 0 i x) (fun a i => atParameter T a i x) := by
  refine ⟨rfl,W_continuous T x,fun a _ => W_real T (Real.exp_pos _) x,
    fun a _ => W_norm T (Real.exp_pos _) x,?_⟩
  intro a ha
  obtain ⟨r,hr⟩ := h a ha x
  exact ⟨cis r,Complex.norm_exp_ofReal_mul_I _,hr⟩

theorem isometry (T : Realization k d) (h : ℝ) :
    (atParameter T h)ᴴ * atParameter T h = 1 := principal_iso T (Real.exp_pos _)

/-- Error on an arbitrary coherent input, with no factor depending on the
    number of tableaux. -/
theorem all_columns {H : Matrix (Register k d) (Register k d) ℂ} {ε h : ℝ}
    (hc : CarriesLines T S) (he : ∀ v w, Line S v w →
      ∃ z : ℂ, H *ᵥ v = z • w h ∧ ‖z - 1‖ ≤ ε)
    (x : Labels k d → ℂ) :
    (∑ i, ‖(H *ᵥ (atParameter T 0 *ᵥ x) - atParameter T h *ᵥ x) i‖ ^ 2) ≤
      ε^2 * ∑ j, ‖x j‖^2 := by
  rw [Matrix.mulVec_mulVec]
  apply columns_error (isometry T h)
  intro j
  exact he _ _ (label_line hc j)

/-- The polynomial bound of F.4 can be written C K^r, with fixed C and r.
    The logarithm of the squared norm stays below a single exponential. -/
theorem growth {C L K : ℝ} (r : ℕ) (hc : 0 ≤ C) (hl : 1 ≤ L) (hk : 2 ≤ K)
    (hk' : K ≤ Real.exp (C*L)) :
    K ≤ Real.exp ((3*C + r*C)*L) ∧
      2*(C*K^r) ≤ Real.exp ((3*C + r*C)*L) := by
  have hl' : 0 ≤ L := by linarith
  have hp : C ≤ 3*C + r*C := by linarith [show 0 ≤ (r:ℝ)*C by positivity]
  refine ⟨hk'.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hp hl')),?_⟩
  rw [add_mul,mul_assoc (r:ℝ),Real.exp_add,Real.exp_nat_mul,← mul_assoc 2 C]
  have hq : 2*C ≤ Real.exp (3*C*L) := by nlinarith [Real.add_one_le_exp (3*C*L)]
  exact mul_le_mul hq (pow_le_pow_left₀ (by linarith) hk' _) (pow_nonneg (by linarith) _)
    (Real.exp_pos _).le

end FourierSchur.PhaseLogHecke

end
end

-- Hecke Base
section

/-! Agreement of the two paired encodings in Definition 5.1. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckeBase
open Tableaux HeckeTensor HeckeEncoding Matrix SlotBlocks

variable {k d : ℕ} {s : Shape k}

theorem single_entry (l : SchurLabel k d) (y : Word k d) :
    Canonical.transform (Pi.single y 1) l = star (Canonical.basis l y) := by
  have h : Coset.ip (Canonical.basis l) (Pi.single y 1) =
      Canonical.transform (Pi.single y 1) l :=
    SchurBasis.schur_entry (YoungForm.young k) Canonical.vectors (SchurAssembly.irreps _)
      (Canonical.complete k) l _
  rw [← h]
  simp [Coset.ip, Pi.single_apply]

theorem lift_at_one (T : Realization k d) (P Q : SYT s) (x y : Word k d) :
    T.L 1 (unit P Q) x y =
      ∑ G : SSYT s d, Canonical.basis ⟨s,G,P⟩ x * star (Canonical.basis ⟨s,G,Q⟩ y) := by
  have h := congrFun (Canonical.inversion (T.L 1 (unit P Q) *ᵥ Pi.single y 1)) x
  rw [Finset.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single s] at h
  · conv_rhs at h => rw [Matrix.mulVec_single_one]
    refine h.symm.trans ?_
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro G _
    rw [Finset.sum_eq_single P]
    · change (readBlock G (S k d (T.L 1 (unit P Q) *ᵥ Pi.single y 1)) P) *
        Canonical.basis ⟨s,G,P⟩ x = _
      rw [intertwine_one (T.generated 1 one_pos) _ (T.generator 1 one_pos),
        unit_self, Matrix.single_mulVec, Function.update_self, one_mul, mul_comm]
      exact congrArg _ (single_entry ⟨s,G,Q⟩ y)
    · intro R _ hR
      change (readBlock G (S k d (T.L 1 (unit P Q) *ᵥ Pi.single y 1)) R) *
        Canonical.basis ⟨s,G,R⟩ x = 0
      rw [intertwine_one (T.generated 1 one_pos) _ (T.generator 1 one_pos),
        unit_self, Matrix.single_mulVec, Function.update_of_ne hR, Pi.zero_apply,zero_mul]
    · simp
  · intro r _ hr
    apply Finset.sum_eq_zero
    rintro ⟨G,R⟩ _
    change (readBlock G (S k d (T.L 1 (unit P Q) *ᵥ Pi.single y 1)) R) *
      Canonical.basis ⟨r,G,R⟩ x = 0
    rw [intertwine_one (T.generated 1 one_pos) _ (T.generator 1 one_pos),
      unit_other P Q hr,Matrix.zero_mulVec,Pi.zero_apply,zero_mul]
  · simp

theorem W_at_one (T : Realization k d) (p : Labels k d) (x y : Word k d) :
    W T 1 (principal 1 d) (x,y) p =
      (∑ G : SSYT p.1.val d, Canonical.basis ⟨p.1.val,G,p.2.1⟩ x *
          star (Canonical.basis ⟨p.1.val,G,p.2.2⟩ y)) /
        (Real.sqrt (Fintype.card (SSYT p.1.val d)) : ℂ) := by
  simp [W, Hecke.vec, Hecke.weighted,half,D,Matrix.mul_diagonal, Hecke.weight,
    Z,principal,lift_at_one,div_eq_mul_inv]
  exact mul_comm _ _

end FourierSchur.HeckeBase

end
end

-- Exterior Pieri
section

/-! Exterior-power rule with multiplicities and both weight conventions. -/
set_option autoImplicit false
open scoped Classical
open FourierSchur.Tableaux FourierSchur.HighestWeight FourierSchur.LaurentCharacter
open FourierSchur.IntegralWeight FourierSchur.UnitaryOperations FourierSchur.IntegralHighest
open FourierSchur.ExteriorRepresentation (wedgeRep)
open FourierSchur.Branching (dualWeight dualWeight_dominant)
open FourierSchur.Pieri
noncomputable section
namespace FourierSchur.ExteriorPieri

variable {d : ℕ}

theorem multiplicity_one (l : Fin d → ℤ) (z : ℤ)
    (hz : z = 1 ∨ z = -1) (r : ℕ) (a b : Move l z r)
    (f : (rep (moved a) (admissible a)).Equiv (rep (moved b) (admissible b))) :
    a = b :=
  move_injective l z hz r (weight_unique f)

theorem integral_highest (l : Fin d → ℤ) (hl : Antitone l) :
    (rep l hl).IsIrreducible ∧
    (∃ v : Label l hl → ℂ, v ≠ 0 ∧ WeightSpace l v) ∧
    (∀ (a : Fin d → ℤ) (w : Label l hl → ℂ), WeightSpace a w → w ≠ 0 →
      ∀ j : Fin d, ∑ i ∈ Finset.Iic j, a i ≤ ∑ i ∈ Finset.Iic j, l i) :=
  ⟨rep_irreducible l hl, ⟨e (highest _ (height_bound l hl)), e_ne_zero _,
    highest_weight_space l hl⟩, fun _ _ => dominance⟩

/-- Lemma B.7, including the empty sum if r exceeds d. -/
theorem lemma_B_7 (l : Fin d → ℤ) (hl : Antitone l) (r : ℕ) (z : ℤ)
    (hz : z = 1 ∨ z = -1) :
    Nonempty ((productRep (rep l hl) (wedgeRep d r z)).Equiv (constituents l z r)) ∧
    (∀ a : Move l z r, (rep (moved a) (admissible a)).IsIrreducible) ∧
    (∀ a b : Move l z r,
      (rep (moved a) (admissible a)).Equiv (rep (moved b) (admissible b)) → a = b) ∧
    (∀ c : ℤ, Nonempty ((rep (fun i => c + l i) (shifted_dominant l hl c)).Equiv
      (twist c (rep l hl)))) ∧
    Nonempty ((rep (dualWeight l) (dualWeight_dominant l hl)).Equiv (rep l hl).dual) :=
  ⟨exterior_pieri l hl z hz r, fun _ => rep_irreducible _ _,
    multiplicity_one l z hz r, det_equiv l hl, dual_equiv l hl⟩

end FourierSchur.ExteriorPieri

end
end

-- Small Fourier Restriction
section

/-! Lemma A.7. Restriction along permutations fixing the largest letter.
This is an entrywise intertwining identity in the specified positive Young basis. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallFourier
open Tableaux Finset
open scoped Classical
variable {k : ℕ} {μ : Shape k} {s : Shape (k+1)}

theorem axial_grow (h : Covers μ s) (T : SYT μ) (i j : Fin k) :
    axial (grow h T) i.castSucc j.castSucc = axial T i j := by
  rw [axial, grow_inv, grow_inv]
  rfl

theorem grow_swap (h : Covers μ s) (U T : SYT μ) (i j : Fin k) :
    (grow h U).val = (grow h T).val.trans (Equiv.swap i.castSucc j.castSucc) ↔
    U.val = T.val.trans (Equiv.swap i j) := by
  constructor
  · intro e
    apply Equiv.ext
    intro b
    have he := DFunLike.congr_fun e (old h b)
    rw [Equiv.trans_apply, grow_old, grow_old, swap_cast] at he
    exact Fin.castSucc_injective _ he
  · intro e
    apply Equiv.ext
    intro c
    rw [Equiv.trans_apply]
    rcases cell_cases h c with ⟨b,rfl⟩|rfl
    · rw [grow_old, grow_old, swap_cast, e, Equiv.trans_apply]
    · rw [grow_extra, grow_extra, swap_last]

theorem generator_on (h : Covers μ s) (U T : SYT μ) (i j : Fin k) :
    generator s i.castSucc j.castSucc (grow h U) (grow h T) = generator μ i j U T := by
  simp only [generator, Matrix.of_apply, (grow_injective h).eq_iff, axial_grow, grow_swap]

theorem generator_off (h : Covers μ s) (U : SYT s) (T : SYT μ) (i j : Fin k)
    (hu : ∀ P, U ≠ grow h P) :
    generator s i.castSucc j.castSucc U (grow h T) = 0 := by
  have he : U.val ≠ (grow h T).val.trans (Equiv.swap i.castSucc j.castSucc) := by
    intro e
    have hmono : CanSwap T i j := by
      intro a b hab
      have ht := U.property ((old_lt h).mpr hab)
      rw [e, Equiv.trans_apply, Equiv.trans_apply, grow_old, grow_old,
        swap_cast, swap_cast] at ht
      exact ht
    let P : SYT μ := ⟨_,hmono⟩
    exact hu P (Subtype.ext (e.trans ((grow_swap h P T i j).mpr rfl).symm))
  rw [generator, Matrix.of_apply, if_neg (hu T), if_neg he, add_zero]

theorem sum_along {A B M : Type} [Fintype A] [Fintype B] [AddCommMonoid M]
    {f : A → B} (hf : Function.Injective f) (v : B → M) (hv : ∀ b, (∀ a, b ≠ f a) → v b = 0) :
    ∑ b, v b = ∑ a, v (f a) := by
  rw [← sum_image (f := v) (s := univ) hf.injOn]
  refine (sum_subset (subset_univ _) ?_).symm
  intro b _ hb
  exact hv b (fun a e => hb (Finset.mem_image.mpr ⟨a,mem_univ _,e.symm⟩))

theorem adjacent_column (h : Covers μ s) (R : YoungSystem (k+1))
    (r : Perm (k+1)) (i j : Fin k) (hij : i.val + 1 = j.val) (P : SYT s) (Q : SYT μ) :
    R.rho s (r * lift (Equiv.swap i j)) P (grow h Q) =
      ∑ T : SYT μ, R.rho s r P (grow h T) * generator μ i j T Q := by
  rw [lift_swap, map_mul, R.adjacent _ _ _ hij, Matrix.mul_apply,
    sum_along (grow_injective h)]
  · simp only [generator_on]
  · intro U hU
    rw [generator_off h U Q i j hU, mul_zero]

theorem column (h : Covers μ s) (R : YoungSystem k) (R' : YoungSystem (k+1))
    (r : Perm (k+1)) (g : Perm k) (P : SYT s) (Q : SYT μ) :
    R'.rho s (r * lift g) P (grow h Q) =
      ∑ T : SYT μ, R'.rho s r P (grow h T) * R.rho μ g T Q := by
  revert r
  refine Orthogonality.TypeA.adjacent_induction
    (fun g => ∀ r, R'.rho s (r * lift g) P (grow h Q) =
      ∑ T : SYT μ, R'.rho s r P (grow h T) * R.rho μ g T Q) ?_ ?_ g
  · intro r
    simp [lift_one, Matrix.one_apply]
  · intro i j hij a ih r
    rw [lift_mul, ← mul_assoc, ih, map_mul (R.rho μ), R.adjacent _ _ _ hij]
    simp only [adjacent_column h R' _ i j hij, Matrix.mul_apply, sum_mul, mul_sum, mul_assoc]
    exact sum_comm

end FourierSchur.SmallFourier

end
end

-- Grid Grover Angle
section

/-!
# Recovering a Grover angle from a success projection

Unit eigenvectors in the two sectors handle zero success and zero failure
without a division by zero. The resulting estimate includes the entire flag.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridGroverAngle
open Model Errors GridAmplification Real
open scoped InnerProductSpace

variable {k p : ℕ}

theorem normalize_eigen (S : UnitaryOn k) (lam : ℂ) (v : Space k) (hv : S v = lam • v)
    (h : ∃ b : Space k, ‖b‖ = 1 ∧ S b = lam • b) :
    ∃ x : Space k, ‖x‖ = 1 ∧ S x = lam • x ∧ (‖v‖:ℂ) • x = v := by
  by_cases h0 : v = 0
  · obtain ⟨b,hb,hb'⟩ := h
    exact ⟨b,hb,hb',by simp [h0]⟩
  have hn := norm_ne_zero_iff.mpr h0
  have hc : (‖v‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  refine ⟨(‖v‖:ℂ)⁻¹ • v,?_,?_,?_⟩
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hn]
  · rw [map_smul,hv,smul_comm]
  · rw [smul_smul,mul_inv_cancel₀ hc,one_smul]

theorem opposite_orthogonal (S : UnitaryOn k) {x y : Space k} (hx : S x = -x) (hy : S y = y) :
    ⟪x,y⟫_ℂ = 0 := by
  have h := S.inner_map_map x y
  rw [hx,hy,inner_neg_left] at h
  exact neg_eq_self.mp h

theorem extract_angle (u w : Space k) (huw : ⟪u,w⟫_ℂ = 0) (h : ‖u+w‖ = 1) :
    ∃ a ∈ Set.Icc (0:ℝ) (π/2), sin a = ‖u‖ ∧ cos a = ‖w‖ := by
  have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u w huw
  rw [h] at hh
  have hu : ‖u‖ ≤ 1 := by nlinarith [sq_nonneg ‖w‖]
  refine ⟨arcsin ‖u‖,⟨arcsin_nonneg.mpr (norm_nonneg _), (arcsin_mem_Icc _).2⟩,
    sin_arcsin (by linarith [norm_nonneg u]) hu,?_⟩
  rw [cos_arcsin, show 1-‖u‖^2 = ‖w‖^2 by linarith, Real.sqrt_sq (norm_nonneg _)]

theorem from_projection (hp : 1 ≤ p) (S : UnitaryOn k)
    (hgood : ∃ b : Space k, ‖b‖ = 1 ∧ S b = -b)
    (hbad : ∃ b : Space k, ‖b‖ = 1 ∧ S b = b)
    (ψ v : Space k) (hψ : ‖ψ‖ = 1) (hv : S v = -v)
    (hw : S (ψ - (sin (angle p):ℂ) • v) = ψ - (sin (angle p):ℂ) • v) :
    ∃ (x y : Space k) (a : ℝ), a ∈ Set.Icc (0:ℝ) (π/2) ∧
      sin a = sin (angle p) * ‖v‖ ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x,y⟫_ℂ = 0 ∧
      S x = -x ∧ S y = y ∧ (‖v‖:ℂ) • x = v ∧ ψ = superposition x y a := by
  let u := (sin (angle p):ℂ) • v
  let w := ψ - u
  have hu : S u = -u := by unfold u; rw [map_smul,hv,smul_neg]
  have hsum : u + w = ψ := add_sub_cancel _ _
  obtain ⟨a,ha,hs,hc⟩ := extract_angle u w (opposite_orthogonal S hu hw)
    (by rw [hsum,hψ])
  obtain ⟨x,hx,hx',hx''⟩ := normalize_eigen S (-1) v (by simpa using hv) (by simpa using hgood)
  obtain ⟨y,hy,hy',hy''⟩ := normalize_eigen S 1 w (by rw [one_smul]; exact hw) (by simpa using hbad)
  rw [neg_one_smul] at hx'
  rw [one_smul] at hy'
  have hu' : ‖u‖ = sin (angle p) * ‖v‖ := by
    unfold u
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (sin_bounds hp).1]
  refine ⟨x,y,a,ha,hs.trans hu',hx,hy,opposite_orthogonal S hx' hy',hx',hy',hx'',?_⟩
  rw [superposition,hs,hc,hy'',hu',Complex.ofReal_mul,mul_smul,hx'']
  exact hsum.symm

end FourierSchur.GridGroverAngle

end
end

-- Linear Occupation
section

/-! # E.1. A bounded-base expression for the occupation wave -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Real ComplexConjugate
namespace FourierSchur.LinearOccupation
open FourierSchur.Shears FourierSchur.GridMoments FourierSchur.GridCenters
open FourierSchur.GridWindow FourierSchur.GridGaussian

def radius (u : ℕ) : ℝ := √((u:ℝ)+1)
def unit : ℂ := Real.exp (1/2)
def coeff (u : ℕ) : ℂ := unit * occupation u (radius u)
def radial (q : ℂ) : ℂ := Real.exp (-‖q‖^2/2)
def base (q : ℂ) : ℂ := q * unit * radial q

theorem radius_sq (u : ℕ) : radius u ^ 2 = (u:ℝ)+1 := Real.sq_sqrt (by positivity)

theorem radius_ge (u : ℕ) : 1 ≤ radius u := by
  simpa only [radius,Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ u + 1 by simp)

theorem unit_bound : ‖unit‖ ≤ 2 := by
  rw [unit, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h : Real.exp (1/2)^2 ≤ 4 := by
    rw [sq,← Real.exp_add,show (1:ℝ)/2+1/2=1 by norm_num]
    linarith [Real.exp_one_lt_d9]
  nlinarith

theorem coeff_bound (u : ℕ) : ‖coeff u‖ ≤ 2 := by
  rw [coeff,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (occupation_modulus _ _)).trans unit_bound

theorem radial_bound (q : ℂ) : ‖radial q‖ ≤ 1 := by
  rw [radial,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

theorem base_bound (q : ℂ) : ‖base q‖ ≤ 1 := by
  have h : ‖base q‖^2 ≤ 1 := by
    rw [base,unit,radial,norm_mul,norm_mul,mul_assoc,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _),
      ← Real.exp_add,mul_pow,sq (Real.exp _),← Real.exp_add,
      show (1:ℝ)/2 + -‖q‖^2/2 + (1/2 + -‖q‖^2/2) = -(‖q‖^2-1) by ring,Real.exp_neg,
      ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),one_mul]
    linarith [Real.add_one_le_exp (‖q‖^2-1)]
  nlinarith

theorem wave_factor (u : ℕ) (q : ℂ) :
    occupation u ((radius u:ℂ) * q) = coeff u * radial q * base q ^ u := by
  have hr : 0 ≤ radius u := zero_le_one.trans (radius_ge _)
  have he : Real.exp (-((radius u * ‖q‖)^2)/2) =
      Real.exp (1/2) * Real.exp (-(radius u)^2/2) * Real.exp (-‖q‖^2/2) *
        (Real.exp (1/2) * Real.exp (-‖q‖^2/2))^u := by
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    rw [mul_pow,radius_sq]
    ring
  rw [coeff,base,occupation,occupation,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hr,he,radial,unit]
  push_cast
  ring

def euler (N : ℕ) (x : ℝ) := 1 - x / N

theorem exponential_step (x : ℝ) (hx : 0 ≤ x) :
    |1 - x - Real.exp (-x)| ≤ x^2 := by
  have hl : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [abs_of_nonpos (sub_nonpos.mpr hl),Real.exp_neg]
  have ht := one_div_le_one_div_of_le (show 0 < x+1 by linarith) (Real.add_one_le_exp x)
  rw [one_div,one_div] at ht
  have hu : (x+1)⁻¹ ≤ x^2 - x + 1 := by
    rw [← one_div,div_le_iff₀ (by positivity)]
    linarith [show 0 ≤ x^3 by positivity]
  linarith

theorem pow_perturbation (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (N : ℕ) :
    |x^N-y^N| ≤ N*|x-y| := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ,pow_succ,show x^N*x-y^N*y = (x^N-y^N)*x + y^N*(x-y) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_pow,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hx).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hy))

theorem euler_bound {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 ≤ x) (hxN : x ≤ N) :
    |euler N x| ≤ 1 := by
  have hp : (0:ℝ) < N := by positivity
  have hh := (div_le_one hp).mpr hxN
  unfold euler
  exact abs_le.mpr ⟨by linarith,by linarith [show 0 ≤ x/(N:ℝ) by positivity]⟩

theorem euler_exp {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 ≤ x) (hxN : x ≤ N) :
    |(euler N x)^N - Real.exp (-x)| ≤ x^2 / N := by
  have hp : (0:ℝ) < N := by positivity
  have he : (Real.exp (-(x/N)))^N = Real.exp (-x) := by
    rw [← Real.exp_nat_mul,mul_neg,mul_div_cancel₀ _ hp.ne']
  rw [← he]
  have hu : |Real.exp (-(x/N))| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  refine (pow_perturbation _ _ (euler_bound hN hx hxN) hu _).trans ?_
  refine (mul_le_mul_of_nonneg_left (exponential_step (x/N) (by positivity)) hp.le).trans_eq ?_
  field_simp

end FourierSchur.LinearOccupation

end
end
