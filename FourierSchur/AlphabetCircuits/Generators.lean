import FourierSchur.CircuitPrimitives.SmallUniformBoost
import FourierSchur.Interactions.NextBandFinish
import FourierSchur.Interactions.SharePulse
import FourierSchur.RowOperations.RowHalvingScaleLayer
import FourierSchur.RowOperations.RowHalvingPaidAssembly
import FourierSchur.Discretization.GridCutoffKernel
import FourierSchur.Recursion.RecursionNodeTreeCost
import FourierSchur.PulseGeneration.Flag
import FourierSchur.HarmonicAnalysis.GroupPulseProduct
import FourierSchur.HarmonicAnalysis.HaarFinalTraceGroup

-- Original Alphabet Generators
section

/-! # The two actual generators used for the parity average

The sign appears on both ends of the first matrix. The minus sign in
the contragredient representation converts the phase i to -i. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open TransportNorm TransportBracket Collective Finset HaarPair PaddedPhysical
open scoped Matrix
variable {s k l j L : ℕ} {C : ℝ}

def phaseLetter (h : j ≤ s) (u : Fin 2) (i : Fin s) : ℂ :=
  if u = 0 then 1 else sign (inside h) (zeroLetter i)

theorem phase_norm (h : j ≤ s) (u : Fin 2) (i : Fin s) : ‖phaseLetter h u i‖ = 1 := by
  unfold phaseLetter sign
  split_ifs <;> simp

def selection (k l : ℕ) (h : j ≤ s) (u : Fin 2) : HaarTrace.Op (PairSpace k l s) :=
  if u = 0 then blockHamiltonian k l s true else conjugated k l h

theorem sandwich_self {R : Type*} [Ring R] [StarRing R] (H U : R)
    (hH : star H = H) (hU : star U = U) : star (U*H*U) = U*H*U := by
  rw [star_mul,star_mul,hH,hU,mul_assoc]

theorem selection_self (k l : ℕ) (h : j ≤ s) (u : Fin 2) :
    star (selection k l h u) = selection k l h u := by
  unfold selection
  split
  · exact block_self k l s true
  · exact sandwich_self (blockHamiltonian k l s true) (parity k l s (inside h))
      (block_self k l s true) (parity_star k l s (inside h))

theorem parity_term (h : j ≤ s) (i b : Fin s) (v : PairSpace k l s) :
    let U := parity k l s (inside h)
    let A := blockEntry k l s false b i
    let B := blockEntry k l s true b i
    U (A (B (U v))) =
      (sign (inside h) (zeroLetter b) * sign (inside h) (zeroLetter i)) • A (B v) := by
  intro U A B
  have hr : B (U v) = U (B v) := parity_right _ _ _ _
  have hl : A (U (B v)) =
      (sign (inside h) (zeroLetter b) * sign (inside h) (zeroLetter i)) • U (A (B v)) :=
    parity_left _ _ _ _
  rw [hr,hl,map_smul,show U (U (A (B v))) = A (B v) from parity_squared _ _]

theorem selection_apply (h : j ≤ s) (u : Fin 2) (v : PairSpace k l s) :
    selection k l h u v =
      ∑ i, ∑ b, (phaseLetter h u b * phaseLetter h u i) •
        blockEntry k l s false b i (blockEntry k l s true b i v) := by
  by_cases hu : u = 0
  · simp only [selection,phaseLetter,hu,if_true,blockHamiltonian,contractSum,
      _root_.sum_apply,mul_apply_eq_comp,one_mul,one_smul]
  · simp only [selection,phaseLetter,hu,if_false,conjugated,blockHamiltonian,if_true,contractSum,
      _root_.sum_apply,mul_apply_eq_comp,map_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => parity_term h i b v

def skew (s : ℕ) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : HaarTrace.Op H) : HaarTrace.Op H := (-Complex.I * (s:ℂ)⁻¹) • A

theorem skew_star {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (s : ℕ) (A : HaarTrace.Op H) (h : star A = A) : star (skew s A) = -skew s A := by
  rw [skew,star_smul,h,← neg_smul]
  congr 1
  simp

def generators (k l : ℕ) (h : j ≤ s) (u : Fin 2) : Op (PairSpace k l s) :=
  (skew s (selection k l h u)).toLinearMap

theorem generator_ham (k l : ℕ) (h : j ≤ s) (u : Fin 2) :
    generators k l h u =
      ham (matrices k l s) (s:ℂ)⁻¹ (fun b => if b then 0 else 1) (fun b => if b then 1 else 0)
        (fun i => Complex.I * phaseLetter h u i) (phaseLetter h u) := by
  apply LinearMap.ext
  intro v
  change (-Complex.I * (s:ℂ)⁻¹) • selection k l h u v = _
  rw [selection_apply]
  simp only [ham,coupled,mask,Fintype.sum_bool,matrices,orientation,if_true,Bool.false_eq_true,
    if_false,one_smul,zero_smul,add_zero,zero_add,LinearMap.smul_apply,LinearMap.sum_apply,
    Module.End.mul_apply,LinearMap.neg_apply,ContinuousLinearMap.coe_coe,map_neg,smul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro b _
  rw [smul_neg,smul_neg,← neg_smul,smul_smul,smul_smul]
  congr 1
  ring

theorem generator_valid (k l : ℕ) (h : j ≤ s) (u : Fin 2) :
    Generator (matrices k l s) (s:ℂ)⁻¹ (generators k l h u) := by
  rw [generator_ham]
  apply Generator.pair
  · intro i; cases i <;> simp
  · intro i; cases i <;> simp
  · intro i; cases i <;> simp
  · intro i; rw [norm_mul,Complex.norm_I,phase_norm,one_mul]
  · intro i; exact (phase_norm h u i).le

theorem contraction_uniform (k l : ℕ) (h : j ≤ s) (hL : 4 ≤ L) (hs : 0 < s)
    (hs' : (s:ℝ) ≤ Real.exp (C*L)) :
    DuhamelComparison.Uniform (generators k l h) L (Real.exp ((5*C+1)*L)) ((L:ℝ)^9) :=
  bracket_uniform hL hs hs' _ (generator_valid k l h)

end FourierSchur.OriginalAlphabet

end
end

-- Group Pulse Word
section

/-! # Algorithm 7.1. Replacing each chronological pulse by the grouped product

The word and its real time can vary across the retained labels and
reference coordinates. In the comparison both sides take exactly the
same signed prefix, including an empty prefix.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 3500
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarDynamics HaarFinalParam PaddedPhysical
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {k l g r K d L c h n : ℕ} {a A C : ℝ}
open FourierSchur.Pulse

def firstChoice : PulseChoice := (false,false,false,false)

def groupWord (k l n L c : ℕ) (p : PulseChoice → HaarPulse.Pulse g r)
    (w : Word PulseChoice) (u : ℝ) : Module.End ℂ (Space k l g r n) :=
  (groupRun k l n L c (labels p firstChoice (reverseWord w))
    (times firstChoice (reverseWord w) u) w.length).toLinearEquiv.toLinearMap

theorem groupWord_norm (L c : ℕ) (p : PulseChoice → HaarPulse.Pulse g r)
    (w : Word PulseChoice) (u : ℝ) (x : Space k l g r n) :
    ‖groupWord k l n L c p w u x‖ = ‖x‖ :=
  (groupRun k l n L c (labels p firstChoice (reverseWord w))
    (times firstChoice (reverseWord w) u) w.length).norm_map x

theorem word_control {E V I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (P : E →ₗ[ℂ] V)
    (R S : I → Module.End ℂ V) (ψ : I → E) (hn : HasSum (fun i => ‖ψ i‖^2) 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hu : ∀ i z, ‖z‖ = 1 → ‖R i (P z) - S i (P z)‖ ≤ ε) :
    let e := fun i => R i (P (ψ i)) - S i (P (ψ i))
    (Summable fun i => ‖e i‖^2) ∧ Real.sqrt (∑' i, ‖e i‖^2) ≤ ε := by
  intro e
  exact sum_control (fun i => ‖e i‖) (fun i => ‖ψ i‖) hn hε
    (fun i => ⟨norm_nonneg _,norm_bound_on_unit (E:=E) (V:=V) (C:=ε)
      ((R i-S i).comp P) (hu i) (ψ i)⟩)

variable [NeZero g] [NeZero r]

theorem groupWord_unit
    (hg : g = Moments.groupCount K (bits L c d)) (hr : r = Moments.groupSize K (bits L c d))
    (dual : Bool) (D : Haar.Design (g*r))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hA : Real.exp (A+4*(a+1)) ≤ L)
    (ψ : States k l g r) (hn : ‖ψ‖ = 1) (w : Word PulseChoice) (u : ℝ)
    (hw : w.length ≤ L^c) (hu : |u| * charge id w ≤ duration L c) :
    let op := chosen r (chosen_count hg) dual
    let x := prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ
    ‖groupWord k l D.n L c op w u x -
      Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n op) w u x‖ ≤
        (w.length:ℝ) * (2*Real.exp (-(A*L))) := by
  intro op
  dsimp only
  rw [evolve_prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ op firstChoice w u]
  let p (i : ℕ) := (backwards firstChoice (reverseWord w) i).1
  have ht (i : ℕ) (_ : i < w.length) : |times firstChoice (reverseWord w) u i| ≤ duration L c := by
    apply (times_bound firstChoice (reverseWord w) u i).trans
    rwa [charge_reverse]
  exact groupRun_unit (k:=k) (l:=l) (g:=g) (r:=r) (A:=A) (c:=c) (h:=w.length)
    hg hr dual D ψ p (times firstChoice (reverseWord w) u) hL ha hl hs hC hD hw hk hk' hn ht hA

theorem groupWord_reference {I : Type*}
    (hg : g = Moments.groupCount K (bits L c d)) (hr : r = Moments.groupSize K (bits L c d))
    (dual : Bool) (D : Haar.Design (g*r))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hA : Real.exp (A+4*(a+1)) ≤ L)
    (ψ : I → States k l g r) (hn : HasSum (fun i => ‖ψ i‖^2) 1)
    (w : I → Word PulseChoice) (u : I → ℝ) (m : ℕ) (hm : m ≤ L^c)
    (hw : ∀ i, (w i).length ≤ m) (hu : ∀ i, |u i| * charge id (w i) ≤ duration L c) :
    let op := chosen r (chosen_count hg) dual
    let x := fun i => prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D (ψ i)
    let e := fun i => groupWord k l D.n L c op (w i) (u i) (x i) -
      Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n op) (w i) (u i) (x i)
    (Summable fun i => ‖e i‖^2) ∧ Real.sqrt (∑' i, ‖e i‖^2) ≤
      (m:ℝ) * (2*Real.exp (-(A*L))) := by
  intro op
  refine word_control (I:=I) (E:=States k l g r) (V:=Space k l g r D.n)
    (preparation k l g r dual D)
    (fun i => groupWord k l D.n L c op (w i) (u i))
    (fun i => Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n op) (w i) (u i))
    ψ hn ((m:ℝ) * (2*Real.exp (-(A*L)))) (by positivity) ?_
  intro i z hz
  have ht := groupWord_unit (k:=k) (l:=l) (g:=g) (r:=r) (A:=A) (c:=c)
    hg hr dual D hL ha hl hs hC hD hk hk' hA z hz (w i) (u i) ((hw i).trans hm) (hu i)
  exact ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hw i)) (by positivity))

theorem groupPrefix_reference {I : Type*} {B : ℝ}
    (hg : g = Moments.groupCount K (bits L countPower d)) (hr : r = Moments.groupSize K (bits L countPower d))
    (dual : Bool) (D : Haar.Design (g*r))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hA : Real.exp (A+4*(a+1)) ≤ L)
    (ψ : I → States k l g r) (hn : HasSum (fun i => ‖ψ i‖^2) 1)
    (y u : I → ℝ) (hu : ∀ i, |u i| ≤ ((L:ℝ)^(smallPower B (a+1)))⁻¹) (m : ℕ) :
    let op := chosen r (chosen_count hg) dual
    let x := fun i => prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D (ψ i)
    let w := fun i => (schedule L dual (y i)).take m
    let e := fun i => groupWord k l D.n L countPower op (w i) (u i) (x i) -
      Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n op) (w i) (u i) (x i)
    (Summable fun i => ‖e i‖^2) ∧ Real.sqrt (∑' i, ‖e i‖^2) ≤
      ((min m (L^countPower):ℕ):ℝ) * (2*Real.exp (-(A*L))) := by
  let w := fun i => (schedule L dual (y i)).take m
  have hw (i : I) : (w i).length ≤ min m (L^countPower) := by
    apply le_min
    · rw [show w i = (schedule L dual (y i)).take m from rfl,List.length_take]
      exact Nat.min_le_left _ _
    · exact (prefix_budget (A:=B) (a:=a+1) hL (hu i) dual (y i) m).1
  exact groupWord_reference (k:=k) (l:=l) (g:=g) (r:=r) (A:=A) (c:=countPower)
    hg hr dual D hL ha hl hs hC hD hk hk' hA ψ hn w u (min m (L^countPower))
    (Nat.min_le_right _ _) hw (fun i => (prefix_budget (A:=B) (a:=a+1) hL (hu i) dual (y i) m).2)

end FourierSchur.HaarTail

end
end

-- Row Halving Paid Devices
section

/-! Instantiate the entire shared phase program on the same L² clock
for every valid call of a permutation or extension batch. Both total
work and sum of squares are M times the same polynomial in L. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open InteractionLayerPrice (Paid peak)
open InteractionLayerLength (UnitInput)
open InteractionLayerLedger (ColumnRoute)
open InteractionLayerShare (gateCost)
open QueryPhysical (Library)
open QuerySegmentsBank (Bank)
open QueryPulseThreshold (threshold callBits callExponent)
open PhaseLogCalls (Inside)
open PhaseLogResult (program)
open InitCapacity (factor)
variable {L M r J b m W t : ℕ} {A : ℝ} {lib : Library} {a : Call}

abbrev polynomial (L t : ℕ) := L^(2*rank 1 10 t)

def Slots (lib : Library) (L t : ℕ) (a : Call) :=
  let M := a.change.cap
  let d := a.change.alphabet
  let w := a.change.limit
  let N := L^2
  let B : ℝ := 1+4
  ∃ G R g : ℕ, ∃ δ : ℝ,
    Bank lib (callBits N (B+6) 1 10) M d a.D G R δ ∧
    δ ≤ Real.exp (-callExponent (B+6) 1 10 * N) ∧ G ≤ N^t ∧
    gateCost M g ≤ M*N^t ∧
    ∀ hd : 1 ≤ d, ColumnRoute M d w a.D N 10 g B hd (UnitInput M d w)

theorem devices : ∃ B : ℝ, 0 < B ∧
    ∀ {L : ℕ}, threshold (1+4+6) 1 10 ≤ L^2 → B ≤ ((L^2:ℕ):ℝ) →
    ∃ n p : ℕ, Odd p ∧ (program n p (-1)).length ≤ (L^2)^3 ∧
      Inside (-1) (program n p (-1)) ∧
    ∀ {M r t : ℕ} {a : Call} {lib : Library} {δ : ℝ},
    Valid M r (L^2) a → 2 ≤ a.change.alphabet → 2 ≤ t →
    Slots lib L t a → Real.exp (-((L^2:ℕ):ℝ)) ≤ δ →
    RecursionNode.Devices lib (polynomial L t) δ a := by
  obtain ⟨B,hB,h⟩ := shared_finish (a:=1) (by norm_num)
  refine ⟨B,hB,?_⟩
  intro L hl hb
  obtain ⟨n,p,ho,hn,hi,hs⟩ := h _ _ hl hb
  refine ⟨n,p,ho,hn,hi,?_⟩
  intro M r t a lib δ hv hd ht slots herr
  obtain ⟨G,R,g,ε,hbank,hε,hG,hg,hr⟩ := slots
  obtain ⟨hcap,hm,hM,_,hmd,_,hw,hp,hj,hD,hz₁,hz₂,hz₃⟩ := hv
  let _ : Nonempty (Fin a.change.alphabet) := Fin.pos_iff_nonempty.mp hp
  subst M
  have h := InteractionLayerLedger.shared hd (by norm_num : (0:ℝ) ≤ 1)
    hl hM hmd hw hD hbank hε ht hG hg (hr hp) ⟨hz₁,hz₂,hz₃⟩ hi
  have hf := hs hd hm hM ((Nat.cast_le.mpr hj).trans hD) a.z ⟨hz₁,hz₂⟩ h
  intro hd'
  have h1 : 0 < L^2 := (by have := (QueryPulseThreshold.base hl).1; omega)
  have hP : G ≤ polynomial L t := by
    rw [polynomial,pow_mul]
    exact hG.trans (Nat.pow_le_pow_right h1 (by unfold rank; omega))
  rw [polynomial,pow_mul] at hP ⊢
  refine InteractionLayerPrice.Paid.mono hf le_rfl le_rfl ?_ ?_
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hP) (by positivity)
  · simpa using herr

/-- A common tolerance and the same polynomial for every site of a
batch, including both rectangles at the end of each permutation. -/
theorem batch : ∃ B : ℝ, 0 < B ∧
    ∀ {L t : ℕ}, 100 ≤ L → threshold (1+4+6) 1 10 ≤ L^2 →
    B ≤ ((L^2:ℕ):ℝ) → 2 ≤ t →
    ∀ {m W J b : ℕ} {A : ℝ}, 1 ≤ W → W ≤ m → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    16*(factor A 2 + 1) ≤ (L:ℝ) →
    ∀ q ∈ RecursionNode.program L m W, RecursionNode.timed L m A J b q →
    ∀ a ∈ RecursionNode.batch L m J q, ∀ {lib : Library}, Slots lib L t a →
    RecursionNode.Devices lib (polynomial L t) (tolerance A L) a := by
  obtain ⟨B,hB,h⟩ := devices
  refine ⟨B,hB,?_⟩
  intro L t hL hl hb ht m W J b A hw hw' hm he hk q hq hs a ha lib slots
  obtain ⟨_,_,_,_,_,hf⟩ := h hl hb
  have hv := batch_clock hL hw hw' hm he hk hq hs a ha
  have hd := RecursionNode.batch_alphabet hL
    ((RecursionNode.schedule (by omega : 4 ≤ L) hw hw' hm).1 _ hq) a ha
  refine hf hv hd ht slots ?_
  unfold tolerance
  rw [Real.exp_le_exp,neg_le_neg_iff,Nat.cast_pow,pow_two]
  unfold factor at hk
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) L]) (by positivity)

end FourierSchur.RowHalvingPaid

end
end

-- Recursion Node Global Precision
section

/-! Uniform rates when the precision exponent changes down the tree.
Use the original geometric scale L for the cuts. Only the terminal
and boundary synthesis uses the larger scale A*L, at most L squared. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open GateBounds (narrow)
open Model NandCompiler RectShift
open RowRecursionBoundary (packed decoded price)
open AppendPort (Change)
open RectEncoder (Label input output)
variable {L A B : ℝ}

theorem precision_grow (ha : 1 ≤ A) (hl : 1 ≤ L) : L ≤ A*L :=
  le_mul_of_one_le_left (by linarith) ha

theorem precision_cost (ha : 1 ≤ A) (hh : A ≤ L) (C : ℝ) (N c : ℕ) :
    C*N*(A*L)^c ≤ |C| *N*L^(2*c) := by
  have ht : 0 ≤ A := by linarith
  have hl : 0 ≤ L := by linarith
  rw [pow_mul,sq]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hh hl) _)
    (by positivity) (by positivity)

theorem uniform_rect (B : ℝ) (hb : 0 ≤ B) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {A : ℝ}, 1 ≤ A →
    ∀ {N d v : ℕ} {L g : ℝ}, N = d*v → ∀ hd : 1 ≤ d, 1 ≤ v →
    1 ≤ L → A ≤ L → (N:ℝ) ≤ Real.exp (B*L) →
    (narrow Main.data N v).has g (Real.exp (-(A*L))/80) →
      Move (fun q : Label N d v => ket (input q)) (output hd)
        (3*g+C*N*L^c) (Real.exp (-(A*L))) := by
  obtain ⟨C,c,h⟩ := RectEncoder.exponential 1 B (by norm_num)
  refine ⟨|C|,2*c,?_⟩
  intro A ha N d v L g he hd hv hl hh hm hf
  have hp := precision_grow ha hl
  have hr := h (L:=A*L) (g:=g) he hd hv (hl.trans hp)
    (hm.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp hb)))
  rw [one_mul] at hr
  exact RectEncoder.weaken (hr hf) (add_le_add le_rfl (precision_cost ha hh C N c)) le_rfl

theorem uniform_projected (B : ℝ) (hb : 0 ≤ B) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {A : ℝ}, 1 ≤ A →
    ∀ {M d v w : ℕ} {L g t G δ : ℝ}, ∀ hd : 1 ≤ d, 1 ≤ v → v ≤ w →
    1 ≤ L → A ≤ L → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) → 0 ≤ δ →
    Change M d v hd t G δ →
    (narrow Main.data (d*v) w).has g (Real.exp (-(A*L))/80) →
    ∀ {r h W : ℕ},
      Move (packed (M:=M) (r:=r) (h:=h) (w:=W) hd t v) (decoded t v)
        (G + (price M (d*v) d + (3*g+C*(d*v:ℕ)*L^c)))
        (δ + Real.exp (-(A*L))) := by
  obtain ⟨C,c,proj⟩ := RowRecursionBoundary.projected_wide 1 B (by norm_num)
  refine ⟨|C|,2*c,?_⟩
  intro A ha M d v w L g t G δ hd hv hvw hl hh hm hδ hc hf r h W
  have hp := precision_grow ha hl
  have hr := proj (L:=A*L) (g:=g) hd hv hvw (hl.trans hp)
    (hm.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp hb))) hδ hc
  rw [one_mul] at hr
  exact RectEncoder.weaken (hr hf) (add_le_add le_rfl (add_le_add le_rfl
    (add_le_add le_rfl (precision_cost ha hh C (d*v) c)))) le_rfl

theorem uniform_terminal :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {A : ℝ}, 1 ≤ A →
    ∀ (N d v : ℕ) (L : ℝ), N = d*v → ∀ hd : 1 ≤ d,
      1 ≤ v → v ≤ d → 2 ≤ L → A ≤ L → (d:ℝ) ≤ (L^5)^2 →
      Move (fun q : Label N d v => ket (input q)) (output hd)
        (C*N*L^c) (Real.exp (-(A*L))) := by
  obtain ⟨C,_,c,h⟩ := SmallCapacity.terminal (show (0:ℝ) < 1 by norm_num)
  refine ⟨|C|,2*c,?_⟩
  intro A ha N d v L he hd hv hvo hl hh hs
  have hp := precision_grow ha (show 1 ≤ L by linarith)
  have hr := h N d v (A*L) he hd hv hvo (hl.trans hp) (hs.trans
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by linarith) hp 5) 2))
  rw [one_mul] at hr
  exact RectEncoder.weaken hr (precision_cost ha hh C N c) le_rfl

theorem uniform_small :
    ∃ b : ℕ, ∀ {A : ℝ}, 1 ≤ A → ∀ {L m W : ℕ}, 4 ≤ L → A ≤ (L:ℝ) →
    1 ≤ W → W ≤ m → m ≤ 4^L → Site.small ∈ program L m W →
    (narrow Main.data m W).has (m*(20*(L:ℝ))^b) (Real.exp (-(A*L))/80) := by
  obtain ⟨b,h⟩ := SmallCapacity.leaf_fourier (show (0:ℝ) < 1 by norm_num)
  refine ⟨2*b,?_⟩
  intro A ha L m W hL hh hw hw' hm hx
  have hs := (schedule hL hw hw' hm).1 .small hx
  have hs' : (m:ℝ) ≤ (L:ℝ)^20 := by
    exact_mod_cast (show m ≤ L^20 by simpa only [← pow_mul] using hs.2.2)
  have hl : 2 ≤ (L:ℝ) := by exact_mod_cast (by omega : 2 ≤ L)
  have hp := precision_grow ha (show 1 ≤ (L:ℝ) by linarith)
  have hr := h m W (A*L) (hw.trans hw') (hl.trans hp)
    (hs'.trans (pow_le_pow_left₀ (by positivity) hp 20))
  rw [one_mul] at hr
  refine GateBounds.mono hr (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

end FourierSchur.RecursionNode

end
end

-- Row Circuit Generator Maximum
section

/-! Exact common workspace, computed on binary headers without expanding
the register size in unary. Ties preserve the original order. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_lt)

def missed (xs : List ℕ) (n : ℕ) :=
  xs.flatMap (fun k => if decide (n < k) then [false] else [])

def accepts (xs : List ℕ) (n : ℕ) := (missed xs n).head?.getD true

def winners (xs : List ℕ) :=
  xs.flatMap (fun n => if accepts xs n then [n] else [])

def largest (xs : List ℕ) := (winners xs).head?.getD 0

theorem accepts_iff (xs : List ℕ) (n : ℕ) :
    accepts xs n = true ↔ ∀ k ∈ xs, k ≤ n := by
  induction xs with
  | nil => simp [accepts,missed]
  | cons k ks ih =>
    by_cases h : n < k
    · simp [accepts,missed,h,not_le.mpr h]
    · simp [accepts,missed,h,le_of_not_gt h] at ih ⊢
      exact ih

theorem largest_spec {xs : List ℕ} {n : ℕ} (hn : n ∈ xs) :
    largest xs ∈ xs ∧ ∀ k ∈ xs, k ≤ largest xs := by
  obtain ⟨m,hm,hu⟩ := Finset.exists_max_image xs.toFinset id
    (show xs.toFinset.Nonempty from ⟨n,List.mem_toFinset.mpr hn⟩)
  have h : accepts xs m = true :=
    (accepts_iff xs m).mpr (fun k hk => hu k (List.mem_toFinset.mpr hk))
  have he : m ∈ winners xs := List.mem_flatMap.mpr
    ⟨m,List.mem_toFinset.mp hm,by simp only [h,if_true,List.mem_singleton]⟩
  have ha : largest xs ∈ winners xs := by
    unfold largest
    generalize winners xs = ys at he ⊢
    cases ys with
    | nil => contradiction
    | cons a l => exact List.mem_cons_self
  obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp ha
  split at hb
  · rename_i hh
    rw [List.mem_singleton.mp hb]
    exact ⟨ha,(accepts_iff xs a).mp hh⟩
  · contradiction

theorem head_fast {α : Type} [Data α] (d : α) :
    Fast (fun a : Rows α => a.vals.head?.getD d) :=
  writes_head (e:=code) (xs:=fun a : Rows α => a.vals) d (fast_id (α:=Rows α))

theorem accepts_fast : Fast (fun z : Rows ℕ × ℕ => accepts z.1.vals z.2) := by
  have hf := fast_flatMap (nat_lt.branch (fast_const (Rows.mk [false]))
    (fast_const (Rows.mk [])))
  have hs := fast_id (α:=Rows ℕ × ℕ)
  have hm := (head_fast true).comp (hf.comp (hs.snd.pair hs.fst))
  simpa only [accepts,missed,apply_ite Rows.vals] using hm

theorem largest_fast : Fast (fun z : Rows ℕ => largest z.vals) := by
  have h := fast_id (α:=Rows ℕ × ℕ)
  have hs := fast_id (α:=Rows ℕ)
  have hf := fast_flatMap (accepts_fast.branch (fast_singleton.comp h.snd)
    (fast_const (Rows.mk [])))
  have hm := (head_fast 0).comp (hf.comp (hs.pair hs))
  simpa only [largest,winners,apply_ite Rows.vals] using hm

end FourierSchur.RowCircuitGenerator

end
end

-- Row Circuit Generator Streams
section

/-! Generate all gate descriptions of a list of subcalls. The direction
marker is read from the ticket. Each address may have its own wire count.
The time bound uses actual output lengths and the caller's clock. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4700
noncomputable section
namespace FourierSchur.RowCircuitGenerator
open Model Model.Generation A2TM EffectiveLibraryBits EffectiveLibraryTime TMList
open SmallEraseTM (parameters)
open SKInput (Slot description)
open Polynomial (X eval_X)
open EffectiveLibraryInteger (tuple)
variable {w : ℕ → ℕ} {C : ∀ j, Circuit (w j)}
variable {ι β : Type} [Data β] {fee : ι → ℕ} {src : ι → Tape}
  {jobs : ι → List β} {p : ι → ℕ} {k : β → ℕ} {inv : β → Bool}

def chooseSlot {n : ℕ} (b : Bool) (f r : List (Slot n)) := if b then r else f

theorem describe_one (S T : ∀ j, List (Slot (w j)))
    (hs : Writes (charge parameters C) (query parameters) (fun t => description (S t.1) t.2))
    (ht : Writes (charge parameters (fun j => dagger (C j))) (query parameters)
      (fun t => description (T t.1) t.2))
    (hk : Fast k) (hb : Fast inv) {z : ι → β}
    (hz : Writes fee src (fun i => code (Ix.mk (p i),z i)))
    (hl : ∀ i, (C (k (z i))).length ≤ fee i) :
    Writes fee src (fun i => description (chooseSlot (inv (z i)) (S (k (z i)))
      (T (k (z i)))) (p i)) := by
  let a (i : ι) := (Ix.mk (p i),z i)
  have h := fast_id (α:=Ix × β)
  have hi := (hk.comp h.snd).apply (u:=a) hz
  have hp := h.fst.apply (u:=a) hz
  have hd := (hb.comp h.snd).apply (u:=a) hz
  have h₀ := TMRequestTable.row (params:=parameters) (C:=C) (i:=fun i => k (z i))
    (p:=p) S hs hi hp hl
  have h₁ := TMRequestTable.row (params:=parameters) (C:=fun j => dagger (C j))
    (i:=fun i => k (z i)) (p:=p) T ht hi hp (fun i => by rw [dagger_cost]; exact hl i)
  let f i := description (S (k (z i))) (p i)
  let r i := description (T (k (z i))) (p i)
  have he := tuple (f:=fun i => inv (z i)) (g:=fun i => (r i,f i)) hd
    (tuple (f:=r) (g:=f) h₁ h₀)
  have hj := fast_id (α:=Bool × Tape × Tape)
  refine writes_congr ((hj.fst.branch hj.snd.fst hj.snd.snd).apply
    (u:=fun i => (inv (z i),r i,f i)) he) ?_
  intro i
  change (if inv (z i) then r i else f i) = _
  unfold chooseSlot
  split <;> rfl

theorem describe_list (hu : Uniform parameters w C)
    (hk : Fast k) (hb : Fast inv)
    (hp : Writes fee src (fun i => code (Ix.mk (p i))))
    (hj : Writes fee src (fun i => code (Rows.mk (jobs i))))
    (hl : ∀ i, ∀ z ∈ jobs i, (C (k z)).length ≤ fee i) :
    ∃ S : ∀ z, List (Slot (w (k z))),
      (∀ z, (S z).map Slot.g = if inv z then dagger (C (k z)) else C (k z)) ∧
      Writes fee src (fun i => code (Rows.mk ((jobs i).map fun z => description (S z) (p i)))) := by
  obtain ⟨F,hF,hf⟩ := SKInput.input C hu
  obtain ⟨R,hR,hr⟩ := SKInput.input _ (TMAdjoint.uniform_dagger hu)
  let S (z : β) := chooseSlot (inv z) (F (k z)) (R (k z))
  refine ⟨S,fun z => ?_,?_⟩
  · unfold S chooseSlot
    split <;> simp only [hF,hR]
  let g (i : ι) (z : β) := description (S z) (p i)
  have hall : Writes (fun t : Items jobs => fee t.val.1)
      (fun t => code (Ix.mk (p t.val.1),t.val.2)) (fun t => g t.val.1 t.val.2) := by
    obtain ⟨P,hP⟩ := hp.output_bound
    obtain ⟨Q,hQ⟩ := hj.output_bound
    refine describe_one (C:=C) F R hf hr hk hb (p:=fun t : Items jobs => p t.val.1)
      (z:=fun t : Items jobs => t.val.2) ?_ (fun t => hl _ _ t.property)
    apply EffectiveLibraryScan.poly_id.apply (Q:=2*P+1+Q)
    intro t
    change (EffectiveLibraryBits.pack (code (Ix.mk (p t.val.1))) (code t.val.2)).length ≤ _
    rw [pack_length,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_ofNat,Polynomial.eval_one]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hP _)) _)
      ((item_le code t.property).trans (hQ _))
  refine writes_congr (traverse (xs:=jobs) (e:=code)
    (f:=fun i z => EffectiveLibraryBits.pack (g i z) []) hp hj
    (writes_pack hall (hall.then_apply (Poly.const [])))) ?_
  intro i
  exact (store_map id (g i) (jobs i)).symm

end FourierSchur.RowCircuitGenerator

end
end

-- Small Uniform Built Stage
section

/-! # Named induction stages, their resource bounds and full physical action -/
set_option autoImplicit false
set_option maxHeartbeats 210000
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

open SmallGrowth (bankSize widthLayer spaceLayer costLayer errorLayer loss loss_nonneg)
open SmallLayer (before Vec calls walkCost aux firstCost goalCost err)
open SmallCycleControl (registers wires budget bits)
open SmallCornersBits (cap)
variable {L : ℕ}

abbrev StageParts (k n p : ℕ) := Circuit n × Circuit n ×
  (ℕ → Circuit (cycleWidth k p)) × PathTest k × PathTest (k+1)

def PartsValid (hn : SmallGrowth.room k L ≤ n) (R : StageParts k n p) : Prop :=
  InitialPass k L (SmallGrowth.fits hn).1 (SmallGrowth.fits hn).2.1 R.1 ∧
  MapPass k (SmallGrowth.fits hn).2.1 (SmallGrowth.fits hn).2.2 R.2.1 ∧
  Cores k p R.2.2.1 ∧ PathValid k R.2.2.2.1 ∧ PathValid (k+1) R.2.2.2.2

theorem stage_parts (hk : 0 < k) (h : cap k ≤ 2^L) (hn : SmallGrowth.room k L ≤ n)
    (p : ℕ) : ∃ R : StageParts k n p, PartsValid hn R := by
  obtain ⟨hi,hm,ho⟩ := SmallGrowth.fits hn
  obtain ⟨A,ha⟩ := initial_pass hk h hn hi hm
  obtain ⟨C,hc⟩ := map_pass hk hn hm ho
  obtain ⟨U,hu⟩ := cores_exist k p
  obtain ⟨P,hp⟩ := path_witness hk
  obtain ⟨Q,hq⟩ := path_witness (Nat.succ_pos k)
  exact ⟨⟨A,C,U,P,Q⟩,ha,hc,hu,hp,hq⟩

def stageAt (hx : before k < registers k+n) (hy : wires k < registers k+n)
    (hc : cycleWidth k p ≤ registers k+n) (R : StageParts k n p) :
    Circuit (registers k+n+aux k (registers k+n)) :=
  boost (sweep hy.le hc (growth k R.1 R.2.1) R.2.2.1)
    (destCheck hy R.2.2.2.2) (sourceCheck hx R.2.2.2.1) (calls k)

theorem stageAt_correct (hx : before k < registers k+n) (hy : wires k < registers k+n)
    (hc : cycleWidth k p ≤ registers k+n) {hn : SmallGrowth.room k L ≤ n}
    {R : StageParts k n p} (h : PartsValid hn R) :
    (stageAt hx hy hc R).length ≤ walkCost k (registers k+n) p (SmallGrowth.cost k L) ∧
    StageExec k (stageAt hx hy hc R) (errorLayer k L p) := by
  obtain ⟨ha,hb,hu,hp,hq⟩ := h
  have hA := sweep_length hy.le hc (growth k R.1 R.2.1) hu
  have hB := hA.trans (Nat.add_le_add_right (Nat.add_le_add_right (growth_length ha hb) _) _)
  have hδ : 0 ≤ loss k L + SmallLayer.err k p := add_nonneg (loss_nonneg k L) (by unfold SmallLayer.err; positivity)
  have hs := sweep_accuracy hx.le hy.le hc hu (growth_run hx.le hy.le ha hb)
  exact ⟨boost_cost hB (dest_valid hy hq).1 (source_valid hx hp).1 (calls k),
    boost_exec hδ hx hy hq hp hs⟩

def actualStage (k L p : ℕ) (R : StageParts k (bankSize k L p) p) : Circuit (spaceLayer k L p) :=
  stageAt (input_space k L p) (output_space k L p) (wiring_bound k L p) R

theorem actualStage_correct {R : StageParts k (bankSize k L p) p}
    (h : PartsValid (growth_fits k L p) R) :
    (actualStage k L p R).length ≤ costLayer k L p ∧
    StageExec k (actualStage k L p R) (errorLayer k L p) :=
  stageAt_correct (n:=bankSize k L p) (input_space k L p) (output_space k L p)
    (wiring_bound k L p) h

end FourierSchur.SmallUniform

end
end

-- Pulse Compact Exponential
section

/-! # The routed physical group exponential is the tensor-call target -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 360000
noncomputable section
namespace FourierSchur.PulseCompact
open HaarPulse HaarLoops HaarTrace Finset Tableaux PulseCoordinate HighestWeight
open DigitalPulse (unitMatrix ideal word_target)
open scoped Classical Matrix Matrix.Norms.L2Operator
attribute [local instance 9000] space_complete
variable {k l g r n : ℕ}

def tensor (n : ℕ) (p : Pulse g r) (a : Fin g) (t : ℝ) (u : Point g r) :=
  powerMatrix n (ideal (p.which && p.dual) t (block p a u))

theorem tensor_read (p : Pulse g r) (a : Fin g) (t : ℝ) (u : Point g r)
    (F : States k l g r →ₗ[ℂ] (Word n (2*r) → ℂ))
    (h : ∀ i j v, F (p.inBasis k l (slot r a i) (slot r a j) v) =
      Haar.oriented (p.which && p.dual) (unitMatrix n) i j *ᵥ F v) (v : States k l g r) :
    F (orbit (blockAction k l p a u) t v) = tensor n p a t u *ᵥ F v := by
  exact tensor_intertwine (E:=States k l g r) (n:=n) (m:=2*r)
    (p.which && p.dual) t (block p a u) (fun i j => p.inBasis k l (slot r a i) (slot r a j))
    F h v

theorem guarded_read (p : Pulse g r) (a : Fin g) (b : ℕ) (t : ℝ) (u : Point g r)
    (F : States k l g r →ₗ[ℂ] (Word n (2*r) → ℂ))
    (h : ∀ i j v, F (p.inBasis k l (slot r a i) (slot r a j) v) =
      Haar.oriented (p.which && p.dual) (unitMatrix n) i j *ᵥ F v)
    (hf : ∀ v, F (HaarTail.routeFlag k l p b a v) = if b^2 < n then F v else 0)
    (v : States k l g r) :
    F (branch (k:=k) (l:=l) p b t a u v) =
      if b^2 < n then F v else tensor n p a t u *ᵥ F v := by
  rw [branch,map_add,tensor_read p a t u F h,map_sub,hf]
  split <;> simp

open FockUnitary HaarPulse.Pulse HaarTail MeasureTheory SiteWidth
attribute [local instance 9000] HaarPulse.invariantInner

theorem routedLeft_ae (p : Pulse g r) (hp : p.which = false) (a : Fin g)
    (s : Finset (Fin k)) (x : Outside s (2*(g*r))) (hx : OutsideOnly (letters r a) s x)
    (y : Word l (2*(g*r))) (b : ℕ) (t : ℝ) (v : W k l g r) :
    let T := basisMap k l g r p.momentum
    let F := takeLeft p a s x y
    ∀ᵐ u ∂volume, F (T (guardedBlock k l p b t a v) u) =
      if b^2 < s.card then F (T v u) else tensor s.card p a t u *ᵥ F (T v u) := by
  intro T F
  filter_upwards [branch_ae (k:=k) (l:=l) p b t a v] with u hu
  exact (congrArg F hu).trans (guarded_read (k:=k) (l:=l) (n:=s.card) p a b t u F
    (takeLeft_unit p hp a s x hx y) (takeLeft_flag p hp a s x hx y b) (T v u))

theorem routedRight_ae (p : Pulse g r) (hp : p.which = true) (a : Fin g)
    (s : Finset (Fin l)) (x : Outside s (2*(g*r))) (hx : OutsideOnly (letters r a) s x)
    (y : Word k (2*(g*r))) (b : ℕ) (t : ℝ) (v : W k l g r) :
    let T := basisMap k l g r p.momentum
    let F := takeRight p a s x y
    ∀ᵐ u ∂volume, F (T (guardedBlock k l p b t a v) u) =
      if b^2 < s.card then F (T v u) else tensor s.card p a t u *ᵥ F (T v u) := by
  intro T F
  filter_upwards [branch_ae (k:=k) (l:=l) p b t a v] with u hu
  exact (congrArg F hu).trans (guarded_read (k:=k) (l:=l) (n:=s.card) p a b t u F
    (takeRight_unit p hp a s x hx y) (takeRight_flag p hp a s x hx y b) (T v u))

end FourierSchur.PulseCompact

end
end

-- Pulse Route Exact
section

/-!
# Word-wide gather, zero padding and lossless scatter

Every address / ordinal pair occurs at most once among the input letters.
Lanes with no corresponding letter are zero. Long groups retain every
letter in the spectator register and present a blank bank to the caller.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open FourierSchur.RoutingRecord
open FourierSchur.PulseSparse (Requests codeQ key stop key_inj key_lt)
namespace FourierSchur.PulseRoute

variable {k m p w B : ℕ}

theorem fit_iff (B : ℕ) (q : Requests p m) (x : Source p w k) (s : Fin m) :
    fit B q x s = true ↔ (length q x s).val ≤ B := by
  have h := length_le q x s
  simp only [fit,Bool.not_eq_true',decide_eq_false_iff_not,Fin.lt_def,num]
  omega

theorem cells_at (q : Requests p m) (x : Source p w k) (s : Fin m) (j : Fin B) :
    cells B q x (finProdFinEquiv (s,j)) = destination q x s j := by
  simp only [cells,Equiv.symm_apply_apply]

theorem destination_iff (q : Requests p m) (x : Source p w k) (s : Fin m) (j : Fin B)
    (i : Fin k) : index q x i = destination q x s j ↔
    q s = some (mask x i) ∧ (length q x s).val ≤ B ∧ (position q x i).val = j.val := by
  have hp : (position q x i).val ≤ k+m := earlier_le _ _
  simp only [index,destination,zip_inj.eq_iff,Prod.mk.injEq,Fin.ext_iff (a:=position q x i)]
  by_cases hj : j.val ≤ k+m
  · simp only [if_pos hj,num,min_eq_left hj]
    by_cases hb : fit B q x s = true
    · simp only [if_pos hb]
      exact ⟨fun h => ⟨some_of_key h.1.symm,(fit_iff B q x s).mp hb,h.2⟩,
        fun h => ⟨(key_of_some h.1).symm,h.2.2⟩⟩
    · simp only [if_neg hb,(key_lt (mask x i)).ne,false_and]
      exact iff_of_false id (fun h => hb ((fit_iff B q x s).mpr h.2.1))
  · simp only [if_neg hj,(key_lt (mask x i)).ne,false_and]
    exact iff_of_false id (fun h => hj (h.2.2 ▸ hp))

theorem gathered (B : ℕ) (q : Requests p m) (x : Source p w k) (i : Fin k) (u : Fin (m*B))
    (hu : cells B q x u = index q x i) : payload B q x u = body (x i) := by
  have h := lookup_hit (original q x) (cells B q x) u i hu.symm (fun j hj => by
    rw [index_inj q x (show index q x j = index q x i from hj.trans hu)])
  exact congrArg Prod.snd h

theorem bank_some (q : Requests p m) (hu : Unique q) (x : Source p w k)
    (s : Fin m) (a : Word p) (h : q s = some a) (j : Fin B) :
    (((bank B q x).2 s).2 j).val =
      if h : (packed a x).1.card ≤ B ∧ j.val < (packed a x).1.card then
        ((packed a x).2.2 ⟨j.val,h.2⟩).val else 0 := by
  have hlen := length_exact q hu x s a h
  let u := finProdFinEquiv (s,j)
  change (payload B q x u).val = _
  split
  next hj =>
    let t : Fin (packed a x).1.card := ⟨j.val,hj.2⟩
    let i := ((packed a x).1.orderIsoOfFin rfl t).val
    have hm : mask x i = a := (packed_mem _ _ _).mp ((packed a x).1.orderIsoOfFin rfl t).property
    have he : cells B q x u = index q x i := by
      rw [show u = finProdFinEquiv (s,j) from rfl,cells_at]
      exact ((destination_iff q x s j i).mpr
        ⟨by rw [hm,h],hlen.le.trans hj.1,position_at q x a t⟩).symm
    rw [gathered B q x i u he,show x i = _ from packed_at a x t,body_eq]
    rfl
  next hj =>
    have he (i : Fin k) : (original q x i).1 ≠ cells B q x u := by
      change index q x i ≠ cells B q x (finProdFinEquiv (s,j))
      rw [cells_at]
      intro e
      obtain ⟨hq,hl,hi⟩ := (destination_iff _ _ _ _ _).mp e
      have hm := Option.some.inj (hq.symm.trans h)
      obtain ⟨v,_,hv⟩ := within q x i a hm
      exact hj ⟨hlen.ge.trans hl,(hi.symm.trans hv).trans_lt v.isLt⟩
    rw [payload,lookup_miss _ _ _ he]
    rfl

theorem dense_body (x : Source p w k) (a : Word p) (j : Fin B) :
    (((dense B x).2 a).2 j).val =
      if h : (packed a x).1.card ≤ B ∧ j.val < (packed a x).1.card then
        ((packed a x).2.2 ⟨j.val,h.2⟩).val else 0 :=
  bank_some _ (all_unique p) x a a rfl j

theorem bank_none (q : Requests p m) (x : Source p w k) (s : Fin m)
    (h : q s = none) (j : Fin B) : ((bank B q x).2 s).2 j = 0 := by
  let u := finProdFinEquiv (s,j)
  have e (i : Fin k) : (original q x i).1 ≠ cells B q x u := by
    change index q x i ≠ cells B q x (finProdFinEquiv (s,j))
    rw [cells_at]
    intro he
    have e := h.symm.trans ((destination_iff _ _ _ _ _).mp he).1
    contradiction
  change (lookup _ _ u).2 = _
  rw [lookup_miss _ _ _ e]

theorem scatter (B : ℕ) (q : Requests p m) (x : Source p w k) (i : Fin k) :
    (if (back B q x i).1 then (back B q x i).2 else spill B q x i) = body (x i) := by
  rcases lookup_spec (placed B q x) (index q x) i with ⟨he,_⟩|⟨j,hj,he⟩
  · simp only [spill,back,he,Bool.false_eq_true,if_false]
  · simp only [back,he,if_true]
    exact gathered B q x i j hj

theorem no_spill (q : Requests p m) (hu : Unique q) (x : Source p w k) (s : Fin m)
    (i : Fin k) (h : q s = some (mask x i)) (hs : (packed (mask x i) x).1.card ≤ B) :
    spill B q x i = 0 := by
  obtain ⟨j,_,hj⟩ := within q x i _ rfl
  let v : Fin B := ⟨j.val,j.isLt.trans_le hs⟩
  have hv : index q x i = destination q x s v :=
    (destination_iff _ _ _ _ _).mpr ⟨h,(length_exact q hu x s _ h).le.trans hs,hj⟩
  rcases lookup_spec (placed B q x) (index q x) i with ⟨_,hn⟩|⟨u,_,he⟩
  · exact (hn (finProdFinEquiv (s,v)) ((cells_at q x s v).trans hv.symm)).elim
  · simp only [spill,back,he,if_true]

theorem overflow_spill (q : Requests p m) (hu : Unique q) (x : Source p w k) (i : Fin k)
    (h : B < (packed (mask x i) x).1.card) : spill B q x i = body (x i) := by
  have e (u : Fin (m*B)) : (placed B q x u).1 ≠ index q x i := by
    obtain ⟨⟨s,j⟩,rfl⟩ := finProdFinEquiv.surjective u
    change cells _ _ _ _ ≠ _
    rw [cells_at]
    intro he
    obtain ⟨hs,hl,_⟩ := (destination_iff _ _ _ _ _).mp he.symm
    exact h.not_ge ((length_exact q hu x s _ hs).ge.trans hl)
  simp only [spill,back,lookup_miss _ _ _ e,Bool.false_eq_true,if_false]

end FourierSchur.PulseRoute

end
end

-- Pulse Grid Restore Graph
section

/-! # Joint reconstruction on the closed graph and physical trajectories -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r h : ℕ} {T : ℝ}
open Finset UniformSpace
set_option synthInstance.maxSize 900
set_option maxHeartbeats 1200000

theorem restore_closed {E B I : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (F : Family E) (S : E →ₗᵢ[ℂ] B) (A : B →L[ℂ] B) (P Q : I → F.poly) (a : ℝ)
    (hb : ∀ x : E, ‖A (S x)‖ ≤ ∑ i, a * (‖(P i).val x‖ + ‖(Q i).val x‖))
    (v : F.V) : ‖A (seen F S v)‖ ≤ ∑ i, a * (‖F.lift (P i) v‖ + ‖F.lift (Q i) v‖) := by
  have h := Family.on_graph (F.graph_coords v)
    (P:=fun w => ‖A (image S (w 1))‖ ≤ ∑ i, a * (‖w (P i)‖ + ‖w (Q i)‖))
    (isClosed_le (A.continuous.comp ((continuous_image S).comp (continuous_apply _))).norm
      (continuous_finsetSum _ (fun i _ => by fun_prop)))
    (fun x => by
      simp only [F.jet_one,F.jet_apply,image_coe,Completion.norm_coe]
      exact hb x)
  simp only [F.coords_one,← F.lift_coe] at h
  exact h

theorem restore_family {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (N : ℕ) [NeZero N] (hN : Even N) (q : Bool)
    (F : Family (Domain V g r)) (P : Bool → Axis g r → F.poly)
    (hP : ∀ b m, (P b m).val = fockMap V g r (Q b m)) (v : F.V) :
    ‖recover N (Axis g r) V (seen F (measureBasis (H:=V) (g:=g) (r:=r) q) v)‖ ≤
      ∑ m : Axis g r, Grid.spacing N * (‖F.lift (P false m) v‖ + ‖F.lift (P true m) v‖) :=
  restore_closed (E:=Domain V g r) (B:=Waves V g r) (I:=Axis g r) F
    (measureBasis (H:=V) (g:=g) (r:=r) q) (recover N (Axis g r) V)
    (P false) (P true) (Grid.spacing N)
    (fun x => by simp only [hP]; exact restore_core N hN q x) v

theorem restore_graph (N : ℕ) [NeZero N] (hN : Even N) (q : Bool) (v : W k l g r) :
    ‖recover N (Axis g r) (States k l g r) (basisMap k l g r q v)‖ ≤
      ∑ m : Axis g r, Grid.spacing N *
        (‖qPhysical k l false m v‖ + ‖qPhysical k l true m v‖) :=
  restore_family (V:=States k l g r) N hN q (family k l g r)
    (qPoly k l) (fun _ _ => rfl) v

theorem actual_restore [NeZero g] [NeZero r] (N : ℕ) [NeZero N] (hN : Even N)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (q : Bool) (ψ : States k l g r) :
    let v := run p t ((family k l g r).incl (initial g r ψ)) h
    ‖recover N (Axis g r) (States k l g r) (basisMap k l g r q v)‖ ≤
      basisLoss N g r h T * ‖ψ‖ := by
  intro v
  refine (restore_graph N hN q v).trans ?_
  rw [basisLoss,mul_assoc,← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro m _
  have hs := Grid.spacing_pos N
  have hp : 0 ≤ spread g r h T := by unfold spread;positivity
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (actual_component p t hk hl ha hT ht ψ false m)
      (actual_component p t hk hl ha hT ht ψ true m)) hs.le).trans ?_
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Linear
section

/-! # Short-pulse implementation of the parity average by Theorem G.1

There are only two generator labels. A pulse of label zero is an actual
padded contraction. A pulse of label one is that same contraction between
the two parity operations. Their common time is the word angle. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open HaarPair PaddedPhysical Duhamel
variable {s k l j L : ℕ} {C A y : ℝ}

def pulseFlow (k l : ℕ) (h : j ≤ s) : Flow (generators k l h) :=
  QueryFlow.flow (fun i => skew s (selection k l h i))
    (fun i => skew_star s _ (selection_self k l h i))

theorem pulse_evolution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (s : ℕ) (B : HaarTrace.Op H) (t : ℝ) (x : H) :
    QueryFlow.pulse (skew s B) t x = QueryPrecision.evolution B s t x := by
  unfold QueryFlow.pulse QueryPrecision.evolution ModeDecomposition.rotation
  change NormedSpace.exp (t • skew s B) x = _
  rw [skew,← Complex.coe_smul,← mul_smul]
  congr 3
  push_cast
  ring

theorem pulse_actual (h : j ≤ s) (i : Fin 2) (t : ℝ) (v : PairSpace k l s) :
    let U := parity k l s (inside h)
    let P := QueryPrecision.evolution (blockHamiltonian k l s true) s t
    (pulseFlow k l h).P i t v = if i = 0 then P v else U (P (U v)) := by
  intro U P
  change QueryFlow.pulse (skew s (selection k l h i)) t v = _
  rw [pulse_evolution,selection]
  split
  · rfl
  · exact conjugated_evolution h s t v

theorem pulse_zero (h : j ≤ s) (i : Fin 2) (t : ℝ) (v : PairSpace k l s) (hv : SetZero v) :
    SetZero ((pulseFlow k l h).P i t v) := by
  change SetZero (QueryFlow.pulse (skew s (selection k l h i)) t v)
  rw [pulse_evolution,selection]
  split
  · exact hv.evolution true t
  · exact conjugated_setZero h t v hv

theorem evolve_zero (h : j ≤ s) (p : Pulse.Word (Fin 2)) (v : PairSpace k l s) (hv : SetZero v) :
    SetZero (evolve (pulseFlow k l h) p 1 v) := by
  induction p generalizing v with
  | nil => exact hv
  | cons a p ih =>
    obtain ⟨i,t⟩ := a
    rw [evolve,Module.End.mul_apply]
    exact ih _ (pulse_zero h i _ _ hv)

def profiles (_ : Fin 2) := QueryCoefficients.Profile.constant
def amplitudes (_ : Fin 2) : ℝ := 1/2

def program (L : ℕ) (y : ℝ) := QueryPulse.word L 1 profiles amplitudes 0 y

def precision (A C : ℝ) := QueryPulse.small 1 9 A (5*C+1)

theorem program_coherent (L : ℕ) (x y : ℝ) :
    (program L x).map Prod.fst = (program L y).map Prod.fst :=
  QueryPulse.schedule _ _ _ _ _ _ _ _ _ _

theorem velocity (h : j ≤ s) (t : ℝ) (v : PairSpace k l s) :
    QueryPulse.velocity (generators k l h) profiles amplitudes 0 t v =
      skew s (averaged k l h) v := by
  have hc : averaged k l h = (2:ℂ)⁻¹ • (selection k l h 0 + selection k l h 1) := by
    simp [averaged,selection,conjugated]
  rw [hc,QueryPulse.velocity,Fin.sum_univ_two]
  simp only [amplitudes,profiles,QueryCoefficients.value,mul_one,Complex.ofReal_inv,
    Complex.ofReal_ofNat,one_div,LinearMap.add_apply,LinearMap.smul_apply,
    generators,ContinuousLinearMap.coe_coe,skew,_root_.smul_apply,_root_.add_apply,smul_add]
  rw [smul_comm ((2:ℂ)⁻¹),smul_comm ((2:ℂ)⁻¹)]

theorem short_program (h : j ≤ s) (hL : 4 ≤ L) (hs : 0 < s)
    (hs' : (s:ℝ) ≤ Real.exp (C*L)) (hy : |y| ≤ ((L:ℝ)^precision A C)⁻¹)
    (v : PairSpace k l s) (hv : ‖v‖ = 1) :
    (program L y).length ≤ L^QueryPulse.expn 1 ∧
    (∀ p ∈ program L y, |p.2| ≤ 1) ∧
    ‖evolve (pulseFlow k l h) (program L y) 1 v -
      QueryPrecision.evolution (averaged k l h) s y v‖ ≤ Real.exp (-A*L) := by
  let B := skew s (averaged k l h)
  let z := fun t : ℝ => QueryFlow.pulse (y • B) t v
  have hz (t : ℝ) : HasDerivAt z
      (y • (QueryPulse.velocity (generators k l h) profiles amplitudes 0 t (z t))) t := by
    rw [velocity]
    exact QueryFlow.smooth_pulse (y • B) 1 v t
  have hz0 : z 0 = v := by simp [z,QueryFlow.pulse]
  have hz1 : z 1 = QueryPrecision.evolution (averaged k l h) s y v := by
    rw [← pulse_evolution]
    simp only [z,B,QueryFlow.pulse,one_smul]
  have hq : ((2:ℕ):ℝ) ≤ (L:ℝ)^1 := by
    rw [pow_one]
    exact_mod_cast (by omega : 2 ≤ L)
  have he := QueryPulse.piece (pulseFlow k l h) hL hq profiles (fun _ => trivial)
    amplitudes (fun _ => by norm_num [amplitudes]) (le_refl 0) hy z
    (fun t _ => (hz t).continuousAt.continuousWithinAt) (fun t _ => hz t)
    (by rwa [hz0]) (contraction_uniform k l h hL hs hs')
  dsimp only at he
  rw [hz0,hz1] at he
  exact he

end FourierSchur.OriginalAlphabet

end
end

-- Group Pulse Loop
section

/-! # Algorithm 7.1. All rounds with individually controlled group dynamics

At every round the new error is charged on the ideal word pair and
prepared vacuum. The old error propagates isometrically. A common
subdivision works on the entire retained time interval.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 3500
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarDynamics HaarFinalParam PaddedPhysical
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {k l g r K d L c h n : ℕ} {a A C : ℝ}

theorem group_word_budget (hL : 240 ≤ L) {m : ℕ} (hm : m ≤ L^c) (A : ℝ) :
    (m:ℝ) * (2*Real.exp (-((A+c+1)*L))) ≤ Real.exp (-A*L) := by
  rw [neg_mul]
  apply le_trans _ (two_sector_budget hL hm A)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le)
    (Nat.cast_nonneg _)

theorem absorb_two (hL : 240 ≤ L) (A : ℝ) :
    2 * Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by
  have h : 2 ≤ Real.exp L := by
    linarith [Real.add_one_le_exp L,show (240:ℝ) ≤ L by exact_mod_cast hL]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

variable [NeZero g] [NeZero r]

theorem groupStep
    (hg : g = Moments.groupCount K (bits L countPower d)) (hr : r = Moments.groupSize K (bits L countPower d))
    (dual : Bool) (D : Haar.Design (g*r))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hA : Real.exp ((A+countPower+1)+4*(a+1)) ≤ L)
    (y σ : ℝ) (hσ : |σ| ≤ ((L:ℝ)^(smallPower A (a+1)))⁻¹)
    (ψ : States k l g r) (hψ : SetZero ψ) (hn : ‖ψ‖ = 1) :
    let op := chosen r (chosen_count hg) dual
    let e := prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D
    ‖groupWord k l D.n L countPower op (schedule L dual y) σ (e ψ) -
      e (orbit dual y ψ (σ^4))‖ ≤ 2 * Real.exp (-A*L) := by
  intro op e
  obtain ⟨hw,hc⟩ := schedule_budget hL dual y
  have hu := (mul_le_mul_of_nonneg_left hc (abs_nonneg σ)).trans
    (PaddedPhysical.scale_bound (A:=A) (a:=a+1) hL hσ)
  have ht := groupWord_unit (k:=k) (l:=l) (g:=g) (r:=r) (A:=A+countPower+1) (c:=countPower)
    hg hr dual D hL ha hl hs hC hD hk hk' hA ψ hn (schedule L dual y) σ hw hu
  have hb := ht.trans (group_word_budget hL hw A)
  obtain ⟨hm,hs',_⟩ := chosen_regime hL ha hs hg hr
  have hi := continuous_step (k:=k) (l:=l) (g:=g) (r:=r) (a:=a+1) (A:=A) (σ:=σ)
    (chosen_count hg) dual y D ψ hψ hL (by linarith) hl hm hs' hC hD hk hk' hn hσ
  rw [two_mul (Real.exp (-A*L))]
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n op) (schedule L dual y) σ (e ψ)) _).trans
      (add_le_add hb hi)

theorem groupLoop_budget (hL : 240 ≤ L) (A a : ℝ)
    (he : (2*(countPower+4+smallPower ((A+1)+1) (a+1)*4))^2 ≤ L) :
    (repetitions L (A+1) a:ℝ) * (2*Real.exp (-((A+1)+1)*L)) ≤ Real.exp (-A*L) := by
  rw [mul_left_comm (repetitions L (A+1) a:ℝ) 2]
  exact (mul_le_mul_of_nonneg_left
    (schedule_error (a:=a) (A:=A+1) hL he) (by norm_num : (0:ℝ) ≤ 2)).trans (absorb_two hL A)

omit [NeZero g] [NeZero r] in
theorem seededIteration (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ) (n : ℕ) (hn : 0 < n)
    (T : Module.End ℂ (Space k l g r D.n)) (ht : ∀ x, ‖T x‖ = ‖x‖) (δ ε : ℝ)
    (hδ : (n:ℝ)*δ ≤ ε)
    (hstep : ∀ x : States k l g r, SetZero x → ‖x‖ = 1 →
      ‖T (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D x) -
        prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D
          (orbit dual y x (PaddedTime.scale y n ^4))‖ ≤ δ)
    (ψ : States k l g r) (hψ : SetZero ψ) (hu : ‖ψ‖ = 1) :
    ‖(T^n) (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) -
      prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D
        (QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y ψ)‖ ≤ ε := by
  let f := fun x : States k l g r => orbit dual y x (PaddedTime.scale y n ^4)
  let e := prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D
  have hf (m : ℕ) : SetZero (f^[m] ψ) ∧ ‖f^[m] ψ‖ = 1 := by
    induction m with
    | zero => exact ⟨hψ,hu⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨ih.1.orbit dual y (PaddedTime.scale y n ^4),
        (orbit_norm dual y (f^[m] ψ) (PaddedTime.scale y n ^4)).trans ih.2⟩
  have hb (m : ℕ) : ‖(T^m) (e ψ) - e (f^[m] ψ)‖ ≤ (m:ℝ)*δ := by
    induction m with
    | zero => rw [pow_zero,Module.End.one_apply,Function.iterate_zero_apply,sub_self,
        norm_zero,Nat.cast_zero,zero_mul]
    | succ m ih =>
      have hs : ((m+1:ℕ):ℝ)*δ = (m:ℝ)*δ + δ := by rw [Nat.cast_succ,add_mul,one_mul]
      rw [pow_succ' T m,Module.End.mul_apply,Function.iterate_succ_apply',hs]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (T (e (f^[m] ψ))) _).trans ?_
      rw [← map_sub,ht]
      exact add_le_add ih (hstep _ (hf m).1 (hf m).2)
  have hend : f^[n] ψ = QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y ψ :=
    orbit_end (k:=k) (l:=l) (s:=g*r) dual y n hn ψ
  have ht' := hb n
  rw [hend] at ht'
  exact ht'.trans hδ

theorem groupLoop_unit
    (hg : g = Moments.groupCount K (bits L countPower d)) (hr : r = Moments.groupSize K (bits L countPower d))
    (dual : Bool) (D : Haar.Design (g*r))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hA : Real.exp (((A+1)+1+countPower+1)+4*(a+1)) ≤ L)
    (hd : 1 ≤ d) (he : (2*(countPower+4+smallPower ((A+1)+1) (a+1)*4))^2 ≤ L)
    (y : ℝ) (hy : |y| ≤ ((g*r:ℕ):ℝ)/d) (ψ : States k l g r)
    (hψ : SetZero ψ) (hn : ‖ψ‖ = 1) :
    let n := repetitions L (A+1) a
    let σ := PaddedTime.scale y n
    let T := groupWord k l D.n L countPower (chosen r (chosen_count hg) dual) (schedule L dual y) σ
    ‖(T^n) (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) -
      prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D
        (QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y ψ)‖ ≤
      Real.exp (-A*L) := by
  intro n σ T
  have heq : g*r = 2^bits L countPower d := by rw [hg,hr,Moments.group_partition]
  have hN := PaddedTime.fixed_subdivision hL hd heq (smallPower ((A+1)+1) (a+1))
  have hn' : 0 < n := hN.1
  have hσ : |σ| ≤ ((L:ℝ)^(smallPower ((A+1)+1) (a+1)))⁻¹ := (hN.2 y hy).1
  have hstep (x : States k l g r) (hx : SetZero x) (hu : ‖x‖ = 1) :
      ‖T (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D x) -
        prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D
          (orbit dual y x (σ ^4))‖ ≤ 2*Real.exp (-((A+1)+1)*L) :=
    groupStep (k:=k) (l:=l) (g:=g) (r:=r) (a:=a) (A:=(A+1)+1)
      hg hr dual D hL ha hl hs hC hD hk hk' hA y σ hσ x hx hu
  have ht (x : Space k l g r D.n) : ‖T x‖ = ‖x‖ :=
    groupWord_norm (k:=k) (l:=l) (g:=g) (r:=r) (n:=D.n) L countPower
      (chosen r (chosen_count hg) dual) (schedule L dual y) σ x
  exact seededIteration (k:=k) (l:=l) (g:=g) (r:=r) dual D y n hn' T ht
    (2*Real.exp (-((A+1)+1)*L)) (Real.exp (-A*L))
    (groupLoop_budget hL A a he) hstep ψ hψ hn

end FourierSchur.HaarTail

end
end

-- Row Halving Paid Bands
section

/-! The shared schedules restricted to one prescribed band of
actual dyadic alphabet cuts and rotations at each step. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open InteractionLayerPrice (Paid peak)
open InteractionLayerLength (UnitInput)
open InteractionLayerLedger.Comb (BandRoute)
open InteractionLayerShare (gateCost)
open QueryPhysical (Library)
open QuerySegmentsBank (Bank)
open QueryPulseThreshold (threshold callBits callExponent)
open PhaseLogCalls (Inside)
open PhaseLogResult (program)
open InitCapacity (factor)
variable {L M r J b m W t : ℕ} {A : ℝ} {lib : Library} {a : Call}

def BandSlots (lib : Library) (L t : ℕ) (a : Call) :=
  let M := a.change.cap
  let d := a.change.alphabet
  let w := a.change.limit
  let N := L^2
  let B : ℝ := 1+4
  ∃ G R g : ℕ, ∃ δ : ℝ,
    Bank lib (callBits N (B+6) 1 10) M d a.D G R δ ∧
    δ ≤ Real.exp (-callExponent (B+6) 1 10 * N) ∧ G ≤ N^t ∧
    gateCost M g ≤ M*N^t ∧
    ∀ hd : 1 ≤ d, BandRoute M d w a.D N 10 g B hd (UnitInput M d w)

theorem band_devices : ∃ B : ℝ, 0 < B ∧
    ∀ {L : ℕ}, threshold (1+4+6) 1 10 ≤ L^2 → B ≤ ((L^2:ℕ):ℝ) →
    ∃ n p : ℕ, Odd p ∧ (program n p (-1)).length ≤ (L^2)^3 ∧
      Inside (-1) (program n p (-1)) ∧
    ∀ {M r t : ℕ} {a : Call} {lib : Library} {δ : ℝ},
    Valid M r (L^2) a → 2 ≤ a.change.alphabet → 2 ≤ t →
    BandSlots lib L t a → Real.exp (-((L^2:ℕ):ℝ)) ≤ δ →
    RecursionNode.Devices lib (polynomial L t) δ a := by
  obtain ⟨B,hB,h⟩ := shared_finish (a:=1) (by norm_num)
  refine ⟨B,hB,?_⟩
  intro L hl hb
  obtain ⟨n,p,ho,hn,hi,hs⟩ := h _ _ hl hb
  refine ⟨n,p,ho,hn,hi,?_⟩
  intro M r t a lib δ hv hd ht slots herr
  obtain ⟨G,R,g,ε,hbank,hε,hG,hg,hr⟩ := slots
  obtain ⟨hcap,hm,hM,_,hmd,_,hw,hp,hj,hD,hz₁,hz₂,hz₃⟩ := hv
  let _ : Nonempty (Fin a.change.alphabet) := Fin.pos_iff_nonempty.mp hp
  subst M
  have h := InteractionLayerLedger.Comb.shared hd (by norm_num : (0:ℝ) ≤ 1)
    hl hM hmd hw hD hbank hε ht hG hg (hr hp) ⟨hz₁,hz₂,hz₃⟩ hi
  have hf := hs hd hm hM ((Nat.cast_le.mpr hj).trans hD) a.z ⟨hz₁,hz₂⟩ h
  intro hd'
  have h1 : 0 < L^2 := (by have := (QueryPulseThreshold.base hl).1; omega)
  have hP : G ≤ polynomial L t := by
    rw [polynomial,pow_mul]
    exact hG.trans (Nat.pow_le_pow_right h1 (by unfold rank; omega))
  rw [polynomial,pow_mul] at hP ⊢
  refine InteractionLayerPrice.Paid.mono hf le_rfl le_rfl ?_ ?_
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hP) (by positivity)
  · simpa using herr

/-- A common tolerance and the same polynomial for every site of a
batch, including both rectangles at the end of each permutation. -/
theorem band_batch : ∃ B : ℝ, 0 < B ∧
    ∀ {L t : ℕ}, 100 ≤ L → threshold (1+4+6) 1 10 ≤ L^2 →
    B ≤ ((L^2:ℕ):ℝ) → 2 ≤ t →
    ∀ {m W J b : ℕ} {A : ℝ}, 1 ≤ W → W ≤ m → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    16*(factor A 2 + 1) ≤ (L:ℝ) →
    ∀ q ∈ RecursionNode.program L m W, RecursionNode.timed L m A J b q →
    ∀ a ∈ RecursionNode.batch L m J q, ∀ {lib : Library}, BandSlots lib L t a →
    RecursionNode.Devices lib (polynomial L t) (tolerance A L) a := by
  obtain ⟨B,hB,h⟩ := band_devices
  refine ⟨B,hB,?_⟩
  intro L t hL hl hb ht m W J b A hw hw' hm he hk q hq hs a ha lib slots
  obtain ⟨_,_,_,_,_,hf⟩ := h hl hb
  have hv := batch_clock hL hw hw' hm he hk hq hs a ha
  have hd := RecursionNode.batch_alphabet hL
    ((RecursionNode.schedule (by omega : 4 ≤ L) hw hw' hm).1 _ hq) a ha
  refine hf hv hd ht slots ?_
  unfold tolerance
  rw [Real.exp_le_exp,neg_le_neg_iff,Nat.cast_pow,pow_two]
  unfold factor at hk
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) L]) (by positivity)

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Paid Depth
section

/-! Generalize simultaneous digitized columns to sweeps by alphabet
depth. A column pays for at most two alphabet sizes per depth. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLedger
open InteractionLayerShare
open QueryPhysical QuerySegmentsBank
open QueryPulseThreshold (threshold callBits callExponent)
open InteractionLayerPrice (Paid peak)
open PhaseLogCalls (Inside)
open PhaseLogRetained (scale)
open PhaseLogResult (program)
open InteractionLayerLength (UnitInput)

variable {M d D L r G R t g w : ℕ} {A h δ : ℝ} {lib : Library} {X : Type}
  [Nonempty (Fin d)]

def PanelRoute (M d w D L r g : ℕ) (A : ℝ) (hd : 1 ≤ d) (X : Type) :=
  Panels (callBits L (A+6) 1 r) D w (digits L r A) M d g X hd

theorem panel_forward (hd : 2 ≤ d) (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (hMD : M ≤ D^2) (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp L)
    (hb : Bank lib (callBits L (A+6) 1 r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+6) 1 r * L))
    (ht : 2 ≤ t) (hG : G ≤ L^t) (hg : gateCost M g ≤ M*L^t)
    (hr : PanelRoute M d w D L r g A (by omega) X) :
    Forward lib M d w L r D (priceBound M L r t A) (priceBound M L r t A)
      (peak M D G) (Real.exp (-A*L)) (by omega) X := by
  intro h hh v a hv hx
  have hs := align hA hL hb.letters hb.scale hMD hw hM hD hh v hv
  have he : 0 ≤ err L A := by unfold err; positivity
  have hp := InteractionLayerShare.table_depth (n:=cycles L r A) (b:=L^6) (x:=v) (y:=evolveAll h v)
    hd hb.sites he hr hs
  have hpay := hp.paid hb a hx
  have he' := (Nat.cast_le.mpr hb.scale).trans hD
  have hk := (QueryPulseThreshold.digits hL (by simpa using he' : (d:ℝ) ≤ Real.exp (1*L))).1
  have hg' := depth_price hL hM ht hG hg hk
  have ht' := depth_precision hL hM he' (hb.letters.trans_le hb.scale) hk hδ
  exact hpay.mono hg' (Nat.le_add_left _ _ |>.trans hg') le_rfl ht'

end FourierSchur.InteractionLayerLedger

namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open InteractionLayerPrice (Paid peak)
open InteractionLayerLength (UnitInput)
open InteractionLayerLedger (ColumnRoute PanelRoute priceBound Forward)
open InteractionLayerShare (gateCost)
open QueryPhysical (Library)
open QuerySegmentsBank (Bank)
open QueryPulseThreshold (threshold callBits callExponent)
open PhaseLogCalls (Inside)
open PhaseLogResult (program)
open InitCapacity (factor)
variable {L M r J b m W t : ℕ} {A : ℝ} {lib : Library} {a : Call}

def DepthSlots (lib : Library) (L t : ℕ) (a : Call) :=
  let M := a.change.cap
  let d := a.change.alphabet
  let w := a.change.limit
  let N := L^2
  let B : ℝ := 1+4
  ∃ G R g : ℕ, ∃ δ : ℝ,
    Bank lib (callBits N (B+6) 1 10) M d a.D G R δ ∧
    δ ≤ Real.exp (-callExponent (B+6) 1 10 * N) ∧ G ≤ N^t ∧
    gateCost M g ≤ M*N^t ∧
    ∀ hd : 1 ≤ d, ColumnRoute M d w a.D N 10 g B hd (UnitInput M d w) ∨
      PanelRoute M d w a.D N 10 g B hd (UnitInput M d w)

theorem Slots.depth (hs : Slots lib L t a) : DepthSlots lib L t a := by
  obtain ⟨G,R,g,ε,hb,he,hG,hg,hr⟩ := hs
  exact ⟨G,R,g,ε,hb,he,hG,hg,fun hd => Or.inl (hr hd)⟩

theorem depth_devices : ∃ B : ℝ, 0 < B ∧
    ∀ {L : ℕ}, threshold (1+4+6) 1 10 ≤ L^2 → B ≤ ((L^2:ℕ):ℝ) →
    ∃ n p : ℕ, Odd p ∧ (program n p (-1)).length ≤ (L^2)^3 ∧
      Inside (-1) (program n p (-1)) ∧
    ∀ {M r t : ℕ} {a : Call} {lib : Library} {δ : ℝ},
    Valid M r (L^2) a → 2 ≤ a.change.alphabet → 2 ≤ t →
    DepthSlots lib L t a → Real.exp (-((L^2:ℕ):ℝ)) ≤ δ →
    RecursionNode.Devices lib (polynomial L t) δ a := by
  obtain ⟨B,hB,h⟩ := shared_finish (a:=1) (by norm_num)
  refine ⟨B,hB,?_⟩
  intro L hl hb
  obtain ⟨n,p,ho,hn,hi,hs⟩ := h _ _ hl hb
  refine ⟨n,p,ho,hn,hi,?_⟩
  intro M r t a lib δ hv hd ht slots herr
  obtain ⟨G,R,g,ε,hbank,hε,hG,hg,hr⟩ := slots
  obtain ⟨hcap,hm,hM,_,hmd,_,hw,hp,hj,hD,hz₁,hz₂,hz₃⟩ := hv
  let _ : Nonempty (Fin a.change.alphabet) := Fin.pos_iff_nonempty.mp hp
  subst M
  let cap := a.change.cap
  let G' := priceBound cap (L^2) 10 t (1+4)
  have hc : Forward lib cap a.change.alphabet a.change.limit (L^2) 10 a.D G' G'
      (peak cap a.D G) (Real.exp (-((1:ℝ)+4)*((L^2:ℕ):ℝ))) hp
      (UnitInput cap a.change.alphabet a.change.limit) := by
    rcases hr hp with hcol|hpanel
    · exact InteractionLayerLedger.shared_forward hd (by norm_num : (0:ℝ) ≤ 1+4)
        hl hM hmd hw hD hbank hε ht hG hg hcol
    · exact InteractionLayerLedger.panel_forward hd (by norm_num : (0:ℝ) ≤ 1+4)
        hl hM hmd hw hD hbank hε ht hG hg hpanel
  have h := InteractionLayerLedger.script hd hc ⟨hz₁,hz₂,hz₃⟩ hi
  have hf := hs hd hm hM ((Nat.cast_le.mpr hj).trans hD) a.z ⟨hz₁,hz₂⟩ h
  intro hd'
  have h1 : 0 < L^2 := (by have := (QueryPulseThreshold.base hl).1; omega)
  have hP : G ≤ polynomial L t := by
    rw [polynomial,pow_mul]
    exact hG.trans (Nat.pow_le_pow_right h1 (by unfold rank; omega))
  rw [polynomial,pow_mul] at hP ⊢
  refine InteractionLayerPrice.Paid.mono hf le_rfl le_rfl ?_ ?_
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hP) (by positivity)
  · simpa using herr

/-- A common tolerance and the same polynomial for every site of a
batch, including both rectangles at the end of each permutation. -/
theorem depth_batch : ∃ B : ℝ, 0 < B ∧
    ∀ {L t : ℕ}, 100 ≤ L → threshold (1+4+6) 1 10 ≤ L^2 →
    B ≤ ((L^2:ℕ):ℝ) → 2 ≤ t →
    ∀ {m W J b : ℕ} {A : ℝ}, 1 ≤ W → W ≤ m → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    16*(factor A 2 + 1) ≤ (L:ℝ) →
    ∀ q ∈ RecursionNode.program L m W, RecursionNode.timed L m A J b q →
    ∀ a ∈ RecursionNode.batch L m J q, ∀ {lib : Library}, DepthSlots lib L t a →
    RecursionNode.Devices lib (polynomial L t) (tolerance A L) a := by
  obtain ⟨B,hB,h⟩ := depth_devices
  refine ⟨B,hB,?_⟩
  intro L t hL hl hb ht m W J b A hw hw' hm he hk q hq hs a ha lib slots
  obtain ⟨_,_,_,_,_,hf⟩ := h hl hb
  have hv := batch_clock hL hw hw' hm he hk hq hs a ha
  have hd := RecursionNode.batch_alphabet hL
    ((RecursionNode.schedule (by omega : 4 ≤ L) hw hw' hm).1 _ hq) a ha
  refine hf hv hd ht slots ?_
  unfold tolerance
  rw [Real.exp_le_exp,neg_le_neg_iff,Nat.cast_pow,pow_two]
  unfold factor at hk
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) L]) (by positivity)

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Paid Machine
section

/-! Compute the shared L² clock, both precisions and every digitized
request with one machine. The precision exponent A is an input and
may change from node to node. Only the two integer precision factors
are fixed by the chosen approximation method. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.RowHalvingPaid
open EffectiveLibraryBits A2TM
open RowHalvingPrint (Job Header explicitJ initBits initialWidth asIx tape tape_eq tape_fast
  decode printDigit Digital clock_error explicitJ_small initBits_small initialWidth_small
  base_fast callCode_eq callCode_length)
open RowHalvingScale (Input base calls)
open QueryPulseThreshold (callBits threshold pulseDegree callExponent)
open InitCapacity (factor)
open ElementaryFixed (val)

abbrev slotBits (L : ℕ) := callBits (L^2) (1+4+6) 1 10
abbrev stepBits (L : ℕ) := InteractionLayerLedger.digits (L^2) 10 (1+4)

def sheet (A L M r : ℕ) : Header :=
  let J := explicitJ L M r A
  (⟨initBits L A⟩,⟨initialWidth L M r A⟩,⟨J⟩,InitSchedule.size (base L r) J,
    ⟨L^2⟩,⟨stepBits L⟩,⟨slotBits L⟩)

def printJob (x : Ix × Job) : Header × TMList.Rows Digital :=
  let A := x.1.val
  let L := x.2.1.val
  let M := x.2.2.1
  let r := x.2.2.2.1
  let v := x.2.2.2.2
  (sheet A L M r,⟨tape (slotBits L) L M r v (explicitJ L M r A)⟩)

variable {α : Type} [Data α] {A L M r : α → ℕ}

theorem clock_small (hL : Small L) : Small (fun i => L i ^ 2) := by
  simp only [pow_two]
  exact hL.mul hL

theorem slotBits_small (hL : Small L) : Small (fun i => slotBits (L i)) := by
  unfold slotBits callBits QueryPulseThreshold.bits QueryPrecision.bits
  exact (Small.const _).mul (clock_small hL)

theorem stepBits_small (hL : Small L) : Small (fun i => stepBits (L i)) := by
  unfold stepBits InteractionLayerLedger.digits QuerySegmentsLayer.bits QueryPulse.segmentBits
    QueryPulse.angleBits QueryPrecision.bits
  exact (Small.const _).mul (clock_small hL)

theorem sheet_fast (ha : Small A) (hl : Small L) (hm : Fast M) (hr : Fast r) :
    Fast (fun i => sheet (A i) (L i) (M i) (r i)) := by
  have hj := explicitJ_small hl hm hr ha
  have hs := SmallUniform.nprod (A2TMSqrt.power hj) (base_fast hl.binary hr)
  have hp := (asIx (stepBits_small hl)).pair (asIx (slotBits_small hl))
  have hq := hs.pair ((asIx (clock_small hl)).pair hp)
  exact (asIx (initBits_small hl ha)).pair ((asIx (initialWidth_small hl hm hr ha)).pair
    ((asIx hj).pair hq))

theorem printJob_fast : Fast printJob := by
  have x := fast_id (α:=Ix × Job)
  have ha := Small.of_fast x.fst
  have hl := Small.of_fast x.snd.fst
  have hm := x.snd.snd.fst
  have hr := x.snd.snd.snd.fst
  have hv := x.snd.snd.snd.snd
  exact (sheet_fast ha hl hm hr).pair
    (tape_fast (slotBits_small hl) hl.binary hm hr hv (explicitJ_small hl hm hr ha))

theorem printJob_eq (A L M r v : ℕ) :
    let out := printJob (⟨A⟩,⟨L⟩,M,r,v)
    let J := explicitJ L M r A
    out.2.vals.map (fun x => (decode x.1,x.2)) = (calls L M r v J).map (printDigit (slotBits L)) ∧
    out.2.vals.length = 2*J+4 ∧ out.1.2.2.2.2.1.val = L^2 ∧
    out.1.2.2.2.2.2.1.val = stepBits L ∧ out.1.2.2.2.2.2.2.val = slotBits L := by
  exact ⟨tape_eq ..,by simp [printJob,tape,callCode_length],rfl,rfl,rfl⟩

theorem printJob_valid {L M r v A : ℕ} {B : ℝ} (h : Input L M r v)
    (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B) (hl : 4 ≤ L)
    (hb : 16*(factor A B + 1) ≤ (L:ℝ)) (ht : threshold (1+4+6) 1 10 ≤ L^2)
    (a : Digital) (hm : a ∈ (printJob (⟨A⟩,⟨L⟩,M,r,v)).2.vals) :
    let c := decode a.1
    let N := L^2
    let p := slotBits L
    let q : ℝ := 1+4+6
    RowHalvingScale.Valid M r N c ∧
    |val (p:=p) (BitVec.ofNat (2*p+4) a.2) - c.z| ≤ ((2:ℝ)^p)⁻¹ ∧
    ∀ δ ≤ Real.exp (-callExponent q 1 10 * N),
      QueryPhysical.accuracy p M c.change.alphabet c.D δ ≤
        Real.exp (-(q+1+pulseDegree q 1 10)*N) := by
  obtain ⟨hw,he⟩ := RowHalvingPrint.bound (A:=A) h ha hB
  obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hm
  have hmem : decode b ∈ calls L M r v (explicitJ L M r A) := by
    rw [← callCode_eq]
    exact List.mem_map_of_mem hb'
  have hc : B+2 ≤ (L:ℝ) := by unfold factor at hb; linarith [Nat.cast_nonneg (α:=ℝ) A]
  have hs := fixed_clock h ha hl hc hb hw he _ hmem
  refine ⟨hs,clock_error hs,?_⟩
  obtain ⟨_,_,hM,_,_,_,_,hd,hd',hD,_⟩ := hs
  intro δ hδ
  have hr := (Nat.cast_le.mpr hd').trans hD
  exact QueryPulseThreshold.precision (M:=M) (d:=(decode b).change.alphabet)
    (D:=(decode b).D) ht (by rw [one_mul]; exact hM)
    (by rw [one_mul]; exact hr) (hd.trans_le hd') hδ

end FourierSchur.RowHalvingPaid

end
end

-- Recursion Node Global Rows
section

/-! Uniform ordinary gate constants for both physical extensions.
Choose the boundary decoder once, before choosing the error exponent.
Keep the order, capacities and errors of the original wire composition. -/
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

theorem linear_uniform (B : ℝ) (hB : 0 ≤ B) : ∃ C : ℝ, ∃ c : ℕ, ∀ A : ℝ, 0 < A →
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
  obtain ⟨C,c,decode⟩ := RecursionNode.uniform_projected B hB
  refine ⟨C,c,?_⟩
  intro A ha M r Δ h w L g G₁ G₂ G₃ G₄ E η hL hb hA hΔ hu hs t v δ hv hvw hn c₁ c₂ c₃ c₄ hη child hf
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
  have dm := decode (A:=A+1) (by linarith) (by omega) hv hvw hl (by linarith) he hδ c₂ hf (r:=r) (h:=h) (W:=w)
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

namespace FourierSchur.RowRecursion
open Model AppendInsert
open AppendPort (Change Extension)
open RowCut (Words)
open CutWidth (cutoff)
open RowRecursionBoundary (packed decoded projected_wide)
open RowRecursionChild (cap Encoder)
open RowRecursionTail (target)
open GateBounds (narrow)

theorem assembly_uniform (B : ℝ) (hB : 0 ≤ B) : ∃ C : ℝ, ∃ c : ℕ, ∀ A : ℝ, 0 < A →
    ∀ {M r Δ h w : ℕ} {L g G₁ G₂ G₃ G₄ E : ℝ},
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
    Encoder M (2*Δ+h) v (by omega) E δ →
    (narrow Main.data (2*Δ*v) w).has g (δ/80) →
    Extension M r (2*Δ) h w (by omega) (by omega)
      (totalPrice M (2*Δ) h v G₁ G₂ G₃ G₄ E g C L c) (Real.exp (-A*L)) := by
  obtain ⟨C,c,decode⟩ := RecursionNode.uniform_projected B hB
  refine ⟨C,c,?_⟩
  intro A ha M r Δ h w L g G₁ G₂ G₃ G₄ E hL hb hA hΔ hu hs t v δ hv hvw hn c₁ c₂ c₃ c₄ child hf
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
  have dm := decode (A:=A+1) (by linarith) (by omega) hv hvw hl (by linarith) he hδ c₂ hf (r:=r) (h:=h) (W:=w)
  have ds : Step wt (packed (M:=M) (h:=h) (w:=w) (r:=r) (by omega : 1 ≤ 2*Δ) t v) (decoded t v)
      (G₂ + (RowRecursionBoundary.price M (2*Δ*v) (2*Δ) + (3*g+C*(2*Δ*v:ℕ)*L^c))) (δ+δ) := by
    obtain ⟨N,hx,hy,u,hc,e⟩ := dm.circuit
    refine ⟨N,hx,hy,u,hc,fun ψ => ?_⟩
    have eq := e (fun _ : Unit => ψ) (fun _ => 1)
    simp only [Fintype.sum_unique,one_smul] at eq
    exact eq.trans (mul_le_mul_of_nonneg_left (packed_norm hd hr ht' v ψ) (add_nonneg hδ hδ))
  have ins := Step.of_reach (weight:=wt) (RowRecursionInsert.insert hd hs hn ht w)
  have enc := RowRecursionChild.child_step hl hb hA hΔ hu hs w (add_nonneg hδ hδ) child c₃
  have last := RowRecursionTail.tail_step (by omega) hs ht' c₄
  have tail := ((ds.trans ins).trans enc).trans last
  have controlled := guard_suffix (by omega) tail
  have q := f.trans controlled.step
  apply extension_of_step hd hs
  obtain ⟨N,hx,hy,u,hc,e⟩ := q
  exact ⟨N,hx,hy,u,hc,fun ψ =>
    (e ψ).trans (mul_le_mul_of_nonneg_right (eight_errors (A:=A) hL) (norm_nonneg _))⟩

end FourierSchur.RowRecursion

namespace FourierSchur.RowRecursionPrice
open AppendInsert (parameter)
open GateBounds (narrow)
open RowRecursionChild (Encoder)
open RowRecursion (linearPrice)

theorem additive_uniform (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ A : ℝ, 0 < A → ∀ {L M u s w : ℕ} {g E η : ℝ} {G : Change → ℝ},
    ∀ h : Input L M u s w, ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) →
    7 ≤ (L:ℝ) → 840+5*B+(A+1) ≤ (L:ℝ) →
    Supply L M u s w G (tolerance A L) →
    0 ≤ η → (∀ hp : 1 ≤ rows L u s,
      Encoder M (rows L u s) (width M u w) hp E η) →
    (narrow Main.data (boundary L M u w) w).has g (tolerance A L/80) →
    AppendPort.Extension M (retained L u) (2*delta L u) (s-u) w
      (dimensions h).2.2.2.1 (dimensions h).2.2.2.2
      (linearCost L M u s w G E g C c) (η + Real.exp (-A*L)) := by
  obtain ⟨C,c,hT⟩ := RowRecursion.linear_uniform B hB
  refine ⟨C,c,?_⟩
  intro A ha L M u s w g E η G h hb hl hL supply hη child hf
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
  have child' : ∀ hx : 1 ≤ d+(s-u), Encoder M (d+(s-u)) v hx E η := by
    unfold d
    rw [e₂]
    exact child
  have e : CutWidth.cutoff M (r+d) w = width M u w := by
    unfold r d
    rw [e₁]
    rfl
  have q := hT (M:=M) (r:=r) (h:=s-u) (w:=w) (g:=g) (E:=E) (η:=η)
    (G₁:=G ⟨M,u,w,false⟩) (G₂:=G ⟨M,d,v,true⟩)
    (G₃:=G ⟨M,rows L u s,v,false⟩) (G₄:=G ⟨M,s,w,true⟩)
    A ha hl (scale_ok h hb).2.1 hL hΔ (by unfold r; omega) (by unfold r; omega)
  dsimp only at q
  rw [e] at q
  exact q hv hvw hcap (move e₁ a _) (b _) (move e₂ f _) (move e₃ k _) hη (child' _) hf

end FourierSchur.RowRecursionPrice

namespace FourierSchur.RecursionNodeRows
open GateBounds (narrow)
open RowRecursionChild (Encoder)
open RowRecursionPrice (Input rows width Change tolerance linearCost Supply dimensions boundary)

theorem node_uniform (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ A : ℝ, 0 < A → ∀ {L m M u s w : ℕ} {U E g δ η : ℝ} {G : Change → ℝ},
    M = min m (s*w) → Input L M u s w → ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) →
    7 ≤ (L:ℝ) → 840+5*B+(A+1) ≤ (L:ℝ) →
    0 ≤ δ → 0 ≤ η →
    (∀ hx : 1 ≤ u, Encoder m u w hx U δ) →
    Supply L M u s w G (tolerance A L) →
    (∀ hp : 1 ≤ rows L u s, Encoder m (rows L u s) (width M u w) hp E η) →
    (narrow Main.data (boundary L M u w) w).has g (tolerance A L/80) →
    ∀ hs : 1 ≤ s, Encoder m s w hs
      (U + localCost L M u s w G g C c + E) (δ + Real.exp (-A*L) + η) := by
  obtain ⟨C,c,t⟩ := RowRecursionPrice.additive_uniform B hB
  refine ⟨C,c,?_⟩
  intro A ha L m M u s w U E g δ η G hm hi hb hl hL hδ hη top gates next hf
  have k := t A ha hi hb hl hL gates hη (fun hp => (RecursionNodeResize.supplied hm hi).mpr (next hp)) hf
  obtain ⟨e₁,_,e₃,hu,hs⟩ := dimensions hi
  obtain ⟨h₁,h₂,_⟩ := RowRecursionPrice.scale hi
  have h₃ := hi.site
  have h₄ := hi.upper
  have b : ∀ hx : 1 ≤ RowRecursionPrice.retained L u + 2*RowRecursionPrice.delta L u,
      Encoder M (RowRecursionPrice.retained L u + 2*RowRecursionPrice.delta L u)
        w hx U δ := by
    rw [e₁]
    exact fun hx => (RecursionNodeResize.upper hm hi).mpr (top hx)
  have y := extend (by omega) (by omega) (m:=m) (by rw [e₃]; exact hm) hδ (b hu) k
  rw [e₁,e₃] at y
  intro hs'
  refine RectEncoder.weaken (y hs') ?_ (by apply le_of_eq; ring)
  unfold localCost charge linearCost RowRecursion.linearPrice RowRecursion.suffixPrice
  apply le_of_eq
  ring

end FourierSchur.RecursionNodeRows

end
end

-- Small Uniform Built Stage TM
section

/-! # One binary printer for the entire amplification stage, including the reversed runs -/
set_option autoImplicit false
set_option maxHeartbeats 240000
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

open SmallGrowth (bankSize widthLayer spaceLayer)
open SmallLayer (before calls aux)
open SmallCycleControl (registers wires bits)
variable {u v w L : ℕ → ℕ}

def PrintedParts (u w v : ℕ → ℕ) (R : ∀ q, StageParts (u q) (w q) (v q)) : Prop :=
  Uniform parameters w (fun q => (R q).1) ∧
  Uniform parameters w (fun q => (R q).2.1) ∧
  Uniform parameters (fun z => cycleWidth (u z.unpair.1) (v z.unpair.1))
    (indexed (fun q => (R q).2.2.1)) ∧
  PathMachine u (fun q => (R q).2.2.2.1) ∧
  PathMachine (fun q => u q+1) (fun q => (R q).2.2.2.2)

theorem uniform_stageAt (hu : Fast u) (hv : Fast v) (hw : Fast w)
    (hx : ∀ q, before (u q) < registers (u q)+w q)
    (hy : ∀ q, wires (u q) < registers (u q)+w q)
    (hc : ∀ q, cycleWidth (u q) (v q) ≤ registers (u q)+w q)
    {R : ∀ q, StageParts (u q) (w q) (v q)} (h : PrintedParts u w v R) :
    Uniform parameters (fun q => registers (u q)+w q+aux (u q) (registers (u q)+w q))
      (fun q => stageAt (hx q) (hy q) (hc q) (R q)) := by
  obtain ⟨ha,hb,hU,hp,hq⟩ := h
  have hw' := nplus (registers_fast.comp hu) hw
  have hg := uniform_growth hu ha hb
  have hs := uniform_sweep hu hv hw' (fun q => (hy q).le) hc hg hU
  have ht := uniform_destCheck hu hw' hy hq
  have hd := uniform_sourceCheck hu hw' hx hp
  exact uniform_boost hw' (testAux_fast hu hw') hs ht hd (SmallAmplifyTM.calls_fast.comp hu)
    (fun q => (SmallErase.scale (bits (u q))).1)

theorem uniform_actualStage (hu : Fast u) (hL : Fast L) (hv : Fast v)
    {R : ∀ q, StageParts (u q) (bankSize (u q) (L q) (v q)) (v q)}
    (h : PrintedParts u (fun q => bankSize (u q) (L q) (v q)) v R) :
    Uniform parameters (fun q => spaceLayer (u q) (L q) (v q))
      (fun q => actualStage (u q) (L q) (v q) (R q)) :=
  uniform_stageAt hu hv (bank_fast hu hL hv) (fun q => input_space (u q) (L q) (v q))
    (fun q => output_space (u q) (L q) (v q)) (fun q => wiring_bound (u q) (L q) (v q)) h

end FourierSchur.SmallUniform

end
end

-- Pulse Compact Mass
section

/-! # The sector decomposition preserves the norm of arbitrary joint data -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseCompact
open HaarPulse HaarLoops HaarTail Finset Tableaux PulseCoordinate SiteWidth
open scoped Classical Matrix Matrix.Norms.L2Operator
attribute [local instance 9000] space_complete
variable {k l g r d m n : ℕ}

abbrev Spectators (e : Fin m ↪ Fin d) (s : Finset (Fin k)) :=
  {x : Outside s d // OutsideOnly e s x}

theorem split_sum (e : Fin m ↪ Fin d) (f : Word k d → ℝ) :
    ∑ w, f w = ∑ s : Finset (Fin k), ∑ x : Spectators e s,
      ∑ z : Word s.card m, f (insert e s x.val z) := by
  rw [← (order k e).sum_comp f,Fintype.sum_sigma]
  apply sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type]
  rfl

theorem route_mass (p : Pulse g r) (v : States k l g r) :
    ‖v‖^2 = ∑ i, ‖(routeBasis k l p v).val i‖^2 := by
  have h : ‖v‖^2 = ‖routeBasis k l p v‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜:=ℂ),norm_sq_eq_re_inner (𝕜:=ℂ),routeBasis_inner]
  exact h.trans (EuclideanSpace.norm_sq_eq (routeBasis k l p v).val)

theorem left_mass (p : Pulse g r) (a : Fin g) (v : States k l g r) :
    ‖v‖^2 = ∑ y : Word l (2*(g*r)), ∑ s : Finset (Fin k),
      ∑ x : Spectators (letters r a) s, ∑ z, ‖takeLeft p a s x.val y v z‖^2 := by
  rw [route_mass p v,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [takeLeft_apply]
  exact split_sum (k:=k) (letters r a) (fun w => ‖(routeBasis k l p v).val (w,y)‖^2)

theorem right_mass (p : Pulse g r) (a : Fin g) (v : States k l g r) :
    ‖v‖^2 = ∑ y : Word k (2*(g*r)), ∑ s : Finset (Fin l),
      ∑ x : Spectators (letters r a) s, ∑ z, ‖takeRight p a s x.val y v z‖^2 := by
  rw [route_mass p v,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  simp only [takeRight_apply]
  exact split_sum (k:=l) (letters r a) (fun w => ‖(routeBasis k l p v).val (y,w)‖^2)

theorem tensor_unitary (n : ℕ) (p : Pulse g r) (a : Fin g) (t : ℝ) (u : Point g r) :
    tensor n p a t u ∈ Matrix.unitaryGroup (Word n (2*r)) ℂ := by
  apply DigitalPulse.multi_unitary (U:=fun _ : Fin n =>
    DigitalPulse.ideal (p.which && p.dual) t (block p a u))
  intro _
  apply DigitalPulse.hamiltonian_unitary
  have hs := DigitalPulse.signed_self (p.which && p.dual)
    (show IsSelfAdjoint (block p a u) from block_self p a u)
  rw [IsSelfAdjoint,star_smul,star_trivial,show star _ = _ from hs]

theorem selected_mass (p : Pulse g r) (a : Fin g) (b : ℕ) (t : ℝ) (u : Point g r)
    (v : Word n (2*r) → ℂ) :
    (∑ z, ‖(if b^2 < n then v else tensor n p a t u *ᵥ v) z‖^2) = ∑ z, ‖v z‖^2 := by
  split
  · rfl
  · exact Shears.unitary_norm_sq (tensor_unitary n p a t u) v

theorem branch_norm (p : Pulse g r) (a : Fin g) (b : ℕ) (t : ℝ) (u : Point g r)
    (v : States k l g r) : ‖branch (k:=k) (l:=l) p b t a u v‖ = ‖v‖ := by
  suffices h : ‖branch (k:=k) (l:=l) p b t a u v‖^2 = ‖v‖^2 from
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  cases hp : p.which with
  | false =>
    rw [left_mass p a,left_mass p a v]
    refine sum_congr rfl fun y _ => sum_congr rfl fun s _ => sum_congr rfl fun x _ => ?_
    simp_rw [guarded_read (k:=k) (l:=l) (n:=s.card) p a b t u (takeLeft p a s x.val y)
      (takeLeft_unit p hp a s x.val x.property y) (takeLeft_flag p hp a s x.val x.property y b)]
    exact selected_mass p a b t u _
  | true =>
    rw [right_mass p a,right_mass p a v]
    refine sum_congr rfl fun y _ => sum_congr rfl fun s _ => sum_congr rfl fun x _ => ?_
    simp_rw [guarded_read (k:=k) (l:=l) (n:=s.card) p a b t u (takeRight p a s x.val y)
      (takeRight_unit p hp a s x.val x.property y) (takeRight_flag p hp a s x.val x.property y b)]
    exact selected_mass p a b t u _

end FourierSchur.PulseCompact

end
end

-- Pulse Route Slots
section

/-!
# Circuit for the shared mask, ordinal numbers and all length words

The metadata is independent of the local payloads. It may therefore be
used for both routing directions even after a group unitary has run.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
open FourierSchur.PulseSparse (Requests codeQ key stop constant cmp mux)
namespace FourierSchur.PulseRoute

variable {k m p w B : ℕ}

theorem key_cost (p : ℕ) : HasCost (key (p:=p)) ((p+1)*2) := by
  refine (ofCode (f:=key (p:=p)) (s:=2) ?_).mono (by rw [SortedJoin.width_word])
  intro i
  have he (x : Word p) : code (key x) i = (decide (i.val < p) && x.val.testBit i.val) := by
    rw [SortedJoin.code_word]
    change x.val.testBit i.val = _
    rw [← Nat.testBit_mod_two_pow,Nat.mod_eq_of_lt x.isLt]
  simp only [he]
  by_cases h : i.val < p
  · let j : Fin (width (Word p)) := ⟨i.val,h.trans_eq (SortedJoin.width_word p).symm⟩
    have hb : HasCost (fun x : Word p => code x j) 0 :=
      HasCost.rewire (fun _ => j) (fun _ => rfl)
    simp only [SortedJoin.code_word] at hb
    simp only [decide_eq_true h,Bool.true_and]
    exact hb.mono (by decide)
  · simp only [decide_eq_false h,Bool.false_and]
    exact HasCost.const _ false

abbrev Case (p w k m : ℕ) := Requests p m × Source p w k

def raw (z : Case p w k m) := (codeQ z.1,z.2)

def summary (z : Case p w k m) :=
  (codeQ z.1,mask z.2,position z.1 z.2,length z.1 z.2)

def symbols (z : Case p w k m) := fun i => body (z.2 i)

def keys (B : ℕ) (z : Case p w k m) := (index z.1 z.2,cells B z.1 z.2)

def routed (B : ℕ) (z : Case p w k m) := bank B z.1 z.2

theorem mask_cost (p w k m : ℕ) :
    From (raw (p:=p) (w:=w) (k:=k) (m:=m)) (fun z => mask z.2) 0 := by
  apply From.wires
  intro i
  exact (((From.self (raw (p:=p) (w:=w) (k:=k) (m:=m))).snd.get i).map (outer_cost p w))

theorem symbols_cost (p w k m : ℕ) :
    From (raw (p:=p) (w:=w) (k:=k) (m:=m)) symbols 0 := by
  apply From.wires
  intro i
  exact (((From.self (raw (p:=p) (w:=w) (k:=k) (m:=m))).snd.get i).map (body_cost p w))

theorem tape_cost (p w k m : ℕ) :
    From (raw (p:=p) (w:=w) (k:=k) (m:=m)) (fun z => tape z.1 z.2) (k*((p+1)*2)) := by
  let u := raw (p:=p) (w:=w) (k:=k) (m:=m)
  have f : From u (fun z i => key (mask z.2 i)) (k*((p+1)*2)) :=
    From.tab (fun i => (((mask_cost p w k m).get i).map (key_cost p)).weaken (by omega))
  exact (SparseLookup.append f (From.self u).fst).weaken (by omega)

def summaryCost (p k m : ℕ) :=
  k*((p+1)*2) + rankCost (p+1) (k+m) + m*(4*(p+1)+9+widthN (k+m)*3)

theorem summary_cost (p w k m : ℕ) :
    From (raw (p:=p) (w:=w) (k:=k) (m:=m)) summary (summaryCost p k m) := by
  let u := raw (p:=p) (w:=w) (k:=k) (m:=m)
  let t := fun z : Case p w k m => tape z.1 z.2
  have g := (tape_cost p w k m).trans ((rank_cost (p+1) (k+m)).restrict t)
  have a := g.pair ((From.self u).fst.pair (mask_cost p w k m))
  let v := fun z : Case p w k m => (rank (t z),codeQ z.1,mask z.2)
  have h := From.self v
  have r : From v (fun z => position z.1 z.2) 0 :=
    From.wires (fun i => h.fst.get (Fin.castAdd m i))
  have l : From v (fun z => length z.1 z.2) (m*(4*(p+1)+9+widthN (k+m)*3)) := by
    apply From.tab
    intro s
    have c := cmp (constant v (stop p)) (h.snd.fst.get s)
    have f := mux c (h.fst.get (Fin.natAdd k s)) (constant v (0 : Count (k+m)))
    rw [SortedJoin.width_word] at f
    exact f.weaken (by omega)
  exact (a.trans (h.snd.fst.pair (h.snd.snd.pair (r.pair l)))).weaken
    (by unfold summaryCost; omega)

def cellCost (p k m : ℕ) := 4*widthN (k+m)+16+(p+1)*3

theorem cell_cost (B : ℕ) (s : Fin m) (j : Fin B) (p w k : ℕ) :
    From (summary (p:=p) (w:=w) (k:=k) (m:=m))
      (fun z => destination z.1 z.2 s j) (cellCost p k m) := by
  let u := summary (p:=p) (w:=w) (k:=k) (m:=m)
  have h := From.self u
  have cmp₀ := cmp (h.snd.snd.snd.get s) (constant u (num (k+m) B))
  have fit₀ := PrefixCircuit.gate (fun b _ => !b) cmp₀ (constant u false)
  have c := mux fit₀ (h.fst.get s) (constant u (stop p))
  rw [SortedJoin.width_word] at c
  by_cases hj : j.val ≤ k+m
  · simp only [destination,if_pos hj]
    exact ((c.pair (constant u (num (k+m) j.val))).map (zip_cost _ _)).weaken
      (by unfold cellCost; omega)
  · simp only [destination,if_neg hj]
    exact (constant u _).weaken (by unfold cellCost; omega)

def keysCost (p k m B : ℕ) := k*((p+1)*2) + m*B*cellCost p k m

theorem keys_cost (p w k m B : ℕ) :
    From (summary (p:=p) (w:=w) (k:=k) (m:=m)) (keys B) (keysCost p k m B) := by
  let u := summary (p:=p) (w:=w) (k:=k) (m:=m)
  have h := From.self u
  have a : From u (fun z => index z.1 z.2) (k*((p+1)*2)) := by
    apply From.tab
    intro i
    exact ((((h.snd.fst.get i).map (key_cost p)).pair (h.snd.snd.fst.get i)).map
      (zip_cost _ _)).weaken (by omega)
  have b : From u (fun z => cells B z.1 z.2) (m*B*cellCost p k m) := by
    apply From.tab
    intro i
    exact cell_cost B (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 p w k
  exact a.pair b

end FourierSchur.PulseRoute

end
end

-- Pulse Grid Restore Inverse
section

/-! # Inverse coordinate change and joint decoding

In the unchanged basis the switch is exactly the identity. Otherwise
the same estimate covers either the centered DFT or its inverse before
the adjoint of the full box sampling map.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r h : ℕ} {T : ℝ}
open Finset UniformSpace
set_option synthInstance.maxSize 900
set_option maxHeartbeats 1200000
variable {M V : Type} [Fintype M] [DecidableEq M] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [CompleteSpace V]

theorem box_adjoint_bound (N : ℕ) [NeZero N] (u : SamplesOn M N V) :
    ‖ContinuousLinearMap.adjoint (boxE M N V) u‖ ≤ ‖u‖ := by
  refine ((ContinuousLinearMap.adjoint (boxE M N V)).le_opNorm u).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul]; exact box_bound N f

def decodedDiff (N : ℕ) [NeZero N] (ms : List M) (q q' : Bool) (x : Bool → Field M V) :=
  ContinuousLinearMap.adjoint (boxE M N V)
    (switch (gridDFTList N V ms) q q' (boxE M N V (x q))) - x q'

theorem decodedDiff_bound (N : ℕ) [NeZero N] (ms : List M) (q q' : Bool) (x : Bool → Field M V) :
    ‖decodedDiff N ms q q' x‖ ≤
      ‖gridDFTList N V ms (boxE M N V (x false)) - boxE M N V (x true)‖ +
      ‖recover N M V (x q')‖ := by
  let A := boxE M N V
  let B := ContinuousLinearMap.adjoint A
  let U := gridDFTList N V ms
  let y := fun b => A (x b)
  have ht : ‖switch U q q' (y q) - y q'‖ ≤ ‖U (y false) - y true‖ := by
    rw [← direct_eq U q q' y]
    exact direct_norm _ _ _ _
  change ‖B (switch U q q' (y q)) - x q'‖ ≤ ‖U (y false) - y true‖ + ‖B (y q') - x q'‖
  refine (norm_sub_le_norm_sub_add_norm_sub _ (B (y q')) _).trans (add_le_add ?_ le_rfl)
  rw [← map_sub]
  exact (box_adjoint_bound N _).trans ht

theorem decodedDiff_same (N : ℕ) [NeZero N] (ms : List M) (q : Bool) (x : Bool → Field M V) :
    decodedDiff N ms q q x = recover N M V (x q) := by
  rw [decodedDiff,switch,if_pos rfl]
  rfl

def inverseDefect (N : ℕ) [NeZero N] (ms : List (Axis g r)) (q q' : Bool)
    (v : W k l g r) := decodedDiff (M:=Axis g r) (V:=States k l g r) N ms q q'
      (fun b => basisMap k l g r b v)

theorem actual_inverse [NeZero g] [NeZero r] (N : ℕ) [NeZero N] (hN : Even N) (hn : 16 ≤ N)
    (ms : List (Axis g r)) (hd : ms.Nodup) (hu : ms.toFinset = univ)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (q q' : Bool) (ψ : States k l g r) :
    let v := run p t ((family k l g r).incl (initial g r ψ)) h
    ‖inverseDefect (k:=k) (l:=l) N ms q q' v‖ ≤ (2 * basisLoss N g r h T) * ‖ψ‖ := by
  intro v
  unfold inverseDefect
  rw [two_mul (basisLoss N g r h T),add_mul]
  refine (decodedDiff_bound (M:=Axis g r) (V:=States k l g r) N ms q q' _).trans ?_
  exact add_le_add (actual_error (k:=k) (l:=l) N hN hn ms hd hu p t hk hl ha hT ht ψ)
    (actual_restore (k:=k) (l:=l) N hN p t hk hl ha hT ht q' ψ)

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Rounds
section

/-! # A single polynomial-length word of actual padded contractions

The word labels and the subdivision count do not depend on the retained
time, and every angle is in the allowed time interval of Algorithm 7.1.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open HaarPair PaddedPhysical Duhamel HaarFinalParam
variable {s k l j L d : ℕ} {C A y : ℝ}

def copies (p : Pulse.Word (Fin 2)) : ℕ → Pulse.Word (Fin 2)
  | 0 => []
  | n+1 => p ++ copies p n

theorem copies_length (p : Pulse.Word (Fin 2)) (n : ℕ) :
    (copies p n).length = n*p.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.length_append,ih,Nat.succ_mul,add_comm]

theorem copies_angles (p : Pulse.Word (Fin 2)) (n : ℕ) (hp : ∀ a ∈ p, |a.2| ≤ 1) :
    ∀ a ∈ copies p n, |a.2| ≤ 1 := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    intro a ha
    exact (List.mem_append.mp ha).elim (hp a) (ih a)

theorem copies_evolve (k l : ℕ) (h : j ≤ s) (p : Pulse.Word (Fin 2)) (n : ℕ) :
    evolve (pulseFlow k l h) (copies p n) 1 = (evolve (pulseFlow k l h) p 1)^n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [copies,DuhamelTangent.evolve_append,ih,pow_succ]

def exponent (A C : ℝ) := countPower+4+precision (A+1) C
def rounds (L : ℕ) (A C : ℝ) := L^exponent A C

def sequence (L : ℕ) (A C y : ℝ) : Pulse.Word (Fin 2) :=
  copies (program L (y / rounds L A C)) (rounds L A C)

theorem coherent_labels (L : ℕ) (A C x y : ℝ) :
    (sequence L A C x).map Prod.fst = (sequence L A C y).map Prod.fst := by
  have hh (n : ℕ) (x y : ℝ) :
      (copies (program L x) n).map Prod.fst = (copies (program L y) n).map Prod.fst := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [copies,copies,List.map_append,List.map_append,program_coherent L x y,ih]
  exact hh _ _ _

theorem subdivision (hL : 240 ≤ L) (hd : 1 ≤ d) (hs : s = 2^bits L countPower d)
    (hy : |y| ≤ (s:ℝ)/d) (A C : ℝ) :
    0 < rounds L A C ∧ |y / rounds L A C| ≤ ((L:ℝ)^precision (A+1) C)⁻¹ := by
  have hp : 0 < L := by omega
  refine ⟨by unfold rounds; positivity,?_⟩
  rw [abs_div,Nat.abs_cast,rounds,exponent,Nat.cast_pow,pow_add,div_le_iff₀ (by positivity),
    mul_left_comm,inv_mul_cancel₀ (by positivity),mul_one]
  exact hy.trans (PaddedTime.padded_ratio hL hd hs)

theorem subdivision_error (hL : 240 ≤ L) (he : (2*exponent A C)^2 ≤ L) :
    (rounds L A C:ℝ) * Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by
  rw [rounds,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right (PaddedTime.power_exp (by omega) he)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem repeat_target (h : j ≤ s) (y : ℝ) (n : ℕ) (hn : 0 < n) (v : PairSpace k l s) :
    (fun z => QueryPrecision.evolution (averaged k l h) s (y/n) z)^[n] v =
      QueryPrecision.evolution (averaged k l h) s y v := by
  simp_rw [← pulse_evolution]
  rw [pulse_repeat,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

theorem contraction_program (h : j ≤ s) (hL : 240 ≤ L) (hd : 1 ≤ d)
    (hs : s = 2^bits L countPower d) (hs' : (s:ℝ) ≤ Real.exp (C*L))
    (hy : |y| ≤ (s:ℝ)/d) (he : (2*exponent A C)^2 ≤ L)
    (v : PairSpace k l s) (hv : ‖v‖ = 1) :
    let p := sequence L A C y
    p.length ≤ L^(exponent A C + QueryPulse.expn 1) ∧
    (∀ a ∈ p, |a.2| ≤ 1) ∧
    ‖evolve (pulseFlow k l h) p 1 v -
      QueryPrecision.evolution (averaged k l h) s y v‖ ≤ Real.exp (-A*L) := by
  intro p
  let n := rounds L A C
  let f := fun z : PairSpace k l s => QueryPrecision.evolution (averaged k l h) s (y/n) z
  let q := program L (y/n)
  let T := evolve (pulseFlow k l h) q 1
  obtain ⟨hn,hy'⟩ := subdivision hL hd hs hy A C
  have hpos : 0 < s := by rw [hs]; positivity
  have hb := short_program h (by omega : 4 ≤ L) hpos hs' hy' v hv
  refine ⟨?_,copies_angles q n hb.2.1,?_⟩
  · rw [show p = copies q n from rfl,copies_length,pow_add]
    exact Nat.mul_le_mul_left n hb.1
  · have hf (z : PairSpace k l s) (hz : ‖z‖ = 1) : ‖f z‖ = 1 := by
      exact (ContinuousLinearMap.norm_map_of_mem_unitary
        (QueryPrecision.evolution_unitary (show IsSelfAdjoint (averaged k l h) from
          averaged_self k l h) s (y/n)) z).trans hz
    have ha (z : PairSpace k l s) (hz : ‖z‖ = 1) : ‖T z - f z‖ ≤ Real.exp (-(A+1)*L) :=
      (short_program h (by omega : 4 ≤ L) hpos hs' hy' z hz).2.2
    have hm := iterate_bound (fun z => ‖z‖ = 1) f id T _ (evolve_norm _ _ _) hf ha v hv n
    rw [show p = copies q n from rfl,copies_evolve,← repeat_target h y n hn]
    exact hm.trans (subdivision_error hL he)

end FourierSchur.OriginalAlphabet

end
end

-- Recursion Node Global Half
section

/-! Choose both halving rates before selecting the recursion depth.
The precision metadata J and b and the request list are unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (delta width boundary)
open RowRecursionChild (cap Encoder)
open GateBounds (narrow)
open Model RectShift NandCompiler

theorem rectangles_uniform (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, ∃ e : ℕ, ∀ A : ℝ, 1 ≤ A → ∀ {L M r v : ℕ} {g g' : ℝ}, ∀ h : Input L M r v, A ≤ (L:ℝ) →
      ((r*v:ℕ):ℝ) ≤ Real.exp (C*L) →
      (narrow Main.data (rect L M r v) v).has g (Real.exp (-(A*L))/80) →
      (narrow Main.data (boundary L M r v) v).has g' (Real.exp (-(A*L))/80) →
      Encoder M (height L r) (width M r v) (le_trans (by decide) (child_fit h).1)
        (3*g+K*(rect L M r v)*(L:ℝ)^e) (Real.exp (-(A*L))) ∧
      Move (fun q : RectEncoder.Label (boundary L M r v) (2*delta L r) (width M r v) =>
            ket (RectEncoder.input q))
        (RectEncoder.output (by have := (data h).2.2.2.2.2.1; omega : 1 ≤ 2*delta L r))
        (3*g'+K*(boundary L M r v)*(L:ℝ)^e) (Real.exp (-(A*L))) := by
  obtain ⟨K,e,he⟩ := RecursionNode.uniform_rect C hC
  refine ⟨K,e,?_⟩
  intro A hA L M r v g g' h hL ha hf hf'
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) h.scale
  have hm := (terminal_scale h ha).1
  obtain ⟨_,_,_,_,hb,hr,_⟩ := areas h
  obtain ⟨_,_,_,hw,hv⟩ := cut h
  obtain ⟨hd,hq,hc⟩ := child_fit h
  constructor
  · change Encoder M (height L r) (width M r v) (le_trans (by decide) hd) _ _
    rw [Encoder,hc]
    exact he hA hq.symm (le_trans (by decide) hd) hw hl hL ((Nat.cast_le.mpr hr).trans hm)
      (RowRecursionBoundary.narrow_to_boundary hv hf)
  · exact he hA rfl (by have := (data h).2.2.2.2.2.1; omega : 1 ≤ 2*delta L r)
      hw hl hL ((Nat.cast_le.mpr hb).trans hm) (RowRecursionBoundary.narrow_to_boundary hv hf')

end FourierSchur.RowHalvingScale

namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (delta width retained boundary)
open RowRecursion (totalPrice)
open GateBounds (narrow)
open RowHalving (loss)
open InitCapacity (factor)
open InitSchedule (size precision fits)
open InitLaunch (Domain)

theorem ending_uniform (B : ℝ) (hB : 0 ≤ B) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ A : ℝ, 0 ≤ A → ∀ {L M r v J : ℕ} {g g' : ℝ} {G : Call → ℝ},
      ∀ h : Input L M r v, ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
      7 ≤ (L:ℝ) → 840+5*B+(A+1+1) ≤ (L:ℝ) →
      Supply L M r v J G (tolerance A L) →
      (narrow Main.data (rect L M r v) v).has g (tolerance A L / 80) →
      (narrow Main.data (boundary L M r v) v).has g' (tolerance A L / 80) →
      AppendPort.Extension M (retained L r) (2*delta L r) (delta L r) v
        (by have := (data h).2.2.2.2.2.1; omega)
        (by have := (data h).2.2.2.2.2.1; omega)
        (endPrice L M r v G g g' K C e c) (loss (A+1) L) := by
  obtain ⟨K,e,hE⟩ := rectangles_uniform B hB
  obtain ⟨C,c,hT⟩ := RowRecursion.assembly_uniform B hB
  refine ⟨K,C,e,c,?_⟩
  intro A hA L M r v J g g' G h ha hl hL hs hf hf'
  obtain ⟨_,_,_,_,_,hd,hq,_,hb⟩ := data h
  obtain ⟨hr,hb',_,hv,hv'⟩ := cut h
  have hm := h.site
  have hu : 8*delta L r ≤ retained L r + 2*delta L r := by omega
  have hp : retained L r + (2*delta L r + delta L r) ≤ 2*M := by omega
  have he := (hE (A+1+1) (by linarith) h (by linarith) ha hf hf').1
  obtain ⟨a,b,d,f⟩ := terminal h hs
  have hc : CutWidth.cutoff M (retained L r + 2*delta L r) v = width M r v := by rw [hr]; rfl
  let p := endCost L r v G M
  let w' := width M r v
  have use := hT (r:=retained L r) (h:=delta L r) (w:=v) (g:=g')
    (G₁:=p r v false) (G₂:=p (2*delta L r) w' true)
    (G₃:=p (height L r) w' false) (G₄:=p (base L r) v true)
    (E:=3*g+K*(rect L M r v)*(L:ℝ)^e) (A+1) (by linarith) hl
    (terminal_scale h ha).1 hL hd hu hp
  dsimp only at use
  rw [hc] at use
  exact use hv hv' (areas h).2.2.2.2.1 (a _) (b _) (d _) (f _) he hf'

end FourierSchur.RowHalvingScale

namespace FourierSchur.RowHalvingScale
open RowRecursionPrice (delta boundary)
open InitSchedule (size precision fits)
open InitLaunch (Domain)
open InitCapacity (factor)
open GateBounds (narrow)
open RowHalving (loss permutation charge)

theorem assembly_uniform (B : ℝ) (hB : 0 ≤ B) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ A : ℝ, 0 ≤ A → ∀ {L M r v : ℕ}, ∀ h : Input L M r v,
    ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    16*(factor A B + 1) ≤ (L:ℝ) → 840+5*B+(A+1+1) ≤ (L:ℝ) →
    let q := precision A L
    ∃ J b : ℕ, (∀ j < J, ¬ fits M q (size (base L r) j)) ∧ fits M q (size (base L r) J) ∧
      J ≤ b ∧ (b:ℝ)+1 ≤ factor A B * L ∧ size (base L r) J + M ≤ 2^b ∧
      (calls L M r v J).length = 2*J+4 ∧
      (∀ a ∈ calls L M r v J, Valid M r (scale A B L) a) ∧
      ∀ (G : Call → ℝ) (g g' : ℝ),
      Supply L M r v J G (tolerance A L) →
      (narrow Main.data (rect L M r v) v).has g (tolerance A L / 80) →
      (narrow Main.data (boundary L M r v) v).has g' (tolerance A L / 80) →
      RoutedBoth (fun x : Domain M r v => InitWires.src x.val) (permutation (data h).2.2.1)
        (cost L M r v J b A B G g g' K C e c) (Real.exp (-A*L)) := by
  obtain ⟨K,C,e,c,hend⟩ := ending_uniform B hB
  refine ⟨K,C,e,c,?_⟩
  intro A hA L M r v h ha hl hL q
  obtain ⟨hpow,hbig,hr,_⟩ := data h
  have hm := (terminal_scale h ha).1
  have hl' : 7 ≤ (L:ℝ) := by linarith
  have h4 : 4 ≤ L := by exact_mod_cast (by linarith : 4 ≤ (L:ℝ))
  obtain ⟨J,b,hj,hf,hb,hw,he,_,hphys⟩ := RowHalving.assembly hr h.site
    (by omega : 16 ≤ L^5) hbig hA hB hl hm v
  refine ⟨J,b,hj,hf,hb,hw,he,call_count ..,stage h ha h4 hw he,?_⟩
  intro G g g' supply f f'
  have tail := hend A hA h ha hl' hL supply f f'
  exact hphys _ _ _ (pairs h delayed supply) tail

end FourierSchur.RowHalvingScale

namespace FourierSchur.RecursionNode
open RowRecursionChild (cap)
open RowRecursionPrice (boundary)
open RowHalvingScale (base rect calls scale Valid Call Supply tolerance cost)
open InitSchedule (size fits precision)
open GateBounds (narrow)

theorem perm_assembly_uniform :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ A : ℝ, 0 ≤ A → ∀ {L m W r v : ℕ} {inv : Bool},
    100 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    16*(InitCapacity.factor A 2 + 1) ≤ (L:ℝ) → 840+5*2+(A+1+1) ≤ (L:ℝ) →
    Site.perm r v inv ∈ program L m W →
    let M := cap m r v
    let q := precision A L
    ∃ J b : ℕ, (∀ j < J, ¬ fits M q (size (base L r) j)) ∧ fits M q (size (base L r) J) ∧
      J ≤ b ∧ (b:ℝ)+1 ≤ InitCapacity.factor A 2 * L ∧ size (base L r) J + M ≤ 2^b ∧
      (calls L M r v J).length = 2*J+4 ∧
      (∀ a ∈ calls L M r v J, Valid M r (scale A 2 L) a) ∧
      ∀ (G : Call → ℝ) (F : ℕ → ℕ → ℝ),
      Supply L M r v J G (tolerance A L) →
      (∀ i ∈ fourierChildren L m W,
        (narrow Main.data i.1 i.2).has (F i.1 i.2) (tolerance A L / 80)) →
      Perm m (.perm r v inv)
        (cost L M r v J b A 2 G (F (rect L M r v) (min W (rect L M r v)))
          (F (boundary L M r v) (min W (boundary L M r v))) K C e c +
          (if inv then signCost M else 0)) (Real.exp (-A*L)) := by
  obtain ⟨K,C,e,c,h⟩ := RowHalvingScale.assembly_uniform 2 (by norm_num)
  refine ⟨K,C,e,c,?_⟩
  intro A hA L m W r v inv hL hw hw' hm he hl hl' hq M q
  obtain ⟨_,hv,_,h₁,h₂,h₃⟩ := (schedule (by omega : 4 ≤ L) hw hw' hm).1 _ hq
  have hi : RowHalvingScale.Input L M r v :=
    ⟨by omega,h₁,h₂,h₃,min_le_right _ _⟩
  have hr := h₃.trans (min_le_left _ _)
  have ha : ((r*v:ℕ):ℝ) ≤ Real.exp (2*L) := by
    rw [Nat.cast_mul,two_mul,Real.exp_add]
    exact mul_le_mul ((Nat.cast_le.mpr hr).trans he)
      ((Nat.cast_le.mpr (hv.trans hw')).trans he) (by positivity) (by positivity)
  obtain ⟨J,b,hj,hf,hb,ht,hs,hn,hv',phys⟩ := h A hA hi ha hl hl'
  refine ⟨J,b,hj,hf,hb,ht,hs,hn,hv',?_⟩
  intro G F hg hF
  have req := request_at hL hw hw' hm F hF
  have h₄ := req _ (perm_mem hq _ (.inl rfl))
  have h₅ := req _ (perm_mem hq _ (.inr rfl))
  exact perm_of_routed (RowHalvingScale.data hi).2.2.1 (phys G _ _ hg h₄ h₅)

end FourierSchur.RecursionNode

end
end

-- Small Uniform Built Family
section

/-! # All degrees and accuracies use the same ordered stage constructor -/
set_option autoImplicit false
set_option maxHeartbeats 235000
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

open SmallGrowth (bankSize)
open SmallCycleControl (registers wires)

abbrev stageBank (q j : ℕ) := bankSize (level q j) (timeBits q) (timeBits q)
abbrev Components := ∀ q j : ℕ, StageParts (level q j) (stageBank q j) (timeBits q)

def ComponentsValid (R : Components) : Prop :=
  ∀ q j, PartsValid (growth_fits (level q j) (timeBits q) (timeBits q)) (R q j)

def ComponentsPrinted (R : Components) : Prop :=
  PrintedParts (fun z => level z.unpair.1 z.unpair.2)
    (fun z => stageBank z.unpair.1 z.unpair.2) (fun z => timeBits z.unpair.1)
    (fun z => R z.unpair.1 z.unpair.2)

def built (R : Components) : Stages :=
  fun q j => actualStage (level q j) (timeBits q) (timeBits q) (R q j)

theorem components_exist : ∃ R : Components, ComponentsValid R := by
  have h (q j : ℕ) := stage_parts (n:=stageBank q j) (level_pos q j)
    (SmallDigits.addresses (level_lt q j) q.unpair.2)
    (growth_fits (level q j) (timeBits q) (timeBits q)) (timeBits q)
  exact ⟨fun q j => (h q j).choose,fun q j => (h q j).choose_spec⟩

theorem built_correct {R : Components} (h : ComponentsValid R) : Correct (built R) :=
  fun q j => actualStage_correct (h q j)

theorem built_generated {R : Components} (h : ComponentsPrinted R) :
    GeneratedStages (built R) :=
  uniform_actualStage level_fast (timeBits_fast.comp TMPair.unpair.fst)
    (timeBits_fast.comp TMPair.unpair.fst) h

theorem built_bounds : ∃ R : Components, ComponentsValid R ∧ Bounds (built R) := by
  obtain ⟨R,h⟩ := components_exist
  exact ⟨R,h,bounds (built_correct h)⟩

theorem complete_printer {R : Components} (h : ComponentsValid R) (hu : ComponentsPrinted R) :
    Uniform parameters work (assemble (built R)) ∧
    Uniform parameters work (fun q => dagger (assemble (built R) q)) ∧ Bounds (built R) :=
  generated_bounds (built_correct h) (built_generated hu)

end FourierSchur.SmallUniform

end
end

-- Pulse Compact Projection
section

/-! # One matrix-failure projection for all steps of the guarded group loop
The guard changes neither the coordinate distribution nor the norm of
any measurable cell. This applies even when the guard is in superposition.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseCompact
open FockUnitary HaarPulse HaarLoops HaarTail PulseCoordinate MeasureTheory HaarPulse.Pulse
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l g r : ℕ}

theorem ordered_norm (p : Pulse g r) (b : ℕ) (t : ℝ) (u : Point g r) (as : List (Fin g))
    (v : States k l g r) : ‖ordered (k:=k) (l:=l) p b t u as v‖ = ‖v‖ := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    exact (branch_norm (k:=k) (l:=l) p a b t u (ordered (k:=k) (l:=l) p b t u as v)).trans ih

theorem cut_norm_congr {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace X] {μ : Measure X} {S : Set X} (hs : MeasurableSet S)
    (v w : Lp H 2 μ) (he : ∀ᵐ u ∂μ, ‖v u‖ = ‖w u‖) :
    ‖cutMap hs v‖ = ‖cutMap hs w‖ := by
  have h : ∀ᵐ u ∂μ, ‖cutMap hs v u‖ = ‖cutMap hs w u‖ := by
    filter_upwards [he,cut_ae hs v,cut_ae hs w] with u hu hv hw
    rw [hv,hw]
    by_cases h : u ∈ S <;> simp [h,hu]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ e => e.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ e => e.ge))

theorem prefix_mass (p : Pulse g r) (b : ℕ) (t : ℝ) (as : List (Fin g))
    (v : W k l g r) {S : Set (Point g r)} (hs : MeasurableSet S) :
    let T := basisMap k l g r p.momentum
    ‖cutMap hs (T (groupProduct (guardedBlock k l p b t) as v))‖ = ‖cutMap hs (T v)‖ := by
  intro T
  apply cut_norm_congr
  filter_upwards [ordered_ae (k:=k) (l:=l) p b t as v] with u hu
  exact (congrArg norm hu).trans (ordered_norm (k:=k) (l:=l) p b t u as (T v u))

theorem prefix_failure (p : Pulse g r) (b : ℕ) (t R : ℝ) (as : List (Fin g))
    (v : W k l g r) :
    ‖failed k l p R (groupProduct (guardedBlock k l p b t) as v)‖ = ‖failed k l p R v‖ :=
  prefix_mass (k:=k) (l:=l) p b t as v (bad_measurable p R)

theorem mass_eq {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype I]
    (x y : Multi I E) (h : ∀ i, ‖x i‖ = ‖y i‖) : ‖x‖ = ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun z : ℝ => z^2) (h i)

theorem seed_failure {I : Type} [Fintype I] (p : Pulse g r) (b : ℕ) (t R : ℝ)
    (as : List (Fin g)) (v : Multi I (W k l g r)) :
    let A := failed k l p R
    let U := groupProduct (guardedBlock k l p b t) as
    ‖seed (E:=W k l g r) (B:=Waves (States k l g r) g r) (I:=I)
      (fun x => A (U x)) v‖ =
      ‖seed (E:=W k l g r) (B:=Waves (States k l g r) g r) (I:=I) A v‖ := by
  intro A U
  exact mass_eq (E:=Waves (States k l g r) g r) (I:=I) _ _
    (fun i => prefix_failure (k:=k) (l:=l) p b t R as (v i))

end FourierSchur.PulseCompact

end
end

-- Schwartz Bounds Routed
section

/-! The tensor-power description immediately after (7.4), with no
length cutoff and at each point of the selected coordinate system. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.SchwartzBounds
open Tableaux HaarPulse HaarLoops PulseCoordinate PulseCompact
open scoped Classical Matrix Matrix.Norms.L2Operator
attribute [local instance 9000] space_complete
variable {k l g r : ℕ}

theorem routed_left (p : Pulse g r) (hp : p.which = false) (a : Fin g)
    (t : ℝ) (f : Test k l g r) (u : Point g r) (s : Finset (Fin k))
    (x : Spectators (letters r a) s) (y : Word l (2*(g*r))) :
    PulseCompact.tensor s.card p a t u ∈ Matrix.unitaryGroup (Word s.card (2*r)) ℂ ∧
    takeLeft p a s x.val y (localPulse k l p a t f u) =
      PulseCompact.tensor s.card p a t u *ᵥ takeLeft p a s x.val y (f u) :=
  ⟨tensor_unitary _ _ _ _ _,tensor_read p a t u (takeLeft p a s x.val y)
    (takeLeft_unit p hp a s x.val x.property y) (f u)⟩

theorem routed_right (p : Pulse g r) (hp : p.which = true) (a : Fin g)
    (t : ℝ) (f : Test k l g r) (u : Point g r) (s : Finset (Fin l))
    (x : Spectators (letters r a) s) (y : Word k (2*(g*r))) :
    PulseCompact.tensor s.card p a t u ∈ Matrix.unitaryGroup (Word s.card (2*r)) ℂ ∧
    takeRight p a s x.val y (localPulse k l p a t f u) =
      PulseCompact.tensor s.card p a t u *ᵥ takeRight p a s x.val y (f u) :=
  ⟨tensor_unitary _ _ _ _ _,tensor_read p a t u (takeRight p a s x.val y)
    (takeRight_unit p hp a s x.val x.property y) (f u)⟩

end FourierSchur.SchwartzBounds

end
end

-- Pulse Route Scatter
section

/-!
# Boolean gather and scatter on a shared bank of group lanes

The data bank has m*B slots, independently of the number k of inputs.
Each direction uses one batched join. Coverage of the original positions
is computed from the same keys that will subsequently be used to scatter.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
open FourierSchur.PulseSparse (constant mux)
namespace FourierSchur.PulseRoute

variable {k m p w B : ℕ} {A : Type} [Encoding A] {u : Case p w k m → A}

def gatherCost (p w k m B : ℕ) := lookupCost (p+1+widthN (k+m)) (w+1) k (m*B)
def scatterCost (p w k m B : ℕ) := lookupCost (p+1+widthN (k+m)) (w+1) (m*B) k

theorem gather_cost (hk : From u (keys B) 0) (hx : From u symbols 0) :
    From u (fun z => payload B z.1 z.2) (gatherCost p w k m B) := by
  have d : From u (fun z => original z.1 z.2) 0 :=
    From.wires (fun i => (hk.fst.get i).pair (hx.get i))
  have h := lookup_cost d hk.snd
  refine h.trans (t:=0) ?_
  exact From.wires (fun i => ((From.self _).get i).snd)

theorem scatter_cost (hk : From u (keys B) 0) (hx : From u (fun z => payload B z.1 z.2) 0) :
    From u (fun z => back B z.1 z.2) (scatterCost p w k m B) := by
  have d : From u (fun z => placed B z.1 z.2) 0 :=
    From.wires (fun i => (hk.snd.get i).pair (hx.get i))
  exact lookup_cost d hk.fst

def tailCost (w k : ℕ) := k*(2+(w+1)*3)

theorem spill_cost (h : From u (fun z => back B z.1 z.2) 0) (hx : From u symbols 0) :
    From u (fun z => spill B z.1 z.2) (tailCost w k) := by
  apply From.tab
  intro i
  have g := mux (h.get i).fst (constant u (0 : Word (w+1))) (hx.get i)
  rw [SortedJoin.width_word] at g
  exact g.weaken (by omega)

theorem symbols_back (h : From u (fun z => back B z.1 z.2) 0)
    (hs : From u (fun z => spill B z.1 z.2) 0) : From u symbols (tailCost w k) := by
  apply From.tab
  intro i
  have g := (h.get i).fst.select (h.get i).snd (hs.get i)
  rw [SortedJoin.width_word] at g
  exact SparseLookup.from_eq (g.weaken (by omega)) (fun z => scatter B z.1 z.2 i)

theorem route_wires (hm : From u summary 0) (hs : From u (fun z => spill B z.1 z.2) 0)
    (hp : From u (fun z => payload B z.1 z.2) 0) : From u (routed B) 0 := by
  refine (hm.fst.pair (From.wires ?_)).pair (From.wires ?_)
  · intro i
    exact (hm.snd.fst.get i).pair ((hm.snd.snd.fst.get i).pair (hs.get i))
  · intro s
    exact (hm.snd.snd.snd.get s).pair (From.wires (fun j => hp.get (finProdFinEquiv (s,j))))

theorem summary_wires (p w k m B : ℕ) :
    From (routed (p:=p) (w:=w) (k:=k) (m:=m) B) summary 0 := by
  have h := From.self (routed (p:=p) (w:=w) (k:=k) (m:=m) B)
  have a := h.fst.snd
  exact h.fst.fst.pair ((From.wires (fun i => (a.get i).fst)).pair
    ((From.wires (fun i => (a.get i).snd.fst)).pair (From.wires (fun s => (h.snd.get s).fst))))

theorem spill_wires (p w k m B : ℕ) :
    From (routed (p:=p) (w:=w) (k:=k) (m:=m) B) (fun z => spill B z.1 z.2) 0 :=
  From.wires (fun i => ((From.self _).fst.snd.get i).snd.snd)

theorem payload_wires (p w k m B : ℕ) :
    From (routed (p:=p) (w:=w) (k:=k) (m:=m) B) (fun z => payload B z.1 z.2) 0 := by
  have h := From.self (routed (p:=p) (w:=w) (k:=k) (m:=m) B)
  apply From.wires
  intro i
  obtain ⟨⟨s,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  exact (h.snd.get s).snd.get j

theorem raw_wires (hm : From u summary 0) (hx : From u symbols 0) : From u raw 0 := by
  refine hm.fst.pair (From.wires ?_)
  intro i
  have a := (hx.get i).map (cast_cost (pow_succ' 2 w))
  have g := ((hm.snd.fst.get i).pair a).map (encode_cost p w)
  refine SparseLookup.from_eq g ?_
  intro z
  change PulseCompact.letters (2^w) (mask z.2 i) (bodyInv (body (z.2 i))) = z.2 i
  simp only [mask,bodyInv,body,Fin.cast_cast,Fin.cast_refl,id_eq,letters_recover]

def forwardCost (p w k m B : ℕ) :=
  summaryCost p k m + keysCost p k m B + gatherCost p w k m B +
  scatterCost p w k m B + tailCost w k

def reverseCost (p w k m B : ℕ) := keysCost p k m B + scatterCost p w k m B + tailCost w k

theorem forward (p w k m B : ℕ) :
    From (raw (p:=p) (w:=w) (k:=k) (m:=m)) (routed B) (forwardCost p w k m B) := by
  let v₁ := fun z : Case p w k m => (summary z,symbols z)
  have h₁ := From.self v₁
  let v₂ := fun z : Case p w k m => (keys B z,v₁ z)
  have h₂ := From.self v₂
  let v₃ := fun z : Case p w k m => (payload B z.1 z.2,v₂ z)
  have h₃ := From.self v₃
  let v₄ := fun z : Case p w k m => (back B z.1 z.2,v₃ z)
  have h₄ := From.self v₄
  let v₅ := fun z : Case p w k m => (spill B z.1 z.2,v₄ z)
  have h₅ := From.self v₅
  have a := (summary_cost p w k m).pair (symbols_cost p w k m)
  have b := (h₁.fst.trans (keys_cost p w k m B)).pair h₁
  have c := (gather_cost h₂.fst h₂.snd.snd).pair h₂
  have d := (scatter_cost h₃.snd.fst h₃.fst).pair h₃
  have e := (spill_cost h₄.fst h₄.snd.snd.snd.snd).pair h₄
  have f := route_wires h₅.snd.snd.snd.snd.fst h₅.fst h₅.snd.snd.fst
  exact (((((a.trans b).trans c).trans d).trans e).trans f).weaken
    (by unfold forwardCost; omega)

theorem backward (p w k m B : ℕ) :
    From (routed (p:=p) (w:=w) (k:=k) (m:=m) B) raw (reverseCost p w k m B) := by
  let v := routed (p:=p) (w:=w) (k:=k) (m:=m) B
  let v₁ := fun z : Case p w k m => (keys B z,v z)
  have h₁ := From.self v₁
  let v₂ := fun z : Case p w k m => (back B z.1 z.2,v z)
  have h₂ := From.self v₂
  let v₃ := fun z : Case p w k m => (symbols z,summary z)
  have h₃ := From.self v₃
  have hm := summary_wires p w k m B
  have a := (hm.trans (keys_cost p w k m B)).pair (From.self v)
  have b := (scatter_cost h₁.fst (h₁.snd.trans (payload_wires p w k m B))).pair h₁.snd
  have c := (symbols_back h₂.fst (h₂.snd.trans (spill_wires p w k m B))).pair (h₂.snd.trans hm)
  have d := raw_wires h₃.snd h₃.fst
  exact (((a.trans b).trans c).trans d).weaken (by unfold reverseCost; omega)

end FourierSchur.PulseRoute

end
end

-- Pulse Grid Restore Reference
section

/-! # Joint decoding with one coherent seed and an arbitrary reference -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r h : ℕ} {T : ℝ}
open Finset UniformSpace
set_option synthInstance.maxSize 900
set_option maxHeartbeats 1200000
open HaarFinalParam
section
variable [NeZero g] [NeZero r]

theorem inverse_seed_sq (N : ℕ) [NeZero N] (hN : Even N) (hn : 16 ≤ N)
    (ms : List (Axis g r)) (hd : ms.Nodup) (hu : ms.toFinset = univ)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (q q' dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r) :
    (∑ z, ‖inverseDefect (k:=k) (l:=l) N ms q q'
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h z)‖^2) ≤
      (2 * basisLoss N g r h T)^2 * ‖ψ‖^2 := by
  rw [← rotated_sq dual D ψ,mul_sum]
  apply sum_le_sum
  intro z _
  rw [← mul_pow]
  rw [pulseState_z]
  refine pow_le_pow_left₀ ?_ ?_ 2
  · exact norm_nonneg (inverseDefect (k:=k) (l:=l) N ms q q' (run p t
      ((family k l g r).incl (initial g r (rotated dual D ψ z))) h))
  exact actual_inverse (k:=k) (l:=l) (g:=g) (r:=r) N hN hn ms hd hu p t hk hl ha hT ht q q'
    (rotated dual D ψ z)

theorem inverse_reference {I : Type*} (κ : ℕ) (hκ : 2 ≤ κ)
    (ms : List (Axis g r)) (hd : ms.Nodup) (hu : ms.toFinset = univ)
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (q q' dual : Bool) (D : Haar.Design (g*r)) (ψ : I → States k l g r)
    (hψ : HasSum (fun i => ‖ψ i‖^2) 1) :
    let N := 2^(2*κ)
    let err := fun i => ∑ z, ‖inverseDefect (k:=k) (l:=l) N ms q q'
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D (ψ i) p t h z)‖^2
    Summable err ∧ √(∑' i, err i) ≤ 2 * basisLoss N g r h T := by
  intro N err
  have hN : Even N := Even.pow_of_ne_zero even_two (by omega)
  have hn : 16 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ 2*κ)
  have he (i : I) : err i ≤ (2 * basisLoss N g r h T)^2 * ‖ψ i‖^2 :=
    inverse_seed_sq N hN hn ms hd hu p t hk hl ha hT ht q q' dual D (ψ i)
  have hs := hψ.summable.mul_left ((2 * basisLoss N g r h T)^2)
  have hx := Summable.of_nonneg_of_le (fun i => by unfold err;exact sum_nonneg fun _ _ => sq_nonneg _) he hs
  have ht' := Real.sqrt_le_sqrt (Summable.tsum_le_tsum he hx hs)
  rw [tsum_mul_left,hψ.tsum_eq,mul_one,Real.sqrt_sq (mul_nonneg (by norm_num) (basisLoss_nonneg N g r h hT))] at ht'
  exact ⟨hx,ht'⟩

end
variable {K D L c : ℕ} {a : ℝ}

theorem schedule_inverse {I : Type*}
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (q q' : Bool) (A : ℝ) :
    let N := 2^(2 * precision L (bitFactor a (A+1)))
    let op := chosen r (chosen_count hg) dual
    let err := fun i => ∑ z, ‖inverseDefect (k:=k) (l:=l) N (univ : Finset (Axis g r)).toList q q'
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h z)‖^2
    Summable err ∧ √(∑' i, err i) ≤ Real.exp (-(A*L)) := by
  obtain ⟨hm,hs,_⟩ := chosen_regime hL ha hD hg hr
  have hc := cut_pos hL c
  let _ : NeZero g := ⟨by intro hz; rw [hz,zero_mul] at hm; omega⟩
  let _ : NeZero r := ⟨by intro hz; rw [hz,mul_zero] at hm; omega⟩
  have hd : 2 ≤ precision L (bitFactor a (A+1)) := by
    have h₁ := (bits_enough a (A+1)).1
    have h₂ := Nat.mul_le_mul h₁ (show 1 ≤ L by omega)
    unfold precision
    omega
  have he := inverse_reference (k:=k) (l:=l) (g:=g) (r:=r) (h:=h)
    (precision L (bitFactor a (A+1))) hd (univ : Finset (Axis g r)).toList
    (nodup_toList _) (toList_toFinset _) ((chosen r (chosen_count hg) dual) ∘ p) t
    hk hk' (fun i _ => (chosen_allowed r (chosen_count hg) dual (p i)).phase)
    (duration_range hL c).1.le ht q q' dual dist x hx
  have h₁ := loss_exponential hL hs hh (bits_enough a (A+1)).2
  have h₂ : 2 ≤ Real.exp L := by
    have h₃ : (240:ℝ) ≤ L := by exact_mod_cast hL
    linarith [Real.add_one_le_exp (L:ℝ)]
  refine ⟨he.1,he.2.trans ((mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans ?_)⟩
  calc
    _ ≤ Real.exp L * Real.exp (-((A+1)*L)) :=
      mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add];congr 1;ring

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Cost
section

/-! # Counting the actual list of calls and the inner quartic pulses -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open PaddedPhysical HaarFinalParam
variable {L d s : ℕ} {x y : ℝ}

theorem sequence_cost (hL : 240 ≤ L) (hd : 1 ≤ d) (hs : s = 2^bits L countPower d)
    (hy : |y| ≤ (s:ℝ)/d) (A C : ℝ) :
    (sequence L A C y).length ≤ L^(exponent A C + QueryPulse.expn 1) ∧
    ∀ p ∈ sequence L A C y, |p.2| ≤ 1 := by
  have hq : ((2:ℕ):ℝ) ≤ (L:ℝ)^1 := by rw [pow_one]; exact_mod_cast (by omega : 2 ≤ L)
  have hsub := (subdivision hL hd hs hy A C).2
  obtain ⟨hn,ht⟩ := QueryPulse.word_bounds (by omega : 4 ≤ L) hq profiles (fun _ => trivial)
    amplitudes (fun _ => by norm_num [amplitudes]) (le_refl 0) hsub
  refine ⟨?_,copies_angles _ _ ht⟩
  rw [sequence,copies_length,pow_add]
  exact Nat.mul_le_mul_left _ hn

def pulseTotal (L : ℕ) (A a : ℝ) (p : Pulse.Word (Fin 2)) : ℕ :=
  (p.map (fun b => repetitions L A a * (schedule L true b.2).length)).sum

theorem pulseTotal_bound (hL : 240 ≤ L) (A a : ℝ) (p : Pulse.Word (Fin 2)) :
    pulseTotal L A a p ≤ p.length * L^(countPower+4+smallPower (A+1) (a+1)*4+countPower) := by
  induction p with
  | nil => simp [pulseTotal]
  | cons b p ih =>
    rw [pulseTotal,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (schedule_count hL A a true b.2)

theorem contraction_cost (hL : 240 ≤ L) (hd : 1 ≤ d) (hs : s = 2^bits L countPower d)
    (hx : |x| ≤ 1) (A a : ℝ) :
    let y := x*s/d
    let p := sequence L (A+1) (a+1) y
    (∀ b ∈ p, |b.2| ≤ 1) ∧
    pulseTotal L (A+1+1) a p ≤ L^(exponent (A+1) (a+1) + QueryPulse.expn 1 +
      (countPower+4+smallPower (A+1+1+1) (a+1)*4+countPower)) := by
  intro y p
  obtain ⟨hp,ht⟩ := sequence_cost hL hd hs (PaddedTime.rescale hx s d) (A+1) (a+1)
  refine ⟨ht,(pulseTotal_bound hL (A+1+1) a p).trans ?_⟩
  rw [pow_add L (exponent (A+1) (a+1)+QueryPulse.expn 1)]
  exact Nat.mul_le_mul_right _ hp

end FourierSchur.OriginalAlphabet

end
end

-- Original Alphabet Seed
section

/-! # Parity on the actual retained seed and oscillator domain

For each seed, undo its paired letter change, apply parity on word A,
then redo the paired change. This acts on the entire data-oscillator
space, including vectors that have already accumulated pulse errors.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open HaarTrace HaarLoops HaarPulse HaarTail FockUnitary HaarDynamics
open scoped InnerProductSpace TensorProduct
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {g r n j k l : ℕ}

theorem unitary_of_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E] (U : Op E)
    (hU : ∀ v w, inner ℂ (U v) (U w) = inner ℂ v w) : U ∈ unitary (Op E) := by
  have hi (x : E) : star U (U x) = x := by
    apply ext_inner_right ℂ
    intro y
    exact (ContinuousLinearMap.adjoint_inner_left U y (U x)).trans (hU x y)
  have hn : Function.Injective U := Function.LeftInverse.injective (g:=fun y => star U y) hi
  have hs : Function.Surjective U :=
    (LinearMap.injective_iff_surjective (f:=U.toLinearMap)).mp hn
  refine ⟨ContinuousLinearMap.ext hi,ContinuousLinearMap.ext ?_⟩
  intro v
  obtain ⟨x,rfl⟩ := hs v
  exact congrArg U (hi x)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem lift_norm (g r : ℕ) (U : Op E) (hU : U ∈ unitary (Op E))
    (v : (filtration E g r).V) : ‖liftData E g r U v‖ = ‖v‖ := by
  have ha (x y : (filtration E g r).V) :
      inner ℂ (liftData E g r U x) y = inner ℂ x (liftData E g r (star U) y) :=
    Family.lift_adj (filtration E g r)
      (data_ready g r U).op (data_ready g r (star U)).op (data_adjoint g r U) x y
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),norm_sq_eq_re_inner (𝕜:=ℂ),ha,
    ← Module.End.mul_apply,← map_mul,Unitary.star_mul_self_of_mem hU,map_one,Module.End.one_apply]

theorem lift_initial (g r : ℕ) (U : Op E) (x : E) :
    liftData E g r U ((filtration E g r).incl (initial g r x)) =
      (filtration E g r).incl (initial g r (U x)) := by
  have he := (filtration E g r).lift_incl (data_ready g r U).op (initial g r x)
  refine he.trans ?_
  rfl

def seedData (g r : ℕ) (U : Fin n → Op E) :
    Module.End ℂ (Multi (Fin n) (filtration E g r).V) where
  toFun x := WithLp.toLp 2 (fun z => liftData E g r (U z) (x z))
  map_add' x y := by ext z; simp
  map_smul' c x := by ext z; simp

theorem seedData_norm (g r : ℕ) (U : Fin n → Op E) (hU : ∀ z, U z ∈ unitary (Op E))
    (x : Multi (Fin n) (filtration E g r).V) : ‖seedData g r U x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun z _ => congrArg (· ^ 2) (lift_norm g r _ (hU z) (x z))

def dressed (k l : ℕ) (h : j ≤ g*r) (D : Haar.Design (g*r)) (z : Fin D.n) :
    Op (States k l g r) :=
  let B := HaarPair.basisChange k l true (D.U z)
  B * parity k l (g*r) (inside h) * star B

theorem basis_unitary (k l : ℕ) (D : Haar.Design (g*r)) (z : Fin D.n) :
    HaarPair.basisChange k l true (D.U z) ∈ unitary (Op (States k l g r)) :=
  unitary_of_inner _ (HaarPair.basisChange_inner true (D.U z))

theorem dressed_unitary (k l : ℕ) (h : j ≤ g*r) (D : Haar.Design (g*r)) (z : Fin D.n) :
    dressed k l h D z ∈ unitary (Op (States k l g r)) :=
  (unitary _).mul_mem ((unitary _).mul_mem (basis_unitary (g:=g) (r:=r) k l D z)
    (parity_unitary k l (g*r) (inside h))) (Unitary.star_mem (basis_unitary (g:=g) (r:=r) k l D z))

theorem dressed_apply (h : j ≤ g*r) (D : Haar.Design (g*r)) (z : Fin D.n) (v : States k l g r) :
    dressed k l h D z (HaarPair.basisChange k l true (D.U z) v) =
      HaarPair.basisChange k l true (D.U z) (parity k l (g*r) (inside h) v) := by
  let B := HaarPair.basisChange k l true (D.U z)
  have hi : star B (B v) = v := DFunLike.congr_fun
    (Unitary.star_mul_self_of_mem (basis_unitary (g:=g) (r:=r) k l D z)) v
  change B (parity k l (g*r) (inside h) (star B (B v))) = _
  rw [hi]

def seedParity (k l : ℕ) (h : j ≤ g*r) (D : Haar.Design (g*r)) :
    Module.End ℂ (PaddedPhysical.Space k l g r D.n) :=
  seedData g r (dressed (g:=g) (r:=r) k l h D)

theorem seedParity_norm (h : j ≤ g*r) (D : Haar.Design (g*r))
    (v : PaddedPhysical.Space k l g r D.n) : ‖seedParity k l h D v‖ = ‖v‖ :=
  seedData_norm g r _ (dressed_unitary (g:=g) (r:=r) k l h D) v

theorem seedParity_prepare (h : j ≤ g*r) (D : Haar.Design (g*r)) (v : States k l g r) :
    seedParity k l h D (PaddedPhysical.preparation k l g r true D v) =
      PaddedPhysical.preparation k l g r true D (parity k l (g*r) (inside h) v) := by
  apply PiLp.ext
  intro z
  change liftData (States k l g r) g r (dressed k l h D z)
    ((filtration (States k l g r) g r).incl (OpenProduct.physical true D v z)) =
    (filtration (States k l g r) g r).incl (OpenProduct.physical true D (parity k l (g*r) (inside h) v) z)
  rw [OpenProduct.physical,OpenProduct.physical,lift_initial,dressed_apply,retained,retained,map_smul]

end FourierSchur.OriginalAlphabet

end
end
