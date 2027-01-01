import FourierSchur.SparsePulses.Resources
import FourierSchur.CircuitPrimitives.PulseCompactPhysical
import FourierSchur.Hecke.InitialState
import FourierSchur.Interactions.ShareNarrow
import FourierSchur.AlphabetCircuits.HotControl
import FourierSchur.MainResults.TransformDefinitions
import FourierSchur.HarmonicAnalysis.PulseGridBoxes
import FourierSchur.AlphabetCircuits.Generators
import FourierSchur.Recursion.RecursionNodeGlobalCircuit
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.CircuitPrimitives.SmallUniformBlockAddress
import FourierSchur.Recursion.RecursionNodeBatch
set_option Elab.async true

-- Pulse Sparse Place Program
section

/-! # A row sweep uses the same scratch and the same elementary controlled gates -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model BitCircuit PulseRoutePlace
open PulseCompact (defect beside)
open NandCompiler (ket)
variable {m M : ℕ}
variable {E S V A R : Type} [Encoding E] [Encoding S] [Encoding V] [Encoding A] [Encoding R]

theorem run_ket (t : Fin m) (h : width (S × R) ≤ M) (U : Circuit M) (D : Circuit (M+1))
    (hd : Controls U D) (e : Flags E m) (f : Fin m → S) (x : Payload V A R m) :
    let v := ReachPad (Nat.le_add_right _ (M-width (S × R))) (ket (code ((e,f),x)))
    run (atSlot E S V A R t h D) v =
      if e.1 t then run (placed (Flags E m) S V A R t h U) v else v := by
  have he := slot_run E S V A R t h U D hd (label t e f) (ket (code (table t (f t) x)))
  dsimp only at he
  rw [embed_ket] at he
  exact he

theorem active_error (t : Fin m) (h : width (S × R) ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (z : Front (Flags E m) S t) (hz : z.1.1 t = true)
    (x y : Space (width (Table S V A R t))) :
    ‖defect (atSlot E S V A R t h D) (Nat.le_add_right _ _)
      (embed (Flags E m) S V A R t z x) (embed (Flags E m) S V A R t z y)‖ =
      ‖defect (beside (width (Idle V A R t)) U)
        (Nat.add_le_add_left h (width (Idle V A R t))) x y‖ := by
  have hh := slot_run E S V A R t h U D hd z x
  dsimp only at hh
  rw [if_pos hz] at hh
  rw [defect,hh]
  exact embed_error _ _ _ _ _ t h U z x y

variable (E S V A R : Type) [Encoding E] [Encoding S] [Encoding V] [Encoding A] [Encoding R]

def sweep (h : width (S × R) ≤ M) (D : Circuit (M+1)) (ts : List (Fin m)) :=
  ts.flatMap (fun t => atSlot E S V A R t h D)

theorem sweep_length (h : width (S × R) ≤ M) (D : Circuit (M+1)) (ts : List (Fin m)) :
    (sweep E S V A R h D ts).length = ts.length * D.length := by
  induction ts with
  | nil => simp [sweep]
  | cons t ts ih =>
    rw [sweep,List.flatMap_cons,List.length_append,atSlot_length]
    rw [sweep] at ih
    rw [ih,List.length_cons,Nat.add_mul,one_mul,Nat.add_comm]

theorem bypass (h : width (S × R) ≤ M) (U : Circuit M) (D : Circuit (M+1)) (hd : Controls U D)
    (ts : List (Fin m)) (e : Flags E m) (f : Fin m → S) (x : Payload V A R m)
    (off : ∀ t ∈ ts, e.1 t = false) :
    let v := ReachPad (Nat.le_add_right _ (M-width (S × R))) (ket (code ((e,f),x)))
    run (sweep E S V A R h D ts) v = v := by
  intro v
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have ho := run_ket t h U D hd e f x
    dsimp only at ho
    rw [off t List.mem_cons_self,if_neg (by decide)] at ho
    rw [sweep,List.flatMap_cons,run_append]
    change run (sweep E S V A R h D ts) (run (atSlot E S V A R t h D) v) = v
    rw [show run (atSlot E S V A R t h D) v = v from ho]
    exact ih (fun u hu => off u (List.mem_cons_of_mem t hu))

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Word Encoding
section

/-! # The full two-word action in the routed basis -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseCompact
open Model BitCircuit NandCompiler DigitalPulse SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Tableaux (Word)
open Finset
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l n m u b g r K κ τ : ℕ}

theorem wireLeft_word (hr : 2*r ≤ b) (hb : 2 ≤ b) (hk : k ≤ K)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (t : ℝ) (z : Axis g r → ZMod (2^κ)) (v : States k l g r) :
    wireLeft (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y t z v =
      ∑ w, (routeBasis k l (chosen r hg dual y) v).val w •
        ket (groupBits hr hb hk a dual y (clockWord τ t) z w) := by
  rw [← group_word]
  unfold wireLeft
  congr 1

theorem wireRight_word (hr : 2*r ≤ b) (hb : 2 ≤ b) (hk : l ≤ K)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (t : ℝ) (z : Axis g r → ZMod (2^κ)) (v : States k l g r) :
    wireRight (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y t z v =
      ∑ w : PairWords l k g r, (routeBasis k l (chosen r hg dual y) v).val w.swap •
        ket (groupBits hr hb hk a dual y (clockWord τ t) z w) := by
  rw [← group_word hr hb hk a dual y (clockWord τ t) z
    (fun w : PairWords l k g r => (routeBasis k l (chosen r hg dual y) v).val w.swap)]
  unfold wireRight
  congr 1

end FourierSchur.PulseCompact

end
end

-- Pulse Word Conjugate
section

/-! # Exact reversible conjugation, including the padding and every output wire -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.PulseCompact
open Model BitCircuit NandCompiler DigitalPulse SmallCycleControl DigitalPulse.Arithmetic
open Finset
open scoped Classical Matrix
variable {X I : Type} {n m N B : ℕ}

theorem exact_conjugate {x : X → Space n} {y : X → Space m}
    (pre : Reach x y B) (U : Circuit N) (h : m ≤ N) :
    ∃ M, ∃ e : n ≤ M, ∃ V : Circuit M, V.length ≤ 2*B + U.length ∧
      ∀ i j, ‖defect V e (x i) (x j)‖ = ‖defect U h (y i) (y j)‖ := by
  obtain ⟨W,hx,hy,_,_,c,hc,he⟩ := pre
  have hw : W ≤ max W N := le_max_left _ _
  have hu : N ≤ max W N := le_max_right _ _
  obtain ⟨p,hp,ep⟩ := ReachPad_place hw c
  obtain ⟨q,hq,eq⟩ := ReachPad_place hu U
  refine ⟨max W N,hx.trans hw,p ++ q ++ dagger p,?_,?_⟩
  · rw [append_cost,append_cost,dagger_cost,hp,hq]
    omega
  have hprep (i) : run p (ReachPad (hx.trans hw) (x i)) = ReachPad (h.trans hu) (y i) := by
    rw [← ReachPad_comp hx hw,ep,he,ReachPad_comp hy hw]
  intro i j
  rw [defect,defect,run_append,run_append,run_dagger,
    ← (run p).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,hprep,hprep,
    ← ReachPad_comp h hu,eq,← ReachPad_comp h hu,← map_sub,LinearIsometry.norm_map]

theorem sum_reach [Fintype I] {x : X → I → Bits n} {y : X → I → Bits m}
    (pre : Reach (fun i : X × I => ket (x i.1 i.2)) (fun i => ket (y i.1 i.2)) B) :
    Reach (fun i : X × (I → ℂ) => ∑ j, i.2 j • ket (x i.1 j))
      (fun i => ∑ j, i.2 j • ket (y i.1 j)) B := by
  obtain ⟨W,hx,hy,h₁,h₂,c,hc,he⟩ := pre
  refine ⟨W,hx,hy,h₁,h₂,c,hc,?_⟩
  intro i
  rw [map_sum,map_sum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul,map_smul,map_smul,he (i.1,j)]

end FourierSchur.PulseCompact

end
end

-- Pulse Slot Cast
section

/-! # Binary resizing on the actual compacted length and letter fields -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingCircuit SmallCycleControl
open scoped Classical
variable {n m s K b d : ℕ} {X A : Type} [Encoding A]

def charge (n : ℕ) := SmallCapacity.cost (n-1)

theorem recode (hn : 0 < n) (hm : 0 < m) {src : X → A}
    {u : X → Fin n} {v : X → Fin m} (h : From src u s) (hv : ∀ i, (u i).val = (v i).val) :
    From src v (s + charge m) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hh := h.map (SmallCapacity.resize_cost n m)
  have e : (fun i => SmallCapacity.resize m (u i)) = v :=
    funext fun i => SmallCapacity.resize_val _ _ (hv i)
  rw [e] at hh
  exact hh

theorem body (hn : 0 < n) (hm : 0 < m) {src : X → A}
    {u : X → (Fin d → Fin n)} {v : X → (Fin d → Fin m)} (h : From src u 0)
    (hv : ∀ i j, (u i j).val = (v i j).val) :
    From src v (d * charge m) := by
  apply From.tab
  intro j
  simpa only [zero_add] using recode hn hm (v:=fun i => v i j) (h.get j) (fun i => hv i j)

def testCost (K b : ℕ) := 2+(4*Nat.clog 2 (K+b^2+1)+5)

theorem large {src : X → A} {u : X → Digit (K+b^2)} (h : From src u s) :
    From src (fun i => decide (b^2 < (u i).val)) (s + testCost K b) := by
  let c : Digit (K+b^2) := ⟨b^2,by omega⟩
  have e := (h.pair (LabelRankBits.const src c)).map
    (show HasCost (fun z : Digit (K+b^2) × Digit (K+b^2) => decide (z.2 < z.1)) _
      from fin_compare _)
  rw [Nat.add_assoc s 2] at e
  exact e

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Program
section

/-! # A single design and subdivision rule for Proposition 7.1

All constants depend only on the accuracy exponent, the width-growth
exponent and the one fixed library. All sizes and the design are now
specified by the original parameters. This is the continuous evolution
result, prior to digitizing the oscillator pulses.
-/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open HaarLoops HaarDynamics HaarFinalParam FockUnitary PaddedPhysical
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {g r k l j L K d : ℕ} {A a C : ℝ}

def growth (C : ℝ) : ℝ := max C (power countPower : ℝ)

def designThreshold (G : PairLibrary) (A C : ℝ) :=
  let a := growth C
  max 240 (max (G.count+1) (max G.constant (max ⌈80*(a+1)+1⌉₊
    (max ((2*(countPower+4+smallPower (A+1+1+1) (a+1)*4))^2) ((2*bill A a)^2)))))

theorem threshold_bounds {G : PairLibrary} (h : designThreshold G A C ≤ L) :
    let a := growth C
    240 ≤ L ∧ G.count+1 ≤ L ∧ G.constant ≤ L ∧ 80*(a+1)+1 ≤ L ∧
      (2*(countPower+4+smallPower (A+1+1+1) (a+1)*4))^2 ≤ L ∧
      (2*bill A a)^2 ≤ L := by
  unfold designThreshold at h
  simpa only [max_le_iff,Nat.ceil_le] using h

theorem threshold_start {G : PairLibrary} (h : designThreshold G A C ≤ L) : 240 ≤ L :=
  (threshold_bounds h).1

theorem growth_bound (hs : (d:ℝ) ≤ Real.exp (C*L)) :
    (d:ℝ) ≤ Real.exp (growth C*L) :=
  hs.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _)))

theorem groupCount_nonzero (K b : ℕ) : NeZero (Moments.groupCount K b) :=
  ⟨by unfold Moments.groupCount; positivity⟩

theorem groupSize_nonzero (K b : ℕ) : NeZero (Moments.groupSize K b) :=
  ⟨by unfold Moments.groupSize; positivity⟩

theorem canonical_walk {I : Type*}
    (h : designThreshold fixedLibrary A C ≤ L) (hj : j ≤ d) (dual : Bool)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (C*L))
    (hk : k ≤ K) (hk' : l ≤ K)
    (x : I → ℝ) (hx : ∀ i, |x i| ≤ 1) (v : I → HaarPair.Space k l j d)
    (hn : HasSum (fun i => ‖v i‖^2) 1) :
    let b := bits L countPower d
    let g := Moments.groupCount K b
    let r := Moments.groupSize K b
    letI : NeZero g := groupCount_nonzero K b
    letI : NeZero r := groupSize_nonzero K b
    let D := fixedLibrary.sampler (d:=d) (L:=L) (Moments.group_partition K b)
      (threshold_start h) (growth C)
    let hw : d ≤ g*r := width_le (K:=K) (L:=L) (d:=d) rfl rfl
    let e := input k l g r D hj hw
    let R := fun i => simulate k l L A (growth C)
      (chosen_count (K:=K) (L:=L) (D:=d) (c:=countPower) (g:=g) rfl) (hj.trans hw) dual D
      (x i*((g*r:ℕ):ℝ)/d)
    let err := fun i => ‖R i (e (v i)) -
      e (QueryPrecision.evolution (interaction k l j d dual) d (x i) (v i))‖
    (Summable fun i => err i ^ 2) ∧ Real.sqrt (∑' i, err i ^ 2) ≤ Real.exp (-A*L) := by
  intro b g r
  let : NeZero g := groupCount_nonzero K b
  let : NeZero r := groupSize_nonzero K b
  obtain ⟨hL,_,_,hl,he,he'⟩ := threshold_bounds h
  exact continuous_walk (k:=k) (l:=l) (g:=g) (r:=r) (A:=A) (a:=growth C)
    (I:=I) (K:=K) (d:=d) (L:=L) fixedLibrary rfl rfl hj dual hL (le_max_right ..)
    hl hd (growth_bound hs) hk hk' he he' x hx v hn

end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Blank
section

/-! # The inactive slot is exactly the all-zero physical string -/
set_option autoImplicit false
set_option maxHeartbeats 440000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit NandCompiler DigitalPulse SmallCycleControl DigitalPulse.Arithmetic
open scoped Classical

class Blank (A : Type) [Encoding A] where
  val : A
  exact_code : code val = zeros (width A)

instance : Blank Bool := ⟨false,rfl⟩

theorem blank_word (n : ℕ) : code (0 : BitVec n) = zeros (width (BitVec n)) := by funext i; change (0 : BitVec n).getLsbD i.val = false; simp

instance (n : ℕ) : Blank (BitVec n) :=
  ⟨0,blank_word n⟩

theorem blank_index (n : ℕ) [NeZero n] : code (0 : Fin n) = zeros (width (Fin n)) := by funext i; rw [LabelRankBits.code_fin]; simp [zeros]

instance (n : ℕ) [NeZero n] : Blank (Fin n) :=
  ⟨0,blank_index n⟩

theorem blank_pair (A B : Type) [Encoding A] [Encoding B] [Blank A] [Blank B] : code (Blank.val (A:=A),Blank.val (A:=B)) = zeros (width (A × B)) := by
    rw [GridFlagAux.code_pair,Blank.exact_code,Blank.exact_code]
    exact FlagFourier.join_zero _ _

instance {A B : Type} [Encoding A] [Encoding B] [Blank A] [Blank B] : Blank (A × B) :=
  ⟨(Blank.val,Blank.val), blank_pair A B⟩

theorem blank_function (I A : Type) [Fintype I] [Encoding A] [Blank A] : code (fun _ : I => Blank.val (A:=A)) = zeros (width (I → A)) := by
    funext j
    change code (Blank.val (A:=A)) ((loc I (width A)).symm j).2 = false
    rw [Blank.exact_code]
    rfl

instance {I A : Type} [Fintype I] [Encoding A] [Blank A] : Blank (I → A) :=
  ⟨(fun _ => Blank.val),blank_function I A⟩

abbrev Load (r b κ τ : ℕ) := Input r κ τ × Digit (b^2) × Tableaux.Word (b^2) b

theorem blank_room {b : ℕ} (hb : 2 ≤ b) : b ≠ 0 := by omega

def blank {r κ τ : ℕ} {b : ℕ} (hb : 2 ≤ b) : Load r b κ τ :=
  letI : NeZero b := ⟨blank_room hb⟩
  Blank.val

theorem blank_code {r κ τ b : ℕ} (hb : 2 ≤ b) :
    code (blank (r:=r) (κ:=κ) (τ:=τ) hb) = zeros (PulseCompact.payloadWidth r b κ τ) := by
  let : NeZero b := ⟨blank_room hb⟩
  exact Blank.exact_code (A:=Load r b κ τ)

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Design Pulses
section

/-! # Exact admissibility and prefix moments at every original-alphabet call

The outer contraction formula only makes calls in the padded time
interval. The same sampler works throughout that interval, for every
prefix and for both tests of (7.8).
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open HaarLoops HaarDynamics HaarFinalParam FockUnitary PaddedPhysical GridSymbol
open FourierSchur.Pulse
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {g r k l j L K d s : ℕ} {A a C x y : ℝ}

theorem call_time (hL : 240 ≤ L) (hd : 1 ≤ d) (e : s = 2^bits L countPower d)
    (hx : |x| ≤ 1) (A a : ℝ) :
    let y := x*s/d
    |y| ≤ (s:ℝ)/d ∧
    (sequence L (A+1) (a+1) y).length ≤ L^bill A a ∧
    ∀ p ∈ sequence L (A+1) (a+1) y, |p.2| ≤ (s:ℝ)/d := by
  intro y
  have hy := PaddedTime.rescale hx s d
  obtain ⟨hn,ht⟩ := sequence_cost hL hd e hy (A+1) (a+1)
  have hw : d ≤ s := by
    rw [e,bits]
    exact (le_max_left d _).trans (Nat.le_pow_clog (by decide : 1 < 2) _)
  exact ⟨hy,hn,fun p hp => (ht p hp).trans
    ((one_le_div (by exact_mod_cast hd : (0:ℝ) < d)).mpr (by exact_mod_cast hw))⟩

theorem pulse_time (hL : 240 ≤ L) (hd : 1 ≤ d) (e : s = 2^bits L countPower d)
    (hy : |y| ≤ (s:ℝ)/d) (dual : Bool) (A a : ℝ) :
    let N := repetitions L (A+1+1) a
    let σ := PaddedTime.scale y N
    0 < N ∧
    (N:ℝ)*((if y < 0 then (-1:ℝ) else 1)*σ^4) = y ∧
    ∀ i : ℕ, ((schedule L dual y).take i).length ≤ L^countPower ∧
      |σ| * charge id ((schedule L dual y).take i) ≤ HaarFinalParam.duration L countPower := by
  intro N σ
  obtain ⟨hN,h⟩ := PaddedTime.fixed_subdivision hL hd e (smallPower (A+1+1+1) (a+1))
  exact ⟨hN,(h y hy).2,fun i => prefix_budget hL (h y hy).1 dual y i⟩

namespace PairLibrary
variable (G : PairLibrary)

theorem sampler_tests [NeZero g] [NeZero r]
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d)) (dual : Bool)
    (h : designThreshold G A C ≤ L) (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (C*L))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (ψ : States k l g r) (hψ : ‖ψ‖ = 1)
    (hy : |y| ≤ ((g*r:ℕ):ℝ)/d) (i : ℕ) (q : PulseChoice) :
    let a := growth C
    let D := G.sampler (size_eq hg hr) (threshold_start h) a
    let op := chosen r (chosen_count hg) dual
    let σ := PaddedTime.scale y (repetitions L (A+1+1) a)
    let v := Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n op) ((schedule L dual y).take i) σ
      (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ)
    let Z := (HaarPulse.Pulse.family k l g r).lift.mapMatrix (HaarExpand.zMatrix k l (op q))
    let T := (HaarPulse.Pulse.family k l g r).lift.mapMatrix (HaarExpand.tMatrix k l (op q))
    let M := Real.exp ((4*(a+1))*L) * ((L:ℝ)^(degree countPower))^L
    ‖diag (Fin D.n) (Z^(2*L)).trace v‖ ≤ M ∧ ‖diag (Fin D.n) (T^(2*L)).trace v‖ ≤ M := by
  intro a D
  obtain ⟨hL,_,_,hl,_,_⟩ := threshold_bounds h
  have ha : (power countPower:ℝ) ≤ a := le_max_right ..
  obtain ⟨hm,hs',_⟩ := chosen_regime hL ha (growth_bound hs) hg hr
  have hσ := PaddedTime.scale_bound hL hd (size_eq hg hr) hy (smallPower (A+1+1+1) (a+1))
  exact schedule_tests (k:=k) (l:=l) (g:=g) (r:=r) (A:=A+1+1+1) (a:=a+1)
    (chosen_count hg) dual y D ψ hL (by linarith) hl hm hs'
    (coefficient_lower a) (G.sampler_good (size_eq hg hr) hL a)
    hk hk' hψ hσ i q

end PairLibrary
end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Fields
section

/-! # A physical row of the routing table and the fields of the guarded call -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingCircuit DigitalPulse.Arithmetic SmallCycleControl
open Tableaux (Word)
open scoped Classical
variable {K d u b r κ τ : ℕ}

structure Row (K d r κ τ : ℕ) where
  n : ℕ
  hn : n ≤ K
  hd : n < d
  letters : Word n (2*r)
  control : Input r κ τ

abbrev Raw (d u r b κ τ : ℕ) := Input r κ τ × Fin d × Word (b^2) u
abbrev Out (K r b κ τ : ℕ) := Input r κ τ × (Digit (K+b^2) × Bool) × Load r b κ τ

namespace Row
variable (x : Row K d r κ τ)

def big (b : ℕ) : Digit (K+b^2) := ⟨x.n,by have := x.hn; omega⟩

def small (b : ℕ) : Digit (b^2) := SmallCapacity.resize (b^2) (x.big b)

theorem small_eq (h : x.n ≤ b^2) : x.small b = (⟨x.n,by omega⟩ : Digit (b^2)) :=
  SmallCapacity.resize_val _ _ rfl

def digits (b : ℕ) (hu : 2*r ≤ u) (hu' : 0 < u) : Word (b^2) u :=
  fun j => if h : x.n ≤ b^2 ∧ j.val < x.n then Fin.castLEEmb hu (x.letters ⟨j.val,h.2⟩)
    else ⟨0,hu'⟩

theorem digits_val (b : ℕ) (hu : 2*r ≤ u) (hu' : 0 < u) (j : Fin (b^2)) :
    (x.digits b hu hu' j).val =
      if h : x.n ≤ b^2 ∧ j.val < x.n then (x.letters ⟨j.val,h.2⟩).val else 0 := by
  unfold digits
  split <;> rfl

def src (b : ℕ) (hu : 2*r ≤ u) (hu' : 0 < u) : Raw d u r b κ τ :=
  (x.control,⟨x.n,x.hd⟩,x.digits b hu hu')

def load (hr : 2*r ≤ b) (hb : 2 ≤ b) : Load r b κ τ :=
  if b^2 < x.n then blank hb else (x.control,x.small b,x.digits b hr (by omega))

def dst (hr : 2*r ≤ b) (hb : 2 ≤ b) : Out K r b κ τ :=
  (x.control,(x.big b,false),x.load hr hb)

theorem load_val (hr : 2*r ≤ b) (hb : 2 ≤ b) (j : Fin (b^2)) :
    ((x.load hr hb).2.2 j).val = (x.digits b hr (by omega) j).val := by
  by_cases h : b^2 < x.n
  · rw [load,if_pos h,digits_val,dif_neg (by omega)]
    rfl
  rw [load,if_neg h]

theorem digits_word (hr : 2*r ≤ b) (hb : 2 ≤ b) (hn : x.n ≤ b^2) :
    x.digits b hr (by omega) =
      SchurFront.zeroWord hb (n:=b^2) ⟨x.n,by omega⟩ (Fin.castLEEmb hr ∘ x.letters) := by
  funext j
  apply Fin.ext
  rw [digits_val,SchurFront.zeroWord]
  simp only [hn,true_and]
  split <;> rfl

end Row
end FourierSchur.PulseSlot

end
end

-- Original Alphabet Digital Cost
section

/-! # Counts of the actual seed, basis, parity and inverse circuits

The common seed is written once and uncomputed once. The number of
conjugated parity gates is bounded by twice the number of outer calls.
These counts exclude the individual oscillator pulse implementations.
-/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model HaarFinalParam
open PaddedPhysical (countPower)
open HaarPair (PairSpace)
open scoped Classical
variable {b k l s j g r L K d : ℕ} {A a C x : ℝ}

def parityOverhead (L : ℕ) (A : ℝ) :=
  (L^2+1)*(4*(L^2+1)^4) + 2*designOverhead L A

def digitalOverhead (L : ℕ) (A C : ℝ) :=
  2*designOverhead L A + 2*L^bill A (growth C)*parityOverhead L A

theorem parity_bound (hk : k ≤ K) (hb : b ≤ L^2) :
    parityCost k b ≤ K*((L^2+1)*(4*(L^2+1)^4)) := by
  have hi := Nat.add_le_add_right hb 1
  exact Nat.mul_le_mul hk (Nat.mul_le_mul hi (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)))

theorem total_digital_bound {m n t : ℕ} (hc : n ≤ K*designOverhead L A)
    (hp : m ≤ K*parityOverhead L A) (ht : t ≤ L^bill A (growth C)) :
    n+n+2*t*m ≤ K*digitalOverhead L A C := by
  refine (Nat.add_le_add (Nat.add_le_add hc hc)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 ht) hp)).trans ?_
  unfold digitalOverhead
  exact le_of_eq (by ring)

namespace PairLibrary
variable (G : PairLibrary)

theorem digital_actions (dual : Bool)
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d)) (hj : j ≤ d) (hj0 : 1 ≤ j)
    (h : designThreshold G A C ≤ L) (hs : (d:ℝ) ≤ Real.exp (C*L))
    (hK : 1 ≤ K) (hk : k ≤ K) (hk' : l ≤ K) :
    let a := growth C
    let b := bits L countPower d
    let e := size_eq hg hr
    let hi := hj.trans (width_le hg hr)
    let n := G.length L d a
    let u := G.choices b
    let q := seedPrecision L n A
    let key := G.seedBits e (threshold_start h) a q
    let D := G.sampler e (threshold_start h) a
    ∃ c p : Circuit (dataSize k l b+seedWidth n u q),
      (∀ v : PairSpace k l (g*r),
        let x := clean _ (seedWidth n u q) (pairEncode k l e v.val)
        let y := packets e key (seededData dual D v)
        ‖run c x - y‖ ≤ ‖v‖ * Real.exp (-(A+2)*L) ∧
        ‖run (dagger c) y - x‖ ≤ ‖v‖ * Real.exp (-(A+2)*L)) ∧
      (∀ v : Fin D.n → PairSpace k l (g*r), run p (packets e key v) =
        packets e key (fun z => dressed (g:=g) (r:=r) k l hi D z (v z))) ∧
      ∀ x : ℝ, |x| ≤ 1 →
        let y := x*((g*r:ℕ):ℝ)/d
        let m := if dual then (sequence L (A+1) (a+1) y).length else 0
        c.length + (dagger c).length + 2*m*p.length ≤ K*digitalOverhead L A C := by
  intro a b e hi n u q key D
  obtain ⟨hL,hm,hR,hl,_,_⟩ := threshold_bounds h
  have ha : (power countPower:ℝ) ≤ a := le_max_right ..
  obtain ⟨c,hc,_,he⟩ := G.prepare_input k l dual e hL a A
  obtain ⟨p,hp,hP⟩ := G.dressed_circuit (g:=g) (r:=r) k l e hi hj0 hL a q
  have ht := G.inputCost_bound hK hk hk' hL ha hl (growth_bound hs) hm hR A
  have hpc : p.length ≤ K*parityOverhead L A := by
    refine hp.trans ?_
    rw [parityOverhead,mul_add,mul_left_comm K 2]
    refine Nat.add_le_add (parity_bound hk (bits_upper hL ha hl (growth_bound hs))) ?_
    exact Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans ht)
  refine ⟨c,p,he,hP,?_⟩
  intro x hx y m
  have hm' : m ≤ L^bill A (growth C) := by
    unfold m
    split
    · exact (call_time hL (hj0.trans hj) e hx A a).2.1
    · exact Nat.zero_le _
  rw [dagger_cost]
  exact total_digital_bound (hc.trans ht) hpc hm'

end PairLibrary
end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Circuit
section

/-! # Cleaning the row in both directions with a single shared overflow test -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingCircuit DigitalPulse.Arithmetic SmallCycleControl NandCompiler
open scoped Classical
variable {K d u b r κ τ : ℕ}

def enter (K r b κ τ : ℕ) := 3*charge (K+b^2+1) + testCost K b + SmallCapacity.cost (b^2) +
  b^2*charge b + width (Load r b κ τ)*3 + 4

def leave (d u b : ℕ) := charge d + b^2*charge u

def price (K d u r b κ τ : ℕ) := 192*(enter K r b κ τ+leave d u b) +
  3*(width (Raw d u r b κ τ)+width (Out K r b κ τ))

theorem forward (hd : 0 < d) (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    From (fun x : Row K d r κ τ => x.src b hu hp) (fun x => x.dst hr hb)
      (enter K r b κ τ) := by
  let f := fun x : Row K d r κ τ => x.src b hu hp
  have h := From.self f
  have hn := recode hd (Nat.succ_pos (K+b^2)) (v:=fun x => x.big b) h.snd.fst (fun _ => rfl)
  have hw := body hp (show 0 < b by omega) (v:=fun x : Row K d r κ τ => x.digits b hr (by omega))
    h.snd.snd (fun x j => by change (x.digits b hu hp j).val = _; rw [Row.digits_val,Row.digits_val])
  have hs := hn.map (SmallCapacity.resize_cost _ (b^2))
  have he := (large (K:=K) (b:=b) hn).pair ((LabelRankBits.const f
    (blank (r:=r) (κ:=κ) (τ:=τ) hb)).pair (h.fst.pair (hs.pair hw)))
  have hl := he.map (RoutingCircuit.select (Load r b κ τ))
  simp only [decide_eq_true_eq] at hl
  exact (h.fst.pair ((hn.pair (LabelRankBits.const f false)).pair hl)).weaken (t:=enter K r b κ τ) (by unfold enter; simp only [Nat.succ_eq_add_one]; omega)

theorem backward (hd : 0 < d) (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    From (fun x : Row K d r κ τ => x.dst hr hb) (fun x => x.src b hu hp)
      (leave d u b) := by
  let f := fun x : Row K d r κ τ => x.dst hr hb
  have h := From.self f
  have hn := recode (Nat.succ_pos (K+b^2)) hd (v:=fun x => (⟨x.n,x.hd⟩ : Fin d))
    h.snd.fst.fst (fun _ => rfl)
  have hw := body (show 0 < b by omega) hp (v:=fun x : Row K d r κ τ => x.digits b hu hp)
    h.snd.snd.snd.snd (fun x j => by
      change ((x.load hr hb).2.2 j).val = _
      rw [Row.load_val,Row.digits_val,Row.digits_val])
  exact (h.fst.pair (hn.pair hw)).weaken (by unfold leave; omega)

theorem shared (hd : 0 < d) (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    Reach (fun x : Row K d r κ τ => ket (code (x.src b hu hp)))
      (fun x => ket (code (x.dst hr hb))) (price K d u r b κ τ) :=
  Reach.of_from (forward hd hu hp hr hb) (backward hd hu hp hr hb)

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Digital Polynomial
section

/-! # One natural polynomial for the digital overhead of the seed and parity

The degree and all coefficients are fixed before choosing any sizes,
original alphabet, input time or reference system.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.OriginalAlphabet
open PaddedPhysical (countPower)
open Polynomial

def precisionRule (m j : ℕ) : Polynomial ℕ := X^3 + X^m + C j * X

def designRule (m j : ℕ) : Polynomial ℕ :=
  let p := precisionRule m j
  X^m*(C 19*p+1) + C (10^50)*X^m*(p+1)^20 + C 2*(X^m*(X^3*(C 18*(C 19*p+1+C 2)^4)))

def digitalRule (m j n : ℕ) : Polynomial ℕ :=
  let p := designRule m j
  C 2*p + C 2*X^n*((X^2+1)*(C 4*(X^2+1)^4)+C 2*p)

def digitalPolynomial (A a : ℝ) : Polynomial ℕ :=
  digitalRule (seedPower countPower) ⌈A+2⌉₊ (bill A (growth a))

theorem digitalRule_eval (m j n L : ℕ) :
    (digitalRule m j n).eval L =
      let p := L^3+L^m+j*L
      let d := L^m*(19*p+1) + 10^50*L^m*(p+1)^20 + 2*(L^m*(L^3*(18*(19*p+1+2)^4)))
      2*d + 2*L^n*((L^2+1)*(4*(L^2+1)^4)+2*d) := by
  simp only [digitalRule,designRule,precisionRule,eval_add,eval_pow,eval_X,eval_mul,
    eval_C,eval_one]

theorem digitalPolynomial_eval (A a : ℝ) (L : ℕ) :
    (digitalPolynomial A a).eval L = digitalOverhead L A a :=
  digitalRule_eval (seedPower countPower) ⌈A+2⌉₊ (bill A (growth a)) L

end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Packet
section

/-! # Column-by-column comparison with the physical packet, also on overflow -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingCircuit DigitalPulse.Arithmetic SmallCycleControl NandCompiler
open PulseCompact
open Tableaux (Word)
open scoped Classical
variable {K d u b r n κ τ : ℕ}

def active (hr : 2*r ≤ b) (hb : 2 ≤ b) (hn : n ≤ K) (R : Input r κ τ)
    (x : Word n (2*r)) : Bits (totalWidth K r b κ τ) :=
  if h : n ≤ b^2 then inletBits K hr hb h R x else
    concat (off (k:=K+b^2) ⟨n,by omega⟩) (zeros (payloadWidth r b κ τ))

theorem full_code (x : Row K d r κ τ) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    code (x.dst hr hb) = concat (code x.control) (active hr hb x.hn x.control x.letters) := by
  rw [Row.dst,GridFlagAux.code_pair,GridFlagAux.code_pair,Row.load,active]
  by_cases h : x.n ≤ b^2
  · rw [if_neg (not_lt.mpr h),dif_pos h,Row.small_eq x h,Row.digits_word _ _ _ h,
      GridFlagAux.code_pair,GridFlagAux.code_pair]
    rfl
  rw [if_pos (lt_of_not_ge h),dif_neg h,blank_code]
  rfl

theorem full_ket (x : Row K d r κ τ) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    ket (code (x.dst hr hb)) =
      tagged (code x.control) (ket (active hr hb x.hn x.control x.letters)) := by
  rw [full_code,concat_ket]

def branch (b : ℕ) (v : Word n (2*r) → ℂ) (i : Option (Word n (2*r))) (z : Word n (2*r)) : ℂ :=
  if n ≤ b^2 then (if i = none then v z else 0) else (if i = some z then v z else 0)

theorem branch_packet (hr : 2*r ≤ b) (hb : 2 ≤ b) (hn : n ≤ K) (R : Input r κ τ)
    (v : Word n (2*r) → ℂ) (i : Option (Word n (2*r))) :
    (∑ z, branch b v i z • ket (active hr hb hn R z)) = packetPart hr hb hn R v i := by
  by_cases h : n ≤ b^2
  · cases i <;> simp [packetPart,branch,active,h,inlet_word]
  cases i with
  | none => simp [packetPart,branch,h]
  | some w =>
    simp only [branch,if_neg h,Option.some.injEq,ite_smul,zero_smul,Finset.sum_ite_eq,
      Finset.mem_univ,if_true,packetPart,active,dif_neg h]
    rw [← concat_ket]
    exact (map_smul _ _ _).symm

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Tensor Lift
section

/-! # Physical embedding into the completed data–oscillator space

A finite family of orthogonal encoded subspaces remains orthogonal after
tensoring with the oscillators and taking Hilbert space completions.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open UniformSpace PulseCoordinate
open scoped TensorProduct InnerProductSpace Classical
variable {E F B : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]

def completed (f : E →ₗᵢ[ℂ] F) : Completion E →ₗᵢ[ℂ] Completion F :=
  let t := (Completion.toComplₗᵢ (𝕜:=ℂ)).comp f
  { (extendIso t).toLinearMap with norm_map' := extendIso_norm t }

theorem completed_coe (f : E →ₗᵢ[ℂ] F) (x : E) :
    completed f (x : Completion E) = (f x : Completion F) :=
  extendIso_coe ((Completion.toComplₗᵢ (𝕜:=ℂ)).comp f) x

theorem completed_orthogonal (f g : E →ₗᵢ[ℂ] F)
    (h : ∀ x y, ⟪f x,g y⟫_ℂ = 0) (x y : Completion E) :
    ⟪completed f x,completed g y⟫_ℂ = 0 := by
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x y => rw [completed_coe,completed_coe,Completion.inner_coe,h]

theorem tensor_orthogonal (f g : E →ₗᵢ[ℂ] F)
    (h : ∀ x y, ⟪f x,g y⟫_ℂ = 0) (x y : E ⊗[ℂ] B) :
    ⟪f.rTensor B x,g.rTensor B y⟫_ℂ = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,inner_zero_left]
  | add x y hx hy => rw [map_add,inner_add_left,hx,hy,zero_add]
  | tmul v w =>
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero,inner_zero_right]
    | add x y hx hy => rw [map_add,inner_add_right,hx,hy,zero_add]
    | tmul v' w' =>
      change ⟪f v ⊗ₜ[ℂ] w,g v' ⊗ₜ[ℂ] w'⟫_ℂ = 0
      rw [TensorProduct.inner_tmul,h,zero_mul]

variable {I : Type} [Fintype I]

def stack (f : I → E →ₗᵢ[ℂ] F) (h : ∀ i j, i ≠ j → ∀ x y, ⟪f i x,f j y⟫_ℂ = 0) :
    PiLp 2 (fun _ : I => E) →ₗᵢ[ℂ] F where
  toFun x := ∑ i, f i (x i)
  map_add' x y := by simp only [PiLp.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' c x := by simp only [PiLp.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]
  norm_map' x := by
    change ‖∑ i, f i (x i)‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    apply Complex.ofReal_injective
    have he (v : F) : (‖v‖:ℂ)^2 = ⟪v,v⟫_ℂ := (inner_self_eq_norm_sq_to_K v).symm
    rw [Complex.ofReal_pow,he,sum_inner,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum,Finset.sum_eq_single i,← he,LinearIsometry.norm_map,Complex.ofReal_pow]
    · exact fun j _ hj => h i j hj.symm _ _
    · simp

end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Gate
section

/-! # The compiled digital group gate on a row of the routing table -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingCircuit DigitalPulse.Arithmetic SmallCycleControl NandCompiler
open PulseCompact
open Tableaux (Word)
open scoped Classical
variable {K d u b r n N κ τ : ℕ}

structure Slice (K d r κ τ : ℕ) where
  n : ℕ
  hn : n ≤ K
  hd : n < d
  control : Input r κ τ
  values : Word n (2*r) → ℂ
  label : Option (Word n (2*r))

namespace Slice
variable (x : Slice K d r κ τ)

def row (z : Word x.n (2*r)) : Row K d r κ τ :=
  ⟨x.n,x.hn,x.hd,z,x.control⟩

def source (b : ℕ) (hu : 2*r ≤ u) (hp : 0 < u) : Space (width (Raw d u r b κ τ)) :=
  ∑ z, branch b x.values x.label z • ket (code ((x.row z).src b hu hp))

def target (hr : 2*r ≤ b) (hb : 2 ≤ b) :=
  packetPart hr hb x.hn x.control x.values x.label

theorem prepare (hd : 0 < d) (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    Reach (fun x : Slice K d r κ τ => x.source b hu hp)
      (fun x => tagged (code x.control) (x.target hr hb)) (price K d u r b κ τ) := by
  let P := fun t : Σ x : Slice K d r κ τ, Word x.n (2*r) => t.1.row t.2
  have hs := (shared hd hu hp hr hb).reindex P
  have hsum := hs.sum (fun x z => branch b x.values x.label z)
  have he (x : Slice K d r κ τ) :
      ∑ z, branch b x.values x.label z • ket (code ((x.row z).dst hr hb)) =
        tagged (code x.control) (x.target hr hb) := by
    rw [target,← branch_packet]
    simp only [full_ket,row,tagged,map_sum,map_smul]
  simp only [P,he] at hsum
  exact hsum

theorem gate (hd : 0 < d) (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K r b κ τ ≤ N) (U : Circuit N) :
    ∃ M, ∃ e : width (Raw d u r b κ τ) ≤ M, ∃ V : Circuit M,
      V.length ≤ 2 * price K d u r b κ τ + U.length ∧
      ∀ x y : Slice K d r κ τ, x.control = y.control →
        ‖defect V e (x.source b hu hp) (y.source b hu hp)‖ =
          ‖defect U h (x.target hr hb) (y.target hr hb)‖ := by
  let m := width (Input r κ τ)
  obtain ⟨M,e,V,hv,he⟩ := exact_conjugate (prepare hd hu hp hr hb)
    (beside m U) (Nat.add_le_add_left h m)
  rw [beside_length] at hv
  refine ⟨M,e,V,hv,?_⟩
  intro x y hxy
  rw [he,hxy]
  unfold defect beside tagged
  rw [Reach.pad_front h,Reach.pad_front h,ShuffleLift.slot_run,← map_sub,
    LinearIsometry.norm_map]

end Slice
end FourierSchur.PulseSlot

end
end

-- Original Alphabet Hybrid
section

/-! # Isometric implementation on the valid encoded sector

Complete an isometry on the invariant domain by continuity. Outside
its closed encoded sector the operation is the identity. This makes
the effect of initialization errors well-defined on the entire Hilbert
space, without requiring the errors to satisfy a promise.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open UniformSpace PulseCoordinate
open scoped InnerProductSpace
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def completeIn (j : E →ₗᵢ[ℂ] H) : Completion E →ₗᵢ[ℂ] H :=
  { (extendIso j).toLinearMap with norm_map' := extendIso_norm j }

theorem completeIn_coe (j : E →ₗᵢ[ℂ] H) (x : E) :
    completeIn j (x : Completion E) = j x := extendIso_coe j x

variable (j : E →ₗᵢ[ℂ] H)
def decodeValid : H →L[ℂ] Completion E :=
  ContinuousLinearMap.adjoint (completeIn j).toContinuousLinearMap

theorem decodeValid_inner (x : H) (y : Completion E) :
    ⟪decodeValid j x,y⟫_ℂ = ⟪x,completeIn j y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem decodeValid_encode (v : Completion E) : decodeValid j (completeIn j v) = v := by
  apply ext_inner_right ℂ
  intro y
  rw [decodeValid_inner,LinearIsometry.inner_map_map]

theorem decodeValid_in (v : E) : decodeValid j (j v) = (v : Completion E) := by
  rw [← completeIn_coe,decodeValid_encode]

theorem residual_norm (x : H) (y : Completion E) :
    ‖x - completeIn j (decodeValid j x) + completeIn j y‖^2 =
      ‖x - completeIn j (decodeValid j x)‖^2 + ‖y‖^2 := by
  have he : ⟪x - completeIn j (decodeValid j x),completeIn j y⟫_ℂ = 0 := by
    rw [inner_sub_left,LinearIsometry.inner_map_map,decodeValid_inner,sub_self]
  simp only [sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ he,
    LinearIsometry.norm_map]

def extendOn (T : E →ₗᵢ[ℂ] E) : H →ₗᵢ[ℂ] H where
  toFun x := x - completeIn j (decodeValid j x) + completeIn j (completed T (decodeValid j x))
  map_add' x y := by simp only [map_add]; abel
  map_smul' c x := by simp only [map_smul,RingHom.id_apply,smul_add,smul_sub]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have he := residual_norm j x (decodeValid j x)
    rw [sub_add_cancel] at he
    exact (residual_norm j x (completed T (decodeValid j x))).trans
      (by rw [LinearIsometry.norm_map,← he])

theorem extendOn_in (T : E →ₗᵢ[ℂ] E) (x : E) :
    extendOn j T (j x) = j (T x) := by
  change j x - completeIn j (decodeValid j (j x)) +
    completeIn j (completed T (decodeValid j (j x))) = _
  rw [decodeValid_in,completed_coe,completeIn_coe,completeIn_coe,sub_self,zero_add]

end FourierSchur.OriginalAlphabet

end
end

-- Original Alphabet Fock Circuit
section

/-! # Acting on the finite data wires with the full oscillator as spectator

Tensor extension and density give the exact digital action on the full
invariant domain, including non-vacuum oscillator states. The circuit
changes the data and seed wires only.
-/
set_option autoImplicit false
set_option maxHeartbeats 570000
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model HaarLoops HaarPulse HaarTail HaarTrace UniformSpace FockUnitary
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance 9000] HaarPulse.invariantInner
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {n g r t : ℕ}

abbrev Osc (g r : ℕ) := FockDomain.domain (Joint g r)
abbrev JointSystem (n g r : ℕ) := Completion (Domain (Space n) g r)

def runData (g r : ℕ) (c : Circuit n) : JointSystem n g r →ₗᵢ[ℂ] JointSystem n g r :=
  completed ((run c).toLinearIsometry.rTensor (Osc g r))

def includeData (g r : ℕ) (f : E →ₗᵢ[ℂ] Space n) :
    (filtration E g r).V →ₗᵢ[ℂ] JointSystem n g r :=
  (completed (f.rTensor (Osc g r))).comp (filtration E g r).space.subtypeₗᵢ

theorem completed_incl {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (F : Family E) (f : E →ₗᵢ[ℂ] Y) (x : E) :
    ((completed f).comp F.space.subtypeₗᵢ) (F.incl x) = (f x : Completion Y) := by
  change completed f (F.incl x).val = _
  rw [Family.incl_coe,completed_coe]

theorem includeData_coe (g r : ℕ) (f : E →ₗᵢ[ℂ] Space n) (x : Domain E g r) :
    includeData g r f ((filtration E g r).incl x) =
      ((f.rTensor (Osc g r) x : Domain (Space n) g r) : JointSystem n g r) := by
  rw [includeData,completed_incl]

theorem includeData_disjoint (g r : ℕ) (f h : E →ₗᵢ[ℂ] Space n)
    (hh : ∀ x y, ⟪f x,h y⟫_ℂ = 0) (x y : (filtration E g r).V) :
    ⟪includeData g r f x,includeData g r h y⟫_ℂ = 0 :=
  completed_orthogonal _ _ (tensor_orthogonal f h hh) x.val y.val

theorem includeData_action [CompleteSpace E] (c : Circuit n) (f : E →ₗᵢ[ℂ] Space n)
    (A : Op E) (hA : A ∈ unitary (Op E)) (h : ∀ v, run c (f v) = f (A v))
    (x : (filtration E g r).V) :
    runData g r c (includeData g r f x) = includeData g r f (liftData E g r A x) := by
  have hc : Continuous (liftData E g r A) :=
    (show (filtration E g r).V →ₗᵢ[ℂ] (filtration E g r).V from
      { liftData E g r A with norm_map' := lift_norm (E:=E) g r A hA }).continuous
  refine (filtration E g r).dense.induction_on (p:=fun x =>
    runData g r c (includeData g r f x) = includeData g r f (liftData E g r A x))
    x (isClosed_eq (by fun_prop) ((includeData g r f).continuous.comp hc)) ?_
  intro v
  have hl : liftData E g r A ((filtration E g r).incl v) =
      (filtration E g r).incl (dataMap E g r A v) :=
    (filtration E g r).lift_incl (data_ready g r A).op v
  rw [hl,includeData_coe,includeData_coe,runData,completed_coe]
  apply congrArg (fun w : Domain (Space n) g r => (w : JointSystem n g r))
  clear hl
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add v w hv hw => rw [map_add,map_add,map_add,map_add,hv,hw]
  | tmul v w =>
    change run c (f v) ⊗ₜ[ℂ] w = f (A v) ⊗ₜ[ℂ] w
    rw [h]

variable (g r : ℕ) (f : Fin t → E →ₗᵢ[ℂ] Space n)
    (hf : ∀ i j, i ≠ j → ∀ x y, ⟪f i x,f j y⟫_ℂ = 0)

def includeAll (hf : ∀ i j, i ≠ j → ∀ x y, ⟪f i x,f j y⟫_ℂ = 0) :
    Multi (Fin t) (filtration E g r).V →ₗᵢ[ℂ] JointSystem n g r :=
  stack (E:=(filtration E g r).V) (F:=JointSystem n g r) (I:=Fin t) (fun i => includeData g r (f i))
    (fun i j hij => includeData_disjoint g r (f i) (f j) (hf i j hij))

theorem includeAll_action [CompleteSpace E]
    (hf : ∀ i j, i ≠ j → ∀ x y, ⟪f i x,f j y⟫_ℂ = 0)
    (c : Circuit n) (A : Fin t → Op E) (hA : ∀ z, A z ∈ unitary (Op E))
    (h : ∀ z v, run c (f z v) = f z (A z v))
    (x : Multi (Fin t) (filtration E g r).V) :
    runData g r c (includeAll g r f hf x) = includeAll g r f hf (seedData g r A x) := by
  change runData g r c (∑ i, includeData g r (f i) (x i)) =
    ∑ i, includeData g r (f i) (liftData E g r (A i) (x i))
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => includeData_action c (f i) (A i) (hA i) (h i) (x i)

end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Row
section

/-! # The same input string is produced by the shared sort and the group gate -/
set_option autoImplicit false
set_option maxHeartbeats 730000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingCircuit DigitalPulse.Arithmetic SmallCycleControl NandCompiler
open PulseCompact PulseRoute RoutingRecord
open scoped Classical
variable {K k p w m b κ τ : ℕ}

theorem cap_letters (w : ℕ) : 2 * 2^w ≤ 2^(w+1) := (pow_succ' 2 w).symm.le

theorem cap_count (k m : ℕ) : k < 2^widthN (k+m) :=
  (Nat.le_add_right k m).trans_lt (room _)

def ofPacked (m : ℕ) (hk : k ≤ K) (a : Word p) (R : DigitalPulse.Arithmetic.Input (2^w) κ τ)
    (x : Packed k (letters (2^w) a)) : Row K (2^widthN (k+m)) (2^w) κ τ :=
  ⟨x.1.card,mask_le hk x.1,(mask_le le_rfl x.1).trans_lt (cap_count k m),x.2.2,R⟩

theorem bank_src (b : ℕ) (hk : k ≤ K) (a : Word p) (R : DigitalPulse.Arithmetic.Input (2^w) κ τ)
    (q : PulseSparse.Requests p m) (hq : PulseRoute.Unique q)
    (i : Fin m) (hi : q i = some a) (x : Source p w k) :
    (ofPacked m hk a R (packed a x)).src b (cap_letters w) (by positivity) =
      (R,(bank (b^2) q x).2 i) := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · exact Fin.ext (length_exact q hq x i a hi).symm
  funext j
  apply Fin.ext
  exact ((ofPacked m hk a R (packed a x)).digits_val b (cap_letters w)
    (by positivity) j).trans (bank_some q hq x i a hi j).symm

theorem dense_src (b : ℕ) (hk : k ≤ K) (a : Word p) (R : DigitalPulse.Arithmetic.Input (2^w) κ τ)
    (x : Source p w k) :
    (ofPacked (2^p) hk a R (packed a x)).src b (cap_letters w) (by positivity) =
      (R,(dense (b^2) x).2 a) :=
  bank_src b hk a R (allGroups p) (all_unique p) a rfl x

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Fock Basis
section

/-! # Exact circuit intertwining on arbitrary evolved oscillator states -/
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option synthInstance.maxHeartbeats 275000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model HaarLoops HaarPulse HaarTail HaarTrace UniformSpace FockUnitary HaarFinalParam
open PaddedPhysical (countPower)
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {b a s k l g r t j L d : ℕ}

def regIso (k l : ℕ) (e : s = 2^b) (key : Fin t → Bits a) (z : Fin t) :
    HaarPair.PairSpace k l s →ₗᵢ[ℂ] Space (dataSize k l b+a) :=
  (ShuffleLift.slot (Control.flat _ _) (key z)).comp
    ((pairEncode k l e).toLinearIsometry.comp (HaarPair.space k l (2*s) s).subtypeₗᵢ)

theorem regIso_orthogonal (k l : ℕ) (e : s = 2^b) (key : Fin t → Bits a)
    (h : Function.Injective key) (i j : Fin t) (hij : i ≠ j)
    (x y : HaarPair.PairSpace k l s) : ⟪regIso k l e key i x,regIso k l e key j y⟫_ℂ = 0 :=
  HodgeLift.orthogonal _ (h.ne hij) _ _

theorem packets_single (e : s = 2^b) (key : Fin t → Bits a)
    (z : Fin t) (v : HaarPair.PairSpace k l s) :
    packets e key (Pi.single z v) = regIso k l e key z v := by
  rw [packets,Finset.sum_eq_single z,Pi.single_eq_same]
  · rfl
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi,register,Submodule.coe_zero,map_zero,map_zero]
  · simp

def physicalEncode (k l g r : ℕ) (e : g*r = 2^b) (key : Fin t → Bits a)
    (hk : Function.Injective key) :
    PaddedPhysical.Space k l g r t →ₗᵢ[ℂ] JointSystem (dataSize k l b+a) g r :=
  includeAll g r (regIso k l e key) (regIso_orthogonal k l e key hk)

theorem packet_intertwine (e : g*r = 2^b) (key : Fin t → Bits a) (hk : Function.Injective key)
    (c : Circuit (dataSize k l b+a)) (A : Fin t → Op (States k l g r))
    (hA : ∀ z, A z ∈ unitary (Op (States k l g r)))
    (he : ∀ v : Fin t → States k l g r,
      run c (packets e key v) = packets e key (fun z => A z (v z)))
    (x : PaddedPhysical.Space k l g r t) :
    runData g r c (physicalEncode k l g r e key hk x) =
      physicalEncode k l g r e key hk (seedData g r A x) := by
  unfold physicalEncode
  apply includeAll_action
  · exact hA
  intro z v
  have hv : (fun i => A i ((Pi.single z v : Fin t → States k l g r) i)) = Pi.single z (A z v) := by
    funext i
    by_cases hi : i=z
    · subst i; rw [Pi.single_eq_same,Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hi,Pi.single_eq_of_ne hi,map_zero]
  rw [← packets_single,he,hv,packets_single]

end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Control
section

/-! # Reversibly constructing the empty flag from the measured group length -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingCircuit DigitalPulse.Arithmetic SmallCycleControl NandCompiler
open PulseCompact ShearGatesWords
open scoped Classical
variable {K k d u b r n N κ τ : ℕ}

abbrev Signals (r κ τ : ℕ) :=
  (Bool × Bool × Bool × Bool × BitVec (τ+2)) × Block r κ × Block r κ

abbrev Port (d u r b κ τ : ℕ) :=
  Signals r κ τ × Fin d × Tableaux.Word (b^2) u

def ports (x : Raw d u r b κ τ) : Port d u r b κ τ := ((x.1.1.2,x.1.2),x.2)

def supply (x : Port d u r b κ τ) : Raw d u r b κ τ :=
  (((decide (x.2.1.val=0),x.1.1),x.1.2),x.2)

theorem empty_cost (d : ℕ) :
    HasCost (fun x : Fin d => decide (x.val = 0)) (2 + (4*Nat.clog 2 d+5)) := by
  by_cases h : 1 < d
  · let c : Fin d := ⟨1,h⟩
    have hw := ((HasCost.const (Fin d) c).pair (HasCost.id _))
    have he := (show HasCost (fun z : Fin d × Fin d => decide (z.2 < z.1)) _
      from fin_compare _).comp hw
    have eq : (fun x : Fin d => decide (x.val = 0)) = fun x => decide ((x : Fin d) < c) := by
      funext x
      simp [Fin.lt_def,c]
    rw [eq]
    exact he.mono (by omega)
  have he : (fun x : Fin d => decide (x.val = 0)) = fun _ => true := by
    funext x
    simp [show x.val = 0 by omega]
  rw [he]
  exact (HasCost.const _ _).mono (by omega)

def overhead (d u r b κ τ : ℕ) := 192*(2 + (4*Nat.clog 2 d+5)) +
  3*(width (Port d u r b κ τ)+width (Raw d u r b κ τ))

theorem setup (d u r b κ τ : ℕ) :
    Reach (fun x : Port d u r b κ τ => ket (code x))
      (fun x => ket (code (supply x))) (overhead d u r b κ τ) := by
  let f := fun x : Port d u r b κ τ => x
  have h := From.self f
  have h₀ := h.snd.fst.map (empty_cost d)
  have h₁ : From f supply (2 + (4*Nat.clog 2 d+5)) :=
    (((h₀.pair h.fst.fst).pair h.fst.snd).pair h.snd).weaken (by omega)
  have h₂ := From.self (supply (d:=d) (u:=u) (r:=r) (b:=b) (κ:=κ) (τ:=τ))
  have h₃ : From supply f 0 := ((h₂.fst.fst.snd.pair h₂.fst.snd).pair h₂.snd)
  exact Reach.of_from (s:=2 + (4*Nat.clog 2 d+5)) (t:=0) h₁ h₃

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Hybrid Action
section

/-! # Hybrid pulse program with a digital outer parity

Only the inner padded oscillator block is still continuous. Each parity
in the actual word is a physical gate circuit on the finite data and
seed register, tensored with the oscillator identity.
-/
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option synthInstance.maxHeartbeats 275000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model HaarLoops HaarPulse FockUnitary
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def wordIso (f : Fin 2 → ℝ → H →ₗᵢ[ℂ] H) : Pulse.Word (Fin 2) → H →ₗᵢ[ℂ] H
  | [] => .id
  | (i,t) :: p => (wordIso f p).comp (f i t)

omit [CompleteSpace H] in
theorem wordIso_intertwines (j : E →ₗᵢ[ℂ] H) (f : Fin 2 → ℝ → H →ₗᵢ[ℂ] H)
    (R : Fin 2 → ℝ → Module.End ℂ E)
    (h : ∀ i t v, f i t (j v) = j (R i t v)) (p : Pulse.Word (Fin 2)) (v : E) :
    wordIso f p (j v) = j (execute R p v) := by
  induction p generalizing v with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨i,t⟩ := p
    change wordIso f w (f i t (j v)) = j (execute R w (R i t v))
    rw [h,ih]

def sandwich (P B : H →ₗᵢ[ℂ] H) (i : Fin 2) : H →ₗᵢ[ℂ] H :=
  if i = 0 then B else P.comp (B.comp P)

theorem sandwich_intertwines (j : E →ₗᵢ[ℂ] H) (P : H →ₗᵢ[ℂ] H) (U : Module.End ℂ E)
    (h : ∀ v, P (j v) = j (U v)) (B : E →ₗᵢ[ℂ] E) (i : Fin 2) (v : E) :
    sandwich P (extendOn j B) i (j v) =
      j ((if i = 0 then B.toLinearMap else U * B.toLinearMap * U) v) := by
  unfold sandwich
  split
  · exact extendOn_in j B v
  · change P (extendOn j B (P (j v))) = j (U (B (U v)))
    rw [h,extendOn_in,h]

variable {a b k l g r t j L d : ℕ}

def physicalBlock (k l g r t L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b)
    (dual : Bool) (y : ℝ) :
    PaddedPhysical.Space k l g r t →ₗᵢ[ℂ] PaddedPhysical.Space k l g r t :=
  { blockRun k l g r t L A a hg dual y with
    norm_map' := blockRun_norm (k:=k) (l:=l) (g:=g) (r:=r) (n:=t) L A a hg dual y }

def hybridLoop (k l g r t L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b)
    (e : PaddedPhysical.Space k l g r t →ₗᵢ[ℂ] H) (P : H →ₗᵢ[ℂ] H)
    (dual : Bool) (y : ℝ) : H →ₗᵢ[ℂ] H :=
  let B := fun dual y => extendOn (E:=PaddedPhysical.Space k l g r t) e (physicalBlock k l g r t L (A+1+1) a hg dual y)
  if dual then wordIso (fun i t => sandwich P (B true t) i) (sequence L (A+1) (a+1) y)
  else B false y

theorem hybridLoop_actual (L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b)
    (h : j ≤ g*r) (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ)
    (e : PaddedPhysical.Space k l g r D.n →ₗᵢ[ℂ] H) (P : H →ₗᵢ[ℂ] H)
    (hp : ∀ v, P (e v) = e (seedParity (g:=g) (r:=r) k l h D v))
    (v : PaddedPhysical.Space k l g r D.n) :
    hybridLoop k l g r D.n L A a hg e P dual y (e v) =
      e (runRestricted k l L A a hg h dual D y v) := by
  rw [hybridLoop,runRestricted]
  dsimp only
  split
  · apply wordIso_intertwines (E:=PaddedPhysical.Space k l g r D.n) (H:=H) e
    intro i t x
    rw [sandwich,call]
    split
    · rw [extendOn_in]
      rfl
    · rw [Module.End.mul_apply,Module.End.mul_apply]
      simp only [LinearIsometry.coe_comp,Function.comp_apply,hp,extendOn_in]
      rfl
  · rw [extendOn_in]
    rfl

end FourierSchur.OriginalAlphabet

end
end

-- Original Alphabet Fock Vacuum
section

/-! # Digital preparation on the joint data–seed–oscillator space -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model HaarLoops HaarPulse HaarTail UniformSpace FockUnitary HaarFinalParam
open PaddedPhysical (countPower preparation)
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {b a n k l g r t j L d K : ℕ} {A C : ℝ}

def vacuumIn (g r n : ℕ) : Space n →ₗᵢ[ℂ] Domain (Space n) g r where
  toFun v := initial g r v
  map_add' v w := by rw [initial,initial,initial,TensorProduct.add_tmul]
  map_smul' c v := by
    rw [initial,initial,← TensorProduct.smul_tmul',RingHom.id_apply]
  norm_map' v := initial_norm g r v

def toJoint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    E →ₗᵢ[ℂ] Completion E := Completion.toComplₗᵢ

def vacuumIso (g r n : ℕ) : Space n →ₗᵢ[ℂ] JointSystem n g r :=
  (toJoint (E:=Domain (Space n) g r)).comp (vacuumIn g r n)

theorem runData_vacuum (g r : ℕ) (c : Circuit n) (v : Space n) :
    runData g r c (vacuumIso g r n v) = vacuumIso g r n (run c v) := by
  change completed ((run c).toLinearIsometry.rTensor (Osc g r))
    (initial g r v : JointSystem n g r) = (initial g r (run c v) : JointSystem n g r)
  rw [completed_coe]
  rfl

theorem physicalEncode_initial (e : g*r = 2^b) (key : Fin t → Bits a)
    (hk : Function.Injective key) (v : Fin t → States k l g r) :
    physicalEncode k l g r e key hk
      (WithLp.toLp 2 fun z => (Pulse.family k l g r).incl (initial g r (v z))) =
      vacuumIso g r _ (packets e key v) := by
  change (∑ z, includeData g r (regIso k l e key z)
    ((filtration (States k l g r) g r).incl (initial g r (v z)))) = _
  rw [packets,map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [includeData_coe]
  rfl

theorem physicalEncode_prepared (e : g*r = 2^b) (D : Haar.Design (g*r))
    (key : Fin D.n → Bits a) (hk : Function.Injective key) (dual : Bool) (v : States k l g r) :
    physicalEncode k l g r e key hk (preparation k l g r dual D v) =
      vacuumIso g r _ (packets e key (seededData dual D v)) :=
  physicalEncode_initial (g:=g) (r:=r) (k:=k) (l:=l) e key hk (seededData dual D v)

def cleanPair (k l g r a : ℕ) (e : g*r = 2^b) (v : States k l g r) :
    JointSystem (dataSize k l b+a) g r :=
  vacuumIso g r _ (clean _ a (pairEncode k l e v.val))

theorem prepare_pair (e : g*r = 2^b) (D : Haar.Design (g*r))
    (key : Fin D.n → Bits a) (hk : Function.Injective key) (dual : Bool)
    (c : Circuit (dataSize k l b+a)) (v : States k l g r) :
    let y := preparation k l g r dual D v
    let e' := physicalEncode k l g r e key hk
    let x := cleanPair k l g r a e v
    ‖runData g r c x - e' y‖ = ‖run c (clean _ a (pairEncode k l e v.val)) -
      packets e key (seededData dual D v)‖ ∧
    ‖runData g r (dagger c) (e' y) - x‖ = ‖run (dagger c) (packets e key (seededData dual D v)) -
      clean _ a (pairEncode k l e v.val)‖ := by
  dsimp only [cleanPair]
  rw [physicalEncode_prepared,runData_vacuum,runData_vacuum,
    ← map_sub,LinearIsometry.norm_map,← map_sub,LinearIsometry.norm_map]
  exact ⟨rfl,rfl⟩

end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Complete
section

/-! # A gate on the unflagged row itself, with all temporary registers removed -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingCircuit DigitalPulse.Arithmetic SmallCycleControl NandCompiler
open PulseCompact
open Tableaux (Word)
open scoped Classical
variable {K d u b r N κ τ : ℕ}

def fullPrice (K d u r b κ τ : ℕ) :=
  2*overhead d u r b κ τ + 2*price K d u r b κ τ

namespace Slice
variable (x : Slice K d r κ τ)

def start (b : ℕ) (hu : 2*r ≤ u) (hp : 0 < u) : Space (width (Port d u r b κ τ)) :=
  ∑ z, branch b x.values x.label z • ket (code (ports ((x.row z).src b hu hp)))

def actual (x : Slice K d r κ τ) : Prop := x.control.1.1 = decide (x.n = 0)

theorem supplied (h : x.actual) (b : ℕ) (hu : 2*r ≤ u) (hp : 0 < u) (z : Word x.n (2*r)) :
    supply (ports ((x.row z).src b hu hp)) = (x.row z).src b hu hp := by
  unfold actual at h
  exact Prod.ext (Prod.ext (Prod.ext h.symm rfl) rfl) rfl

theorem setup_all (b : ℕ) (hu : 2*r ≤ u) (hp : 0 < u) :
    Reach (fun x : {x : Slice K d r κ τ // x.actual} => x.val.start b hu hp)
      (fun x => x.val.source b hu hp) (overhead d u r b κ τ) := by
  let P := fun i : Σ x : {x : Slice K d r κ τ // x.actual}, Word x.val.n (2*r) =>
    ports ((i.1.val.row i.2).src b hu hp)
  have hs := (setup d u r b κ τ).reindex P
  have hh := hs.sum (fun x z => branch b x.val.values x.val.label z)
  simp only [P,supplied _ (Subtype.property _)] at hh
  exact hh

theorem unflagged (hd : 0 < d) (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b)
    (hb : 2 ≤ b) (h : totalWidth K r b κ τ ≤ N) (U : Circuit N) :
    ∃ M, ∃ e : width (Port d u r b κ τ) ≤ M, ∃ V : Circuit M,
      V.length ≤ fullPrice K d u r b κ τ + U.length ∧
      ∀ x y : Slice K d r κ τ, x.actual → y.actual → x.control = y.control →
        ‖defect V e (x.start b hu hp) (y.start b hu hp)‖ =
          ‖defect U h (x.target hr hb) (y.target hr hb)‖ := by
  obtain ⟨M,hM,T,hT,ht⟩ := gate hd hu hp hr hb h U
  obtain ⟨W,e,V,hv,he⟩ := exact_conjugate (setup_all (K:=K) b hu hp) T hM
  refine ⟨W,e,V,by unfold fullPrice; omega,?_⟩
  intro x y hx hy hxy
  exact (he ⟨x,hx⟩ ⟨y,hy⟩).trans (ht x y hxy)

end Slice
end FourierSchur.PulseSlot

end
end

-- Original Alphabet Hybrid Error
section

/-! # Error of digital preparation around an isometric middle operation -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model HaarLoops HaarPulse FockUnitary HaarFinalParam HaarDynamics
open PaddedPhysical (countPower preparation)
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {L K g r k l d j : ℕ} {A a C x : ℝ}

theorem hybrid_triangle (j : E →ₗᵢ[ℂ] H) (V F : H →ₗᵢ[ℂ] H)
    (u v : E) (x y : H) (z : E) (h : V (j u) = j z) :
    ‖F (V x) - y‖ ≤ ‖x - j u‖ + ‖z-v‖ + ‖F (j v)-y‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F (j v)) _).trans (add_le_add (show _ ≤ ‖x - j u‖ + ‖z-v‖ from ?_) le_rfl)
  rw [← map_sub,LinearIsometry.norm_map]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V (j u)) _).trans ?_
  rw [← map_sub,LinearIsometry.norm_map,h,← map_sub,LinearIsometry.norm_map]

theorem hybrid_accuracy (hL : 240 ≤ L) (A : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    m * Real.exp (-(A+1+2)*L) + m * Real.exp (-(A+1)*L) + m * Real.exp (-(A+1+2)*L) ≤
      m * Real.exp (-A*L) := by
  have ht : Real.exp (-(A+1+2)*L) ≤ Real.exp (-(A+1)*L) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h3 : (3:ℝ) ≤ Real.exp L := by
    have hl : (240:ℝ) ≤ L := by exact_mod_cast hL
    linarith only [hl,Real.add_one_le_exp (L:ℝ)]
  rw [← mul_add,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hm
  calc
    _ ≤ 3*Real.exp (-(A+1)*L) := by linarith only [ht]
    _ ≤ Real.exp L * Real.exp (-(A+1)*L) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = Real.exp (-A*L) := by rw [← Real.exp_add]; congr 1; ring

theorem interaction_norm (dual : Bool) (x : ℝ) (v : HaarPair.Space k l j d) :
    ‖QueryPrecision.evolution (interaction k l j d dual) d x v‖ = ‖v‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary
    (QueryPrecision.evolution_unitary (show IsSelfAdjoint (interaction k l j d dual) from
      interaction_self k l j d dual) d x) v

theorem continuous_inside [NeZero g] [NeZero r] (G : PairLibrary)
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hj : j ≤ d) (dual : Bool) (h : designThreshold G A C ≤ L)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (C*L)) (hk : k ≤ K) (hk' : l ≤ K)
    (hx : |x| ≤ 1) (v : HaarPair.Space k l j d) :
    let a := growth C
    let D := G.sampler (size_eq hg hr) (threshold_start h) a
    let hw := width_le hg hr
    let hi := hj.trans hw
    let w := QueryPrecision.evolution (interaction k l j d dual) d x v
    let B := pad k l (inside hi) hw
    let e := preparation k l g r dual D
    let R := runRestricted k l L A a (chosen_count hg) hi dual D (x*((g*r:ℕ):ℝ)/d)
    ‖R (e (B v)) - e (B w)‖ ≤ ‖v‖ * Real.exp (-A*L) := by
  intro a D hw hi w B e R
  obtain ⟨hL,_,_,hl,he,he'⟩ := threshold_bounds h
  have hu := scaled_error (k:=k) (l:=l) (g:=g) (r:=r) (A:=A) (a:=a)
    hg hr hj dual D hL (le_max_right ..) hl hd (growth_bound hs) (coefficient_lower a)
    (G.sampler_good (size_eq hg hr) hL a) hk hk' he he' hx v
  exact (simulate_error (g:=g) (r:=r) (k:=k) (l:=l) L A a
    (chosen_count hg) hi dual D (x*((g*r:ℕ):ℝ)/d) (B v) (B w)).symm.le.trans hu

end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Rest
section

/-! # Orthogonal spectator labels with one routed row removed -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open scoped Classical
variable {k l p w m B : ℕ} {a : Word p}

abbrev KeyFor (k l w : ℕ) (a : Word p) := Index k l (2^w) a

def used (B : ℕ) (i : KeyFor k l w a) : Prop :=
  i.2.2.2 = none ↔ i.2.1.card ≤ B

def sample (i : KeyFor k l w a) := i.2.2.2.getD (fun _ => 0)

def exampleWord (i : KeyFor k l w a) : Source p w k :=
  family a i.2.1 i.2.2.1.val (sample i)

def rest (q : Requests p m) (t : Fin m) (B : ℕ) (x : Source p w k) :=
  ((bank B q x).1,fun j : {j : Fin m // j ≠ t} => (bank B q x).2 j.val)

def spectator (q : Requests p m) (t : Fin m) (B : ℕ) (i : KeyFor k l w a) :=
  code (i.1,rest q t B (exampleWord i))

theorem read_sample (i : KeyFor k l w a) :
    packed a (exampleWord i) = ⟨i.2.1,i.2.2.1,sample i⟩ :=
  packed_family a i.2.1 i.2.2.1.val i.2.2.1.property (sample i)

theorem data_empty (q : Requests p m) (hu : PulseRoute.Unique q) (t : Fin m)
    (ht : q t = some a) (i : KeyFor k l w a) (hi : used B i) :
    ((bank B q (exampleWord i)).2 t).2 = fun _ => 0 := by
  funext j
  apply Fin.ext
  rw [bank_some q hu _ t a ht,read_sample]
  dsimp only
  split
  · next h => rw [sample,hi.mpr h.1]; rfl
  rfl

theorem rest_eq (q : Requests p m) (t : Fin m) {x y : Source p w k}
    (h : rest q t B x = rest q t B y)
    (hv : ((bank B q x).2 t).2 = ((bank B q y).2 t).2) : x = y := by
  have he := congrArg Prod.fst h
  have hm : mask x = mask y := by
    funext i
    have hi := congrArg Prod.fst (congrFun (congrArg Prod.snd he) i)
    exact hi
  apply bank_inj B q
  refine Prod.ext he ?_
  funext j
  by_cases hj : j = t
  · subst j
    exact Prod.ext (congrFun (mask_congr B q hm).2.1 t) hv
  exact congrFun (congrArg Prod.snd h) ⟨j,hj⟩

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Hybrid Branch
section

/-! # End-to-end comparison with digital pre- and postprocessing -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model HaarLoops HaarPulse FockUnitary HaarFinalParam HaarDynamics
open PaddedPhysical (countPower preparation)
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {L K g r k l d j : ℕ} {A C x : ℝ}

theorem hybrid_branch [NeZero g] [NeZero r] (G : PairLibrary)
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hj : j ≤ d) (dual : Bool) (h : designThreshold G (A+1) C ≤ L)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (C*L)) (hk : k ≤ K) (hk' : l ≤ K)
    (hx : |x| ≤ 1) (v : HaarPair.Space k l j d) :
    let a := growth C
    let D := G.sampler (size_eq hg hr) (threshold_start h) a
    let hw := width_le hg hr
    let hi := hj.trans hw
    let B := pad k l (inside hi) hw
    let u := preparation k l g r dual D
    ∀ (e : PaddedPhysical.Space k l g r D.n →ₗᵢ[ℂ] H) (P F R : H →ₗᵢ[ℂ] H) (start : States k l g r → H),
      (∀ w, P (e w) = e (seedParity (g:=g) (r:=r) k l hi D w)) →
      (∀ v, ‖F (start v) - e (u v)‖ ≤ ‖v‖ * Real.exp (-(A+1+2)*L) ∧
        ‖R (e (u v)) - start v‖ ≤ ‖v‖ * Real.exp (-(A+1+2)*L)) →
      let y := x*((g*r:ℕ):ℝ)/d
      let T := hybridLoop k l g r D.n L (A+1) a (chosen_count hg) e P dual y
      let w := QueryPrecision.evolution (interaction k l j d dual) d x v
      ‖R (T (F (start (B v)))) - start (B w)‖ ≤ ‖v‖ * Real.exp (-A*L) := by
  intro a D hw hi B u e P F R start hp he y T w
  have ht := hybridLoop_actual (k:=k) (l:=l) (g:=g) (r:=r) (H:=H) L (A+1) a
    (chosen_count hg) hi dual D y e P hp (u (B v))
  have hu := continuous_inside (k:=k) (l:=l) (g:=g) (r:=r)
    G hg hr hj dual h hd hs hk hk' hx v
  have hv : ‖B v‖ = ‖v‖ := pad_norm _ _ _
  have hw' : ‖B w‖ = ‖v‖ := (pad_norm _ _ _).trans (interaction_norm dual x v)
  have h₁ := (he (B v)).1
  have h₂ := (he (B w)).2
  rw [hv] at h₁
  rw [hw'] at h₂
  refine (hybrid_triangle (E:=PaddedPhysical.Space k l g r D.n) (H:=H) e T R
    (u (B v)) (u (B w)) (F (start (B v))) (start (B w)) _ ht).trans ?_
  exact (add_le_add (add_le_add h₁ hu) h₂).trans
    (hybrid_accuracy (threshold_start h) A (norm_nonneg v))

end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Spectators
section

/-! # The inactive registers distinguish every nonzero summand of the routed word -/
set_option autoImplicit false
set_option maxHeartbeats 740000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open scoped Classical
variable {k l p w m B : ℕ} {a : Word p}

def recover (a : Word p) (B : ℕ) (y : Source p w l) (x : Source p w k) : KeyFor k l w a :=
  let z := packed a x
  (y,⟨z.1,z.2.1,if z.1.card ≤ B then none else some z.2.2⟩)

theorem recover_sample (i : KeyFor k l w a) (hi : used B i) :
    recover a B i.1 (exampleWord i) = i := by
  rw [recover,read_sample]
  rcases i with ⟨y,s,x,_|z⟩
  · have h : s.card ≤ B := hi.mp rfl
    simp [h]
  · have h : ¬s.card ≤ B := fun h => Option.some_ne_none z (hi.mpr h)
    simp [h,sample]

theorem spectator_inj (q : Requests p m) (hu : PulseRoute.Unique q) (t : Fin m)
    (ht : q t = some a) :
    Set.InjOn (spectator (k:=k) (l:=l) (w:=w) (a:=a) q t B) {i | used B i} := by
  intro x hx y hy e
  have he := Encoding.inj e
  have hs := congrArg Prod.fst he
  have hr := congrArg Prod.snd he
  have hword := rest_eq q t hr ((data_empty q hu t ht x hx).trans (data_empty q hu t ht y hy).symm)
  have h₁ : x.1 = y.1 := hs
  exact (recover_sample x hx).symm.trans ((congrArg₂ (recover a B) h₁ hword).trans (recover_sample y hy))

theorem rest_stable (q : Requests p m) (hu : PulseRoute.Unique q) (t : Fin m)
    (ht : q t = some a) (i : KeyFor k l w a) (z : Tableaux.Word i.2.1.card (2*2^w))
    (h : (if i.2.1.card ≤ B then none else some z) = i.2.2.2) :
    rest q t B (family a i.2.1 i.2.2.1.val z) = rest q t B (exampleWord i) := by
  by_cases hs : i.2.1.card ≤ B
  · have he := bank_spectators a i.2.1 i.2.2.1.val i.2.2.1.property q hu t ht hs z (sample i)
    exact Prod.ext he.1 (funext fun j => he.2.1 j.val j.property)
  rw [if_neg hs] at h
  unfold exampleWord sample
  rw [← h]
  rfl

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Hybrid Program
section

/-! # Algorithm 7.1 with digital seed, basis and parity circuits

Both gate lists are fixed before any time or state is chosen. The
remaining continuous primitive is the actual padded oscillator block.
The cost here counts the digital operations outside that primitive.
The norm includes all seed scratch and the entire oscillator space.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model HaarLoops HaarPulse FockUnitary HaarFinalParam HaarDynamics
open PaddedPhysical (countPower preparation sum_control)
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {L K g r k l d j : ℕ} {A C : ℝ}

theorem hybrid_original (G : PairLibrary)
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hj : j ≤ d) (hj0 : 1 ≤ j) (dual : Bool)
    (h : designThreshold G (A+1) C ≤ L) (hs : (d:ℝ) ≤ Real.exp (C*L))
    (hK : 1 ≤ K) (hk : k ≤ K) (hk' : l ≤ K) :
    let a := growth C
    let b := bits L countPower d
    let e := size_eq hg hr
    let hw := width_le hg hr
    let hi := hj.trans hw
    let n := G.length L d a
    let u := G.choices b
    let q := seedPrecision L n (A+1)
    let key := G.seedBits e (threshold_start h) a q
    let D := G.sampler e (threshold_start h) a
    let J := physicalEncode k l g r e key (G.seedBits_injective e (threshold_start h) a q)
    let start := fun v => cleanPair k l g r (seedWidth n u q) e (pad k l (inside hi) hw v)
    ∃ c p : Circuit (dataSize k l b+seedWidth n u q),
      (∀ x : ℝ, |x| ≤ 1 →
        let y := x*((g*r:ℕ):ℝ)/d
        let m := if dual then (sequence L (A+1+1) (a+1) y).length else 0
        c.length + (dagger c).length + 2*m*p.length ≤ K*(digitalPolynomial (A+1) C).eval L) ∧
      ∀ (I : Type*) (x : I → ℝ), (∀ i, |x i| ≤ 1) → ∀ v : I → HaarPair.Space k l j d,
        HasSum (fun i => ‖v i‖^2) 1 →
        let T := fun i => hybridLoop k l g r D.n L (A+1) a (chosen_count hg) J
          (runData g r p) dual (x i*((g*r:ℕ):ℝ)/d)
        let w := fun i => QueryPrecision.evolution (interaction k l j d dual) d (x i) (v i)
        let err := fun i => ‖runData g r (dagger c) (T i (runData g r c (start (v i)))) -
          start (w i)‖
        (Summable fun i => err i^2) ∧ Real.sqrt (∑' i, err i^2) ≤ Real.exp (-A*L) := by
  intro a b e hw hi n u q key D J start
  let : NeZero g := hg.symm ▸ groupCount_nonzero K (bits L countPower d)
  let : NeZero r := hr.symm ▸ groupSize_nonzero K (bits L countPower d)
  have hinj := G.seedBits_injective e (threshold_start h) a q
  obtain ⟨c,p,hc,hp,ht⟩ := G.digital_actions dual hg hr hj hj0 h hs hK hk hk'
  refine ⟨c,p,?_,?_⟩
  · intro x hx
    rw [digitalPolynomial_eval]
    exact ht x hx
  intro I x hx v hv T w err
  have hpar (z : PaddedPhysical.Space k l g r D.n) :
      runData g r p (J z) = J (seedParity (g:=g) (r:=r) k l hi D z) :=
    packet_intertwine (g:=g) (r:=r) (k:=k) (l:=l) e key hinj p
      (dressed (g:=g) (r:=r) k l hi D) (dressed_unitary (g:=g) (r:=r) k l hi D) hp z
  let init := cleanPair k l g r (seedWidth n u q) e
  let f := preparation k l g r dual D
  have hinit (z : States k l g r) :
      ‖runData g r c (init z) - J (f z)‖ ≤ ‖z‖ * Real.exp (-(A+1+2)*L) ∧
      ‖runData g r (dagger c) (J (f z)) - init z‖ ≤ ‖z‖ * Real.exp (-(A+1+2)*L) := by
    have hh := prepare_pair (k:=k) (l:=l) (g:=g) (r:=r) e D key hinj dual c z
    exact ⟨hh.1.le.trans (hc z).1,hh.2.le.trans (hc z).2⟩
  apply sum_control err (fun i => ‖v i‖) hv (Real.exp_pos _).le
  intro i
  refine ⟨norm_nonneg _,?_⟩
  exact hybrid_branch (H:=JointSystem (dataSize k l b+seedWidth n u q) g r) (k:=k) (l:=l)
    (g:=g) (r:=r) (A:=A) G hg hr hj dual h (hj0.trans hj) hs hk hk' (hx i) (v i)
    J (runData g r p) (runData g r c) (runData g r (dagger c)) init hpar hinit

end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Join
section

/-! # Pythagoras with inactive indexing branches removed -/
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open scoped Classical
variable {I : Type} [Fintype I] {n m N b K d r κ τ u : ℕ}

theorem used_sum {E : Type} [AddCommMonoid E] (P : I → Prop) (x : I → E)
    (hz : ∀ i, ¬ P i → x i = 0) :
    ∑ i, x i = ∑ i : {i // P i}, x i.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype P]
  have h : (∑ i : {i // ¬ P i}, x i.val) = 0 :=
    Finset.sum_eq_zero (fun i _ => hz i.val i.property)
  rw [h,add_zero]

theorem used_join (P : I → Prop) (p : I → Bits m) (x : I → Space n)
    (hx : ∀ i, ¬ P i → x i = 0) :
    join p x = join (fun i : {i // P i} => p i.val) (fun i => x i.val) := by
  simp only [join,TensorCall.controlled,one_smul]
  exact used_sum P _ (fun i hi => by rw [hx i hi,map_zero])

theorem used_error (P : I → Prop) (p : I → Bits m) (hp : Set.InjOn p {i | P i})
    (x y : I → Space n) (hx : ∀ i, ¬ P i → x i = 0) (hy : ∀ i, ¬ P i → y i = 0)
    (U : Circuit N) (h : n ≤ N) :
    ‖defect (beside m U) (Nat.add_le_add_left h m) (join p x) (join p y)‖^2 =
      ∑ i, ‖defect U h (x i) (y i)‖^2 := by
  have inj : Function.Injective (fun i : {i // P i} => p i.val) :=
    fun i j he => Subtype.ext (hp i.property j.property he)
  rw [used_join P p x hx,used_join P p y hy,beside,join_error _ inj]
  symm
  exact used_sum P _ (fun i hi => by simp [defect,hx i hi,hy i hi])

theorem start_zero (x : Slice K d r κ τ) (hu : 2*r ≤ u) (hp : 0 < u)
    (hx : ¬ (x.label = none ↔ x.n ≤ b^2)) :
    x.start b hu hp = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have e : branch b x.values x.label i = 0 := by
    by_cases h : x.n ≤ b^2
    · rw [branch,if_pos h,if_neg (fun e => hx (iff_of_true e h))]
    rw [branch,if_neg h,if_neg]
    intro e
    exact hx (iff_of_false (by rw [e]; simp) h)
  rw [e,zero_smul]

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Digital Time
section

/-! # Retaining only a linear number of binary time digits

The operator norm estimate is directly on the simultaneous Schur-width
subspace. No basis-state or separability assumption is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 195000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model HaarLoops HaarPair HaarFinalParam
open scoped Classical
variable {L K g r k l d j : ℕ} {A C x : ℝ}

theorem original_entry (k l j d : ℕ) (a : Bool) (i u : Fin j) :
    ‖ops k l j d a i u‖ ≤ (j:ℝ)+d :=
  block_entry (by positivity : (0:ℝ) ≤ j+(d:ℝ)) (sectors k l j d a).direct i u

theorem summed_bound {R : Type} [NormedRing R] (D : ℕ)
    (A B : Fin j → Fin j → R) (dual : Bool)
    (hA : ∀ i v, ‖A i v‖ ≤ (j:ℝ)+D) (hB : ∀ i v, ‖B i v‖ ≤ (j:ℝ)+D) :
    ‖(if dual then Collective.contractSum A B else Collective.swapSum A B)‖ ≤
      ((j:ℝ)*(j+D:ℝ))^2 := by
  have hm (i u v w : Fin j) : ‖A i u * B v w‖ ≤ ((j:ℝ)+D)^2 := by
    rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul (hA i u) (hB v w) (norm_nonneg (B v w)) (by positivity))
  calc
    _ ≤ ∑ _i : Fin j, ∑ _u : Fin j, ((j:ℝ)+D)^2 := by
      split <;> exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => hm _ _ _ _))
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

theorem original_norm (k l j d : ℕ) (dual : Bool) :
    ‖interaction k l j d dual‖ ≤ ((j:ℝ)*(j+d:ℝ))^2 :=
  summed_bound (R:=HaarTrace.Op (HaarPair.Space k l j d)) d
    (ops k l j d false) (ops k l j d true) dual (original_entry k l j d false)
    (original_entry k l j d true)

theorem original_exp_norm (k l : ℕ) (hj : j ≤ d) (hL : 240 ≤ L) (dual : Bool)
    (hs : (d:ℝ) ≤ Real.exp (C*L)) :
    ‖interaction k l j d dual‖ ≤ Real.exp ((4*C+2)*L) := by
  have hj' : (j:ℝ) ≤ Real.exp (C*L) := (Nat.cast_le.mpr hj).trans hs
  have h2 : (2:ℝ) ≤ Real.exp L := by
    have ht : (240:ℝ) ≤ L := by exact_mod_cast hL
    linarith only [ht,Real.add_one_le_exp (L:ℝ)]
  have he : (j:ℝ)+d ≤ Real.exp L * Real.exp (C*L) :=
    (add_le_add hj' hs).trans (by rw [← two_mul]; exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
  refine (original_norm k l j d dual).trans ?_
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul hj' he (by positivity)
    (Real.exp_pos _).le) 2).trans_eq ?_
  rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

def timePrecision (L : ℕ) (A C : ℝ) := QueryPrecision.bits (A+1+(4*C+2)) L

def digitalTime (L : ℕ) (A C x : ℝ) := QueryPrecision.time (timePrecision L A C) x

theorem original_time_error (hj : j ≤ d) (hd : 1 ≤ d) (hL : 240 ≤ L) (dual : Bool)
    (hs : (d:ℝ) ≤ Real.exp (C*L)) (A : ℝ) (hx : |x| ≤ 1) (v : HaarPair.Space k l j d) :
    let U := QueryPrecision.evolution (interaction k l j d dual) d
    ‖U (digitalTime L A C x) v - U x v‖ ≤ ‖v‖ * Real.exp (-(A+1)*L) := by
  intro U
  have hh : IsSelfAdjoint (interaction k l j d dual) := interaction_self k l j d dual
  have he := QueryPrecision.exp_precision (A:=HaarTrace.Op (HaarPair.Space k l j d))
    (H:=interaction k l j d dual) hh (by exact_mod_cast hd : (1:ℝ) ≤ d)
    (A+1) (4*C+2) L (original_exp_norm k l hj hL dual hs) hx
  rw [← _root_.sub_apply,mul_comm]
  exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

theorem sum_two {I : Type*} (f g t : I → ℝ) {ε : ℝ} (he : 0 ≤ ε)
    (hf : Summable fun i => f i ^ 2) (he₁ : Real.sqrt (∑' i, f i ^ 2) ≤ ε)
    (hg : Summable fun i => g i ^ 2) (he₂ : Real.sqrt (∑' i, g i ^ 2) ≤ ε)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ f i + g i) :
    (Summable fun i => t i ^ 2) ∧ Real.sqrt (∑' i, t i ^ 2) ≤ 2*ε := by
  have hm (i : I) : t i ^ 2 ≤ 2*(f i^2 + g i^2) :=
    (pow_le_pow_left₀ (ht i).1 (ht i).2 2).trans (by nlinarith [sq_nonneg (f i - g i)])
  have hp := (hf.add hg).mul_left 2
  have h := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hm hp
  have h' := Summable.tsum_le_tsum hm h hp
  rw [tsum_mul_left,hf.tsum_add hg] at h'
  refine ⟨h,(Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)⟩
  have h₁ := (Real.sqrt_le_iff.mp he₁).2
  have h₂ := (Real.sqrt_le_iff.mp he₂).2
  linarith only [h',h₁,h₂]

end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Error
section

/-! # Identical errors on the routed table and the analytic decomposition -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic
open scoped Classical
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

def part (m : ℕ) (hk : k ≤ K) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Axis (2^p) (2^w) → ZMod (2^κ)) (x : Distribution k l (2^w) a)
    (i : KeyFor k l w a) : Slice K (2^widthN (k+m)) (2^w) κ τ :=
  ⟨i.2.1.card,mask_le hk i.2.1,(mask_le le_rfl i.2.1).trans_lt (cap_count k m),
    register a dual y i.2.1.card v z,x i.1 i.2.1 i.2.2.1,i.2.2.2⟩

def routedInput (hk : k ≤ K) (q : Requests p m) (t : Fin m) (b : ℕ)
    (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Axis (2^p) (2^w) → ZMod (2^κ)) (x : Distribution k l (2^w) a) :=
  PulseCompact.join (spectator q t (b^2))
    (fun i => (part m hk dual y v z x i).start b (cap_letters w) (by positivity))

abbrev rowWidth (k m b w κ τ : ℕ) :=
  width (Port (2^widthN (k+m)) (2^(w+1)) (2^w) b κ τ)

abbrev idleWidth (k l p w m b : ℕ) (t : Fin m) :=
  width (Source p w l × ((Fin m → Word (p+1)) × (Fin k → Word p × Count (k+m) × Word (w+1))) ×
    ({j : Fin m // j ≠ t} → Count (k+m) × (Fin (b^2) → Word (w+1))))

def faithful (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N)
    (U : Circuit N) (e : rowWidth k m b w κ τ ≤ M) (V : Circuit M) : Prop :=
  ∀ x y : Slice K (2^widthN (k+m)) (2^w) κ τ, x.actual → y.actual → x.control = y.control →
    ‖defect V e (x.start b (cap_letters w) (by positivity)) (y.start b (cap_letters w) (by positivity))‖ =
      ‖defect U h (x.target hr hb) (y.target hr hb)‖

theorem routed_error (hk : k ≤ K) (q : Requests p m) (hq : PulseRoute.Unique q)
    (t : Fin m) (ht : q t = some a) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth k m b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Axis (2^p) (2^w) → ZMod (2^κ)) (x x' : Distribution k l (2^w) a) :
    let n := idleWidth k l p w m b t
    let f := routedInput (a:=a) (l:=l) hk q t b dual y v z
    let L := width (Labels k l (2^p) (2^w))
    let g := assembled hr hb hk (address (k:=k) (l:=l) (r:=2^w) (a:=a)) dual y v z
    ‖defect (beside n V) (Nat.add_le_add_left e n) (f x) (f x')‖^2 =
      ‖defect (beside L U) (Nat.add_le_add_left h L) (g x) (g x')‖^2 := by
  intro n f L g
  have hz (X : Distribution k l (2^w) a) (i : KeyFor k l w a) (hi : ¬used (b^2) i) :
      (part m hk dual y v z X i).start b (cap_letters w) (by positivity) = 0 :=
    start_zero _ _ _ hi
  unfold f g routedInput assembled
  rw [used_error _ _ (spectator_inj q hq t ht) _ _ (hz x) (hz x') V e,beside,join_error _ (address_inj a) _ _ U h]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun u : ℝ => u^2) (hf (part m hk dual y v z x i) (part m hk dual y v z x' i)
    rfl rfl rfl)

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Time Bits
section

/-! # A retained time word with every signed weight in the closed unit interval

The top bit contributes minus one. The lower p+1 bits are nonnegative,
including a bit of value one, so both endpoints are represented exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained
open Model Control BinaryQFT
open scoped Classical
variable {p : ℕ} {x : ℝ}

def weight (p : ℕ) : Fin (p+1+1) → ℝ :=
  Fin.append (fun i : Fin (p+1) => (2:ℝ)^i.val / 2^p) (fun _ : Fin 1 => -1)

theorem weight_bound (p : ℕ) (i : Fin (p+1+1)) : |weight p i| ≤ 1 := by
  cases i using Fin.addCases (m:=p+1) (n:=1) with
  | left j =>
    rw [weight,Fin.append_left,abs_of_nonneg (by positivity),div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  | right j => simp [weight]

def value (p : ℕ) (u : Bits (p+1+1)) :=
  ∑ i, if u i then weight p i else 0

theorem value_pack (u : Bits (p+1)) (b : Bool) :
    value p (pack (flat (p+1) 1) (fun _ => b) u) =
      (number u:ℝ) / 2^p - if b then 1 else 0 := by
  have h₁ (i : Fin (p+1)) : pack (flat (p+1) 1) (fun _ => b) u (i.castAdd 1) = u i :=
    pack_left (flat (p+1) 1) _ _ i
  have h₂ (i : Fin 1) : pack (flat (p+1) 1) (fun _ => b) u (i.natAdd (p+1)) = b :=
    pack_right (flat (p+1) 1) _ _ i
  rw [value,Fin.sum_univ_add,MPSCoordinates.number_sum,Nat.cast_sum,Finset.sum_div]
  simp only [weight,h₁,h₂,Fin.append_left,Fin.append_right,Fintype.sum_unique,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  rw [sub_eq_add_neg]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    cases u i <;> simp
  · cases b <;> simp

def numer (p : ℕ) (x : ℝ) : ℤ := ⌊x*2^p⌋
theorem numer_range (p : ℕ) (hx : |x| ≤ 1) : -(2:ℤ)^p ≤ numer p x ∧ numer p x ≤ 2^p := by
  constructor
  · rw [numer,Int.le_floor]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right (abs_le.mp hx).1 (by positivity : 0 ≤ (2:ℝ)^p)]
  · have ht := (Int.floor_le (x*2^p)).trans
      (mul_le_of_le_one_left (by positivity) (abs_le.mp hx).2)
    unfold numer
    exact_mod_cast ht

def low (p : ℕ) (x : ℝ) (hx : |x| ≤ 1) : Fin (2^(p+1)) :=
  ⟨(if numer p x < 0 then numer p x + 2^p else numer p x).toNat,by
    have he := numer_range p hx
    have hp : (0:ℤ) < 2^p := by positivity
    have hh : ((2^(p+1):ℕ):ℤ) = 2^p*2 := by push_cast; rw [pow_succ]
    split_ifs <;> omega⟩

def bits (p : ℕ) (x : ℝ) :=
  if hx : |x| ≤ 1 then
    pack (flat (p+1) 1) (fun _ => decide (numer p x < 0)) ((MPSCoordinates.index (p+1)).symm (low p x hx))
  else NandCompiler.zeros (p+1+1)

theorem index_number (k : ℕ) (u : Fin (2^k)) :
    number ((MPSCoordinates.index k).symm u) = u.val :=
  congrArg Fin.val ((MPSCoordinates.index k).apply_symm_apply u)

theorem value_bits (p : ℕ) (hx : |x| ≤ 1) :
    value p (bits p x) = (numer p x:ℝ) / 2^p := by
  rw [bits,dif_pos hx,value_pack,index_number,low]
  simp only [decide_eq_true_eq]
  obtain ⟨hl,hu⟩ := numer_range p hx
  split_ifs with h
  · rw [show (((numer p x + 2^p).toNat:ℕ):ℝ) = (numer p x:ℝ)+2^p by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
      push_cast
      rfl]
    rw [add_div,div_self (by positivity),add_sub_cancel_right]
  · rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),sub_zero]

theorem bits_exact (p : ℕ) (hx : |x| ≤ 1) :
    value p (bits p x) = QueryPrecision.time p x := by
  have h₁ : 1 ≤ (2:ℝ)^p := one_le_pow₀ (by norm_num)
  have hp : 0 < (2:ℝ)^p := by positivity
  obtain ⟨hl,hu⟩ := numer_range p hx
  have hb : |(numer p x:ℝ)/2^p| ≤ 1 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul,abs_le]
    exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩
  rw [value_bits p hx,QueryPrecision.time,ElementaryFixed.quant]
  exact (ElementaryFixed.val_int (p:=p) (x:=numer p x) (hb.trans (by linarith))).symm

end FourierSchur.OriginalAlphabet.Retained

end
end

-- Original Alphabet Finite Time
section

/-! # Passing the fixed time quantization through an arbitrary reference -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open HaarLoops HaarFinalParam
open PaddedPhysical (sum_control)
variable {L j k l d b g r : ℕ} {A C : ℝ}

theorem cleanPair_dist (g r a : ℕ) (e : g*r = 2^b) (h : j ≤ d) (hw : d ≤ g*r)
    (v w : HaarPair.Space k l j d) :
    let S := fun v => cleanPair k l g r a e (pad k l (inside (h.trans hw)) hw v)
    ‖S v - S w‖ = ‖v-w‖ := by
  dsimp only [cleanPair]
  rw [← map_sub,LinearIsometry.norm_map,← map_sub,LinearIsometry.norm_map,
    ← map_sub,LinearIsometryEquiv.norm_map,← Submodule.coe_sub]
  rw [← map_sub]
  exact pad_norm (inside (h.trans hw)) hw (v-w)

theorem time_composition {I H : Type*} [NormedAddCommGroup H]
    (hj : j ≤ d) (hd : 1 ≤ d) (hL : 240 ≤ L) (dual : Bool)
    (hs : (d:ℝ) ≤ Real.exp (C*L)) (A : ℝ) (x : I → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (v : I → HaarPair.Space k l j d) (hv : HasSum (fun i => ‖v i‖^2) 1)
    (S : HaarPair.Space k l j d → H) (hS : ∀ v w, ‖S v - S w‖ = ‖v-w‖) (Y : I → H) :
    let U := QueryPrecision.evolution (interaction k l j d dual) d
    let f := fun i => ‖Y i - S (U (digitalTime L A C (x i)) (v i))‖
    let t := fun i => ‖Y i - S (U (x i) (v i))‖
    (Summable fun i => f i ^ 2) ∧ Real.sqrt (∑' i, f i ^ 2) ≤ Real.exp (-(A+1)*L) →
    (Summable fun i => t i ^ 2) ∧ Real.sqrt (∑' i, t i ^ 2) ≤ Real.exp (-A*L) := by
  intro U f t hf
  let g := fun i => ‖S (U (digitalTime L A C (x i)) (v i)) - S (U (x i) (v i))‖
  have hg := sum_control g (fun i => ‖v i‖) hv (Real.exp_pos (-(A+1)*L)).le (by
    intro i
    refine ⟨norm_nonneg _,?_⟩
    rw [show g i = _ from hS _ _]
    exact original_time_error hj hd hL dual hs A (hx i) (v i))
  obtain ⟨h,he⟩ := sum_two f g t (Real.exp_pos _).le hf.1 hf.2 hg.1 hg.2
    (fun i => ⟨norm_nonneg _,norm_sub_le_norm_sub_add_norm_sub _ _ _⟩)
  have h2 : (2:ℝ) ≤ Real.exp L := by
    have ht : (240:ℝ) ≤ L := by exact_mod_cast hL
    linarith only [ht,Real.add_one_le_exp (L:ℝ)]
  refine ⟨h,he.trans ((mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq ?_)⟩
  rw [← Real.exp_add]
  congr 1
  ring

end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Expansion
section

/-! # Removing the auxiliary mask and overflow indices from the physical input -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open Finset
open scoped Classical
variable {k l p w m b n : ℕ} {a : Word p}

def mark (b : ℕ) (z : Tableaux.Word n (2*2^w)) :=
  if n ≤ b^2 then none else some z

theorem branch_mark (b : ℕ) (v : Tableaux.Word n (2*2^w) → ℂ)
    (i : Option (Tableaux.Word n (2*2^w))) (z : Tableaux.Word n (2*2^w)) :
    branch b v i z = if i = mark b z then v z else 0 := by
  by_cases h : n ≤ b^2 <;> simp [branch,mark,h]

def attach (b : ℕ) (v : Source p w l) (j : Packed k (letters (2^w) a)) : KeyFor k l w a :=
  (v,⟨j.1,j.2.1,mark b j.2.2⟩)

theorem branch_total {E : Type} [AddCommMonoid E] [Module ℂ E] (b : ℕ)
    (v : Tableaux.Word n (2*2^w) → ℂ)
    (F : Option (Tableaux.Word n (2*2^w)) → Tableaux.Word n (2*2^w) → E) :
    ∑ i, ∑ z, branch b v i z • F i z = ∑ z, v z • F (mark b z) z := by
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp only [branch_mark,ite_smul,zero_smul,sum_ite_eq',mem_univ,if_true]

theorem expand_rows {E : Type} [AddCommMonoid E] [Module ℂ E] (b : ℕ)
    (x : Distribution k l (2^w) a)
    (F : ∀ i : KeyFor k l w a, Tableaux.Word i.2.1.card (2*2^w) → E) :
    ∑ i : KeyFor k l w a, ∑ z,
      branch b (x i.1 i.2.1 i.2.2.1) i.2.2.2 z • F i z =
    ∑ v : Source p w l, ∑ j : Packed k (letters (2^w) a),
      x v j.1 j.2.1 j.2.2 • F (attach b v j) j.2.2 := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro v _
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  apply sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  exact branch_total b (x v s y) (fun i z => F (v,⟨s,y,i⟩) z)

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Time Word
section

/-! The time on a query slot is a signed fixed-point word. Translate it
to the binary register used for the controlled products without testing
any amplitude or splitting the input into sign sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.PulseSlot
open Model Control BitCircuit ElementaryFixed OriginalAlphabet.Retained
variable {p : ℕ} {x : ℝ}

def timeWord (w : W p) : BitVec (p+1) × Bool :=
  (if w.msb then (w.setWidth p).setWidth (p+1) else w.setWidth (p+1), w.msb)

theorem residue {n m : ℕ} (hm : m ≤ n) (a : ℤ) :
    ((BitVec.ofInt n a).setWidth m).toNat = (a % (2:ℤ)^m).toNat := by
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofInt]
  push_cast
  have hn : 0 ≤ a % (2:ℤ)^n := Int.emod_nonneg _ (by positivity)
  have hd : (2:ℤ)^m ∣ 2^n := pow_dvd_pow _ hm
  rw [← Int.emod_emod_of_dvd a hd,Int.toNat_emod hn (by positivity)]
  rw [show ((2:ℤ)^m).toNat = (2:ℕ)^m by norm_cast]

theorem time_sign (p : ℕ) (hx : |x| ≤ 1) :
    (quant p x).msb = decide (numer p x < 0) := by
  rw [BitVec.msb_eq_toInt]
  change decide ((BitVec.ofInt (2*p+4) (numer p x)).toInt < 0) = _
  have h := numer_range p hx
  have ht : (2:ℤ)^p < 2^(2*p+4-1) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  rw [ElementaryBits.exact_cast (by omega) (abs_lt.mpr ⟨by omega,by omega⟩)]

theorem time_low (p : ℕ) (hx : |x| ≤ 1) :
    (timeWord (quant p x)).1.toNat = (low p x hx).val := by
  unfold timeWord low
  simp only [time_sign p hx,decide_eq_true_eq]
  change (if numer p x < 0 then
      ((BitVec.ofInt (2*p+4) (numer p x)).setWidth p).setWidth (p+1)
    else (BitVec.ofInt (2*p+4) (numer p x)).setWidth (p+1)).toNat = _
  obtain ⟨hl,hu⟩ := numer_range p hx
  have hp : (0:ℤ) < 2^p := by positivity
  split_ifs with hn
  · rw [BitVec.toNat_setWidth,residue (by omega)]
    have he : numer p x % (2:ℤ)^p = numer p x + 2^p := by
      have hh : (numer p x + 2^p) % (2:ℤ)^p = numer p x % 2^p := by
        rw [Int.add_emod]; simp
      rw [← hh,Int.emod_eq_of_lt (by omega) (by omega)]
    rw [he,Nat.mod_eq_of_lt]
    have he' : ((2^(p+1):ℕ):ℤ) = (2:ℤ)^p*2 := by push_cast; rw [pow_succ]
    omega
  · rw [residue (by omega),Int.emod_eq_of_lt (by omega) (by rw [pow_succ]; omega)]

theorem time_encode (p : ℕ) (hx : |x| ≤ 1) :
    code (timeWord (quant p x)) = OriginalAlphabet.Retained.bits p x := by
  have hr : code (timeWord (quant p x)).1 = (MPSCoordinates.index (p+1)).symm (low p x hx) := by
    apply BinaryQFT.number_injective
    exact (LinearOccupationOracle.number_code _).trans ((time_low p hx).trans
      (OriginalAlphabet.Retained.index_number _ _).symm)
  have hs : (timeWord (quant p x)).2 = decide (numer p x < 0) := time_sign p hx
  rw [OriginalAlphabet.Retained.bits,dif_pos hx,←hr,←hs]
  let w := timeWord (quant p x)
  change Fin.append (code w.1) (fun _ : Fin 1 => w.2) = _
  funext i
  cases i using Fin.addCases (m:=p+1) (n:=1) with
  | left i => rw [Fin.append_left]; exact (pack_left (flat (p+1) 1) _ _ i).symm
  | right i =>
    exact (Fin.append_right (code w.1) (fun _ : Fin 1 => w.2) i).trans
      (pack_right (flat (p+1) 1) (fun _ => w.2) (code w.1) i).symm

theorem time_word_cost (p : ℕ) :
    HasCost (timeWord (p:=p)) (9*p+7) := by
  have hs : HasCost (fun w : W p => w.msb) 0 := by
    simpa only [BitVec.msb_eq_getLsbD_last] using
      ((HasCost.id (W p)).bit ⟨2*p+4-1,by omega⟩)
  have h₁ := (ElementaryBits.zero_extend p (p+1)).comp (ElementaryBits.zero_extend (2*p+4) p)
  have h₂ := ElementaryBits.zero_extend (2*p+4) (p+1)
  have hl := (RoutingCircuit.select (BitVec (p+1))).comp (hs.pair (h₁.pair h₂))
  exact (hl.pair hs).mono (by rw [width_bitvec]; omega)

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Time Budget
section

/-! # Linear time precision and summation of all controlled-call errors -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained
variable {L : ℕ} {A C : ℝ}

def coefficient (A C : ℝ) := 2*⌈A+1+(4*C+2)⌉₊ + 2

theorem digits_linear (hL : 1 ≤ L) (A C : ℝ) :
    timePrecision L A C + 2 ≤ coefficient A C * L := by
  unfold timePrecision QueryPrecision.bits coefficient
  rw [add_mul]
  omega

theorem digits_bound (hL : 240 ≤ L) (h : coefficient A C ≤ L) :
    ((timePrecision L A C + 2:ℕ):ℝ) ≤ Real.exp L := by
  have hu := (digits_linear (by omega : 1 ≤ L) A C).trans (Nat.mul_le_mul_right L h)
  refine le_trans ?_ (PaddedTime.power_exp (by omega : 1 ≤ L) (by omega : (2*2)^2 ≤ L))
  rw [sq]
  exact_mod_cast hu

theorem bits_charge (hL : 240 ≤ L) (h : coefficient A C ≤ L) :
    ((timePrecision L A C + 2:ℕ):ℝ) * Real.exp (-(A+1+1)*L) ≤
      Real.exp (-(A+1)*L) := by
  refine (mul_le_mul_of_nonneg_right (digits_bound hL h) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem rounding_charge (hL : 240 ≤ L) (A : ℝ) :
    Real.exp (-(A+1)*L) + Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by
  have he : 2 ≤ Real.exp L := by
    linarith [Real.add_one_le_exp L, show (240:ℝ) ≤ L by exact_mod_cast hL]
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end FourierSchur.OriginalAlphabet.Retained

end
end

-- Original Alphabet Fixed Time
section

/-! # Original alphabet with fixed sampler and binary retained times

The two gate lists are common to the whole time register. The oscillators
in the inner block are still continuous. Their quantized input times carry
a proved linear precision budget.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model HaarLoops HaarPulse FockUnitary HaarFinalParam HaarDynamics
open PaddedPhysical (countPower preparation sum_control)
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {L K g r k l d j : ℕ} {A C : ℝ}

theorem hybrid_fixed_time
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hj : j ≤ d) (hj0 : 1 ≤ j) (dual : Bool)
    (h : designThreshold fixedLibrary (A+1+1) C ≤ L) (hs : (d:ℝ) ≤ Real.exp (C*L))
    (hK : 1 ≤ K) (hk : k ≤ K) (hk' : l ≤ K) :
    let a := growth C
    let b := bits L countPower d
    let e := size_eq hg hr
    let hw := width_le hg hr
    let hi := hj.trans hw
    let n := fixedLibrary.length L d a
    let u := fixedLibrary.choices b
    let q := seedPrecision L n (A+1+1)
    let key := fixedLibrary.seedBits e (threshold_start h) a q
    let D := fixedLibrary.sampler e (threshold_start h) a
    let J := physicalEncode k l g r e key (fixedLibrary.seedBits_injective e (threshold_start h) a q)
    let start := fun v => cleanPair k l g r (seedWidth n u q) e (pad k l (inside hi) hw v)
    ∃ c p : Circuit (dataSize k l b+seedWidth n u q),
      (∀ x : ℝ, |x| ≤ 1 →
        let y := digitalTime L A C x*((g*r:ℕ):ℝ)/d
        let m := if dual then (sequence L (A+1+1+1) (a+1) y).length else 0
        c.length + (dagger c).length + 2*m*p.length ≤ K*(digitalPolynomial (A+1+1) C).eval L) ∧
      ∀ (I : Type*) (x : I → ℝ), (∀ i, |x i| ≤ 1) → ∀ v : I → HaarPair.Space k l j d,
        HasSum (fun i => ‖v i‖^2) 1 →
        let T := fun i => hybridLoop k l g r D.n L (A+1+1) a (chosen_count hg) J
          (runData g r p) dual (digitalTime L A C (x i)*((g*r:ℕ):ℝ)/d)
        let w := fun i => QueryPrecision.evolution (interaction k l j d dual) d (x i) (v i)
        let err := fun i => ‖runData g r (dagger c) (T i (runData g r c (start (v i)))) -
          start (w i)‖
        (Summable fun i => err i^2) ∧ Real.sqrt (∑' i, err i^2) ≤ Real.exp (-A*L) := by
  intro a b e hw hi n u q key D J start
  obtain ⟨c,p,ht,he⟩ := hybrid_original fixedLibrary hg hr hj hj0 dual h hs hK hk hk'
  refine ⟨c,p,fun x hx => ht _ (QueryPrecision.time_bound _ hx),?_⟩
  intro I x hx v hv T w err
  let y := fun i => digitalTime L A C (x i)
  let Y := fun i => runData g r (dagger c) (T i (runData g r c (start (v i))))
  have hy (i : I) : |y i| ≤ 1 := QueryPrecision.time_bound _ (hx i)
  have hS (v w : HaarPair.Space k l j d) : ‖start v - start w‖ = ‖v-w‖ :=
    cleanPair_dist g r _ e hj hw v w
  exact time_composition hj (hj0.trans hj) (threshold_start h) dual hs A
    x hx v hv start hS Y (he I y hy v hv)

end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Process
section

/-! # Accumulating errors on one physical register, with all references retained -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.PulseSlot
open Model HaarTail PulseCompact PulseGrid
open scoped Classical Real
universe u
variable {n m M B P : ℕ} {α X : Type}

def executes (f : X → Space n) (R : X → X) (D : α → List α → X → ℝ)
    (steps P : ℕ) : Prop :=
  ∃ M, ∃ e : n ≤ M, ∃ U : Circuit M, U.length ≤ P ∧
    ∀ {I : Type u} {d : ℕ} (x : I → Fin d → X) (ε : ℝ),
      (∀ (a : α) (as : List α), let E := fun i => ∑ z, (D a as (x i z))^2
        Summable E ∧ √(∑' i, E i) ≤ ε) →
      CoherentBound (fun i z => defect U e (f (x i z)) (f (R (x i z)))) (steps*ε)

theorem executes.conjugate {f : X → Space n} {g : X → Space m} {R : X → X}
    {D : α → List α → X → ℝ} {s : ℕ} (h : executes.{u} g R D s P) (pre : Reach f g B) :
    executes.{u} f R D s (2*B+P) := by
  obtain ⟨W,e,U,hU,H⟩ := h
  obtain ⟨V,j,C,hC,he⟩ := exact_conjugate pre U e
  refine ⟨V,j,C,hC.trans (Nat.add_le_add_left hU _),?_⟩
  intro I d x ε hx
  simp only [CoherentBound,he]
  exact H x ε hx

theorem executes.weaken {f : X → Space n} {R : X → X}
    {D : α → List α → X → ℝ} {s P' : ℕ} (h : executes.{u} f R D s P) (hP : P ≤ P') :
    executes.{u} f R D s P' := by
  obtain ⟨W,e,U,hU,H⟩ := h
  exact ⟨W,e,U,hU.trans hP,H⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem run_groups (f : E → Space n) (T : α → E ≃ₗᵢ[ℂ] E) (D : α → E → ℝ)
    (as : List α) (e : n ≤ M) (U : α → Circuit M) (hc : ∀ a, (U a).length ≤ P)
    (h : ∀ a v, ‖defect (U a) e (f v) (f (T a v))‖ = D a v) :
    executes.{u} f (fun x => groupProduct T as x) (fun a l x => D a (groupProduct T l x))
      as.length (as.length*P) := by
  refine ⟨M,e,chain U as,chain_cost U as hc,?_⟩
  intro I d x ε hx
  let v := fun (l : List α) (i : I) (z : Fin d) => ReachPad e (f (groupProduct T l (x i z)))
  have H (l : List α) (a : α) : CircuitBound (U a) (v l) (v (a::l)) ε := by
    change CoherentBound (fun i z => defect (U a) e (f (groupProduct T l (x i z)))
      (f (T a (groupProduct T l (x i z))))) ε
    simp only [CoherentBound,h]
    exact hx a l
  exact chain_error U as v H

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Table
section

/-! # Exact routed input on a genuine row and all other rows left alongside it -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord NandCompiler
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic
open Finset
open scoped Classical
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

def signals (a : Word p) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Axis (2^p) (2^w) → ZMod (2^κ)) : Signals (2^w) κ τ :=
  ((y.1,dual,y.2.1,y.2.2.2,v),axesOf a z false,axesOf a z true)

def tableBits (q : Requests p m) (t : Fin m) (b : ℕ) (S : Signals (2^w) κ τ)
    (x : Source p w k) (v : Source p w l) :=
  code ((v,rest q t (b^2) x),S,(bank (b^2) q x).2 t)

theorem sliced_bits (hk : k ≤ K) (q : Requests p m) (hq : PulseRoute.Unique q)
    (t : Fin m) (ht : q t = some a) (b : ℕ)
    (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Axis (2^p) (2^w) → ZMod (2^κ)) (x : Distribution k l (2^w) a)
    (u : Source p w l) (j : Packed k (letters (2^w) a)) :
    let i := attach b u j
    let s := part m hk dual y v z x i
    concat (spectator q t (b^2) i)
      (code (ports ((s.row j.2.2).src b (cap_letters w) (by positivity)))) =
    tableBits q t b (signals a dual y v z) (order k (letters (2^w) a) j) u := by
  intro i s
  let R := register a dual y j.1.card v z
  let input := order k (letters (2^w) a) j
  have hr : rest q t (b^2) input = rest q t (b^2) (exampleWord i) :=
    rest_stable q hq t ht i j.2.2 rfl
  have he := bank_src b hk a R q hq t ht input
  have hj : packed a input = j := Equiv.symm_apply_apply _ _
  rw [hj] at he
  have hrow : s.row j.2.2 = ofPacked m hk a R j := rfl
  rw [hrow,he]
  change _ = code ((u,rest q t (b^2) input),signals a dual y v z,(bank (b^2) q input).2 t)
  conv_rhs => rw [GridFlagAux.code_pair,hr]
  rfl

end FourierSchur.PulseSlot

end
end

-- Pulse Slot All
section

/-! # Exactly g calls for the full list of g labels -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PulseSlot
open Model HaarTail PulseCompact
open scoped Classical
universe u
variable {n M g m P B : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem run_all (f : E → Space n) (T : Fin g → E ≃ₗᵢ[ℂ] E) (D : Fin g → E → ℝ)
    (e : n ≤ M) (U : Fin g → Circuit M) (hc : ∀ a, (U a).length ≤ P)
    (h : ∀ a v, ‖defect (U a) e (f v) (f (T a v))‖ = D a v)
    (y : E → Space m) (pre : Reach y f B) :
    executes.{u} y (fun x => groupProduct T Finset.univ.toList x) (fun a l x => D a (groupProduct T l x))
      g (2*B+g*P) := by
  have hs := run_groups.{u} f T D Finset.univ.toList e U hc h
  rw [Finset.length_toList,Finset.card_univ,Fintype.card_fin] at hs
  exact hs.conjugate pre

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Signals
section

/-! # The control bits for all groups are obtained by static wire selection -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseRoute RoutingRecord RoutingCircuit ShearGatesWords
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic ShearGatesDigits
open scoped Classical
variable {p w κ τ : ℕ} {A X : Type} [Encoding A]

abbrev Header (τ : ℕ) := Bool × Bool × Bool × Bool × BitVec (τ+2)
abbrev Tape (p w κ : ℕ) := Axis (2^p) (2^w) → BitVec κ
abbrev ControlData (p w κ τ : ℕ) := Header τ × Tape p w κ

def header (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2)) : Header τ :=
  (y.1,dual,y.2.1,y.2.2.2,v)

def tapeOf (z : Axis (2^p) (2^w) → ZMod (2^κ)) : Tape p w κ :=
  fun i => (toMod κ).symm (z i)

def side (G : Tape p w κ) (a : Word p) (arr : Bool) : Block (2^w) κ :=
  (fun i j => G ((arr,a,i,j),false),fun i j => G ((arr,a,i,j),true))

def spread (c : ControlData p w κ τ) (a : Word p) : Signals (2^w) κ τ :=
  (c.1,side c.2 a false,side c.2 a true)

theorem spread_at (a : Word p) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Axis (2^p) (2^w) → ZMod (2^κ)) :
    spread (header dual y v,tapeOf z) a = signals a dual y v z := rfl

theorem wire_side {src : X → A} {f : X → Tape p w κ} (h : From src f 0)
    (a : Word p) (arr : Bool) : From src (fun i => side (f i) a arr) 0 := by
  have hh (im : Bool) : From src
      (fun x => fun i j => f x ((arr,a,i,j),im)) 0 :=
    From.wires (fun i => From.wires (fun j => h.get ((arr,a,i,j),im)))
  exact (hh false).pair (hh true)

theorem wire_spread {src : X → A} {f : X → ControlData p w κ τ} (h : From src f 0) :
    From src (fun x => spread (f x)) 0 := by
  apply From.wires
  intro a
  exact h.fst.pair ((wire_side h.snd a false).pair (wire_side h.snd a true))

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Identity
section

/-! # One physical data table, with each routed word occurring exactly once -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord NandCompiler
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic SmallCycleControl HaarTail
open Finset
open scoped Classical
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

def tableState (q : Requests p m) (t : Fin m) (b : ℕ) (S : Signals (2^w) κ τ)
    (x : PairWords k l (2^p) (2^w) → ℂ) :=
  ∑ u, x u • ket (tableBits q t b S u.1 u.2)

theorem table_eq (hk : k ≤ K) (q : Requests p m) (hq : PulseRoute.Unique q)
    (t : Fin m) (ht : q t = some a) (b : ℕ)
    (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Axis (2^p) (2^w) → ZMod (2^κ)) (x : PairWords k l (2^p) (2^w) → ℂ) :
    routedInput hk q t b dual y v z (readRow a x) =
      tableState q t b (signals a dual y v z) x := by
  let D := readRow a x
  let F := fun (i : KeyFor k l w a) (j : Tableaux.Word i.2.1.card (2*2^w)) =>
    ket (concat (spectator q t (b^2) i)
      (code (ports (((part m hk dual y v z D i).row j).src b (cap_letters w) (by positivity)))))
  have he : routedInput hk q t b dual y v z D = ∑ i : KeyFor k l w a, ∑ j,
      branch b (D i.1 i.2.1 i.2.2.1) i.2.2.2 j • F i j := by
    simp only [routedInput,PulseCompact.join,TensorCall.controlled,one_smul,Slice.start,
      map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn,concat,F]
    rfl
  rw [he,expand_rows,tableState,Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [← Equiv.sum_comp (order k (letters (2^w) a))]
  apply sum_congr rfl
  intro j _
  unfold F
  rw [sliced_bits hk q hq t ht b dual y v z D u j]
  rfl

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Arrange
section

/-! # One stable sort for all occupied groups in the dense case -/
set_option autoImplicit false
set_option maxHeartbeats 740000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseRoute RoutingRecord RoutingCircuit NandCompiler
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic
open scoped Classical
variable {k l p w b κ τ : ℕ}

abbrev Before (k l p w κ τ : ℕ) := ControlData p w κ τ × Source p w k × Source p w l
abbrev After (k l p w b κ τ : ℕ) :=
  (ControlData p w κ τ × (Word p → Signals (2^w) κ τ)) × Source p w l ×
    PulseRoute.Layout p w k (2^p) (b^2)

def arrange (b : ℕ) (x : Before k l p w κ τ) : After k l p w b κ τ :=
  ((x.1,spread x.1),x.2.2,dense (b^2) x.2.1)

def arrangeCost (k l p w b κ τ : ℕ) :=
  192*(2+forwardCost p w k (2^p) (b^2)+reverseCost p w k (2^p) (b^2)) +
    3*(width (Before k l p w κ τ)+width (After k l p w b κ τ))

theorem arrange_forward (k l p w b κ τ : ℕ) :
    From (fun x : Before k l p w κ τ => x) (arrange b)
      (2+forwardCost p w k (2^p) (b^2)) := by
  have h := From.self (fun x : Before k l p w κ τ => x)
  have hs := (dense_forward p w k (b^2)).restrict (fun x : Before k l p w κ τ => x.2.1)
  exact ((h.fst.pair (wire_spread h.fst)).pair (h.snd.snd.pair (h.snd.fst.trans hs))).weaken (by omega)

theorem arrange_backward (k l p w b κ τ : ℕ) :
    From (arrange (k:=k) (l:=l) (p:=p) (w:=w) (κ:=κ) (τ:=τ) b)
      (fun x => x) (reverseCost p w k (2^p) (b^2)) := by
  have h := From.self (arrange (k:=k) (l:=l) (p:=p) (w:=w) (κ:=κ) (τ:=τ) b)
  have hs := (dense_backward p w k (b^2)).restrict (fun x : Before k l p w κ τ => x.2.1)
  have ht := h.snd.snd.trans hs
  exact (h.fst.fst.pair (ht.pair h.snd.fst)).weaken (by omega)

theorem arrange_circuit (k l p w b κ τ : ℕ) :
    Reach (fun x : Before k l p w κ τ => ket (code x))
      (fun x => ket (code (arrange b x))) (arrangeCost k l p w b κ τ) :=
  Reach.of_from (arrange_forward k l p w b κ τ) (arrange_backward k l p w b κ τ)

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Signals
section

/-!
# The four oscillator digits in a physical sparse slot

The incoming words represent occupation labels, with zero for the
vacuum. Their wires are regrouped into the two real / imaginary blocks
of the row gate. The local basis change belongs inside the selected
operation, so unused digits never go through a coordinate transform.
-/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model BitCircuit RoutingRecord RoutingCircuit
open PulseSparse (Quad fuse unfuse fuse_cost unfuse_cost)
open PulseSlot (Header Signals)
open ShearGatesWords (Block)
open LabelRankBits (toWord toWord_cost)
open scoped Classical
variable {p κ τ : ℕ} {X A : Type} [Encoding A]

def digit (x : Word κ) : BitVec κ := ⟨x⟩

theorem digit_cost (κ : ℕ) : HasCost (digit (κ:=κ)) 0 := by
  refine HasCost.rewire (fun i => Fin.cast (SortedJoin.width_word κ).symm i) ?_
  intro x
  funext i
  rw [Function.comp_apply,SortedJoin.code_word]
  exact BitVec.testBit_toNat (digit x)

def fields (x : Quad κ) (a : Bool) : Block 1 κ :=
  (fun _ _ => digit (x (a,false)),fun _ _ => digit (x (a,true)))

def signal (c : Header τ) (x : Word (4*κ)) : Signals 1 κ τ :=
  (c,fields (unfuse x) false,fields (unfuse x) true)

def labels (s : Signals 1 κ τ) : Quad κ
  | (false,false) => toWord (s.2.1.1 0 0)
  | (false,true) => toWord (s.2.1.2 0 0)
  | (true,false) => toWord (s.2.2.1 0 0)
  | (true,true) => toWord (s.2.2.2 0 0)

def recover (s : Signals 1 κ τ) : Word (4*κ) := fuse (labels s)

theorem recover_signal (c : Header τ) (x : Word (4*κ)) : recover (signal c x) = x := by
  have h : labels (signal c x) = unfuse x := by
    funext u
    rcases u with ⟨_|_,_|_⟩ <;> rfl
  rw [recover,h,PulseSparse.fuse_unfuse]

theorem read_fields {src : X → A} {f : X → Quad κ} (h : From src f 0) (a : Bool) :
    From src (fun x => fields (f x) a) 0 := by
  have g (u : Bool) : From src (fun x => fun _ _ : Fin 1 => digit (f x (a,u))) 0 := by
    apply From.wires
    intro _
    apply From.wires
    intro _
    exact (h.get (a,u)).map (digit_cost κ)
  exact (g false).pair (g true)

theorem read_signal {src : X → A} {c : X → Header τ} {f : X → Word (4*κ)}
    (hc : From src c 0) (h : From src f 0) :
    From src (fun x => signal (c x) (f x)) 0 := by
  have he := h.map (unfuse_cost κ)
  exact hc.pair ((read_fields he false).pair (read_fields he true))

theorem quad_join {src : X → A} {f : X → Quad κ}
    (h : ∀ i, From src (fun x => f x i) 0) : From src f 0 := by
  unfold From at h
  choose g hg e using h
  exact ⟨_,(HasCost.tabulate hg).mono (by simp),fun x => funext (fun i => e i x)⟩

theorem read_labels {src : X → A} {s : X → Signals 1 κ τ} (h : From src s 0) :
    From src (fun x => labels (s x)) 0 := by
  apply quad_join
  rintro ⟨_|_,_|_⟩
  · exact ((h.snd.fst.fst.get 0).get 0).map (toWord_cost κ)
  · exact ((h.snd.fst.snd.get 0).get 0).map (toWord_cost κ)
  · exact ((h.snd.snd.fst.get 0).get 0).map (toWord_cost κ)
  · exact ((h.snd.snd.snd.get 0).get 0).map (toWord_cost κ)

theorem read_recover {src : X → A} {s : X → Signals 1 κ τ} (h : From src s 0) :
    From src (fun x => recover (s x)) 0 :=
  (read_labels h).map (fuse_cost κ)

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Simulate
section

/-! #One and the same clean row gate works in every occupied position -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail
open scoped Classical
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

theorem compile (k m : ℕ) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N) :
    ∃ M, ∃ e : rowWidth k m b w κ τ ≤ M, ∃ V : Circuit M,
      V.length ≤ fullPrice K (2^widthN (k+m)) (2^(w+1)) (2^w) b κ τ + U.length ∧
      faithful hr hb h U e V :=
  Slice.unflagged (d:=2^widthN (k+m)) (by positivity) (cap_letters w) (by positivity) hr hb h U

theorem table_error (hk : k ≤ K) (q : Requests p m) (hq : PulseRoute.Unique q)
    (t : Fin m) (ht : q t = some a) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth k m b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Axis (2^p) (2^w) → ZMod (2^κ)) (x x' : PairWords k l (2^p) (2^w) → ℂ) :
    let n := idleWidth k l p w m b t
    let f := tableState (k:=k) (l:=l) q t b (signals a dual y v z)
    let L := width (Labels k l (2^p) (2^w))
    let g := assembled hr hb hk (address (k:=k) (l:=l) (r:=2^w) (a:=a)) dual y v z
    ‖defect (beside n V) (Nat.add_le_add_left e n) (f x) (f x')‖^2 =
      ‖defect (beside L U) (Nat.add_le_add_left h L) (g (readRow a x)) (g (readRow a x'))‖^2 := by
  intro n f L g
  unfold f
  rw [← table_eq hk q hq t ht b dual y v z x,← table_eq hk q hq t ht b dual y v z x']
  exact routed_error hk q hq t ht hr hb h U e V hf dual y v z (readRow a x) (readRow a x')

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Pack
section

/-!
# From the genuine opened sparse table to the row-gate registers

This conversion keeps only the address and mark at a spectator site.
The four digits themselves move to the signal register. Thus a row
operation may create or erase a nonzero oscillator digit.
-/
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model BitCircuit RoutingRecord RoutingCircuit
open PulseRoute (Source SparseOutput)
open PulseRoutePlace (Full Meta DataRow)
open PulseSlot (Header Signals)
open NandCompiler (ket)
open scoped Classical
variable {k l p m B κ τ : ℕ}

abbrev Prior (p m k l B κ τ : ℕ) := Header τ × SparseOutput p (4*κ) m k l B
abbrev Context (p m τ : ℕ) := Header τ × Bool × (Fin m → Word (p+1))
abbrev Spare (p l : ℕ) := Bool × Source p 0 l
abbrev Register (p m k l B κ τ : ℕ) :=
  Full (Flags (Context p m τ) m) (Signals 1 κ τ) (Spare p l)
    (Meta p 0 k m) (DataRow 0 k m B) m

def env (x : Prior p m k l B κ τ) : Flags (Context p m τ) m :=
  (x.2.1.1.2,x.1,x.2.1.1.1.1,fun j => (x.2.1.1.1.2 j).1)

def spread (x : Prior p m k l B κ τ) (j : Fin m) : Signals 1 κ τ :=
  signal x.1 (x.2.1.1.1.2 j).2

def pack (x : Prior p m k l B κ τ) : Register p m k l B κ τ :=
  ((env x,spread x),x.2.2,x.2.1.2)

theorem forward (p m k l B κ τ : ℕ) :
    From (fun x : Prior p m k l B κ τ => x) pack 0 := by
  let a := fun x : Prior p m k l B κ τ => x
  have h := From.self a
  have q := h.snd.fst.fst
  have hk : From a (fun x j => (x.2.1.1.1.2 j).1) 0 :=
    From.wires (fun j => (q.fst.snd.get j).fst)
  have he : From a env 0 := q.snd.pair (h.fst.pair (q.fst.fst.pair hk))
  have hs : From a spread 0 :=
    From.wires (fun j => read_signal h.fst (q.fst.snd.get j).snd)
  exact (he.pair hs).pair (h.snd.snd.pair h.snd.fst.snd)

theorem backward (p m k l B κ τ : ℕ) :
    From (pack (p:=p) (m:=m) (k:=k) (l:=l) (B:=B) (κ:=κ) (τ:=τ)) (fun x => x) 0 := by
  let a := pack (p:=p) (m:=m) (k:=k) (l:=l) (B:=B) (κ:=κ) (τ:=τ)
  have h := From.self a
  have e := h.fst.fst
  have hq : From a (fun x => x.2.1.1.1.2) 0 := by
    apply From.wires
    intro j
    have hh := (e.snd.snd.snd.get j).pair (read_recover (h.fst.snd.get j))
    refine SparseLookup.from_eq hh ?_
    intro x
    change ((x.2.1.1.1.2 j).1,recover (signal x.1 (x.2.1.1.1.2 j).2)) = _
    rw [recover_signal]
  exact e.snd.fst.pair ((((e.snd.snd.fst.pair hq).pair e.fst).pair h.snd.snd).pair h.snd.fst)

def packCost (p m k l B κ τ : ℕ) :=
  3*(width (Prior p m k l B κ τ) + width (Register p m k l B κ τ))

theorem arrange (p m k l B κ τ : ℕ) :
    Reach (fun x : Prior p m k l B κ τ => ket (code x))
      (fun x => ket (code (pack x))) (packCost p m k l B κ τ) := by
  apply (Reach.of_from (forward p m k l B κ τ) (backward p m k l B κ τ)).mono
  simp only [packCost,add_zero,mul_zero,zero_add,le_refl]

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Grid
section

/-! # Simultaneous action on the full coordinate register and all table entries -/
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail
open scoped Classical
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

abbrev GridAmplitudes (k l p w κ : ℕ) :=
  (Axis (2^p) (2^w) → ZMod (2^κ)) → PairWords k l (2^p) (2^w) → ℂ

def inputGrid (q : Requests p m) (t : Fin m) (b : ℕ)
    (a : Word p) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (x : GridAmplitudes k l p w κ) :=
  allCells (fun z => tableState q t b (signals a dual y v z) (x z))

def idealGrid (hk : k ≤ K) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (a : Word p) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (x : GridAmplitudes k l p w κ) :=
  allCells (fun z => assembled hr hb hk (address (k:=k) (l:=l) (r:=2^w) (a:=a)) dual y v z
    (readRow a (x z)))

theorem table_grid_error (hk : k ≤ K) (q : Requests p m) (hq : PulseRoute.Unique q)
    (t : Fin m) (ht : q t = some a) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth k m b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2)) (x x' : GridAmplitudes k l p w κ) :
    let n := idleWidth k l p w m b t
    let f := inputGrid (k:=k) (l:=l) (w:=w) (κ:=κ) q t b a dual y v
    let L := width (Labels k l (2^p) (2^w))
    let g := idealGrid (l:=l) (κ:=κ) hk hr hb a dual y v
    let j := gridBits (2^p) (2^w) κ
    ‖defect (beside j (beside n V)) (Nat.add_le_add_left (Nat.add_le_add_left e n) j) (f x) (f x')‖ =
      ‖defect (beside j (beside L U)) (Nat.add_le_add_left (Nat.add_le_add_left h L) j) (g x) (g x')‖ := by
  intro n f L g j
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  unfold f g inputGrid idealGrid
  rw [allCells_error _ _ _ (Nat.add_le_add_left e n),allCells_error _ _ _ (Nat.add_le_add_left h L)]
  exact Finset.sum_congr rfl (fun z _ => table_error hk q hq t ht hr hb h U e V hf dual y v z (x z) (x' z))

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Route
section

/-! # The two physical orientations from the compressed occupation table -/
set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model BitCircuit
open PulseSlot (Header)
open PulseSparse (Carrier src)
open PulseRoute (left right left_circuit right_circuit sparsePrice)
open NandCompiler (ket)
open scoped Classical
variable {k l K p m B κ τ : ℕ}

abbrev Input (p m k l κ τ : ℕ) := Header τ × Carrier p (4*κ) m k l

def start (v : Input p m k l κ τ) := (v.1,src v.2)
def first (K B : ℕ) (v : Input p m k l κ τ) : Register p m k l B κ τ :=
  pack (v.1,left K B v.2)
def second (K B : ℕ) (v : Input p m k l κ τ) : Register p m l k B κ τ :=
  pack (v.1,right K B v.2)

def price (K p m k l B κ τ : ℕ) :=
  sparsePrice p (4*κ) m k l K B + packCost p m k l B κ τ

theorem carry {X H L R : Type} [Encoding H] [Encoding L] [Encoding R] {n : ℕ}
    {x : X → L} {y : X → R}
    (h : Reach (fun i => ket (code (x i))) (fun i => ket (code (y i))) n) :
    Reach (fun i : H × X => ket (code (i.1,x i.2)))
      (fun i => ket (code (i.1,y i.2))) n := by
  have ht := (h.reindex (fun i : H × X => i.2)).left (fun i => code i.1)
  simp only [ShuffleLift.slot_ket,GridFlagAux.pack_turn,← GridFlagAux.code_pair] at ht
  exact ht

theorem add_pack {X L : Type} [Encoding L] {n : ℕ} (τ : ℕ)
    (x : X → L) (y : X → PulseRoute.SparseOutput p (4*κ) m k l B)
    (h : Reach (fun i => ket (code (x i))) (fun i => ket (code (y i))) n) :
    Reach (fun i : Header τ × X => ket (code (i.1,x i.2)))
      (fun i => ket (code (pack (i.1,y i.2)))) (n + packCost p m k l B κ τ) :=
  (carry (H:=Header τ) (x:=x) (y:=y) h).trans
    ((arrange p m k l B κ τ).reindex (fun i : Header τ × X => (i.1,y i.2)))

theorem first_reach (K p m k l B κ τ : ℕ) :
    Reach (fun i : Header τ × Carrier p (4*κ) m k l => ket (code (i.1,src i.2)))
      (fun i => ket (code (pack (i.1,left K B i.2))))
      (sparsePrice p (4*κ) m k l K B + packCost p m k l B κ τ) :=
  add_pack τ src (left K B) (left_circuit p (4*κ) m k l K B)

theorem second_reach (K p m k l B κ τ : ℕ) :
    Reach (fun i : Header τ × Carrier p (4*κ) m k l => ket (code (i.1,src i.2)))
      (fun i => ket (code (pack (i.1,right K B i.2))))
      (sparsePrice p (4*κ) m l k K B + packCost p m l k B κ τ) :=
  add_pack τ src (right K B) (right_circuit p (4*κ) m k l K B)

def state {X V I : Type} [Encoding V] [Fintype I] (u : X → V) (v : I → X) (x : I → ℂ) :=
  ∑ i, x i • ket (code (u (v i)))

theorem coherent {X L R I : Type} [Encoding L] [Encoding R] [Fintype I] {n : ℕ}
    {x : X → L} {y : X → R}
    (h : Reach (fun i => ket (code (x i))) (fun i => ket (code (y i))) n) :
    Reach (fun i : (I → X) × (I → ℂ) => state x i.1 i.2)
      (fun i => state y i.1 i.2) n := by
  obtain ⟨M,hx,hy,h₁,h₂,c,hc,he⟩ := h
  refine ⟨M,hx,hy,h₁,h₂,c,hc,?_⟩
  intro i
  simp only [state,map_sum,map_smul,he]

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Sparse Place Inactive
section

/-! # Inactive oscillators and every overflow branch are exact bypasses -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model BitCircuit
open PulseSlot (Signals)
open PulseRoutePlace (Meta DataRow)
open NandCompiler (ket)
open scoped Classical
variable {k l p m B κ τ M : ℕ}

abbrev rowWidth (k m B κ τ : ℕ) := width (Signals 1 κ τ × DataRow 0 k m B)

abbrev fullWidth (p m k l B κ τ M : ℕ) :=
  width (Register p m k l B κ τ) + (M-rowWidth k m B κ τ)

def stage (p l : ℕ) (h : rowWidth k m B κ τ ≤ M) (D : Circuit (M+1)) (t : Fin m) :
    Circuit (fullWidth p m k l B κ τ M) :=
  atSlot (Context p m τ) (Signals 1 κ τ) (Spare p l) (Meta p 0 k m) (DataRow 0 k m B) t h D

def program (p l : ℕ) (h : rowWidth k m B κ τ ≤ M) (D : Circuit (M+1)) :
    Circuit (fullWidth p m k l B κ τ M) :=
  sweep (Context p m τ) (Signals 1 κ τ) (Spare p l) (Meta p 0 k m) (DataRow 0 k m B) h D
    (List.finRange m)

theorem program_length (p l : ℕ) (h : rowWidth k m B κ τ ≤ M) (D : Circuit (M+1)) :
    (program p l h D).length = m * D.length := by
  rw [program,sweep_length,List.length_finRange]

theorem program_charge (p l : ℕ) (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : D.length ≤ 22*U.length) :
    (program p l h D).length ≤ m * (22*U.length) := by
  rw [program_length]
  exact Nat.mul_le_mul_left _ hd

def padded (M : ℕ) (x : Register p m k l B κ τ) :=
  ReachPad (Nat.le_add_right _ (M-rowWidth k m B κ τ)) (ket (code x))

theorem stage_exact (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (t : Fin m) (x : Register p m k l B κ τ) :
    run (stage p l h D t) (padded M x) =
      if x.1.1.1 t then run (PulseRoutePlace.placed (Flags (Context p m τ) m) (Signals 1 κ τ)
        (Spare p l) (Meta p 0 k m) (DataRow 0 k m B) t h U) (padded M x)
      else padded M x :=
  run_ket t h U D hd x.1.1 x.1.2 x.2

theorem stage_off (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (t : Fin m) (x : Register p m k l B κ τ)
    (ho : x.1.1.1 t = false) : run (stage p l h D t) (padded M x) = padded M x := by
  rw [stage_exact h U D hd,ho,if_neg (by decide)]

theorem program_off (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (x : Register p m k l B κ τ)
    (ho : ∀ t, x.1.1.1 t = false) : run (program p l h D) (padded M x) = padded M x :=
  bypass _ _ _ _ _ h U D hd (List.finRange m) x.1.1 x.1.2 x.2 (fun t _ => ho t)

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Wave
section

/-! # The same unflagged table gate for the two orientations and all grid points -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

def wavesLeft (κ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (v : W k l (2^p) (2^w)) : GridAmplitudes k l p w κ :=
  let op := chosen (2^w) hg dual y
  let T := basisMap k l (2^p) (2^w) op.momentum
  fun z ij => (routeBasis k l op (average (T v) z)).val ij

theorem wavesLeft_error (hk : k ≤ K) (q : Requests p m) (hq : PulseRoute.Unique q)
    (t : Fin m) (ht : q t = some a) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth k m b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (u : ℝ)
    (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := fun ψ => inputGrid q t b a dual y (clockWord τ u)
      (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y ψ)
    let n := idleWidth k l p w m b t
    let j := gridBits (2^p) (2^w) κ
    ‖defect (beside j (beside n V)) (Nat.add_le_add_left (Nat.add_le_add_left e n) j)
        (f v) (f (guardedBlock k l op b u a v))‖ =
      costLeft (k:=k) (l:=l) hr hb h U hg a dual y hk u v := by
  intro op f n j
  exact table_grid_error hk q hq t ht hr hb h U e V hf dual y (clockWord τ u)
    (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y v)
    (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y (guardedBlock k l op b u a v))

def wavesRight (κ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (v : W k l (2^p) (2^w)) : GridAmplitudes l k p w κ :=
  let op := chosen (2^w) hg dual y
  let T := basisMap k l (2^p) (2^w) op.momentum
  fun z ij => (routeBasis k l op (average (T v) z)).val ij.swap

theorem wavesRight_error (hk : l ≤ K) (q : Requests p m) (hq : PulseRoute.Unique q)
    (t : Fin m) (ht : q t = some a) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth l m b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (u : ℝ)
    (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := fun ψ => inputGrid q t b a dual y (clockWord τ u)
      (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y ψ)
    let n := idleWidth l k p w m b t
    let j := gridBits (2^p) (2^w) κ
    ‖defect (beside j (beside n V)) (Nat.add_le_add_left (Nat.add_le_add_left e n) j)
        (f v) (f (guardedBlock k l op b u a v))‖ =
      costRight (k:=k) (l:=l) hr hb h U hg a dual y hk u v := by
  intro op f n j
  exact table_grid_error hk q hq t ht hr hb h U e V hf dual y (clockWord τ u)
    (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y v)
    (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y (guardedBlock k l op b u a v))

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Sandwich
section

/-! # One physical basis change and its adjoint surrounding the entire sorted table -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseGrid PulseCompact
open scoped Classical Real
variable {I : Type*} {n M d : ℕ} {ε σ δ : ℝ}

def wrap (e : n ≤ M) (B : Circuit n) (V : Circuit M) :=
  extendCircuit e B ++ V ++ dagger (extendCircuit e B)

theorem wrap_length (e : n ≤ M) (B : Circuit n) (V : Circuit M) :
    (wrap e B V).length = 2*B.length + V.length := by
  rw [wrap,append_cost,append_cost,dagger_cost,extend_length]
  omega

theorem wrap_bound (e : n ≤ M) (B : Circuit n) (V : Circuit M)
    (x y z w v : I → Fin d → Space n)
    (hx : CircuitBound B x y δ)
    (hy : CoherentBound (fun i j => defect V e (y i j) (z i j)) ε)
    (hz : CoherentBound (fun i j => z i j - w i j) σ)
    (hw : CircuitBound (dagger B) w v δ) :
    CoherentBound (fun i j => defect (wrap e B V) e (x i j) (v i j)) (2*δ+ε+σ) := by
  have hb : CircuitBound V (padColumns e y) (padColumns e z) ε := hy
  have ht : CircuitBound (extendCircuit e B ++ V) (padColumns e x) (padColumns e w) (δ+ε+σ) :=
    coherent_triangle (x:=fun i j => run (extendCircuit e B ++ V) (padColumns e x i j))
      (y:=padColumns e z) (z:=padColumns e w) (circuit_append (extend_bound e hx) hb)
      (pad_error e hz)
  have hv : CircuitBound B v w δ := by
    simpa only [CircuitBound,CoherentBound,adjoint_error] using hw
  have hc := circuit_append ht (circuit_reverse (extend_bound e hv))
  exact ⟨hc.1,hc.2.trans_eq (by ring)⟩

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Cost
section

/-! # Explicit bit counts with one copy of the metadata and one unselected word -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model BitCircuit RoutingRecord
open PulseSlot (Header Signals)
open PulseRoute (outputWidth widthN)
open PulseRoutePlace (DataRow Meta)
open scoped Classical
variable {k l K p m B κ τ h T : ℕ}

theorem head_width (τ : ℕ) : width (Header τ) = τ+6 := by
  change 1+(1+(1+(1+(τ+2)))) = _
  omega

theorem signal_width (κ τ : ℕ) : width (Signals 1 κ τ) = τ+6+4*κ := by
  change width (Header τ) + ((Fintype.card (Fin 1)*(Fintype.card (Fin 1)*κ) +
    Fintype.card (Fin 1)*(Fintype.card (Fin 1)*κ)) + (Fintype.card (Fin 1)*(Fintype.card (Fin 1)*κ) +
    Fintype.card (Fin 1)*(Fintype.card (Fin 1)*κ))) = _
  rw [head_width,Fintype.card_fin]
  ring

theorem prior_width (p m k l B κ τ : ℕ) :
    width (Prior p m k l B κ τ) =
      τ+6 + (((1+m*(p+1+4*κ)+m)+outputWidth p 0 k m B)+(1+l*(p+1))) := by
  rw [width_product,head_width,PulseRoute.sparse_output_width]

theorem context_width (p m τ : ℕ) :
    width (Flags (Context p m τ) m) = m + (τ+6 + (1+m*(p+1))) := by
  rw [width_product,width_function,Fintype.card_fin,width_product,head_width,
    width_product,width_function,Fintype.card_fin,SortedJoin.width_word]
  change m*1 + _ = _
  rw [mul_one]
  rfl

theorem register_width (p m k l B κ τ : ℕ) :
    width (Register p m k l B κ τ) =
      (m+(τ+6+(1+m*(p+1)))+m*(τ+6+4*κ)) + (1+l*(p+1)+outputWidth p 0 k m B) := by
  change (width (Flags (Context p m τ) m) + width (Fin m → Signals 1 κ τ)) +
    (1+width (PulseRoute.Source p 0 l)+width (PulseRoute.Layout p 0 k m B)) = _
  rw [context_width,width_function,Fintype.card_fin,signal_width,
    PulseRoute.source_width,PulseRoute.output_width]

theorem pack_formula (p m k l B κ τ : ℕ) :
    packCost p m k l B κ τ =
      3*(2*(τ+8+l*(p+1) + outputWidth p 0 k m B) + m*(2*(p+2+4*κ)+τ+6)) := by
  rw [packCost,prior_width,register_width]
  ring

def wireRate (p h B : ℕ) :=
  (h*(p+1) + (p+(1+h+p+1))) + h*(1+h+p+B)

theorem count_bound (hs : K < 2^p) (hk : k ≤ K) (h : ℕ) :
    widthN (k+h*K) ≤ 1+h+p := by
  apply Nat.clog_le_of_le_pow
  have hx : (h+1)*K < 2^h * 2^p :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hs (Nat.succ_pos h))
      (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=h)))
  rw [pow_add,pow_add,pow_one,mul_assoc]
  rw [add_mul,one_mul] at hx
  omega

theorem output_bound (hs : K < 2^p) (hk : k ≤ K) (h B : ℕ) :
    outputWidth p 0 k (h*K) B ≤ K*wireRate p h B := by
  have e := count_bound hs hk h
  unfold outputWidth
  rw [zero_add,mul_one]
  refine (Nat.add_le_add
    (Nat.add_le_add (le_refl _)
      (Nat.mul_le_mul hk (Nat.add_le_add_left (Nat.add_le_add_right e _) _)))
    (Nat.mul_le_mul_left (h*K) (Nat.add_le_add_right e B))).trans_eq ?_
  unfold wireRate
  ring

def packRate (p h B κ τ : ℕ) :=
  3*(2*(τ+8+(p+1)+wireRate p h B) + h*(2*(p+2+4*κ)+τ+6))

theorem pack_bound (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K) (h B κ τ : ℕ) :
    packCost p (h*K) k l B κ τ ≤ K*packRate p h B κ τ := by
  rw [pack_formula]
  have e₀ : τ+8 ≤ K * (τ+8) := Nat.le_mul_of_pos_left _ hK
  have e₁ := Nat.mul_le_mul_right (p+1) hl
  have e₂ := output_bound hs hk h B
  have he := Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.add_le_add e₀ e₁) e₂)
  refine (Nat.mul_le_mul_left 3 (Nat.add_le_add_right he _)).trans_eq ?_
  unfold packRate
  ring

def routeRate (p d h T κ τ : ℕ) :=
  PulseRoute.rate p (4*κ) d h T + packRate p h ((2*T)^2) κ τ

theorem price_bound (hs : K < 2^p) (hK : 0 < K) (hh : 0 < h)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T) (κ τ : ℕ) :
    price K p (h*K) k l ((2*T)^2) κ τ ≤ K*routeRate p (Nat.clog 2 K) h T κ τ := by
  have he := PulseRoute.sparse_bound (4*κ) hs hK hh hk hl hT
  rw [PulseRoute.cap,Moments.sparse_group_size hs.le,mul_one] at he
  rw [price,routeRate,mul_add]
  exact Nat.add_le_add he (pack_bound hs hK hk hl h _ κ τ)

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Sparse Place Joint
section

/-! # Execution on the genuine union, including zero insertion and flagged bypass -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model BitCircuit RoutingRecord
open PulseSlot (Header)
open PulseSparse (Carrier src frame selected blocked opened selected_iff selected_bypass)
open PulseRoute (slots slots_iff)
open scoped Classical
variable {k l K p m B κ τ M : ℕ}

theorem first_off (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (t : Fin m) (v : Input p m k l κ τ)
    (ho : selected (frame K v.2) t = false) :
    run (stage p l h D t) (padded M (first K B v)) = padded M (first K B v) :=
  stage_off h U D hd t (first K B v) ho

theorem second_off (K : ℕ) (h : rowWidth l m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (t : Fin m) (v : Input p m k l κ τ)
    (ho : selected (frame K v.2) t = false) :
    run (stage p k h D t) (padded M (second K B v)) = padded M (second K B v) :=
  stage_off h U D hd t (second K B v) ho

theorem first_overflow (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (v : Input p m k l κ τ)
    (hb : blocked (frame K v.2) = true) :
    run (program p l h D) (padded M (first K B v)) = padded M (first K B v) :=
  program_off h U D hd (first K B v) (selected_bypass _ hb)

theorem second_overflow (K : ℕ) (h : rowWidth l m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (v : Input p m k l κ τ)
    (hb : blocked (frame K v.2) = true) :
    run (program p k h D) (padded M (second K B v)) = padded M (second K B v) :=
  program_off h U D hd (second K B v) (selected_bypass _ hb)

theorem live_value (q : PulseSparse.Frame p (4*κ) m K) (c : Header τ)
    (t : Fin m) (a : Word p) (ht : slots q t = some a) :
    selected q t = true ∧
    recover (signal c ((opened q).2.1 t).2) = q.x a := by
  obtain ⟨hf,hk⟩ := (slots_iff q t a).mp ht
  exact ⟨hf,(recover_signal _ _).trans ((PulseSparse.opened_rep q).value t a hk).2⟩

theorem first_live (K B : ℕ) (v : Input p m k l κ τ) (t : Fin m) (a : Word p)
    (ht : slots (frame K v.2) t = some a) :
    (first K B v).1.1.1 t = true ∧ recover ((first K B v).1.2 t) = v.2.x a :=
  live_value (frame K v.2) v.1 t a ht

theorem second_live (K B : ℕ) (v : Input p m k l κ τ) (t : Fin m) (a : Word p)
    (ht : slots (frame K v.2) t = some a) :
    (second K B v).1.1.1 t = true ∧ recover ((second K B v).1.2 t) = v.2.x a :=
  live_value (frame K v.2) v.1 t a ht

theorem inactive (q : PulseSparse.Frame p (4*κ) m K) (t : Fin m)
    (hn : ∀ a, slots q t ≠ some a) : selected q t = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨_,a,_,ha⟩ := (selected_iff q t).mp h
  exact hn a ((slots_iff q t a).mpr ⟨h,ha⟩)

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Layout
section

/-! # A common register layout for all group calls -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail
open PulseRoutePlace
open scoped Classical
variable {K k l p w m b N κ τ M : ℕ}

abbrev Meta (p w k m : ℕ) :=
  (Fin m → Word (p+1)) × (Fin k → Word p × Count (k+m) × Word (w+1))

abbrev Cell (k w m b : ℕ) := Count (k+m) × (Fin (b^2) → Word (w+1))

abbrev Cells (p w κ : ℕ) := Axis (2^p) (2^w) → ZMod (2^κ)

def controls (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2)) (z : Cells p w κ) :
    ControlData p w κ τ := (header dual y v,tapeOf z)

def payload (b : ℕ) (u : PairWords k l (2^p) (2^w)) :
    Payload (Source p w l) (Meta p w k (2^p)) (Cell k w (2^p) b) (2^p) :=
  (u.2,dense (b^2) u.1)

def batch (b : ℕ) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (x : GridAmplitudes k l p w κ) : Space (width (After k l p w b κ τ)) :=
  ∑ z, physical (controls dual y v z) (spread (controls dual y v z)) (payload b) (x z)

def callOn (l : ℕ) (t : Word p) (e : rowWidth k (2^p) b w κ τ ≤ M) (V : Circuit M) :=
  placed (ControlData p w κ τ) (Signals (2^w) κ τ) (Source p w l) (Meta p w k (2^p))
    (Cell k w (2^p) b) t e V

theorem call_length (l : ℕ) (t : Word p) (e : rowWidth k (2^p) b w κ τ ≤ M)
    (V : Circuit M) : (callOn (k:=k) (w:=w) (κ:=κ) (τ:=τ) (b:=b) l t e V).length = V.length :=
  placed_length _ _ _ _ _ t e V

theorem ctrl_inj (t : Word p) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2)) :
    Function.Injective (fun z : Cells p w κ =>
      label t (controls dual y v z) (spread (controls dual y v z))) := by
  intro z z' he
  apply grid_inj (2^p) (2^w) κ
  have h := congrArg Prod.snd (congrArg Prod.fst he)
  exact congrArg code h

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Transition
section

/-! # Total error of a single globally routed pulse, including both physical basis changes -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot
open PulseGrid
open Model Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}

theorem transition
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero (g*r) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h+1 ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h+1, |t i| ≤ duration L c)
    (hA : 0 < A) (he : Real.exp (A+4*(a+1)) ≤ L) (d : Bool)
    {M : ℕ} (V : Circuit M) (hw : basisWidth (2*clockDepth a A L c) k l g r ≤ M)
    (hV : let κ := 2*clockDepth a A L c
          let op := chosen r (chosen_count hg) dual
          let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h
          let f := inBasisCells κ k l (op (p h))
          let R := groupedPulse k l (op (p h)) (capacity r L c) (t h)
          CoherentBound (fun i z => defect V hw (f (v i z)) (f (R (v i z)))) (g*Real.exp (-(A*L)))) :
    let κ := 2*clockDepth a A L c
    let op := chosen r (chosen_count hg) dual
    let v := fun j i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t j
    let B := physicalStep κ k l (b:=bits L c D - Moments.groupBits K (bits L c D))
      (t:=Moments.groupBits K (bits L c D)) hg hr (p h) d
    let Q := wrap hw B V
    let X := fun j i z => initialGrid κ k l g r d (v j i z)
    CoherentBound (fun i z => defect Q hw (X h i z) (X (h+1) i z))
      (4*Real.exp (-(A*L)) + g*Real.exp (-(A*L))) := by
  intro κ op v B Q X
  let y := fun as i z => prefixCells κ k l (capacity r L c) (op (p h)) (t h) as (v h i z)
  let w := fun i z => inBasisCells κ k l (op (p h)) (v (h+1) i z)
  have hh' : h ≤ cap L c := (Nat.le_succ _).trans hh
  have ht' : ∀ i < h, |t i| ≤ duration L c := fun i hi => ht i (Nat.lt_succ_of_lt hi)
  have hz := (step_reference (k:=k) (l:=l) (h:=h) hg hr dual dist x p t hL ha hD
      hh' hk hk' hx ht' (p h) d hA).1
  have h₀ : CircuitBound B (X h) (y []) (Real.exp (-(A*L))) := by
    simp only [y,prefix_empty]
    exact hz
  have hr' := (step_reference (k:=k) (l:=l) (h:=h+1) hg hr dual dist x p t hL ha hD
      hh hk hk' hx ht (p h) d hA).2
  have h₁ : CircuitBound (dagger B) w (X (h+1)) (Real.exp (-(A*L))) := hr'
  have h₂ := guard_transition (k:=k) (l:=l) (h:=h) κ hg hr dual dist x p t
    hL ha hl hD hC hd hh' hk hk' hx ht' he
  have h₃ := wrap_bound hw B V (X h) (y []) (y Finset.univ.toList) w (X (h+1)) h₀ hV h₂ h₁
  exact ⟨h₃.1,h₃.2.trans_eq (by ring)⟩

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Error
section

/-!
# Returning to compressed storage

The same compiled circuit covers arbitrary finite superpositions on
both sides, including two different indexing sets. The equality concerns
the entire state, including every inactive oscillator and work wire.
-/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model BitCircuit
open PulseCompact (defect exact_conjugate)
open NandCompiler (ket)
open scoped Classical
variable {k l p m B κ τ M n N : ℕ}
variable {X L R : Type} [Encoding L] [Encoding R]

def Matches (x : X → L) (y : X → R) (u : Space (width L)) (v : Space (width R)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (f : I → X) (a : I → ℂ), u = state x f a ∧ v = state y f a

abbrev Matched (x : X → L) (y : X → R) :=
  {p : Space (width L) × Space (width R) // Matches x y p.1 p.2}

theorem basis_matches (x : X → L) (y : X → R) (i : X) :
    Matches x y (ket (code (x i))) (ket (code (y i))) := by
  refine ⟨Unit,inferInstance,fun _ => i,fun _ => 1,?_⟩
  simp [state]

theorem linear_reach {x : X → L} {y : X → R}
    (h : Reach (fun i => ket (code (x i))) (fun i => ket (code (y i))) n) :
    Reach (fun i : Matched x y => i.val.1) (fun i => i.val.2) n := by
  obtain ⟨M,hx,hy,h₁,h₂,c,hc,he⟩ := h
  refine ⟨M,hx,hy,h₁,h₂,c,hc,?_⟩
  rintro ⟨⟨u,v⟩,I,fi,f,a,hu,hv⟩
  dsimp only at hu hv ⊢
  rw [hu,hv]
  simp only [state,map_sum,map_smul,he]

def SameError (x : X → L) (y : X → R) (h : width R ≤ M) (D : Circuit M)
    (e : width L ≤ N) (C : Circuit N) : Prop :=
  ∀ u v u' v', Matches x y u v → Matches x y u' v' →
    ‖defect C e u u'‖ = ‖defect D h v v'‖

theorem SameError.bypass {x : X → L} {y : X → R} {h : width R ≤ M} {D : Circuit M}
    {e : width L ≤ N} {C : Circuit N} (hc : SameError x y h D e C) (i : X)
    (ho : run D (ReachPad h (ket (code (y i)))) = ReachPad h (ket (code (y i)))) :
    run C (ReachPad e (ket (code (x i)))) = ReachPad e (ket (code (x i))) := by
  have he := hc _ _ _ _ (basis_matches x y i) (basis_matches x y i)
  rw [defect,defect,ho,sub_self,norm_zero,norm_eq_zero,sub_eq_zero] at he
  exact he

theorem finish {x : X → L} {y : X → R}
    (pre : Reach (fun i => ket (code (x i))) (fun i => ket (code (y i))) n)
    (h : width R ≤ M) (D : Circuit M) :
    ∃ N, ∃ e : width L ≤ N, ∃ C : Circuit N, C.length ≤ 2*n + D.length ∧ SameError x y h D e C := by
  obtain ⟨N,e,C,hc,he⟩ := exact_conjugate (linear_reach (x:=x) (y:=y) pre) D h
  exact ⟨N,e,C,hc,fun u v u' v' ht ht' => he ⟨(u,v),ht⟩ ⟨(u',v'),ht'⟩⟩

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Load
section

/-! # Loading a header and performing just one sort on the entire superposition -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit NandCompiler PulseCompact PulseRoute RoutingRecord RoutingCircuit
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail
open scoped Classical
variable {k l p w b κ τ : ℕ} {Y : Type} [Encoding Y]

abbrev Words (k l p w : ℕ) := PairWords k l (2^p) (2^w)

def bare (F : Words k l p w → Y) (x : GridAmplitudes k l p w κ) :
    Space (width (Tape p w κ × Y)) :=
  ∑ z, ∑ u, x z u • ket (code (tapeOf z,F u))

def loadCost (Y : Type) [Encoding Y] (k l p w b κ τ : ℕ) :=
  192*(2+0)+3*(width (Tape p w κ × Y)+width (Before k l p w κ τ)) +
    arrangeCost k l p w b κ τ

theorem load_ket (F : Words k l p w → Y) (h : From F (fun u => u) 0)
    (h' : From (fun u => u) F 0) (b : ℕ) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2)) :
    Reach (fun i : Cells p w κ × Words k l p w => ket (code (tapeOf i.1,F i.2)))
      (fun i => ket (code (arrange b (controls dual y v i.1,i.2))))
      (loadCost Y k l p w b κ τ) := by
  let f := fun i : Cells p w κ × Words k l p w => (tapeOf i.1,F i.2)
  let g := fun i : Cells p w κ × Words k l p w => (controls dual y v i.1,i.2)
  have hf := From.self f
  have hg := From.self g
  have hu : From f g 2 :=
    ((PulseSparse.constant f (header dual y v)).pair hf.fst).pair
      (hf.snd.trans (h.restrict Prod.snd))
  have hv : From g f 0 := hg.fst.snd.pair (hg.snd.trans (h'.restrict Prod.snd))
  exact (Reach.of_from hu hv).trans ((arrange_circuit k l p w b κ τ).reindex g)

theorem load (F : Words k l p w → Y) (h : From F (fun u => u) 0)
    (h' : From (fun u => u) F 0) (b : ℕ) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2)) :
    Reach (bare (κ:=κ) F) (batch b dual y v) (loadCost Y k l p w b κ τ) := by
  obtain ⟨N,a,c,ha,hc,U,hU,H⟩ := load_ket (κ:=κ) F h h' b dual y v
  refine ⟨N,a,c,ha,hc,U,hU,?_⟩
  intro x
  unfold bare batch PulseRoutePlace.physical
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun i _ => ?_))
  exact congrArg (fun v => x z i • v) (H (z,i))

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Placed
section

/-! # Charging a single use at its actual position in the full table -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail
open scoped Classical
variable {K k l p w m b N κ τ M : ℕ}

abbrev wide (k l p w b κ τ M : ℕ) := width (After k l p w b κ τ) +
  (M-rowWidth k (2^p) b w κ τ)

def put (l : ℕ) (e : rowWidth k (2^p) b w κ τ ≤ M) (V : Circuit M) (t : Word p) :
    Circuit (wide k l p w b κ τ M) :=
  callOn (k:=k) (w:=w) (κ:=κ) (τ:=τ) (b:=b) l t e V

theorem put_length (l : ℕ) (e : rowWidth k (2^p) b w κ τ ≤ M) (V : Circuit M) (t : Word p) :
    (put (k:=k) (w:=w) (κ:=κ) (τ:=τ) (b:=b) l e V t).length = V.length :=
  call_length _ t e V

theorem inputGrid_eq (t : Word p) (b : ℕ) (dual : Bool) (y : PulseChoice)
    (v : BitVec (τ+2)) (x : GridAmplitudes k l p w κ) :
    PulseRoutePlace.tableGrid t (fun z => spread (controls dual y v z)) (payload b) x =
      inputGrid (allGroups p) t b t dual y v x := by
  rfl

theorem place_error (t : Word p) (e : rowWidth k (2^p) b w κ τ ≤ M) (V : Circuit M)
    (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2)) (x x' : GridAmplitudes k l p w κ) :
    let n := idleWidth k l p w (2^p) b t
    let j := gridBits (2^p) (2^w) κ
    let f := inputGrid (k:=k) (l:=l) (w:=w) (κ:=κ) (allGroups p) t b t dual y v
    let W := put (k:=k) (w:=w) (κ:=κ) (τ:=τ) (b:=b) l e V t
    ‖defect W (Nat.le_add_right _ _) (batch b dual y v x) (batch b dual y v x')‖ =
      ‖defect (beside j (beside n V)) (Nat.add_le_add_left (Nat.add_le_add_left e n) j)
        (f x) (f x')‖ := by
  intro n j f W
  have H := PulseRoutePlace.grid_error (g:=2^p) (r:=2^w) (κ:=κ)
    (S:=Signals (2^w) κ τ) (V:=Source p w l) (D:=Meta p w k (2^p))
    (R:=Cell k w (2^p) b) (H:=Header τ) t e V (fun _ => header dual y v)
    (fun z => spread (controls dual y v z)) (payload b) x x'
  dsimp only at H
  rw [inputGrid_eq,inputGrid_eq] at H
  exact H

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Call
section

/-! # One complete controlled sparse sweep and its gate budget -/
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model BitCircuit
open PulseSparse (Carrier src frame selected blocked)
open PulseSlot (Header)
open PulseRoute (left right)
open NandCompiler (ket)
open scoped Classical
variable {k l p m B K κ τ M N n : ℕ}
variable {X L : Type} [Encoding L]

def charge (n m r : ℕ) := 2*n + m*(22*r)

def Executes (x : X → L) (y : X → Register p m k l B κ τ) (h : rowWidth k m B κ τ ≤ M)
    (U : Circuit M) (e : width L ≤ N) (C : Circuit N) : Prop :=
  ∃ D : Circuit (M+1), D.length ≤ 22 * U.length ∧ Controls U D ∧
    SameError x y (Nat.le_add_right _ _) (program p l h D) e C

theorem Executes.off {x : X → L} {y : X → Register p m k l B κ τ}
    {h : rowWidth k m B κ τ ≤ M} {U : Circuit M} {e : width L ≤ N} {C : Circuit N}
    (hc : Executes x y h U e C) (i : X) (ho : ∀ t, (y i).1.1.1 t = false) :
    run C (ReachPad e (ket (code (x i)))) = ReachPad e (ket (code (x i))) := by
  obtain ⟨D,_,hd,he⟩ := hc
  exact he.bypass i (program_off h U D hd (y i) ho)

theorem compile {x : X → L} {y : X → Register p m k l B κ τ}
    (pre : Reach (fun i => ket (code (x i))) (fun i => ket (code (y i))) n)
    (h : rowWidth k m B κ τ ≤ M) (U : Circuit M) :
    ∃ N, ∃ e : width L ≤ N, ∃ C : Circuit N, C.length ≤ charge n m U.length ∧
      Executes x y h U e C := by
  obtain ⟨D,hD,hd⟩ := control U
  obtain ⟨N,e,C,hc,he⟩ := finish (x:=x) (y:=y) pre (Nat.le_add_right _ _) (program p l h D)
  exact ⟨N,e,C,hc.trans (Nat.add_le_add_left (program_charge p l h U D hD) _),D,hD,hd,he⟩

abbrev Raw (p m k l κ τ : ℕ) := Header τ × PulseSparse.Raw p (4*κ) m k l

theorem first_call (K p l : ℕ) (h : rowWidth k m B κ τ ≤ M) (U : Circuit M) :
    ∃ N, ∃ e : width (Raw p m k l κ τ) ≤ N, ∃ C : Circuit N,
      C.length ≤ charge (price K p m k l B κ τ) m U.length ∧
      Executes (start (p:=p) (k:=k) (l:=l)) (first K B) h U e C :=
  compile (x:=start (p:=p) (k:=k) (l:=l)) (y:=first K B) (first_reach K p m k l B κ τ) h U

theorem second_call (K p k : ℕ) (h : rowWidth l m B κ τ ≤ M) (U : Circuit M) :
    ∃ N, ∃ e : width (Raw p m k l κ τ) ≤ N, ∃ C : Circuit N,
      C.length ≤ charge (price K p m l k B κ τ) m U.length ∧
      Executes (start (p:=p) (k:=k) (l:=l)) (second K B) h U e C :=
  compile (x:=start (p:=p) (k:=k) (l:=l)) (y:=second K B) (second_reach K p m k l B κ τ) h U

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Decode
section

/-! # Identification of the cell and word registers before sorting -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 310000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit NandCompiler PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l p w κ τ b : ℕ}

theorem identify (q : Pulse (2^p) (2^w)) (x : Digital (2^κ) k l (2^p) (2^w)) :
    changedCells κ k l q false x =
      bare (k:=k) (l:=l) (p:=p) (w:=w) (κ:=κ) id
        (fun z u => (routeBasis k l q (x z)).val u) := by
  let f := fun z => routeBasis k l q (x z)
  have H (z : Cells p w κ) : jointData k l (2^p) (2^w) (wordAction k l q false (x z)) =
      ∑ u : Words k l p w, (f z).val u • ket (code u) := rfl
  unfold changedCells allCells PulseCompact.join TensorCall.controlled bare
  simp only [one_smul,H,map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [GridFlagAux.code_pair (tapeOf z) (id i)]
  rfl

theorem invert_order (x : GridAmplitudes k l p w κ) :
    bare (k:=k) (l:=l) (p:=p) (w:=w) id x =
      bare (k:=l) (l:=k) (p:=p) (w:=w) (κ:=κ) Prod.swap (fun z u => x z u.swap) := by
  unfold bare
  refine Finset.sum_congr rfl (fun z _ => ?_)
  exact (Equiv.sum_comp (Equiv.prodComm _ _) (fun u => x z u • ket (code (tapeOf z,u)))).symm

theorem fromLeft (κ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (v : W k l (2^p) (2^w)) :
    inBasisCells κ k l (chosen (2^w) hg dual y) v =
      bare (k:=k) (l:=l) (p:=p) (w:=w) id (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y v) :=
  identify _ _

theorem fromRight (κ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (v : W k l (2^p) (2^w)) :
    inBasisCells κ k l (chosen (2^w) hg dual y) v =
      bare (k:=l) (l:=k) (p:=p) (w:=w) Prod.swap (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y v) :=
  (fromLeft (k:=k) (l:=l) (w:=w) κ hg dual y v).trans (invert_order _)

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Step
section

/-! # The same unflagged table gate for the two orientations and all grid points -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

def stageLeft (b κ τ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (u : ℝ) (v : W k l (2^p) (2^w)) :=
  batch b dual y (clockWord τ u) (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y v)

theorem stepLeft (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth k (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (u : ℝ)
    (j : Word p) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := stageLeft (k:=k) (l:=l) (w:=w) b κ τ hg dual y u
    ‖defect (put (k:=k) (w:=w) (κ:=κ) (τ:=τ) (b:=b) l e V j) (Nat.le_add_right _ _)
        (f v) (f (guardedBlock k l op b u j v))‖ =
      groupCost hr hb h U hg j dual y hk hl u v := by
  intro op f
  have E : PulseCompact.groupCost hr hb h U hg j dual y hk hl u v =
      costLeft (k:=k) (l:=l) hr hb h U hg j dual y hk u v := by
    unfold PulseCompact.groupCost
    exact if_neg (by simp [hy])
  have A := (place_error (k:=k) (l:=l) (w:=w) (b:=b) (κ:=κ) (τ:=τ) j e V dual y
    (clockWord τ u) (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y v)
    (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y (guardedBlock k l op b u j v))).trans
    (wavesLeft_error (k:=k) (l:=l) (w:=w) (a:=j) hk (allGroups p) (all_unique p) j rfl
      hr hb h U e V hf hg dual y u v)
  exact A.trans E.symm

def stageRight (b κ τ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (u : ℝ) (v : W k l (2^p) (2^w)) :=
  batch b dual y (clockWord τ u) (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y v)

theorem stepRight (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth l (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (u : ℝ)
    (j : Word p) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := stageRight (k:=k) (l:=l) (w:=w) b κ τ hg dual y u
    ‖defect (put (k:=l) (w:=w) (κ:=κ) (τ:=τ) (b:=b) k e V j) (Nat.le_add_right _ _)
        (f v) (f (guardedBlock k l op b u j v))‖ =
      groupCost hr hb h U hg j dual y hk hl u v := by
  intro op f
  have E : PulseCompact.groupCost hr hb h U hg j dual y hk hl u v =
      costRight (k:=k) (l:=l) hr hb h U hg j dual y hl u v := by
    unfold PulseCompact.groupCost
    exact if_pos hy
  have A := (place_error (k:=l) (l:=k) (w:=w) (b:=b) (κ:=κ) (τ:=τ) j e V dual y
    (clockWord τ u) (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y v)
    (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y (guardedBlock k l op b u j v))).trans
    (wavesRight_error (k:=k) (l:=l) (w:=w) (a:=j) hl (allGroups p) (all_unique p) j rfl
      hr hb h U e V hf hg dual y u v)
  exact A.trans E.symm

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Charge
section

/-!
# hK actual controlled calls, without enumeration of the padded alphabet

The stated circuit includes table setup, insertion, the two orientations
of word routing as applicable, physical controlled row gates and cleanup.
-/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model BitCircuit
open PulseSparse (frame blocked selected_bypass)
open NandCompiler (ket)
open scoped Classical
variable {K p k l h T κ τ M N : ℕ}

def rate (p d h T κ τ r : ℕ) := 2*routeRate p d h T κ τ + h*(22*r)

theorem charge_bound (hs : K < 2^p) (hK : 0 < K) (hh : 0 < h)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T) (κ τ r : ℕ) :
    charge (price K p (h*K) k l ((2*T)^2) κ τ) (h*K) r ≤
      K*rate p (Nat.clog 2 K) h T κ τ r := by
  have he := price_bound hs hK hh hk hl hT κ τ
  unfold charge rate
  refine (Nat.add_le_add_right (Nat.mul_le_mul_left 2 he) _).trans_eq ?_
  ring

theorem first_sparse (hs : K < 2^p) (hK : 0 < K) (hh : 0 < h)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T)
    (e : rowWidth k (h*K) ((2*T)^2) κ τ ≤ M) (U : Circuit M) :
    ∃ N, ∃ j : width (Raw p (h*K) k l κ τ) ≤ N, ∃ C : Circuit N,
      C.length ≤ K * rate p (Nat.clog 2 K) h T κ τ U.length ∧
      Executes (start (p:=p) (k:=k) (l:=l)) (first K ((2*T)^2)) e U j C ∧
      ∀ i : Input p (h*K) k l κ τ, blocked (frame K i.2) = true →
        run C (ReachPad j (ket (code (start i)))) = ReachPad j (ket (code (start i))) := by
  obtain ⟨N,j,C,hc,he⟩ := first_call K p l e U
  refine ⟨N,j,C,hc.trans (charge_bound hs hK hh hk hl hT κ τ _),he,?_⟩
  intro i ho
  exact he.off i (selected_bypass _ ho)

theorem second_sparse (hs : K < 2^p) (hK : 0 < K) (hh : 0 < h)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T)
    (e : rowWidth l (h*K) ((2*T)^2) κ τ ≤ M) (U : Circuit M) :
    ∃ N, ∃ j : width (Raw p (h*K) k l κ τ) ≤ N, ∃ C : Circuit N,
      C.length ≤ K * rate p (Nat.clog 2 K) h T κ τ U.length ∧
      Executes (start (p:=p) (k:=k) (l:=l)) (second K ((2*T)^2)) e U j C ∧
      ∀ i : Input p (h*K) k l κ τ, blocked (frame K i.2) = true →
        run C (ReachPad j (ket (code (start i)))) = ReachPad j (ket (code (start i))) := by
  obtain ⟨N,j,C,hc,he⟩ := second_call K p k e U
  refine ⟨N,j,C,hc.trans (charge_bound hs hK hh hl hk hT κ τ _),he,?_⟩
  intro i ho
  exact he.off i (selected_bypass _ ho)

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Before
section

/-! # Exact routing into one shared table, in both word orientations -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

theorem beforeLeft (k l p w b κ τ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j)
    (dual : Bool) (y : PulseChoice) (u : ℝ) :
    Reach (inBasisCells κ k l (chosen (2^w) hg dual y))
      (stageLeft (k:=k) (l:=l) (w:=w) b κ τ hg dual y u)
      (loadCost (Words k l p w) k l p w b κ τ) := by
  have H := From.self (fun x : Words k l p w => x)

  have e := load (k:=k) (l:=l) (κ:=κ) (w:=w) (p:=p) (Y:=Words k l p w)
    id H H b dual y (clockWord τ u)
  have eq : inBasisCells κ k l (chosen (2^w) hg dual y) =
      fun v => bare (k:=k) (l:=l) (w:=w) (p:=p) id
        (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y v) :=
    funext (fromLeft (k:=k) (l:=l) (w:=w) κ hg dual y)
  rw [eq]
  exact e.reindex (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y)

theorem beforeRight (k l p w b κ τ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j)
    (dual : Bool) (y : PulseChoice) (u : ℝ) :
    Reach (inBasisCells κ k l (chosen (2^w) hg dual y))
      (stageRight (k:=k) (l:=l) (w:=w) b κ τ hg dual y u)
      (loadCost (Words k l p w) l k p w b κ τ) := by
  have H := From.self (fun x : Words l k p w => x)
  have G := From.self (fun x : Words l k p w => x.swap)
  have e := load (k:=l) (l:=k) (κ:=κ) (w:=w) (p:=p) (Y:=Words k l p w)
    Prod.swap (G.snd.pair G.fst) (H.snd.pair H.fst) b dual y (clockWord τ u)
  have eq : inBasisCells κ k l (chosen (2^w) hg dual y) =
      fun v => bare (k:=l) (l:=k) (w:=w) (p:=p) Prod.swap
        (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y v) :=
    funext (fromRight (k:=k) (l:=l) (w:=w) κ hg dual y)
  rw [eq]
  exact e.reindex (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y)

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Armed
section

/-!
# The local vector may jointly change data and all four oscillator digits

No grid state of size exponential in the number of logical addresses is
used by the circuit. Only the selected row enters the local unitary.
-/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.PulseSparsePlace
open Model BitCircuit
open PulseRoutePlace (embed label table idle Front Idle Meta DataRow)
open PulseCompact (defect)
open PulseSlot (Signals)
open Control (flat)
open GridFlagAux (turn)
open ShuffleLift (slot)
open NandCompiler (ket)
open scoped Classical
variable {k l p m B κ τ M : ℕ}

abbrev Rest (p k l B κ τ : ℕ) (t : Fin m) :=
  Front (Flags (Context p m τ) m) (Signals 1 κ τ) t ×
    Idle (Spare p l) (Meta p 0 k m) (DataRow 0 k m B) t

def rest (t : Fin m) (x : Register p m k l B κ τ) : Rest p k l B κ τ t :=
  (label t x.1.1 x.1.2,idle t x.2)

def port (t : Fin m) (x : Register p m k l B κ τ) :=
  (x.1.2 t,x.2.2.2 t)

def includeRow (t : Fin m) (z : Rest p k l B κ τ t) :
    Space (rowWidth k m B κ τ) →ₗᵢ[ℂ] Space (width (Register p m k l B κ τ)) :=
  (embed (Flags (Context p m τ) m) (Signals 1 κ τ) (Spare p l) (Meta p 0 k m)
    (DataRow 0 k m B) t z.1).comp
    (slot (turn (flat (width (Idle (Spare p l) (Meta p 0 k m) (DataRow 0 k m B) t))
      (rowWidth k m B κ τ))) (code z.2))

theorem include_apply (t : Fin m) (z : Rest p k l B κ τ t) (x : Space (rowWidth k m B κ τ)) :
    includeRow t z x =
      embed (Flags (Context p m τ) m) (Signals 1 κ τ) (Spare p l) (Meta p 0 k m)
        (DataRow 0 k m B) t z.1
        (slot (turn (flat (width (Idle (Spare p l) (Meta p 0 k m) (DataRow 0 k m B) t))
          (rowWidth k m B κ τ))) (code z.2) x) := rfl

theorem include_basis (t : Fin m) (v : Register p m k l B κ τ) :
    includeRow t (rest t v) (ket (code (port t v))) = ket (code v) := by
  rw [include_apply,ShuffleLift.slot_ket,GridFlagAux.pack_turn]
  change embed (Flags (Context p m τ) m) (Signals 1 κ τ) (Spare p l) (Meta p 0 k m) (DataRow 0 k m B) t (label t v.1.1 v.1.2) (ket (Control.pack
    (flat (width (Idle (Spare p l) (Meta p 0 k m) (DataRow 0 k m B) t))
        (width (Signals 1 κ τ × DataRow 0 k m B)))
    (code (port t v)) (code (idle t v.2)))) = _
  rw [← GridFlagAux.code_pair]
  exact PulseRoutePlace.embed_ket _ _ _ _ _ t v.1.1 v.1.2 v.2

theorem include_error (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (t : Fin m)
    (z : Rest p k l B κ τ t) (hz : z.1.1.1 t = true)
    (x y : Space (rowWidth k m B κ τ)) :
    ‖defect (stage p l h D t) (Nat.le_add_right _ _) (includeRow t z x) (includeRow t z y)‖ =
      ‖defect U h x y‖ := by
  rw [stage,include_apply,include_apply]
  rw [active_error t h U D hd z.1 hz,PulseRoutePlace.beside_slot,LinearIsometry.norm_map]

theorem include_sum {I : Type} [Fintype I] (t : Fin m) (z : Rest p k l B κ τ t)
    (v : I → Register p m k l B κ τ) (hs : ∀ i, rest t (v i) = z) (x : I → ℂ) :
    includeRow t z (∑ i, x i • ket (code (port t (v i)))) = ∑ i, x i • ket (code (v i)) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,← hs i,include_basis]

theorem row_error {I J : Type} [Fintype I] [Fintype J] (h : rowWidth k m B κ τ ≤ M)
    (U : Circuit M) (D : Circuit (M+1)) (hd : Controls U D) (t : Fin m)
    (z : Rest p k l B κ τ t) (hz : z.1.1.1 t = true)
    (v : I → Register p m k l B κ τ) (w : J → Register p m k l B κ τ)
    (hv : ∀ i, rest t (v i) = z) (hw : ∀ j, rest t (w j) = z) (x : I → ℂ) (y : J → ℂ) :
    ‖defect (stage p l h D t) (Nat.le_add_right _ _)
      (∑ i, x i • ket (code (v i))) (∑ j, y j • ket (code (w j)))‖ =
    ‖defect U h (∑ i, x i • ket (code (port t (v i)))) (∑ j, y j • ket (code (port t (w j))))‖ := by
  rw [← include_sum t z v hv x,← include_sum t z w hw y]
  exact include_error h U D hd t z hz _ _

end FourierSchur.PulseSparsePlace

end
end
