import Reference.SparsePulses.Resources
import Reference.CircuitPrimitives.PulseCompactPhysical
import Reference.Hecke.InitialState
import Reference.Interactions.ShareNarrow
import Reference.AlphabetCircuits.HotControl
import Reference.MainResults.TransformDefinitions
import Reference.HarmonicAnalysis.PulseGridBoxes
import Reference.AlphabetCircuits.Generators
import Reference.Recursion.RecursionNodeGlobalCircuit
import Reference.Uniformity.LetterEncoding
import Reference.CircuitPrimitives.SmallUniformBlockAddress
import Reference.Recursion.RecursionNodeBatch
set_option Elab.async true

-- Pulse Sparse Place Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      if e.1 t then run (placed (Flags E m) S V A R t h U) v else v := by sorry

theorem active_error (t : Fin m) (h : width (S × R) ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (z : Front (Flags E m) S t) (hz : z.1.1 t = true)
    (x y : Space (width (Table S V A R t))) :
    ‖defect (atSlot E S V A R t h D) (Nat.le_add_right _ _)
      (embed (Flags E m) S V A R t z x) (embed (Flags E m) S V A R t z y)‖ =
      ‖defect (beside (width (Idle V A R t)) U)
        (Nat.add_le_add_left h (width (Idle V A R t))) x y‖ := by sorry

variable (E S V A R : Type) [Encoding E] [Encoding S] [Encoding V] [Encoding A] [Encoding R]

def sweep (h : width (S × R) ≤ M) (D : Circuit (M+1)) (ts : List (Fin m)) :=
  ts.flatMap (fun t => atSlot E S V A R t h D)

theorem sweep_length (h : width (S × R) ≤ M) (D : Circuit (M+1)) (ts : List (Fin m)) :
    (sweep E S V A R h D ts).length = ts.length * D.length := by sorry

theorem bypass (h : width (S × R) ≤ M) (U : Circuit M) (D : Circuit (M+1)) (hd : Controls U D)
    (ts : List (Fin m)) (e : Flags E m) (f : Fin m → S) (x : Payload V A R m)
    (off : ∀ t ∈ ts, e.1 t = false) :
    let v := ReachPad (Nat.le_add_right _ (M-width (S × R))) (ket (code ((e,f),x)))
    run (sweep E S V A R h D ts) v = v := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Word Encoding
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        ket (groupBits hr hb hk a dual y (clockWord τ t) z w) := by sorry

theorem wireRight_word (hr : 2*r ≤ b) (hb : 2 ≤ b) (hk : l ≤ K)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (t : ℝ) (z : Axis g r → ZMod (2^κ)) (v : States k l g r) :
    wireRight (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y t z v =
      ∑ w : PairWords l k g r, (routeBasis k l (chosen r hg dual y) v).val w.swap •
        ket (groupBits hr hb hk a dual y (clockWord τ t) z w) := by sorry

end FourierSchur.PulseCompact

end
end

-- Pulse Word Conjugate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ∀ i j, ‖defect V e (x i) (x j)‖ = ‖defect U h (y i) (y j)‖ := by sorry

theorem sum_reach [Fintype I] {x : X → I → Bits n} {y : X → I → Bits m}
    (pre : Reach (fun i : X × I => ket (x i.1 i.2)) (fun i => ket (y i.1 i.2)) B) :
    Reach (fun i : X × (I → ℂ) => ∑ j, i.2 j • ket (x i.1 j))
      (fun i => ∑ j, i.2 j • ket (y i.1 j)) B := by sorry

end FourierSchur.PulseCompact

end
end

-- Pulse Slot Cast
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    From src v (s + charge m) := by sorry

theorem body (hn : 0 < n) (hm : 0 < m) {src : X → A}
    {u : X → (Fin d → Fin n)} {v : X → (Fin d → Fin m)} (h : From src u 0)
    (hv : ∀ i j, (u i j).val = (v i j).val) :
    From src v (d * charge m) := by sorry

def testCost (K b : ℕ) := 2+(4*Nat.clog 2 (K+b^2+1)+5)

theorem large {src : X → A} {u : X → Digit (K+b^2)} (h : From src u s) :
    From src (fun i => decide (b^2 < (u i).val)) (s + testCost K b) := by sorry

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (2*bill A a)^2 ≤ L := by sorry

theorem threshold_start {G : PairLibrary} (h : designThreshold G A C ≤ L) : 240 ≤ L := by sorry

theorem growth_bound (hs : (d:ℝ) ≤ Real.exp (C*L)) :
    (d:ℝ) ≤ Real.exp (growth C*L) := by sorry

theorem groupCount_nonzero (K b : ℕ) : NeZero (Moments.groupCount K b) := by sorry

theorem groupSize_nonzero (K b : ℕ) : NeZero (Moments.groupSize K b) := by sorry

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
    (Summable fun i => err i ^ 2) ∧ Real.sqrt (∑' i, err i ^ 2) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Blank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem blank_word (n : ℕ) : code (0 : BitVec n) = zeros (width (BitVec n)) := by sorry

instance (n : ℕ) : Blank (BitVec n) :=
  ⟨0,blank_word n⟩

theorem blank_index (n : ℕ) [NeZero n] : code (0 : Fin n) = zeros (width (Fin n)) := by sorry

instance (n : ℕ) [NeZero n] : Blank (Fin n) :=
  ⟨0,blank_index n⟩

theorem blank_pair (A B : Type) [Encoding A] [Encoding B] [Blank A] [Blank B] : code (Blank.val (A:=A),Blank.val (A:=B)) = zeros (width (A × B)) := by sorry

instance {A B : Type} [Encoding A] [Encoding B] [Blank A] [Blank B] : Blank (A × B) :=
  ⟨(Blank.val,Blank.val), blank_pair A B⟩

theorem blank_function (I A : Type) [Fintype I] [Encoding A] [Blank A] : code (fun _ : I => Blank.val (A:=A)) = zeros (width (I → A)) := by sorry

instance {I A : Type} [Fintype I] [Encoding A] [Blank A] : Blank (I → A) :=
  ⟨(fun _ => Blank.val),blank_function I A⟩

abbrev Load (r b κ τ : ℕ) := Input r κ τ × Digit (b^2) × Tableaux.Word (b^2) b

theorem blank_room {b : ℕ} (hb : 2 ≤ b) : b ≠ 0 := by sorry

def blank {r κ τ : ℕ} {b : ℕ} (hb : 2 ≤ b) : Load r b κ τ :=
  letI : NeZero b := ⟨blank_room hb⟩
  Blank.val

theorem blank_code {r κ τ b : ℕ} (hb : 2 ≤ b) :
    code (blank (r:=r) (κ:=κ) (τ:=τ) hb) = zeros (PulseCompact.payloadWidth r b κ τ) := by sorry

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Design Pulses
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ∀ p ∈ sequence L (A+1) (a+1) y, |p.2| ≤ (s:ℝ)/d := by sorry

theorem pulse_time (hL : 240 ≤ L) (hd : 1 ≤ d) (e : s = 2^bits L countPower d)
    (hy : |y| ≤ (s:ℝ)/d) (dual : Bool) (A a : ℝ) :
    let N := repetitions L (A+1+1) a
    let σ := PaddedTime.scale y N
    0 < N ∧
    (N:ℝ)*((if y < 0 then (-1:ℝ) else 1)*σ^4) = y ∧
    ∀ i : ℕ, ((schedule L dual y).take i).length ≤ L^countPower ∧
      |σ| * charge id ((schedule L dual y).take i) ≤ HaarFinalParam.duration L countPower := by sorry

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
    ‖diag (Fin D.n) (Z^(2*L)).trace v‖ ≤ M ∧ ‖diag (Fin D.n) (T^(2*L)).trace v‖ ≤ M := by sorry

end PairLibrary
end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Fields
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem small_eq (h : x.n ≤ b^2) : x.small b = (⟨x.n,by omega⟩ : Digit (b^2)) := by sorry

def digits (b : ℕ) (hu : 2*r ≤ u) (hu' : 0 < u) : Word (b^2) u :=
  fun j => if h : x.n ≤ b^2 ∧ j.val < x.n then Fin.castLEEmb hu (x.letters ⟨j.val,h.2⟩)
    else ⟨0,hu'⟩

theorem digits_val (b : ℕ) (hu : 2*r ≤ u) (hu' : 0 < u) (j : Fin (b^2)) :
    (x.digits b hu hu' j).val =
      if h : x.n ≤ b^2 ∧ j.val < x.n then (x.letters ⟨j.val,h.2⟩).val else 0 := by sorry

def src (b : ℕ) (hu : 2*r ≤ u) (hu' : 0 < u) : Raw d u r b κ τ :=
  (x.control,⟨x.n,x.hd⟩,x.digits b hu hu')

def load (hr : 2*r ≤ b) (hb : 2 ≤ b) : Load r b κ τ :=
  if b^2 < x.n then blank hb else (x.control,x.small b,x.digits b hr (by omega))

def dst (hr : 2*r ≤ b) (hb : 2 ≤ b) : Out K r b κ τ :=
  (x.control,(x.big b,false),x.load hr hb)

theorem load_val (hr : 2*r ≤ b) (hb : 2 ≤ b) (j : Fin (b^2)) :
    ((x.load hr hb).2.2 j).val = (x.digits b hr (by omega) j).val := by sorry

theorem digits_word (hr : 2*r ≤ b) (hb : 2 ≤ b) (hn : x.n ≤ b^2) :
    x.digits b hr (by omega) =
      SchurFront.zeroWord hb (n:=b^2) ⟨x.n,by omega⟩ (Fin.castLEEmb hr ∘ x.letters) := by sorry

end Row
end FourierSchur.PulseSlot

end
end

-- Original Alphabet Digital Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    parityCost k b ≤ K*((L^2+1)*(4*(L^2+1)^4)) := by sorry

theorem total_digital_bound {m n t : ℕ} (hc : n ≤ K*designOverhead L A)
    (hp : m ≤ K*parityOverhead L A) (ht : t ≤ L^bill A (growth C)) :
    n+n+2*t*m ≤ K*digitalOverhead L A C := by sorry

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
        c.length + (dagger c).length + 2*m*p.length ≤ K*digitalOverhead L A C := by sorry

end PairLibrary
end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (enter K r b κ τ) := by sorry

theorem backward (hd : 0 < d) (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    From (fun x : Row K d r κ τ => x.dst hr hb) (fun x => x.src b hu hp)
      (leave d u b) := by sorry

theorem shared (hd : 0 < d) (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    Reach (fun x : Row K d r κ τ => ket (code (x.src b hu hp)))
      (fun x => ket (code (x.dst hr hb))) (price K d u r b κ τ) := by sorry

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Digital Polynomial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      2*d + 2*L^n*((L^2+1)*(4*(L^2+1)^4)+2*d) := by sorry

theorem digitalPolynomial_eval (A a : ℝ) (L : ℕ) :
    (digitalPolynomial A a).eval L = digitalOverhead L A a := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Packet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    code (x.dst hr hb) = concat (code x.control) (active hr hb x.hn x.control x.letters) := by sorry

theorem full_ket (x : Row K d r κ τ) (hr : 2*r ≤ b) (hb : 2 ≤ b) :
    ket (code (x.dst hr hb)) =
      tagged (code x.control) (ket (active hr hb x.hn x.control x.letters)) := by sorry

def branch (b : ℕ) (v : Word n (2*r) → ℂ) (i : Option (Word n (2*r))) (z : Word n (2*r)) : ℂ :=
  if n ≤ b^2 then (if i = none then v z else 0) else (if i = some z then v z else 0)

theorem branch_packet (hr : 2*r ≤ b) (hb : 2 ≤ b) (hn : n ≤ K) (R : Input r κ τ)
    (v : Word n (2*r) → ℂ) (i : Option (Word n (2*r))) :
    (∑ z, branch b v i z • ket (active hr hb hn R z)) = packetPart hr hb hn R v i := by sorry

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Tensor Lift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    completed f (x : Completion E) = (f x : Completion F) := by sorry

theorem completed_orthogonal (f g : E →ₗᵢ[ℂ] F)
    (h : ∀ x y, ⟪f x,g y⟫_ℂ = 0) (x y : Completion E) :
    ⟪completed f x,completed g y⟫_ℂ = 0 := by sorry

theorem tensor_orthogonal (f g : E →ₗᵢ[ℂ] F)
    (h : ∀ x y, ⟪f x,g y⟫_ℂ = 0) (x y : E ⊗[ℂ] B) :
    ⟪f.rTensor B x,g.rTensor B y⟫_ℂ = 0 := by sorry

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
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (fun x => tagged (code x.control) (x.target hr hb)) (price K d u r b κ τ) := by sorry

theorem gate (hd : 0 < d) (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K r b κ τ ≤ N) (U : Circuit N) :
    ∃ M, ∃ e : width (Raw d u r b κ τ) ≤ M, ∃ V : Circuit M,
      V.length ≤ 2 * price K d u r b κ τ + U.length ∧
      ∀ x y : Slice K d r κ τ, x.control = y.control →
        ‖defect V e (x.source b hu hp) (y.source b hu hp)‖ =
          ‖defect U h (x.target hr hb) (y.target hr hb)‖ := by sorry

end Slice
end FourierSchur.PulseSlot

end
end

-- Original Alphabet Hybrid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    completeIn j (x : Completion E) = j x := by sorry

variable (j : E →ₗᵢ[ℂ] H)
def decodeValid : H →L[ℂ] Completion E :=
  ContinuousLinearMap.adjoint (completeIn j).toContinuousLinearMap

theorem decodeValid_inner (x : H) (y : Completion E) :
    ⟪decodeValid j x,y⟫_ℂ = ⟪x,completeIn j y⟫_ℂ := by sorry

theorem decodeValid_encode (v : Completion E) : decodeValid j (completeIn j v) = v := by sorry

theorem decodeValid_in (v : E) : decodeValid j (j v) = (v : Completion E) := by sorry

theorem residual_norm (x : H) (y : Completion E) :
    ‖x - completeIn j (decodeValid j x) + completeIn j y‖^2 =
      ‖x - completeIn j (decodeValid j x)‖^2 + ‖y‖^2 := by sorry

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
    extendOn j T (j x) = j (T x) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Original Alphabet Fock Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ((completed f).comp F.space.subtypeₗᵢ) (F.incl x) = (f x : Completion Y) := by sorry

theorem includeData_coe (g r : ℕ) (f : E →ₗᵢ[ℂ] Space n) (x : Domain E g r) :
    includeData g r f ((filtration E g r).incl x) =
      ((f.rTensor (Osc g r) x : Domain (Space n) g r) : JointSystem n g r) := by sorry

theorem includeData_disjoint (g r : ℕ) (f h : E →ₗᵢ[ℂ] Space n)
    (hh : ∀ x y, ⟪f x,h y⟫_ℂ = 0) (x y : (filtration E g r).V) :
    ⟪includeData g r f x,includeData g r h y⟫_ℂ = 0 := by sorry

theorem includeData_action [CompleteSpace E] (c : Circuit n) (f : E →ₗᵢ[ℂ] Space n)
    (A : Op E) (hA : A ∈ unitary (Op E)) (h : ∀ v, run c (f v) = f (A v))
    (x : (filtration E g r).V) :
    runData g r c (includeData g r f x) = includeData g r f (liftData E g r A x) := by sorry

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
    runData g r c (includeAll g r f hf x) = includeAll g r f hf (seedData g r A x) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Row
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The same input string is produced by the shared sort and the group gate -/
set_option autoImplicit false
set_option maxHeartbeats 730000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingCircuit DigitalPulse.Arithmetic SmallCycleControl NandCompiler
open PulseCompact PulseRoute RoutingRecord
open scoped Classical
variable {K k p w m b κ τ : ℕ}

theorem cap_letters (w : ℕ) : 2 * 2^w ≤ 2^(w+1) := by sorry

theorem cap_count (k m : ℕ) : k < 2^widthN (k+m) := by sorry

def ofPacked (m : ℕ) (hk : k ≤ K) (a : Word p) (R : DigitalPulse.Arithmetic.Input (2^w) κ τ)
    (x : Packed k (letters (2^w) a)) : Row K (2^widthN (k+m)) (2^w) κ τ :=
  ⟨x.1.card,mask_le hk x.1,(mask_le le_rfl x.1).trans_lt (cap_count k m),x.2.2,R⟩

theorem bank_src (b : ℕ) (hk : k ≤ K) (a : Word p) (R : DigitalPulse.Arithmetic.Input (2^w) κ τ)
    (q : PulseSparse.Requests p m) (hq : PulseRoute.Unique q)
    (i : Fin m) (hi : q i = some a) (x : Source p w k) :
    (ofPacked m hk a R (packed a x)).src b (cap_letters w) (by positivity) =
      (R,(bank (b^2) q x).2 i) := by sorry

theorem dense_src (b : ℕ) (hk : k ≤ K) (a : Word p) (R : DigitalPulse.Arithmetic.Input (2^w) κ τ)
    (x : Source p w k) :
    (ofPacked (2^p) hk a R (packed a x)).src b (cap_letters w) (by positivity) =
      (R,(dense (b^2) x).2 a) := by sorry

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Fock Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (x y : HaarPair.PairSpace k l s) : ⟪regIso k l e key i x,regIso k l e key j y⟫_ℂ = 0 := by sorry

theorem packets_single (e : s = 2^b) (key : Fin t → Bits a)
    (z : Fin t) (v : HaarPair.PairSpace k l s) :
    packets e key (Pi.single z v) = regIso k l e key z v := by sorry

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
      physicalEncode k l g r e key hk (seedData g r A x) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    HasCost (fun x : Fin d => decide (x.val = 0)) (2 + (4*Nat.clog 2 d+5)) := by sorry

def overhead (d u r b κ τ : ℕ) := 192*(2 + (4*Nat.clog 2 d+5)) +
  3*(width (Port d u r b κ τ)+width (Raw d u r b κ τ))

theorem setup (d u r b κ τ : ℕ) :
    Reach (fun x : Port d u r b κ τ => ket (code x))
      (fun x => ket (code (supply x))) (overhead d u r b κ τ) := by sorry

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Hybrid Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    wordIso f p (j v) = j (execute R p v) := by sorry

def sandwich (P B : H →ₗᵢ[ℂ] H) (i : Fin 2) : H →ₗᵢ[ℂ] H :=
  if i = 0 then B else P.comp (B.comp P)

theorem sandwich_intertwines (j : E →ₗᵢ[ℂ] H) (P : H →ₗᵢ[ℂ] H) (U : Module.End ℂ E)
    (h : ∀ v, P (j v) = j (U v)) (B : E →ₗᵢ[ℂ] E) (i : Fin 2) (v : E) :
    sandwich P (extendOn j B) i (j v) =
      j ((if i = 0 then B.toLinearMap else U * B.toLinearMap * U) v) := by sorry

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
      e (runRestricted k l L A a hg h dual D y v) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Original Alphabet Fock Vacuum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    runData g r c (vacuumIso g r n v) = vacuumIso g r n (run c v) := by sorry

theorem physicalEncode_initial (e : g*r = 2^b) (key : Fin t → Bits a)
    (hk : Function.Injective key) (v : Fin t → States k l g r) :
    physicalEncode k l g r e key hk
      (WithLp.toLp 2 fun z => (Pulse.family k l g r).incl (initial g r (v z))) =
      vacuumIso g r _ (packets e key v) := by sorry

theorem physicalEncode_prepared (e : g*r = 2^b) (D : Haar.Design (g*r))
    (key : Fin D.n → Bits a) (hk : Function.Injective key) (dual : Bool) (v : States k l g r) :
    physicalEncode k l g r e key hk (preparation k l g r dual D v) =
      vacuumIso g r _ (packets e key (seededData dual D v)) := by sorry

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
      clean _ a (pairEncode k l e v.val)‖ := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Complete
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    supply (ports ((x.row z).src b hu hp)) = (x.row z).src b hu hp := by sorry

theorem setup_all (b : ℕ) (hu : 2*r ≤ u) (hp : 0 < u) :
    Reach (fun x : {x : Slice K d r κ τ // x.actual} => x.val.start b hu hp)
      (fun x => x.val.source b hu hp) (overhead d u r b κ τ) := by sorry

theorem unflagged (hd : 0 < d) (hu : 2*r ≤ u) (hp : 0 < u) (hr : 2*r ≤ b)
    (hb : 2 ≤ b) (h : totalWidth K r b κ τ ≤ N) (U : Circuit N) :
    ∃ M, ∃ e : width (Port d u r b κ τ) ≤ M, ∃ V : Circuit M,
      V.length ≤ fullPrice K d u r b κ τ + U.length ∧
      ∀ x y : Slice K d r κ τ, x.actual → y.actual → x.control = y.control →
        ‖defect V e (x.start b hu hp) (y.start b hu hp)‖ =
          ‖defect U h (x.target hr hb) (y.target hr hb)‖ := by sorry

end Slice
end FourierSchur.PulseSlot

end
end

-- Original Alphabet Hybrid Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖F (V x) - y‖ ≤ ‖x - j u‖ + ‖z-v‖ + ‖F (j v)-y‖ := by sorry

theorem hybrid_accuracy (hL : 240 ≤ L) (A : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    m * Real.exp (-(A+1+2)*L) + m * Real.exp (-(A+1)*L) + m * Real.exp (-(A+1+2)*L) ≤
      m * Real.exp (-A*L) := by sorry

theorem interaction_norm (dual : Bool) (x : ℝ) (v : HaarPair.Space k l j d) :
    ‖QueryPrecision.evolution (interaction k l j d dual) d x v‖ = ‖v‖ := by sorry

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
    ‖R (e (B v)) - e (B w)‖ ≤ ‖v‖ * Real.exp (-A*L) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Rest
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    packed a (exampleWord i) = ⟨i.2.1,i.2.2.1,sample i⟩ := by sorry

theorem data_empty (q : Requests p m) (hu : PulseRoute.Unique q) (t : Fin m)
    (ht : q t = some a) (i : KeyFor k l w a) (hi : used B i) :
    ((bank B q (exampleWord i)).2 t).2 = fun _ => 0 := by sorry

theorem rest_eq (q : Requests p m) (t : Fin m) {x y : Source p w k}
    (h : rest q t B x = rest q t B y)
    (hv : ((bank B q x).2 t).2 = ((bank B q y).2 t).2) : x = y := by sorry

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Hybrid Branch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ‖R (T (F (start (B v)))) - start (B w)‖ ≤ ‖v‖ * Real.exp (-A*L) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Spectators
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    recover a B i.1 (exampleWord i) = i := by sorry

theorem spectator_inj (q : Requests p m) (hu : PulseRoute.Unique q) (t : Fin m)
    (ht : q t = some a) :
    Set.InjOn (spectator (k:=k) (l:=l) (w:=w) (a:=a) q t B) {i | used B i} := by sorry

theorem rest_stable (q : Requests p m) (hu : PulseRoute.Unique q) (t : Fin m)
    (ht : q t = some a) (i : KeyFor k l w a) (z : Tableaux.Word i.2.1.card (2*2^w))
    (h : (if i.2.1.card ≤ B then none else some z) = i.2.2.2) :
    rest q t B (family a i.2.1 i.2.2.1.val z) = rest q t B (exampleWord i) := by sorry

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Hybrid Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        (Summable fun i => err i^2) ∧ Real.sqrt (∑' i, err i^2) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ∑ i, x i = ∑ i : {i // P i}, x i.val := by sorry

theorem used_join (P : I → Prop) (p : I → Bits m) (x : I → Space n)
    (hx : ∀ i, ¬ P i → x i = 0) :
    join p x = join (fun i : {i // P i} => p i.val) (fun i => x i.val) := by sorry

theorem used_error (P : I → Prop) (p : I → Bits m) (hp : Set.InjOn p {i | P i})
    (x y : I → Space n) (hx : ∀ i, ¬ P i → x i = 0) (hy : ∀ i, ¬ P i → y i = 0)
    (U : Circuit N) (h : n ≤ N) :
    ‖defect (beside m U) (Nat.add_le_add_left h m) (join p x) (join p y)‖^2 =
      ∑ i, ‖defect U h (x i) (y i)‖^2 := by sorry

theorem start_zero (x : Slice K d r κ τ) (hu : 2*r ≤ u) (hp : 0 < u)
    (hx : ¬ (x.label = none ↔ x.n ≤ b^2)) :
    x.start b hu hp = 0 := by sorry

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Digital Time
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖ops k l j d a i u‖ ≤ (j:ℝ)+d := by sorry

theorem summed_bound {R : Type} [NormedRing R] (D : ℕ)
    (A B : Fin j → Fin j → R) (dual : Bool)
    (hA : ∀ i v, ‖A i v‖ ≤ (j:ℝ)+D) (hB : ∀ i v, ‖B i v‖ ≤ (j:ℝ)+D) :
    ‖(if dual then Collective.contractSum A B else Collective.swapSum A B)‖ ≤
      ((j:ℝ)*(j+D:ℝ))^2 := by sorry

theorem original_norm (k l j d : ℕ) (dual : Bool) :
    ‖interaction k l j d dual‖ ≤ ((j:ℝ)*(j+d:ℝ))^2 := by sorry

theorem original_exp_norm (k l : ℕ) (hj : j ≤ d) (hL : 240 ≤ L) (dual : Bool)
    (hs : (d:ℝ) ≤ Real.exp (C*L)) :
    ‖interaction k l j d dual‖ ≤ Real.exp ((4*C+2)*L) := by sorry

def timePrecision (L : ℕ) (A C : ℝ) := QueryPrecision.bits (A+1+(4*C+2)) L

def digitalTime (L : ℕ) (A C x : ℝ) := QueryPrecision.time (timePrecision L A C) x

theorem original_time_error (hj : j ≤ d) (hd : 1 ≤ d) (hL : 240 ≤ L) (dual : Bool)
    (hs : (d:ℝ) ≤ Real.exp (C*L)) (A : ℝ) (hx : |x| ≤ 1) (v : HaarPair.Space k l j d) :
    let U := QueryPrecision.evolution (interaction k l j d dual) d
    ‖U (digitalTime L A C x) v - U x v‖ ≤ ‖v‖ * Real.exp (-(A+1)*L) := by sorry

theorem sum_two {I : Type*} (f g t : I → ℝ) {ε : ℝ} (he : 0 ≤ ε)
    (hf : Summable fun i => f i ^ 2) (he₁ : Real.sqrt (∑' i, f i ^ 2) ≤ ε)
    (hg : Summable fun i => g i ^ 2) (he₂ : Real.sqrt (∑' i, g i ^ 2) ≤ ε)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ f i + g i) :
    (Summable fun i => t i ^ 2) ∧ Real.sqrt (∑' i, t i ^ 2) ≤ 2*ε := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ‖defect (beside L U) (Nat.add_le_add_left h L) (g x) (g x')‖^2 := by sorry

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Time Bits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem weight_bound (p : ℕ) (i : Fin (p+1+1)) : |weight p i| ≤ 1 := by sorry

def value (p : ℕ) (u : Bits (p+1+1)) :=
  ∑ i, if u i then weight p i else 0

theorem value_pack (u : Bits (p+1)) (b : Bool) :
    value p (pack (flat (p+1) 1) (fun _ => b) u) =
      (number u:ℝ) / 2^p - if b then 1 else 0 := by sorry

def numer (p : ℕ) (x : ℝ) : ℤ := ⌊x*2^p⌋
theorem numer_range (p : ℕ) (hx : |x| ≤ 1) : -(2:ℤ)^p ≤ numer p x ∧ numer p x ≤ 2^p := by sorry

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
    number ((MPSCoordinates.index k).symm u) = u.val := by sorry

theorem value_bits (p : ℕ) (hx : |x| ≤ 1) :
    value p (bits p x) = (numer p x:ℝ) / 2^p := by sorry

theorem bits_exact (p : ℕ) (hx : |x| ≤ 1) :
    value p (bits p x) = QueryPrecision.time p x := by sorry

end FourierSchur.OriginalAlphabet.Retained

end
end

-- Original Alphabet Finite Time
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖S v - S w‖ = ‖v-w‖ := by sorry

theorem time_composition {I H : Type*} [NormedAddCommGroup H]
    (hj : j ≤ d) (hd : 1 ≤ d) (hL : 240 ≤ L) (dual : Bool)
    (hs : (d:ℝ) ≤ Real.exp (C*L)) (A : ℝ) (x : I → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (v : I → HaarPair.Space k l j d) (hv : HasSum (fun i => ‖v i‖^2) 1)
    (S : HaarPair.Space k l j d → H) (hS : ∀ v w, ‖S v - S w‖ = ‖v-w‖) (Y : I → H) :
    let U := QueryPrecision.evolution (interaction k l j d dual) d
    let f := fun i => ‖Y i - S (U (digitalTime L A C (x i)) (v i))‖
    let t := fun i => ‖Y i - S (U (x i) (v i))‖
    (Summable fun i => f i ^ 2) ∧ Real.sqrt (∑' i, f i ^ 2) ≤ Real.exp (-(A+1)*L) →
    (Summable fun i => t i ^ 2) ∧ Real.sqrt (∑' i, t i ^ 2) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Expansion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    branch b v i z = if i = mark b z then v z else 0 := by sorry

def attach (b : ℕ) (v : Source p w l) (j : Packed k (letters (2^w) a)) : KeyFor k l w a :=
  (v,⟨j.1,j.2.1,mark b j.2.2⟩)

theorem branch_total {E : Type} [AddCommMonoid E] [Module ℂ E] (b : ℕ)
    (v : Tableaux.Word n (2*2^w) → ℂ)
    (F : Option (Tableaux.Word n (2*2^w)) → Tableaux.Word n (2*2^w) → E) :
    ∑ i, ∑ z, branch b v i z • F i z = ∑ z, v z • F (mark b z) z := by sorry

theorem expand_rows {E : Type} [AddCommMonoid E] [Module ℂ E] (b : ℕ)
    (x : Distribution k l (2^w) a)
    (F : ∀ i : KeyFor k l w a, Tableaux.Word i.2.1.card (2*2^w) → E) :
    ∑ i : KeyFor k l w a, ∑ z,
      branch b (x i.1 i.2.1 i.2.2.1) i.2.2.2 z • F i z =
    ∑ v : Source p w l, ∑ j : Packed k (letters (2^w) a),
      x v j.1 j.2.1 j.2.2 • F (attach b v j) j.2.2 := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Time Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ((BitVec.ofInt n a).setWidth m).toNat = (a % (2:ℤ)^m).toNat := by sorry

theorem time_sign (p : ℕ) (hx : |x| ≤ 1) :
    (quant p x).msb = decide (numer p x < 0) := by sorry

theorem time_low (p : ℕ) (hx : |x| ≤ 1) :
    (timeWord (quant p x)).1.toNat = (low p x hx).val := by sorry

theorem time_encode (p : ℕ) (hx : |x| ≤ 1) :
    code (timeWord (quant p x)) = OriginalAlphabet.Retained.bits p x := by sorry

theorem time_word_cost (p : ℕ) :
    HasCost (timeWord (p:=p)) (9*p+7) := by sorry

end FourierSchur.PulseSlot

end
end

-- Original Alphabet Time Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Linear time precision and summation of all controlled-call errors -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained
variable {L : ℕ} {A C : ℝ}

def coefficient (A C : ℝ) := 2*⌈A+1+(4*C+2)⌉₊ + 2

theorem digits_linear (hL : 1 ≤ L) (A C : ℝ) :
    timePrecision L A C + 2 ≤ coefficient A C * L := by sorry

theorem digits_bound (hL : 240 ≤ L) (h : coefficient A C ≤ L) :
    ((timePrecision L A C + 2:ℕ):ℝ) ≤ Real.exp L := by sorry

theorem bits_charge (hL : 240 ≤ L) (h : coefficient A C ≤ L) :
    ((timePrecision L A C + 2:ℕ):ℝ) * Real.exp (-(A+1+1)*L) ≤
      Real.exp (-(A+1)*L) := by sorry

theorem rounding_charge (hL : 240 ≤ L) (A : ℝ) :
    Real.exp (-(A+1)*L) + Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.OriginalAlphabet.Retained

end
end

-- Original Alphabet Fixed Time
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        (Summable fun i => err i^2) ∧ Real.sqrt (∑' i, err i^2) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Pulse Slot Process
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    executes.{u} f R D s (2*B+P) := by sorry

theorem executes.weaken {f : X → Space n} {R : X → X}
    {D : α → List α → X → ℝ} {s P' : ℕ} (h : executes.{u} f R D s P) (hP : P ≤ P') :
    executes.{u} f R D s P' := by sorry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem run_groups (f : E → Space n) (T : α → E ≃ₗᵢ[ℂ] E) (D : α → E → ℝ)
    (as : List α) (e : n ≤ M) (U : α → Circuit M) (hc : ∀ a, (U a).length ≤ P)
    (h : ∀ a v, ‖defect (U a) e (f v) (f (T a v))‖ = D a v) :
    executes.{u} f (fun x => groupProduct T as x) (fun a l x => D a (groupProduct T l x))
      as.length (as.length*P) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    tableBits q t b (signals a dual y v z) (order k (letters (2^w) a) j) u := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot All
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      g (2*B+g*P) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Signals
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    spread (header dual y v,tapeOf z) a = signals a dual y v z := by sorry

theorem wire_side {src : X → A} {f : X → Tape p w κ} (h : From src f 0)
    (a : Word p) (arr : Bool) : From src (fun i => side (f i) a arr) 0 := by sorry

theorem wire_spread {src : X → A} {f : X → ControlData p w κ τ} (h : From src f 0) :
    From src (fun x => spread (f x)) 0 := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Identity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      tableState q t b (signals a dual y v z) x := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Arrange
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (2+forwardCost p w k (2^p) (b^2)) := by sorry

theorem arrange_backward (k l p w b κ τ : ℕ) :
    From (arrange (k:=k) (l:=l) (p:=p) (w:=w) (κ:=κ) (τ:=τ) b)
      (fun x => x) (reverseCost p w k (2^p) (b^2)) := by sorry

theorem arrange_circuit (k l p w b κ τ : ℕ) :
    Reach (fun x : Before k l p w κ τ => ket (code x))
      (fun x => ket (code (arrange b x))) (arrangeCost k l p w b κ τ) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Signals
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem digit_cost (κ : ℕ) : HasCost (digit (κ:=κ)) 0 := by sorry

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

theorem recover_signal (c : Header τ) (x : Word (4*κ)) : recover (signal c x) = x := by sorry

theorem read_fields {src : X → A} {f : X → Quad κ} (h : From src f 0) (a : Bool) :
    From src (fun x => fields (f x) a) 0 := by sorry

theorem read_signal {src : X → A} {c : X → Header τ} {f : X → Word (4*κ)}
    (hc : From src c 0) (h : From src f 0) :
    From src (fun x => signal (c x) (f x)) 0 := by sorry

theorem quad_join {src : X → A} {f : X → Quad κ}
    (h : ∀ i, From src (fun x => f x i) 0) : From src f 0 := by sorry

theorem read_labels {src : X → A} {s : X → Signals 1 κ τ} (h : From src s 0) :
    From src (fun x => labels (s x)) 0 := by sorry

theorem read_recover {src : X → A} {s : X → Signals 1 κ τ} (h : From src s 0) :
    From src (fun x => recover (s x)) 0 := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Simulate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      faithful hr hb h U e V := by sorry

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
      ‖defect (beside L U) (Nat.add_le_add_left h L) (g (readRow a x)) (g (readRow a x'))‖^2 := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Pack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    From (fun x : Prior p m k l B κ τ => x) pack 0 := by sorry

theorem backward (p m k l B κ τ : ℕ) :
    From (pack (p:=p) (m:=m) (k:=k) (l:=l) (B:=B) (κ:=κ) (τ:=τ)) (fun x => x) 0 := by sorry

def packCost (p m k l B κ τ : ℕ) :=
  3*(width (Prior p m k l B κ τ) + width (Register p m k l B κ τ))

theorem arrange (p m k l B κ τ : ℕ) :
    Reach (fun x : Prior p m k l B κ τ => ket (code x))
      (fun x => ket (code (pack x))) (packCost p m k l B κ τ) := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Simultaneous action on the full coordinate register and all table entries -/
set_option autoImplicit false
set_option maxHeartbeats 930000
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
      ‖defect (beside j (beside L U)) (Nat.add_le_add_left (Nat.add_le_add_left h L) j) (g x) (g x')‖ := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (fun i => ket (code (i.1,y i.2))) n := by sorry

theorem add_pack {X L : Type} [Encoding L] {n : ℕ} (τ : ℕ)
    (x : X → L) (y : X → PulseRoute.SparseOutput p (4*κ) m k l B)
    (h : Reach (fun i => ket (code (x i))) (fun i => ket (code (y i))) n) :
    Reach (fun i : Header τ × X => ket (code (i.1,x i.2)))
      (fun i => ket (code (pack (i.1,y i.2)))) (n + packCost p m k l B κ τ) := by sorry

theorem first_reach (K p m k l B κ τ : ℕ) :
    Reach (fun i : Header τ × Carrier p (4*κ) m k l => ket (code (i.1,src i.2)))
      (fun i => ket (code (pack (i.1,left K B i.2))))
      (sparsePrice p (4*κ) m k l K B + packCost p m k l B κ τ) := by sorry

theorem second_reach (K p m k l B κ τ : ℕ) :
    Reach (fun i : Header τ × Carrier p (4*κ) m k l => ket (code (i.1,src i.2)))
      (fun i => ket (code (pack (i.1,right K B i.2))))
      (sparsePrice p (4*κ) m l k K B + packCost p m l k B κ τ) := by sorry

def state {X V I : Type} [Encoding V] [Fintype I] (u : X → V) (v : I → X) (x : I → ℂ) :=
  ∑ i, x i • ket (code (u (v i)))

theorem coherent {X L R I : Type} [Encoding L] [Encoding R] [Fintype I] {n : ℕ}
    {x : X → L} {y : X → R}
    (h : Reach (fun i => ket (code (x i))) (fun i => ket (code (y i))) n) :
    Reach (fun i : (I → X) × (I → ℂ) => state x i.1 i.2)
      (fun i => state y i.1 i.2) n := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Sparse Place Inactive
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (program p l h D).length = m * D.length := by sorry

theorem program_charge (p l : ℕ) (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : D.length ≤ 22*U.length) :
    (program p l h D).length ≤ m * (22*U.length) := by sorry

def padded (M : ℕ) (x : Register p m k l B κ τ) :=
  ReachPad (Nat.le_add_right _ (M-rowWidth k m B κ τ)) (ket (code x))

theorem stage_exact (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (t : Fin m) (x : Register p m k l B κ τ) :
    run (stage p l h D t) (padded M x) =
      if x.1.1.1 t then run (PulseRoutePlace.placed (Flags (Context p m τ) m) (Signals 1 κ τ)
        (Spare p l) (Meta p 0 k m) (DataRow 0 k m B) t h U) (padded M x)
      else padded M x := by sorry

theorem stage_off (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (t : Fin m) (x : Register p m k l B κ τ)
    (ho : x.1.1.1 t = false) : run (stage p l h D t) (padded M x) = padded M x := by sorry

theorem program_off (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (x : Register p m k l B κ τ)
    (ho : ∀ t, x.1.1.1 t = false) : run (program p l h D) (padded M x) = padded M x := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Wave
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      costLeft (k:=k) (l:=l) hr hb h U hg a dual y hk u v := by sorry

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
      costRight (k:=k) (l:=l) hr hb h U hg a dual y hk u v := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Sandwich
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (wrap e B V).length = 2*B.length + V.length := by sorry

theorem wrap_bound (e : n ≤ M) (B : Circuit n) (V : Circuit M)
    (x y z w v : I → Fin d → Space n)
    (hx : CircuitBound B x y δ)
    (hy : CoherentBound (fun i j => defect V e (y i j) (z i j)) ε)
    (hz : CoherentBound (fun i j => z i j - w i j) σ)
    (hw : CircuitBound (dagger B) w v δ) :
    CoherentBound (fun i j => defect (wrap e B V) e (x i j) (v i j)) (2*δ+ε+σ) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem head_width (τ : ℕ) : width (Header τ) = τ+6 := by sorry

theorem signal_width (κ τ : ℕ) : width (Signals 1 κ τ) = τ+6+4*κ := by sorry

theorem prior_width (p m k l B κ τ : ℕ) :
    width (Prior p m k l B κ τ) =
      τ+6 + (((1+m*(p+1+4*κ)+m)+outputWidth p 0 k m B)+(1+l*(p+1))) := by sorry

theorem context_width (p m τ : ℕ) :
    width (Flags (Context p m τ) m) = m + (τ+6 + (1+m*(p+1))) := by sorry

theorem register_width (p m k l B κ τ : ℕ) :
    width (Register p m k l B κ τ) =
      (m+(τ+6+(1+m*(p+1)))+m*(τ+6+4*κ)) + (1+l*(p+1)+outputWidth p 0 k m B) := by sorry

theorem pack_formula (p m k l B κ τ : ℕ) :
    packCost p m k l B κ τ =
      3*(2*(τ+8+l*(p+1) + outputWidth p 0 k m B) + m*(2*(p+2+4*κ)+τ+6)) := by sorry

def wireRate (p h B : ℕ) :=
  (h*(p+1) + (p+(1+h+p+1))) + h*(1+h+p+B)

theorem count_bound (hs : K < 2^p) (hk : k ≤ K) (h : ℕ) :
    widthN (k+h*K) ≤ 1+h+p := by sorry

theorem output_bound (hs : K < 2^p) (hk : k ≤ K) (h B : ℕ) :
    outputWidth p 0 k (h*K) B ≤ K*wireRate p h B := by sorry

def packRate (p h B κ τ : ℕ) :=
  3*(2*(τ+8+(p+1)+wireRate p h B) + h*(2*(p+2+4*κ)+τ+6))

theorem pack_bound (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K) (h B κ τ : ℕ) :
    packCost p (h*K) k l B κ τ ≤ K*packRate p h B κ τ := by sorry

def routeRate (p d h T κ τ : ℕ) :=
  PulseRoute.rate p (4*κ) d h T + packRate p h ((2*T)^2) κ τ

theorem price_bound (hs : K < 2^p) (hK : 0 < K) (hh : 0 < h)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T) (κ τ : ℕ) :
    price K p (h*K) k l ((2*T)^2) κ τ ≤ K*routeRate p (Nat.clog 2 K) h T κ τ := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Sparse Place Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    run (stage p l h D t) (padded M (first K B v)) = padded M (first K B v) := by sorry

theorem second_off (K : ℕ) (h : rowWidth l m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (t : Fin m) (v : Input p m k l κ τ)
    (ho : selected (frame K v.2) t = false) :
    run (stage p k h D t) (padded M (second K B v)) = padded M (second K B v) := by sorry

theorem first_overflow (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (v : Input p m k l κ τ)
    (hb : blocked (frame K v.2) = true) :
    run (program p l h D) (padded M (first K B v)) = padded M (first K B v) := by sorry

theorem second_overflow (K : ℕ) (h : rowWidth l m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (v : Input p m k l κ τ)
    (hb : blocked (frame K v.2) = true) :
    run (program p k h D) (padded M (second K B v)) = padded M (second K B v) := by sorry

theorem live_value (q : PulseSparse.Frame p (4*κ) m K) (c : Header τ)
    (t : Fin m) (a : Word p) (ht : slots q t = some a) :
    selected q t = true ∧
    recover (signal c ((opened q).2.1 t).2) = q.x a := by sorry

theorem first_live (K B : ℕ) (v : Input p m k l κ τ) (t : Fin m) (a : Word p)
    (ht : slots (frame K v.2) t = some a) :
    (first K B v).1.1.1 t = true ∧ recover ((first K B v).1.2 t) = v.2.x a := by sorry

theorem second_live (K B : ℕ) (v : Input p m k l κ τ) (t : Fin m) (a : Word p)
    (ht : slots (frame K v.2) t = some a) :
    (second K B v).1.1.1 t = true ∧ recover ((second K B v).1.2 t) = v.2.x a := by sorry

theorem inactive (q : PulseSparse.Frame p (4*κ) m K) (t : Fin m)
    (hn : ∀ a, slots q t ≠ some a) : selected q t = false := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (V : Circuit M) : (callOn (k:=k) (w:=w) (κ:=κ) (τ:=τ) (b:=b) l t e V).length = V.length := by sorry

theorem ctrl_inj (t : Word p) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2)) :
    Function.Injective (fun z : Cells p w κ =>
      label t (controls dual y v z) (spread (controls dual y v z))) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Transition
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (4*Real.exp (-(A*L)) + g*Real.exp (-(A*L))) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Matches x y (ket (code (x i))) (ket (code (y i))) := by sorry

theorem linear_reach {x : X → L} {y : X → R}
    (h : Reach (fun i => ket (code (x i))) (fun i => ket (code (y i))) n) :
    Reach (fun i : Matched x y => i.val.1) (fun i => i.val.2) n := by sorry

def SameError (x : X → L) (y : X → R) (h : width R ≤ M) (D : Circuit M)
    (e : width L ≤ N) (C : Circuit N) : Prop :=
  ∀ u v u' v', Matches x y u v → Matches x y u' v' →
    ‖defect C e u u'‖ = ‖defect D h v v'‖

theorem SameError.bypass {x : X → L} {y : X → R} {h : width R ≤ M} {D : Circuit M}
    {e : width L ≤ N} {C : Circuit N} (hc : SameError x y h D e C) (i : X)
    (ho : run D (ReachPad h (ket (code (y i)))) = ReachPad h (ket (code (y i)))) :
    run C (ReachPad e (ket (code (x i)))) = ReachPad e (ket (code (x i))) := by sorry

theorem finish {x : X → L} {y : X → R}
    (pre : Reach (fun i => ket (code (x i))) (fun i => ket (code (y i))) n)
    (h : width R ≤ M) (D : Circuit M) :
    ∃ N, ∃ e : width L ≤ N, ∃ C : Circuit N, C.length ≤ 2*n + D.length ∧ SameError x y h D e C := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Load
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (loadCost Y k l p w b κ τ) := by sorry

theorem load (F : Words k l p w → Y) (h : From F (fun u => u) 0)
    (h' : From (fun u => u) F 0) (b : ℕ) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2)) :
    Reach (bare (κ:=κ) F) (batch b dual y v) (loadCost Y k l p w b κ τ) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Placed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (put (k:=k) (w:=w) (κ:=κ) (τ:=τ) (b:=b) l e V t).length = V.length := by sorry

theorem inputGrid_eq (t : Word p) (b : ℕ) (dual : Bool) (y : PulseChoice)
    (v : BitVec (τ+2)) (x : GridAmplitudes k l p w κ) :
    PulseRoutePlace.tableGrid t (fun z => spread (controls dual y v z)) (payload b) x =
      inputGrid (allGroups p) t b t dual y v x := by sorry

theorem place_error (t : Word p) (e : rowWidth k (2^p) b w κ τ ≤ M) (V : Circuit M)
    (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2)) (x x' : GridAmplitudes k l p w κ) :
    let n := idleWidth k l p w (2^p) b t
    let j := gridBits (2^p) (2^w) κ
    let f := inputGrid (k:=k) (l:=l) (w:=w) (κ:=κ) (allGroups p) t b t dual y v
    let W := put (k:=k) (w:=w) (κ:=κ) (τ:=τ) (b:=b) l e V t
    ‖defect W (Nat.le_add_right _ _) (batch b dual y v x) (batch b dual y v x')‖ =
      ‖defect (beside j (beside n V)) (Nat.add_le_add_left (Nat.add_le_add_left e n) j)
        (f x) (f x')‖ := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Call
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    run C (ReachPad e (ket (code (x i)))) = ReachPad e (ket (code (x i))) := by sorry

theorem compile {x : X → L} {y : X → Register p m k l B κ τ}
    (pre : Reach (fun i => ket (code (x i))) (fun i => ket (code (y i))) n)
    (h : rowWidth k m B κ τ ≤ M) (U : Circuit M) :
    ∃ N, ∃ e : width L ≤ N, ∃ C : Circuit N, C.length ≤ charge n m U.length ∧
      Executes x y h U e C := by sorry

abbrev Raw (p m k l κ τ : ℕ) := Header τ × PulseSparse.Raw p (4*κ) m k l

theorem first_call (K p l : ℕ) (h : rowWidth k m B κ τ ≤ M) (U : Circuit M) :
    ∃ N, ∃ e : width (Raw p m k l κ τ) ≤ N, ∃ C : Circuit N,
      C.length ≤ charge (price K p m k l B κ τ) m U.length ∧
      Executes (start (p:=p) (k:=k) (l:=l)) (first K B) h U e C := by sorry

theorem second_call (K p k : ℕ) (h : rowWidth l m B κ τ ≤ M) (U : Circuit M) :
    ∃ N, ∃ e : width (Raw p m k l κ τ) ≤ N, ∃ C : Circuit N,
      C.length ≤ charge (price K p m l k B κ τ) m U.length ∧
      Executes (start (p:=p) (k:=k) (l:=l)) (second K B) h U e C := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Decode
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        (fun z u => (routeBasis k l q (x z)).val u) := by sorry

theorem invert_order (x : GridAmplitudes k l p w κ) :
    bare (k:=k) (l:=l) (p:=p) (w:=w) id x =
      bare (k:=l) (l:=k) (p:=p) (w:=w) (κ:=κ) Prod.swap (fun z u => x z u.swap) := by sorry

theorem fromLeft (κ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (v : W k l (2^p) (2^w)) :
    inBasisCells κ k l (chosen (2^w) hg dual y) v =
      bare (k:=k) (l:=l) (p:=p) (w:=w) id (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y v) := by sorry

theorem fromRight (κ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (v : W k l (2^p) (2^w)) :
    inBasisCells κ k l (chosen (2^w) hg dual y) v =
      bare (k:=l) (l:=k) (p:=p) (w:=w) Prod.swap (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y v) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      groupCost hr hb h U hg j dual y hk hl u v := by sorry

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
      groupCost hr hb h U hg j dual y hk hl u v := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      K*rate p (Nat.clog 2 K) h T κ τ r := by sorry

theorem first_sparse (hs : K < 2^p) (hK : 0 < K) (hh : 0 < h)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T)
    (e : rowWidth k (h*K) ((2*T)^2) κ τ ≤ M) (U : Circuit M) :
    ∃ N, ∃ j : width (Raw p (h*K) k l κ τ) ≤ N, ∃ C : Circuit N,
      C.length ≤ K * rate p (Nat.clog 2 K) h T κ τ U.length ∧
      Executes (start (p:=p) (k:=k) (l:=l)) (first K ((2*T)^2)) e U j C ∧
      ∀ i : Input p (h*K) k l κ τ, blocked (frame K i.2) = true →
        run C (ReachPad j (ket (code (start i)))) = ReachPad j (ket (code (start i))) := by sorry

theorem second_sparse (hs : K < 2^p) (hK : 0 < K) (hh : 0 < h)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T)
    (e : rowWidth l (h*K) ((2*T)^2) κ τ ≤ M) (U : Circuit M) :
    ∃ N, ∃ j : width (Raw p (h*K) k l κ τ) ≤ N, ∃ C : Circuit N,
      C.length ≤ K * rate p (Nat.clog 2 K) h T κ τ U.length ∧
      Executes (start (p:=p) (k:=k) (l:=l)) (second K ((2*T)^2)) e U j C ∧
      ∀ i : Input p (h*K) k l κ τ, blocked (frame K i.2) = true →
        run C (ReachPad j (ket (code (start i)))) = ReachPad j (ket (code (start i))) := by sorry

end FourierSchur.PulseSparsePlace

end
end

-- Pulse Slot Before
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (loadCost (Words k l p w) k l p w b κ τ) := by sorry

theorem beforeRight (k l p w b κ τ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j)
    (dual : Bool) (y : PulseChoice) (u : ℝ) :
    Reach (inBasisCells κ k l (chosen (2^w) hg dual y))
      (stageRight (k:=k) (l:=l) (w:=w) b κ τ hg dual y u)
      (loadCost (Words k l p w) l k p w b κ τ) := by sorry

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Place Armed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
          (rowWidth k m B κ τ))) (code z.2) x) := by sorry

theorem include_basis (t : Fin m) (v : Register p m k l B κ τ) :
    includeRow t (rest t v) (ket (code (port t v))) = ket (code v) := by sorry

theorem include_error (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (t : Fin m)
    (z : Rest p k l B κ τ t) (hz : z.1.1.1 t = true)
    (x y : Space (rowWidth k m B κ τ)) :
    ‖defect (stage p l h D t) (Nat.le_add_right _ _) (includeRow t z x) (includeRow t z y)‖ =
      ‖defect U h x y‖ := by sorry

theorem include_sum {I : Type} [Fintype I] (t : Fin m) (z : Rest p k l B κ τ t)
    (v : I → Register p m k l B κ τ) (hs : ∀ i, rest t (v i) = z) (x : I → ℂ) :
    includeRow t z (∑ i, x i • ket (code (port t (v i)))) = ∑ i, x i • ket (code (v i)) := by sorry

theorem row_error {I J : Type} [Fintype I] [Fintype J] (h : rowWidth k m B κ τ ≤ M)
    (U : Circuit M) (D : Circuit (M+1)) (hd : Controls U D) (t : Fin m)
    (z : Rest p k l B κ τ t) (hz : z.1.1.1 t = true)
    (v : I → Register p m k l B κ τ) (w : J → Register p m k l B κ τ)
    (hv : ∀ i, rest t (v i) = z) (hw : ∀ j, rest t (w j) = z) (x : I → ℂ) (y : J → ℂ) :
    ‖defect (stage p l h D t) (Nat.le_add_right _ _)
      (∑ i, x i • ket (code (v i))) (∑ j, y j • ket (code (w j)))‖ =
    ‖defect U h (∑ i, x i • ket (code (port t (v i)))) (∑ j, y j • ket (code (port t (w j))))‖ := by sorry

end FourierSchur.PulseSparsePlace

end
end
