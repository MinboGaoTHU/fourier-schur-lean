import Reference.Workspace.Ledger
import Reference.Interactions.LedgerChosen
import Reference.Workspace.Core
import Reference.CircuitPrimitives.SmallUniformPathUpdate
import Reference.Gaussian.Sign
import Reference.RowOperations.RowCircuitGeneratorInput
import Reference.ExteriorPowers.WireOperations
import Reference.Workspace.PrintDraw
import Reference.AlphabetCircuits.DensePair
import Reference.AlphabetCircuits.GridSurround
import Reference.RowOperations.RowHalvingPaidAssembly
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Dedup
import Reference.CollectiveSwaps.Outer
import Reference.CircuitAssembly.StablePrint

-- Main Install Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    factor (H.eval L) (T.eval L) (Y.eval L) = (30*H+H+H*T+Y).eval L := by sorry

theorem reserve_mass (T Y : ℕ)
    (hg : g ≤ m*H) (hs : squares l ≤ m*H)
    (hr : ∀ b ∈ l, (b:ℝ) ≤ radius m w * (H:ℝ)) :
    let J := (factor H T Y : ℝ)
    30*(squares l:ℝ) ≤ (m:ℝ)*J ∧
    (∀ b ∈ l, (b:ℝ) ≤ radius m w * J) ∧
    (Y:ℝ) ≤ J ∧
    (g:ℝ) + ((squares l*T:ℕ):ℝ) ≤ (m:ℝ)*J := by sorry

theorem precision_cap (s : ℕ) (ha : Nat.clog 2 a ≤ R) (hu : u ≤ R) :
    10 ≤ 3*MainTensor.target a s u ∧ 3*MainTensor.target a s u ≤ 2^(3*R+8) := by sorry

theorem full_weight {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hi : 2 ≤ z) (hs : z ≤ a^2) :
    weight p z z ≤ (a:ℝ)^3 := by sorry

end FourierSchur.MainInstall.Ticket

end
end

-- Main Install Window
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (rescale P).eval R = P.eval (5*R+9) := by sorry

theorem index_digits (hm : Nat.clog 2 a ≤ R) (hi : i ≤ a^2) (hq : q ≤ 2^(3*R+8)) :
    Nat.clog 2 (2*i*q) ≤ 5*R+9 := by sorry

theorem window {c : ℕ} {P : Polynomial ℕ} (hm : Nat.clog 2 a ≤ R) (hv : v ≤ R)
    (hi : (i,i) ∈ RecursionNode.tensorCalls (max 1 s) a)
    (h : c ≤ i * P.eval (Nat.clog 2 (2*i*(3*target a s v)))) :
    c ≤ a^2 * (rescale P).eval R := by sorry

theorem window_cost {c : ℕ} {P : Polynomial ℕ} (hp : 0 < p) (hp' : p ≤ 1)
    (hm : Nat.clog 2 a ≤ R) (hv : v ≤ R)
    (hi : (i,i) ∈ RecursionNode.tensorCalls (max 1 s) a)
    (h : (c:ℝ) ≤ weight p i i * ((P.eval (Nat.clog 2 (2*i*(3*target a s v))):ℕ):ℝ)) :
    c ≤ a^3 * (rescale P).eval R := by sorry

end FourierSchur.MainInstall.Ticket

end
end

-- Main Tensor Segment Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun i => binarySegment (M i) (H i) (compression p (B i))) := by sorry

theorem compression_valid (hp : 0 < p) (hb : 2 ≤ b) :
    1 < (compression p b:ℝ) ∧
      16*(b:ℝ) ≤ (compression p b:ℝ)^(p/2) := by sorry

def ratePower (p : ℝ) := 4 + ⌈p⌉₊ + ⌈10/p⌉₊

theorem rounded_overhead (hp : 0 < p) (hb : 2 ≤ b) :
    overhead p b (compression p b) ≤ 4*(b:ℝ)^ratePower p := by sorry

def allowance (p : ℝ) (b m w : ℕ) := weight p m w * (16*(b:ℝ)^ratePower p)

end FourierSchur.MainTensor

end
end

-- Main Tensor Allowance
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      allowance p b m w := by sorry

theorem keyed_step (Y : Node m w b) (hp : 0 < p) (hm : 2 ≤ m)
    (hw : 1 ≤ w) (hb : 2 ≤ b) {calls tensors : List (ℕ × ℕ)}
    (hc : List.ofFn Y.d = calls.map Prod.fst) (ht : List.ofFn Y.a = tensors.map Prod.fst) :
    let s := binarySegment m w (compression p b)
    Y.work p (compression p b) +
      ((dispatch w s calls tensors).map (fun z => allowance p b z.1 z.2.1)).sum ≤
        allowance p b m w := by sorry

end FourierSchur.MainTensor

end
end

-- Main Install Purse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (purse G T Q).eval L = 2 + factor (2*G.eval L) (T.eval L) (Q.eval L) := by sorry

theorem purse_mass (T Y : ℕ) (hh : factor H T Y ≤ b)
    (hg : g ≤ m*H) (hs : squares l ≤ m*H)
    (hr : ∀ a ∈ l, (a:ℝ) ≤ radius m w * (H:ℝ)) :
    30*(squares l:ℝ) ≤ (m:ℝ)*b ∧
    (∀ a ∈ l, (a:ℝ) ≤ radius m w * (b:ℝ)) ∧
    (Y:ℝ) ≤ b ∧
    (g:ℝ) + ((squares l*T:ℕ):ℝ) ≤ (m:ℝ)*b := by sorry

theorem clip (hp : 0 < p) (hb : 2 ≤ b) (hm : 2 ≤ m) :
    binarySegment m w (compression p b) < m := by sorry

theorem short_split (h : min (w^2) m ≤ compression p b) :
    binarySegment m w (compression p b) = 1 := by sorry

theorem settle {c : ℝ} (Y : Node m w b) (hp : 0 < p) (hm : 2 ≤ m)
    (hw : 1 ≤ w) (hb : 2 ≤ b)
    (hc : c + RecursionNode.invoice (allowance p b) [] ≤
       Y.work p (compression p b) + Y.children (compression p b) (allowance p b)) :
    c ≤ allowance p b m w := by sorry

end FourierSchur.MainInstall.Ticket

end
end

-- Main Xor Eval
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (hg : Evaluates G z y) (hf : Evaluates F x z) : Evaluates (G.comp F) x y := by sorry

theorem Evaluates.pair {F : Map n r} {G : Map n m} {x : Bits n} {z : Bits r} {y : Bits m}
    (hf : Evaluates F x z) (hg : Evaluates G x y) : Evaluates (F.pair G) x (join z y) := by sorry

theorem Evaluates.chain {d s : ℕ} {T : ℕ → Map r r} {Z : Map r m}
    {x : ℕ → Bits r} {y : Bits m} (ht : ∀ i < d, Evaluates (T i) (x i) (x (i+1)))
    (he : Evaluates Z (x d) y) (h : ∀ i, (T i).scratch ≤ s) (hz : Z.scratch ≤ s) :
    Evaluates (Map.chain T Z d s h hz) (x 0) y := by sorry

end FourierSchur.MainXor

end
end

-- Main Xor Stack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem step_zero (hw : 0<w) : step hR M base pre post read hw 0 = base hw := by sorry

theorem step_succ (hw : 0<w) (k : ℕ) :
    step hR M base pre post read hw (k+1) =
      ((post hw k).comp (Map.repeatPair hR (fun i =>
        (step hR M base pre post read hw k).comp (read hw k i)))).comp (pre hw k) := by sorry

end FourierSchur.MainXor.Stack

namespace FourierSchur.MainXor.Stack

def off (M : ℕ → ℕ → ℕ) (R w k : ℕ) :=
  ∑ i ∈ Finset.range k, ((R*M w i + R*M w i) + R*M w i + (M w i + M w i))

theorem off_succ (M : ℕ → ℕ → ℕ) (R w k : ℕ) :
    off M R w (k+1) = off M R w k +
      ((R*M w k + R*M w k) + R*M w k + (M w k + M w k)) := by sorry

end FourierSchur.MainXor.Stack

end
end

-- Main Xor Stack Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Uniform parameters W (fun i => if A i=B i then D i else []) := by sorry

attribute [local irreducible] EffectiveLibraryBits.Fast A2TM.Small
theorem print_up (D : ∀ i, ℕ → Circuit (W i)) (hW : Fast W) (hK : A2TM.Small K)
    (hD : ∀ (u v : ℕ → ℕ), Fast u → A2TM.Small v →
      Uniform parameters (fun q => W (u q)) (fun q => D (u q) (v q))) :
    Uniform parameters W (fun q => (List.range (K q)).flatMap (D q)) := by sorry

theorem print_down (D : ∀ i, ℕ → Circuit (W i)) (hW : Fast W) (hK : A2TM.Small K)
    (hD : ∀ (u v : ℕ → ℕ), Fast u → A2TM.Small v →
      Uniform parameters (fun q => W (u q)) (fun q => D (u q) (v q))) :
    Uniform parameters W (fun q => (List.range (K q)).reverse.flatMap (D q)) := by sorry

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
      (List.range (radix^(K i))).flatMap ((D i).row radix (K i))) := by sorry

end FourierSchur.MainXor.Stack

end
end

-- Main Xor Stack Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem off_le (M : ℕ → ℕ → ℕ) (R w : ℕ) : Monotone (off M R w) := by sorry

theorem addr_c (M : ℕ → ℕ → ℕ) (R w : ℕ) (top : Loc) (d k x : ℕ) (hk : k≤d) :
    (addr M R w top d k x).c = top.c + (off M R w d - off M R w k) := by sorry

theorem addr_child (M : ℕ → ℕ → ℕ) (R w : ℕ) (top : Loc) (d k x r : ℕ) (hk : k<d) :
    addr M R w top d k (x*(2*R)+r) =
       child (addr M R w top d (k+1) x).c R (M w k) (r%R) := by sorry

def slot (hR : 0<R) (t : ℕ) : Fin R := ⟨t%R,Nat.mod_lt _ hR⟩

theorem slot_val (hR : 0<R) (j : Fin R) : slot hR j.val = j := by sorry

theorem slot_add (hR : 0<R) (j : ℕ) : slot hR (R+j) = slot hR j := by sorry

theorem slot_list {α : Type} (hR : 0<R) (F : Fin R → List α) :
    (List.range R).flatMap (fun i => F (slot hR i)) = (List.finRange R).flatMap F := by sorry

theorem pair_list {α : Type} (hR : 0<R) (P Q : List α) (F : Fin R → List α) :
    (List.range (2*R)).flatMap (fun i => (if i=0 then P else []) ++
      ((if i=R then Q else []) ++ F (slot hR i)) ++ (if i+1=2*R then P else [])) =
    P ++ ((List.finRange R).flatMap F ++ Q ++ (List.finRange R).flatMap F) ++ P := by sorry

end FourierSchur.MainXor.Stack

end
end

-- Main Tensor Root Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem poly_monotone (hf : IsPolynomial f) : Monotone f := by sorry

theorem baseExtra_fast : Fast (fun z => baseExtra (callParse z)) := by sorry

theorem digit_space (i : ℕ) : SmallDigits.size i ≤ i*(digits i+1) := by sorry

theorem raw_layout (hi : 2 ≤ i) (a t : ℕ) :
    baseExtra (i,a,t) =
      frameRoom i + (SmallDigits.size i + splitRoom i) +
        allot i (SmallValid.bits (denom i t)) + 3 + skipFee (digits i) + 1 := by sorry

theorem front_space (hi : 2 ≤ i) :
    frameRoom i + (SmallDigits.size i + splitRoom i) + 3 + skipFee (digits i) + 1 ≤
      i * (100 * (digits i + 1)) := by sorry

theorem root_precision (s : ℕ) (hm : Nat.clog 2 a ≤ R) (hr : v ≤ R) (hi : i ≤ a^2) :
    SmallDigits.precision i (SmallValid.bits (denom i (3*target a s v))) ≤ 11*R+17 := by sorry

def rootSpaceFee (r : ℕ) :=
  100 * (2*r + 2) + 4000000000001 * ((2*r+2) + SmallCost.poly (11*r+17))

theorem rootSpaceFee_poly : IsPolynomial rootSpaceFee := by sorry

theorem base_space (hi : 2 ≤ i) (ht : i ≤ a^2) (s : ℕ)
    (hm : Nat.clog 2 a ≤ R) (hr : v ≤ R) :
    baseExtra (i,a,3*target a s v) ≤ i * rootSpaceFee R := by sorry

theorem base_child_space (hm : Nat.clog 2 a ≤ R) (hr : v ≤ R)
    (hi : (i,i) ∈ tensorCalls (max 1 s) a) :
    baseExtra (i,a,3*target a s v) ≤ a^2 * rootSpaceFee R := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Root Tally
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (cast (congrArg Circuit e) T).length = T.length := by sorry

theorem raw_gate :
    ∃ G, IsPolynomial G ∧ ∀ {a i v R : ℕ} (s : ℕ), 2 ≤ i → i ≤ a^2 →
      Nat.clog 2 a ≤ R → v ≤ R →
      (rootQFT (i,a,3*target a s v)).length ≤ i^4 * G R := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Live Shape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem canonical_valid (x : Instance) : RowCircuitGenerator.valid (canonical x) := by sorry

theorem canonical_eq {n q : ℕ} (hn : 2 ≤ n) (hq : 10 ≤ q) :
    canonical (n,n,q) = (n,n,q) := by sorry

theorem canonical_wires (x : Instance) : W x.1 ≤ W (canonical x).1 := by sorry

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
    (w : MainSpacePrint.Whole T K e p) (hLoad : Load T K e) : Issued p := by sorry

end FourierSchur.MainTensor.Live

end
end

-- Main Tensor Live Directory
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (labels U).length ≤ b+1 := by sorry

theorem budget_fast (P : Polynomial ℕ) : Fast (fun j => budget P (callParse j)) := by sorry

end FourierSchur.MainTensor.Live

end
end

-- Main Tensor Live Source
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (hv : 0 ≤ v) (src : Source V lib t K v r) : Load T K e := by sorry

theorem issue_of_source (layer : Layer61 V T t K e)
    (hv : 0 ≤ v) (src : Source V lib t K v r)
    (w : MainSpacePrint.Whole T K e p) : Issued p := by sorry

end FourierSchur.MainTensor.Live

end
end

-- Main Space Layer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem pos (hv : 0<v) (k : ℕ) : 0<cap v k := by sorry

theorem view_group (hm : 0<m) (hR : 0<R) (X : Bank (R*m^2) w) (r : Fin R) :
    view (pow_pos hm 2) m 0 (groupBank X r) =
    view (Nat.mul_pos hR (pow_pos hm 2)) m r.val X := by sorry

def split (hv : 0<v) (hR : 0<R) (a : Fin R → ZMat v)
    (X : Bank (cap v (k+1)) w) (r : Fin R) : Bank (cap v k) w :=
  groupBank (applyFeed (pos hv (k+1)) (R*cap v k) (branch hR a (v^k)) X) r

def combine (hv : 0<v) (hR : 0<R) (c : Fin R → ZMat v)
    (X : Fin R → Bank (cap v k) w) : Bank (cap v (k+1)) w :=
  applyFeed (Nat.mul_pos hR (pos hv k)) (cap v (k+1)) (collect hv c (v^k)) (ungroupBank X)

theorem view_split (hv : 0<v) (hR : 0<R) (a : Fin R → ZMat v)
    (X : Bank (cap v (k+1)) w) (r : Fin R) :
    view (pos hv k) (v^k) 0 (split hv hR a X r) =
      ModularProduct.block (a r) (view (pos hv (k+1)) (v^(k+1)) 0 X) := by sorry

theorem view_combine (hv : 0<v) (hR : 0<R) (c : Fin R → ZMat v)
    (X : Fin R → Bank (cap v k) w) :
    view (pos hv (k+1)) (v^(k+1)) 0 (combine hv hR c X) =
      ModularProduct.merge c (fun r => view (pos hv k) (v^k) 0 (X r)) := by sorry

def product (hv : 0<v) (hR : 0<R) (a b c : Fin R → ZMat v) (w k : ℕ) :
    Bank (cap v k) w → Bank (cap v k) w → Bank (cap v k) w :=
  Nat.rec (motive:=fun d => Bank (cap v d) w → Bank (cap v d) w → Bank (cap v d) w)
    (fun X Y i => X i * Y i)
    (fun _ f X Y => combine hv hR c (fun r =>
      f (split hv hR a X r) (split hv hR b Y r))) k

theorem product_zero (hv : 0<v) (hR : 0<R) (a b c : Fin R → ZMat v) (w : ℕ)
    (X Y : Bank (cap v 0) w) :
    product hv hR a b c w 0 X Y = fun i => X i * Y i := by sorry

theorem product_succ (hv : 0<v) (hR : 0<R) (a b c : Fin R → ZMat v) (w k : ℕ)
    (X Y : Bank (cap v (k+1)) w) :
    product hv hR a b c w (k+1) X Y = combine hv hR c (fun r =>
      product hv hR a b c w k (split hv hR a X r) (split hv hR b Y r)) := by sorry

theorem view_product (hv : 0<v) (hR : 0<R) (a b c : Fin R → ZMat v)
    (X Y : Bank (cap v k) w) :
    view (pos hv k) (v^k) 0 (product hv hR a b c w k X Y) =
      ModularProduct.recursive a b c w k
        (view (pos hv k) (v^k) 0 X, view (pos hv k) (v^k) 0 Y) := by sorry

def slice (hR : 0<R) (hm : 0<m) (r : Fin R) :
    BinaryMap (R*m+R*m) (m+m) :=
  let e := BinaryMap.entry hm r
  (e.comp (BinaryMap.fst (Nat.mul_pos hR hm) (R*m))).pair
    (e.comp (BinaryMap.snd (R*m) (Nat.mul_pos hR hm)))

theorem slice_run (hR : 0<R) (hm : 0<m) (r : Fin R) (X Y : Fin R → Bits m) :
    ComputesBits (slice hR hm r) (join (pack X) (pack Y)) (join (X r) (Y r)) := by sorry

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
    ComputesBits (enter hv hR a hw k) (frame X) (pack (fun r => frame (split hv hR a X r))) := by sorry

theorem begin_run (hv : 0<v) (hR : 0<R) (a b : Fin R → ZMat v)
    (hw : 0<w) (X Y : Bank (cap v (k+1)) w) :
    ComputesBits (beginLayer hv hR a b hw k) (join (frame X) (frame Y))
      (join (pack (fun r => frame (split hv hR a X r))) (pack (fun r => frame (split hv hR b Y r)))) := by sorry

theorem end_run (hv : 0<v) (hR : 0<R) (c : Fin R → ZMat v)
    (hw : 0<w) (X : Fin R → Bank (cap v k) w) :
    ComputesBits (endLayer hv hR c hw k) (pack (fun r => frame (X r))) (frame (combine hv hR c X)) := by sorry

end FourierSchur.MainSpace

end
end

-- Main Horner Compact Blocks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    MainXor.Evaluates (MainXor.Map.lift A) x y := by sorry

theorem eval_product (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (x : Inputs n w) :
    MainXor.Evaluates (F.low hn hw) (join (table x.1) (table x.2)) (table (lowProduct x)) := by sorry

def mult (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) : MainXor.Map (size n w + size n w) (size n w) :=
  let R := BinaryMap.fst (sp hn hw) (span n w)
  let I := BinaryMap.snd (span n w) (sp hn hw)
  let J := fun A B => (F.low hn hw).comp (MainXor.Map.lift (duo (sz hn hw) (sz hn hw) A B))
  ((MainXor.Map.lift (arith .diff hn hw)).comp ((J R R).pair (J I I))).pair
    ((MainXor.Map.lift (arith .plus hn hw)).comp ((J R I).pair (J I R)))

theorem mult_run (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (x y : Block n w) :
    MainXor.Evaluates (mult F hn hw) (join (block x) (block y)) (block (bmul x y)) := by sorry

theorem mult_print (F : MainSpace.Family τ) (hf : Fast f) (hg : Small g) (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) :
    MainXor.Printed (fun a => mult F (hn a) (hw a)) := by sorry

end FourierSchur.MainHorner.Compact

end
end
