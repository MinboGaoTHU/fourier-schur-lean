import Reference.CircuitAssembly.Dyadic
import Reference.Gaussian.CutoffCircuit
import Reference.RowOperations.RowRecursionPrintJoin
import Reference.AlphabetCircuits.GridRequestTM
import Reference.PulseCircuits.CircuitPrinterCells
import Reference.Gaussian.StatePreparation
import Reference.Permutations.PreparationError
import Reference.RowOperations.RowExtensionPrinterChain
import Reference.CircuitPrimitives.PermutationNetworkPair
import Reference.Recursion.Direct

-- Main Dyadic Binary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform exact dyadic amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits A2TM
open NandCompiler (ket zeros join left right join_left join_right)
open SmallEraseTM (parameters)
open ElementaryFixed (C W cv val)
open BitCircuit (code width)
open DyadicFlag (ndata ndigit total encode digit marks marked)
open FlagFourier (state)
open DiscreteGaussianPrint (cutRows cutCount cutFlag cut_before cut_safe cut_run cutRows_fast cutFlag_fast cutCount_fast cutWidth_fast)

theorem mgDyad_block (d : ℕ) (z : C d) (hz : ‖cv z‖ ≤ 1)
    (y : Bits (width (C d))) (t : Bits (mgDyadWork d)) :
    (y ≠ encode z → run (mgDyad d) (ket (join (encode z) (zeros (mgDyadWork d)))) (join y t) = 0) ∧
    (y = encode z → t = zeros (mgDyadWork d) →
      run (mgDyad d) (ket (join (encode z) (zeros (mgDyadWork d)))) (join y t) = cv z / 2) := by sorry

theorem mgDyad_size (d : ℕ) :
    d ≤ (mgDyad d).length ∧ mgDyadWork d + (mgDyad d).length ≤ 1000000*(d+1)^3 := by sorry

theorem mgDyad_uniform :
    Uniform parameters (fun d => width (C d)+mgDyadWork d) mgDyad := by sorry

theorem mgDyad_inverse :
    Uniform parameters (fun d => width (C d)+mgDyadWork d) (fun d => dagger (mgDyad d)) := by sorry

theorem mgDyad_binary {f : ℕ → ℕ} (hf : Fast f) :
    Uniform parameters (fun q => width (C (f q))+mgDyadWork (f q)) (fun q => mgDyad (f q)) := by sorry

theorem mgDyad_memory : Fast mgDyadWork := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Recursion Print Heads Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The printed two-clock circuit acts on row-major payloads. Neither
the overflow flag nor the change of clock width inspects the payload.
In particular there is no permutation of the letter bits. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPrint.Heads
open Model SmallUniform Control ShuffleLift RowRecursion
open InteractionLayerNext
open NandCompiler (ket join)
open Tableaux (Word)
variable {M d N v s : ℕ}

theorem flag_pair (b : ℕ) (t : Bits (tag M)) (k l : Fin (M+1))
    (x y : Bits (letter M d)) (f : Bool) :
    run (RowRecursionPrint.circuit M d b)
        (ket (latched (pair (bits M) t k.val l.val x y) f (memory M))) =
      ket (latched (pair (bits M) t k.val l.val x y) (f ^^ overflow b k l) (memory M)) := by sorry

theorem prepare_bit (b : ℕ) (h : room M d ≤ N) (p : Bits (region M d)) (g : Bool)
    (hf : run (RowRecursionPrint.circuit M d b) (ket (latched p false (memory M))) =
      ket (latched p (false ^^ g) (memory M))) :
    run (prepare b h) (ReachPad ((strict h).le.trans (Nat.le_add_right _ 3)) (ket p)) =
      skipSlot N g (ReachPad (strict h).le (ket p)) := by sorry

theorem prepare_pair (b : ℕ) (h : room M d ≤ N) (t : Bits (tag M))
    (k l : Fin (M+1)) (x y : Bits (letter M d)) :
    run (prepare b h) (ReachPad ((strict h).le.trans (Nat.le_add_right _ 3))
        (ket (pair (bits M) t k.val l.val x y))) =
      skipSlot N (overflow b k l)
        (ReachPad (strict h).le (ket (pair (bits M) t k.val l.val x y))) := by sorry

theorem guard_pair (b : ℕ) (h : room M d ≤ N) {c : Circuit N} (hc : quiet c)
    (t : Bits (tag M)) (k l : Fin (M+1)) (x y : Bits (letter M d)) :
    let f := overflow b k l
    let a := ReachPad (strict h).le (ket (pair (bits M) t k.val l.val x y))
    run (guardedTest b h c) (ReachPad ((strict h).le.trans (Nat.le_add_right _ 3))
        (ket (pair (bits M) t k.val l.val x y))) =
      slot (flat (N+2) 1) (fun _ => f)
        (ReachPad (Nat.le_add_right N 2) (if f then a else run c a)) := by sorry

theorem child_pair (hm : 1 ≤ M) (t : Bits (tag M)) (k l : Fin (M+1))
    (x y : Bits (letter M d)) (hk : k.val ≤ d*v) (hl : l.val ≤ d*v) :
    run (child hm d v) (ReachPad (old M d v) (ket (pair (bits M) t k.val l.val x y))) =
      ReachPad (new M d v) (ket (pair (bits (d*v)) t k.val l.val x y)) := by sorry

theorem physical_pair (hm : 1 ≤ M) (d v : ℕ) (t : Bits (tag M)) (k l : Fin (M+1))
    (x y : Bits s) (hs : s = letter M d)
    (h₀ : span (tag M) s (bits M) ≤ total M d v)
    (h₁ : span (tag M) s (bits (d*v)) ≤ total M d v) :
    let f := overflow (d*v) k l
    let a := ReachPad h₀ (ket (pair (bits M) t k.val l.val x y))
    let b := ReachPad h₁ (ket (pair (bits (d*v)) t k.val l.val x y))
    let u := ReachPad (h₀.trans (Nat.le_add_right _ 3)) (ket (pair (bits M) t k.val l.val x y))
    let z := slot (flat (total M d v+2) 1) (fun _ => f)
      (ReachPad (Nat.le_add_right _ 2) (if f then a else b))
    run (physical hm d v) u = z ∧ run (dagger (physical hm d v)) z = u := by sorry

theorem order_old (M d v : ℕ) : tag M + Order.pairSize M d ≤ total M d v := by sorry

theorem order_new (M d v : ℕ) :
    span (tag M) (M*Nat.clog 2 d) (bits (d*v)) ≤ total M d v := by sorry

theorem order_header (hd : 1 ≤ d) (k : Fin (M+1)) (x : Word k.val d) :
    Order.word hd k x = header (bits M) k.val (Order.payload hd k x) := by sorry

theorem physical_order_lengths (hm : 1 ≤ M) (hd : 1 ≤ d) (v : ℕ) (t : Bits (tag M))
    (k l : Fin (M+1)) (x : Word k.val d) (y : Word l.val d) :
    let p := join t (join (Order.word hd k x) (Order.word hd l y))
    let q := pair (bits (d*v)) t k.val l.val (Order.payload hd k x) (Order.payload hd l y)
    let f := overflow (d*v) k l
    let a := ReachPad (order_old M d v) (ket p)
    let b := ReachPad (order_new M d v) (ket q)
    let u := ReachPad ((order_old M d v).trans (Nat.le_add_right _ 3)) (ket p)
    let z := slot (flat (total M d v+2) 1) (fun _ => f)
      (ReachPad (Nat.le_add_right _ 2) (if f then a else b))
    run (physical hm d v) u = z ∧ run (dagger (physical hm d v)) z = u := by sorry

theorem physical_order (hm : 1 ≤ M) (hd : 1 ≤ d) (v : ℕ) (t : Bits (tag M))
    (k : Fin (M+1)) (x y : Word k.val d) :
    let p := join t (Order.pair hd k x y)
    let q := pair (bits (d*v)) t k.val k.val (Order.payload hd k x) (Order.payload hd k y)
    let f := overflow (d*v) k k
    let a := ReachPad (order_old M d v) (ket p)
    let b := ReachPad (order_new M d v) (ket q)
    let u := ReachPad ((order_old M d v).trans (Nat.le_add_right _ 3)) (ket p)
    let z := slot (flat (total M d v+2) 1) (fun _ => f)
      (ReachPad (Nat.le_add_right _ 2) (if f then a else b))
    run (physical hm d v) u = z ∧ run (dagger (physical hm d v)) z = u := by sorry

theorem physical_order_pass (hm : 1 ≤ M) (hd : 1 ≤ d) (v : ℕ) (t : Bits (tag M))
    (k : Fin (M+1)) (x y : Word k.val d) (hk : k.val ≤ d*v) :
    let p := join t (Order.pair hd k x y)
    let q := pair (bits (d*v)) t k.val k.val (Order.payload hd k x) (Order.payload hd k y)
    let u := ReachPad ((order_old M d v).trans (Nat.le_add_right _ 3)) (ket p)
    let z := ReachPad ((order_new M d v).trans (Nat.le_add_right _ 3)) (ket q)
    run (physical hm d v) u = z ∧ run (dagger (physical hm d v)) z = u := by sorry

theorem physical_order_stop (hm : 1 ≤ M) (hd : 1 ≤ d) (v : ℕ) (t : Bits (tag M))
    (k : Fin (M+1)) (x y : Word k.val d) (hk : d*v < k.val) :
    let p := join t (Order.pair hd k x y)
    let u := ReachPad ((order_old M d v).trans (Nat.le_add_right _ 3)) (ket p)
    let z := slot (flat (total M d v+2) 1) (fun _ => true)
      (ReachPad ((order_old M d v).trans (Nat.le_add_right _ 2)) (ket p))
    run (physical hm d v) u = z ∧ run (dagger (physical hm d v)) z = u := by sorry

end FourierSchur.RowRecursionPrint.Heads

end
end

-- Row Recursion Print Heads Tight
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single two-way address map resizes both clock registers and
both word buffers. Padding high addresses with zero works in either
direction, including the one-letter alphabet with no payload wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPrint.Heads.Tight
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open InteractionLayerNext OriginalAlphabet
open Tableaux (Word)
open NandCompiler (ket join)
variable {M K d k n a p s w e u : ℕ}

abbrev capacity (M : ℕ) (h : k ≤ M) : Fin (M+1) := ⟨k,Nat.lt_succ_of_le h⟩

theorem payload_digit (hd : 1 ≤ d) (h : k ≤ M) (x : Word k d)
    (i : Fin M) (b : Fin (Nat.clog 2 d)) :
    Order.payload hd (capacity M h) x (Hot.rows M (Nat.clog 2 d) ⟨i,b⟩) =
    if h' : i.val < k then (x ⟨i,h'⟩).val.testBit b.val else false := by sorry

theorem payload_read {v : ℕ → Bool} (hd : 1 ≤ d) (h : k ≤ M) (h' : k ≤ K)
    (x : Word k d) (hz : FixedPair v n)
    (hx : AtBits v a (Order.payload hd (capacity M h) x)) :
    Reads v (zeroHigh n (M*Nat.clog 2 d) (fun j => a+j))
      (Order.payload hd (capacity K h') x) := by sorry

def taps (n a w s e : ℕ) :=
  joinAt e (zeroHigh n w (fun i => a+i)) (zeroHigh n s (fun i => a+w+i))

theorem taps_before (h : a+w+s ≤ n) (e u : ℕ) :
    Accepts (n+2) (e+u) (taps n a w s e) := by sorry

theorem taps_read {v : ℕ → Bool} (hd : 1 ≤ d) (h : k ≤ M) (h' : k ≤ K)
    (x : Word k d) (hz : FixedPair v n)
    (hx : AtBits v a (Order.word hd (capacity M h) x)) :
    Reads v (taps n a (bits M) (M*Nat.clog 2 d) (bits K))
      (Order.word hd (capacity K h') x) := by sorry

def forward (p s w u e : ℕ) : WireRule (span p s w) (span p u e) 2 where
  rows := firstPair
  taps := joinAt p id (joinAt (e+u)
    (taps (span p s w) p w s e) (taps (span p s w) (p+(w+s)) w s e))
  live := firstPair_safe _
  before := join_safe ((seq_safe p).weaken (by unfold span; omega))
    (join_safe (taps_before (by unfold span; omega) _ _)
      (taps_before (by unfold span; omega) _ _))

theorem forward_run (hd : 1 ≤ d) (h : k ≤ M) (h' : k ≤ K)
    (t : Bits p) (x y : Word k d) :
    (forward p (M*Nat.clog 2 d) (bits M) (K*Nat.clog 2 d) (bits K)).Maps
      (join t (Order.pair hd (capacity M h) x y))
      (join t (Order.pair hd (capacity K h') x y)) := by sorry

section
variable {n a w s e p u : ℕ → ℕ}

theorem taps_fast (hn : Fast n) (ha : Fast a) (hw : Fast w) (hs : Fast s) (he : Fast e) :
    TableBits (fun q => taps (n q) (a q) (w q) (s q) (e q)) := by sorry

theorem forward_print (hp : Fast p) (hs : Fast s) (hw : Fast w) (hu : Fast u) (he : Fast e) :
    WireRule.Printed (fun q => forward (p q) (s q) (w q) (u q) (e q)) := by sorry

end

end FourierSchur.RowRecursionPrint.Heads.Tight

end
end

-- Row Recursion Print Heads Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two clocks, both lower-path registers, both masks and both
upper words have explicit digit-major encodings. The same physical
circuit handles all coherent inputs, including stopped lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPrint.Heads
open Model Control ShuffleLift RowRecursion AppendInsert
open InteractionLayerNext
open NandCompiler (ket join)
open RowCut (Words)
open CutLaw (act)
open CutWidth (cutoff)
open BitCircuit (code width)
open LabelConversion (Packed)
open AppendRoute (Reg Digit)
open scoped Classical
variable {M r d h w v Δ : ℕ} {L C A : ℝ}

abbrev TagHalf (M : ℕ) := Fin (M+1) × Packed M (Digit M) × Packed M (Digit M)
abbrev OrderedTag (M : ℕ) := TagHalf M × TagHalf M

def packHalf (u : Fin (M+1) × Bus M) : TagHalf M := (u.1,⟨u.2.1⟩,⟨u.2.2⟩)
def packTag (u : TagReg M) : OrderedTag M := (packHalf u.1,packHalf u.2)

theorem tag_width (M : ℕ) : tag M = width (OrderedTag M) := by sorry

def orderTag (u : TagReg M) : Bits (tag M) :=
  code (packTag u) ∘ finCongr (tag_width M)

theorem orderTag_inj : Function.Injective (orderTag (M:=M)) := by sorry

def orderRaw (hd : 1 ≤ d) (i : Upper M r d) : Bits (tag M + Order.pairSize M d) :=
  join (orderTag (clocks i)) (Order.pair hd (lengthField i) i.2.2.2.1 i.2.2.2.2)

def orderNarrow (hd : 1 ≤ d) (v : ℕ) (i : Upper M r d) :
    Bits (span (tag M) (M*Nat.clog 2 d) (bits (d*v))) :=
  pair (bits (d*v)) (orderTag (clocks i)) (lengthField i).val (lengthField i).val
    (Order.payload hd (lengthField i) i.2.2.2.1) (Order.payload hd (lengthField i) i.2.2.2.2)

theorem orderRaw_inj (hd : 2 ≤ d) (hc : r+d ≤ 2*M) :
    Function.Injective (orderRaw (M:=M) (r:=r) (d:=d) (by omega)) := by sorry

def orderedInput (hd : 1 ≤ d) (t : ℝ) (ψ : Words (Source M r d h w)) :=
  liftWords (orderRaw hd) (act (upperWords M w r d h t) ψ)

def orderedOutput (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  liftWords (orderNarrow hd v) (act (upperEncoder M r d t) (preGood M w r d h v t ψ))

def branchOutput (hd : 1 ≤ d) (v : ℕ) (i : Upper M r d) : Space (total M d v+3) :=
  let f := overflow (d*v) (lengthField i) (lengthField i)
  let x := ReachPad (order_old M d v) (ket (orderRaw hd i))
  let y := ReachPad (order_new M d v) (ket (orderNarrow hd v i))
  slot (flat (total M d v+2) 1) (fun _ => f)
    (ReachPad (Nat.le_add_right _ 2) (if f then x else y))

theorem physical_order_all (hm : 1 ≤ M) (hd : 1 ≤ d) (v : ℕ) (u : Words (Upper M r d)) :
    let a := ReachPad ((order_old M d v).trans (Nat.le_add_right _ 3)) (liftWords (orderRaw hd) u)
    let b := ∑ i, u i • branchOutput hd v i
    run (physical hm d v) a = b ∧ run (dagger (physical hm d v)) b = a := by sorry

theorem physical_order_good (hm : 1 ≤ M) (hd : 1 ≤ d) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) :
    let good := act (upperEncoder M r d t) (preGood M w r d h v t ψ)
    run (physical hm d v) (ReachPad ((order_old M d v).trans (Nat.le_add_right _ 3))
      (liftWords (orderRaw hd) good)) =
      ReachPad ((order_new M d v).trans (Nat.le_add_right _ 3)) (orderedOutput hd t v ψ) := by sorry

theorem physical_order_error (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    let hd : 1 ≤ 2*Δ := by omega
    let hm : 1 ≤ M := by omega
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let x := ReachPad ((order_old M (2*Δ) v).trans (Nat.le_add_right _ 3)) (orderedInput hd t ψ)
    let y := ReachPad ((order_new M (2*Δ) v).trans (Nat.le_add_right _ 3)) (orderedOutput hd t v ψ)
    let c := physical hm (2*Δ) v
    ‖run c x - y‖ ≤ Real.exp (-A*L) * ‖ψ‖ ∧
      ‖run (dagger c) y - x‖ ≤ Real.exp (-A*L) * ‖ψ‖ := by sorry

end FourierSchur.RowRecursionPrint.Heads

end
end

-- Row Recursion Print Heads Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A guarded change of capacity. On the passing subspace this emits
two contiguous words of the target capacity with all other wires clean.
A stopped input keeps every original bit and sets the final flag. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPrint.Heads.Tight
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open InteractionLayerNext RowRecursion Control ShuffleLift
open NandCompiler (ket join)
open Tableaux (Word)
variable {M K d k s N : ℕ}

abbrev area (M K d : ℕ) := tag M + Order.pairSize K d

def budget (M K d : ℕ) := max (room M d) (area M M d + area M K d + 2 + 1)

theorem space (M K d : ℕ) : area M M d + area M K d + 2 < budget M K d := by sorry

theorem source (M K d : ℕ) : area M M d ≤ budget M K d := by sorry

theorem target (M K d : ℕ) : area M K d ≤ budget M K d := by sorry

theorem pos (hm : 1 ≤ M) (K d : ℕ) : 0 < area M K d := by sorry

def resize (hm : 1 ≤ M) (K d : ℕ) : Circuit (budget M K d) :=
  wireBridge
    (forward (tag M) (M*Nat.clog 2 d) (bits M) (K*Nat.clog 2 d) (bits K))
    (forward (tag M) (K*Nat.clog 2 d) (bits K) (M*Nat.clog 2 d) (bits M))
    (pos hm M d) (pos hm K d) (space M K d)

theorem resize_run (hm : 1 ≤ M) (hd : 1 ≤ d) (h : k ≤ M) (h' : k ≤ K)
    (t : Bits (tag M)) (x y : Word k d) :
    run (resize hm K d) (ReachPad (source M K d)
      (ket (join t (Order.pair hd (capacity M h) x y)))) =
      ReachPad (target M K d) (ket (join t (Order.pair hd (capacity K h') x y))) := by sorry

theorem resize_quiet (hm : 1 ≤ M) (K d : ℕ) : quiet (resize hm K d) := by sorry

def machine (hm : 1 ≤ M) (K d : ℕ) : Circuit (budget M K d+3) :=
  guardedTest K (M:=M) (d:=d) (le_max_left _ _) (resize hm K d)

theorem fee (hm : 1 ≤ M) (K d : ℕ) :
    (machine hm K d).length ≤ price M (letter M d) +
      (2+29*(48+area M M d+2*area M K d)) := by sorry

theorem guard_raw (b : ℕ) (h : room M d ≤ N) {c : Circuit N} (hc : quiet c)
    (t : Bits (tag M)) (k : Fin (M+1)) (x y : Bits s) (hs : s = letter M d)
    (ha : span (tag M) s (bits M) ≤ N) :
    let f := overflow b k k
    let a := ReachPad ha (ket (pair (bits M) t k.val k.val x y))
    run (guardedTest b h c) (ReachPad (ha.trans (Nat.le_add_right _ 3))
        (ket (pair (bits M) t k.val k.val x y))) =
      slot (flat (N+2) 1) (fun _ => f)
        (ReachPad (Nat.le_add_right N 2) (if f then a else run c a)) := by sorry

def start (K : ℕ) (hd : 1 ≤ d) (t : Bits (tag M)) (k : Fin (M+1))
    (x y : Word k.val d) :=
  ReachPad ((source M K d).trans (Nat.le_add_right _ 3)) (ket (join t (Order.pair hd k x y)))

def done (hd : 1 ≤ d) (t : Bits (tag M)) (k : Fin (K+1)) (x y : Word k.val d) :=
  ReachPad ((target M K d).trans (Nat.le_add_right _ 3)) (ket (join t (Order.pair hd k x y)))

def halted (K : ℕ) (hd : 1 ≤ d) (t : Bits (tag M)) (k : Fin (M+1))
    (x y : Word k.val d) :=
  slot (flat (budget M K d+2) 1) (fun _ => true)
    (ReachPad ((source M K d).trans (Nat.le_add_right _ 2)) (ket (join t (Order.pair hd k x y))))

theorem guarded (hm : 1 ≤ M) (K : ℕ) (hd : 1 ≤ d) (t : Bits (tag M))
    (k : Fin (M+1)) (x y : Word k.val d) :
    let f := overflow K k k
    let a := ReachPad (source M K d) (ket (join t (Order.pair hd k x y)))
    run (machine hm K d) (start K hd t k x y) =
      slot (flat (budget M K d+2) 1) (fun _ => f)
        (ReachPad (Nat.le_add_right _ 2) (if f then a else run (resize hm K d) a)) := by sorry

theorem passed (hm : 1 ≤ M) (hd : 1 ≤ d) (t : Bits (tag M)) (k : Fin (M+1))
    (x y : Word k.val d) (hk : k.val ≤ K) :
    let a := start K hd t k x y
    let b := done hd t (capacity K hk) x y
    run (machine hm K d) a = b ∧ run (dagger (machine hm K d)) b = a := by sorry

theorem stopped (hm : 1 ≤ M) (hd : 1 ≤ d) (t : Bits (tag M)) (k : Fin (M+1))
    (x y : Word k.val d) (hk : K < k.val) :
    let a := start K hd t k x y
    let b := halted K hd t k x y
    run (machine hm K d) a = b ∧ run (dagger (machine hm K d)) b = a := by sorry

section
variable {m l u : ℕ → ℕ}
theorem area_fast (hm : Fast m) (hl : Fast l) (hu : Fast u) :
    Fast (fun q => area (m q) (l q) (u q)) := by sorry

theorem budget_fast (hm : Fast m) (hl : Fast l) (hu : Fast u) :
    Fast (fun q => budget (m q) (l q) (u q)) := by sorry

theorem resize_print (hm : Fast m) (hl : Fast l) (hu : Fast u) (hp : ∀ q, 1 ≤ m q) :
    Uniform parameters (fun q => budget (m q) (l q) (u q))
      (fun q => resize (hp q) (l q) (u q)) := by sorry

theorem machine_print (hm : Fast m) (hl : Fast l) (hu : Fast u) (hp : ∀ q, 1 ≤ m q) :
    Uniform parameters (fun q => budget (m q) (l q) (u q)+3)
      (fun q => machine (hp q) (l q) (u q)) := by sorry

theorem machine_inverse (hm : Fast m) (hl : Fast l) (hu : Fast u) (hp : ∀ q, 1 ≤ m q) :
    Uniform parameters (fun q => budget (m q) (l q) (u q)+3)
      (fun q => dagger (machine (hp q) (l q) (u q))) := by sorry

end

end FourierSchur.RowRecursionPrint.Heads.Tight

end
end

-- Row Recursion Print Heads Compact
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One printed circuit handles the complete coherent family. The exact
sum keeps all rejected words. In the projected output those words have
zero amplitude. Both clocks and both buffers have the new capacity. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionPrint.Heads.Tight
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open InteractionLayerNext RowRecursion Control ShuffleLift
open NandCompiler (ket join)
open AppendInsert (Source parameter upperEncoder preGood)
open RowCut (Words)
open CutWidth (cutoff)
open CutLaw (act)
variable {M r d h w v Δ K : ℕ} {L C A : ℝ}

def kept (hd : 1 ≤ d) (i : Upper M r d) (hk : len i ≤ K) : Bits (area M K d) :=
  join (orderTag (clocks i)) (Order.pair hd (capacity K hk) i.2.2.2.1 i.2.2.2.2)

def image (K : ℕ) (hd : 1 ≤ d) (i : Upper M r d) : Space (budget M K d+3) :=
  if hk : len i ≤ K then
    ReachPad ((target M K d).trans (Nat.le_add_right _ 3)) (ket (kept hd i hk))
  else halted K hd (orderTag (clocks i)) (lengthField i) i.2.2.2.1 i.2.2.2.2

theorem machine_all (hm : 1 ≤ M) (K : ℕ) (hd : 1 ≤ d) (u : Words (Upper M r d)) :
    let a := ReachPad ((source M K d).trans (Nat.le_add_right _ 3)) (liftWords (orderRaw hd) u)
    let b := ∑ i, u i • image K hd i
    run (machine hm K d) a = b ∧ run (dagger (machine hm K d)) b = a := by sorry

def compactOutput (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    Space (area M (d*v) d) :=
  ∑ i : Upper M r d, act (upperEncoder M r d t) (preGood M w r d h v t ψ) i •
    (if hk : len i ≤ d*v then ket (kept hd i hk) else 0)

theorem machine_good (hm : 1 ≤ M) (hd : 1 ≤ d) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) :
    let good := act (upperEncoder M r d t) (preGood M w r d h v t ψ)
    run (machine hm (d*v) d) (ReachPad ((source M (d*v) d).trans (Nat.le_add_right _ 3))
      (liftWords (orderRaw hd) good)) =
      ReachPad ((target M (d*v) d).trans (Nat.le_add_right _ 3)) (compactOutput hd t v ψ) := by sorry

theorem machine_error (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    let hd : 1 ≤ 2*Δ := by omega
    let hm : 1 ≤ M := by omega
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let x := ReachPad ((source M (2*Δ*v) (2*Δ)).trans (Nat.le_add_right _ 3)) (orderedInput hd t ψ)
    let y := ReachPad ((target M (2*Δ*v) (2*Δ)).trans (Nat.le_add_right _ 3)) (compactOutput hd t v ψ)
    let c := machine hm (2*Δ*v) (2*Δ)
    ‖run c x - y‖ ≤ Real.exp (-A*L) * ‖ψ‖ ∧
      ‖run (dagger c) y - x‖ ≤ Real.exp (-A*L) * ‖ψ‖ := by sorry

theorem machine_bound (hm : 1 ≤ M) (hd : d ≤ 2*M) (hn : K ≤ M) :
    let T := 8000*(M*(bits M+1))
    budget M K d + 3 ≤ T ∧ (machine hm K d).length ≤ T ∧
      (dagger (machine hm K d)).length ≤ T := by sorry

theorem cutoff_le (hs : r+d ≤ 2*M) (hu : 4*d ≤ r+d) (w : ℕ) :
    d * cutoff M (r+d) w ≤ M := by sorry

theorem selected_bound (hm : 1 ≤ M) (hs : r+d ≤ 2*M) (hu : 4*d ≤ r+d) (w : ℕ) :
    let K := d * cutoff M (r+d) w
    let T := 8000*(M*(bits M+1))
    budget M K d + 3 ≤ T ∧ (machine hm K d).length ≤ T ∧
      (dagger (machine hm K d)).length ≤ T := by sorry

def entry (M r d w : ℕ) : Σ n, Circuit n :=
  ⟨budget (M+1) (d*cutoff (M+1) (r+d) w) d+3,
    machine (Nat.succ_pos M) (d*cutoff (M+1) (r+d) w) d⟩

def selected (q : ℕ) : Σ n, Circuit n :=
  entry q.unpair.1.unpair.1 q.unpair.1.unpair.2 q.unpair.2.unpair.1 q.unpair.2.unpair.2

theorem select_correct (hm : 1 ≤ M) (r d w : ℕ) :
    selected (request (M-1) r d w) =
      ⟨budget M (d*cutoff M (r+d) w) d+3,machine hm (d*cutoff M (r+d) w) d⟩ := by sorry

theorem print_selected :
    Uniform parameters (fun q => (selected q).1) (fun q => (selected q).2) := by sorry

theorem print_selected_inverse :
    Uniform parameters (fun q => (selected q).1) (fun q => dagger (selected q).2) := by sorry

end FourierSchur.RowRecursionPrint.Heads.Tight

end
end

-- Row Recursion Print Heads Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical order at the split exit and the input to the length test
give the same padded state. Parenthesization changes no wire. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionPrint.Heads
open Model RowRecursion InteractionLayerNext RowExtensionPrinter
open SmallUniform (basisPad basisPad_eq basisPad_read at_join read_all)
open LabelConversion (Packed)
open NandCompiler (ket join)
open BitCircuit (code width)
open RowCut (Words)
variable {M d r a n m N : ℕ}

theorem orderPad_cast (h : m = n) (x : Bits n) (p : Bits a) (N : ℕ) :
    basisPad N (join (x ∘ finCongr h) p) = basisPad N (join x p) := by sorry

theorem orderPad_reassociate (x y : Bits n) (b c d e : Bits m) (p : Bits a) (N : ℕ) :
    basisPad N (join (join (join x (join b c)) (join y (join d e))) p) =
      basisPad N (join (join (join (join (join x b) c) y) (join d e)) p) := by sorry

def stageLabel (u : TagReg M) :=
  code (((((u.1.1,Packed.mk u.1.2.1),Packed.mk u.1.2.2),u.2.1),
    (Packed.mk u.2.2.1,Packed.mk u.2.2.2)))

theorem orderPad_label (u : TagReg M) (p : Bits a) (N : ℕ) :
    basisPad N (join (orderTag u) p) = basisPad N (join (stageLabel u) p) := by sorry

theorem orderPad_exit (hd : 2 ≤ d) (i : Upper M r d) (N : ℕ) :
    basisPad N (orderRaw (by omega) i) = basisPad N (code (Ports.back hd i)) := by sorry

theorem orderPad_coherent (hd : 2 ≤ d) (u : Words (Upper M r d))
    (ha : tag M + Order.pairSize M d ≤ N)
    (hb : width (((((Fin (M+1) × Packed M (AppendRoute.Digit M)) ×
      Packed M (AppendRoute.Digit M)) × Fin (M+1)) ×
      (Packed M (AppendRoute.Digit M) × Packed M (AppendRoute.Digit M))) ×
      RowHalvingPrint.Block M d × RowHalvingPrint.Block M d) ≤ N) :
    ReachPad ha (liftWords (orderRaw (by omega)) u) =
      ReachPad hb (liftWords (fun i => code (Ports.back hd i)) u) := by sorry

end FourierSchur.RowRecursionPrint.Heads

end
end

-- Row Recursion Print Heads Columns
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Identify the compact output with the columns consumed by the child. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionPrint.Heads.Tight
open Model AppendInsert
open RectShift (front front_ket)
open RowRecursionBoundary (block_column Live res fit)
open InteractionLayerNext RowRecursion Control ShuffleLift
open NandCompiler (ket join)
open AppendInsert (Source parameter upperEncoder preGood)
open RowCut (Words)
open CutWidth (cutoff)
open CutLaw (act act_apply)
variable {M r d h w v Δ K : ℕ} {L C A t : ℝ}

def tagLive (i : Live M r d v) : Bits (tag M) :=
  orderTag ((lowerClock i.val.1,i.val.2.1,RowRecursionSplit.marks M d i.val.2.2.1.2.1,
    RowRecursionSplit.marks M d i.val.2.2.1.2.2) : TagReg M)

theorem compact_column (hd : 1 ≤ d) (i : Live M r d v) :
    ∑ j : Upper M r d, upperEncoder M r d t j i.val •
      (if hk : len j ≤ d*v then ket (kept hd j hk) else 0) =
      front (tagLive i) (Order.column hd t (fit (res i))) := by sorry

def columns (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  ∑ i : Live M r d v, preGood M w r d h v t ψ i.val •
    front (tagLive i) (Order.column hd t (fit (res i)))

theorem compact_columns (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    compactOutput hd t v ψ = columns hd t v ψ := by sorry

theorem ordered_norm (hd : 2 ≤ d) (hc : r+d ≤ 2*M) (ht : 0 < t)
    (ψ : Words (Source M r d h w)) :
    ‖orderedInput (by omega) t ψ‖ = ‖ψ‖ := by sorry

theorem columns_norm (hd : 2 ≤ d) (hc : r+d ≤ 2*M) (ht : 0 < t)
    (v : ℕ) (ψ : Words (Source M r d h w)) :
    ‖columns (by omega) t v ψ‖ = ‖preGood M w r d h v t ψ‖ ∧
    ‖columns (by omega) t v ψ‖ ≤ ‖ψ‖ := by sorry

theorem columns_error (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    let hd : 1 ≤ 2*Δ := by omega
    let hm : 1 ≤ M := by omega
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let x := ReachPad ((source M (2*Δ*v) (2*Δ)).trans (Nat.le_add_right _ 3)) (orderedInput hd t ψ)
    let y := ReachPad ((target M (2*Δ*v) (2*Δ)).trans (Nat.le_add_right _ 3)) (columns hd t v ψ)
    let c := machine hm (2*Δ*v) (2*Δ)
    ‖run c x - y‖ ≤ Real.exp (-A*L) * ‖ψ‖ ∧
      ‖run (dagger c) y - x‖ ≤ Real.exp (-A*L) * ‖ψ‖ := by sorry

end FourierSchur.RowRecursionPrint.Heads.Tight

end
end

-- Main Physical Finite
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Installations whose literal rate may be arbitrarily large. Combine a
finite collection of admissible sizes for the sole purpose of licensing
bank calls. Preserve the exact local rate for each use. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainPhysical
open Model QueryPhysical
open TransformReduction (Machine ready OnClock)
open InteractionLayerNext (Installed Layer61)
open RowCircuitGenerator (Ticket)
open RowHalvingPrint (decode)
open scoped Classical

def admits (V : Machine) (lib : ℕ → ℕ → ℕ → Library)
    (rate : ℕ → ℕ → ℕ → ℕ) (G : Polynomial ℕ) (δ : ℕ → ℝ) (t K : ℕ) :=
  ∀ N ≥ K, G.eval N ≤ N^t ∧
  ∀ M D : ℕ, 0 < M → 1 ≤ D → (M:ℝ) ≤ Real.exp N → (D:ℝ) ≤ Real.exp N →
    Installed V (lib M D N) N M D (G.eval N) (rate M D N) (δ N)

variable {V T : Machine} {t K N M D L e : ℕ} {lib : ℕ → ℕ → ℕ → Library}
  {rate : ℕ → ℕ → ℕ → ℕ} {G : Polynomial ℕ} {δ : ℕ → ℝ} {z : Ticket}

def dimLimit (N : ℕ) : ℕ := ⌈Real.exp N⌉₊ + 1

def totalRate (rate : ℕ → ℕ → ℕ → ℕ) (N : ℕ) :=
  ∑ i : Fin (dimLimit N), ∑ j : Fin (dimLimit N), rate i.val j.val N

theorem cap_lt {m : ℕ} (hm : (m:ℝ) ≤ Real.exp N) : m < dimLimit N := by sorry

theorem totalRate_bound (hM : (M:ℝ) ≤ Real.exp N) (hD : (D:ℝ) ≤ Real.exp N) :
    rate M D N ≤ totalRate rate N := by sorry

theorem admits.priced (h : admits V lib rate G δ t K) (hn : K ≤ N) :
    Priced (joinBank lib N) (totalRate rate N) := by sorry

theorem admits.ready (h : admits V lib rate G δ t K) (hn : K ≤ N)
    {x : RowHalvingScale.Call} (hx : RowHalvingScale.Valid x.change.cap 1 N x) :
    TransformReduction.ready V (joinBank lib N) t N x := by sorry

def atAddress (lib : ℕ → ℕ → ℕ → Library) (L : ℕ) (z : Ticket) :=
  lib (decode z.1).change.cap (decode z.1).D (L^2)

theorem admits.local_run (h : admits V lib rate G δ t K)
    (hl : Layer61 V T t K e) (hn : K ≤ L^2) (hz : OnClock L z) :
    ∃ l, TransformReduction.actual V T (atAddress lib L z) L e z l := by sorry

end FourierSchur.MainPhysical

end
end

-- Main Physical Local
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Obtain the node's actual tokens and dimension record using the union
of installed libraries. Every Fourier child is supplied at its prescribed
width by the direct gate bound. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical
open Model QueryPhysical RecursionNode
open RowHalvingPrint (Token decode)
open InteractionLayerNext (Layer61)
open TransformReduction (Machine Resources ChildSupply degree)
open TransformReduction.Local (tokens ledger box)
open Recursion (Node radius weight)
open GateBounds (narrow)
variable {V T : Machine} {t K A L m W e : ℕ}
  {table : ℕ → ℕ → ℕ → Library}

def childAccuracy (L A : ℕ) :=
  min (1/10:ℝ) (Real.exp (-((A:ℝ)+7)*L))

def childPrice (J b : ℝ) (L A n w : ℕ) :=
  weight ((5:ℝ)-2) n w * (J * Real.log (2*n/childAccuracy L A)^b)

theorem children_here (h : GateBounds.GateTheorem Main.data 5) :
    ∃ J b : ℝ, 0 < J ∧ 0 < b ∧ ∀ {L m W A : ℕ},
      (∀ i ∈ fourierChildren L m W,
        2 ≤ i.1 ∧ i.1 < m ∧ 1 ≤ i.2 ∧ i.2 = min W i.1) →
      ChildSupply L m W A (childPrice J b L A) (fun _ => childAccuracy L A) := by sorry

def at_node (V T : Machine) (table : ℕ → ℕ → ℕ → Library) (K e : ℕ) : Prop :=
  ∃ (J b : ℝ) (c : ℕ), 0 < J ∧ 0 < b ∧
  ∀ a : ℝ, 0 < a → let A := ⌈a⌉₊
  ∀ {L m W : ℕ}, 1000+64*(A:ℝ) ≤ L → K ≤ L^2 →
    1 ≤ W → W ≤ m → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    let g := childPrice J b L A
    let r := degree c e 0
    let lib := joinBank table (L^2)
    ∃ (ts : Token → List ℕ) (D : Node m W ((L:ℝ)^r)),
      Resources V T lib L m W A e ts c r ∧
      List.ofFn D.d = copies 22 (capacities L m W) ∧
      List.ofFn D.a = copies 22 ((tokens L m W A).flatMap (ledger ts)) ∧
      ChildSupply L m W A g (fun _ => childAccuracy L A) ∧
      (narrow Main.data m W).both
        (m*(L:ℝ)^c + 22*((tokens L m W A).map (fun x => ((box T L x).length:ℝ))).sum +
          22*invoice g (fourierChildren L m W)) (Real.exp (-a*L))

theorem node_here (hp : access V table t K) (hl : Layer61 V T t K e)
    (hg : GateBounds.GateTheorem Main.data 5) : at_node V T table K e := by sorry

end FourierSchur.MainPhysical

end
end

-- Main Physical Whole
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One physical library for all tickets of the two traversal modes. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.MainPhysical
open QueryPhysical
open TransformReduction (Machine ready tape_clock)
open RecursionNode (Tree internal_precision priced_at_precision)
open RecursionNodePrint (usable usable_iff)
open RowHalvingPrint (decode)
open InteractionLayerNext (Layer61)
open RowEncoding (Complete)
variable {V T : Machine} {t K e k n W : ℕ} {ε : ℝ}
  {table : ℕ → ℕ → ℕ → Library}

theorem access_tape (h : access V table t K)
    (hk : 2 ≤ k) (hN : K ≤ (2000*k)^2) (hw : 1 ≤ W) (hw' : W ≤ n)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hx : Real.log (2*n/ε) ≤ k) :
    let L := 2000*k
    ∀ z ∈ RowCircuitGenerator.tape L (2*k+1) n W 1,
      ready V (joinBank table (L^2)) t (L^2) (decode z.1) := by sorry

def whole (V T : Machine) (table : ℕ → ℕ → ℕ → Library) (K e : ℕ) : Prop :=
  ∀ stop : Bool, ∃ c : ℕ, ∀ {k n W : ℕ} {ε : ℝ},
    2 ≤ k → K ≤ (2000*k)^2 → 1 ≤ W → W ≤ n → 0 < ε → ε ≤ 1/10 →
    Real.log (2*n/ε) ≤ k →
    let L := 2000*k
    Complete stop V T (joinBank table (L^2)) L (2*k+1) n W 1 e c ε

theorem both_modes (h : access V table t K) (ht : Layer61 V T t K e) :
    whole V T table K e := by sorry

end FourierSchur.MainPhysical

end
end
