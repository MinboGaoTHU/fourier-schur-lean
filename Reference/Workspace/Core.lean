import Reference.ExteriorPowers.WireOperations
import Reference.Uniformity.Program
import Reference.RowOperations.RowHalvingPaidAssembly
import Reference.Workspace.Ledger
import Reference.RepresentationTheory.SchurEncoding
import Reference.Interactions.LedgerChosen
import Reference.RowOperations.RowCircuitGeneratorInput
import Reference.Foundations.MatrixMultiplication
import Reference.CollectiveSwaps.Paths
import Reference.Interactions.SharePulse
import Reference.Uniformity.CosetMiddleCircuit
import Reference.Uniformity.PositiveVariableMiddleDecode
import Reference.MatrixMultiplication.EndAggregate

-- Main Xor Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform XOR routines with independent input and output offsets. The scratch
register is clean on entry and exit. An extra borrowed wire belongs to the
ambient window convention. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.MainXor
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryBinary A2TM
open NandCompiler (join ket)

variable {n m r a b c N u v : ℕ} {f g h : ℕ → ℕ}

structure Map (n m : ℕ) where
  scratch : ℕ
  pos : 0 < m
  gates : ∀ {N a b c : ℕ}, Windows N a n b m c scratch → Circuit N

def Computes (F : Map n m) (x : Bits n) (y : Bits m) : Prop :=
  ∀ {N a b c : ℕ} (w : Windows N a n b m c F.scratch),
    Transfer (F.gates w) a b c F.scratch x y

def Bound (F : Map n m) (t : ℕ) : Prop :=
  ∀ {N a b c : ℕ} (w : Windows N a n b m c F.scratch), (F.gates w).length ≤ t

structure Printed (F : ∀ i, Map (f i) (g i)) : Prop where
  input : Fast f
  output : Fast g
  scratch : Fast (fun i => (F i).scratch)
  emit : ∀ {W A B C : ℕ → ℕ}, Fast W → Fast A → Fast B → Fast C →
    ∀ w : ∀ i, Windows (W i) (A i) (f i) (B i) (g i) (C i) (F i).scratch,
      Uniform parameters W (fun i => (F i).gates (w i))

theorem Bound.mono {F : Map n m} (hF : Bound F u) (h : u ≤ v) : Bound F v := by sorry

def Map.reverse (F : Map n m) : Map n m where
  scratch := F.scratch
  pos := F.pos
  gates w := dagger (F.gates w)

theorem Bound.reverse {F : Map n m} (hF : Bound F u) : Bound F.reverse u := by sorry

theorem Printed.reverse {F : ∀ i, Map (f i) (g i)} (hF : Printed F) :
    Printed (fun i => (F i).reverse) := by sorry

theorem Computes.reverse {F : Map n m} {x : Bits n} {y : Bits m}
    (hF : Computes F x y) : Computes F.reverse x y := by sorry

end FourierSchur.MainXor

end
end

-- Main Xor Bridge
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

/-! A pair of clean XOR routines for mutually inverse maps gives a single
reversible code change using a shared work register. -/
variable {F : Map n m} {G : Map m n} {x : Bits n} {y : Bits m}

def room (F : Map n m) (G : Map m n) := n+m+max F.scratch G.scratch+3

theorem both_fit (F : Map n m) (G : Map m n) : n+m ≤ room F G := by sorry

theorem leftWin (F : Map n m) (G : Map m n) :
    Windows (room F G) 0 n n m (n+m) F.scratch := by sorry

theorem rightWin (F : Map n m) (G : Map m n) :
    Windows (room F G) 0 m m n (m+n) G.scratch := by sorry

def bridge (F : Map n m) (G : Map m n) : Circuit (room F G) :=
  frontBridge (both_fit F G) (F.gates (leftWin F G)) (G.gates (rightWin F G))

theorem bridge_cost (hf : Bound F u) (hg : Bound G v) : (bridge F G).length ≤ u+v+m := by sorry

theorem bridge_run (hf : Computes F x y) (hg : Computes G y x) :
    run (bridge F G) (ReachPad ((Nat.le_add_right ..).trans (both_fit F G)) (ket x)) =
      ReachPad ((Nat.le_add_left ..).trans (both_fit F G)) (ket y) := by sorry

theorem bridge_reverse (hf : Computes F x y) (hg : Computes G y x) :
    run (dagger (bridge F G)) (ReachPad ((Nat.le_add_left ..).trans (both_fit F G)) (ket y)) =
      ReachPad ((Nat.le_add_right ..).trans (both_fit F G)) (ket x) := by sorry

variable {U : ∀ i, Map (f i) (g i)} {V : ∀ i, Map (g i) (f i)}

theorem room_fast (hf : Printed U) (hg : Printed V) :
    Fast (fun i => room (U i) (V i)) := by sorry

theorem bridge_print (hf : Printed U) (hg : Printed V) :
    Uniform parameters (fun i => room (U i) (V i)) (fun i => bridge (U i) (V i)) := by sorry

end FourierSchur.MainXor

end
end

-- Main Xor Chain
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

/-! Iterate a map by writing a fresh history register at each step. No
arithmetic work bit is retained between two consecutive steps. Only the
state vector is retained until the corresponding inverse call. -/
variable {d s i j : ℕ} {T : ℕ → Map r r} {Z : Map r m}

def history (c r i : ℕ) := c+i*r
def source (a c r i : ℕ) := if i=0 then a else history c r (i-1)

theorem history_succ (c r i : ℕ) : history c r (i+1) = history c r i + r := by sorry

theorem source_succ (a c r i : ℕ) : source a c r (i+1) = history c r i := by sorry

theorem source_before (ha : a+r ≤ c) (i : ℕ) :
    source a c r i + r ≤ history c r i := by sorry

theorem history_room (w : Windows N a r b m c ((d+1)*r+s)) (hi : i ≤ d) :
    history c r (i+1)+s < N := by sorry

theorem chainWindow (T : ℕ → Map r r) (h : ∀ i, (T i).scratch ≤ s)
    (w : Windows N a r b m c ((d+1)*r+s)) (i : ℕ) :
    Windows N (source a c r (min i d)) r (history c r (min i d)) r
      (history c r (min i d)+r) (T i).scratch := by sorry

theorem drainWindow (Z : Map r m) (h : Z.scratch ≤ s)
    (w : Windows N a r b m c ((d+1)*r+s)) :
    Windows N (source a c r d) r b m (history c r d) Z.scratch := by sorry

def stepGate (T : ℕ → Map r r) (h : ∀ i, (T i).scratch ≤ s)
    (w : Windows N a r b m c ((d+1)*r+s)) (i : ℕ) :=
  (T i).gates (chainWindow T h w i)

def walk (T : ℕ → Map r r) (Z : Map r m)
    (h : ∀ i, (T i).scratch ≤ s) (hz : Z.scratch ≤ s)
    (w : Windows N a r b m c ((d+1)*r+s)) (t : List ℕ) :=
  let pre := t.flatMap (stepGate T h w)
  pre ++ Z.gates (drainWindow Z hz w) ++ dagger pre

def Map.chain (T : ℕ → Map r r) (Z : Map r m) (d s : ℕ)
    (h : ∀ i, (T i).scratch ≤ s) (hz : Z.scratch ≤ s) : Map r m where
  scratch := (d+1)*r+s
  pos := Z.pos
  gates w := walk T Z h hz w (List.range d)

theorem walk_cons (T : ℕ → Map r r) (Z : Map r m)
    (h : ∀ i, (T i).scratch ≤ s) (hz : Z.scratch ≤ s)
    (w : Windows N a r b m c ((d+1)*r+s)) (i : ℕ) (t : List ℕ) :
    walk T Z h hz w (i::t) =
      stepGate T h w i ++ walk T Z h hz w t ++ dagger (stepGate T h w i) := by sorry

theorem Bound.chain (hu : ∀ i < d, Bound (T i) u) (hv : Bound Z v)
    (h : ∀ i, (T i).scratch ≤ s) (hz : Z.scratch ≤ s) :
    Bound (Map.chain T Z d s h hz) (2*(d*u)+v) := by sorry

theorem walk_run {x : ℕ → Bits r} {y : Bits m}
    (ht : ∀ i < d, Computes (T i) (x i) (x (i+1))) (he : Computes Z (x d) y)
    (h : ∀ i, (T i).scratch ≤ s) (hz : Z.scratch ≤ s)
    (w : Windows N a r b m c ((d+1)*r+s)) (i j : ℕ) (e : i+j=d) :
    Transfer (walk T Z h hz w (List.range' i j))
      (source a c r i) b (history c r i) ((j+1)*r+s) (x i) y := by sorry

theorem Computes.chain {x : ℕ → Bits r} {y : Bits m}
    (ht : ∀ i < d, Computes (T i) (x i) (x (i+1))) (he : Computes Z (x d) y)
    (h : ∀ i, (T i).scratch ≤ s) (hz : Z.scratch ≤ s) :
    Computes (Map.chain T Z d s h hz) (x 0) y := by sorry

theorem source_fast (ha : Fast f) (hc : Fast g) (hr : Fast h) (hi : Fast l) :
    Fast (fun q => source (f q) (g q) (h q) (l q)) := by sorry

theorem Printed.chain {T : ∀ q, ℕ → Map (f q) (f q)} {Z : ∀ q, Map (f q) (g q)}
    {d s : ℕ → ℕ} (ht : ∀ {p j : ℕ → ℕ}, Fast p → Fast j → Printed (fun q => T (p q) (j q)))
    (he : Printed Z) (hd : Small d) (hs : Fast s)
    (h : ∀ q i, (T q i).scratch ≤ s q) (hz : ∀ q, (Z q).scratch ≤ s q) :
    Printed (fun q => Map.chain (T q) (Z q) (d q) (s q) (h q) (hz q)) := by sorry

end FourierSchur.MainXor

end
end

-- Main Xor Comp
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

/-! Serial composition keeps the intermediate value in a disjoint register
and reuses every work bit across both transfers and the last XOR erasure. -/

variable {F : Map n r} {G : Map r m} {x : Bits n} {y : Bits m} {z : Bits r}

theorem before (F : Map n r) (G : Map r m)
    (w : Windows N a n b m c (r+max F.scratch G.scratch)) :
    Windows N a n c r (c+r) F.scratch := by sorry

theorem after (F : Map n r) (G : Map r m)
    (w : Windows N a n b m c (r+max F.scratch G.scratch)) :
    Windows N c r b m (c+r) G.scratch := by sorry

def Map.comp (G : Map r m) (F : Map n r) : Map n m where
  scratch := r + max F.scratch G.scratch
  pos := G.pos
  gates w := F.gates (before F G w) ++ G.gates (after F G w) ++ F.gates (before F G w)

theorem Computes.comp (hG : Computes G z y) (hF : Computes F x z) :
    Computes (G.comp F) x y := by sorry

theorem Bound.comp (hG : Bound G v) (hF : Bound F u) :
    Bound (G.comp F) (2*u+v) := by sorry

theorem Printed.comp {F : ∀ i, Map (f i) (h i)} {G : ∀ i, Map (h i) (g i)}
    (hG : Printed G) (hF : Printed F) :
    Printed (fun i => (G i).comp (F i)) := by sorry

end FourierSchur.MainXor

end
end

-- Main Xor Pair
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

/-! Parallel output ports use the same scratch interval. -/
variable {F : Map n r} {G : Map n m} {x : Bits n} {y : Bits m} {z : Bits r}

theorem pair₁ (F : Map n r) (G : Map n m)
    (w : Windows N a n b (r+m) c (max F.scratch G.scratch)) :
    Windows N a n b r c F.scratch := by sorry

theorem pair₂ (F : Map n r) (G : Map n m)
    (w : Windows N a n b (r+m) c (max F.scratch G.scratch)) :
    Windows N a n (b+r) m c G.scratch := by sorry

def Map.pair (F : Map n r) (G : Map n m) : Map n (r+m) where
  scratch := max F.scratch G.scratch
  pos := Nat.add_pos_left F.pos _
  gates w := F.gates (pair₁ F G w) ++ G.gates (pair₂ F G w)

theorem xor_join {s t p : ℕ → Bool}
    (hz : BitXor b z s t) (hy : BitXor (b+r) y t p) : BitXor b (join z y) s p := by sorry

theorem Computes.pair (hF : Computes F x z) (hG : Computes G x y) :
    Computes (F.pair G) x (join z y) := by sorry

theorem Bound.pair (hF : Bound F u) (hG : Bound G v) : Bound (F.pair G) (u+v) := by sorry

theorem Printed.pair {F : ∀ i, Map (f i) (h i)} {G : ∀ i, Map (f i) (g i)}
    (hF : Printed F) (hG : Printed G) : Printed (fun i => (F i).pair (G i)) := by sorry

end FourierSchur.MainXor

end
end

-- Main Xor Repeat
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

/-! Fixed-size families with common input and a packed vector output. -/
variable {R : ℕ} {F : Fin R → Map n m}

theorem repeatWindow (hR : 0<R) (F : Fin R → Map n m)
    (w : Windows N a n b (R*m) c (Finset.univ.sup (fun i => (F i).scratch))) (i : Fin R) :
    Windows N a n (b+i.val*m) m c (F i).scratch := by sorry

def Map.repeatPair (hR : 0<R) (F : Fin R → Map n m) : Map n (R*m) where
  scratch := Finset.univ.sup (fun i => (F i).scratch)
  pos := Nat.mul_pos hR (F ⟨0,hR⟩).pos
  gates w := (List.finRange R).flatMap (fun i => (F i).gates (repeatWindow hR F w i))

theorem repeat_scratch (hR : 0<R) (hw : ∀ i, (F i).scratch = u) :
    (Map.repeatPair hR F).scratch = u := by sorry

theorem repeat_side {i j : Fin R} (hi : i ≠ j) (k : Fin m) :
    b+j.val*m+k.val < b+i.val*m ∨ b+i.val*m+m ≤ b+j.val*m+k.val := by sorry

theorem repeat_run {x : Bits n} {y : Fin R → Bits m} (hR : 0<R)
    (w : Windows N a n b (R*m) c (Finset.univ.sup (fun i => (F i).scratch)))
    (hf : ∀ i, Computes (F i) x (y i)) (t : List (Fin R)) (ht : t.Nodup)
    (s : Bits N) (hx : AtBits (observe s) a x)
    (hz : Blank (observe s) c (Finset.univ.sup (fun i => (F i).scratch))) :
    ∃ q, run (t.flatMap (fun i => (F i).gates (repeatWindow hR F w i))) (ket s) = ket q ∧
      Keeps b (R*m) (observe s) (observe q) ∧
      ∀ j : Fin R, ∀ k : Fin m, observe q (b+j.val*m+k.val) =
        (observe s (b+j.val*m+k.val) ^^ if j ∈ t then y j k else false) := by sorry

theorem Computes.repeatPair {x : Bits n} {y : Fin R → Bits m} (hR : 0<R)
    (hf : ∀ i, Computes (F i) x (y i)) :
    Computes (Map.repeatPair hR F) x (SchurCode.pack y) := by sorry

theorem Bound.repeatPair (hR : 0<R) (hf : ∀ i, Bound (F i) u) :
    Bound (Map.repeatPair hR F) (R*u) := by sorry

theorem sup_fast {f : Fin R → ℕ → ℕ} (hf : ∀ i, Fast (f i)) :
    Fast (fun q => Finset.univ.sup (fun i => f i q)) := by sorry

theorem print_empty (hf : Fast f) :
    Uniform parameters f (fun _ => []) := by sorry

theorem print_list {U : ∀ q, Fin R → Circuit (f q)} (hf : Fast f)
    (hu : ∀ i, Uniform parameters f (fun q => U q i)) (t : List (Fin R)) :
    Uniform parameters f (fun q => t.flatMap (U q)) := by sorry

theorem Printed.repeatPair {F : ∀ q, Fin R → Map (f q) (g q)} (hR : 0<R)
    (hf : ∀ i, Printed (fun q => F q i)) :
    Printed (fun q => Map.repeatPair hR (F q)) := by sorry

end FourierSchur.MainXor

end
end

-- Main Xor Stack Guard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An output-sensitive generator on a binary decidable subdomain. Off the
domain it prints an empty list of the requested width. The internal printer
is reindexed to a fixed accepted request whenever the result is empty. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainXor.Stack
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryBinary A2TM
open scoped Classical
variable {R w k n a b c N : ℕ} {K W A B C : ℕ → ℕ}

open EffectiveLibraryTime Computability
open EffectiveLibraryScan (read poly_read)
open TMPlaceCore (fast_unsigned)
open Polynomial (X eval_X eval_add eval_C)

theorem mask {test : ℕ → Bool} {D : ∀ x, Circuit (W x)}
    (ht : Fast test) (hw : Fast W) (he : ∀ i, test i ≠ true → D i = [])
    (hd : ∀ u : ℕ → ℕ, Fast u → (∀ i, test (u i) = true) →
      Uniform parameters (fun i => W (u i)) (fun i => D (u i))) :
    Uniform parameters W D := by sorry

theorem guard {test : ℕ → Bool} {D : ∀ x, Circuit (W x)}
    (ht : Fast test) (hw : Fast W) (hd : Uniform parameters W D) :
    Uniform parameters W (fun i => if test i then D i else []) := by sorry

def admissible (N a n b m c s : ℕ) : Bool :=
  decide (0<m) && (!(decide (b<a+n)) || !(decide (a<b+m))) &&
    !(decide (c<a+n)) && !(decide (c<b+m)) && decide (c+s<N) && !(decide (N<3))

theorem admissible_iff (N a n b m c s : ℕ) :
    admissible N a n b m c s = true ↔ Windows N a n b m c s := by sorry

theorem admissible_fast {I O S : ℕ → ℕ} (hw : Fast W) (ha : Fast A) (hi : Fast I)
    (hb : Fast B) (ho : Fast O) (hc : Fast C) (hs : Fast S) :
    Fast (fun q => admissible (W q) (A q) (I q) (B q) (O q) (C q) (S q)) := by sorry

def issue {m : ℕ} (F : Map n m) (N a b c : ℕ) : Circuit N :=
  if h : admissible N a n b m c F.scratch then F.gates ((admissible_iff ..).mp h) else []

theorem issue_gates {m : ℕ} (F : Map n m) (hw : Windows N a n b m c F.scratch) :
    issue F N a b c = F.gates hw := by sorry

theorem issue_print {I O : ℕ → ℕ} {F : ∀ i, Map (I i) (O i)}
    (hf : ∀ u : ℕ → ℕ, Fast u → Printed (fun i => F (u i)))
    (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C) :
    Uniform parameters W (fun i => issue (F i) (W i) (A i) (B i) (C i)) := by sorry

end FourierSchur.MainXor.Stack

end
end

-- Main Install Target
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Convert the real gate bound and the integer auxiliary width of the
same Fourier circuit to a single polynomial in the binary input length. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.MainInstall.Recursive
open Recursion (weight weight_lower)
open SmallUniform (targetCost)
variable {p J c : ℝ} {i q t a : ℕ}

def printFee (J c : ℝ) : Polynomial ℕ :=
  Polynomial.C ⌈J⌉₊ * Polynomial.X ^ ⌈c⌉₊

theorem log_request (hi : 2 ≤ i) (hq : 10 ≤ q) :
    0 ≤ Real.log (2*(i:ℝ)*q) ∧
    Real.log (2*(i:ℝ)*q) ≤ (Nat.clog 2 (2*i*q):ℝ) ∧
    (1:ℝ) ≤ (Nat.clog 2 (2*i*q):ℝ) := by sorry

theorem printFee_bound (hJ : 0 < J) (hc : 0 < c) (hi : 2 ≤ i) (hq : 10 ≤ q) :
    J * Real.log (2*(i:ℝ)*q)^c ≤ (((printFee J c).eval (Nat.clog 2 (2*i*q)):ℕ):ℝ) := by sorry

theorem include_width (P : Polynomial ℕ) (hp : 0 < p)
    (hJ : 0 < J) (hc : 0 < c) (hi : 2 ≤ i) (hq : 10 ≤ q)
    (ht : t ≤ i*P.eval (Nat.clog 2 (2*i*q)))
    (ha : (a:ℝ) ≤ targetCost (weight p) J c (i,i,q)) :
    ((t+a:ℕ):ℝ) ≤ weight p i i * (((P+printFee J c).eval (Nat.clog 2 (2*i*q)):ℕ):ℝ) := by sorry

end FourierSchur.MainInstall.Recursive

end
end

-- Main Tensor Live Support
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Billed ordinary gates use at most two live addresses each. A routed
call uses at most the width of its seed, independently of its length. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.MainTensor.Live
open MainSwap.Direct Model QueryPhysical TransformReduction RowEncoding
variable {n k g : ℕ} {T : Machine} {U : Circuit n} {l : List ℕ}

def Active (U : Circuit n) (b : ℕ) :=
  ∃ xs : List ℕ, xs.length ≤ b ∧
    ∀ G ∈ U, ∀ i : Fin G.active, (G.wires (.inl i)).val ∈ xs

theorem plain_active (U : Circuit n) : Active U (2*U.length) := by sorry

theorem routed_active (r : Route k n) (C : Circuit k) : Active (r.apply C) k := by sorry

def liveCost (T : Machine) (b : ℕ) := (T b.unpair.1).1

theorem billed_active (h : Billed (Extended (Lock T)) U g l) :
    Active U (2*g + (l.map (liveCost T)).sum) := by sorry

end FourierSchur.MainTensor.Live

end
end

-- Main Tensor Live Rates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sum of active addresses in the real layer transcript. The width is
bounded using the multiplicities in the public query table, independently
of the number of internal gates in a printed layer. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
noncomputable section
namespace FourierSchur.MainTensor.Live
open Model QueryPhysical
open FourierSchur.Uniform (Instance params)
open TransformReduction (Machine actual)
open RowCircuitGenerator (Ticket clock entries valid restore)
open RowEncoding (Lock names label markers tag_read count)
open ElementarySize (IsPolynomial const index)
open EffectiveLibraryBits A2TM
variable {n K e k c : ℕ} {x : Instance} {V T : Machine} {lib : Library}
  {ts : Ticket → List ℕ} {U : Circuit n}

def Load (T : Machine) (K e : ℕ) : Prop :=
  ∀ x : Instance, RowCircuitGenerator.valid x →
    let L := clock K x
    ((names K x true).map (liveCost T)).sum ≤ 2*L^6*x.1*((L^2)^e)

theorem volume (K : ℕ) (hx : RowCircuitGenerator.valid x) :
    RecursionNode.volume ((entries K x).vals.map (restore (clock K x))) ≤ 2*(clock K x)^6*x.1 := by sorry

theorem load_bound (hx : RowCircuitGenerator.valid x) (h : (names K x true).Perm (markers K x))
    (ht : ∀ z ∈ (entries K x).vals, actual V T lib (clock K x) e z (ts z)) :
    ((names K x true).map (liveCost T)).sum ≤ 2*(clock K x)^6*x.1*(((clock K x)^2)^e) := by sorry

def capacity (c e L : ℕ) :=
  5 + 2*(L^(c+6)*(1+(L^2)^e)) + 2*L^6*(L^2)^e

def coefficient (K c e i : ℕ) := capacity c e (2000*(i+2+K))

theorem coefficient_poly (K c e : ℕ) : IsPolynomial (coefficient K c e) := by sorry

theorem width_charge (h : Load T K e) (hx : RowCircuitGenerator.valid x)
    (hb : Billed (Extended (Lock T)) U k (names K x true))
    (hk : (k:ℝ) ≤ 2*(x.1:ℝ) + RowEncoding.count (clock K x) x.1 e c) :
    ∃ b : ℕ, Active U b ∧ b+1 ≤ x.1 * coefficient K c e (Nat.clog 2 (2*x.1*x.2.2)) := by sorry

end FourierSchur.MainTensor.Live

end
end

-- Main Space Family
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reusable-space matrix multiplication -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.MainSpace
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

open MainShear (span table)

structure Family (τ : ℝ) where
  low {n w : ℕ} (hn : 0<n) (hw : 0<w) : MainXor.Map (span n w+span n w) (span n w)
  run {n w : ℕ} (hn : 0<n) (hw : 0<w) (x : Inputs n w) :
    MainXor.Computes (low hn hw) (join (table x.1) (table x.2)) (table (ShearGatesWords.lowProduct x))
  print {f g : ℕ → ℕ} (hf : Fast f) (hg : Small g) (hn : ∀ q, 0<f q) (hw : ∀ q, 0<g q) :
    MainXor.Printed (fun q => low (hn q) (hw q))
  K : ℝ
  pos : 0<K
  bound {n w : ℕ} (hn : 0<n) (hw : 0<w) :
    ∃ t : ℕ, MainXor.Bound (low hn hw) t ∧
      (t:ℝ) ≤ K*(n:ℝ)^τ*((w:ℝ)+↑(Nat.clog 2 n)+1)^6

  W : ℕ
  room {n w : ℕ} (hn : 0<n) (hw : 0<w) :
    (low hn hw).scratch ≤ W*n^2*(w+Nat.clog 2 n+1)^6

end FourierSchur.MainSpace

end
end

-- Main Xor Lift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.MainXor
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryBinary A2TM
open NandCompiler (join ket)

variable {n m r a b c N u v : ℕ} {f g h : ℕ → ℕ}

def Map.lift (F : BinaryMap n m) : Map n m where
  scratch := F.count
  pos := F.pos
  gates w := windowEmit w F.safe F.ready

theorem Computes.lift {F : BinaryMap n m} {x : Bits n} {y : Bits m}
    (hF : ComputesBits F x y) : Computes (Map.lift F) x y := by sorry

theorem Bound.lift (F : BinaryMap n m) : Bound (Map.lift F) (12*F.count+m) := by sorry

theorem Printed.lift {F : ∀ i, BinaryMap (f i) (g i)} (hF : WordPrinted F) :
    Printed (fun i => Map.lift (F i)) := by sorry

def Map.read (hm : 0<m) (X : ℕ → ℕ) (hx : Accepts n m X) : Map n m :=
  Map.lift (BinaryMap.wiring hm X hx)

theorem Computes.read {x : Bits n} {y : Bits m} {X : ℕ → ℕ}
    (hm : 0<m) (hx : Accepts n m X)
    (he : ∀ i : Fin m, x ⟨X i.val,hx _ i.isLt⟩ = y i) :
    Computes (Map.read hm X hx) x y := by sorry

theorem Bound.read (hm : 0<m) (X : ℕ → ℕ) (hx : Accepts n m X) :
    Bound (Map.read hm X hx) m := by sorry

theorem Printed.read {X : ℕ → ℕ → ℕ} (hf : Fast f) (hg : Fast g)
    (hm : ∀ i, 0<g i) (hx : ∀ i, Accepts (f i) (g i) (X i))
    (hs : TableBits (fun q : ℕ => X q.unpair.1)) :
    Printed (fun i => Map.read (hm i) (X i) (hx i)) := by sorry

end FourierSchur.MainXor

end
end

-- Main Space Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Rectangular linear layers for recursive products -/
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

variable [Fintype I]

def feed (hm : 0<m) (hM : 0<M) (hw : 0<w) (D : ℕ → Row I) : BinaryMap (m*w) (M*w) :=
  BinaryMap.tab (fun i => lin hm hw (D i).coeff (D i).source) (linearFee (Fintype.card I) w)
    (fun _ => lin_bound ..) hM

def applyFeed (hm : 0<m) (M : ℕ) (D : ℕ → Row I) (X : Bank m w) : Bank M w :=
  fun i => ModularProduct.linear (D i.val).coeff (fun j => X (clip hm ((D i.val).source j)))

theorem feed_run (hm : 0<m) (hM : 0<M) (hw : 0<w) (D : ℕ → Row I) (X : Bank m w) :
    ComputesBits (feed hm hM hw D) (frame X) (frame (applyFeed hm M D X)) := by sorry

theorem feed_print (hf : Fast f) (hl : Fast l) (hg : Small g)
    (hm : ∀ q, 0<f q) (hM : ∀ q, 0<l q) (hw : ∀ q, 0<g q) {D : ℕ → ℕ → Row I}
    (hd : RowsFast (fun q : ℕ => D q.unpair.1 q.unpair.2)) :
    BinaryPrinted (fun q => feed (hm q) (hM q) (hw q) (D q)) := by sorry

def group (hR : 0<R) (hm : 0<m) (hw : 0<w) :
    BinaryMap (R*m*w) (R*(m*w)) :=
  BinaryMap.wiring (Nat.mul_pos hR (Nat.mul_pos hm hw)) id
    (fun i hi => by simpa only [id_eq,Nat.mul_assoc] using hi)

def ungroup (hR : 0<R) (hm : 0<m) (hw : 0<w) :
    BinaryMap (R*(m*w)) (R*m*w) :=
  BinaryMap.wiring (Nat.mul_pos (Nat.mul_pos hR hm) hw) id
    (fun i hi => by simpa only [id_eq,Nat.mul_assoc] using hi)

def groupBank (X : Bank (R*m) w) (r : Fin R) : Bank m w :=
  fun i => X (finProdFinEquiv (r,i))

def ungroupBank (X : Fin R → Bank m w) : Bank (R*m) w :=
  fun i => X (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

@[simp] theorem group_ungroup (X : Fin R → Bank m w) (r : Fin R) :
    groupBank (ungroupBank X) r = X r := by sorry

theorem group_run (hR : 0<R) (hm : 0<m) (hw : 0<w) (X : Bank (R*m) w) :
    ComputesBits (group hR hm hw) (frame X) (pack (fun r => frame (groupBank X r))) := by sorry

theorem ungroup_run (hR : 0<R) (hm : 0<m) (hw : 0<w) (X : Fin R → Bank m w) :
    ComputesBits (ungroup hR hm hw) (pack (fun r => frame (X r))) (frame (ungroupBank X)) := by sorry

theorem group_print (hR : 0<R) (hm : ∀ q, 0<f q) (hw : ∀ q, 0<g q) :
    BinaryPrinted (fun q => group hR (hm q) (hw q)) := by sorry

theorem ungroup_print (hR : 0<R) (hm : ∀ q, 0<f q) (hw : ∀ q, 0<g q) :
    BinaryPrinted (fun q => ungroup hR (hm q) (hw q)) := by sorry

end FourierSchur.MainSpace

end
end
