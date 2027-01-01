import Reference.Interactions.NextTracePlan
import Reference.AlphabetCircuits.GridRequestTM
import Reference.Interactions.LedgerNarrow
import Reference.Interactions.NextBandFinish
import Reference.Recursion.RecursionNodeBatch
import Reference.PulseGeneration.Flag
import Reference.AlphabetCircuits.Generators
import Reference.RowOperations.RowHalvingPaidAssembly

-- Small Uniform Chronology Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A single padded binary-addressed rule family at every size, including zero -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits Raw mode)
variable {l e d : ℕ → ℕ}

theorem testRows_fast (hl : Fast l) (he : Fast e) (hd : Fast d) :
    TableRows (fun q => testRows (l q) (e q) (d q)) := by sorry

theorem testCost_fast : Fast testCost := by sorry

theorem testOut_fast (hl : Fast l) : TableBits (fun q => testOut (l q)) := by sorry

def paddedRules : Scripts := fun k i j b =>
  if k = 0 then fixedStep false else
  if b < testCost k then testRows k i j b else fixedStep false
def paddedOut : Outputs := fun k _ _ b => if k = 0 then 0 else testOut k b

theorem padded_safe : ScriptSafe paddedRules paddedOut := by sorry

theorem padded_action : ScriptAnswer paddedRules paddedOut := by sorry

theorem padded_fast : BinaryRows paddedRules := by sorry

theorem paddedOut_fast : BinaryRows paddedOut := by sorry

def rawPrograms := compileAll padded_safe
theorem raw_valid : ProgramsValid rawPrograms := by sorry

theorem raw_fast : ProgramsFast rawPrograms := by sorry

def rawQueries := compilePairs rawPrograms
theorem raw_family : QueryValid rawQueries ∧ QueryGenerated rawQueries := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Path
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform path reflections without any generation assumptions on two-block query programs -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallLayer (isWord pathRoom pathCost)
open SmallValid (label)
open SmallReflectionTM (reflect reflect_length reflect_run reflect_inverse_run uniform_reflect)
open SmallReflection (phase)

def rawChecker (k : ℕ) : PathTest k := pathFrom rawQueries k
def rawSign (b : Bool) (k : ℕ) : PathTest k := reflect b (rawChecker k)
def validLabel (k : ℕ) := isWord (BitCircuit.code ∘ (label (k:=k)))

theorem checker_machine : PathMachine (fun k => k) rawChecker := by sorry

theorem checker_valid (hk : 0 < k) : PathValid k (rawChecker k) := by sorry

theorem rawSign_machine (b : Bool) :
    PathMachine (fun k => k) (rawSign b) := by sorry

theorem rawSign_dagger_machine (b : Bool) :
    PathMachine (fun k => k) (fun k => dagger (rawSign b k)) := by sorry

theorem rawSign_limit (b : Bool) (hk : 0 < k) : (rawSign b k).length ≤ 2*pathCost k+1 := by sorry

def CleanSign (n a : ℕ) (f : Bits n → Bool) (b : Bool) (T : Circuit (n+(1+a))) :=
  ∀ v : Space n, run T (clean n (1+a) v) = clean n (1+a) (phase f b v) ∧
    run (dagger T) (clean n (1+a) v) = clean n (1+a) (phase f b v)

theorem cleanSign_of_sets {f : Bits n → Bool} {T : Circuit (n+(1+t))}
    (b : Bool) (h : SmallReflectionTM.Sets f T) : CleanSign n t f b (reflect b T) := by sorry

theorem rawSign_action (b : Bool) (hk : 0 < k) :
    CleanSign (labelBits k) (pathRoom k) (validLabel k) b (rawSign b k) := by sorry

theorem path_reflection (b : Bool) :
    PathMachine (fun k => k) (rawSign b) ∧
    PathMachine (fun k => k) (fun k => dagger (rawSign b k)) ∧
    ∀ k, 0 < k → (rawSign b k).length ≤ 2*pathCost k+1 ∧
      CleanSign (labelBits k) (pathRoom k) (validLabel k) b (rawSign b k) := by sorry

theorem checker_levels :
    PathMachine (fun z => level z.unpair.1 z.unpair.2)
      (fun z => rawChecker (level z.unpair.1 z.unpair.2)) ∧
    PathMachine (fun z => level z.unpair.1 z.unpair.2+1)
      (fun z => rawChecker (level z.unpair.1 z.unpair.2+1)) := by sorry

def checkedLists (R : LocalLists) := compiledFamily R rawPrograms
theorem checked_correct {R : LocalLists} (h : LocalValid R) :
    Correct (checkedLists R) ∧ Bounds (checkedLists R) := by sorry

theorem checked_uniform {R : LocalLists} (h : LocalValid R) (hp : LocalPrinted R) :
    Uniform parameters work (assemble (checkedLists R)) ∧
    Uniform parameters work (fun q => dagger (assemble (checkedLists R) q)) ∧
    Bounds (checkedLists R) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Windows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Place a reversible XOR computation between disjoint intervals inside a larger circuit -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket)
variable {a b c s : ℕ} {r : ℕ → Step} {o : ℕ → ℕ}

def Windows (N a n b s c t : ℕ) : Prop :=
  0 < s ∧ (a+n ≤ b ∨ b+s ≤ a) ∧ a+n ≤ c ∧ b+s ≤ c ∧ c+t < N ∧ 3 ≤ N

def spanWire {a n N : ℕ} (h : a+n ≤ N) (i : Fin n) : Fin N := ⟨a+i.val,by omega⟩

def inWindow (h : Windows N a n b s c t) : Wires n N :=
  spanWire (by obtain ⟨_,_,_,_,_,_⟩ := h;omega : a+n ≤ N)
def outWindow (h : Windows N a n b s c t) : Wires (s-1+1) N :=
  spanWire (by obtain ⟨_,_,_,_,_,_⟩ := h;omega : b+(s-1+1) ≤ N)
def tempWindow (h : Windows N a n b s c t) : Wires t N :=
  spanWire (by obtain ⟨_,_,_,_,_,_⟩ := h;omega : c+t ≤ N)
def windowBank (h : Windows N a n b s c t) : BankMap n (s-1) t N := {
  input := inWindow h
  target := outWindow h
  temp := tempWindow h
  extra := ⟨c+t,h.2.2.2.2.1⟩
  it := by
    intro i j he
    have he' : a+i.val = b+j.val := congrArg Fin.val he
    obtain ⟨_,_,_,_,_,_⟩ := h
    omega
  iw := by
    intro i j he
    have he' : a+i.val = c+j.val := congrArg Fin.val he
    obtain ⟨_,_,_,_,_,_⟩ := h
    omega
  tw := by
    intro i j he
    have he' : b+i.val = c+j.val := congrArg Fin.val he
    obtain ⟨_,_,_,_,_,_⟩ := h
    omega
  te := by
    intro he
    have he' : c+t = b+0 := congrArg Fin.val he
    obtain ⟨_,_,_,_,_,_⟩ := h
    omega
  we := by
    intro j he
    have he' : c+t = c+j.val := congrArg Fin.val he
    omega
  ti := by
    intro i j he
    exact Fin.ext (Nat.add_left_cancel (show b+i.val=b+j.val from congrArg Fin.val he))
  wi := by
    intro i j he
    exact Fin.ext (Nat.add_left_cancel (show c+i.val=c+j.val from congrArg Fin.val he))
}

theorem windowResults (h : Windows N a n b s c t) (he : Accepts (n+t) s o) :
    Results n (s-1) t o := by sorry

def windowEmit (h : Windows N a n b s c t) (hr : Live n t r) (he : Accepts (n+t) s o) :=
  emitPlan (traceOf (lowerFlat hr (windowResults h he)) (windowBank h))

theorem window_cost (h : Windows N a n b s c t) (hr : Live n t r) (he : Accepts (n+t) s o) :
    s ≤ (windowEmit h hr he).length ∧ (windowEmit h hr he).length ≤ 12*t+s := by sorry

def observe (x : Bits N) (i : ℕ) := if hi : i < N then x ⟨i,hi⟩ else false
def Blank (v : ℕ → Bool) (a n : ℕ) := ∀ i < n, v (a+i) = false
def Keeps (b s : ℕ) (v u : ℕ → Bool) := ∀ i, (i < b ∨ b+s ≤ i) → u i = v i

theorem observe_at (x : Bits N) (i : Fin N) : observe x i.val = x i := by sorry

theorem window_run (h : Windows N a n b s c t) (hr : Live n t r) (he : Accepts (n+t) s o)
    (x : Bits N) (hz : Blank (observe x) c t) :
    ∃ v y, (∀ i < n, v i = observe x (a+i)) ∧ Runs n t r v ∧
      run (windowEmit h hr he) (ket x) = ket y ∧
      (∀ i < s, observe y (b+i) = (observe x (b+i) ^^ v (o i))) ∧
      Keeps b s (observe x) (observe y) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Readout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A missing lookup returns zero on every payload wire, with static query words -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SparseLookup (Table Arr)
open SmallRows (answer)
variable {w : ℕ} {X Y : DataBank} {Q : ℕ → ℕ} {v : ℕ → Bool}

def staticCost (m k w : ℕ) := 2 + (fetchCost m k w + 4*w*k)
def staticOffset (n m k w : ℕ) := n+2+fetchCost m k w
def staticBank (n m k w i : ℕ) := moved (staticOffset n m k w+4*w*i)
def staticRows (n m k w : ℕ) (X Y : DataBank) (Q : ℕ → ℕ) :=
  let Z := stamps n Q
  let F := fetchFlag (n+2) m k w
  let V := fetchBank (n+2) m k w X Y Z
  concatAt 2 firstPair
    (concatAt (fetchCost m k w) (fetchRows (n+2) m k w X Y Z)
      (tile (4*w) (fun i => moveRows (staticOffset n m k w+4*w*i) (F i) (V i) (fixedWord n 0))))

theorem static_ready (h : ReadyRows n w w m X Y) :
    LookupReady (n+2) w m k X Y (stamps n Q) := by sorry

theorem static_safe (h : ReadyRows n w w m X Y) :
    Live n (staticCost m k w) (staticRows n m k w X Y Q) := by sorry

theorem static_before (n m k w : ℕ) :
    Available (n+staticCost m k w) k w (staticBank n m k w) := by sorry

theorem static_action {x : Table w m} {q : Arr w k}
    (hx : RecordInputs v x X Y) (hq : ∀ i : Fin k, Q i.val = (q i).val)
    (h : Runs n (staticCost m k w) (staticRows n m k w X Y Q) v) (i : Fin k) :
    Encodes v w (staticBank n m k w i.val) (answer x q i).val := by sorry

variable {l e d f : ℕ → ℕ} {B C : ℕ → DataBank} {A : ℕ → ℕ → ℕ}

theorem staticCost_fast (he : Fast e) (hd : Fast d) (hf : Fast f) :
    Fast (fun q => staticCost (e q) (d q) (f q)) := by sorry

theorem staticOffset_fast (hl : Fast l) (he : Fast e) (hd : Fast d) (hf : Fast f) :
    Fast (fun q => staticOffset (l q) (e q) (d q) (f q)) := by sorry

theorem staticBank_fast (hl : Fast l) (he : Fast e) (hd : Fast d) (hf : Fast f) :
    BinaryBank (fun q => staticBank (l q) (e q) (d q) (f q)) := by sorry

theorem staticRows_fast (hl : Fast l) (he : Fast e) (hd : Fast d) (hf : Fast f)
    (hb : BinaryBank B) (hc : BinaryBank C) (ha : TableBits A) :
    TableRows (fun q => staticRows (l q) (e q) (d q) (f q) (B q) (C q) (A q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Windows TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The reversible interval compiler has a binary gate printer for arbitrary offsets -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

variable {a b c s : ℕ} {r : ℕ → Step} {o : ℕ → ℕ}

def addressIn (a n c i : ℕ) := if i < n then a+i else c+(i-n)
def windowView (a n b c t i : ℕ) (z : Step) :=
  if i < t then locate (c+t) b (c+i) (addressIn a n c) z
  else (0,1,2,true,false)

theorem window_program (h : Windows N a n b s c t) (hr : Live n t r) (he : Accepts (n+t) s o) :
    Issued h.2.2.2.2.2 (windowBank h) (lowerFlat hr (windowResults h he))
      (fun i => windowView a n b c t i (r i)) (fun i => addressIn a n c (o i)) := by sorry

variable {l d e f g j u w : ℕ → ℕ} {z : ℕ → Step}
theorem addressIn_fast (hl : Fast l) (hd : Fast d) (hg : Fast g) (hj : Fast j) :
    Fast (fun q => addressIn (l q) (d q) (g q) (j q)) := by sorry

theorem windowView_fast (hl : Fast l) (hd : Fast d) (he : Fast e) (hg : Fast g)
    (hu : Fast u) (hj : Fast j) (hz : Fast z) :
    Fast (fun q => windowView (l q) (d q) (e q) (g q) (u q) (j q) (z q)) := by sorry

theorem uniform_issued (hw : Fast w) (hf : Fast f) (hu : Fast u)
    (big : ∀ q, 3 ≤ w q) (b : ∀ q, BankMap (d q) (f q) (u q) (w q))
    (p : ∀ q, Program (d q) (f q+1) (u q)) (x : ℕ → ℕ → View) (y : ℕ → ℕ → ℕ)
    (hs : ∀ q, Issued (big q) (b q) (p q) (x q) (y q))
    (hx : Fast (fun z : ℕ => x z.unpair.1 z.unpair.2))
    (hy : Fast (fun z : ℕ => y z.unpair.1 (min z.unpair.2 (f z.unpair.1))))
    (hb : writePositions (r:=f) (w:=w) (fun q => (b q).target)) :
    Uniform parameters w (fun q => emitPlan (traceOf (p q) (b q))) := by sorry

theorem window_dest (h : Windows N a n b s c t) (i : Fin (s-1+1)) :
    ((windowBank h).target i).val = b+i.val := by sorry

theorem consecutive_positions (he : Fast e) (hf : Fast f)
    (X : ∀ q, Fin (f q+1) → Fin (w q)) (hx : ∀ q i, (X q i).val = e q + i.val) :
    writePositions (r:=f) (w:=w) X := by sorry

theorem window_positions (he : Fast e) (hv : Fast (fun q => f q-1))
    (h : ∀ q, Windows (w q) (l q) (d q) (e q) (f q) (g q) (u q)) :
    writePositions (r:=fun q => f q-1) (w:=w) (fun q => (windowBank (h q)).target) := by sorry

theorem window_print {R : ℕ → ℕ → Step} {O : ℕ → ℕ → ℕ}
    (hw : Fast w) (hl : Fast l) (hd : Fast d) (he : Fast e) (hf : Fast f)
    (hg : Fast g) (hu : Fast u)
    (hr : Fast (fun q : ℕ => R q.unpair.1 q.unpair.2))
    (ho : Fast (fun q : ℕ => O q.unpair.1 (min q.unpair.2 (f q.unpair.1-1))))
    (h : ∀ q, Windows (w q) (l q) (d q) (e q) (f q) (g q) (u q))
    (hs : ∀ q, Live (d q) (u q) (R q)) (ha : ∀ q, Accepts (d q+u q) (f q) (O q)) :
    Uniform parameters w (fun q => windowEmit (h q) (hs q) (ha q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Maximum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The second pass takes the maximum of all reports for each key -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open RoutingRecord (Word)
open Finset (univ)
variable {w : ℕ} {A : DataBank} {v : ℕ → Bool}

def maxOffset (n w i : ℕ) := n+2+countPair w*i
def maxBank (n w i : ℕ) :=
  if i = 0 then fixedWord n 0 else pairResult (maxOffset n w (i-1)) w
def maxRows (n w : ℕ) (A : DataBank) :=
  concatAt 2 firstPair (tile (countPair w) (fun i =>
    pairRows (maxOffset n w i) w false (maxBank n w i) (A i)))
def maxCost (m w : ℕ) := 2+countPair w*m

theorem max_before (n w i : ℕ) : Accepts (maxOffset n w i) w (maxBank n w i) := by sorry

theorem max_safe (h : Available n m w A) :
    Live n (maxCost m w) (maxRows n w A) := by sorry

theorem max_action {x : Fin m → Word w}
    (hx : ∀ i : Fin m, Encodes v w (A i.val) (x i).val)
    (h : Runs n (maxCost m w) (maxRows n w A) v) :
    Encodes v w (maxBank n w m) (univ.sup x).val := by sorry

variable {l e d f : ℕ → ℕ} {B : ℕ → DataBank}
theorem maxOffset_fast (hl : Fast l) (hd : Fast d) (hf : Fast f) :
    Fast (fun q => maxOffset (l q) (d q) (f q)) := by sorry

theorem maxCost_fast (he : Fast e) (hd : Fast d) :
    Fast (fun q => maxCost (e q) (d q)) := by sorry

theorem maxBank_fast (hl : Fast l) (hd : Fast d) (hf : Fast f) :
    TableBits (fun q => maxBank (l q) (d q) (f q)) := by sorry

theorem maxRows_fast (hl : Fast l) (hd : Fast d) (hb : BinaryBank B) :
    TableRows (fun q => maxRows (l q) (d q) (B q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Discrete Gaussian Print Emit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One-bit chronological predicate on the reflection workspace.  The input
occupies [0,n), the flag occupies position n, and the compiler has t
temporary wires starting at n+1 and one extra wire after them. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.DiscreteGaussianPrint
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open scoped Classical
variable {n t w o : ℕ} {r : ℕ → Step}

theorem emitWindow (ht : t < w) (ho : o < n+t) : Windows (n+(1+w)) 0 n n 1 (n+1) t := by sorry

theorem emitOutput (ho : o < n+t) : Accepts (n+t) 1 (fun _ => o) := by sorry

def emit (ht : t < w) (hr : Live n t r) (ho : o < n+t) : Circuit (n+(1+w)) :=
  windowEmit (emitWindow ht ho) hr (emitOutput ho)

/-- The row count is visible in the emitted list, including the reverse
pass. Even a zero-row program has one transfer gate. -/
theorem emit_bounds (ht : t < w) (hr : Live n t r) (ho : o < n+t) :
    2*t+1 ≤ (emit ht hr ho).length ∧ (emit ht hr ho).length ≤ 12*t+1 := by sorry

theorem emit_length (ht : t < w) (hr : Live n t r) (ho : o < n+t) :
    t ≤ (emit ht hr ho).length ∧ (emit ht hr ho).length ≤ 12*t+1 := by sorry

/-- On a clean workspace every bit other than the designated flag is
restored, including the temporary bank and all unused padding. -/
theorem emit_run (ht : t < w) (hr : Live n t r) (ho : o < n+t) {f : Bits n → Bool}
    (hf : ∀ (x : Bits n) (v : ℕ → Bool), (∀ i : Fin n, v i.val = x i) →
      Runs n t r v → v o = f x) (x : Bits n) :
    run (emit ht hr ho) (ket (join x (zeros (1+w)))) =
      ket (join x (join (fun _ : Fin 1 => f x) (zeros w))) := by sorry

theorem emit_sets (ht : t < w) (hr : Live n t r) (ho : o < n+t) {f : Bits n → Bool}
    (hf : ∀ (x : Bits n) (v : ℕ → Bool), (∀ i : Fin n, v i.val = x i) →
      Runs n t r v → v o = f x) : SmallReflectionTM.Sets f (emit ht hr ho) := by sorry

theorem emit_uniform {N W T O : ℕ → ℕ} {R : ℕ → ℕ → Step}
    (hn : Fast N) (hw : Fast W) (ht : Fast T)
    (hR : TableRows (fun z : ℕ => R z.unpair.1)) (hO : Fast O)
    (h : ∀ q, T q < W q) (hr : ∀ q, Live (N q) (T q) (R q))
    (ho : ∀ q, O q < N q + T q) :
    Uniform parameters (fun q => N q + (1+W q))
      (fun q => emit (h q) (hr q) (ho q)) := by sorry

end FourierSchur.DiscreteGaussianPrint

end
end

-- Small Uniform Chronology Aggregate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Evaluate the complete maximum over all chunks for every key -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SparseLookup (Arr Table)
open SmallRows (aggregate)
variable {w b : ℕ} {v : ℕ → Bool}

def wordAt (b w i j : ℕ) := b+w*i+j
def WordsAt (v : ℕ → Bool) (b : ℕ) (x : Arr w k) :=
  ∀ i : Fin k, Encodes v w (wordAt b w i.val) (x i).val
def interleave (w : ℕ) (X : DataBank) (i : ℕ) := X (i/w) (i%w)

theorem wordAt_before (b k w : ℕ) : Available (b+k*w) k w (wordAt b w) := by sorry

theorem interleave_safe {X : DataBank} (h : Available n k w X) :
    Accepts n (k*w) (interleave w X) := by sorry

theorem interleave_position (X : DataBank) (i j : ℕ) (hj : j < w) :
    interleave w X (w*i+j) = X i j := by sorry

def inputSpan (m k w : ℕ) := m*(k*w)
def valueColumn (k w i a : ℕ) := wordAt (a*(k*w)) w i
def reduceCost (m k w : ℕ) := maxCost m w*k
def reduceBase (m k w i : ℕ) := inputSpan m k w + maxCost m w*i
def reduceRows (m k w : ℕ) :=
  tile (maxCost m w) (fun i => maxRows (reduceBase m k w i) w (valueColumn k w i))
def reduced (m k w i : ℕ) := maxBank (reduceBase m k w i) w m

theorem valueColumn_ready (m : ℕ) (i : Fin k) :
    Available (inputSpan m k w) m w (valueColumn k w i.val) := by sorry

theorem reduce_safe (m k w : ℕ) : Live (inputSpan m k w) (reduceCost m k w) (reduceRows m k w) := by sorry

theorem reduced_before (m k w : ℕ) :
    Available (inputSpan m k w+reduceCost m k w) k w (reduced m k w) := by sorry

theorem reduce_action {x : Fin m → Arr w k}
    (hx : ∀ a : Fin m, WordsAt v (a.val*(k*w)) (x a))
    (h : Runs (inputSpan m k w) (reduceCost m k w) (reduceRows m k w) v) (i : Fin k) :
    Encodes v w (reduced m k w i.val) (aggregate x i).val := by sorry

variable {l e d f : ℕ → ℕ} {B : ℕ → DataBank}
theorem wordAt_fast (hl : Fast l) (hf : Fast f) :
    BinaryBank (fun q => wordAt (l q) (f q)) := by sorry

theorem interleave_fast (hf : Fast f) (hb : BinaryBank B) :
    TableBits (fun q => interleave (f q) (B q)) := by sorry

theorem inputSpan_fast (he : Fast e) (hd : Fast d) (hf : Fast f) :
    Fast (fun q => inputSpan (e q) (d q) (f q)) := by sorry

theorem reduceCost_fast (he : Fast e) (hd : Fast d) (hf : Fast f) :
    Fast (fun q => reduceCost (e q) (d q) (f q)) := by sorry

theorem reduceBase_fast (he : Fast e) (hd : Fast d) (hf : Fast f) :
    TableBits (fun q => reduceBase (e q) (d q) (f q)) := by sorry

theorem reduced_fast (he : Fast e) (hd : Fast d) (hf : Fast f) :
    BinaryBank (fun q => reduced (e q) (d q) (f q)) := by sorry

theorem reduceRows_fast (he : Fast e) (hd : Fast d) (hf : Fast f) :
    TableRows (fun q => reduceRows (e q) (d q) (f q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Recursion Print Test
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A chronological two-clock test. The same threshold bits are fanned
out to both comparators. The last four rows select 1 or the second answer. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.RowRecursionPrint
open A2TM EffectiveLibraryBits SmallUniform

def block (w : ℕ) := 1+7*w
def count (w : ℕ) := 2+(block w+(block w+4))
def mid (n w : ℕ) := n+2+block w
def tailAddr (n w : ℕ) := mid n w+block w
def output (n w : ℕ) := tailAddr n w+3
def rows (n w a e t : ℕ) :=
  concatAt 2 firstPair (concatAt (block w)
    (compareRows (n+2) (fixedWord n t) (fun i => a+i))
    (concatAt (block w) (compareRows (mid n w) (fixedWord n t) (fun i => e+i))
      (selectBody (tailAddr n w) (n+1) (mid n w+7*w) (n+2+7*w))))

section
variable {n w a e t x y : ℕ} {v : ℕ → Bool}

theorem output_lt (n w : ℕ) : output n w < n+count w := by sorry

theorem rows_live (ha : a+w ≤ n) (he : e+w ≤ n) (t : ℕ) :
    Live n (count w) (rows n w a e t) := by sorry

theorem rows_result (hr : Runs n (count w) (rows n w a e t) v)
    (hx : Encodes v w (fun i => a+i) x) (hy : Encodes v w (fun i => e+i) y)
    (ht : t < 2^w) (hu : x < 2^w) (hv : y < 2^w) :
    v (output n w) = (decide (t < x) || decide (t < y)) := by sorry

end

section
variable {n w a e t : ℕ → ℕ}
theorem block_fast (hw : Fast w) : Fast (fun q => block (w q)) := by sorry

theorem count_fast (hw : Fast w) : Fast (fun q => count (w q)) := by sorry

theorem mid_fast (hn : Fast n) (hw : Fast w) : Fast (fun q => mid (n q) (w q)) := by sorry

theorem output_fast (hn : Fast n) (hw : Fast w) : Fast (fun q => output (n q) (w q)) := by sorry

theorem rows_fast (hn : Fast n) (hw : Fast w) (ha : Fast a) (he : Fast e) (ht : Fast t) :
    TableRows (fun q => rows (n q) (w q) (a q) (e q) (t q)) := by sorry

end

end FourierSchur.RowRecursionPrint

end
end

-- Small Uniform Chronology Block
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The addressed first pass reads a clipped chunk and answers every static key -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SparseLookup (Arr Table)
open SmallRows (reports)
open SmallValid (chunks blocks spanSize)
variable {w b : ℕ} {v : ℕ → Bool} {Q : ℕ → ℕ}

def cellWord (b w i : ℕ) := wordAt b (w+w) i
def cellPayload (b w i : ℕ) := beyond w (cellWord b w i)
def TableAt (v : ℕ → Bool) (b : ℕ) (x : Table w k) :=
  RecordInputs v x (cellWord b w) (cellPayload b w)
def tableSpan (k w : ℕ) := k*(w+w)

def partCell (k a i : ℕ) := min (i+spanSize k*a) (k-1)
def partWord (k w a i : ℕ) := cellWord 0 w (partCell k a i)
def partPayload (k w a i : ℕ) := cellPayload 0 w (partCell k a i)

def lookupRows (k w m a : ℕ) (Q : ℕ → ℕ) :=
  staticRows (tableSpan k w) (spanSize k) m w (partWord k w a) (partPayload k w a) Q
def lookupSteps (k w m : ℕ) := staticCost (spanSize k) m w
def lookupBank (k w m : ℕ) := staticBank (tableSpan k w) (spanSize k) m w

theorem part_ready (hk : 0 < k) (w a : ℕ) :
    ReadyRows (tableSpan k w) w w (spanSize k) (partWord k w a) (partPayload k w a) := by sorry

theorem lookup_safe (hk : 0 < k) (w m a : ℕ) (Q : ℕ → ℕ) :
    Live (tableSpan k w) (lookupSteps k w m) (lookupRows k w m a Q) := by sorry

theorem lookup_before (k w m : ℕ) :
    Available (tableSpan k w+lookupSteps k w m) m w (lookupBank k w m) := by sorry

theorem lookup_action {x : Table w k} {q : Arr w m} (hk : 0 < k) (a : Fin (blocks k))
    (hx : TableAt v 0 x) (hq : ∀ i : Fin m, Q i.val = (q i).val)
    (h : Runs (tableSpan k w) (lookupSteps k w m) (lookupRows k w m a.val Q) v) (i : Fin m) :
    Encodes v w (lookupBank k w m i.val) (reports hk x q a i).val := by sorry

variable {l e d f : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
theorem tableSpan_fast (hl : Fast l) (hf : Fast f) :
    Fast (fun q => tableSpan (l q) (f q)) := by sorry

theorem partWord_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    BinaryBank (fun q => partWord (l q) (f q) (e q)) := by sorry

theorem partPayload_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    BinaryBank (fun q => partPayload (l q) (f q) (e q)) := by sorry

theorem lookupSteps_fast (hl : Fast l) (hf : Fast f) (hd : Fast d) :
    Fast (fun q => lookupSteps (l q) (f q) (d q)) := by sorry

theorem lookupRows_fast (hl : Fast l) (hf : Fast f) (hd : Fast d) (he : Fast e) (hb : TableBits B) :
    TableRows (fun q => lookupRows (l q) (f q) (d q) (e q) (B q)) := by sorry

theorem lookupBank_fast (hl : Fast l) (hf : Fast f) (hd : Fast d) :
    BinaryBank (fun q => lookupBank (l q) (f q) (d q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Recursion Print Emit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The generated NAND list computes both overflow tests, applies their
disjunction by XOR to a live flag, and reverses the entire temporary bank. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPrint
open Model SmallUniform BitCircuit NandCompiler RowRecursion
open RectRegisters (A)
open DiscreteGaussianPrint (emit emitWindow emitOutput emit_bounds)
open scoped Classical

def latched {n : ℕ} (x : Bits n) (b : Bool) (w : ℕ) :=
  join x (join (fun _ : Fin 1 => b) (zeros w))

theorem xor_run {n t w o : ℕ} {r : ℕ → SmallUniform.Step}
    (ht : t < w) (hr : Live n t r) (ho : o < n+t)
    (x : Bits n) (b f : Bool)
    (hf : ∀ (v : ℕ → Bool), (∀ i : Fin n, v i.val = x i) →
      Runs n t r v → v o = f) :
    run (emit ht hr ho) (ket (latched x b w)) = ket (latched x (b ^^ f) w) := by sorry

abbrev bits (M : ℕ) := Nat.clog 2 (M+1)
abbrev tag (M : ℕ) := width (TagReg M)
def memory (M : ℕ) := count (bits M)+1
abbrev room (M d : ℕ) := region M d + (1+memory M)
def table (M d b : ℕ) :=
  rows (region M d) (bits M) (tag M) (tag M + A M d) (min b M)

theorem table_live (M d b : ℕ) : Live (region M d) (count (bits M)) (table M d b) := by sorry

def circuit (M d b : ℕ) : Circuit (room M d) :=
  emit (Nat.lt_succ_self _) (table_live M d b) (output_lt _ _)

theorem gate_bound (M d b : ℕ) :
    2 * count (bits M)+1 ≤ (circuit M d b).length ∧
      (circuit M d b).length ≤ price M (CosetCode.n M d) := by sorry

variable {M d : ℕ}
theorem clock_bits (hd : 1 ≤ d) (x : SchurFront.VarWord M d) (i : Fin (bits M)) :
    RectOne.variableWord hd x.1 x.2 (left (bits M) (CosetCode.n M d) i) =
      x.1.val.testBit i.val := by sorry

theorem gate_run (hd : 1 ≤ d) (b : ℕ) (u : Bits (tag M)) (x : Words2 M d) (f : Bool) :
    run (circuit M d b) (ket (latched (join u (wires hd x)) f (memory M))) =
      ket (latched (join u (wires hd x)) (f ^^ overflow b x.1.1 x.2.1) (memory M)) := by sorry

end FourierSchur.RowRecursionPrint

end
end

-- Small Uniform Chronology Transfer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The addressed windows toggle packed word arrays and preserve every other wire -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket)
open SparseLookup (Arr Table)
open SmallValid (blocks)
open SmallRows (aggregate reports)
variable {a b c w : ℕ} {v u₀ : ℕ → Bool}

def Toggled (b : ℕ) (x : Arr w m) (v u : ℕ → Bool) :=
  (∀ i : Fin m, ∀ j < w, u (wordAt b w i.val j) =
    (v (wordAt b w i.val j) ^^ (x i).val.testBit j)) ∧ Keeps b (m*w) v u

theorem on_blank {x : Arr w m} (h : Toggled b x v u₀) (hz : Blank v b (m*w)) :
    WordsAt u₀ b x := by sorry

theorem on_words {x : Arr w m} (h : Toggled b x v u₀) (hx : WordsAt v b x) :
    Blank u₀ b (m*w) := by sorry

theorem window_words {X : DataBank} {x : Arr w m} {r : ℕ → Step}
    (h : Windows N a n b (m*w) c t) (hr : Live n t r) (he : Available (n+t) m w X)
    (s : Bits N) (hz : Blank (observe s) c t)
    (hx : ∀ v, (∀ i < n, v i = observe s (a+i)) → Runs n t r v →
      ∀ i : Fin m, Encodes v w (X i.val) (x i).val) :
    ∃ y, run (windowEmit h hr (interleave_safe he)) (ket s) = ket y ∧
      Toggled b x (observe s) (observe y) := by sorry

theorem table_shift {x : Table w k} (hx : TableAt u₀ a x)
    (h : ∀ i < tableSpan k w, v i = u₀ (a+i)) :
    TableAt v 0 x := by sorry

theorem reports_shift {x : Fin k → Arr w m}
    (hx : ∀ j : Fin k, WordsAt u₀ (a+j.val*(m*w)) (x j))
    (h : ∀ i < inputSpan k m w, v i = u₀ (a+i)) :
    ∀ j : Fin k, WordsAt v (j.val*(m*w)) (x j) := by sorry

def reportEmit (hk : 0 < k) (j : ℕ) (Q : ℕ → ℕ)
    (h : Windows N a (tableSpan k w) b (m*w) c (lookupSteps k w m)) :=
  windowEmit h (lookup_safe hk w m j Q) (interleave_safe (lookup_before k w m))

theorem report_run {x : Table w k} {q : Arr w m} {Q : ℕ → ℕ}
    (hk : 0 < k) (j : Fin (blocks k)) (hq : ∀ i : Fin m, Q i.val = (q i).val)
    (h : Windows N a (tableSpan k w) b (m*w) c (lookupSteps k w m))
    (s : Bits N) (hz : Blank (observe s) c (lookupSteps k w m)) (hx : TableAt (observe s) a x) :
    ∃ y, run (reportEmit hk j.val Q h) (ket s) = ket y ∧ Toggled b (reports hk x q j) (observe s) (observe y) := by sorry

def reduceEmit (h : Windows N a (inputSpan k m w) b (m*w) c (reduceCost k m w)) :=
  windowEmit h (reduce_safe k m w) (interleave_safe (reduced_before k m w))

theorem reduce_run {x : Fin k → Arr w m}
    (h : Windows N a (inputSpan k m w) b (m*w) c (reduceCost k m w))
    (s : Bits N) (hz : Blank (observe s) c (reduceCost k m w))
    (hx : ∀ j : Fin k, WordsAt (observe s) (a+j.val*(m*w)) (x j)) :
    ∃ y, run (reduceEmit h) (ket s) = ket y ∧ Toggled b (aggregate x) (observe s) (observe y) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Recursion Print Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Line 4 on the full word space. All estimates refer to the emitted list
and its exact adjoint, including the mask registers and workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPrint
open Model NandCompiler Control ShuffleLift RowRecursion
open RowCut (Words)
open AppendInsert (Source parameter)
open CutWidth (cutoff)
open scoped Classical

theorem latched_pad {n : ℕ} (x : Bits n) (b : Bool) (w : ℕ) :
    ReachPad (show n+1 ≤ n+(1+w) by omega) (slot (flat n 1) (fun _ => b) (ket x)) =
      ket (latched x b w) := by sorry

theorem latched_zero {n : ℕ} (x : Bits n) (w : ℕ) :
    ReachPad (Nat.le_add_right n (1+w)) (ket x) = ket (latched x false w) := by sorry

theorem raw_le (M d : ℕ) : region M d ≤ room M d := by sorry

theorem flag_le (M d : ℕ) : flagged M d ≤ room M d := by sorry

variable {M r d h w Δ : ℕ} {L C A : ℝ}

theorem pad_branch (hd : 1 ≤ d) (i : Upper M r d) (f : Bool) :
    ReachPad (flag_le M d) (ket (branchBits hd i f)) =
      ket (latched (rawBits hd i) f (memory M)) := by sorry

theorem run_basis (hd : 1 ≤ d) (b : ℕ) (i : Upper M r d) :
    run (circuit M d b) (ReachPad (raw_le M d) (ket (rawBits hd i))) =
      ReachPad (flag_le M d) (ket (flagBits hd b i)) := by sorry

theorem run_full (hd : 1 ≤ d) (b : ℕ) (u : Words (Upper M r d)) :
    run (circuit M d b) (ReachPad (raw_le M d) (liftWords (rawBits hd) u)) =
      ReachPad (flag_le M d) (liftWords (flagBits hd b) u) := by sorry

theorem run_test (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    run (circuit M d (d*v)) (ReachPad (raw_le M d) (input hd t ψ)) =
      ReachPad (flag_le M d) (tested hd t v ψ) := by sorry

theorem uncompute (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    run (dagger (circuit M d (d*v))) (ReachPad (flag_le M d) (tested hd t v ψ)) =
      ReachPad (raw_le M d) (input hd t ψ) := by sorry

theorem full_price (M d b : ℕ) :
    room M d ≤ region M d + price M (CosetCode.n M d) ∧
    room M d ≤ flagged M d + price M (CosetCode.n M d) ∧
    (circuit M d b).length ≤ price M (CosetCode.n M d) ∧
    (dagger (circuit M d b)).length ≤ price M (CosetCode.n M d) := by sorry

theorem generated_test (hd : 1 ≤ d) (M r h w v : ℕ) (t : ℝ) :
    Reach (input (M:=M) (r:=r) (h:=h) (w:=w) hd t) (tested hd t v)
      (price M (CosetCode.n M d)) := by sorry

theorem exact_norm {n m : ℕ} (c : Circuit n) (hn : m ≤ n) (x : Space n) (y z : Space m)
    (e : run c x = ReachPad hn y) {ε : ℝ} (h : ‖y-z‖ ≤ ε) :
    ‖run c x - ReachPad hn z‖ ≤ ε ∧ ‖run (dagger c) (ReachPad hn z) - x‖ ≤ ε := by sorry

theorem coherent_error (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    let hd : 1 ≤ 2*Δ := by omega
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let c := circuit M (2*Δ) (2*Δ*v)
    let x := ReachPad (raw_le M (2*Δ)) (input hd t ψ)
    let y := ReachPad (flag_le M (2*Δ)) (ideal hd t v ψ)
    ‖run c x - y‖ ≤ Real.exp (-A*L) * ‖ψ‖ ∧
      ‖run (dagger c) y - x‖ ≤ Real.exp (-A*L) * ‖ψ‖ := by sorry

end FourierSchur.RowRecursionPrint

end
end

-- Row Recursion Print Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary printing of the flag circuit, with the actual cutoff of 5.2
computed from M, r, d, w. Adjoint printing uses the identical list. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.RowRecursionPrint
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_sub)
open SmallUniform SmallEraseTM BitCircuit
open RowRecursion (TagReg region)
open RectRegisters (A)
open AppendRoute (Reg)
open AppendInsert (Bus)
open CutWidth (cutoff)

section
variable {m r d b w : ℕ → ℕ}

theorem bits_fast (hm : Fast m) : Fast (fun q => bits (m q)) := by sorry

theorem tag_fast (hm : Fast m) : Fast (fun q => tag (m q)) := by sorry

theorem digit_fast (hd : Fast d) : Fast (fun q => Nat.clog 2 (d q)) := by sorry

theorem blockWidth_fast (hm : Fast m) (hd : Fast d) : Fast (fun q => A (m q) (d q)) := by sorry

theorem region_fast (hm : Fast m) (hd : Fast d) : Fast (fun q => region (m q) (d q)) := by sorry

theorem memory_fast (hm : Fast m) : Fast (fun q => memory (m q)) := by sorry

theorem room_fast (hm : Fast m) (hd : Fast d) : Fast (fun q => room (m q) (d q)) := by sorry

theorem cutoff_fast (hm : Fast m) (hr : Fast r) (hd : Fast d) (hw : Fast w) :
    Fast (fun q => d q * cutoff (m q) (r q+d q) (w q)) := by sorry

theorem table_fast (hm : Fast m) (hd : Fast d) (hb : Fast b) :
    TableRows (fun q => table (m q) (d q) (b q)) := by sorry

theorem print (hm : Fast m) (hd : Fast d) (hb : Fast b) :
    Uniform parameters (fun q => room (m q) (d q))
      (fun q => circuit (m q) (d q) (b q)) := by sorry

end

def request (M r d w : ℕ) := Nat.pair (Nat.pair M r) (Nat.pair d w)
def requestRoom (q : ℕ) := room q.unpair.1.unpair.1 q.unpair.2.unpair.1
def program (q : ℕ) : Circuit (requestRoom q) :=
  let M := q.unpair.1.unpair.1
  let r := q.unpair.1.unpair.2
  let d := q.unpair.2.unpair.1
  let w := q.unpair.2.unpair.2
  circuit M d (d*cutoff M (r+d) w)

theorem print_forward : Uniform parameters requestRoom program := by sorry

theorem print_reverse : Uniform parameters requestRoom (fun q => dagger (program q)) := by sorry

theorem request_correct (M r d w : ℕ) :
    (⟨requestRoom (request M r d w),program (request M r d w)⟩ : Σ n, Circuit n) =
      ⟨room M d,circuit M d (d*cutoff M (r+d) w)⟩ := by sorry

end FourierSchur.RowRecursionPrint

end
end

-- Small Uniform Chronology Transfer TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Unconditional printing of each interval circuit from its binary sizes and query coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

variable {a b c w j l d f e g : ℕ → ℕ}

def BinaryKeys (Q : ℕ → ℕ → ℕ) : Prop :=
  ∀ {z i : ℕ → ℕ}, Fast z → Fast i → Fast (fun q => Q (z q) (i q))

theorem report_print {Q : ℕ → ℕ → ℕ}
    (hw : Fast w) (ha : Fast a) (hb : Fast b) (hc : Fast c)
    (hl : Fast l) (hd : Fast d) (hf : Fast f) (hj : Fast j) (hq : BinaryKeys Q)
    (hk : ∀ q, 0 < l q)
    (h : ∀ q, Windows (w q) (a q) (tableSpan (l q) (f q)) (b q) (d q*f q)
      (c q) (lookupSteps (l q) (f q) (d q))) :
    Uniform parameters w (fun q => reportEmit (hk q) (j q) (Q q) (h q)) := by sorry

theorem reduce_print (hw : Fast w) (ha : Fast a) (hb : Fast b) (hc : Fast c)
    (hl : Fast l) (hd : Fast d) (hf : Fast f)
    (h : ∀ q, Windows (w q) (a q) (inputSpan (l q) (d q) (f q)) (b q) (d q*f q)
      (c q) (reduceCost (l q) (d q) (f q))) :
    Uniform parameters w (fun q => reduceEmit (h q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Recursion Ledger Recursive
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Keep recursive Fourier bills apart from the cost of ordinary gates.
The boundary decoder applies the adjoint of a three-call rectangle. Its
full transcript is inserted after the inverse second alphabet change.
Both the additive and strictly stopped variants use the same suffix. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionLedger
open Model NandCompiler AppendInsert QueryPhysical
open RowHalvingScale (Shift Extend TracedMove Bounded)
open RowCut (Words)
open CutWidth (cutoff)
open CutWidthProjection (Inputs)
open RowRecursionBoundary (packed decoded price columns fit path)
open RowRecursion (linearPrice totalPrice clean_flag eight_errors packed_norm
  split_exact start ideal splitPrice price_bound tested_error)

def chain (l₁ l₂ l₃ l₄ lE lF : List ℕ) :=
  l₁ ++ l₂.reverse ++ (triple lF).reverse ++ lE ++ l₃ ++ l₄.reverse

theorem chain_bound {l₁ l₂ l₃ l₄ lE lF : List ℕ} {F E Q : ℕ} {H : ℝ}
    (h₁ : Bounded Q H l₁) (h₂ : Bounded Q H l₂) (h₃ : Bounded Q H l₃)
    (h₄ : Bounded Q H l₄) (he : Bounded E H lE) (hf : Bounded F H lF) :
    Bounded (4*Q+3*F+E) H (chain l₁ l₂ l₃ l₄ lE lF) := by sorry

theorem projected_fourier (A B : ℝ) (hA : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {lib : Library} {l lF : List ℕ} {M d v w : ℕ} {L g t G δ : ℝ},
    ∀ hd : 2 ≤ d, 1 ≤ v → v ≤ w →
    1 ≤ L → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) → 0 ≤ δ →
    Shift lib M d v (by omega) t G δ l →
    Fourier lib (d*v) w g (Real.exp (-(A*L))/80) lF →
    ∀ {r h W : ℕ},
      TracedMove lib (packed (M:=M) (r:=r) (h:=h) (w:=W) (by omega : 1 ≤ d) t v)
        (decoded t v) (G + (price M (d*v) d + (3*g+C*(d*v:ℕ)*L^c)))
        (δ + Real.exp (-(A*L))) (l.reverse ++ (triple lF).reverse) := by sorry

/-- The explicit two-length comparison can replace the existential test
at the same cost. Its ancillary register is clean on both branches. -/
theorem printed_prefix {M r Δ h : ℕ} {L C A : ℝ}
    (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (w : ℕ) :
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    RowRecursion.Step (fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖) (start (by omega) t)
      (ideal (by omega) t v) (splitPrice M) (Real.exp (-A*L)) := by sorry

theorem recursive (A B : ℝ) (ha : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {lib : Library} {l₁ l₂ l₃ l₄ lE lF : List ℕ} {M r Δ h w : ℕ} {L g G₁ G₂ G₃ G₄ E η : ℝ},
    7 ≤ L → (M:ℝ) ≤ Real.exp (B*L) → 840+5*B+(A+1) ≤ L →
    ∀ hΔ : 1 ≤ Δ, 8*Δ ≤ r+2*Δ → r+(2*Δ+h) ≤ 2*M →
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let δ := Real.exp (-((A+1)*L))
    1 ≤ v → v ≤ w → 2*Δ*v ≤ M →
    Shift lib M (r+2*Δ) w (by omega) t G₁ δ l₁ →
    Shift lib M (2*Δ) v (by omega) t G₂ δ l₂ →
    Shift lib M (2*Δ+h) v (by omega) t G₃ δ l₃ →
    Shift lib M (r+(2*Δ+h)) w (by omega) t G₄ δ l₄ →
    0 ≤ η → Encoder lib M (2*Δ+h) v (by omega) E η lE →
    Fourier lib (2*Δ*v) w g (δ/80) lF →
    Extend lib M r (2*Δ) h w (by omega) (by omega)
      (linearPrice M (2*Δ) h v G₁ G₂ G₃ G₄ E g C L c) (η + Real.exp (-A*L))
      (chain l₁ l₂ l₃ l₄ lE lF) ∧
    (η ≤ δ → Extend (Under lib) M r (2*Δ) h w (by omega) (by omega)
      (totalPrice M (2*Δ) h v G₁ G₂ G₃ G₄ E g C L c) (Real.exp (-A*L))
      (chain l₁ l₂ l₃ l₄ lE lF)) := by sorry

end FourierSchur.RowRecursionLedger

end
end

-- Row Recursion Print Length
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Insert the emitted comparison at the output of the actual clock recovery
and the two sparse path splits. Only the upstream list is existential. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5100
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPrint
open Model RowRecursion
open SmallUniform (widen widen_run widen_length)
open RectRegisters (A)
open RowCut (Words)
open AppendInsert (Source Bus)
open RowRecursionLength (unclocked)
open scoped Classical

abbrev incoming (M r d : ℕ) :=
  BitCircuit.width (Bus M) + (A M (r+d)+A M (r+d))

theorem clock_prefix {M r d : ℕ} {t : ℝ} (hd : 2 ≤ d) (hn : r+d ≤ 2*M)
    (ht : 0<t) (h w v : ℕ) :
    ∃ N, ∃ hx : incoming M r d ≤ N, ∃ ho : room M d ≤ N, ∃ u : Circuit N,
      let y := (flag_le M d).trans ho
      let c := u ++ widen ho (circuit M d (d*v))
      c.length ≤ RowRecursionLength.cost M + splitPrice M ∧
      (dagger c).length ≤ RowRecursionLength.cost M + splitPrice M ∧
      N ≤ incoming M r d + (RowRecursionLength.cost M + splitPrice M) ∧
      N ≤ flagged M d + (RowRecursionLength.cost M + splitPrice M) ∧
      ∀ ψ : Words (Source M r d h w),
        let x := ReachPad hx (unclocked (by omega) t ψ)
        let z := ReachPad y (tested (by omega) t v ψ)
        run c x = z ∧ run (dagger c) z = x := by sorry

end FourierSchur.RowRecursionPrint

end
end

-- Small Uniform Chronology Quota
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Both addressed passes fit the original query cost and shared workspace -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (bits blocks spanSize)
open SmallRows (scratch kept firstPass secondPass maxPrice answerPrice)
variable {w : ℕ}

theorem row_step_quota (hm : 1 < m) (hb : bits (m+1) ≤ w+4) (ht : t ≤ 20*(w+1)) :
    sortSteps m t ≤ m * (10000*(w+1)^3) := by sorry

theorem row_static_quota (hm : 0 < m) (hk : 0 < k) (hs : k+m ≤ 8*2^w) :
    staticCost k m w ≤ 16*(2+answerPrice w k m) := by sorry

theorem lookup_quota (hm : 0 < m) (hs : spanSize k+m ≤ 8*2^w) :
    lookupSteps k w m ≤ 16*firstPass k w m := by sorry

theorem reduce_quota (k w m : ℕ) :
    reduceCost (blocks k) m w ≤ 16*secondPass k w m := by sorry

theorem shared_space (hm : 0 < m) (hs : spanSize k+m ≤ 8*2^w) :
    inputSpan (blocks k) m w + lookupSteps k w m < scratch k w m ∧
    inputSpan (blocks k) m w + reduceCost (blocks k) m w < scratch k w m := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Halving Paid Nested
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Between the middle two changes of the inverse extension insert
the two recursive Fourier transcripts. The order includes the adjoint
of the child rectangle and the boundary decoder's adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open RowRecursionPrice (delta retained boundary width)
open RowRecursionLedger (Fourier chain triple Encoder)
open RowHalving (loss)
open QueryPhysical (Library)

def nested (L M r v : ℕ) (T : Call → List ℕ) (l l' : List ℕ) :=
  let p := last L M r v T
  let w := width M r v
  chain (p r v false) (p (2*delta L r) w true)
    (p (height L r) w false) (p (base L r) v true) (triple l) l'

theorem nested_end (A B : ℝ) (hA : 0 ≤ A) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {lib : Library} {L M r v J Q F : ℕ}
      {g g' H : ℝ} {l l' : List ℕ} {T : Call → List ℕ},
      ∀ h : Input L M r v, ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
      7 ≤ (L:ℝ) → 840+5*B+(A+1+1+1) ≤ (L:ℝ) →
      Compiled lib L M r v J Q F H (allot A L) T →
      Fourier lib (rect L M r v) v g (allot A L / 80) l →
      Fourier lib (boundary L M r v) v g' (allot A L / 80) l' →
      Extend lib M (retained L r) (2*delta L r) (delta L r) v
        (by have := (data h).2.2.2.2.2.1; omega)
        (by have := (data h).2.2.2.2.2.1; omega)
        (RowHalvingPaid.endCost L M r v Q g g' K C e c) (loss (A+1) L) (nested L M r v T l l') := by sorry

end FourierSchur.RowHalvingPaid

/-! Split the list at the precise insertion point. Recursive Fourier
histories are kept separate from the local tensor charges. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open RowRecursionPrice (delta width)
open RowRecursionLedger (chain triple triple_bound)
open QueryPhysical (Library squares squares_append)
variable {L M r v J Q F Y Z : ℕ} {A H K : ℝ} {lib : Library} {T : Call → List ℕ}
  {l l' : List ℕ}

theorem insert_bound {x y z : List ℕ} (h : Bounded F H (x++y)) (hz : Bounded Z K z) :
    Bounded (F+Z) (max H K) (x++(z++y)) := by sorry

def fullbook (L M r v J : ℕ) (T : Call → List ℕ) (l l' : List ℕ) :=
  history (upper L M r v T) (lower L M r v T) J ++ (nested L M r v T l l').reverse

theorem fullbook_bound (h : Input L M r v) (hs : Compiled lib L M r v J Q F H (allot A L) T)
    (hy : Bounded Y K l) (hz : Bounded Z K l') :
    Bounded ((2*J+4)*F+(3*Y+3*Z)) (max H K) (fullbook L M r v J T l l') := by sorry

end FourierSchur.RowHalvingPaid

/-! Algorithm 5.3 on the actual printed schedule. Use the least fitted
alphabet, perform each paid change in order, reverse the charged linear
extension, then remove the prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open RowHalvingPrint (explicitJ explicitJ_eq callCode callCode_eq decode)
open RowRecursionPrice (boundary)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open RowRecursionLedger (Fourier)
open RowHalving (permutation)
open QueryPhysical (Library)

theorem recursive (A : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {lib : Library} {L M r v : ℕ}, ∀ h : Input L M r v,
    ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    16*(factor A B + 1) ≤ (L:ℝ) → 840+5*B+((A:ℝ)+1+1+1) ≤ (L:ℝ) →
    let J := explicitJ L M r A
    let codes := printed L M r v A
    ∃ b : ℕ, J ≤ b ∧ (b:ℝ)+1 ≤ factor A B * L ∧ size (base L r) J + M ≤ 2^b ∧
      codes.length = 2*J+4 ∧ codes.map decode = calls L M r v J ∧
      ∀ {Q F Y Z : ℕ} {H U g g' : ℝ} {l l' : List ℕ} {T : Call → List ℕ},
      Compiled lib L M r v J Q F H (allot A L) T →
      Fourier lib (rect L M r v) v g (allot A L / 80) l →
      Fourier lib (boundary L M r v) v g' (allot A L / 80) l' →
      Bounded Y U l → Bounded Z U l' →
      Certificate lib (fun x : Domain M r v => InitWires.src x.val) (permutation (data h).2.2.1)
        (budget M L J Q A B g g' K C e c) (Real.exp (-(A:ℝ)*L))
        ((2*J+4)*F+(3*Y+3*Z)) (max H U) (fullbook L M r v J T l l') := by sorry

end FourierSchur.RowHalvingPaid

end
end
end
end

-- Row Recursion Ledger Full
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit tensor traffic of both the child and the narrow Fourier
decoder, at the rounded Algorithm 5.2 parameters. Every recorded call is
charged on the circuit that acts on the full input superposition. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionLedger
open RowRecursionPrice
open AppendInsert (parameter)
open QueryPhysical (Library)
open RowHalvingScale (Shift Extend Bounded)
open InteractionLayerPrice (peak)
variable {L M u s w : ℕ} {T : Change → List ℕ}
  {lE lF : List ℕ} {F E Q : ℕ} {H : ℝ}

def fullScript (L M u s w : ℕ) (T : Change → List ℕ) (lE lF : List ℕ) :=
  let v := width M u w
  let d := 2*delta L u
  chain (T ⟨M,u,w,false⟩) (T ⟨M,d,v,true⟩)
    (T ⟨M,rows L u s,v,false⟩) (T ⟨M,s,w,true⟩) lE lF

theorem full_bound (ht : ∀ a ∈ changes L M u s w, Bounded Q H (T a))
    (he : Bounded E H lE) (hf : Bounded F H lF) :
    Bounded (4*Q+3*F+E) H (fullScript L M u s w T lE lF) := by sorry

theorem mixed_bound {HE HF : ℝ} (ht : ∀ a ∈ changes L M u s w, Bounded Q H (T a))
    (he : Bounded E HE lE) (hf : Bounded F HF lF) :
    Bounded (4*Q+3*F+E) (max H (max HE HF)) (fullScript L M u s w T lE lF) := by sorry

theorem billed_physical (A B : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {lib : Library} {T : Change → List ℕ} {lE lF : List ℕ}
      {L M u s w : ℕ} {g E : ℝ} {G : Change → ℝ},
    ∀ h : Input L M u s w, ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) →
    7 ≤ (L:ℝ) → 840+5*B+(A+1) ≤ (L:ℝ) →
    BilledSupply lib L M u s w G (tolerance A L) T →
    (∀ hp : 1 ≤ rows L u s,
      Encoder lib M (rows L u s) (width M u w) hp E (tolerance A L) lE) →
    Fourier lib (boundary L M u w) w g (tolerance A L/80) lF →
    Extend (Under lib) M (retained L u) (2*delta L u) (s-u) w
      (dimensions h).2.2.2.1 (dimensions h).2.2.2.2
      (cost L M u s w G E g C c) (Real.exp (-A*L)) (fullScript L M u s w T lE lF) := by sorry

theorem ledger_5_5 (A B : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {lib : Library} {L M u s w Q F G V W : ℕ}
      {g E HE HF : ℝ} {lE lF : List ℕ}, ∀ h : Input L M u s w,
    ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) → 7 ≤ (L:ℝ) → 840+5*B+(A+1) ≤ (L:ℝ) →
    Units lib L M u s w Q F G (tolerance A L) →
    Bounded V HE lE →
    (∀ hp : 1 ≤ rows L u s,
      Encoder lib M (rows L u s) (width M u w) hp E (tolerance A L) lE) →
    Bounded W HF lF →
    Fourier lib (boundary L M u w) w g (tolerance A L/80) lF →
    ∃ T, (∀ a ∈ changes L M u s w, Bounded F (peak M (s+w) G) (T a)) ∧
      Checked lib M (retained L u) (2*delta L u) (s-u) w
        (dimensions h).2.2.2.1 (dimensions h).2.2.2.2
        (cost L M u s w (fun _ => Q) E g C c) (Real.exp (-A*L))
        (fullScript L M u s w T lE lF) (4*F+3*W+V) (max (peak M (s+w) G) (max HE HF)) := by sorry

end FourierSchur.RowRecursionLedger

end
end

-- Row Recursion Ledger Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Choose the power and coefficient in the ordinary price before the
precision exponent changes along a recursion path. The scaling affects
only the construction of the narrow decoder and leaves the geometric
cut and every tensor call in the original order. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionLedger
open Model NandCompiler AppendInsert QueryPhysical
open RecursionNode (precision_grow precision_cost)
open RowHalvingScale (Shift Extend TracedMove)
open RectEncoder (Label input output)
open RowCut (Words)
open CutWidth (cutoff)
open RowRecursionBoundary (packed decoded price)
open RowRecursion (linearPrice totalPrice clean_flag eight_errors packed_norm)

theorem rectangle_uniform (B : ℝ) (hb : 0 ≤ B) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {A : ℝ}, 1 ≤ A →
    ∀ {lib : Library} {l : List ℕ} {N d v : ℕ} {L g : ℝ}, N = d*v → ∀ hd : 2 ≤ d, 1 ≤ v →
    1 ≤ L → A ≤ L → (N:ℝ) ≤ Real.exp (B*L) →
    Fourier lib N v g (Real.exp (-(A*L))/80) l →
      TracedMove lib (fun q : Label N d v => ket (input q)) (output (by omega))
        (3*g+C*N*L^c) (Real.exp (-(A*L))) (triple l) := by sorry

theorem projected_uniform (B : ℝ) (hb : 0 ≤ B) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {A : ℝ}, 1 ≤ A →
    ∀ {lib : Library} {l lF : List ℕ} {M d v w : ℕ} {L g t G δ : ℝ},
    ∀ hd : 2 ≤ d, 1 ≤ v → v ≤ w →
    1 ≤ L → A ≤ L → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) → 0 ≤ δ →
    Shift lib M d v (by omega) t G δ l →
    Fourier lib (d*v) w g (Real.exp (-(A*L))/80) lF →
    ∀ {r h W : ℕ},
      TracedMove lib (packed (M:=M) (r:=r) (h:=h) (w:=W) (by omega : 1 ≤ d) t v)
        (decoded t v) (G + (price M (d*v) d + (3*g+C*(d*v:ℕ)*L^c)))
        (δ + Real.exp (-(A*L))) (l.reverse ++ (triple lF).reverse) := by sorry

theorem recursive_uniform (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {A : ℝ}, 1 ≤ A →
    ∀ {lib : Library} {l₁ l₂ l₃ l₄ lE lF : List ℕ} {M r Δ h w : ℕ} {L g G₁ G₂ G₃ G₄ E η : ℝ},
    7 ≤ L → (M:ℝ) ≤ Real.exp (B*L) → 840+5*B+(A+1) ≤ L →
    ∀ hΔ : 1 ≤ Δ, 8*Δ ≤ r+2*Δ → r+(2*Δ+h) ≤ 2*M →
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let δ := Real.exp (-((A+1)*L))
    1 ≤ v → v ≤ w → 2*Δ*v ≤ M →
    Shift lib M (r+2*Δ) w (by omega) t G₁ δ l₁ →
    Shift lib M (2*Δ) v (by omega) t G₂ δ l₂ →
    Shift lib M (2*Δ+h) v (by omega) t G₃ δ l₃ →
    Shift lib M (r+(2*Δ+h)) w (by omega) t G₄ δ l₄ →
    0 ≤ η → Encoder lib M (2*Δ+h) v (by omega) E η lE →
    Fourier lib (2*Δ*v) w g (δ/80) lF →
    Extend lib M r (2*Δ) h w (by omega) (by omega)
      (linearPrice M (2*Δ) h v G₁ G₂ G₃ G₄ E g C L c) (η + Real.exp (-A*L))
      (chain l₁ l₂ l₃ l₄ lE lF) ∧
    (η ≤ δ → Extend (Under lib) M r (2*Δ) h w (by omega) (by omega)
      (totalPrice M (2*Δ) h v G₁ G₂ G₃ G₄ E g C L c) (Real.exp (-A*L))
      (chain l₁ l₂ l₃ l₄ lE lF)) := by sorry

end FourierSchur.RowRecursionLedger

end
end

-- Small Uniform Chronology Keep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Locality rules for packed arrays and the accumulating report interval -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SparseLookup (Arr Table)
variable {a b c w r : ℕ} {v u₀ y : ℕ → Bool}

theorem wordAt_inside (b : ℕ) (i : Fin m) (j : ℕ) (hj : j < w) :
    b ≤ wordAt b w i.val j ∧ wordAt b w i.val j < b+m*w := by sorry

theorem keeps_table {x : Table w k} (h : Keeps b r v u₀) (ha : a+tableSpan k w ≤ b)
    (hx : TableAt v a x) : TableAt u₀ a x := by sorry

theorem keeps_blank (h : Keeps b r v u₀) (hc : b+r ≤ c) (hz : Blank v c t) :
    Blank u₀ c t := by sorry

theorem keeps_after (h : Keeps b r v u₀) (hc : b+r ≤ c) (hz : Blank v c t) :
    Blank u₀ c t := by sorry

theorem toggle_prior {x : Arr w m} (h : Toggled b x v u₀)
    (h₁ : Keeps c t v y) (hc : b+m*w ≤ c) :
    ∀ i : Fin m, ∀ j < w, u₀ (wordAt b w i.val j) =
      (y (wordAt b w i.val j) ^^ (x i).val.testBit j) := by sorry

def RowChanges (b r : ℕ) (x : Fin k → Arr w m) (v u : ℕ → Bool) :=
  (∀ j : Fin k, j.val < r → ∀ i : Fin m, ∀ l < w,
    u (wordAt (b+j.val*(m*w)) w i.val l) =
      (v (wordAt (b+j.val*(m*w)) w i.val l) ^^ (x j i).val.testBit l)) ∧
  Keeps b (r*(m*w)) v u

theorem row_initial (b : ℕ) (x : Fin k → Arr w m) (v : ℕ → Bool) : RowChanges b 0 x v v := by sorry

theorem row_next {x : Fin k → Arr w m} (h : RowChanges b r x v u₀)
    (hr : r < k) (hp : Toggled (b+r*(m*w)) (x ⟨r,hr⟩) u₀ y) :
    RowChanges b (r+1) x v y := by sorry

theorem row_filled {x : Fin k → Arr w m} (h : RowChanges b k x v u₀)
    (hz : Blank v b (inputSpan k m w)) :
    ∀ j : Fin k, WordsAt u₀ (b+j.val*(m*w)) (x j) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Halving Paid Weighted
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Arbitrary device prices, including prices depending on the exact
dyadic bucket. The weight of all recursive subcalls is the sum of the
weights of their actual lists, with multiplicity three. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open RowRecursionLedger (chain triple)
open RecursionNode (Weighted)
open QueryPhysical Model
variable {L M r v J S n m : ℕ} {H B δ : ℝ} {lib : Library}
  {X : Type} {x : X → Space n} {y : X → Space m} {w : ℕ → ℝ}
  {T : Call → List ℕ} {l l' : List ℕ}

theorem emit_sum (c : List Call) (w : ℕ → ℝ) (T : Call → List ℕ) :
    ((c.flatMap (emit T)).map w).sum = ((c.flatMap T).map w).sum := by sorry

theorem nested_sum (h : Input L M r v) (w : ℕ → ℝ) (J : ℕ) (T : Call → List ℕ)
    (l l' : List ℕ) :
    ((fullbook L M r v J T l l').map w).sum =
      (((calls L M r v J).flatMap T).map w).sum + 3*((l.map w).sum + (l'.map w).sum) := by sorry

theorem Certificate.weighted (h : Certificate lib x y B δ S H l) (hw : Weighted lib w) :
    RoutedBoth x y (B+(l.map w).sum) δ := by sorry

theorem Certificate.nested_weight (h : Input L M r v)
    (hc : Certificate lib x y B δ S H (fullbook L M r v J T l l'))
    (hw : Weighted lib w) :
    RoutedBoth x y (B + (((calls L M r v J).flatMap T).map w).sum +
      3*((l.map w).sum + (l'.map w).sum)) δ := by sorry

open RowRecursionPrice (delta width changes)

theorem split_history (h : Input L M r v) (J : ℕ) (T : Call → List ℕ) (l l' : List ℕ) :
    ∃ before after : List Call, calls L M r v J = before ++ after ∧
      before.length = 2*J+2 ∧ after.length = 2 ∧
      fullbook L M r v J T l l' = before.flatMap (emit T) ++
        (triple l).reverse ++ triple l' ++ after.flatMap (emit T) := by sorry

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Paid Whole
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.3 with the shared length clock and both recursive
Fourier circuits charged on the actual gate list. All four terminal
and both per-iteration changes use the same power of L. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open RowHalvingPrint (explicitJ decode)
open RowRecursionPrice (boundary)
open RowRecursionLedger (Fourier)
open InitLaunch (Domain)
open InitSchedule (size)
open InitCapacity (factor)
open QueryPhysical (Library)
open RowHalving (permutation)
open QueryPulseThreshold (threshold)

theorem assemble : ∃ B₀ : ℝ, 0 < B₀ ∧
    ∀ {L M r v J b t : ℕ} {lib : Library} {A B : ℝ},
    Input L M r v → ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    4 ≤ L → B+2 ≤ (L:ℝ) → A+1+1+1 ≤ (L:ℝ) →
    16*(factor A B + 1) ≤ (L:ℝ) → (b:ℝ)+1 ≤ factor A B * L →
    size (base L r) J + M ≤ 2^b →
    threshold (1+4+6) 1 10 ≤ L^2 → B₀ ≤ ((L^2:ℕ):ℝ) → 2 ≤ t →
    (∀ a ∈ calls L M r v J, Slots lib L t a) →
    ∃ T, Compiled lib L M r v J (M*polynomial L t) (M*polynomial L t)
      (((M:ℝ)/r)*polynomial L t) (allot A L) T := by sorry

abbrev localWork (L M t : ℕ) := M * L^2 * polynomial L t

theorem physical_shared (A : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K C B₀ : ℝ, ∃ e c : ℕ, ∀ {lib : Library} {L M r v t : ℕ},
    ∀ h : Input L M r v, ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    16*(factor A B + 1) ≤ (L:ℝ) → 840+5*B+((A:ℝ)+1+1+1) ≤ (L:ℝ) →
    threshold (1+4+6) 1 10 ≤ L^2 → B₀ ≤ ((L^2:ℕ):ℝ) → 2 ≤ t →
    let J := explicitJ L M r A
    let codes := printed L M r v A
    codes.length = 2*J+4 ∧ codes.map decode = calls L M r v J ∧
    (fourier L M r v).length = 6 ∧
    (∀ a ∈ fourier L M r v, 1 ≤ a.1 ∧ a.1 ≤ M ∧ a.2 = v) ∧
    L^5 * ((fourier L M r v).map Prod.fst).sum ≤ 90*M ∧
    ((∀ a ∈ calls L M r v J, Slots lib L t a) →
    ∃ T, Compiled lib L M r v J (M*polynomial L t) (M*polynomial L t)
      (((M:ℝ)/r)*polynomial L t) (allot A L) T ∧
    ∀ {Y Z : ℕ} {U g g' : ℝ} {l l' : List ℕ},
      Fourier lib (rect L M r v) v g (allot A L / 80) l →
      Fourier lib (boundary L M r v) v g' (allot A L / 80) l' →
      Bounded Y U l → Bounded Z U l' →
      Certificate lib (fun x : Domain M r v => InitWires.src x.val)
        (permutation (data h).2.2.1)
        (localWork L M t + 3*(g+g') + extra M L A B K C e c)
        (Real.exp (-(A:ℝ)*L)) (localWork L M t + (3*Y+3*Z))
        (max (((M:ℝ)/r)*polynomial L t) U) (fullbook L M r v J T l l')) := by sorry

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Paid Universal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The coefficient and degree of the permutation circuit are chosen
before the depth-dependent accuracy. All synthesis scales are ≤ L²,
including the two encoders in the inverse extension. -/
set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open RowRecursionPrice (delta retained boundary width)
open RowRecursionLedger (Fourier triple Encoder)
open RowHalving (loss)
open QueryPhysical (Library)

theorem nested_uniform (B : ℝ) (hB : 0 ≤ B) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {A : ℝ}, 0 ≤ A → ∀ {lib : Library} {L M r v J Q F : ℕ}
      {g g' H : ℝ} {l l' : List ℕ} {T : Call → List ℕ},
      ∀ h : Input L M r v, ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
      7 ≤ (L:ℝ) → 840+5*B+(A+1+1+1) ≤ (L:ℝ) →
      Compiled lib L M r v J Q F H (allot A L) T →
      Fourier lib (rect L M r v) v g (allot A L / 80) l →
      Fourier lib (boundary L M r v) v g' (allot A L / 80) l' →
      Extend lib M (retained L r) (2*delta L r) (delta L r) v
        (by have := (data h).2.2.2.2.2.1; omega)
        (by have := (data h).2.2.2.2.2.1; omega)
        (RowHalvingPaid.endCost L M r v Q g g' K C e c) (loss (A+1) L) (nested L M r v T l l') := by sorry

end FourierSchur.RowHalvingPaid
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open RowHalvingPrint (explicitJ explicitJ_eq callCode_eq decode)
open RowRecursionPrice (boundary)
open RowRecursionLedger (Fourier)
open InitLaunch (Domain)
open InitCapacity (factor)
open QueryPhysical (Library)
open RowHalving (permutation)
open QueryPulseThreshold (threshold)

theorem universal (B : ℝ) (hB : 0 ≤ B) :
    ∃ K C B₀ : ℝ, ∃ e c : ℕ, ∀ {A : ℕ} {lib : Library} {L M r v t : ℕ},
    ∀ h : Input L M r v, ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    16*(factor A B + 1) ≤ (L:ℝ) → 840+5*B+((A:ℝ)+1+1+1) ≤ (L:ℝ) →
    threshold (1+4+6) 1 10 ≤ L^2 → B₀ ≤ ((L^2:ℕ):ℝ) → 2 ≤ t →
    let J := explicitJ L M r A
    let codes := printed L M r v A
    codes.length = 2*J+4 ∧ codes.map decode = calls L M r v J ∧
    (fourier L M r v).length = 6 ∧
    (∀ a ∈ fourier L M r v, 1 ≤ a.1 ∧ a.1 ≤ M ∧ a.2 = v) ∧
    L^5 * ((fourier L M r v).map Prod.fst).sum ≤ 90*M ∧
    ((∀ a ∈ calls L M r v J, Slots lib L t a) →
    ∃ T, Compiled lib L M r v J (M*polynomial L t) (M*polynomial L t)
      (((M:ℝ)/r)*polynomial L t) (allot A L) T ∧
    ∀ {Y Z : ℕ} {U g g' : ℝ} {l l' : List ℕ},
      Fourier lib (rect L M r v) v g (allot A L / 80) l →
      Fourier lib (boundary L M r v) v g' (allot A L / 80) l' →
      Bounded Y U l → Bounded Z U l' →
      Certificate lib (fun x : Domain M r v => InitWires.src x.val)
        (permutation (data h).2.2.1)
        ((M * L^2 * polynomial L t:ℕ) + 3*(g+g') + extra M L A B K C e c)
        (Real.exp (-(A:ℝ)*L)) ((M * L^2 * polynomial L t:ℕ) + (3*Y+3*Z))
        (max (((M:ℝ)/r)*polynomial L t) U) (fullbook L M r v J T l l')) := by sorry

end FourierSchur.RowHalvingPaid

end
end

-- Small Uniform Chronology Query Area
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Disjoint intervals for a table, the lookup outputs and both passes of the shared scratch space -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallRows (scratch)
open SmallValid (blocks spanSize)
open SparseLookup (Arr)
variable {a b c w j : ℕ}

def QueryArea (N a b c k w m : ℕ) := 0 < k ∧ 0 < m ∧ 0 < w ∧ spanSize k+m ≤ 8*2^w ∧
  (a+tableSpan k w ≤ b ∨ b+m*w ≤ a) ∧ a+tableSpan k w ≤ c ∧ b+m*w ≤ c ∧
  c+scratch k w m ≤ N ∧ 3 ≤ N

def stageStart (c k w m : ℕ) := c+inputSpan (blocks k) m w
def cappedRow (k j : ℕ) := min j (blocks k-1)
def reportStart (c k w m j : ℕ) := c+cappedRow k j*(m*w)

theorem capped_eq (hj : j < blocks k) : cappedRow k j = j := by sorry

theorem capped_lt (k j : ℕ) : cappedRow k j < blocks k := by sorry

theorem report_start_le (c k w m j : ℕ) :
    reportStart c k w m j+m*w ≤ stageStart c k w m := by sorry

theorem report_window (h : QueryArea N a b c k w m) (j : ℕ) :
    Windows N a (tableSpan k w) (reportStart c k w m j) (m*w)
      (stageStart c k w m) (lookupSteps k w m) := by sorry

theorem reduce_window (h : QueryArea N a b c k w m) :
    Windows N c (inputSpan (blocks k) m w) b (m*w)
      (stageStart c k w m) (reduceCost (blocks k) m w) := by sorry

def chunkGate (h : QueryArea N a b c k w m) (Q : ℕ → ℕ) (j : ℕ) :=
  reportEmit h.1 (cappedRow k j) Q (report_window h j)
def firstGates (h : QueryArea N a b c k w m) (Q : ℕ → ℕ) :=
  (List.range (blocks k)).flatMap (chunkGate h Q)
def chunkQuery (h : QueryArea N a b c k w m) (Q : ℕ → ℕ) :=
  firstGates h Q ++ reduceEmit (reduce_window h) ++ firstGates h Q

theorem row_zeroed {x : Fin k → Arr w m} {v y : ℕ → Bool}
    (h : RowChanges c k x v y) (hx : ∀ j : Fin k, WordsAt v (c+j.val*(m*w)) (x j)) :
    Blank y c (inputSpan k m w) := by sorry

end FourierSchur.SmallUniform

end
end

-- Permutation Network Device
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A bill indexed by the *actual address* of each gate list. Index 0 is
the narrow rectangle, 1 the boundary, k+2 the circuit returned by T at k.
A device call in this bill cannot be replaced by an existentially selected
circuit of equal cost. The guard and layout closures are those of the
physical suffix compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace FourierSchur.PermutationNetwork
open Model QueryPhysical GateBounds
open RecursionNode (Weighted)
open RowRecursionLedger (Under Fourier)
open RowHalvingScale (Call Input calls)
open RowHalvingPaid (fullbook Certificate)
abbrev Device := Σ k, Circuit k
abbrev Driver := ℕ → Device

def devices (T : Driver) (x y : Device) : Driver
  | 0 => x
  | 1 => y
  | k+2 => T k

def raw (P : Driver) : Library :=
  fun n k c => (⟨n,c⟩ : Device) = P k

def charge (P : Driver) (k : ℕ) : ℝ := 22*((P k).2.length:ℝ)

theorem raw_weighted (P : Driver) : Weighted (Under (raw P)) (charge P) := by sorry

/-- This is a premise about a specified narrow device, including its ancillas. -/
def Child (v : Device) (n w : ℕ) (η : ℝ) : Prop :=
  let T := narrow Main.data n w
  ∃ a : ℕ, ∃ c : Circuit (T.wires+a), (⟨_,c⟩ : Device) = v ∧
    ∀ x y, T.valid x y → ‖x‖ = 1 →
      ‖run c (clean T.wires a x) - clean T.wires a y‖ ≤ η

theorem Child.bill {P : Driver} {k n w : ℕ} {η : ℝ} (h : Child (P k) n w η) :
    Fourier (raw P) n w 0 η [k] := by sorry

theorem child_of_has {n w : ℕ} {η g : ℝ}
    (h : (narrow Main.data n w).has g η) :
    ∃ v : Device, Child v n w η ∧ (v.2.length:ℝ) ≤ g := by sorry

def slots (f : Call → ℕ) (a : Call) := [f a+2]

def actualCost (T : Driver) (x y : Device) (f : Call → ℕ) (as : List Call) : ℝ :=
  22*(as.map (fun a => ((T (f a)).2.length:ℝ))).sum +
    66*((x.2.length:ℝ)+y.2.length)

theorem price_exact {L M r v : ℕ} (h : Input L M r v) (J : ℕ)
    (T : Driver) (x y : Device) (f : Call → ℕ) :
    ((fullbook L M r v J (slots f) [0] [1]).map (charge (devices T x y))).sum =
      actualCost T x y f (calls L M r v J) := by sorry

/-- The two applications, their two literal device bills and the physical
price use the same circuit witness, including its clean workspace. -/
def Executed {X : Type} {n m : ℕ} (P : Driver) (x : X → Space n) (y : X → Space m)
    (B δ : ℝ) (w : List ℕ) (price : ℝ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, ∃ g : ℕ, (g:ℝ) ≤ B ∧
    Billed (Extended (Under (raw P))) c g w ∧
    Billed (Extended (Under (raw P))) (dagger c) g w.reverse ∧
    (c.length:ℝ) ≤ B + price ∧ ((dagger c).length:ℝ) ≤ B + price ∧
    ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ ∧
      ‖run (dagger c) (ReachPad hm (y i)) - ReachPad hn (x i)‖ ≤ δ

theorem executed {X : Type} {n m : ℕ} {P : Driver} {x : X → Space n} {y : X → Space m}
    {B δ H price : ℝ} {S : ℕ} {w : List ℕ}
    (h : Certificate (Under (raw P)) x y B δ S H w)
    (hp : (w.map (charge P)).sum = price) : Executed P x y B δ w price := by sorry

end FourierSchur.PermutationNetwork

end
end

-- Small Uniform Chronology Query Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact recovery of the table and the shared workspace after aggregation -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (blocks)
open SmallRows (reports scratch query)
open SparseLookup (Arr Table)
open NandCompiler (ket)
variable {a b c w : ℕ} {x : Table w k} {q : Arr w m} {Q : ℕ → ℕ}
variable {h : QueryArea N a b c k w m}

theorem chunk_run (h : QueryArea N a b c k w m) (j : Fin (blocks k))
    (hq : ∀ i : Fin m, Q i.val = (q i).val)
    (s : Bits N) (hz : Blank (observe s) (stageStart c k w m) (lookupSteps k w m))
    (hx : TableAt (observe s) a x) :
    ∃ y, run (chunkGate h Q j.val) (ket s) = ket y ∧
      Toggled (c+j.val*(m*w)) (reports h.1 x q j) (observe s) (observe y) := by sorry

theorem first_run (h : QueryArea N a b c k w m) (hq : ∀ i : Fin m, Q i.val = (q i).val)
    (s : Bits N) (hz : Blank (observe s) (stageStart c k w m) (lookupSteps k w m))
    (hx : TableAt (observe s) a x) (r : ℕ) (hr : r ≤ blocks k) :
    ∃ y, run ((List.range r).flatMap (chunkGate h Q)) (ket s) = ket y ∧
      RowChanges c r (reports h.1 x q) (observe s) (observe y) := by sorry

theorem area_clear (h : QueryArea N a b c k w m) {s : Bits N}
    (hz : Blank (observe s) c (scratch k w m)) :
    Blank (observe s) c (inputSpan (blocks k) m w) ∧
    Blank (observe s) (stageStart c k w m) (lookupSteps k w m) ∧
    Blank (observe s) (stageStart c k w m) (reduceCost (blocks k) m w) := by sorry

theorem keeps_restored {v x y z : ℕ → Bool} {t : ℕ}
    (hb : b+m*w ≤ c) (hv : Blank v c t) (hz : Blank z c t)
    (hx : Keeps c t v x) (hh : Keeps b (m*w) x y) (hy : Keeps c t y z) :
    Keeps b (m*w) v z := by sorry

theorem chunkQuery_run (h : QueryArea N a b c k w m)
    (hq : ∀ i : Fin m, Q i.val = (q i).val) (s : Bits N)
    (hx : TableAt (observe s) a x) (hz : Blank (observe s) c (scratch k w m)) :
    ∃ y, run (chunkQuery h Q) (ket s) = ket y ∧
      Toggled b (query h.1 q x) (observe s) (observe y) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Query Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Generation and original cost bounds for the reversible chunked row lookup -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (blocks)
open SmallRows (firstPass secondPass price)
variable {a b c w : ℕ}

theorem chunkGate_fee (h : QueryArea N a b c k w m) (Q : ℕ → ℕ) (j : ℕ) :
    1 ≤ (chunkGate h Q j).length ∧
    (chunkGate h Q j).length ≤ 192*firstPass k w m+m*w := by sorry

theorem chunk_range_fee (h : QueryArea N a b c k w m) (Q : ℕ → ℕ) (r : ℕ) :
    r ≤ ((List.range r).flatMap (chunkGate h Q)).length ∧
    ((List.range r).flatMap (chunkGate h Q)).length ≤ r*(192*firstPass k w m+m*w) := by sorry

theorem query_fee (h : QueryArea N a b c k w m) (Q : ℕ → ℕ) :
    (chunkQuery h Q).length ≤ price k w m := by sorry

variable {A B C W L D F : ℕ → ℕ} {Q : ℕ → ℕ → ℕ}
theorem stageStart_fast (hc : Fast C) (hl : Fast L) (hd : Fast D) (hf : Fast F) :
    Fast (fun q => stageStart (C q) (L q) (F q) (D q)) := by sorry

theorem firstGates_print (hw : Fast W) (ha : Fast A) (hc : Fast C)
    (hl : Fast L) (hd : Fast D) (hf : Fast F) (hq : BinaryKeys Q)
    (h : ∀ q, QueryArea (W q) (A q) (B q) (C q) (L q) (F q) (D q)) :
    Uniform parameters W (fun q => firstGates (h q) (Q q)) := by sorry

theorem query_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C)
    (hl : Fast L) (hd : Fast D) (hf : Fast F) (hq : BinaryKeys Q)
    (h : ∀ q, QueryArea (W q) (A q) (B q) (C q) (L q) (F q) (D q)) :
    Uniform parameters W (fun q => chunkQuery (h q) (Q q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Row Keys
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The rank and grouped-row queries have fixed binary descriptions even at a repeated boundary cell -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open LabelConversion (idx idx_val digits)
open SmallValid (spanSize blocks chunks)
open SmallRows (scratch keys group query reports)
open SmallCornersBits (cap)
open SparseLookup (Arr Table)
open NandCompiler (ket)

def keyCount (b : Bool) (k : ℕ) := if b then cap k else spanSize k
def keyNumbers (b : Bool) (k j i : ℕ) := if b then i else partCell k (cappedRow k j) i
def keyList (hk : 0 < k) (j : ℕ) : (b : Bool) → Arr (digits k) (keyCount b k)
  | true => keys k
  | false => group hk ⟨cappedRow k j,capped_lt k j⟩

theorem keys_at (hk : 0 < k) (j : ℕ) (b : Bool) (i : Fin (keyCount b k)) :
    keyNumbers b k j i.val = (keyList hk j b i).val := by sorry

theorem keyCount_pos (b : Bool) (k : ℕ) : 0 < keyCount b k := by sorry

theorem digits_pos (hk : 0 < k) : 0 < digits k := by sorry

theorem keyBound (hk : 0 < k) (b : Bool) :
    spanSize k+keyCount b k ≤ 8*2^digits k := by sorry

def rowDest (k : ℕ) := tableSpan k (digits k)
def rowStage (b : Bool) (k : ℕ) := rowDest k+keyCount b k*digits k
def rowSpace (b : Bool) (k : ℕ) := rowStage b k + scratch k (digits k) (keyCount b k)
theorem rowArea (b : Bool) (hk : 0 < k) :
    QueryArea (rowSpace b k) 0 (rowDest k) (rowStage b k) k (digits k) (keyCount b k) := by sorry

def rowGate (b : Bool) (hk : 0 < k) (j : ℕ) :=
  chunkQuery (rowArea b hk) (keyNumbers b k j)

theorem rowGate_run (b : Bool) (hk : 0 < k) (j : ℕ) {x : Table (digits k) k}
    (s : Bits (rowSpace b k)) (hx : TableAt (observe s) 0 x)
    (hz : Blank (observe s) (rowStage b k) (scratch k (digits k) (keyCount b k))) :
    ∃ y, run (rowGate b hk j) (ket s) = ket y ∧
      Toggled (rowDest k) (query hk (keyList hk j b) x) (observe s) (observe y) := by sorry

theorem keyCount_fast (b : Bool) : Fast (keyCount b) := by sorry

theorem keyNumbers_fast (b : Bool) {L J : ℕ → ℕ} (hl : Fast L) (hj : Fast J) :
    BinaryKeys (fun q => keyNumbers b (L q) (J q)) := by sorry

theorem rowDest_fast : Fast rowDest := by sorry

theorem rowStage_fast (b : Bool) : Fast (rowStage b) := by sorry

theorem rowSpace_fast (b : Bool) : Fast (rowSpace b) := by sorry

theorem rowGate_uniform (b : Bool) {L J : ℕ → ℕ} (hl : Fast L) (hj : Fast J) (hk : ∀ q, 0 < L q) :
    Uniform parameters (fun q => rowSpace b (L q)) (fun q => rowGate b (hk q) (J q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Rank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A drop comparator and conditional increment compute every rank of a row profile -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallRows (Profile dropAt ranks readRow)
open LabelConversion (digits Index idx idx_val)
variable {v : ℕ → Bool} {x : Profile k}

def profileSpan (k : ℕ) := k*digits k
def rowPort (k i : ℕ) := if i < k then wordAt 0 (digits k) i else fixedWord (profileSpan k) 0
def rankSize (w : ℕ) := 1+7*w + (incrementCost w+4*w)
def rankBase (k i : ℕ) := profileSpan k+2+rankSize (digits k)*i
def dropFlag (k i : ℕ) := rankBase k i+7*digits k
def nextRank (k i : ℕ) := rankBase k i+(1+7*digits k)
def rankMove (k i : ℕ) := nextRank k i+incrementCost (digits k)
def rankWord (k i : ℕ) :=
  if i = 0 then fixedWord (profileSpan k) 0 else moved (rankMove k (i-1))
def rankBody (k i : ℕ) :=
  let w := digits k
  concatAt (1+7*w) (compareRows (rankBase k i) (rowPort k (i+1)) (rowPort k i))
    (concatAt (incrementCost w) (incrementRows (nextRank k i) (rankWord k i))
      (moveRows (rankMove k i) (dropFlag k i) (incrementAddr (nextRank k i)) (rankWord k i)))
def rankCost (k : ℕ) := 2+rankSize (digits k)*k
def rankRows (k : ℕ) := concatAt 2 firstPair (tile (rankSize (digits k)) (rankBody k))

theorem rowPort_ready (k i : ℕ) : Accepts (profileSpan k+2) (digits k) (rowPort k i) := by sorry

theorem rowPort_read (h : WordsAt v 0 x) (hz : FixedPair v (profileSpan k)) (i : ℕ) :
    Encodes v (digits k) (rowPort k i) (readRow x i).val := by sorry

theorem rank_next (k i : ℕ) : rankBase k (i+1) = rankMove k i+4*digits k := by sorry

theorem rank_before (k i : ℕ) : Accepts (rankBase k i) (digits k) (rankWord k i) := by sorry

theorem rank_safe (k : ℕ) : Live (profileSpan k) (rankCost k) (rankRows k) := by sorry

theorem rank_part (h : Runs (profileSpan k) (rankCost k) (rankRows k) v) (i : ℕ) (hi : i < k) :
    Runs (rankBase k i) (rankSize (digits k)) (rankBody k i) v := by sorry

theorem drop_action (hx : WordsAt v 0 x) (h : Runs (profileSpan k) (rankCost k) (rankRows k) v)
    (i : ℕ) (hi : i < k) : v (dropFlag k i) = dropAt x i := by sorry

theorem ranks_step (i : ℕ) (hi : i < k) :
    (ranks x (i+1)).val =
      if dropAt x i then (SmallValid.incr (ranks x i)).val else (ranks x i).val := by sorry

theorem ranks_action (hx : WordsAt v 0 x) (h : Runs (profileSpan k) (rankCost k) (rankRows k) v)
    (i : ℕ) (hi : i ≤ k) : Encodes v (digits k) (rankWord k i) (ranks x i).val := by sorry

end FourierSchur.SmallUniform

end
end
