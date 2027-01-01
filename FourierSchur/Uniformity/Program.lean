import FourierSchur.Interactions.NextTracePlan
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.Interactions.LedgerNarrow
import FourierSchur.Interactions.NextBandFinish
import FourierSchur.Recursion.RecursionNodeBatch
import FourierSchur.PulseGeneration.Flag
import FourierSchur.AlphabetCircuits.Generators
import FourierSchur.RowOperations.RowHalvingPaidAssembly

-- Small Uniform Chronology Program
section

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
    TableRows (fun q => testRows (l q) (e q) (d q)) := by
  intro i hi
  have hu := chunkAt_fast (subCols_fast.comp hl) he
  apply modeCases_fast (F:=fun q r => batchRows (labelBits (l q)) (subRows (l q)+1)
    (bits (l q)) r (blockPos false (l q) (e q) (chunkAt (subCols (l q)) (e q)).val)
    (blockPos true (l q) (e q) (d q)) (cellNumber (l q) (chunkAt (subCols (l q)) (e q)).val)
    (cellNumber (l q) (d q)) (i q)) he
  intro r
  exact batchRows_fast (labelBits_fast.comp hl) (succ_fast.comp (subRows_fast.comp hl))
    (index_fast.comp hl) r
    (fun {_} hj {_} hb => blockPos_fast false hl he hu hj hb)
    (fun {_} hj {_} hb => blockPos_fast true hl he hd hj hb)
    (fun {_} hj => cellNumber_fast hl hu hj) (fun {_} hj => cellNumber_fast hl hd hj) hi

theorem testCost_fast : Fast testCost := batchCost_fast (succ_fast.comp subRows_fast) index_fast
theorem testOut_fast (hl : Fast l) : TableBits (fun q => testOut (l q)) :=
  fun {_} hi => batchOut_fast (labelBits_fast.comp hl) (succ_fast.comp (subRows_fast.comp hl))
    (index_fast.comp hl) hi

def paddedRules : Scripts := fun k i j b =>
  if k = 0 then fixedStep false else
  if b < testCost k then testRows k i j b else fixedStep false
def paddedOut : Outputs := fun k _ _ b => if k = 0 then 0 else testOut k b

theorem padded_safe : ScriptSafe paddedRules paddedOut := by
  intro k i j
  by_cases hz : k = 0
  · constructor
    · intro b hb
      simp [paddedRules,hz,fixedStep,permitted]
    · intro b hb
      rw [paddedOut,if_pos hz]
      exact (pair_nonempty _ _).trans_le (Nat.le_add_left _ _)
  · have hk : 0 < k := Nat.pos_of_ne_zero hz
    constructor
    · intro b hb
      rw [paddedRules,if_neg hz]
      split
      · exact test_ready hk _ _ _ (by assumption)
      · simp [fixedStep,permitted]
    · intro b hb
      rw [paddedOut,if_neg hz]
      exact (test_before k b hb).trans_le (Nat.add_le_add_left (pair_allowance hk) _)

theorem padded_action : ScriptAnswer paddedRules paddedOut := by
  intro k hk i j z
  let x (b : ℕ) := if h : b < labelBits k then BitCircuit.code (A:=Raw k) z ⟨b,h⟩ else false
  obtain ⟨v,he,hr⟩ := execute (padded_safe k i j.val).1 x
  have hx : RawBits z v := by
    intro a
    rw [he _ a.isLt]
    simp [x,a.isLt]
  have ht : Runs (labelBits k) (testCost k) (testRows k i j.val) v := by
    intro b hb
    have ha := hr b (hb.trans_le (pair_allowance hk))
    rwa [paddedRules,if_neg hk.ne',if_pos hb] at ha
  exact ⟨v,hx,hr,fun l => by rw [paddedOut,if_neg hk.ne']; exact test_action hk hx i j ht l⟩

theorem padded_fast : BinaryRows paddedRules := by
  intro l e d i hl he hd hi
  exact fast_if_eq (z:=0) hl (fast_const _)
    (A2TM.choose (p:=fun q => i q < testCost (l q))
      (nat_lt.comp (hi.pair (testCost_fast.comp hl)))
      (testRows_fast hl he hd hi) (fast_const _))

theorem paddedOut_fast : BinaryRows paddedOut := by
  intro l e d i hl he hd hi
  exact fast_if_eq (z:=0) hl (fast_const _) (testOut_fast hl hi)

def rawPrograms := compileAll padded_safe
theorem raw_valid : ProgramsValid rawPrograms := compileAll_valid padded_safe padded_action
theorem raw_fast : ProgramsFast rawPrograms := compileAll_fast padded_safe padded_fast paddedOut_fast

def rawQueries := compilePairs rawPrograms
theorem raw_family : QueryValid rawQueries ∧ QueryGenerated rawQueries :=
  chronological_queries padded_safe padded_action padded_fast paddedOut_fast

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Path
section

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

theorem checker_machine : PathMachine (fun k => k) rawChecker := uniform_pathFrom raw_family.2
theorem checker_valid (hk : 0 < k) : PathValid k (rawChecker k) :=
  pathFrom_valid raw_family.1 hk

theorem rawSign_machine (b : Bool) :
    PathMachine (fun k => k) (rawSign b) :=
  uniform_reflect (T:=rawChecker) (w:=labelBits) (t:=pathRoom) b labelBits_fast pathRoom_fast checker_machine

theorem rawSign_dagger_machine (b : Bool) :
    PathMachine (fun k => k) (fun k => dagger (rawSign b k)) :=
  SmallReflectionTM.uniform_reflect_inverse (T:=rawChecker) (w:=labelBits) (t:=pathRoom)
    b labelBits_fast pathRoom_fast checker_machine

theorem rawSign_limit (b : Bool) (hk : 0 < k) : (rawSign b k).length ≤ 2*pathCost k+1 :=
  (reflect_length b (rawChecker k)).trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left _ (checker_valid hk).1) 1)

def CleanSign (n a : ℕ) (f : Bits n → Bool) (b : Bool) (T : Circuit (n+(1+a))) :=
  ∀ v : Space n, run T (clean n (1+a) v) = clean n (1+a) (phase f b v) ∧
    run (dagger T) (clean n (1+a) v) = clean n (1+a) (phase f b v)

theorem cleanSign_of_sets {f : Bits n → Bool} {T : Circuit (n+(1+t))}
    (b : Bool) (h : SmallReflectionTM.Sets f T) : CleanSign n t f b (reflect b T) :=
  fun v => ⟨reflect_run b h v,reflect_inverse_run b h v⟩

theorem rawSign_action (b : Bool) (hk : 0 < k) :
    CleanSign (labelBits k) (pathRoom k) (validLabel k) b (rawSign b k) :=
  cleanSign_of_sets b (checker_valid hk).2

theorem path_reflection (b : Bool) :
    PathMachine (fun k => k) (rawSign b) ∧
    PathMachine (fun k => k) (fun k => dagger (rawSign b k)) ∧
    ∀ k, 0 < k → (rawSign b k).length ≤ 2*pathCost k+1 ∧
      CleanSign (labelBits k) (pathRoom k) (validLabel k) b (rawSign b k) :=
  ⟨rawSign_machine b,rawSign_dagger_machine b,fun _ hk => ⟨rawSign_limit b hk,rawSign_action b hk⟩⟩

theorem checker_levels :
    PathMachine (fun z => level z.unpair.1 z.unpair.2)
      (fun z => rawChecker (level z.unpair.1 z.unpair.2)) ∧
    PathMachine (fun z => level z.unpair.1 z.unpair.2+1)
      (fun z => rawChecker (level z.unpair.1 z.unpair.2+1)) :=
  ⟨pathFrom_reindex raw_family.2 level_fast,pathFrom_reindex raw_family.2 (succ_fast.comp level_fast)⟩

def checkedLists (R : LocalLists) := compiledFamily R rawPrograms
theorem checked_correct {R : LocalLists} (h : LocalValid R) :
    Correct (checkedLists R) ∧ Bounds (checkedLists R) := by
  have hc := built_correct (runInputs_valid (routed_valid (withChecks_valid h raw_family.1)))
  exact ⟨hc,bounds hc⟩

theorem checked_uniform {R : LocalLists} (h : LocalValid R) (hp : LocalPrinted R) :
    Uniform parameters work (assemble (checkedLists R)) ∧
    Uniform parameters work (fun q => dagger (assemble (checkedLists R) q)) ∧
    Bounds (checkedLists R) :=
  compiledFamily_uniform h raw_valid hp raw_fast

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Windows
section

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
    Results n (s-1) t o := by
  unfold Results
  rw [Nat.sub_add_cancel h.1]
  exact he

def windowEmit (h : Windows N a n b s c t) (hr : Live n t r) (he : Accepts (n+t) s o) :=
  emitPlan (traceOf (lowerFlat hr (windowResults h he)) (windowBank h))

theorem window_cost (h : Windows N a n b s c t) (hr : Live n t r) (he : Accepts (n+t) s o) :
    s ≤ (windowEmit h hr he).length ∧ (windowEmit h hr he).length ≤ 12*t+s := by
  have hv := programFee (lowerFlat hr (windowResults h he)) (windowBank h)
  have hs := Nat.sub_add_cancel h.1
  unfold windowEmit
  change s-1+1 = s at hs
  omega

def observe (x : Bits N) (i : ℕ) := if hi : i < N then x ⟨i,hi⟩ else false
def Blank (v : ℕ → Bool) (a n : ℕ) := ∀ i < n, v (a+i) = false
def Keeps (b s : ℕ) (v u : ℕ → Bool) := ∀ i, (i < b ∨ b+s ≤ i) → u i = v i

theorem observe_at (x : Bits N) (i : Fin N) : observe x i.val = x i := dif_pos i.isLt

theorem window_run (h : Windows N a n b s c t) (hr : Live n t r) (he : Accepts (n+t) s o)
    (x : Bits N) (hz : Blank (observe x) c t) :
    ∃ v y, (∀ i < n, v i = observe x (a+i)) ∧ Runs n t r v ∧
      run (windowEmit h hr he) (ket x) = ket y ∧
      (∀ i < s, observe y (b+i) = (observe x (b+i) ^^ v (o i))) ∧
      Keeps b s (observe x) (observe y) := by
  obtain ⟨v,hv,hg⟩ := execute hr (fun i => observe x (a+i))
  have h₀ : ZeroOn (windowBank h).temp x := fun i =>
    (observe_at x ((windowBank h).temp i)).symm.trans (hz i.val i.isLt)
  obtain ⟨y,hy,hp,hf⟩ := traceOf_run (lowerFlat hr (windowResults h he)) (windowBank h) x h₀
  have hu : ∀ i : Fin n, (x ∘ (windowBank h).input) (id i) = v i.val :=
    fun i => (observe_at x ((windowBank h).input i)).symm.trans (hv _ i.isLt).symm
  have hs := (lower_chronology hr (windowResults h he) id).choose_spec.1 v _ hu hg
  refine ⟨v,y,hv,hg,hy,?_,?_⟩
  · intro i hi
    let j : Fin (s-1+1) := ⟨i,by omega⟩
    exact (observe_at y ((windowBank h).target j)).trans ((hp j).trans
      (congrArg₂ Bool.xor (observe_at x ((windowBank h).target j)).symm (hs j)))
  · intro i hi
    by_cases hh : i < N
    · rw [observe,observe,dif_pos hh,dif_pos hh]
      apply hf
      intro j h'
      have : b+j.val = i := congrArg Fin.val h'
      have := h.1
      omega
    · simp [observe,hh]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Readout
section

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
    LookupReady (n+2) w m k X Y (stamps n Q) :=
  ⟨⟨fun i hi => (h.1 i hi).weaken (Nat.le_add_right _ _),
    fun i hi => (h.2 i hi).weaken (Nat.le_add_right _ _)⟩,fun _ _ => fixedWord_safe _ _ _⟩

theorem static_safe (h : ReadyRows n w w m X Y) :
    Live n (staticCost m k w) (staticRows n m k w X Y Q) := by
  have hr := static_ready (k:=k) (Q:=Q) h
  apply concat_safe (firstPair_safe n)
  apply concat_safe (fetch_safe hr)
  apply tile_safe
  intro i hi
  have he := fetch_before hr
  exact move_safe ((he.2 i hi).weaken (Nat.le_add_right _ _))
    ((fixedWord_safe n 0 w).weaken ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    ((he.1 i hi).trans_le (Nat.le_add_right _ _))

theorem static_before (n m k w : ℕ) :
    Available (n+staticCost m k w) k w (staticBank n m k w) := by
  intro i hi
  refine (moved_before _ _).weaken ?_
  rw [staticOffset,staticCost,← Nat.add_assoc n 2,← Nat.add_assoc (n+2),
    Nat.add_assoc (n+2+_),← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

theorem static_action {x : Table w m} {q : Arr w k}
    (hx : RecordInputs v x X Y) (hq : ∀ i : Fin k, Q i.val = (q i).val)
    (h : Runs n (staticCost m k w) (staticRows n m k w X Y Q) v) (i : Fin k) :
    Encodes v w (staticBank n m k w i.val) (answer x q i).val := by
  obtain ⟨hz,he⟩ := concat_run h
  obtain ⟨hf,hg⟩ := concat_run he
  have hr : LookupRead v x q X Y (stamps n Q) := by
    refine ⟨hx,?_⟩
    intro j
    rw [stamps,hq]
    exact fixedWord_run (firstPair_run hz) _ _
  have hp := fetch_action hr hf i
  have ht := move_result (tile_run hg _ i.isLt) hp.2 (fixedWord_run (firstPair_run hz) 0 w)
  rw [hp.1] at ht
  unfold answer
  dsimp only
  split <;> rename_i ha
  · rw [if_pos ha] at ht
    exact ht
  · rw [if_neg ha] at ht
    exact ht

variable {l e d f : ℕ → ℕ} {B C : ℕ → DataBank} {A : ℕ → ℕ → ℕ}

theorem staticCost_fast (he : Fast e) (hd : Fast d) (hf : Fast f) :
    Fast (fun q => staticCost (e q) (d q) (f q)) :=
  nplus (fast_const 2) (nplus (fetchCost_fast he hd hf) (nprod (nprod (fast_const 4) hf) hd))

theorem staticOffset_fast (hl : Fast l) (he : Fast e) (hd : Fast d) (hf : Fast f) :
    Fast (fun q => staticOffset (l q) (e q) (d q) (f q)) :=
  nplus (nplus hl (fast_const 2)) (fetchCost_fast he hd hf)

theorem staticBank_fast (hl : Fast l) (he : Fast e) (hd : Fast d) (hf : Fast f) :
    BinaryBank (fun q => staticBank (l q) (e q) (d q) (f q)) :=
  fun {_} hi {_} hj => moved_fast (nplus (staticOffset_fast hl he hd hf)
    (nprod (nprod (fast_const 4) hf) hi)) hj

theorem staticRows_fast (hl : Fast l) (he : Fast e) (hd : Fast d) (hf : Fast f)
    (hb : BinaryBank B) (hc : BinaryBank C) (ha : TableBits A) :
    TableRows (fun q => staticRows (l q) (e q) (d q) (f q) (B q) (C q) (A q)) := by
  intro i hi
  have hz := nplus hl (fast_const 2)
  apply concat_fast (fast_const 2) firstPair_fast _ hi
  intro j hj
  apply concat_fast (fetchCost_fast he hd hf) (fetchRows_fast hz he hd hf hb hc (stamps_fast hl ha)) _ hj
  intro k hk
  apply tile_fast (nprod (fast_const 4) hf) hk
  intro a b ha' hb'
  exact move_fast (nplus (staticOffset_fast hl he hd hf) (nprod (nprod (fast_const 4) hf) ha'))
    (fetchFlag_fast hz he hd hf ha') (fetchBank_fast hz he hd hf hb hc (stamps_fast hl ha) ha')
    (fixedWord_fast hl (fast_const 0)) hb'

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Windows TM
section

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
      (fun i => windowView a n b c t i (r i)) (fun i => addressIn a n c (o i)) := by
  have hi (i : Fin n) : ((windowBank h).input (id i)).val = addressIn a n c i.val :=
    (if_pos i.isLt).symm
  have ht (i : Fin t) : ((windowBank h).temp i).val = addressIn a n c (n+i.val) := by
    rw [addressIn,if_neg (Nat.not_lt_of_ge (Nat.le_add_right _ _)),Nat.add_sub_cancel_left]
    rfl
  have hp := (lower_chronology hr (windowResults h he) id).choose_spec.2 N
    (windowBank h) (addressIn a n c) hi ht (idleTap h.2.2.2.2.2)
  refine ⟨?_,hp.2⟩
  intro i
  dsimp only [windowView]
  split
  · rename_i hi'
    have hv := hp.1 ⟨i,hi'⟩
    rw [← ht] at hv
    exact hv
  · rename_i hi'
    have hl := traceOf_count (lowerFlat hr (windowResults h he)) (windowBank h)
    rw [tapAt,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
    rfl

variable {l d e f g j u w : ℕ → ℕ} {z : ℕ → Step}
theorem addressIn_fast (hl : Fast l) (hd : Fast d) (hg : Fast g) (hj : Fast j) :
    Fast (fun q => addressIn (l q) (d q) (g q) (j q)) :=
  A2TM.choose (p:=fun q => j q < d q) (nat_lt.comp (hj.pair hd)) (nplus hl hj)
    (nplus hg (nat_sub.comp (hj.pair hd)))

theorem windowView_fast (hl : Fast l) (hd : Fast d) (he : Fast e) (hg : Fast g)
    (hu : Fast u) (hj : Fast j) (hz : Fast z) :
    Fast (fun q => windowView (l q) (d q) (e q) (g q) (u q) (j q) (z q)) := by
  have hx := addressIn_fast hl hd hg hz.snd.snd.fst
  have hy := addressIn_fast hl hd hg hz.snd.snd.snd
  have ha := nplus hg hj
  have hf := (nplus hg hu).pair (he.pair (ha.pair ((fast_const true).pair hz.snd.fst)))
  have hv := hx.pair (he.pair (ha.pair (fast_const (false,true))))
  have hn := hx.pair (hy.pair (ha.pair (fast_const (false,false))))
  exact A2TM.choose (p:=fun q => j q < u q) (nat_lt.comp (hj.pair hu))
    (hz.fst.branch hf (A2TM.choose (nat_eq.comp (hx.pair hy)) hv hn))
    (fast_const (0,1,2,true,false))

theorem uniform_issued (hw : Fast w) (hf : Fast f) (hu : Fast u)
    (big : ∀ q, 3 ≤ w q) (b : ∀ q, BankMap (d q) (f q) (u q) (w q))
    (p : ∀ q, Program (d q) (f q+1) (u q)) (x : ℕ → ℕ → View) (y : ℕ → ℕ → ℕ)
    (hs : ∀ q, Issued (big q) (b q) (p q) (x q) (y q))
    (hx : Fast (fun z : ℕ => x z.unpair.1 z.unpair.2))
    (hy : Fast (fun z : ℕ => y z.unpair.1 (min z.unpair.2 (f z.unpair.1))))
    (hb : writePositions (r:=f) (w:=w) (fun q => (b q).target)) :
    Uniform parameters w (fun q => emitPlan (traceOf (p q) (b q))) := by
  have hp := read_binary big b p x y hs hx hy
  have hh := printer_fields (e:=b) (p:=p) hu hb (fun _ => rfl) hp
  exact uniform_emitPlan (r:=fun q => traceOf (p q) (b q)) hw hf big hh

theorem window_dest (h : Windows N a n b s c t) (i : Fin (s-1+1)) :
    ((windowBank h).target i).val = b+i.val := rfl

theorem consecutive_positions (he : Fast e) (hf : Fast f)
    (X : ∀ q, Fin (f q+1) → Fin (w q)) (hx : ∀ q i, (X q i).val = e q + i.val) :
    writePositions (r:=f) (w:=w) X :=
  use_fast (fun z : ℕ => hx z.unpair.1 (item (f z.unpair.1) z.unpair.2))
    (nplus (he.comp TMPair.unpair.fst) (selected_cell hf))

theorem window_positions (he : Fast e) (hv : Fast (fun q => f q-1))
    (h : ∀ q, Windows (w q) (l q) (d q) (e q) (f q) (g q) (u q)) :
    writePositions (r:=fun q => f q-1) (w:=w) (fun q => (windowBank (h q)).target) :=
  consecutive_positions he hv (fun q => (windowBank (h q)).target) (fun q => window_dest (h q))

theorem window_print {R : ℕ → ℕ → Step} {O : ℕ → ℕ → ℕ}
    (hw : Fast w) (hl : Fast l) (hd : Fast d) (he : Fast e) (hf : Fast f)
    (hg : Fast g) (hu : Fast u)
    (hr : Fast (fun q : ℕ => R q.unpair.1 q.unpair.2))
    (ho : Fast (fun q : ℕ => O q.unpair.1 (min q.unpair.2 (f q.unpair.1-1))))
    (h : ∀ q, Windows (w q) (l q) (d q) (e q) (f q) (g q) (u q))
    (hs : ∀ q, Live (d q) (u q) (R q)) (ha : ∀ q, Accepts (d q+u q) (f q) (O q)) :
    Uniform parameters w (fun q => windowEmit (h q) (hs q) (ha q)) := by
  let b := fun q => windowBank (h q)
  let P := fun q => lowerFlat (hs q) (windowResults (h q) (ha q))
  let big : ∀ q, 3 ≤ w q := fun q => (h q).2.2.2.2.2
  have hv : Fast (fun q => f q-1) := nat_sub.comp (hf.pair (fast_const 1))
  have hb := window_positions he hv h
  have hi := windowView_fast (hl.comp TMPair.unpair.fst) (hd.comp TMPair.unpair.fst)
    (he.comp TMPair.unpair.fst) (hg.comp TMPair.unpair.fst) (hu.comp TMPair.unpair.fst)
    TMPair.unpair.snd hr
  have hj := addressIn_fast (hl.comp TMPair.unpair.fst) (hd.comp TMPair.unpair.fst)
    (hg.comp TMPair.unpair.fst) ho
  unfold windowEmit
  exact uniform_issued (w:=w) (f:=fun q => f q-1) (d:=d) (u:=u) hw hv hu big b P
    (fun q i => windowView (l q) (d q) (e q) (g q) (u q) i (R q i))
    (fun q i => addressIn (l q) (d q) (g q) (O q i))
    (fun q => window_program (h q) (hs q) (ha q)) hi hj hb

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Maximum
section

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

theorem max_before (n w i : ℕ) : Accepts (maxOffset n w i) w (maxBank n w i) := by
  cases i with
  | zero => simpa only [maxOffset,maxBank,if_true,Nat.mul_zero,Nat.add_zero] using fixedWord_safe n 0 w
  | succ i =>
    rw [maxBank,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
    rw [show maxOffset n w (i+1) = maxOffset n w i+countPair w by
      simp only [maxOffset,Nat.mul_succ,Nat.add_assoc]]
    exact pair_before _ _

theorem max_safe (h : Available n m w A) :
    Live n (maxCost m w) (maxRows n w A) := by
  apply concat_safe (firstPair_safe _)
  apply tile_safe
  intro i hi
  exact pair_safe (max_before _ _ _) ((h i hi).weaken
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) false

theorem max_action {x : Fin m → Word w}
    (hx : ∀ i : Fin m, Encodes v w (A i.val) (x i).val)
    (h : Runs n (maxCost m w) (maxRows n w A) v) :
    Encodes v w (maxBank n w m) (univ.sup x).val := by
  obtain ⟨hz,he⟩ := concat_run h
  have hu (j : ℕ) (hj : j ≤ m) : ∃ y : Word w, Encodes v w (maxBank n w j) y.val ∧
      y ≤ univ.sup x ∧ ∀ i : Fin m, i.val < j → x i ≤ y := by
    induction j with
    | zero =>
      refine ⟨0,?_,SmallRows.zero_le _,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
      exact fixedWord_run (firstPair_run hz) 0 w
    | succ j ih =>
      obtain ⟨y,hy,hl,hb⟩ := ih (by omega)
      let i : Fin m := ⟨j,hj⟩
      refine ⟨max y (x i),?_,max_le hl (Finset.le_sup (Finset.mem_univ i)),?_⟩
      · rw [maxBank,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
        have hp := pair_action (tile_run he j hj) hy (hx i) y.isLt (x i).isLt
        exact hp
      · intro k hk
        by_cases h₁ : k.val < j
        · exact (hb k h₁).trans (le_max_left _ _)
        · have heq : k = i := Fin.ext (show k.val=j by omega)
          rw [heq]
          exact le_max_right _ _
  obtain ⟨y,hy,hl,hb⟩ := hu m le_rfl
  have heq := le_antisymm hl (Finset.sup_le (fun i _ => hb i i.isLt))
  rwa [← heq]

variable {l e d f : ℕ → ℕ} {B : ℕ → DataBank}
theorem maxOffset_fast (hl : Fast l) (hd : Fast d) (hf : Fast f) :
    Fast (fun q => maxOffset (l q) (d q) (f q)) :=
  nplus (nplus hl (fast_const 2)) (nprod (countPair_fast hd) hf)
theorem maxCost_fast (he : Fast e) (hd : Fast d) :
    Fast (fun q => maxCost (e q) (d q)) :=
  nplus (fast_const 2) (nprod (countPair_fast hd) he)
theorem maxBank_fast (hl : Fast l) (hd : Fast d) (hf : Fast f) :
    TableBits (fun q => maxBank (l q) (d q) (f q)) := by
  intro i hi
  simp only [maxBank,ite_apply]
  exact fast_if_eq (z:=0) hf (fixedWord_fast hl (fast_const 0) hi)
    (pairResult_fast (maxOffset_fast hl hd (nat_sub.comp (hf.pair (fast_const 1)))) hd hi)
theorem maxRows_fast (hl : Fast l) (hd : Fast d) (hb : BinaryBank B) :
    TableRows (fun q => maxRows (l q) (d q) (B q)) := by
  intro i hi
  apply concat_fast (fast_const 2) firstPair_fast _ hi
  intro j hj
  apply tile_fast (countPair_fast hd) hj
  intro a b ha hb'
  exact pairRows_fast (maxOffset_fast hl hd ha) hd (fast_const false)
    (maxBank_fast hl hd ha) (hb ha) hb'

end FourierSchur.SmallUniform

end
end

-- Discrete Gaussian Print Emit
section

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

theorem emitWindow (ht : t < w) (ho : o < n+t) : Windows (n+(1+w)) 0 n n 1 (n+1) t :=
  ⟨by omega,Or.inl (by omega),by omega,le_rfl,by omega,by omega⟩

theorem emitOutput (ho : o < n+t) : Accepts (n+t) 1 (fun _ => o) :=
  fun _ _ => ho

def emit (ht : t < w) (hr : Live n t r) (ho : o < n+t) : Circuit (n+(1+w)) :=
  windowEmit (emitWindow ht ho) hr (emitOutput ho)

/-- The row count is visible in the emitted list, including the reverse
pass. Even a zero-row program has one transfer gate. -/
theorem emit_bounds (ht : t < w) (hr : Live n t r) (ho : o < n+t) :
    2*t+1 ≤ (emit ht hr ho).length ∧ (emit ht hr ho).length ≤ 12*t+1 := by
  let p := lowerFlat hr (windowResults (emitWindow ht ho) (emitOutput ho))
  let b := windowBank (emitWindow ht ho)
  let a := traceOf p b
  have hlen : a.cmds.length = t := traceOf_count p b
  have h := (ahead_cost a.cmds).1
  refine ⟨?_,(window_cost (emitWindow ht ho) hr (emitOutput ho)).2⟩
  change 2*t+1 ≤ (emitPlan a).length
  rw [emitPlan,List.length_append,List.length_append,dagger_cost,
    sendBits,transferPrefix_length]
  omega

theorem emit_length (ht : t < w) (hr : Live n t r) (ho : o < n+t) :
    t ≤ (emit ht hr ho).length ∧ (emit ht hr ho).length ≤ 12*t+1 := by
  obtain ⟨lo,hi⟩ := emit_bounds ht hr ho
  exact ⟨by omega,hi⟩

/-- On a clean workspace every bit other than the designated flag is
restored, including the temporary bank and all unused padding. -/
theorem emit_run (ht : t < w) (hr : Live n t r) (ho : o < n+t) {f : Bits n → Bool}
    (hf : ∀ (x : Bits n) (v : ℕ → Bool), (∀ i : Fin n, v i.val = x i) →
      Runs n t r v → v o = f x) (x : Bits n) :
    run (emit ht hr ho) (ket (join x (zeros (1+w)))) =
      ket (join x (join (fun _ : Fin 1 => f x) (zeros w))) := by
  let s := join x (zeros (1+w))
  have data (i : Fin n) : observe s i.val = x i :=
    (observe_at s (left n (1+w) i)).trans (join_left x (zeros (1+w)) i)
  have aux (i : Fin (1+w)) : observe s (n+i.val) = false :=
    (observe_at s (right n (1+w) i)).trans (join_right x (zeros (1+w)) i)
  have hz : Blank (observe s) (n+1) t := by
    intro i hi
    rw [Nat.add_assoc]
    exact aux ⟨1+i,by omega⟩
  obtain ⟨v,y,hv,runv,he,flag,keep⟩ :=
    window_run (emitWindow ht ho) hr (emitOutput ho) s hz
  have hx (i : Fin n) : v i.val = x i := by
    rw [hv _ i.isLt,Nat.zero_add,data]
  have hy : observe y n = f x := by
    have e := flag 0 (by decide)
    have h0 : observe s n = false := aux 0
    simpa only [Nat.add_zero,h0,Bool.false_xor,hf x v hx runv] using e
  have rest : y ∘ right n (1+w) = join (fun _ : Fin 1 => f x) (zeros w) := by
    apply bits_ext
    · intro j
      rw [Function.comp_apply,join_left,Subsingleton.elim j 0]
      exact (observe_at y (right n (1+w) (left 1 w 0))).symm.trans hy
    · intro j
      rw [Function.comp_apply,join_right]
      exact (observe_at y (right n (1+w) (right 1 w j))).symm.trans
        ((keep (n+(1+j.val)) (Or.inr (by omega))).trans (aux (right 1 w j)))
  refine he.trans (congrArg ket ?_)
  apply bits_ext
  · intro i
    rw [join_left]
    exact (observe_at y (left n (1+w) i)).symm.trans
      ((keep i.val (Or.inl i.isLt)).trans (data i))
  · intro i
    rw [join_right]
    exact congrFun rest i

theorem emit_sets (ht : t < w) (hr : Live n t r) (ho : o < n+t) {f : Bits n → Bool}
    (hf : ∀ (x : Bits n) (v : ℕ → Bool), (∀ i : Fin n, v i.val = x i) →
      Runs n t r v → v o = f x) : SmallReflectionTM.Sets f (emit ht hr ho) := by
  intro x
  refine ⟨_,emit_run ht hr ho hf x,?_⟩
  rw [SmallReflectionTM.wire,join_right,join_left]

theorem emit_uniform {N W T O : ℕ → ℕ} {R : ℕ → ℕ → Step}
    (hn : Fast N) (hw : Fast W) (ht : Fast T)
    (hR : TableRows (fun z : ℕ => R z.unpair.1)) (hO : Fast O)
    (h : ∀ q, T q < W q) (hr : ∀ q, Live (N q) (T q) (R q))
    (ho : ∀ q, O q < N q + T q) :
    Uniform parameters (fun q => N q + (1+W q))
      (fun q => emit (h q) (hr q) (ho q)) :=
  window_print (R:=R) (O:=fun q _ => O q)
    (nplus hn (nplus (fast_const 1) hw)) (fast_const 0) hn hn (fast_const 1)
    (nplus hn (fast_const 1)) ht (hR TMPair.unpair.snd)
    (hO.comp TMPair.unpair.fst) (fun q => emitWindow (h q) (ho q)) hr
    (fun q => emitOutput (ho q))

end FourierSchur.DiscreteGaussianPrint

end
end

-- Small Uniform Chronology Aggregate
section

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

theorem wordAt_before (b k w : ℕ) : Available (b+k*w) k w (wordAt b w) := by
  intro i hi j hj
  have h := Nat.mul_le_mul_left w hi
  rw [Nat.mul_succ,Nat.mul_comm w k] at h
  unfold wordAt
  omega

theorem interleave_safe {X : DataBank} (h : Available n k w X) :
    Accepts n (k*w) (interleave w X) := by
  intro i hi
  have hw : 0 < w := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at hi
  exact h (i/w) ((Nat.div_lt_iff_lt_mul hw).mpr hi) (i%w) (Nat.mod_lt _ hw)

theorem interleave_position (X : DataBank) (i j : ℕ) (hj : j < w) :
    interleave w X (w*i+j) = X i j := by
  have hw := Nat.zero_lt_of_lt hj
  rw [interleave,Nat.add_comm,Nat.add_mul_div_left _ _ hw,Nat.div_eq_of_lt hj,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]

def inputSpan (m k w : ℕ) := m*(k*w)
def valueColumn (k w i a : ℕ) := wordAt (a*(k*w)) w i
def reduceCost (m k w : ℕ) := maxCost m w*k
def reduceBase (m k w i : ℕ) := inputSpan m k w + maxCost m w*i
def reduceRows (m k w : ℕ) :=
  tile (maxCost m w) (fun i => maxRows (reduceBase m k w i) w (valueColumn k w i))
def reduced (m k w i : ℕ) := maxBank (reduceBase m k w i) w m

theorem valueColumn_ready (m : ℕ) (i : Fin k) :
    Available (inputSpan m k w) m w (valueColumn k w i.val) := by
  intro a ha
  refine (wordAt_before (a*(k*w)) _ _ _ i.isLt).weaken ?_
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ ha

theorem reduce_safe (m k w : ℕ) : Live (inputSpan m k w) (reduceCost m k w) (reduceRows m k w) := by
  apply tile_safe
  intro i hi
  exact max_safe (fun a ha => (valueColumn_ready m (w:=w) ⟨i,hi⟩ a ha).weaken (Nat.le_add_right _ _))

theorem reduced_before (m k w : ℕ) :
    Available (inputSpan m k w+reduceCost m k w) k w (reduced m k w) := by
  intro i hi
  refine (max_before _ _ _).weaken ?_
  rw [maxOffset,Nat.add_assoc (reduceBase _ _ _ _),← show maxCost m w=2+countPair w*m by rfl,
    reduceBase,Nat.add_assoc,← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

theorem reduce_action {x : Fin m → Arr w k}
    (hx : ∀ a : Fin m, WordsAt v (a.val*(k*w)) (x a))
    (h : Runs (inputSpan m k w) (reduceCost m k w) (reduceRows m k w) v) (i : Fin k) :
    Encodes v w (reduced m k w i.val) (aggregate x i).val :=
  max_action (x:=fun a => x a i) (fun a => hx a i) (tile_run h i.val i.isLt)

variable {l e d f : ℕ → ℕ} {B : ℕ → DataBank}
theorem wordAt_fast (hl : Fast l) (hf : Fast f) :
    BinaryBank (fun q => wordAt (l q) (f q)) :=
  fun {_} hi {_} hj => nplus (nplus hl (nprod hf hi)) hj
theorem interleave_fast (hf : Fast f) (hb : BinaryBank B) :
    TableBits (fun q => interleave (f q) (B q)) :=
  fun {_} hi => hb (TMDiv.nat_div.comp (hi.pair hf)) (TMDiv.nat_mod.comp (hi.pair hf))
theorem inputSpan_fast (he : Fast e) (hd : Fast d) (hf : Fast f) :
    Fast (fun q => inputSpan (e q) (d q) (f q)) := nprod he (nprod hd hf)
theorem reduceCost_fast (he : Fast e) (hd : Fast d) (hf : Fast f) :
    Fast (fun q => reduceCost (e q) (d q) (f q)) := nprod (maxCost_fast he hf) hd
theorem reduceBase_fast (he : Fast e) (hd : Fast d) (hf : Fast f) :
    TableBits (fun q => reduceBase (e q) (d q) (f q)) :=
  fun {_} hi => nplus (inputSpan_fast he hd hf) (nprod (maxCost_fast he hf) hi)
theorem reduced_fast (he : Fast e) (hd : Fast d) (hf : Fast f) :
    BinaryBank (fun q => reduced (e q) (d q) (f q)) :=
  fun {_} hi {_} hj => maxBank_fast (reduceBase_fast he hd hf hi) hf he hj
theorem reduceRows_fast (he : Fast e) (hd : Fast d) (hf : Fast f) :
    TableRows (fun q => reduceRows (e q) (d q) (f q)) := by
  intro i hi
  apply tile_fast (maxCost_fast he hf) hi
  intro a b ha hb
  exact maxRows_fast (reduceBase_fast he hd hf ha) hf
    (fun {_} hj {_} hu => wordAt_fast (nprod hj (nprod hd hf)) hf ha hu) hb

end FourierSchur.SmallUniform

end
end

-- Row Recursion Print Test
section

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

theorem output_lt (n w : ℕ) : output n w < n+count w := by
  unfold output tailAddr mid count
  omega

theorem rows_live (ha : a+w ≤ n) (he : e+w ≤ n) (t : ℕ) :
    Live n (count w) (rows n w a e t) := by
  have ax : Accepts n w (fun i => a+i) := fun i hi => by dsimp; omega
  have ay : Accepts n w (fun i => e+i) := fun i hi => by dsimp; omega
  have h := fixedWord_safe n t w
  exact concat_safe (firstPair_safe n)
    (concat_safe (compare_safe h (ax.weaken (by omega)))
      (concat_safe (compare_safe (h.weaken (Nat.le_add_right _ (block w)))
        (ay.weaken (by omega)))
        (select_safe (by unfold block; omega) (by unfold mid block; omega)
          (by unfold block; omega))))

theorem rows_result (hr : Runs n (count w) (rows n w a e t) v)
    (hx : Encodes v w (fun i => a+i) x) (hy : Encodes v w (fun i => e+i) y)
    (ht : t < 2^w) (hu : x < 2^w) (hv : y < 2^w) :
    v (output n w) = (decide (t < x) || decide (t < y)) := by
  obtain ⟨h,h'⟩ := concat_run hr
  obtain ⟨h₁,h'⟩ := concat_run h'
  obtain ⟨h₂,h₃⟩ := concat_run h'
  have hz := firstPair_run h
  have hc := fixedWord_run hz t w
  have hs : Runs (tailAddr n w) 4
      (selectBody (tailAddr n w) (n+1) (mid n w+7*w) (n+2+7*w)) v := h₃
  have h₂' : Runs (mid n w) (1+7*w) (compareRows (mid n w)
      (fixedWord n t) (fun i => e+i)) v := h₂
  rw [output,select_result hs,compare_result h₁ hc hx ht hu,
    compare_result h₂' hc hy ht hv,hz.2]
  cases decide (t < x) <;> rfl
end

section
variable {n w a e t : ℕ → ℕ}
theorem block_fast (hw : Fast w) : Fast (fun q => block (w q)) :=
  nplus (fast_const 1) (nprod (fast_const 7) hw)

theorem count_fast (hw : Fast w) : Fast (fun q => count (w q)) :=
  nplus (fast_const 2) (nplus (block_fast hw) (nplus (block_fast hw) (fast_const 4)))

theorem mid_fast (hn : Fast n) (hw : Fast w) : Fast (fun q => mid (n q) (w q)) :=
  nplus (nplus hn (fast_const 2)) (block_fast hw)

theorem output_fast (hn : Fast n) (hw : Fast w) : Fast (fun q => output (n q) (w q)) :=
  nplus (nplus (mid_fast hn hw) (block_fast hw)) (fast_const 3)

theorem rows_fast (hn : Fast n) (hw : Fast w) (ha : Fast a) (he : Fast e) (ht : Fast t) :
    TableRows (fun q => rows (n q) (w q) (a q) (e q) (t q)) := by
  have hu := nplus hn (fast_const 2)
  have hm := mid_fast hn hw
  have h := nprod (fast_const 7) hw
  have ax : TableBits (fun q i => a q+i) := fun {_} hi => nplus ha hi
  have ay : TableBits (fun q i => e q+i) := fun {_} hi => nplus he hi
  intro i hi
  apply concat_fast (fast_const 2) firstPair_fast _ hi
  intro j hj
  apply concat_fast (block_fast hw) (fun {_} hk => compare_fast hu
    (fixedWord_fast hn ht) ax hk) _ hj
  intro k hk
  apply concat_fast (block_fast hw) (fun {_} hl => compare_fast hm
    (fixedWord_fast hn ht) ay hl) _ hk
  intro l hl
  exact select_fast (nplus hm (block_fast hw)) (nplus hn (fast_const 1))
    (nplus hm h) (nplus hu h) hl
end

end FourierSchur.RowRecursionPrint

end
end

-- Small Uniform Chronology Block
section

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
    ReadyRows (tableSpan k w) w w (spanSize k) (partWord k w a) (partPayload k w a) := by
  have h (i : ℕ) : Accepts (tableSpan k w) (w+w) (partWord k w a i) := by
    have hf : partCell k a i < k := (min_le_right ..).trans_lt (by omega)
    have hp := wordAt_before 0 k (w+w) _ hf
    rw [Nat.zero_add] at hp
    exact hp
  exact ⟨fun i _ => (split_safe (h i)).1,fun i _ => (split_safe (h i)).2⟩

theorem lookup_safe (hk : 0 < k) (w m a : ℕ) (Q : ℕ → ℕ) :
    Live (tableSpan k w) (lookupSteps k w m) (lookupRows k w m a Q) :=
  static_safe (part_ready hk w a)
theorem lookup_before (k w m : ℕ) :
    Available (tableSpan k w+lookupSteps k w m) m w (lookupBank k w m) :=
  static_before _ _ _ _

theorem lookup_action {x : Table w k} {q : Arr w m} (hk : 0 < k) (a : Fin (blocks k))
    (hx : TableAt v 0 x) (hq : ∀ i : Fin m, Q i.val = (q i).val)
    (h : Runs (tableSpan k w) (lookupSteps k w m) (lookupRows k w m a.val Q) v) (i : Fin m) :
    Encodes v w (lookupBank k w m i.val) (reports hk x q a i).val :=
  static_action (x:=x ∘ chunks hk a) (fun j => hx (chunks hk a j)) hq h i

variable {l e d f : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
theorem tableSpan_fast (hl : Fast l) (hf : Fast f) :
    Fast (fun q => tableSpan (l q) (f q)) := nprod hl (nplus hf hf)

theorem partWord_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    BinaryBank (fun q => partWord (l q) (f q) (e q)) := by
  intro i hi j hj
  have ht := min_binary (nplus hi (nprod (span_fast.comp hl) he)) (nat_sub.comp (hl.pair (fast_const 1)))
  exact wordAt_fast (fast_const 0) (nplus hf hf) ht hj

theorem partPayload_fast (hl : Fast l) (hf : Fast f) (he : Fast e) :
    BinaryBank (fun q => partPayload (l q) (f q) (e q)) :=
  fun {_} hi {_} hj => beyond_fast hf (partWord_fast hl hf he hi) hj

theorem lookupSteps_fast (hl : Fast l) (hf : Fast f) (hd : Fast d) :
    Fast (fun q => lookupSteps (l q) (f q) (d q)) :=
  staticCost_fast (span_fast.comp hl) hd hf

theorem lookupRows_fast (hl : Fast l) (hf : Fast f) (hd : Fast d) (he : Fast e) (hb : TableBits B) :
    TableRows (fun q => lookupRows (l q) (f q) (d q) (e q) (B q)) :=
  fun {_} hi => staticRows_fast (tableSpan_fast hl hf) (span_fast.comp hl) hd hf
    (partWord_fast hl hf he) (partPayload_fast hl hf he) hb hi

theorem lookupBank_fast (hl : Fast l) (hf : Fast f) (hd : Fast d) :
    BinaryBank (fun q => lookupBank (l q) (f q) (d q)) :=
  fun {_} hi {_} hj => staticBank_fast (tableSpan_fast hl hf) (span_fast.comp hl) hd hf hi hj

end FourierSchur.SmallUniform

end
end

-- Row Recursion Print Emit
section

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
    run (emit ht hr ho) (ket (latched x b w)) = ket (latched x (b ^^ f) w) := by
  let s := latched x b w
  let z := join (fun _ : Fin 1 => b) (zeros w)
  have data (i : Fin n) : observe s i.val = x i :=
    (observe_at s (left n (1+w) i)).trans (join_left x z i)
  have aux (i : Fin (1+w)) : observe s (n+i.val) = z i :=
    (observe_at s (right n (1+w) i)).trans (join_right x z i)
  have blank (i : Fin w) : observe s (n+(1+i.val)) = false :=
    (aux (right 1 w i)).trans (join_right _ _ i)
  have hz : Blank (observe s) (n+1) t := by
    intro i hi
    rw [Nat.add_assoc]
    exact blank ⟨i,by omega⟩
  obtain ⟨v,y,hv,runv,he,flag,keep⟩ :=
    window_run (emitWindow ht ho) hr (emitOutput ho) s hz
  have hx (i : Fin n) : v i.val = x i := by
    rw [hv _ i.isLt,Nat.zero_add,data]
  have hy : observe y n = (b ^^ f) := by
    have e := flag 0 (by decide)
    have h0 : observe s n = b := (aux (left 1 w 0)).trans (join_left _ _ _)
    simpa only [Nat.add_zero,h0,hf v hx runv] using e
  have rest : y ∘ right n (1+w) = join (fun _ : Fin 1 => b ^^ f) (zeros w) := by
    apply bits_ext
    · intro j
      rw [Function.comp_apply,join_left,Subsingleton.elim j 0]
      exact (observe_at y (right n (1+w) (left 1 w 0))).symm.trans hy
    · intro j
      rw [Function.comp_apply,join_right]
      exact (observe_at y (right n (1+w) (right 1 w j))).symm.trans
        ((keep (n+(1+j.val)) (Or.inr (by omega))).trans (blank j))
  refine he.trans (congrArg ket ?_)
  unfold latched
  apply bits_ext
  · intro i
    rw [join_left]
    exact (observe_at y (left n (1+w) i)).symm.trans
      ((keep i.val (Or.inl i.isLt)).trans (data i))
  · intro i
    rw [join_right]
    exact congrFun rest i

abbrev bits (M : ℕ) := Nat.clog 2 (M+1)
abbrev tag (M : ℕ) := width (TagReg M)
def memory (M : ℕ) := count (bits M)+1
abbrev room (M d : ℕ) := region M d + (1+memory M)
def table (M d b : ℕ) :=
  rows (region M d) (bits M) (tag M) (tag M + A M d) (min b M)

theorem table_live (M d b : ℕ) : Live (region M d) (count (bits M)) (table M d b) := by
  have h : bits M ≤ A M d := Nat.le_add_right _ _
  apply rows_live
  · change tag M + bits M ≤ tag M + (A M d + A M d)
    omega
  · change tag M + A M d + bits M ≤ tag M + (A M d + A M d)
    omega

def circuit (M d b : ℕ) : Circuit (room M d) :=
  emit (Nat.lt_succ_self _) (table_live M d b) (output_lt _ _)

theorem gate_bound (M d b : ℕ) :
    2 * count (bits M)+1 ≤ (circuit M d b).length ∧
      (circuit M d b).length ≤ price M (CosetCode.n M d) := by
  obtain ⟨hl,hu⟩ := emit_bounds (Nat.lt_succ_self _) (table_live M d b) (output_lt _ _)
  refine ⟨hl,hu.trans ?_⟩
  unfold count block bits price tests RectSlide.compareBill
  omega

variable {M d : ℕ}
theorem clock_bits (hd : 1 ≤ d) (x : SchurFront.VarWord M d) (i : Fin (bits M)) :
    RectOne.variableWord hd x.1 x.2 (left (bits M) (CosetCode.n M d) i) =
      x.1.val.testBit i.val := by
  rw [← block_code hd x,HodgeLift.code_prod]
  exact (join_left _ _ i).trans (LabelRankBits.code_fin _ i)

theorem gate_run (hd : 1 ≤ d) (b : ℕ) (u : Bits (tag M)) (x : Words2 M d) (f : Bool) :
    run (circuit M d b) (ket (latched (join u (wires hd x)) f (memory M))) =
      ket (latched (join u (wires hd x)) (f ^^ overflow b x.1.1 x.2.1) (memory M)) := by
  apply xor_run
  intro v hv hr
  let k := A M d
  let a (i : Fin (bits M)) := left (bits M) (CosetCode.n M d) i
  have hx : Encodes v (bits M) (fun i => tag M+i) x.1.1.val := by
    intro i hi
    let j := left k k (a ⟨i,hi⟩)
    exact (hv (right (tag M) (k+k) j)).trans ((join_right u _ j).trans
      ((join_left _ _ _).trans (clock_bits hd x.1 ⟨i,hi⟩)))
  have hy : Encodes v (bits M) (fun i => tag M+k+i) x.2.1.val := by
    intro i hi
    let j := right k k (a ⟨i,hi⟩)
    dsimp only
    rw [Nat.add_assoc]
    exact (hv (right (tag M) (k+k) j)).trans ((join_right u _ j).trans
      ((join_right _ _ _).trans (clock_bits hd x.2 ⟨i,hi⟩)))
  have hM : M < 2^bits M := Nat.le_pow_clog (by decide) (M+1)
  have h₁ := x.1.1.isLt
  have h₂ := x.2.1.isLt
  have hm : ∀ l : Fin (M+1), min b M < l.val ↔ b < l.val := fun l => by omega
  exact (rows_result hr hx hy (by omega) (by omega) (by omega)).trans
    (by simp only [overflow,hm])

end FourierSchur.RowRecursionPrint

end
end

-- Small Uniform Chronology Transfer
section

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
    WordsAt u₀ b x := by
  intro i j hj
  have ht := wordAt_before 0 m w _ i.isLt j hj
  simp only [wordAt,Nat.zero_add] at ht
  rw [h.1 i j hj,wordAt,Nat.add_assoc,hz _ ht,Bool.false_xor]

theorem on_words {x : Arr w m} (h : Toggled b x v u₀) (hx : WordsAt v b x) :
    Blank u₀ b (m*w) := by
  intro l hl
  have hw : 0 < w := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at hl
  let i : Fin m := ⟨l/w,(Nat.div_lt_iff_lt_mul hw).mpr hl⟩
  have ht := h.1 i _ (Nat.mod_lt l hw)
  rw [hx i _ (Nat.mod_lt _ hw),Bool.xor_self,wordAt,Nat.add_assoc,
    show w*i.val+l%w=l from Nat.div_add_mod l w] at ht
  exact ht

theorem window_words {X : DataBank} {x : Arr w m} {r : ℕ → Step}
    (h : Windows N a n b (m*w) c t) (hr : Live n t r) (he : Available (n+t) m w X)
    (s : Bits N) (hz : Blank (observe s) c t)
    (hx : ∀ v, (∀ i < n, v i = observe s (a+i)) → Runs n t r v →
      ∀ i : Fin m, Encodes v w (X i.val) (x i).val) :
    ∃ y, run (windowEmit h hr (interleave_safe he)) (ket s) = ket y ∧
      Toggled b x (observe s) (observe y) := by
  obtain ⟨v,y,hv,hg,hy,hp,hf⟩ := window_run h hr (interleave_safe he) s hz
  refine ⟨y,hy,?_,hf⟩
  intro i j hj
  have ht := wordAt_before 0 m w _ i.isLt j hj
  simp only [wordAt,Nat.zero_add] at ht
  rw [wordAt,Nat.add_assoc,hp _ ht,interleave_position _ _ _ hj,hx v hv hg i j hj]

theorem table_shift {x : Table w k} (hx : TableAt u₀ a x)
    (h : ∀ i < tableSpan k w, v i = u₀ (a+i)) :
    TableAt v 0 x := by
  intro i
  have hp := wordAt_before 0 k (w+w) _ i.isLt
  rw [Nat.zero_add] at hp
  constructor
  · intro j hj
    rw [cellWord,h _ ((split_safe hp).1 _ hj)]
    simpa only [cellWord,wordAt,Nat.zero_add,Nat.add_assoc] using (hx i).1 j hj
  · intro j hj
    rw [cellPayload,cellWord,h _ ((split_safe hp).2 _ hj)]
    simpa only [cellPayload,cellWord,beyond,wordAt,Nat.zero_add,Nat.add_assoc] using (hx i).2 j hj

theorem reports_shift {x : Fin k → Arr w m}
    (hx : ∀ j : Fin k, WordsAt u₀ (a+j.val*(m*w)) (x j))
    (h : ∀ i < inputSpan k m w, v i = u₀ (a+i)) :
    ∀ j : Fin k, WordsAt v (j.val*(m*w)) (x j) := by
  intro j i l hl
  have hp := valueColumn_ready k (w:=w) i _ j.isLt _ hl
  unfold valueColumn at hp
  rw [h _ hp]
  simpa only [wordAt,Nat.add_assoc] using hx j i l hl

def reportEmit (hk : 0 < k) (j : ℕ) (Q : ℕ → ℕ)
    (h : Windows N a (tableSpan k w) b (m*w) c (lookupSteps k w m)) :=
  windowEmit h (lookup_safe hk w m j Q) (interleave_safe (lookup_before k w m))

theorem report_run {x : Table w k} {q : Arr w m} {Q : ℕ → ℕ}
    (hk : 0 < k) (j : Fin (blocks k)) (hq : ∀ i : Fin m, Q i.val = (q i).val)
    (h : Windows N a (tableSpan k w) b (m*w) c (lookupSteps k w m))
    (s : Bits N) (hz : Blank (observe s) c (lookupSteps k w m)) (hx : TableAt (observe s) a x) :
    ∃ y, run (reportEmit hk j.val Q h) (ket s) = ket y ∧ Toggled b (reports hk x q j) (observe s) (observe y) :=
  window_words h (lookup_safe hk w m j.val Q) (lookup_before k w m) s hz (fun _ hv he => lookup_action hk j (table_shift hx hv) hq he)

def reduceEmit (h : Windows N a (inputSpan k m w) b (m*w) c (reduceCost k m w)) :=
  windowEmit h (reduce_safe k m w) (interleave_safe (reduced_before k m w))

theorem reduce_run {x : Fin k → Arr w m}
    (h : Windows N a (inputSpan k m w) b (m*w) c (reduceCost k m w))
    (s : Bits N) (hz : Blank (observe s) c (reduceCost k m w))
    (hx : ∀ j : Fin k, WordsAt (observe s) (a+j.val*(m*w)) (x j)) :
    ∃ y, run (reduceEmit h) (ket s) = ket y ∧ Toggled b (aggregate x) (observe s) (observe y) :=
  window_words h (reduce_safe k m w) (reduced_before k m w) s hz (fun _ hv he => reduce_action (reports_shift hx hv) he)

end FourierSchur.SmallUniform

end
end

-- Row Recursion Print Action
section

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
      ket (latched x b w) := by
  rw [slot_ket,ReachPad_ket]
  apply congrArg ket
  change (fun i : Fin (n+(1+w)) => if hi : i.val < n+1 then
    join x (fun _ : Fin 1 => b) ⟨i,hi⟩ else false) =
      join x (join (fun _ : Fin 1 => b) (zeros w))
  apply bits_ext
  · intro i
    rw [join_left,dif_pos (show (left n (1+w) i).val < n+1 by change i.val < _; omega)]
    exact join_left _ _ i
  · intro i
    rw [join_right]
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Layout (1+w) 1 w).surjective i
    cases j with
    | inl j =>
      change (if hi : n+j.val < n+1 then join x (fun _ : Fin 1 => b) ⟨n+j.val,hi⟩
        else false) = join (fun _ : Fin 1 => b) (zeros w) (left 1 w j)
      rw [dif_pos (by omega),join_left]
      exact join_right x (fun _ : Fin 1 => b) j
    | inr j =>
      change (if hi : n+(1+j.val) < n+1 then join x (fun _ : Fin 1 => b)
        ⟨n+(1+j.val),hi⟩ else false) = join (fun _ : Fin 1 => b) (zeros w) (right 1 w j)
      rw [dif_neg (by omega),join_right]
      rfl

theorem latched_zero {n : ℕ} (x : Bits n) (w : ℕ) :
    ReachPad (Nat.le_add_right n (1+w)) (ket x) = ket (latched x false w) := by
  have hz : zeros (1+w) = join (fun _ : Fin 1 => false) (zeros w) := by
    apply bits_ext
    · intro i
      rw [join_left]
      rfl
    · intro i
      rw [join_right]
      rfl
  rw [ReachPad_add,clean_ket,hz]
  rfl

theorem raw_le (M d : ℕ) : region M d ≤ room M d := Nat.le_add_right _ _
theorem flag_le (M d : ℕ) : flagged M d ≤ room M d := by
  unfold room region flagged
  omega

variable {M r d h w Δ : ℕ} {L C A : ℝ}

theorem pad_branch (hd : 1 ≤ d) (i : Upper M r d) (f : Bool) :
    ReachPad (flag_le M d) (ket (branchBits hd i f)) =
      ket (latched (rawBits hd i) f (memory M)) := by
  have h₁ : flagged M d ≤ region M d+1 := by unfold flagged region; omega
  have h₂ : region M d+1 ≤ room M d := by unfold room; omega
  rw [← ReachPad_comp h₁ h₂,flag_order,latched_pad]

theorem run_basis (hd : 1 ≤ d) (b : ℕ) (i : Upper M r d) :
    run (circuit M d b) (ReachPad (raw_le M d) (ket (rawBits hd i))) =
      ReachPad (flag_le M d) (ket (flagBits hd b i)) := by
  rw [latched_zero,flagBits,pad_branch,rawBits,gate_run,Bool.false_xor]
  rfl

theorem run_full (hd : 1 ≤ d) (b : ℕ) (u : Words (Upper M r d)) :
    run (circuit M d b) (ReachPad (raw_le M d) (liftWords (rawBits hd) u)) =
      ReachPad (flag_le M d) (liftWords (flagBits hd b) u) := by
  simp only [liftWords,map_sum,map_smul,run_basis]

theorem run_test (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    run (circuit M d (d*v)) (ReachPad (raw_le M d) (input hd t ψ)) =
      ReachPad (flag_le M d) (tested hd t v ψ) :=
  run_full hd _ _

theorem uncompute (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    run (dagger (circuit M d (d*v))) (ReachPad (flag_le M d) (tested hd t v ψ)) =
      ReachPad (raw_le M d) (input hd t ψ) := by
  rw [run_dagger,← run_test,LinearIsometryEquiv.symm_apply_apply]

theorem full_price (M d b : ℕ) :
    room M d ≤ region M d + price M (CosetCode.n M d) ∧
    room M d ≤ flagged M d + price M (CosetCode.n M d) ∧
    (circuit M d b).length ≤ price M (CosetCode.n M d) ∧
    (dagger (circuit M d b)).length ≤ price M (CosetCode.n M d) := by
  obtain ⟨hl,hu⟩ := gate_bound M d b
  rw [dagger_cost]
  refine ⟨?_,?_,hu,hu⟩ <;> unfold room region memory <;>
    try unfold flagged
  all_goals unfold count at *; omega

theorem generated_test (hd : 1 ≤ d) (M r h w v : ℕ) (t : ℝ) :
    Reach (input (M:=M) (r:=r) (h:=h) (w:=w) hd t) (tested hd t v)
      (price M (CosetCode.n M d)) :=
  let p := full_price M d (d*v)
  ⟨room M d,raw_le M d,flag_le M d,p.1,p.2.1,circuit _ _ _,p.2.2.1,run_test hd t v⟩

theorem exact_norm {n m : ℕ} (c : Circuit n) (hn : m ≤ n) (x : Space n) (y z : Space m)
    (e : run c x = ReachPad hn y) {ε : ℝ} (h : ‖y-z‖ ≤ ε) :
    ‖run c x - ReachPad hn z‖ ≤ ε ∧ ‖run (dagger c) (ReachPad hn z) - x‖ ≤ ε := by
  constructor
  · rw [e,← map_sub,LinearIsometry.norm_map]
    exact h
  · rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,
      norm_sub_rev,e,← map_sub,LinearIsometry.norm_map]
    exact h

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
      ‖run (dagger c) y - x‖ ≤ Real.exp (-A*L) * ‖ψ‖ := by
  exact exact_norm _ _ _ _ _ (run_test (d:=2*Δ) (by omega)
    (parameter L Δ) (cutoff M (r+2*Δ) w) ψ) (tested_error hL hC hA hΔ hu hs ψ)

end FourierSchur.RowRecursionPrint

end
end

-- Row Recursion Print Uniform
section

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

theorem bits_fast (hm : Fast m) : Fast (fun q => bits (m q)) :=
  bits_small.binary.comp hm

theorem tag_fast (hm : Fast m) : Fast (fun q => tag (m q)) := by
  simp only [tag,TagReg,Bus,Reg,width_product,width_function,Fintype.card_fin]
  have h := nprod hm (bits_fast (nprod (fast_const 2) hm))
  have h₁ := nplus (bits_fast hm) (nplus h h)
  exact nplus h₁ h₁

theorem digit_fast (hd : Fast d) : Fast (fun q => Nat.clog 2 (d q)) := by
  have e : (fun q => Nat.clog 2 (d q)) = fun q => bits (d q-1) := by
    funext q
    unfold bits
    cases d q with
    | zero => simp
    | succ k => rfl
  rw [e]
  exact bits_fast (nat_sub.comp (hd.pair (fast_const 1)))

theorem blockWidth_fast (hm : Fast m) (hd : Fast d) : Fast (fun q => A (m q) (d q)) := by
  simp only [A,ShuffleCost.word_width]
  exact nplus (bits_fast hm) (nprod hm (digit_fast hd))

theorem region_fast (hm : Fast m) (hd : Fast d) : Fast (fun q => region (m q) (d q)) :=
  nplus (tag_fast hm) (nplus (blockWidth_fast hm hd) (blockWidth_fast hm hd))

theorem memory_fast (hm : Fast m) : Fast (fun q => memory (m q)) :=
  nplus (count_fast (bits_fast hm)) (fast_const 1)

theorem room_fast (hm : Fast m) (hd : Fast d) : Fast (fun q => room (m q) (d q)) :=
  nplus (region_fast hm hd) (nplus (fast_const 1) (memory_fast hm))

theorem cutoff_fast (hm : Fast m) (hr : Fast r) (hd : Fast d) (hw : Fast w) :
    Fast (fun q => d q * cutoff (m q) (r q+d q) (w q)) := by
  have u := nplus hr hd
  have v := nprod (fast_const 2) hm
  exact nprod hd (min_fast.comp (hw.pair (TMDiv.nat_div.comp
    ((nat_sub.comp ((nplus v u).pair (fast_const 1))).pair u))))

theorem table_fast (hm : Fast m) (hd : Fast d) (hb : Fast b) :
    TableRows (fun q => table (m q) (d q) (b q)) :=
  rows_fast (region_fast hm hd) (bits_fast hm) (tag_fast hm)
    (nplus (tag_fast hm) (blockWidth_fast hm hd)) (min_fast.comp (hb.pair hm))

theorem print (hm : Fast m) (hd : Fast d) (hb : Fast b) :
    Uniform parameters (fun q => room (m q) (d q))
      (fun q => circuit (m q) (d q) (b q)) :=
  DiscreteGaussianPrint.emit_uniform
    (R:=fun q => table (m q) (d q) (b q))
    (region_fast hm hd) (memory_fast hm) (count_fast (bits_fast hm))
    (table_fast (hm.comp TMPair.unpair.fst) (hd.comp TMPair.unpair.fst)
      (hb.comp TMPair.unpair.fst))
    (output_fast (region_fast hm hd) (bits_fast hm)) (fun _ => Nat.lt_succ_self _)
    (fun _ => table_live _ _ _) (fun _ => output_lt _ _)
end

def request (M r d w : ℕ) := Nat.pair (Nat.pair M r) (Nat.pair d w)
def requestRoom (q : ℕ) := room q.unpair.1.unpair.1 q.unpair.2.unpair.1
def program (q : ℕ) : Circuit (requestRoom q) :=
  let M := q.unpair.1.unpair.1
  let r := q.unpair.1.unpair.2
  let d := q.unpair.2.unpair.1
  let w := q.unpair.2.unpair.2
  circuit M d (d*cutoff M (r+d) w)

theorem print_forward : Uniform parameters requestRoom program := by
  have x := TMPair.unpair.comp TMPair.unpair.fst
  have y := TMPair.unpair.comp TMPair.unpair.snd
  exact print x.fst y.fst (cutoff_fast x.fst x.snd y.fst y.snd)

theorem print_reverse : Uniform parameters requestRoom (fun q => dagger (program q)) :=
  TMAdjoint.uniform_dagger print_forward

theorem request_correct (M r d w : ℕ) :
    (⟨requestRoom (request M r d w),program (request M r d w)⟩ : Σ n, Circuit n) =
      ⟨room M d,circuit M d (d*cutoff M (r+d) w)⟩ := by
  let f (a b c e : ℕ) : Σ n, Circuit n := ⟨room a c,circuit a c (c*cutoff a (b+c) e)⟩
  have eq (q : ℕ) : (⟨requestRoom q,program q⟩ : Σ n, Circuit n) =
      f q.unpair.1.unpair.1 q.unpair.1.unpair.2 q.unpair.2.unpair.1 q.unpair.2.unpair.2 := rfl
  rw [eq,request,Nat.unpair_pair,Nat.unpair_pair,Nat.unpair_pair]

end FourierSchur.RowRecursionPrint

end
end

-- Small Uniform Chronology Transfer TM
section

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
    Uniform parameters w (fun q => reportEmit (hk q) (j q) (Q q) (h q)) := by
  have hu := TMPair.unpair.fst
  have hi := hl.comp hu
  have he := hf.comp hu
  have hm := hd.comp hu
  exact window_print (R:=fun q => lookupRows (l q) (f q) (d q) (j q) (Q q))
    (O:=fun q => interleave (f q) (lookupBank (l q) (f q) (d q)))
    hw ha (tableSpan_fast hl hf) hb (nprod hd hf) hc (lookupSteps_fast hl hf hd)
    (lookupRows_fast hi he hm (hj.comp hu) (fun {_} ht => hq hu ht) TMPair.unpair.snd)
    (interleave_fast he (lookupBank_fast hi he hm)
      (min_binary TMPair.unpair.snd (nat_sub.comp ((nprod hm he).pair (fast_const 1)))))
    h (fun q => lookup_safe (hk q) _ _ _ _) (fun _ => interleave_safe (lookup_before _ _ _))

theorem reduce_print (hw : Fast w) (ha : Fast a) (hb : Fast b) (hc : Fast c)
    (hl : Fast l) (hd : Fast d) (hf : Fast f)
    (h : ∀ q, Windows (w q) (a q) (inputSpan (l q) (d q) (f q)) (b q) (d q*f q)
      (c q) (reduceCost (l q) (d q) (f q))) :
    Uniform parameters w (fun q => reduceEmit (h q)) := by
  have hu := TMPair.unpair.fst
  have hi := hl.comp hu
  have he := hf.comp hu
  have hm := hd.comp hu
  exact window_print (R:=fun q => reduceRows (l q) (d q) (f q))
    (O:=fun q => interleave (f q) (reduced (l q) (d q) (f q)))
    hw ha (inputSpan_fast hl hd hf) hb (nprod hd hf) hc (reduceCost_fast hl hd hf)
    (reduceRows_fast hi hm he TMPair.unpair.snd)
    (interleave_fast he (reduced_fast hi hm he)
      (min_binary TMPair.unpair.snd (nat_sub.comp ((nprod hm he).pair (fast_const 1)))))
    h (fun _ => reduce_safe _ _ _) (fun _ => interleave_safe (reduced_before _ _ _))

end FourierSchur.SmallUniform

end
end

-- Row Recursion Ledger Recursive
section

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
    Bounded (4*Q+3*F+E) H (chain l₁ l₂ l₃ l₄ lE lF) := by
  rw [show 4*Q+3*F+E = Q+Q+3*F+E+Q+Q by omega]
  exact ((((h₁.join h₂.flip).join (triple_bound hf).flip).join he).join h₃).join h₄.flip

theorem projected_fourier (A B : ℝ) (hA : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {lib : Library} {l lF : List ℕ} {M d v w : ℕ} {L g t G δ : ℝ},
    ∀ hd : 2 ≤ d, 1 ≤ v → v ≤ w →
    1 ≤ L → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) → 0 ≤ δ →
    Shift lib M d v (by omega) t G δ l →
    Fourier lib (d*v) w g (Real.exp (-(A*L))/80) lF →
    ∀ {r h W : ℕ},
      TracedMove lib (packed (M:=M) (r:=r) (h:=h) (w:=W) (by omega : 1 ≤ d) t v)
        (decoded t v) (G + (price M (d*v) d + (3*g+C*(d*v:ℕ)*L^c)))
        (δ + Real.exp (-(A*L))) (l.reverse ++ (triple lF).reverse) := by
  obtain ⟨C,c,h⟩ := rectangle A B hA
  refine ⟨C,c,?_⟩
  intro lib l lF M d v w L g t G δ hd hv hvw hL hN hδ hc hf r h' W
  have hd' : 1 ≤ d := by omega
  have h1 := (h rfl hd hv hL hN (hf.restrict hvw)).symm.reindex
    (fun q : Inputs M d v => AppendPort.label (fit q))
  have h0 := columns M v hd' 1
  rw [AppendPort.column_one (M:=d*v) (v:=v) hd',AppendPort.column_one (M:=M) (v:=v) hd'] at h0
  have h2 := (TracedMove.local_gates lib h0).trans h1
  rw [zero_add,List.nil_append] at h2
  unfold Shift at hc
  exact projected hd' (add_nonneg hδ (Real.exp_pos _).le) (hc.symm.trans h2)

/-- The explicit two-length comparison can replace the existential test
at the same cost. Its ancillary register is clean on both branches. -/
theorem printed_prefix {M r Δ h : ℕ} {L C A : ℝ}
    (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (w : ℕ) :
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    RowRecursion.Step (fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖) (start (by omega) t)
      (ideal (by omega) t v) (splitPrice M) (Real.exp (-A*L)) := by
  have ht := lt_trans zero_lt_one (parameter_gt hL hΔ)
  have a := split_exact (r:=r) (d:=2*Δ) (M:=M) (by omega) (by omega) ht h w
  have b := (RowRecursionPrint.generated_test (by omega : 1 ≤ 2*Δ)
    M r h w (cutoff M (r+2*Δ) w) (parameter L Δ)).mono (price_bound (by omega) (by omega))
  have e := RowRecursion.Step.of_reach
    (weight:=fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖) (a.trans b)
  have q := e.trans (RowRecursion.Step.of_norm (tested_error hL hC hA hΔ hu hs))
  rw [add_zero,zero_add] at q
  exact q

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
      (chain l₁ l₂ l₃ l₄ lE lF)) := by
  obtain ⟨C,c,decode⟩ := projected_fourier (A+1) B (by linarith)
  refine ⟨C,c,?_⟩
  intro lib l₁ l₂ l₃ l₄ lE lF M r Δ h w L g G₁ G₂ G₃ G₄ E η hL hb hA hΔ hu hs t v δ hv hvw hn c₁ c₂ c₃ c₄ hη child hf
  have hl : 1 ≤ L := by linarith
  have hd : 2 ≤ 2*Δ := by omega
  have hr : r+2*Δ ≤ 2*M := by omega
  have ht : 1 < t := parameter_gt hl hΔ
  have ht' := zero_lt_one.trans ht
  have hδ : 0 ≤ δ := (Real.exp_pos _).le
  have he : ((2*Δ*v:ℕ):ℝ) ≤ Real.exp (B*L) := (Nat.cast_le.mpr hn).trans hb
  let wt := fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖
  have a := Step.local_gates lib (RowRecursion.Step.of_reach (weight:=wt)
    (RowRecursionLength.extension_entry (by omega) hr h w))
  have b := shift (by omega) hd hr h hδ c₁
  have f := (a.trans b).trans (Step.local_gates lib (printed_prefix hl hb hA hΔ hu hs w))
  rw [zero_add] at f
  have dm := decode hd hv hvw hl he hδ c₂ hf (r:=r) (h:=h) (W:=w)
  have ds : Step lib wt (packed (M:=M) (h:=h) (w:=w) (r:=r) (by omega : 1 ≤ 2*Δ) t v) (decoded t v)
      (G₂ + (RowRecursionBoundary.price M (2*Δ*v) (2*Δ) + (3*g+C*(2*Δ*v:ℕ)*L^c))) (δ+δ) (l₂.reverse ++ (triple lF).reverse) := by
    obtain ⟨N,hx,hy,u,k,hc,hb',e⟩ := dm.circuit
    refine ⟨N,hx,hy,u,k,hc,hb',fun ψ => ?_⟩
    have eq := e (fun _ : Unit => ψ) (fun _ => 1)
    simp only [Fintype.sum_unique,one_smul] at eq
    exact eq.trans (mul_le_mul_of_nonneg_left (packed_norm hd hr ht' v ψ) (add_nonneg hδ hδ))
  have ins := Step.local_gates lib (RowRecursion.Step.of_reach (weight:=wt)
    (RowRecursionInsert.insert hd hs hn ht w))
  have enc := child_step hl hb hA hΔ hu hs w (add_nonneg hη hδ) child c₃
  have last := tail_step (by omega) hs ht' c₄
  have tail := ((ds.trans ins).trans enc).trans last
  constructor
  · have q := f.trans ((Step.local_gates lib (clean_flag (by omega) t v)).trans tail)
    simp only [chain,List.nil_append,List.append_nil,List.append_assoc] at q ⊢
    apply extension_of_step hd hs
    obtain ⟨N,hx,hy,u,k,hc,hb',e⟩ := q
    refine ⟨N,hx,hy,u,k,hc,hb',fun ψ => (e ψ).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    have hy := eight_errors (A:=A) hL
    dsimp only [δ] at *
    linarith only [hy,hδ]
  · intro hε
    have q := f.plain.trans (guard_suffix (by omega) tail).step
    simp only [chain,List.nil_append,List.append_nil,List.append_assoc] at q ⊢
    apply extension_of_step hd hs
    obtain ⟨N,hx,hy,u,k,hc,hb',e⟩ := q
    refine ⟨N,hx,hy,u,k,hc,hb',fun ψ => (e ψ).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    have hy := eight_errors (A:=A) hL
    dsimp only [δ] at *
    linarith only [hy,hε]

end FourierSchur.RowRecursionLedger

end
end

-- Row Recursion Print Length
section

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
        run c x = z ∧ run (dagger c) z = x := by
  have hp := (RowRecursionLength.lift (M:=M) (r:=r) (d:=d) (by omega) hn h w t).trans
    (split_exact hd hn ht h w)
  obtain ⟨K,hx,hy,hK,hK',u,hc,hu⟩ := hp
  let N := max K (room M d)
  have hk : K ≤ N := le_max_left _ _
  have ho : room M d ≤ N := le_max_right _ _
  let c := widen hk u ++ widen ho (circuit M d (d*v))
  have he := price_bound (M:=M) (d:=d) (by omega) (by omega)
  have hg : c.length ≤ RowRecursionLength.cost M + splitPrice M := by
    unfold c
    rw [List.length_append,widen_length,widen_length]
    have hf := (gate_bound M d (d*v)).2.trans he
    unfold splitPrice
    omega
  have hroom := (full_price M d (d*v)).1
  have hh : region M d ≤ flagged M d := by unfold region flagged; omega
  have hi : incoming M r d ≤ K := hx
  have hi' : K ≤ incoming M r d + (RowRecursionLength.cost M + 2 * AppendRoute.fee M) := hK
  have ho' : K ≤ region M d + (RowRecursionLength.cost M + 2 * AppendRoute.fee M) := hK'
  have hyd : region M d ≤ K := hy
  refine ⟨N,hx.trans hk,ho,widen hk u,hg,?_,?_,?_,?_⟩
  · rw [dagger_cost]
    exact hg
  · unfold splitPrice N
    omega
  · unfold splitPrice N
    omega
  · intro ψ x z
    have eh : run c x = z := by
      unfold c x z
      rw [run_append,← ReachPad_comp hx hk,widen_run,hu ψ,ReachPad_comp,
        ← ReachPad_comp (raw_le M d) ho,widen_run,run_test,ReachPad_comp]
    refine ⟨eh,?_⟩
    change run (dagger c) z = x
    rw [run_dagger,← eh,LinearIsometryEquiv.symm_apply_apply]

end FourierSchur.RowRecursionPrint

end
end

-- Small Uniform Chronology Quota
section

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
    sortSteps m t ≤ m * (10000*(w+1)^3) := by
  have ha : bits m ≤ 4*(w+1) :=
    (Nat.clog_mono_right 2 (Nat.le_succ _)).trans (hb.trans (by omega))
  refine (sort_limit hm t).trans (Nat.mul_le_mul_left _ ?_)
  have hh : 2*(1+11*t) ≤ 625*(w+1) := by omega
  exact (Nat.mul_le_mul hh (Nat.pow_le_pow_left ha 2)).trans_eq (by ring)

theorem row_static_quota (hm : 0 < m) (hk : 0 < k) (hs : k+m ≤ 8*2^w) :
    staticCost k m w ≤ 16*(2+answerPrice w k m) := by
  have hb : bits (k+m+1) ≤ w+4 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add]
    have h := Nat.two_pow_pos w
    norm_num
    omega
  have h₁ := row_step_quota (t:=packedSize (w+1) w (k+m)+1) (by omega) hb
    (by unfold packedSize;omega)
  have h₂ := row_step_quota (t:=packedSize (bits (k+m+1)) (reportWidth w w) (k+m)+1)
    (by omega) hb (by unfold packedSize reportWidth;omega)
  unfold staticCost fetchCost answerCost historyCost recentCost scanCost archiveCost stableCost
    exactCost answerPrice SparseLookup.rate
  unfold reportWidth at h₂ ⊢
  ring_nf at h₁ h₂ ⊢
  omega

theorem lookup_quota (hm : 0 < m) (hs : spanSize k+m ≤ 8*2^w) :
    lookupSteps k w m ≤ 16*firstPass k w m :=
  row_static_quota hm (SmallValid.span_pos k) hs

theorem reduce_quota (k w m : ℕ) :
    reduceCost (blocks k) m w ≤ 16*secondPass k w m := by
  unfold reduceCost maxCost secondPass countPair maxPrice
  ring_nf
  omega

theorem shared_space (hm : 0 < m) (hs : spanSize k+m ≤ 8*2^w) :
    inputSpan (blocks k) m w + lookupSteps k w m < scratch k w m ∧
    inputSpan (blocks k) m w + reduceCost (blocks k) m w < scratch k w m := by
  have h₁ := lookup_quota hm hs
  have h₂ := reduce_quota k w m
  have h₃ : 0 < firstPass k w m := by unfold firstPass; positivity
  have h₄ : 0 < secondPass k w m := by unfold secondPass; positivity
  rw [scratch,SmallRows.kept_eq,inputSpan]
  omega

end FourierSchur.SmallUniform

end
end

-- Row Halving Paid Nested
section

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
        (RowHalvingPaid.endCost L M r v Q g g' K C e c) (loss (A+1) L) (nested L M r v T l l') := by
  obtain ⟨K,e,hE⟩ := RowRecursionLedger.rectangle (A+1+1+1) B (by linarith)
  obtain ⟨C,c,hT⟩ := RowRecursionLedger.recursive (A+1+1) B (by linarith)
  refine ⟨K,C,e,c,?_⟩
  intro lib L M r v J Q F g g' H l l' T h ha hl hL hs hf hf'
  obtain ⟨_,_,_,_,_,hd,hq,_,hb⟩ := data h
  obtain ⟨hr,hb',_,hv,hv'⟩ := cut h
  have hm := h.site
  have hu : 8*delta L r ≤ retained L r + 2*delta L r := by omega
  have hp : retained L r + (2*delta L r + delta L r) ≤ 2*M := by omega
  obtain ⟨hd',harea,hcap⟩ := child_fit h
  have he : Encoder lib M (height L r) (width M r v) (le_trans (by decide) hd')
      (3*g+K*(rect L M r v)*(L:ℝ)^e) (allot A L) (triple l) := by
    rw [Encoder,hcap]
    exact hE harea.symm hd' hv (by linarith : 1 ≤ (L:ℝ))
      ((Nat.cast_le.mpr (areas h).2.2.2.2.2.1).trans (terminal_scale h ha).1) (hf.restrict hv')
  obtain ⟨a,b,d,f⟩ := RowHalvingPaid.terminal h hs
  have hc : CutWidth.cutoff M (retained L r + 2*delta L r) v = width M r v := by rw [hr]; rfl
  let p := last L M r v T
  let w' := width M r v
  have hη : 0 ≤ allot A L := (Real.exp_pos _).le
  have use := hT (lib:=lib) (r:=retained L r) (h:=delta L r) (w:=v) (g:=g')
    (G₁:=Q) (G₂:=Q) (G₃:=Q) (G₄:=Q) (η:=allot A L)
    (l₁:=p r v false) (l₂:=p (2*delta L r) w' true)
    (l₃:=p (height L r) w' false) (l₄:=p (base L r) v true) (lE:=triple l) (lF:=l')
    (E:=3*g+K*(rect L M r v)*(L:ℝ)^e) hl
    (terminal_scale h ha).1 hL hd hu hp
  dsimp only at use
  rw [hc] at use
  have hx := use hv hv' (areas h).2.2.2.2.1 (a _) (b _) (d _) (f _) hη
    he hf'
  exact weaken hx.1 (last_error (by linarith : 1 ≤ (L:ℝ)) A)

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
    Bounded (F+Z) (max H K) (x++(z++y)) := by
  obtain ⟨h₁,h₂⟩ := h
  obtain ⟨h₃,h₄⟩ := hz
  constructor
  · rw [squares_append] at h₁
    rw [squares_append,squares_append]
    omega
  intro b hb
  rw [List.mem_append,List.mem_append] at hb
  rcases hb with hx|hz|hy
  · exact (h₂ b (List.mem_append.mpr (Or.inl hx))).trans (le_max_left ..)
  · exact (h₄ b hz).trans (le_max_right ..)
  · exact (h₂ b (List.mem_append.mpr (Or.inr hy))).trans (le_max_left ..)

def fullbook (L M r v J : ℕ) (T : Call → List ℕ) (l l' : List ℕ) :=
  history (upper L M r v T) (lower L M r v T) J ++ (nested L M r v T l l').reverse

theorem fullbook_bound (h : Input L M r v) (hs : Compiled lib L M r v J Q F H (allot A L) T)
    (hy : Bounded Y K l) (hz : Bounded Z K l') :
    Bounded ((2*J+4)*F+(3*Y+3*Z)) (max H K) (fullbook L M r v J T l l') := by
  let a := history (upper L M r v T) (lower L M r v T) J
  let p := last L M r v T
  let w := width M r v
  let x := a ++ p (base L r) v true ++ (p (height L r) w false).reverse
  let y := p (2*delta L r) w true ++ (p r v false).reverse
  have hx : logbook L M r v J T = x++y := by
    rw [exact_order h]
    simp only [x,y,a,p,w,forward,List.reverse_append,List.reverse_reverse,
      List.nil_append,List.append_assoc]
  have he : fullbook L M r v J T l l' = x++(((triple l).reverse ++ triple l')++y) := by
    simp only [fullbook,nested,chain,x,y,a,p,w,List.reverse_append,List.reverse_reverse,
      List.append_assoc]
  rw [he]
  have hh := book_bound hs
  rw [hx] at hh
  exact insert_bound hh ((triple_bound hy).flip.join (triple_bound hz))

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
        ((2*J+4)*F+(3*Y+3*Z)) (max H U) (fullbook L M r v J T l l') := by
  have hA : 0 ≤ (A:ℝ) := by positivity
  obtain ⟨K,C,e,c,hend⟩ := nested_end A B hA
  refine ⟨K,C,e,c,?_⟩
  intro lib L M r v h ha hl hL J codes
  obtain ⟨hpow,hbig,hr,_⟩ := data h
  have hm := (terminal_scale h ha).1
  have hl' : 7 ≤ (L:ℝ) := by linarith
  obtain ⟨j,b,hmin,hfit,hb,hw,he,_,hphys⟩ := traced_assembly lib hr h.site
    (by omega : 16 ≤ L^5) hbig hA hB hl hm v
  have hj : j = J := explicitJ_eq (by omega) hmin hfit
  subst j
  have hcodes : codes.map decode = calls L M r v J := callCode_eq ..
  have hlen : codes.length = 2*J+4 := by rw [← List.length_map (f:=decode),hcodes,call_count]
  refine ⟨b,hb,hw,he,hlen,hcodes,?_⟩
  intro Q F Y Z H U g g' l l' T hs hf hf' hy hz
  have last := hend h ha hl' hL hs hf hf'
  have hx := hphys (fun _ => Q) (fun _ => Q)
    (upper L M r v T) (lower L M r v T)
    (RowHalvingPaid.endCost L M r v Q g g' K C e c) (nested L M r v T l l')
    (RowHalvingPaid.pairs h hs) last
  exact certify (hx.mono (ordinary h ha hb hw he Q g g' K C e c) le_rfl)
    (fullbook_bound h hs hy hz)

end FourierSchur.RowHalvingPaid

end
end
end
end

-- Row Recursion Ledger Full
section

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
    Bounded (4*Q+3*F+E) H (fullScript L M u s w T lE lF) :=
  chain_bound (ht ⟨M,u,w,false⟩ (by simp [changes]))
    (ht ⟨M,2*delta L u,width M u w,true⟩ (by simp [changes]))
    (ht ⟨M,rows L u s,width M u w,false⟩ (by simp [changes]))
    (ht ⟨M,s,w,true⟩ (by simp [changes])) he hf

theorem mixed_bound {HE HF : ℝ} (ht : ∀ a ∈ changes L M u s w, Bounded Q H (T a))
    (he : Bounded E HE lE) (hf : Bounded F HF lF) :
    Bounded (4*Q+3*F+E) (max H (max HE HF)) (fullScript L M u s w T lE lF) := by
  apply full_bound
  · intro a ha
    exact ⟨(ht a ha).1,fun i hi => le_max_of_le_left ((ht a ha).2 i hi)⟩
  · exact ⟨he.1,fun i hi => le_max_of_le_right (le_max_of_le_left (he.2 i hi))⟩
  · exact ⟨hf.1,fun i hi => le_max_of_le_right (le_max_of_le_right (hf.2 i hi))⟩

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
      (cost L M u s w G E g C c) (Real.exp (-A*L)) (fullScript L M u s w T lE lF) := by
  obtain ⟨C,c,hT⟩ := recursive A B ha
  refine ⟨C,c,?_⟩
  intro lib T lE lF L M u s w g E G h hb hl hL supply child hf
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
  have move {x y z : ℕ} {P : ℝ} {l : List ℕ} (e : x = y)
      (p : ∀ hy : 1 ≤ y, Shift lib M y z hy (parameter L (delta L u)) P (tolerance A L) l) :
      ∀ hx : 1 ≤ x, Shift lib M x z hx (parameter L (delta L u)) P (tolerance A L) l :=
    by subst y; exact p
  have child' : ∀ hx : 1 ≤ d+(s-u), Encoder lib M (d+(s-u)) v hx E (tolerance A L) lE := by
    unfold d
    rw [e₂]
    exact child
  have e : CutWidth.cutoff M (r+d) w = width M u w := by
    unfold r d
    rw [e₁]
    rfl
  have q := hT (lib:=lib) (η:=tolerance A L) (lF:=lF) (lE:=lE) (l₁:=T ⟨M,u,w,false⟩) (l₂:=T ⟨M,d,v,true⟩)
    (l₃:=T ⟨M,rows L u s,v,false⟩) (l₄:=T ⟨M,s,w,true⟩) (M:=M) (r:=r) (h:=s-u) (w:=w) (g:=g) (E:=E)
    (G₁:=G ⟨M,u,w,false⟩) (G₂:=G ⟨M,d,v,true⟩)
    (G₃:=G ⟨M,rows L u s,v,false⟩) (G₄:=G ⟨M,s,w,true⟩)
    hl (scale_ok h hb).2.1 hL hΔ (by unfold r; omega) (by unfold r; omega)
  dsimp only at q
  rw [e] at q
  have hδ : 0 ≤ tolerance A L := (Real.exp_pos _).le
  exact (q hv hvw hcap (move e₁ a _) (b _) (move e₂ f _) (move e₃ k _) hδ (child' _) hf).2 le_rfl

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
        (fullScript L M u s w T lE lF) (4*F+3*W+V) (max (peak M (s+w) G) (max HE HF)) := by
  obtain ⟨C,c,hc⟩ := billed_physical A B ha
  refine ⟨C,c,?_⟩
  intro lib L M u s w Q F G V W g E HE HF lE lF h hb hl hL hu hv he hw hf
  obtain ⟨T,ht,ht'⟩ := compile_units h hu
  exact ⟨T,ht',audit (hc h hb hl hL ht he hf) (mixed_bound ht' hv hw)⟩

end FourierSchur.RowRecursionLedger

end
end

-- Row Recursion Ledger Uniform
section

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
        (3*g+C*N*L^c) (Real.exp (-(A*L))) (triple l) := by
  obtain ⟨C,c,h⟩ := rectangle 1 B (by norm_num)
  refine ⟨|C|,2*c,?_⟩
  intro A ha lib l N d v L g he hd hv hl hh hm hf
  have hp := precision_grow ha hl
  have hr := h (lib:=lib) (l:=l) (L:=A*L) (g:=g) he hd hv (hl.trans hp)
    (hm.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp hb)))
  rw [one_mul] at hr
  exact weaken_move (hr hf) (add_le_add le_rfl (precision_cost ha hh C N c)) le_rfl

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
        (δ + Real.exp (-(A*L))) (l.reverse ++ (triple lF).reverse) := by
  obtain ⟨C,c,proj⟩ := projected_fourier 1 B (by norm_num)
  refine ⟨|C|,2*c,?_⟩
  intro A ha lib l lF M d v w L g t G δ hd hv hvw hl hh hm hδ hc hf r h W
  have hp := precision_grow ha hl
  have hr := proj (lF:=lF) (L:=A*L) (g:=g) hd hv hvw (hl.trans hp)
    (hm.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp hb))) hδ hc
  rw [one_mul] at hr
  exact weaken_move (hr hf) (add_le_add le_rfl (add_le_add le_rfl
    (add_le_add le_rfl (precision_cost ha hh C (d*v) c)))) le_rfl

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
      (chain l₁ l₂ l₃ l₄ lE lF)) := by
  obtain ⟨C,c,decode⟩ := projected_uniform B hB
  refine ⟨C,c,?_⟩
  intro A ha lib l₁ l₂ l₃ l₄ lE lF M r Δ h w L g G₁ G₂ G₃ G₄ E η hL hb hA hΔ hu hs t v δ hv hvw hn c₁ c₂ c₃ c₄ hη child hf
  have hl : 1 ≤ L := by linarith
  have hd : 2 ≤ 2*Δ := by omega
  have hr : r+2*Δ ≤ 2*M := by omega
  have ht : 1 < t := parameter_gt hl hΔ
  have ht' := zero_lt_one.trans ht
  have hδ : 0 ≤ δ := (Real.exp_pos _).le
  have he : ((2*Δ*v:ℕ):ℝ) ≤ Real.exp (B*L) := (Nat.cast_le.mpr hn).trans hb
  let wt := fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖
  have a := Step.local_gates lib (RowRecursion.Step.of_reach (weight:=wt)
    (RowRecursionLength.extension_entry (by omega) hr h w))
  have b := shift (by omega) hd hr h hδ c₁
  have f := (a.trans b).trans (Step.local_gates lib (printed_prefix hl hb hA hΔ hu hs w))
  rw [zero_add] at f
  have dm := decode (A:=A+1) (by linarith) hd hv hvw hl (by linarith) he hδ c₂ hf (r:=r) (h:=h) (W:=w)
  have ds : Step lib wt (packed (M:=M) (h:=h) (w:=w) (r:=r) (by omega : 1 ≤ 2*Δ) t v) (decoded t v)
      (G₂ + (RowRecursionBoundary.price M (2*Δ*v) (2*Δ) + (3*g+C*(2*Δ*v:ℕ)*L^c))) (δ+δ) (l₂.reverse ++ (triple lF).reverse) := by
    obtain ⟨N,hx,hy,u,k,hc,hb',e⟩ := dm.circuit
    refine ⟨N,hx,hy,u,k,hc,hb',fun ψ => ?_⟩
    have eq := e (fun _ : Unit => ψ) (fun _ => 1)
    simp only [Fintype.sum_unique,one_smul] at eq
    exact eq.trans (mul_le_mul_of_nonneg_left (packed_norm hd hr ht' v ψ) (add_nonneg hδ hδ))
  have ins := Step.local_gates lib (RowRecursion.Step.of_reach (weight:=wt)
    (RowRecursionInsert.insert hd hs hn ht w))
  have enc := child_step hl hb hA hΔ hu hs w (add_nonneg hη hδ) child c₃
  have last := tail_step (by omega) hs ht' c₄
  have tail := ((ds.trans ins).trans enc).trans last
  constructor
  · have q := f.trans ((Step.local_gates lib (clean_flag (by omega) t v)).trans tail)
    simp only [chain,List.nil_append,List.append_nil,List.append_assoc] at q ⊢
    apply extension_of_step hd hs
    obtain ⟨N,hx,hy,u,k,hc,hb',e⟩ := q
    refine ⟨N,hx,hy,u,k,hc,hb',fun ψ => (e ψ).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    have hy := eight_errors (A:=A) hL
    dsimp only [δ] at *
    linarith only [hy,hδ]
  · intro hε
    have q := f.plain.trans (guard_suffix (by omega) tail).step
    simp only [chain,List.nil_append,List.append_nil,List.append_assoc] at q ⊢
    apply extension_of_step hd hs
    obtain ⟨N,hx,hy,u,k,hc,hb',e⟩ := q
    refine ⟨N,hx,hy,u,k,hc,hb',fun ψ => (e ψ).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    have hy := eight_errors (A:=A) hL
    dsimp only [δ] at *
    linarith only [hy,hε]

end FourierSchur.RowRecursionLedger

end
end

-- Small Uniform Chronology Keep
section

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
    b ≤ wordAt b w i.val j ∧ wordAt b w i.val j < b+m*w :=
  ⟨by unfold wordAt;omega,wordAt_before b m w _ i.isLt j hj⟩

theorem keeps_table {x : Table w k} (h : Keeps b r v u₀) (ha : a+tableSpan k w ≤ b)
    (hx : TableAt v a x) : TableAt u₀ a x := by
  intro i
  have ht := wordAt_before a k (w+w) _ i.isLt
  constructor
  · intro j hj
    exact (h _ (Or.inl (((split_safe ht).1 _ hj).trans_le ha))).trans ((hx i).1 _ hj)
  · intro j hj
    exact (h _ (Or.inl (((split_safe ht).2 _ hj).trans_le ha))).trans ((hx i).2 _ hj)

theorem keeps_blank (h : Keeps b r v u₀) (hc : b+r ≤ c) (hz : Blank v c t) :
    Blank u₀ c t :=
  fun i hi => (h _ (Or.inr (hc.trans (Nat.le_add_right _ _)))).trans (hz i hi)

theorem keeps_after (h : Keeps b r v u₀) (hc : b+r ≤ c) (hz : Blank v c t) :
    Blank u₀ c t := keeps_blank h hc hz

theorem toggle_prior {x : Arr w m} (h : Toggled b x v u₀)
    (h₁ : Keeps c t v y) (hc : b+m*w ≤ c) :
    ∀ i : Fin m, ∀ j < w, u₀ (wordAt b w i.val j) =
      (y (wordAt b w i.val j) ^^ (x i).val.testBit j) := by
  intro i j hj
  rw [h₁ _ (Or.inl ((wordAt_inside b i j hj).2.trans_le hc))]
  exact h.1 i j hj

def RowChanges (b r : ℕ) (x : Fin k → Arr w m) (v u : ℕ → Bool) :=
  (∀ j : Fin k, j.val < r → ∀ i : Fin m, ∀ l < w,
    u (wordAt (b+j.val*(m*w)) w i.val l) =
      (v (wordAt (b+j.val*(m*w)) w i.val l) ^^ (x j i).val.testBit l)) ∧
  Keeps b (r*(m*w)) v u

theorem row_initial (b : ℕ) (x : Fin k → Arr w m) (v : ℕ → Bool) : RowChanges b 0 x v v :=
  ⟨fun j hj => (Nat.not_lt_zero _ hj).elim,fun _ _ => rfl⟩

theorem row_next {x : Fin k → Arr w m} (h : RowChanges b r x v u₀)
    (hr : r < k) (hp : Toggled (b+r*(m*w)) (x ⟨r,hr⟩) u₀ y) :
    RowChanges b (r+1) x v y := by
  constructor
  · intro j hj i l hl
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj'|hj'
    · have ht := Nat.mul_le_mul_right (m*w) hj'
      rw [Nat.succ_mul] at ht
      have hu := (wordAt_inside (b+j.val*(m*w)) i l hl).2
      rw [hp.2 _ (Or.inl (by omega))]
      exact h.1 j hj' i l hl
    · have he : j = ⟨r,hr⟩ := Fin.ext hj'
      subst j
      have ht := (wordAt_inside (b+r*(m*w)) i l hl).1
      exact (hp.1 i l hl).trans (congrArg (fun a => a ^^ _) (h.2 _ (Or.inr ht)))
  · intro i hi
    rw [Nat.succ_mul] at hi
    exact (hp.2 i (by omega)).trans (h.2 i (by omega))

theorem row_filled {x : Fin k → Arr w m} (h : RowChanges b k x v u₀)
    (hz : Blank v b (inputSpan k m w)) :
    ∀ j : Fin k, WordsAt u₀ (b+j.val*(m*w)) (x j) := by
  intro j i l hl
  rw [h.1 j j.isLt i l hl]
  have hi := valueColumn_ready k (w:=w) i _ j.isLt _ hl
  have he : wordAt (b+j.val*(m*w)) w i.val l = b+valueColumn m w i.val j.val l := by
    simp only [wordAt,valueColumn,Nat.add_assoc]
  rw [he,hz _ hi,Bool.false_xor]

end FourierSchur.SmallUniform

end
end

-- Row Halving Paid Weighted
section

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
    ((c.flatMap (emit T)).map w).sum = ((c.flatMap T).map w).sum := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,List.map_append,
      List.sum_append,List.sum_append,ih]
    unfold emit
    split
    · rw [List.map_reverse,List.sum_reverse]
    · rfl

theorem nested_sum (h : Input L M r v) (w : ℕ → ℝ) (J : ℕ) (T : Call → List ℕ)
    (l l' : List ℕ) :
    ((fullbook L M r v J T l l').map w).sum =
      (((calls L M r v J).flatMap T).map w).sum + 3*((l.map w).sum + (l'.map w).sum) := by
  have h₁ := emit_sum (calls L M r v J) w T
  change ((logbook L M r v J T).map w).sum = _ at h₁
  rw [← h₁,exact_order h]
  simp only [fullbook,nested,chain,triple,forward,List.map_append,List.map_reverse,List.map_nil,
    List.sum_append,List.sum_reverse,List.sum_nil]
  ring

theorem Certificate.weighted (h : Certificate lib x y B δ S H l) (hw : Weighted lib w) :
    RoutedBoth x y (B+(l.map w).sum) δ := by
  obtain ⟨N,hx,hy,c,g,hg,hc,_,_,_,_,he⟩ := h
  exact ⟨N,hx,hy,c,(hw.extend.billed hc).trans (add_le_add hg le_rfl),he⟩

theorem Certificate.nested_weight (h : Input L M r v)
    (hc : Certificate lib x y B δ S H (fullbook L M r v J T l l'))
    (hw : Weighted lib w) :
    RoutedBoth x y (B + (((calls L M r v J).flatMap T).map w).sum +
      3*((l.map w).sum + (l'.map w).sum)) δ := by
  have he := hc.weighted hw
  rw [nested_sum h,← add_assoc] at he
  exact he

open RowRecursionPrice (delta width changes)

theorem split_history (h : Input L M r v) (J : ℕ) (T : Call → List ℕ) (l l' : List ℕ) :
    ∃ before after : List Call, calls L M r v J = before ++ after ∧
      before.length = 2*J+2 ∧ after.length = 2 ∧
      fullbook L M r v J T l l' = before.flatMap (emit T) ++
        (triple l).reverse ++ triple l' ++ after.flatMap (emit T) := by
  let w := width M r v
  let pre := loop L M r v J ++ [undo L r v ⟨M,base L r,v,true⟩,
    undo L r v ⟨M,height L r,w,false⟩]
  let post := [undo L r v ⟨M,2*delta L r,w,true⟩,undo L r v ⟨M,r,v,false⟩]
  have hh : RowRecursionPrice.rows L r (base L r) = height L r := by
    rw [(cut h).2.2.1]
    unfold height
    omega
  have he : calls L M r v J = pre ++ post := by
    unfold pre
    rw [calls,changes,hh,List.append_assoc]
    rfl
  have hl := call_count L M r v J
  rw [he,List.length_append,show post.length = 2 from rfl] at hl
  refine ⟨pre,post,he,by omega,rfl,?_⟩
  unfold pre post
  rw [List.flatMap_append,loop_eq]
  simp [fullbook,nested,chain,last,emit,undo,w,List.reverse_append,List.append_assoc]

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Paid Whole
section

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
      (((M:ℝ)/r)*polynomial L t) (allot A L) T := by
  obtain ⟨B₀,hB₀,hs⟩ := devices
  refine ⟨B₀,hB₀,?_⟩
  intro L M r v J b t lib A B h ha hl hB hA hb hw he hn hN ht hp
  obtain ⟨_,_,_,_,_,hd⟩ := hs hn hN
  have hv := fixed_clock h ha hl hB hb hw he
  have herr : Real.exp (-((L^2:ℕ):ℝ)) ≤ allot A L := by
    rw [allot,Real.exp_le_exp,neg_le_neg_iff,Nat.cast_pow,pow_two]
    exact mul_le_mul_of_nonneg_right hA (by positivity)
  refine compile_units (G:=polynomial L t) h (fun a hc => (hv a hc).2.2.2.1) ?_
  intro a hc hd'
  have hs := hd (hv a hc) (alphabet h a hc) ht (hp a hc) herr hd'
  rw [(hv a hc).1] at hs
  rw [(hv a hc).1]
  exact hs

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
        (max (((M:ℝ)/r)*polynomial L t) U) (fullbook L M r v J T l l')) := by
  obtain ⟨K,C,e,c,hx⟩ := RowHalvingPaid.recursive A B hB
  obtain ⟨B₀,_,hs⟩ := assemble
  refine ⟨K,C,B₀,e,c,?_⟩
  intro lib L M r v t h ha hl hL hn hN ht J codes
  obtain ⟨b,hj,hw,he,hlen,hcodes,huse⟩ := hx (lib:=lib) h ha hl hL
  have hA : 0 ≤ (A:ℝ) := by positivity
  have h4 : 4 ≤ L := by exact_mod_cast (by linarith : 4 ≤ (L:ℝ))
  obtain ⟨h₁,h₂,h₃⟩ := six h
  refine ⟨hlen,hcodes,h₁,h₂,h₃,?_⟩
  intro hp
  obtain ⟨T,hT⟩ := hs h ha h4 (by linarith) (by linarith) hl hw he hn hN ht hp
  refine ⟨T,hT,?_⟩
  intro Y Z U g g' l l' hf hf' hy hz
  have hx := huse hT hf hf' hy hz
  have hq : (2*J+4)*(M*polynomial L t) ≤ localWork L M t := by
    exact (Nat.mul_le_mul_right _ (total_calls h4 hl hj hw)).trans_eq (by unfold localWork; ring)
  refine hx.mono (add_le_add (add_le_add ?_ le_rfl) le_rfl)
    (Nat.add_le_add hq le_rfl) le_rfl le_rfl
  exact_mod_cast hq

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Paid Universal
section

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
        (RowHalvingPaid.endCost L M r v Q g g' K C e c) (loss (A+1) L) (nested L M r v T l l') := by
  obtain ⟨K,e,hE⟩ := RowRecursionLedger.rectangle_uniform B hB
  obtain ⟨C,c,hT⟩ := RowRecursionLedger.recursive_uniform B hB
  refine ⟨K,C,e,c,?_⟩
  intro A hA lib L M r v J Q F g g' H l l' T h ha hl hL hs hf hf'
  obtain ⟨_,_,_,_,_,hd,hq,_,hb⟩ := data h
  obtain ⟨hr,hb',_,hv,hv'⟩ := cut h
  have hm := h.site
  have hu : 8*delta L r ≤ retained L r + 2*delta L r := by omega
  have hp : retained L r + (2*delta L r + delta L r) ≤ 2*M := by omega
  obtain ⟨hd',harea,hcap⟩ := child_fit h
  have he : Encoder lib M (height L r) (width M r v) (le_trans (by decide) hd')
      (3*g+K*(rect L M r v)*(L:ℝ)^e) (allot A L) (triple l) := by
    rw [Encoder,hcap]
    exact hE (by linarith : 1 ≤ A+1+1+1) harea.symm hd' hv (by linarith : 1 ≤ (L:ℝ)) (by linarith)
      ((Nat.cast_le.mpr (areas h).2.2.2.2.2.1).trans (terminal_scale h ha).1) (hf.restrict hv')
  obtain ⟨a,b,d,f⟩ := RowHalvingPaid.terminal h hs
  have hc : CutWidth.cutoff M (retained L r + 2*delta L r) v = width M r v := by rw [hr]; rfl
  let p := last L M r v T
  let w' := width M r v
  have hη : 0 ≤ allot A L := (Real.exp_pos _).le
  have use := hT (by linarith : 1 ≤ A+1+1) (lib:=lib) (r:=retained L r) (h:=delta L r) (w:=v) (g:=g')
    (G₁:=Q) (G₂:=Q) (G₃:=Q) (G₄:=Q) (η:=allot A L)
    (l₁:=p r v false) (l₂:=p (2*delta L r) w' true)
    (l₃:=p (height L r) w' false) (l₄:=p (base L r) v true) (lE:=triple l) (lF:=l')
    (E:=3*g+K*(rect L M r v)*(L:ℝ)^e) hl
    (terminal_scale h ha).1 hL hd hu hp
  dsimp only at use
  rw [hc] at use
  have hx := use hv hv' (areas h).2.2.2.2.1 (a _) (b _) (d _) (f _) hη
    he hf'
  exact weaken hx.1 (last_error (by linarith : 1 ≤ (L:ℝ)) A)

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
        (max (((M:ℝ)/r)*polynomial L t) U) (fullbook L M r v J T l l')) := by
  obtain ⟨K,C,e,c,hend⟩ := nested_uniform B hB
  obtain ⟨B₀,_,hs⟩ := devices
  refine ⟨K,C,B₀,e,c,?_⟩
  intro A lib L M r v t h ha hl hL hn hN ht J codes
  have hA : 0 ≤ (A:ℝ) := by positivity
  obtain ⟨hpow,hbig,hr,_⟩ := data h
  have hm := (terminal_scale h ha).1
  have hl' : 7 ≤ (L:ℝ) := by linarith
  obtain ⟨j,b,hmin,hfit,hb,hw,he,_,hphys⟩ := traced_assembly lib hr h.site
    (by omega : 16 ≤ L^5) hbig hA hB hl hm v
  have hj : j = J := explicitJ_eq (by omega) hmin hfit
  subst j
  have hcodes : codes.map decode = calls L M r v J := callCode_eq ..
  have hlen : codes.length = 2*J+4 := by rw [← List.length_map (f:=decode),hcodes,call_count]
  have h4 : 4 ≤ L := by exact_mod_cast (by linarith : 4 ≤ (L:ℝ))
  obtain ⟨h₁,h₂,h₃⟩ := six h
  refine ⟨hlen,hcodes,h₁,h₂,h₃,?_⟩
  intro hp
  obtain ⟨_,_,_,_,_,hd⟩ := hs hn hN
  have hv := fixed_clock h ha h4 (by linarith) hl hw he
  have herr : Real.exp (-((L^2:ℕ):ℝ)) ≤ allot A L := by
    rw [allot,Real.exp_le_exp,neg_le_neg_iff,Nat.cast_pow,pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hg : Units lib L M r v J (M*polynomial L t) (M*polynomial L t)
      (polynomial L t) (allot A L) := by
    intro a hc hd'
    have hy := hd (hv a hc) (alphabet h a hc) ht (hp a hc) herr hd'
    rw [(hv a hc).1] at hy
    rw [(hv a hc).1]
    exact hy
  obtain ⟨T,hT⟩ := compile_units h (fun a hc => (hv a hc).2.2.2.1) hg
  refine ⟨T,hT,?_⟩
  intro Y Z U g g' l l' hf hf' hy hz
  let Q := M*polynomial L t
  have last := hend hA h ha hl' hL hT hf hf'
  have hx := hphys (fun _ => Q) (fun _ => Q)
    (upper L M r v T) (lower L M r v T)
    (RowHalvingPaid.endCost L M r v Q g g' K C e c) (nested L M r v T l l')
    (RowHalvingPaid.pairs h hT) last
  have hrec := certify (hx.mono (ordinary h ha hb hw he Q g g' K C e c) le_rfl)
    (fullbook_bound h hT hy hz)
  have hq : (2*J+4)*(M*polynomial L t) ≤ (M * L^2 * polynomial L t:ℕ) := by
    exact (Nat.mul_le_mul_right _ (total_calls h4 hl hb hw)).trans_eq (by ring)
  refine hrec.mono (add_le_add (add_le_add ?_ le_rfl) le_rfl)
    (Nat.add_le_add hq le_rfl) le_rfl le_rfl
  exact_mod_cast hq

end FourierSchur.RowHalvingPaid

end
end

-- Small Uniform Chronology Query Area
section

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

theorem capped_eq (hj : j < blocks k) : cappedRow k j = j := min_eq_left (by omega)
theorem capped_lt (k j : ℕ) : cappedRow k j < blocks k :=
  (min_le_right ..).trans_lt (by have := SmallValid.blocks_pos k;omega)

theorem report_start_le (c k w m j : ℕ) :
    reportStart c k w m j+m*w ≤ stageStart c k w m := by
  have h := Nat.mul_le_mul_right (m*w) (capped_lt k j)
  rw [Nat.succ_mul] at h
  rw [reportStart,Nat.add_assoc]
  exact Nat.add_le_add_left h _

theorem report_window (h : QueryArea N a b c k w m) (j : ℕ) :
    Windows N a (tableSpan k w) (reportStart c k w m j) (m*w)
      (stageStart c k w m) (lookupSteps k w m) := by
  obtain ⟨_,hm,hw,hs,_,ha,_,hn,hN⟩ := h
  refine ⟨Nat.mul_pos hm hw,Or.inl (ha.trans (Nat.le_add_right _ _)),
    ha.trans (Nat.le_add_right _ _),report_start_le _ _ _ _ _,?_,hN⟩
  rw [stageStart,Nat.add_assoc]
  exact (Nat.add_lt_add_left (shared_space hm hs).1 c).trans_le hn

theorem reduce_window (h : QueryArea N a b c k w m) :
    Windows N c (inputSpan (blocks k) m w) b (m*w)
      (stageStart c k w m) (reduceCost (blocks k) m w) := by
  obtain ⟨_,hm,hw,hs,_,_,hb,hn,hN⟩ := h
  refine ⟨Nat.mul_pos hm hw,Or.inr hb,le_rfl,hb.trans (Nat.le_add_right _ _),?_,hN⟩
  rw [stageStart,Nat.add_assoc]
  exact (Nat.add_lt_add_left (shared_space hm hs).2 c).trans_le hn

def chunkGate (h : QueryArea N a b c k w m) (Q : ℕ → ℕ) (j : ℕ) :=
  reportEmit h.1 (cappedRow k j) Q (report_window h j)
def firstGates (h : QueryArea N a b c k w m) (Q : ℕ → ℕ) :=
  (List.range (blocks k)).flatMap (chunkGate h Q)
def chunkQuery (h : QueryArea N a b c k w m) (Q : ℕ → ℕ) :=
  firstGates h Q ++ reduceEmit (reduce_window h) ++ firstGates h Q

theorem row_zeroed {x : Fin k → Arr w m} {v y : ℕ → Bool}
    (h : RowChanges c k x v y) (hx : ∀ j : Fin k, WordsAt v (c+j.val*(m*w)) (x j)) :
    Blank y c (inputSpan k m w) := by
  intro i hi
  unfold inputSpan at hi
  have hw : 0 < m*w := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at hi
  let j : Fin k := ⟨i/(m*w),(Nat.div_lt_iff_lt_mul hw).mpr hi⟩
  have hm : 0 < w := Nat.pos_of_ne_zero (by intro hf; simp [hf] at hw)
  have hr := Nat.mod_lt i hw
  let l : Fin m := ⟨i%(m*w)/w,(Nat.div_lt_iff_lt_mul hm).mpr hr⟩
  have hb := Nat.mod_lt (i%(m*w)) hm
  have ht := h.1 j j.isLt l _ hb
  rw [hx j l _ hb,Bool.xor_self,wordAt,Nat.add_assoc,
    show w*l.val+i%(m*w)%w=i%(m*w) from Nat.div_add_mod _ _] at ht
  have he : c+j.val*(m*w)+i%(m*w) = c+i := by
    rw [Nat.add_assoc,Nat.mul_comm j.val]
    exact congrArg (c+·) (Nat.div_add_mod i (m*w))
  rw [he] at ht
  exact ht

end FourierSchur.SmallUniform

end
end

-- Permutation Network Device
section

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

theorem raw_weighted (P : Driver) : Weighted (Under (raw P)) (charge P) := by
  have hh : Weighted (raw P) (fun k => ((P k).2.length:ℝ)) := by
    intro n k c hc
    exact (congrArg (fun u : Device => (u.2.length:ℝ))
      (show (⟨n,c⟩ : Device) = P k from hc)).le
  intro n b c hc
  unfold charge
  cases hc with
  | plain hx =>
    have h := hh.extend _ _ _ hx
    exact h.trans (by linarith [Nat.cast_nonneg (α:=ℝ) (P b).2.length])
  | guarded hx hd _ =>
    refine (Nat.cast_le.mpr hd).trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (hh.extend _ _ _ hx) (by norm_num)

/-- This is a premise about a specified narrow device, including its ancillas. -/
def Child (v : Device) (n w : ℕ) (η : ℝ) : Prop :=
  let T := narrow Main.data n w
  ∃ a : ℕ, ∃ c : Circuit (T.wires+a), (⟨_,c⟩ : Device) = v ∧
    ∀ x y, T.valid x y → ‖x‖ = 1 →
      ‖run c (clean T.wires a x) - clean T.wires a y‖ ≤ η

theorem Child.bill {P : Driver} {k n w : ℕ} {η : ℝ} (h : Child (P k) n w η) :
    Fourier (raw P) n w 0 η [k] := by
  obtain ⟨a,c,hc,he⟩ := h
  exact ⟨a,c,0,by simp,.call (.seed hc),he⟩

theorem child_of_has {n w : ℕ} {η g : ℝ}
    (h : (narrow Main.data n w).has g η) :
    ∃ v : Device, Child v n w η ∧ (v.2.length:ℝ) ≤ g := by
  obtain ⟨a,c,hc,he⟩ := h
  exact ⟨⟨_,c⟩,⟨a,c,rfl,he⟩,hc⟩

def slots (f : Call → ℕ) (a : Call) := [f a+2]

def actualCost (T : Driver) (x y : Device) (f : Call → ℕ) (as : List Call) : ℝ :=
  22*(as.map (fun a => ((T (f a)).2.length:ℝ))).sum +
    66*((x.2.length:ℝ)+y.2.length)

theorem price_exact {L M r v : ℕ} (h : Input L M r v) (J : ℕ)
    (T : Driver) (x y : Device) (f : Call → ℕ) :
    ((fullbook L M r v J (slots f) [0] [1]).map (charge (devices T x y))).sum =
      actualCost T x y f (calls L M r v J) := by
  rw [RowHalvingPaid.nested_sum h]
  have hl (as : List Call) :
      ((as.flatMap (slots f)).map (charge (devices T x y))).sum =
        22*(as.map (fun a => ((T (f a)).2.length:ℝ))).sum := by
    induction as with
    | nil => simp
    | cons a as ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih]
      simp [slots,charge,devices,mul_add]
  rw [hl]
  simp only [actualCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    charge,devices]
  ring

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
    (hp : (w.map (charge P)).sum = price) : Executed P x y B δ w price := by
  obtain ⟨N,hn,hm,c,g,hg,hc,hd,_,_,_,he⟩ := h
  have hb := ((raw_weighted P).extend.billed hc).trans (add_le_add hg hp.le)
  exact ⟨N,hn,hm,c,g,hg,hc,hd,hb,by rw [dagger_cost]; exact hb,he⟩

end FourierSchur.PermutationNetwork

end
end

-- Small Uniform Chronology Query Run
section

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
      Toggled (c+j.val*(m*w)) (reports h.1 x q j) (observe s) (observe y) := by
  obtain ⟨y,hy,hv⟩ := report_run h.1 j hq (report_window h j.val) s hz hx
  refine ⟨y,?_,?_⟩
  · rw [chunkGate,capped_eq j.isLt]
    exact hy
  · rwa [reportStart,capped_eq j.isLt] at hv

theorem first_run (h : QueryArea N a b c k w m) (hq : ∀ i : Fin m, Q i.val = (q i).val)
    (s : Bits N) (hz : Blank (observe s) (stageStart c k w m) (lookupSteps k w m))
    (hx : TableAt (observe s) a x) (r : ℕ) (hr : r ≤ blocks k) :
    ∃ y, run ((List.range r).flatMap (chunkGate h Q)) (ket s) = ket y ∧
      RowChanges c r (reports h.1 x q) (observe s) (observe y) := by
  induction r with
  | zero => exact ⟨s,rfl,row_initial _ _ _⟩
  | succ r ih =>
    obtain ⟨y,hy,hv⟩ := ih (by omega)
    have ha := h.2.2.2.2.2.1
    have hc : c+r*(m*w) ≤ stageStart c k w m :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_succ_le hr)) _
    obtain ⟨z,hz',ht⟩ := chunk_run h ⟨r,hr⟩ hq y (keeps_blank hv.2 hc hz) (keeps_table hv.2 ha hx)
    refine ⟨z,?_,row_next hv hr ht⟩
    rw [List.range_succ,List.flatMap_append,run_append,hy,List.flatMap_singleton]
    exact hz'

theorem area_clear (h : QueryArea N a b c k w m) {s : Bits N}
    (hz : Blank (observe s) c (scratch k w m)) :
    Blank (observe s) c (inputSpan (blocks k) m w) ∧
    Blank (observe s) (stageStart c k w m) (lookupSteps k w m) ∧
    Blank (observe s) (stageStart c k w m) (reduceCost (blocks k) m w) := by
  have hs := shared_space h.2.1 h.2.2.2.1
  refine ⟨fun i hi => hz _ (by omega),?_,?_⟩
  all_goals
    intro i hi
    rw [stageStart,Nat.add_assoc]
    exact hz _ (by omega)

theorem keeps_restored {v x y z : ℕ → Bool} {t : ℕ}
    (hb : b+m*w ≤ c) (hv : Blank v c t) (hz : Blank z c t)
    (hx : Keeps c t v x) (hh : Keeps b (m*w) x y) (hy : Keeps c t y z) :
    Keeps b (m*w) v z := by
  intro i hi
  by_cases he : i < c ∨ c+t ≤ i
  · rw [hy i he,hh i hi,hx i he]
  · rw [show i=c+(i-c) by omega,hz _ (by omega),hv _ (by omega)]

theorem chunkQuery_run (h : QueryArea N a b c k w m)
    (hq : ∀ i : Fin m, Q i.val = (q i).val) (s : Bits N)
    (hx : TableAt (observe s) a x) (hz : Blank (observe s) c (scratch k w m)) :
    ∃ y, run (chunkQuery h Q) (ket s) = ket y ∧
      Toggled b (query h.1 q x) (observe s) (observe y) := by
  obtain ⟨ha,hb,hc⟩ := area_clear h hz
  have hp := h.2.2.2.2.2.1
  have ht := h.2.2.2.2.2.2.1
  obtain ⟨y,hy,hf⟩ := first_run h hq s hb hx _ le_rfl
  have hg := row_filled hf ha
  obtain ⟨z,hz',hr⟩ := reduce_run (reduce_window h) y (keeps_blank hf.2 le_rfl hc) hg
  have hu := keeps_blank hr.2 (ht.trans (Nat.le_add_right _ _)) (keeps_blank hf.2 le_rfl hb)
  have hv := keeps_table hf.2 hp hx
  have hm : TableAt (observe z) a x := by
    have h₀ := h.2.2.2.2.1
    intro i
    have hi := wordAt_before a k (w+w) _ i.isLt
    have ht' (j : ℕ) (hj : j < w+w) : observe z (cellWord a w i.val j) = observe y (cellWord a w i.val j) := by
      apply hr.2
      unfold cellWord
      have h₁ := wordAt_inside a i j hj
      unfold tableSpan at h₀
      omega
    exact ⟨fun j hj => (ht' j (by omega)).trans ((hv i).1 j hj),
      fun j hj => (ht' (w+j) (by omega)).trans ((hv i).2 j hj)⟩
  obtain ⟨p,hp',hh⟩ := first_run h hq z hu hm _ le_rfl
  have h₁ : ∀ j : Fin (blocks k), WordsAt (observe z) (c+j.val*(m*w)) (reports h.1 x q j) := by
    intro j i l hl
    have hd := (wordAt_inside (c+j.val*(m*w)) i l hl).1
    exact (hr.2 _ (Or.inr (ht.trans ((Nat.le_add_right _ _).trans hd)))).trans (hg j i l hl)
  have h₂ := row_zeroed hh h₁
  refine ⟨p,?_,?_,keeps_restored ht ha h₂ hf.2 hr.2 hh.2⟩
  · rw [chunkQuery,run_append,run_append,firstGates,hy,hz',hp']
  · intro i j hj
    have hu' := ((wordAt_inside b i j hj).2.trans_le ht)
    rw [hh.2 _ (Or.inl hu'),hr.1 i j hj,hf.2 _ (Or.inl hu')]
    rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Query Print
section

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
    (chunkGate h Q j).length ≤ 192*firstPass k w m+m*w := by
  have hv := window_cost (report_window h j) (lookup_safe h.1 w m (cappedRow k j) Q)
    (interleave_safe (lookup_before _ _ _))
  change m*w ≤ (chunkGate h Q j).length ∧ _ at hv
  refine ⟨(Nat.mul_pos h.2.1 h.2.2.1).trans_le hv.1,hv.2.trans ?_⟩
  have := lookup_quota h.2.1 h.2.2.2.1
  omega

theorem chunk_range_fee (h : QueryArea N a b c k w m) (Q : ℕ → ℕ) (r : ℕ) :
    r ≤ ((List.range r).flatMap (chunkGate h Q)).length ∧
    ((List.range r).flatMap (chunkGate h Q)).length ≤ r*(192*firstPass k w m+m*w) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hj := chunkGate_fee h Q r
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,Nat.succ_mul]
    omega

theorem query_fee (h : QueryArea N a b c k w m) (Q : ℕ → ℕ) :
    (chunkQuery h Q).length ≤ price k w m := by
  rw [chunkQuery,List.length_append,List.length_append,firstGates]
  have hh := (chunk_range_fee h Q (blocks k)).2
  have ht := (window_cost (reduce_window h) (reduce_safe _ _ _) (interleave_safe (reduced_before _ _ _))).2
  change (reduceEmit (reduce_window h)).length ≤ 12*reduceCost (blocks k) m w+m*w at ht
  have hs := reduce_quota k w m
  simp only [price,SparseLookup.Arr,BitCircuit.width_function,Fintype.card_fin,SortedJoin.width_word]
  omega

variable {A B C W L D F : ℕ → ℕ} {Q : ℕ → ℕ → ℕ}
theorem stageStart_fast (hc : Fast C) (hl : Fast L) (hd : Fast D) (hf : Fast F) :
    Fast (fun q => stageStart (C q) (L q) (F q) (D q)) :=
  nplus hc (inputSpan_fast (blocks_fast.comp hl) hd hf)

theorem firstGates_print (hw : Fast W) (ha : Fast A) (hc : Fast C)
    (hl : Fast L) (hd : Fast D) (hf : Fast F) (hq : BinaryKeys Q)
    (h : ∀ q, QueryArea (W q) (A q) (B q) (C q) (L q) (F q) (D q)) :
    Uniform parameters W (fun q => firstGates (h q) (Q q)) := by
  let U := fun q j => chunkGate (h q) (Q q) j
  apply uniform_range U hw (blocks_fast.comp hl) (fun q => (chunk_range_fee (h q) (Q q) _).1)
  have hv := TMPair.unpair.fst
  have hp := hd.comp hv
  have ht := hf.comp hv
  have hm := hl.comp hv
  have hu := hc.comp hv
  have hj := min_binary TMPair.unpair.snd (subCols_fast.comp hm)
  exact report_print (Q:=fun z => Q z.unpair.1)
    (hw.comp hv) (ha.comp hv) (nplus hu (nprod hj (nprod hp ht)))
    (stageStart_fast hu hm hp ht) hm hp ht hj
    (fun {_ _} hz hi => hq (hv.comp hz) hi) (fun z => (h z.unpair.1).1)
    (fun z => report_window (h z.unpair.1) z.unpair.2)

theorem query_print (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C)
    (hl : Fast L) (hd : Fast D) (hf : Fast F) (hq : BinaryKeys Q)
    (h : ∀ q, QueryArea (W q) (A q) (B q) (C q) (L q) (F q) (D q)) :
    Uniform parameters W (fun q => chunkQuery (h q) (Q q)) := by
  have ht := firstGates_print hw ha hc hl hd hf hq h
  have hu := reduce_print hw hc hb (stageStart_fast hc hl hd hf)
    (blocks_fast.comp hl) hd hf (fun q => reduce_window (h q))
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append ht hu) ht

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Row Keys
section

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
    keyNumbers b k j i.val = (keyList hk j b i).val := by
  cases b
  · let a : Fin (blocks k) := ⟨cappedRow k j,capped_lt k j⟩
    exact (idx_val (chunks hk a i).isLt.le).symm
  · exact (idx_val (Nat.le_of_lt_succ (i.isLt.trans_le (SmallRows.cap_k k)))).symm

theorem keyCount_pos (b : Bool) (k : ℕ) : 0 < keyCount b k := by
  cases b
  · exact SmallValid.span_pos k
  · exact Nat.succ_pos _

theorem digits_pos (hk : 0 < k) : 0 < digits k :=
  Nat.clog_pos (by decide) (by omega)

theorem keyBound (hk : 0 < k) (b : Bool) :
    spanSize k+keyCount b k ≤ 8*2^digits k := by
  have := LabelConversion.fits k
  have := SmallValid.span_le hk
  have := SmallRows.cap_k k
  unfold keyCount
  split <;> omega

def rowDest (k : ℕ) := tableSpan k (digits k)
def rowStage (b : Bool) (k : ℕ) := rowDest k+keyCount b k*digits k
def rowSpace (b : Bool) (k : ℕ) := rowStage b k + scratch k (digits k) (keyCount b k)
theorem rowArea (b : Bool) (hk : 0 < k) :
    QueryArea (rowSpace b k) 0 (rowDest k) (rowStage b k) k (digits k) (keyCount b k) := by
  have hd := digits_pos hk
  have hn := keyCount_pos b k
  have ht : 2 ≤ rowDest k := (Nat.mul_le_mul (show 1 ≤ k from hk) (show 2 ≤ digits k+digits k by omega))
  have hv := Nat.mul_pos hn hd
  refine ⟨hk,hn,hd,keyBound hk b,Or.inl (Nat.zero_add _).le,?_,le_rfl,le_rfl,?_⟩
  · rw [Nat.zero_add]
    exact Nat.le_add_right _ _
  · unfold rowSpace rowStage
    omega

def rowGate (b : Bool) (hk : 0 < k) (j : ℕ) :=
  chunkQuery (rowArea b hk) (keyNumbers b k j)

theorem rowGate_run (b : Bool) (hk : 0 < k) (j : ℕ) {x : Table (digits k) k}
    (s : Bits (rowSpace b k)) (hx : TableAt (observe s) 0 x)
    (hz : Blank (observe s) (rowStage b k) (scratch k (digits k) (keyCount b k))) :
    ∃ y, run (rowGate b hk j) (ket s) = ket y ∧
      Toggled (rowDest k) (query hk (keyList hk j b) x) (observe s) (observe y) :=
  chunkQuery_run (rowArea b hk) (keys_at hk j b) s hx hz

theorem keyCount_fast (b : Bool) : Fast (keyCount b) := by
  cases b
  · exact span_fast
  · exact cap_fast

theorem keyNumbers_fast (b : Bool) {L J : ℕ → ℕ} (hl : Fast L) (hj : Fast J) :
    BinaryKeys (fun q => keyNumbers b (L q) (J q)) := by
  intro z i hz hi
  cases b
  · have hu := hl.comp hz
    have hv := min_binary (hj.comp hz) (subCols_fast.comp hu)
    exact min_binary (nplus hi (nprod (span_fast.comp hu) hv)) (nat_sub.comp (hu.pair (fast_const 1)))
  · exact hi

theorem rowDest_fast : Fast rowDest := tableSpan_fast (fast_id (α:=ℕ)) bits_small.binary
theorem rowStage_fast (b : Bool) : Fast (rowStage b) :=
  nplus rowDest_fast (nprod (keyCount_fast b) bits_small.binary)
theorem rowSpace_fast (b : Bool) : Fast (rowSpace b) :=
  nplus (rowStage_fast b) (scratch_fast (keyCount_fast b))

theorem rowGate_uniform (b : Bool) {L J : ℕ → ℕ} (hl : Fast L) (hj : Fast J) (hk : ∀ q, 0 < L q) :
    Uniform parameters (fun q => rowSpace b (L q)) (fun q => rowGate b (hk q) (J q)) :=
  query_print ((rowSpace_fast b).comp hl) (fast_const 0) (rowDest_fast.comp hl)
    ((rowStage_fast b).comp hl) hl ((keyCount_fast b).comp hl) (bits_small.binary.comp hl)
    (keyNumbers_fast b hl hj) (fun q => rowArea b (hk q))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Rank
section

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

theorem rowPort_ready (k i : ℕ) : Accepts (profileSpan k+2) (digits k) (rowPort k i) := by
  unfold rowPort
  split
  · rename_i hi
    exact (wordAt_before 0 k (digits k) i hi).weaken (by rw [Nat.zero_add];exact Nat.le_add_right _ _)
  · exact fixedWord_safe _ _ _

theorem rowPort_read (h : WordsAt v 0 x) (hz : FixedPair v (profileSpan k)) (i : ℕ) :
    Encodes v (digits k) (rowPort k i) (readRow x i).val := by
  by_cases hi : i < k
  · rw [rowPort,if_pos hi,readRow,dif_pos hi]
    exact h ⟨_,hi⟩
  · rw [rowPort,if_neg hi,readRow,dif_neg hi,idx_val (Nat.zero_le _)]
    exact fixedWord_run hz _ _

theorem rank_next (k i : ℕ) : rankBase k (i+1) = rankMove k i+4*digits k := by
  simp only [rankMove,nextRank,rankBase,Nat.mul_succ,rankSize,Nat.add_assoc]

theorem rank_before (k i : ℕ) : Accepts (rankBase k i) (digits k) (rankWord k i) := by
  cases i with
  | zero => simpa only [rankWord,rankBase,if_true,Nat.mul_zero,Nat.add_zero] using
      fixedWord_safe (profileSpan k) 0 (digits k)
  | succ i =>
    rw [rank_next,rankWord,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
    exact moved_before _ _

theorem rank_safe (k : ℕ) : Live (profileSpan k) (rankCost k) (rankRows k) := by
  apply concat_safe (firstPair_safe _)
  apply tile_safe
  intro i hi
  have hr := rank_before k i
  have hh : profileSpan k+2 ≤ rankBase k i := Nat.le_add_right _ _
  apply concat_safe (compare_safe ((rowPort_ready _ _).weaken hh) ((rowPort_ready _ _).weaken hh))
  apply concat_safe (increment_safe (hr.weaken (Nat.le_add_right _ _)))
  exact move_safe (increment_before _ _) (hr.weaken ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    (by unfold dropFlag; omega)

theorem rank_part (h : Runs (profileSpan k) (rankCost k) (rankRows k) v) (i : ℕ) (hi : i < k) :
    Runs (rankBase k i) (rankSize (digits k)) (rankBody k i) v := tile_run (concat_run h).2 i hi

theorem drop_action (hx : WordsAt v 0 x) (h : Runs (profileSpan k) (rankCost k) (rankRows k) v)
    (i : ℕ) (hi : i < k) : v (dropFlag k i) = dropAt x i := by
  have hr := rowPort_read hx (firstPair_run (concat_run h).1)
  exact compare_result (concat_run (rank_part h i hi)).1 (hr _) (hr _) (readRow x (i+1)).isLt (readRow x i).isLt

theorem ranks_step (i : ℕ) (hi : i < k) :
    (ranks x (i+1)).val =
      if dropAt x i then (SmallValid.incr (ranks x i)).val else (ranks x i).val := by
  rw [ranks,LabelConversion.plus]
  change (BitVec.ofFin (ranks x i) + BitVec.ofFin (if dropAt x i then idx k 1 else idx k 0)).toNat = _
  rw [BitVec.toNat_add]
  change ((ranks x i).val + (if dropAt x i then idx k 1 else idx k 0).val) % _ = _
  split
  · rw [idx_val (by omega : 1 ≤ k)]
    rfl
  · rw [idx_val (Nat.zero_le _),Nat.add_zero,Nat.mod_eq_of_lt (ranks x i).isLt]

theorem ranks_action (hx : WordsAt v 0 x) (h : Runs (profileSpan k) (rankCost k) (rankRows k) v)
    (i : ℕ) (hi : i ≤ k) : Encodes v (digits k) (rankWord k i) (ranks x i).val := by
  induction i with
  | zero =>
    rw [rankWord,if_pos rfl,ranks,idx_val (Nat.zero_le _)]
    exact fixedWord_run (firstPair_run (concat_run h).1) _ _
  | succ i ih =>
    have hp := ih (by omega)
    obtain ⟨ha,hb⟩ := concat_run (concat_run (rank_part h i hi)).2
    have hr := move_result hb (increment_action (r:=ranks x i) hp ha) hp
    rw [drop_action hx h i hi] at hr
    rw [rankWord,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one,ranks_step i hi]
    exact hr

end FourierSchur.SmallUniform

end
end
