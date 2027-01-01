import FourierSchur.CircuitAssembly.Budget
import FourierSchur.Workspace.Core
import FourierSchur.Encodings.RectCreateRoute
import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.ExteriorPowers.WireOperations
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.Workspace.Ledger

-- Main Xor Stack Sweep
section

/-! One frame of the recursion. The formula for the gate string separates
a prologue, two sweeps interleaved with their merge, and an epilogue. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainXor.Stack
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryBinary A2TM
open scoped Classical
variable {R w k n a b c N : ℕ} {K W A B C : ℕ → ℕ}

variable {m p : ℕ}

def hit (F : Map n m) (N : ℕ) (z : Loc) : Circuit N :=
  issue F N z.a z.b z.c

def ok (F : Map n m) (N : ℕ) (z : Loc) : Prop :=
  Windows N z.a n z.b m z.c F.scratch

def start (F : Map n p) (N : ℕ) (z : Loc) : Circuit N :=
  issue F N z.a z.c (z.c+p)

def mergeOut (P : ℕ) (G : Map p m) (N : ℕ) (z : Loc) : Circuit N :=
  issue G N (z.c+P) z.b (z.c+P+p)

def fetch (Q : ℕ) (D : Map p n) (N : ℕ) (z : Loc) : Circuit N :=
  issue D N z.c (z.c+p+Q) (z.c+p+Q+n)

theorem unroll (hR : 0<R) (P : Map n (R*m + R*m)) (Q : Map (R*m) p)
    (D : Fin R → Map (R*m + R*m) (m+m)) (X : Map (m+m) m) (N : ℕ) (z : Loc)
    (h : ok ((Q.comp (Map.repeatPair hR (fun i => X.comp (D i)))).comp P) N z) :
    (∀ i : Fin R, ok X N (child z.c R m i.val)) ∧
    hit ((Q.comp (Map.repeatPair hR (fun i => X.comp (D i)))).comp P) N z =
      start P N z ++
        (let s := (List.finRange R).flatMap fun i =>
           fetch (R*m) (D i) N z ++ hit X N (child z.c R m i.val) ++ fetch (R*m) (D i) N z
         s ++ mergeOut (R*m+R*m) Q N z ++ s) ++ start P N z := by
  let F := fun i => X.comp (D i)
  let T := Map.repeatPair hR F
  have hP := before P (Q.comp T) h
  have hT := before T Q (after P (Q.comp T) h)
  have hQ := after T Q (after P (Q.comp T) h)
  have hF := repeatWindow hR F hT
  have hD (i : Fin R) := before (D i) X (hF i)
  have hX (i : Fin R) := after (D i) X (hF i)
  refine ⟨hX,?_⟩
  have he (i : Fin R) :
      fetch (R*m) (D i) N z ++ hit X N (child z.c R m i.val) ++ fetch (R*m) (D i) N z =
      (F i).gates (hF i) := by
    simp only [fetch,hit,child,issue_gates _ (hD i),issue_gates _ (hX i)]
    rfl
  simp only [he]
  simp only [start,mergeOut,hit,issue_gates _ hP,issue_gates _ hQ,
    issue_gates _ (show Windows _ _ _ _ _ _ _ from h)]
  rfl

variable (hR : 0<R) (M : ℕ → ℕ → ℕ)
  (base : ∀ {w : ℕ}, 0<w → Map (M w 0 + M w 0) (M w 0))
  (pre : ∀ {w : ℕ}, 0<w → ∀ k, Map (M w (k+1) + M w (k+1)) (R*M w k + R*M w k))
  (post : ∀ {w : ℕ}, 0<w → ∀ k, Map (R*M w k) (M w (k+1)))
  (read : ∀ {w : ℕ}, 0<w → ∀ k, Fin R → Map (R*M w k + R*M w k) (M w k + M w k))

def words (hw : 0<w) (N : ℕ) (top : Loc) (d : ℕ) : Words (Gate N) where
  leaf x := hit (base hw) N (addr M R w top d 0 x)
  before k x r :=
    let z := addr M R w top d (k+1) x
    ((if r=0 then start (pre hw k) N z else []) ++
      (if r=R then mergeOut (R*M w k + R*M w k) (post hw k) N z else [])) ++
        fetch (R*M w k) (read hw k (slot hR r)) N z
  after k x r :=
    let z := addr M R w top d (k+1) x
    fetch (R*M w k) (read hw k (slot hR r)) N z ++
      if r+1=2*R then start (pre hw k) N z else []

variable {top : Loc} {d : ℕ}

theorem ok_at (hw : 0<w) (ht : ok (step hR M base pre post read hw d) N top)
    (hk : k≤d) : ∀ x, ok (step hR M base pre post read hw k) N (addr M R w top d k x) := by
  induction hk using Nat.decreasingInduction with
  | self => intro x; simpa only [addr,if_true] using ht
  | of_succ k hk ih =>
    intro x
    have h := (unroll hR (pre hw k) (post hw k) (read hw k)
      (step hR M base pre post read hw k) N _ (ih 0)).1 (slot hR x)
    rw [addr_c _ _ _ _ _ _ _ hk] at h
    rw [addr,if_neg (ne_of_lt hk)]
    exact h

theorem walk (hw : 0<w) (ht : ok (step hR M base pre post read hw d) N top)
    (hk : k≤d) (x : ℕ) :
    (words hR M base pre post read hw N top d).tree (2*R) k x =
      hit (step hR M base pre post read hw k) N (addr M R w top d k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have e := (unroll hR (pre hw k) (post hw k) (read hw k)
      (step hR M base pre post read hw k) N _ (ok_at hR M base pre post read hw ht hk x)).2
    refine Eq.trans ?_ e.symm
    let z := addr M R w top d (k+1) x
    let term := fun i : Fin R =>
      fetch (R*M w k) (read hw k i) N z ++
      hit (step hR M base pre post read hw k) N (child z.c R (M w k) i.val) ++
      fetch (R*M w k) (read hw k i) N z
    refine Eq.trans ?_ (pair_list hR (start (pre hw k) N z)
      (mergeOut (R*M w k+R*M w k) (post hw k) N z) term)
    rw [Words.tree_succ]
    apply List.flatMap_congr
    intro i _
    rw [ih (by omega),addr_child M R w top d k x i hk]
    simp only [words,term,z,slot,List.append_assoc]

theorem flat (hw : 0<w) (ht : ok (step hR M base pre post read hw d) N top) :
    (List.range ((2*R)^d)).flatMap ((words hR M base pre post read hw N top d).row (2*R) d)
    = (step hR M base pre post read hw d).gates ht := by
  have h := walk hR M base pre post read hw ht (Nat.le_refl d) 0
  rw [Words.flatten _ (by omega : 0<2*R),hit] at h
  simp only [Nat.zero_mul,Nat.zero_add,addr,if_true] at h
  exact h.trans (issue_gates _ ht)

theorem space (hw : 0<w) (ht : ok (step hR M base pre post read hw d) N top)
    (hp : ∀ {u a b c : ℕ} (h : Windows u a (M w 0+M w 0) b (M w 0) c (base hw).scratch),
      0<((base hw).gates h).length) :
    (2*R)^d ≤ ((List.range ((2*R)^d)).flatMap
      ((words hR M base pre post read hw N top d).row (2*R) d)).length := by
  apply Words.room
  intro i
  have ho := ok_at hR M base pre post read hw ht (Nat.zero_le d) i
  change 0<(hit (base hw) N (addr M R w top d 0 i)).length
  unfold hit
  change ok (base hw) N (addr M R w top d 0 i) at ho
  rw [issue_gates _ ho]
  exact hp _

end FourierSchur.MainXor.Stack

end
end

-- Main Xor Stack Uniform
section

/-! Compilation of a recursive XOR routine. All addresses are computed
from the original binary parameters and the current depth and branch.
In particular, child printers require no table of the previous calls. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainXor.Stack
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryBinary A2TM
open scoped Classical
variable {R w k n a b c N : ℕ} {K W A B C : ℕ → ℕ}

structure Located (z : ℕ → Loc) : Prop where
  a : Fast (fun q => (z q).a)
  b : Fast (fun q => (z q).b)
  c : Fast (fun q => (z q).c)

theorem Located.comp {z : ℕ → Loc} (h : Located z) (hu : Fast A) :
    Located (fun q => z (A q)) :=
  ⟨h.a.comp hu,h.b.comp hu,h.c.comp hu⟩

theorem choose_loc {z y : ℕ → Loc} (hz : Located z) (hy : Located y)
    (ha : Fast A) (hb : Fast B) :
    Located (fun q => if A q=B q then z q else y q) := by
  have h := nat_eq.comp (ha.pair hb)
  constructor
  · simpa only [apply_ite Loc.a] using A2TM.choose h hz.a hy.a
  · simpa only [apply_ite Loc.b] using A2TM.choose h hz.b hy.b
  · simpa only [apply_ite Loc.c] using A2TM.choose h hz.c hy.c

theorem child_loc {g r : ℕ → ℕ} (R : ℕ) (hc : Fast C) (hg : Fast g) (hr : Fast r) :
    Located (fun q => child (C q) R (g q) (r q)) := by
  have ht := nprod (fast_const R) hg
  have hs := nplus hc (nplus ht ht)
  exact ⟨nplus hs ht,nplus hs (nprod hr hg),nplus (nplus hs ht) (nplus hg hg)⟩

theorem addr_loc (R : ℕ) (M : ℕ → ℕ → ℕ)
    (hM : ∀ {g l : ℕ → ℕ}, Fast g → A2TM.Small l → Fast (fun q => M (g q) (l q)))
    (ho : ∀ {g l : ℕ → ℕ}, Fast g → A2TM.Small l → Fast (fun q => off M R (g q) (l q)))
    {g l x : ℕ → ℕ} {z : ℕ → Loc} (hz : Located z)
    (hg : Fast g) (hK : A2TM.Small K) (hl : A2TM.Small l) (hx : Fast x) :
    Located (fun q => addr M R (g q) (z q) (K q) (l q) (x q)) := by
  have hs := nat_sub.comp ((ho hg hK).pair (ho hg (hl.add (A2TM.Small.const 1))))
  exact choose_loc hz (child_loc R (nplus hz.c hs) (hM hg hl)
    (TMDiv.nat_mod.comp (hx.pair (fast_const R)))) hl.binary hK.binary

variable (hR : 0<R) (M : ℕ → ℕ → ℕ)
  (base : ∀ {w : ℕ}, 0<w → Map (M w 0 + M w 0) (M w 0))
  (pre : ∀ {w : ℕ}, 0<w → ∀ k, Map (M w (k+1) + M w (k+1)) (R*M w k + R*M w k))
  (post : ∀ {w : ℕ}, 0<w → ∀ k, Map (R*M w k) (M w (k+1)))
  (read : ∀ {w : ℕ}, 0<w → ∀ k, Fin R → Map (R*M w k + R*M w k) (M w k + M w k))

variable
  (hM : ∀ {g l : ℕ → ℕ}, Fast g → A2TM.Small l → Fast (fun q => M (g q) (l q)))
  (ho : ∀ {g l : ℕ → ℕ}, Fast g → A2TM.Small l → Fast (fun q => off M R (g q) (l q)))
  (hs : ∀ {g l : ℕ → ℕ}, Fast g → A2TM.Small l → ∀ hw : ∀ q, 0<g q,
    Fast (fun q => (step hR M base pre post read (hw q) (l q)).scratch))
  (hb : ∀ {g : ℕ → ℕ}, Fast g → ∀ hw : ∀ q, 0<g q,
    Printed (fun q => base (hw q)))
  (hp : ∀ {g l : ℕ → ℕ}, A2TM.Small g → A2TM.Small l → ∀ hw : ∀ q, 0<g q,
    Printed (fun q => pre (hw q) (l q)))
  (hm : ∀ {g l : ℕ → ℕ}, A2TM.Small g → A2TM.Small l → ∀ hw : ∀ q, 0<g q,
    Printed (fun q => post (hw q) (l q)))
  (hr : ∀ {g l : ℕ → ℕ}, Fast g → A2TM.Small l → ∀ hw : ∀ q, 0<g q,
    ∀ {r : ℕ → Fin R}, Fast (fun q => (r q).val) →
    Printed (fun q => read (hw q) (l q) (r q)))
  (hpos : ∀ {w : ℕ} (hw : 0<w) {N a b c : ℕ}
    (h : Windows N a (M w 0+M w 0) b (M w 0) c (base hw).scratch),
    0<((base hw).gates h).length)

include hM ho hb hp hm hr in
theorem emit_frames {g : ℕ → ℕ} (hg : A2TM.Small g) (hK : A2TM.Small K) (hw : ∀ q, 0<g q)
    {z : ℕ → Loc} (hW : Fast W) (hz : Located z) :
    Generated (fun i => words hR M base pre post read (hw i) (W i) (z i) (K i)) := by
  have body (u k x r : ℕ → ℕ) (hu : Fast u) (hk : A2TM.Small k) (hx : Fast x) (hv : Fast r) :
      let a := fun q => addr M R (g (u q)) (z (u q)) (K (u q)) (k q + 1) (x q)
      Uniform parameters (fun q => W (u q))
        (fun q => start (pre (hw (u q)) (k q)) (W (u q)) (a q)) ∧
      Uniform parameters (fun q => W (u q))
        (fun q => mergeOut (R*M (g (u q)) (k q)+R*M (g (u q)) (k q))
          (post (hw (u q)) (k q)) (W (u q)) (a q)) ∧
      Uniform parameters (fun q => W (u q))
        (fun q => fetch (R*M (g (u q)) (k q))
          (read (hw (u q)) (k q) (slot hR (r q))) (W (u q)) (a q)) := by
    have hg' := hg.comp hu
    have ha := addr_loc R M hM ho (hz.comp hu) hg'.binary (hK.comp hu)
      (hk.add (A2TM.Small.const 1)) hx
    have hn := hM hg'.binary hk
    have ht := nprod (fast_const R) hn
    have hP := nplus ha.c (nplus ht ht)
    have hQ := nplus hP ht
    refine ⟨?_,?_,?_⟩
    · exact issue_print (F:=fun q => pre (hw (u q)) (k q))
        (fun v h => hp (hg'.comp h) (hk.comp h) (fun q => hw (u (v q))))
        (hW.comp hu) ha.a ha.c hP
    · exact issue_print (F:=fun q => post (hw (u q)) (k q))
        (fun v h => hm (hg'.comp h) (hk.comp h) (fun q => hw (u (v q))))
        (hW.comp hu) hP ha.b hQ
    · exact issue_print (F:=fun q => read (hw (u q)) (k q) (slot hR (r q)))
        (fun v h => hr (hg'.binary.comp h) (hk.comp h) (fun q => hw (u (v q)))
          (r:=fun q => slot hR (r (v q))) (TMDiv.nat_mod.comp ((hv.comp h).pair (fast_const R))))
        (hW.comp hu) ha.c hQ (nplus hQ (nplus hn hn))
  constructor
  · intro u x hu hx
    have ha := addr_loc R M hM ho (hz.comp hu) (hg.binary.comp hu) (hK.comp hu) (A2TM.Small.const 0) hx
    exact issue_print (F:=fun q => base (hw (u q)))
      (fun v h => hb (hg.binary.comp (hu.comp h)) (fun q => hw (u (v q))))
      (hW.comp hu) ha.a ha.b ha.c
  · intro u k x r hu hk hx hv
    obtain ⟨h₀,h₁,h₂⟩ := body u k x r hu hk hx hv
    exact TMAdjoint.uniform_append (TMAdjoint.uniform_append
      (when_eq (hW.comp hu) hv (fast_const 0) h₀) (when_eq (hW.comp hu) hv (fast_const R) h₁)) h₂
  · intro u k x r hu hk hx hv
    obtain ⟨h₀,_,h₂⟩ := body u k x r hu hk hx hv
    exact TMAdjoint.uniform_append h₂ (when_eq (hW.comp hu)
      (nplus hv (fast_const 1)) (fast_const (2*R)) h₀)

include hM ho hs hb hp hm hr hpos in
theorem printed {g l : ℕ → ℕ} (hg : A2TM.Small g) (hl : A2TM.Small l) (hw : ∀ q, 0<g q) :
    Printed (fun q => step hR M base pre post read (hw q) (l q)) := by
  have h := hM hg.binary hl
  refine ⟨nplus h h,h,hs hg.binary hl hw,?_⟩
  intro W A B C hW hA hB hC win
  let z : ℕ → Loc := fun i => ⟨A i,B i,C i⟩
  have hz : Located z := ⟨hA,hB,hC⟩
  let D := fun i => words hR M base pre post read (hw i) (W i) (z i) (l i)
  have ht (i : ℕ) : ok (step hR M base pre post read (hw i) (l i)) (W i) (z i) := win i
  have he : (fun i => (step hR M base pre post read (hw i) (l i)).gates (win i)) =
      fun i => (List.range ((2*R)^l i)).flatMap ((D i).row (2*R) (l i)) := by
    funext i
    exact (flat hR M base pre post read (hw i) (ht i)).symm
  rw [he]
  refine print_walk (D:=D) (2*R) hW hl
    (emit_frames hR M base pre post read hM ho hb hp hm hr hg hl hw hW hz) ?_
  intro i x
  have h₀ := ok_at hR M base pre post read (hw i) (ht i) (Nat.zero_le _) x
  change 0<(hit (base (hw i)) (W i) (addr M R (g i) (z i) (l i) 0 x)).length
  unfold hit
  erw [issue_gates _ h₀]
  exact hpos _ _

end FourierSchur.MainXor.Stack

end
end

-- Main Tensor Live Index
section

/-! Specialization of the MainSwap address order to distinct labels.
Multiplicities disappear before ranking, so the new rank is bounded by
the number of used addresses. The first k wires retain their old names. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainTensor.Live

open Model Model.Generation Control
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {xs : List ℕ}

theorem named (g : Gate n) (hg : g ∈ U) (i : Fin g.active) :
    (g.wires (.inl i)).val ∈ labels U := by
  rw [← TMParse.wire_valid,labels,List.mem_dedup,List.mem_append]
  have hi := i.isLt
  have ha := g.arity
  rcases (by omega : i.val = 0 ∨ i.val = 1) with h|h
  · exact Or.inl (List.mem_map.mpr ⟨g,hg,by rw [h]⟩)
  · exact Or.inr (List.mem_map.mpr ⟨g,hg,by rw [h]⟩)

def rank (xs : List ℕ) (i : ℕ) := (xs.filter (fun x => decide (x < i))).length

theorem rank_mono (xs : List ℕ) (h : i ≤ j) : rank xs i ≤ rank xs j := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [rank,List.filter_cons,decide_eq_true_eq] at *
    split_ifs <;> (try simp only [List.length_cons]) <;> omega

theorem rank_strict (h : i < j) (hi : i ∈ xs) : rank xs i < rank xs j := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp hi with rfl|hi
    · have hm := rank_mono xs h.le
      simp only [rank,List.filter_cons,decide_eq_true_eq,lt_self_iff_false,
        if_false,h,if_true,List.length_cons] at hm ⊢
      omega
    · have ht := ih hi
      simp only [rank,List.filter_cons,decide_eq_true_eq] at ht ⊢
      split_ifs <;> (try simp only [List.length_cons]) <;> omega

theorem rank_lt (hi : i ∈ xs) : rank xs i < xs.length :=
  (rank_strict (Nat.lt_succ_self _) hi).trans_le (List.length_filter_le _ _)

theorem rank_injective (hi : i ∈ xs) (hj : j ∈ xs) (h : rank xs i = rank xs j) : i = j := by
  rcases lt_trichotomy i j with h'|h'|h'
  · exact ((rank_strict h' hi).ne h).elim
  · exact h'
  · exact ((rank_strict h' hj).ne h.symm).elim

def position (k : ℕ) (xs : List ℕ) (i : ℕ) :=
  if i < k then i else k + rank xs i

def active (k : ℕ) (xs : List ℕ) (i : ℕ) := i < k ∨ i ∈ xs

theorem position_inj (hi : active k xs i) (hj : active k xs j)
    (h : position k xs i = position k xs j) : i = j := by
  unfold position at h
  split_ifs at h with h₁ h₂ h₃
  · exact h
  · omega
  · omega
  · exact rank_injective (hi.resolve_left h₁) (hj.resolve_left h₃) (Nat.add_left_cancel h)

def locate (n k : ℕ) (xs : List ℕ) (j : ℕ) :=
  ∃ i : Fin n, active k xs i.val ∧ position k xs i.val = j

def liftName (n k : ℕ) (xs : List ℕ) (j : Fin m) : Fin (n+m) :=
  if h : locate n k xs j.val then Fin.castAdd m h.choose else Fin.natAdd n j

theorem lift_value (i : Fin n) (j : Fin m) (hi : active k xs i.val)
    (h : position k xs i.val = j.val) :
    liftName n k xs j = Fin.castAdd m i := by
  have hx : locate n k xs j.val := ⟨i,hi,h⟩
  rw [liftName,dif_pos hx]
  exact congrArg (Fin.castAdd m) (Fin.ext
    (position_inj hx.choose_spec.1 hi (hx.choose_spec.2.trans h.symm)))

theorem lift_injective (n k : ℕ) (xs : List ℕ) :
    Function.Injective (liftName (m:=m) n k xs) := by
  intro u v h
  unfold liftName at h
  split_ifs at h with hu hv hv
  · have he := congrArg Fin.val h
    change hu.choose.val = hv.choose.val at he
    exact Fin.ext (hu.choose_spec.2.symm.trans ((congrArg (position k xs) he).trans hv.choose_spec.2))
  · have he := congrArg Fin.val h
    change hu.choose.val = n + v.val at he
    omega
  · have he := congrArg Fin.val h
    change n + u.val = hv.choose.val at he
    omega
  · exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

def embed (U : Circuit n) (k m : ℕ) := place (flat n (k+m)) U

inductive Redirect (f : ℕ → ℕ) : Gate n → Gate m → Prop
  | gate {s d b : ℕ} (h : s = 1 ∨ s = 2) (u : Layout n s d) (v : Layout m s b)
      (A : UnitaryOn s) (hw : ∀ i, (v (.inl i)).val = f (u (.inl i)).val) :
      Redirect f ⟨s,h,d,u,A⟩ ⟨s,h,b,v,A⟩

end FourierSchur.MainTensor.Live

end
end

-- Main Tensor Live Repack
section

/-! Convert the public binary parameter to the canonical diagonal query
and return to public input after replacing the wires. In both passes
the matrix precision string is copied intact. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor.Live
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM SmallUniform
open SmallEraseTM (parameters query_eq)
open FourierSchur.Uniform (Instance params)
variable {w : Instance → ℕ} {U : ∀ x, Circuit (w x)}

theorem repack
    (h : Generation.Uniform parameters (fun j => w (callParse j)) (fun j => U (callParse j))) :
    Generation.Uniform params w U := by
  have h' := uniform_pullback h callKey params id EffectiveLibraryScan.poly_id (fun _ _ => rfl)
  have he : (fun x => callParse (callKey x)) = id := funext parse_call
  exact (congrArg (fun f : Instance → Instance =>
    Generation.Uniform params (fun x => w (f x)) (fun x => U (f x))) he).mp h'

attribute [local irreducible] EffectiveLibraryBits.Fast
theorem by_index (z : ℕ → Instance) (h : Generation.Uniform params w U)
    (hz : Fast (fun i => callKey (z i))) :
    Generation.Uniform parameters (fun i => w (z i)) (fun i => U (z i)) := by
  have hfast := TMPlaceCore.cat (TMPlaceCore.fast_unsigned.comp (hz.comp TMParse.number_fast))
    TMParse.rest_fast
  unfold EffectiveLibraryBits.Fast at hfast
  refine uniform_pullback h z parameters
    (fun t => unsigned (callKey (z (TMParse.number t))) ++ TMParse.rest t)
    hfast ?_
  intro i p
  change unsigned (callKey (z (TMParse.number (query parameters (i,p))))) ++
    TMParse.rest (query parameters (i,p)) = query parameters (callKey (z i),p)
  rw [query_eq,query_eq,TMParse.number_unsigned,TMParse.rest_unsigned]

theorem normalize (h : Generation.Uniform params w U) :
    Generation.Uniform parameters (fun j => w (canonical (callParse j)))
      (fun j => U (canonical (callParse j))) := by
  let z (i : ℕ) := canonical (callParse i)
  have hn := max_fast (fast_const 2) TMPair.unpair.fst
  have hq := max_fast (fast_const 10) (TMPair.unpair.snd.comp TMPair.unpair.snd)
  have hz : Fast (fun i => callKey (z i)) :=
    by
      dsimp only [z,canonical,callParse,callKey]
      exact TMPair.pair.comp (hn.pair (TMPair.pair.comp (hn.pair hq)))
  exact by_index z h hz

end FourierSchur.MainTensor.Live

end
end

-- Main Tensor Live Compact
section

/-! Realize the new wire names in a common register, one gate at a time.
The two actual evolutions agree there, including their relative phases. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainTensor.Live
open Model Model.Generation Control PulseCompact ShuffleLift NandCompiler
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)}

def Indexed (k : ℕ) (U : Circuit n) (e : Layout (n+(k+m)) (k+m) a) : Prop :=
  ∀ g ∈ U, ∀ i : Fin g.active, ∃ j : Fin (k+m),
    e (.inl j) = Fin.castAdd (k+m) (g.wires (.inl i)) ∧
    j.val = position k (labels U) (g.wires (.inl i)).val

theorem directory (hk : k ≤ n) (hm : (labels U).length ≤ m) :
    ∃ a, ∃ e : Layout (n+(k+m)) (k+m) a,
      keeps (hk.trans (Nat.le_add_right n (k+m))) e ∧ Indexed k U e := by
  let w : Fin (k+m) ↪ Fin (n+(k+m)) :=
    ⟨liftName n k (labels U),lift_injective _ _ _⟩
  obtain ⟨a,e,he⟩ := layout_exists w
  refine ⟨a,e,?_,?_⟩
  · intro i
    rw [he]
    exact lift_value (k:=k) (xs:=labels U) (Fin.castLE hk i) (Fin.castAdd m i)
      (.inl i.isLt) (if_pos i.isLt)
  intro g hg i
  let t := g.wires (.inl i)
  have ht : t.val ∈ labels U := named g hg i
  have hr : rank (labels U) t.val < m := (rank_lt ht).trans_le hm
  have hb : position k (labels U) t.val < k+m := by unfold position; split <;> omega
  let j : Fin (k+m) := ⟨_,hb⟩
  exact ⟨j,(he j).trans (lift_value t j (.inr ht) rfl),rfl⟩

theorem placeAt {e : Layout (n+(k+m)) (k+m) a} (hi : Indexed k U e)
    (g : Gate n) (hg : g ∈ U) :
    ∃ v : Gate (k+m), Redirect (position k (labels U)) g v ∧
      (placeGate (flat n (k+m)) g).act = (placeGate e v).act := by
  choose w hw hv using hi g hg
  have hwi : Function.Injective w := by
    intro i j hij
    have h := (hw i).symm.trans ((congrArg (fun t => e (.inl t)) hij).trans (hw j))
    have he := congrArg Fin.val h
    exact Sum.inl.inj (g.wires.injective (show g.wires (.inl i) = g.wires (.inl j) from
      Fin.ext he))
  obtain ⟨b,f,hf⟩ := layout_exists ⟨w,hwi⟩
  refine ⟨_,Redirect.gate g.arity g.wires f g.U ?_,?_⟩
  · intro i
    rw [hf]
    exact hv i
  · refine (extend_eq_of_active (e:=nest e f) (f:=nest (flat n (k+m)) g.wires) ?_ g.U).symm
    intro i
    change e (.inl (f (.inl i))) = Fin.castAdd (k+m) (g.wires (.inl i))
    rw [hf]
    exact hw i

theorem realize {e : Layout (n+(k+m)) (k+m) a} (hi : Indexed k U e)
    (P : Circuit n) (hp : P ⊆ U) :
    ∃ V : Circuit (k+m), List.Forall₂ (Redirect (position k (labels U))) P V ∧
      run (embed P k m) = run (place e V) := by
  induction P with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons g P ih =>
    obtain ⟨v,hv,he⟩ := placeAt hi g (hp List.mem_cons_self)
    obtain ⟨V,hV,he'⟩ := ih (fun _ ha => hp (List.mem_cons_of_mem _ ha))
    refine ⟨v::V,.cons hv hV,?_⟩
    simp only [run,embed,place,List.map_cons] at he' ⊢
    rw [he,he']

theorem embed_norm (U : Circuit n) (h : k ≤ n) (m : ℕ) (x y : Space k) :
    ‖defect (embed U k m) (h.trans (Nat.le_add_right n (k+m))) x y‖ =
    ‖defect U h x y‖ := by
  let e := Nat.le_add_right n (k+m)
  have act (v : Space n) : run (embed U k m) (ReachPad e v) = ReachPad e (run U v) := by
    rw [ReachPad_add]
    exact CountLayout.active (flat n (k+m)) U v
  rw [defect,← ReachPad_comp h e,← ReachPad_comp h e,act,← map_sub,LinearIsometry.norm_map]
  rfl

theorem compact (hk : k ≤ n) (hm : (labels U).length ≤ m) :
    ∃ V : Circuit (k+m),
      List.Forall₂ (Redirect (position k (labels U))) U V ∧
      ∀ x y : Space k, ‖run V (clean k m x) - clean k m y‖ = ‖defect U hk x y‖ := by
  obtain ⟨a,e,he,hi⟩ := directory (U:=U) hk hm

  obtain ⟨V,hV,hEq⟩ := realize hi U (fun _ h => h)
  refine ⟨V,hV,?_⟩
  intro x y
  refine Eq.trans ?_ (embed_norm U hk m x y)
  rw [← (slot e (zeros a)).norm_map,map_sub,← slot_run,← hEq,
    ← ReachPad_add,trim_pad he,trim_pad he]
  rfl

end FourierSchur.MainTensor.Live

end
end

-- Main Tensor Live Records
section

/-! Apply the distinct-address map to the two binary fields of each
gate. The matrix data and the print precision pass through unchanged.
Uses the same record format as MainSwapRecords. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.MainTensor.Live
open Model Model.Generation Control
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open Computability EffectiveLibraryBits EffectiveLibraryBinary EffectiveLibraryTime
open TMAdjointGate (Entry large fast_raw)
open TMList SKInput A2TM SmallUniform
variable {p : ℕ} {f : ℕ → ℕ}

theorem rank_fast : Fast (fun z : ℕ × Rows ℕ => rank z.2.vals z.1) := by
  let h := fast_id (α:=ℕ × ℕ)
  have hf := TMSearch.fast_filter (p:=fun t : ℕ × ℕ => decide (t.2 < t.1))
    (nat_lt.comp (h.snd.pair h.fst))
  exact rowsLength.comp hf

def addresses (r : Rows Entry) : Rows ℕ :=
  ⟨(r.vals.map fun e => TMParse.wire e.g 0) ++ (r.vals.map fun e => TMParse.wire e.g 1)⟩

theorem addresses_fast : Fast addresses := by
  have h₀ := TMWord.fast_map_each fast_raw.snd.fst
  have h₁ := TMWord.fast_map_each fast_raw.snd.snd.fst
  exact fast_append.comp (h₀.pair h₁)

theorem addresses_eq (S : List (Slot n)) (p : ℕ) :
    (addresses (TMAdjoint.rows S p).2).vals.dedup = labels (S.map Slot.g) := by
  simp only [addresses,TMAdjoint.rows,labels,List.map_map,Function.comp_def]
  rfl

def send (r : ℕ × Rows ℕ) (i : ℕ) := position r.1 r.2.vals i

theorem send_fast : Fast (fun z : (ℕ × Rows ℕ) × ℕ => send z.1 z.2) := by
  have h := fast_id (α:=(ℕ × Rows ℕ) × ℕ)
  have ht := nat_lt.comp (h.snd.pair h.fst.fst)
  have hr := rank_fast.comp (h.snd.pair h.fst.snd)
  have hv := nat_add.comp (h.fst.fst.pair hr)
  have hs := ht.branch h.snd hv
  simp only [decide_eq_true_eq] at hs
  exact hs

theorem record_redirect (s : Slot n) (u : Gate m) (h : Redirect f s.g u) :
    Describes p u (reroute f (TMAdjoint.packet s p)) := by
  rcases s with ⟨g,R,ha⟩
  change Redirect f g u at h
  cases h with
  | @gate t d b ht old new A hw =>
    let u : Gate m := ⟨t,ht,b,new,A⟩
    let g : Gate n := ⟨t,ht,d,old,A⟩
    have he (i : ℕ) (hi : i < t) : TMParse.wire u i = f (TMParse.wire g i) := by
      rw [show TMParse.wire u i = (new (.inl ⟨i,hi⟩)).val from TMParse.wire_valid u ⟨i,hi⟩,
        show TMParse.wire g i = (old (.inl ⟨i,hi⟩)).val from TMParse.wire_valid g ⟨i,hi⟩]
      exact hw _
    refine ⟨R p,ha p,?_⟩
    change (if decide (t = 2) then [Γ'.bra] ++ unsigned 2 ++
      (unsigned (f (TMParse.wire g 0)) ++ unsigned (f (TMParse.wire g 1)))
      else [Γ'.bra] ++ unsigned 1 ++ unsigned (f (TMParse.wire g 0))) ++
      code (R p) ++ [Γ'.ket] = record u (R p)
    rw [TMMatrix.record_eq]
    rcases ht with h|h
    · rw [if_neg (by simp [h]),(TMParse.one_heading u h).1,he 0 (by omega)]
    · rw [if_pos (by simp [h]),TMParse.two_heading u h,he 0 (by omega),he 1 (by omega)]

theorem records (S : List (Slot n)) (p : ℕ) {P : Circuit m}
    (h : List.Forall₂ (Redirect f) (S.map Slot.g) P) :
    List.Forall₂ (Describes p) P ((TMAdjoint.rows S p).2.vals.map (reroute f)) := by
  induction S generalizing P with
  | nil => cases h; exact .nil
  | cons s S ih =>
    cases h with
    | cons hg hr => exact .cons (record_redirect s _ hg) (ih hr)

end FourierSchur.MainTensor.Live

end
end

-- Main Tensor Live Printer
section

/-! Binary printer for exact reindexing of active wires using the distinct support of the
generated circuit. The defect on every pair of logical states is preserved.
Gate repetitions need no additional work wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainTensor.Live
open Model Model.Generation Control PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)}

open Computability EffectiveLibraryBits EffectiveLibraryBinary EffectiveLibraryTime
open TMAdjointGate (Entry large fast_raw)
open TMList SKInput A2TM SmallUniform
open SmallEraseTM (parameters)
open TMPlaceCore (fast_unsigned)
variable {w u v : ℕ → ℕ} {C : ∀ x, Circuit (w x)} {D : ∀ x, Circuit (u x)}

def tape (k : ℕ) (r : Rows Entry) :=
  r.vals.flatMap (reroute (send (k,unique (addresses r))))

theorem tape_fast : Fast (fun z : ℕ × Rows Entry => tape z.1 z.2) := by
  have h := fast_id (α:=ℕ × Rows Entry)
  have he := fast_emit (reroute_fast (f:=send) send_fast)
  have ht := he.comp ((h.fst.pair (unique_fast.comp (addresses_fast.comp h.snd))).pair h.snd)
  exact ht

theorem tape_sound (S : List (Slot n)) (p : ℕ) {U : Circuit m} (k : ℕ)
    (h : List.Forall₂ (Redirect (position k (labels (S.map Slot.g)))) (S.map Slot.g) U) :
    ∃ ts : List Tape, List.Forall₂ (Describes p) U ts ∧
      unsigned m ++ tape k (TMAdjoint.rows S p).2 = unsigned m ++ ts.flatten := by
  refine ⟨_,records S p h,?_⟩
  unfold tape send unique
  simp only [List.flatMap_def,addresses_eq]

theorem translated_uniform (hC : Generation.Uniform parameters w C)
    (hu : Fast u) (hv : Fast v)
    (h : ∀ x, List.Forall₂ (Redirect (position (v x) (labels (C x)))) (C x) (D x)) :
    Generation.Uniform parameters u D := by
  obtain ⟨S,hS,hx⟩ := SKInput.input C hC
  have hi := TMParse.split_writes (N:=fun q : ℕ × ℕ => w q.1)
    (fun q => S q.1) Prod.snd hx
  have ht : Writes (charge parameters C) (query parameters)
      (fun q => code (TMAdjoint.rows (S q.1) q.2)) :=
    TMList.writes_congr hi (fun _ => TMAdjoint.code_rows _ _)
  have hb := (fast_id (α:=ℕ × Rows Entry)).snd.apply
    (u:=fun q : ℕ × ℕ => TMAdjoint.rows (S q.1) q.2) ht
  have hq := binary_k C
  have h₀ := (fast_unsigned.comp hu).apply (u:=Prod.fst) hq
  have ha := EffectiveLibraryInteger.tuple (f:=fun q : ℕ × ℕ => v q.1)
    (g:=fun q => (TMAdjoint.rows (S q.1) q.2).2) (hv.apply (u:=Prod.fst) hq) hb
  have hs := tape_fast.apply
    (u:=fun q : ℕ × ℕ => (v q.1,(TMAdjoint.rows (S q.1) q.2).2)) ha
  have eq : charge parameters D = charge parameters C := by
    funext t
    rw [charge,charge,(List.Forall₂.length_eq (h t.1))]
  apply (uniform_iff _ _).mpr
  rw [eq]
  refine ⟨_,h₀.append hs,?_⟩
  intro t
  apply tape_sound (S t.1) t.2 (v t.1)
  rw [hS]
  exact h t.1

theorem compact_uniform (hC : Generation.Uniform parameters w C)
    (hv : Fast v) (hu : Fast u)
    (hw : ∀ x, v x ≤ w x) (hm : ∀ x, (labels (C x)).length ≤ u x) :
    let z := fun x => v x + u x
    ∃ D : ∀ x, Circuit (z x), Fast z ∧ Generation.Uniform parameters z D ∧
      Generation.Uniform parameters z (fun x => dagger (D x)) ∧
      ∀ x, (D x).length = (C x).length ∧
        ∀ y t : Space (v x), ‖defect (D x) (Nat.le_add_right _ _) y t‖ =
          ‖defect (C x) (hw x) y t‖ := by
  intro z
  choose D hD he using fun x => compact (U:=C x) (hw x) (hm x)
  have hz : Fast z := nat_add.comp (hv.pair hu)
  have hd := translated_uniform hC hz hv hD
  refine ⟨D,hz,hd,TMAdjoint.uniform_dagger hd,?_⟩
  intro x
  refine ⟨(List.Forall₂.length_eq (hD x)).symm,?_⟩
  intro y t
  rw [defect,ReachPad_add]
  exact he x y t

end FourierSchur.MainTensor.Live

end
end

-- Main Tensor Live Translate
section

/-! Preserve all amplitudes, widths, and the exact gate count on diagonal
inputs. The same machine prints on arbitrary binary instance triples. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor.Live
open Model EffectiveLibraryBits A2TM SmallUniform
open FourierSchur.Uniform (Instance params)
open SchurSlice (W)
open PulseCompact (defect)
open Recursion (weight)

theorem translate {p : ℝ} (hi : Issued p) :
    ∃ (P : Polynomial ℕ) (D : ∀ x : Instance, Circuit (W x.1+budget P x)) (J c : ℝ),
      0 < J ∧ 0 < c ∧ Generation.Uniform params _ D ∧
      ∀ i q : ℕ, 2 ≤ i → 10 ≤ q →
        let x : Instance := (i,i,q)
        (∀ y z, (GateBounds.narrow Main.data i i).valid y z → ‖y‖ = 1 →
          ‖run (D x) (clean (W i) (budget P x) y) - clean (W i) (budget P x) z‖ ≤ 1/(q:ℝ)) ∧
        budget P x ≤ i * P.eval (Nat.clog 2 (2*i*q)) ∧
        ((D x).length:ℝ) ≤ targetCost (weight p) J c x := by
  obtain ⟨P,N,U,J,c,hJ,hc,hU,hW,hs,h⟩ := hi
  have hm (x : Instance) : (labels (U (canonical x))).length ≤ budget P x := by
    obtain ⟨b,hb,hx⟩ := hs x
    exact (labels_le hb).trans hx
  choose D hr he using fun x => compact (U:=U (canonical x)) (hW x) (hm x)
  refine ⟨P,D,J,c,hJ,hc,?_,?_⟩
  · apply repack
    have hv : Fast (fun j => W (callParse j).1) := recordSize_fast.comp TMPair.unpair.fst
    have hb : Fast (fun j => budget P (callParse j)) := budget_fast P
    have hw := nplus hv hb
    have hu := normalize hU
    exact translated_uniform hu hw hv (fun j => hr (callParse j))
  intro i q hi hq x
  have hx : canonical x = x := canonical_eq hi hq
  obtain ⟨hg,ha⟩ := h i q hi hq
  refine ⟨?_,?_,?_⟩
  · intro y z hv hn
    erw [he x]
    have hrun : ∀ x' : Instance, x' = x → ∀ hw : W i ≤ N x',
        ‖defect (U x') hw y z‖ ≤ 1/(q:ℝ) := by
      rintro x' rfl hw
      exact ha hw y z hv hn
    exact hrun (canonical x) hx (hW x)
  · unfold budget
    rw [hx]
  · rw [← List.Forall₂.length_eq (hr x),hx]
    exact hg

end FourierSchur.MainTensor.Live

end
end

-- Main Tensor Live Family
section

/-! Joint resource bound for a reused, generated Fourier family. A single
public printer and its adjoint work at every diagonal input. Both have
the same polynomial in the reciprocal precision bit count. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor.Live
open Model QueryPhysical EffectiveLibraryBits
open FourierSchur.Uniform (Instance params)
open SchurSlice (W)
open TransformReduction (Machine)
open InteractionLayerNext (Layer61)
open MainSwap.Direct (Source)
open MainInstall.Recursive (printFee include_width)
open SmallUniform (callParse)

theorem backwards {n : ℕ} (U : Circuit n) (x y : Space n) :
    ‖run (dagger U) y - x‖ = ‖run U x - y‖ := by
  rw [run_dagger,← (run U).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]

theorem generated {T V : Machine} {lib : ℕ → Library} {K e t r : ℕ} {p v : ℝ}
    (layer : Layer61 V T t K e) (hv : 0 ≤ v)
    (src : Source V lib t K v r) (w : MainSpacePrint.Whole T K e p) (hp : 0 < p) :
    ∃ (B : Instance → ℕ) (U : ∀ x : Instance, Circuit (W x.1+B x)) (P Q : Polynomial ℕ),
      Fast (fun j => B (callParse j)) ∧ Generation.Uniform params _ U ∧
      Generation.Uniform params _ (fun x => dagger (U x)) ∧
      ∀ i q : ℕ, 2 ≤ i → 10 ≤ q →
        let x : Instance := (i,i,q)
        let R := Nat.clog 2 (2*i*q)
        B x ≤ i * P.eval R ∧
        ((B x + (U x).length:ℕ):ℝ) ≤ Recursion.weight p i i * ((Q.eval R:ℕ):ℝ) ∧
        (dagger (U x)).length = (U x).length ∧
        ∀ y z, (GateBounds.narrow Main.data i i).valid y z → ‖y‖ = 1 →
          ‖run (U x) (clean (W i) (B x) y) - clean (W i) (B x) z‖ ≤ 1/(q:ℝ) ∧
          ‖run (dagger (U x)) (clean (W i) (B x) z) - clean (W i) (B x) y‖ ≤ 1/(q:ℝ) := by
  obtain ⟨P,U,J,c,hJ,hc,hu,h⟩ := translate (issue_of_source layer hv src w)
  refine ⟨budget P,U,P,P+printFee J c,budget_fast P,hu,TMAdjoint.uniform_dagger hu,?_⟩
  intro i q hi hq x R
  obtain ⟨ha,hb,hg⟩ := h i q hi hq
  refine ⟨hb,include_width P hp hJ hc hi hq hb hg,dagger_cost _,?_⟩
  intro y z hy hn
  have hf := ha y z hy hn
  rw [backwards]
  exact ⟨hf,hf⟩

end FourierSchur.MainTensor.Live

end
end

-- Main Horner Compact Fold
section

/-! # Horner iteration with one clean workspace shared across all products -/
set_option autoImplicit false
set_option maxHeartbeats 65000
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

def step (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hw : 0<w) (κ d i : ℕ) :
    MainXor.Map (size n p + size n w) (size n w) :=
  (MainXor.Map.lift (vector .plus hn hw)).comp ((MainXor.Map.lift (diagonal hn hw _ (coef κ d i))).pair
    ((mult F hn hw).comp (MainXor.Map.lift ((imaginary hn hp hw).comp (BinaryMap.fst (sz hn hp) _) |>.pair
      (BinaryMap.snd _ (sz hn hw))))))

theorem step_run (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hw : 0<w) (κ d i : ℕ) (hi : i < depth κ)
    (x : Block n p) :
    MainXor.Evaluates (step F hn hp hw κ d i) (join (block x) (block (pack w (partialValue κ d x i))))
      (block (pack w (partialValue κ d x (i+1)))) := by

  have he : partialValue κ d x (i+1) =
      constant n (coef κ d i) + zmul (timesI (read x)) (partialValue κ d x i) := by
    unfold partialValue coef A2TMHorner.word
    rw [horner,show depth κ - (depth κ - (i+1)) = i+1 by omega,
      show depth κ - (i+1) + 1 = depth κ - i by omega]
  rw [he,pack_add,← bmul_pack]
  exact (eval_lift (plus_run hn hw _ _)).comp ((eval_lift (diagonal_run hn hw _ _ (coef_nonneg κ d i))).pair
    ((mult_run F hn hw _ _).comp (eval_lift (((imaginary_run hn hp hw x).comp
      (ComputesBits.fst (sz hn hp) _ _)).pair (ComputesBits.snd (sz hn hw) _ _)))))

theorem step_print (F : MainSpace.Family τ) (hf : Fast f) (hp : Fast h) (hw : Small g)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<h a) (h₂ : ∀ a, 0<g a)
    (hκ : Small e) (hd : Small l) (hi : Fast u) :
    MainXor.Printed (fun a => step F (hn a) (h₁ a) (h₂ a) (e a) (l a) (u a)) := by

  have hx := zf hf hp
  have hy := zf hf hw.binary
  have hc := diagonal_print hf hw.binary (nplus hx hy) hn h₂ (coef_fast hκ hd hi)
  have hj := imaginary_print hf hp hw.binary hn h₁ h₂
  exact (MainXor.Printed.lift (vector_print .plus hf hw.binary hn h₂)).comp
    ((MainXor.Printed.lift hc).pair ((mult_print F hf hw hn h₂).comp
      (MainXor.Printed.lift ((hj.comp (WordPrinted.fst hx hy (fun a => sz (hn a) (h₁ a)))).pair
        (WordPrinted.snd hx hy (fun a => sz (hn a) (h₂ a)))))))

abbrev stateSpan (n p w : ℕ) := size n p + size n w

def pass (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hw : 0<w) (κ d i : ℕ) :
    MainXor.Map (stateSpan n p w) (stateSpan n p w) :=
  (MainXor.Map.lift (BinaryMap.fst (sz hn hp) (size n w))).pair (step F hn hp hw κ d i)

def seed (hn : 0<n) (hp : 0<p) (hw : 0<w) :
    MainXor.Map (size n p) (stateSpan n p w) :=
  MainXor.Map.lift ((positiveId (sz hn hp)).pair (diagonal hn hw (size n p) 0))

def result (hn : 0<n) (p : ℕ) (hw : 0<w) :
    MainXor.Map (stateSpan n p w) (size n w) :=
  MainXor.Map.lift (BinaryMap.snd (size n p) (sz hn hw))

theorem pass_storage (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hw : 0<w)
    (κ d i : ℕ) : (pass F hn hp hw κ d i).scratch ≤ (pass F hn hp hw κ d 0).scratch := by
  have aux (a : ℤ) (b : ℤ) (m : ℕ) :
      (diagonal hn hw m a).count = (diagonal hn hw m b).count := by
    change 2*n*n+2*n*n = 2*n*n+2*n*n
    rfl
  dsimp only [pass,step,MainXor.Map.pair,MainXor.Map.comp,MainXor.Map.lift]
  rw [aux (coef κ d i) (coef κ d 0)]

def process (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hw : 0<w) (κ d : ℕ) :
    MainXor.Map (size n p) (size n w) :=
  let T := pass F hn hp hw κ d
  (MainXor.Map.chain T (result hn p hw) (depth κ) (T 0).scratch
    (pass_storage F hn hp hw κ d) (Nat.zero_le _)).comp (seed hn hp hw)

theorem process_run (F : MainSpace.Family τ) (hn : 0<n) (hp : 0<p) (hw : 0<w) (κ d : ℕ) (x : Block n p) :
    MainXor.Evaluates (process F hn hp hw κ d) (block x) (block (prepare κ d w x)) := by
  let y := fun i => block (pack w (partialValue κ d x i))
  let X := fun i => join (block x) (y i)
  have h₀ : MainXor.Evaluates (seed hn hp hw) (block x) (X 0) := by
    have h : partialValue κ d x 0 = constant n 0 := by simp [partialValue,horner,constant]; rfl
    dsimp only [X,y]
    rw [h]
    exact eval_lift ((positiveId_run (sz hn hp) (block x)).pair (diagonal_run hn hw _ 0 le_rfl))
  have h₁ (i : ℕ) (hi : i < depth κ) :
      MainXor.Evaluates (pass F hn hp hw κ d i) (X i) (X (i+1)) :=
    (eval_lift (ComputesBits.fst (sz hn hp) (block x) (y i))).pair
      (step_run F hn hp hw κ d i hi x)
  have h₂ : MainXor.Evaluates (result hn p hw) (X (depth κ)) (block (prepare κ d w x)) := by
    have he : prepare κ d w x = pack w (partialValue κ d x (depth κ)) := by
      rw [partialValue,Nat.sub_self]; rfl
    rw [he]
    exact eval_lift (ComputesBits.snd (sz hn hw) (block x) (y (depth κ)))
  exact (MainXor.Evaluates.chain (s:=(pass F hn hp hw κ d 0).scratch) (x:=X) h₁ h₂
    (pass_storage F hn hp hw κ d) (Nat.zero_le _)).comp h₀

theorem pass_print (F : MainSpace.Family τ) (hf : Fast f) (hp : Fast h) (hw : Small g)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<h a) (h₂ : ∀ a, 0<g a)
    (hκ : Small e) (hd : Small l) (hi : Fast u) :
    MainXor.Printed (fun a => pass F (hn a) (h₁ a) (h₂ a) (e a) (l a) (u a)) :=
  (MainXor.Printed.lift (WordPrinted.fst (zf hf hp) (zf hf hw.binary)
    (fun a => sz (hn a) (h₁ a)))).pair (step_print F hf hp hw hn h₁ h₂ hκ hd hi)

theorem process_print (F : MainSpace.Family τ) (hf : Fast f) (hp : Fast h) (hw : Small g)
    (hn : ∀ a, 0<f a) (h₁ : ∀ a, 0<h a) (h₂ : ∀ a, 0<g a)
    (hκ : Small e) (hd : Small l) :
    MainXor.Printed (fun a => process F (hn a) (h₁ a) (h₂ a) (e a) (l a)) := by
  have hx := zf hf hp
  have hy := zf hf hw.binary
  have hi : WordPrinted (fun a => positiveId (sz (hn a) (h₁ a))) :=
    ⟨hx,hx,positiveId_print (fun a => sz (hn a) (h₁ a))⟩
  have hc := diagonal_print hf hw.binary hx hn h₂ (fast_const (0:ℤ))
  have he := MainXor.Printed.lift (WordPrinted.snd hx hy (fun a => sz (hn a) (h₂ a)))
  have hs := (pass_print F hf hp hw hn h₁ h₂ hκ hd (fast_const 0)).scratch
  refine (MainXor.Printed.chain (T:=fun a => pass F (hn a) (h₁ a) (h₂ a) (e a) (l a)) ?_ he
    (A2TMHorner.depth_small hκ) hs (fun a => pass_storage F (hn a) (h₁ a) (h₂ a) (e a) (l a)) (fun _ => Nat.zero_le _)).comp
      (MainXor.Printed.lift (hi.pair hc))
  intro p j ha hj
  exact pass_print F (hf.comp ha) (hp.comp ha) (hw.comp ha) (fun _ => hn _) (fun _ => h₁ _)
    (fun _ => h₂ _) (hκ.comp ha) (hd.comp ha) hj

end FourierSchur.MainHorner.Compact

end
end

-- Main Horner Compact Rotation
section

/-! # Composite relative rotations on the two planes -/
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

def shift (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (t : Bool) :
    MainXor.Map (size n w + size n q) (size n q) :=
  let A := trim hn hw hq hb
  (MainXor.Map.lift (duo (sp hn hw) (sp hn hw) A A)).comp ((mult F hn hw).comp
    (MainXor.Map.lift (duo (sz hn hw) (sz hn hq) (turnMap hn hw t) (center hn hq hw))))

theorem shift_run (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (t : Bool)
    (a : Block n w) (x : Block n q) :
    MainXor.Evaluates (shift F hn hw hq hb t) (join (block a) (block x)) (block (shiftWords w b t a x)) := by
  let v := bmul (pack w (turned t (read a))) (pack w (oddTable x))
  exact (eval_lift (duo_run (sp hn hw) (sp hn hw) (trim_run hn hw hq hb v.1) (trim_run hn hw hq hb v.2))).comp
    ((mult_run F hn hw _ _).comp (eval_lift (duo_run (sz hn hw) (sz hn hq) (turnMap_run hn hw t a)
      (center_run hn hq hw x))))

theorem shift_print (F : MainSpace.Family τ) (hf : Fast f) (hg : Small g) (hh : Fast h) (hl : Fast l)
    (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) (hq : ∀ a, 0<h a)
    (hb : ∀ a, l a + 1 + h a ≤ g a) (t : Bool) :
    MainXor.Printed (fun a => shift F (hn a) (hw a) (hq a) (hb a) t) := by
  have ha := trim_print hf hg.binary hh hl hn hw hq hb
  have hs : ∀ a, 0<span (f a) (g a) := fun a => sp (hn a) (hw a)
  exact (MainXor.Printed.lift (duo_print hs hs ha ha)).comp ((mult_print F hf hg hn hw).comp
    (MainXor.Printed.lift (duo_print (fun a => sz (hn a) (hw a)) (fun a => sz (hn a) (hq a))
      (turnMap_print hf hg.binary hn hw t) (center_print hf hh hg.binary hn hq hw))))

def pushMap (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (t : Bool) :
    MainXor.Map (regWidth n w q) (regWidth n w q) :=
  let C := (MainXor.Map.lift (BinaryMap.fst (sz hn hw) (planeWidth n q)))
  let Z := (MainXor.Map.lift (BinaryMap.snd (size n w) (pl hn hq)))
  let I := (MainXor.Map.lift (BinaryMap.fst (sz hn hq) (size n q))).comp Z
  let J := (MainXor.Map.lift (BinaryMap.snd (size n q) (sz hn hq))).comp Z
  let D := (MainXor.Map.lift (vector .diff hn hq)).comp (J.pair ((shift F hn hw hq hb t).comp (C.pair I)))
  C.pair (D.pair I)

theorem pushMap_run (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (t : Bool)
    (x : Reg n w q) :
    MainXor.Evaluates (pushMap F hn hw hq hb t) (reg x) (reg (push w b t x)) := by
  have C := (eval_lift (ComputesBits.fst (sz hn hw) (block x.1) (join (block x.2.1) (block x.2.2))))
  have Z := (eval_lift (ComputesBits.snd (pl hn hq) (block x.1) (join (block x.2.1) (block x.2.2))))
  have I := (eval_lift (ComputesBits.fst (sz hn hq) (block x.2.1) (block x.2.2))).comp Z
  have J := (eval_lift (ComputesBits.snd (sz hn hq) (block x.2.1) (block x.2.2))).comp Z
  have D := (eval_lift (diff_run hn hq x.2.2 (shiftWords w b t x.1 x.2.1))).comp
    (J.pair ((shift_run F hn hw hq hb t x.1 x.2.1).comp (C.pair I)))
  exact C.pair (D.pair I)

def pullMap (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (t : Bool) :
    MainXor.Map (regWidth n w q) (regWidth n w q) :=
  let C := (MainXor.Map.lift (BinaryMap.fst (sz hn hw) (planeWidth n q)))
  let Z := (MainXor.Map.lift (BinaryMap.snd (size n w) (pl hn hq)))
  let I := (MainXor.Map.lift (BinaryMap.fst (sz hn hq) (size n q))).comp Z
  let J := (MainXor.Map.lift (BinaryMap.snd (size n q) (sz hn hq))).comp Z
  let D := (MainXor.Map.lift (vector .plus hn hq)).comp (I.pair ((shift F hn hw hq hb t).comp (C.pair J)))
  C.pair (J.pair D)

theorem pullMap_run (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) (t : Bool)
    (x : Reg n w q) :
    MainXor.Evaluates (pullMap F hn hw hq hb t) (reg x) (reg (pull w b t x)) := by
  have C := (eval_lift (ComputesBits.fst (sz hn hw) (block x.1) (join (block x.2.1) (block x.2.2))))
  have Z := (eval_lift (ComputesBits.snd (pl hn hq) (block x.1) (join (block x.2.1) (block x.2.2))))
  have I := (eval_lift (ComputesBits.fst (sz hn hq) (block x.2.1) (block x.2.2))).comp Z
  have J := (eval_lift (ComputesBits.snd (sz hn hq) (block x.2.1) (block x.2.2))).comp Z
  have D := (eval_lift (plus_run hn hq x.2.1 (shiftWords w b t x.1 x.2.2))).comp
    (I.pair ((shift_run F hn hw hq hb t x.1 x.2.2).comp (C.pair J)))
  exact C.pair (J.pair D)

theorem pushMap_print (F : MainSpace.Family τ) (hf : Fast f) (hg : Small g) (hh : Fast h) (hl : Fast l)
    (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) (hq : ∀ a, 0<h a)
    (hb : ∀ a, l a + 1 + h a ≤ g a) (t : Bool) :
    MainXor.Printed (fun a => pushMap F (hn a) (hw a) (hq a) (hb a) t) := by
  have C := (MainXor.Printed.lift (WordPrinted.fst (zf hf hg.binary) (pf hf hh) (fun a => sz (hn a) (hw a))))
  have Z := (MainXor.Printed.lift (WordPrinted.snd (zf hf hg.binary) (pf hf hh) (fun a => pl (hn a) (hq a))))
  have I := (MainXor.Printed.lift (WordPrinted.fst (zf hf hh) (zf hf hh) (fun a => sz (hn a) (hq a)))).comp Z
  have J := (MainXor.Printed.lift (WordPrinted.snd (zf hf hh) (zf hf hh) (fun a => sz (hn a) (hq a)))).comp Z
  have D := (MainXor.Printed.lift (vector_print .diff hf hh hn hq)).comp
    (J.pair ((shift_print F hf hg hh hl hn hw hq hb t).comp (C.pair I)))
  exact C.pair (D.pair I)

def pushTriple (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) :=
  let A := pushMap F hn hw hq hb false
  let B := pushMap F hn hw hq hb true
  A.comp (B.comp A)

theorem pushTriple_run (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w)
    (x : Reg n w q) :
    MainXor.Evaluates (pushTriple F hn hw hq hb) (reg x) (reg ((relative (decode b) q) x)) := by
  rw [← ShearGatesPhysical.execute_eq hq hb]
  have h := pushMap_run F hn hw hq hb
  exact (h false _).comp ((h true _).comp (h false x))

theorem pullMap_print (F : MainSpace.Family τ) (hf : Fast f) (hg : Small g) (hh : Fast h) (hl : Fast l)
    (hn : ∀ a, 0<f a) (hw : ∀ a, 0<g a) (hq : ∀ a, 0<h a)
    (hb : ∀ a, l a + 1 + h a ≤ g a) (t : Bool) :
    MainXor.Printed (fun a => pullMap F (hn a) (hw a) (hq a) (hb a) t) := by
  have C := (MainXor.Printed.lift (WordPrinted.fst (zf hf hg.binary) (pf hf hh) (fun a => sz (hn a) (hw a))))
  have Z := (MainXor.Printed.lift (WordPrinted.snd (zf hf hg.binary) (pf hf hh) (fun a => pl (hn a) (hq a))))
  have I := (MainXor.Printed.lift (WordPrinted.fst (zf hf hh) (zf hf hh) (fun a => sz (hn a) (hq a)))).comp Z
  have J := (MainXor.Printed.lift (WordPrinted.snd (zf hf hh) (zf hf hh) (fun a => sz (hn a) (hq a)))).comp Z
  have D := (MainXor.Printed.lift (vector_print .plus hf hh hn hq)).comp
    (I.pair ((shift_print F hf hg hh hl hn hw hq hb t).comp (C.pair J)))
  exact C.pair (J.pair D)

def pullTriple (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w) :=
  let A := pullMap F hn hw hq hb false
  let B := pullMap F hn hw hq hb true
  A.comp (B.comp A)

theorem pullTriple_run (F : MainSpace.Family τ) (hn : 0<n) (hw : 0<w) (hq : 0<q) (hb : b+1+q≤w)
    (x : Reg n w q) :
    MainXor.Evaluates (pullTriple F hn hw hq hb) (reg x) (reg ((relative (decode b) q).symm x)) := by
  rw [← ShearGatesPhysical.execute_eq hq hb]
  have h := pullMap_run F hn hw hq hb
  exact (h false _).comp ((h true _).comp (h false x))

end FourierSchur.MainHorner.Compact

end
end
