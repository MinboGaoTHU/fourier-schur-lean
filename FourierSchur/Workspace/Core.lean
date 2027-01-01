import FourierSchur.ExteriorPowers.WireOperations
import FourierSchur.Uniformity.Program
import FourierSchur.RowOperations.RowHalvingPaidAssembly
import FourierSchur.Workspace.Ledger
import FourierSchur.RepresentationTheory.SchurEncoding
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.RowOperations.RowCircuitGeneratorInput
import FourierSchur.Foundations.MatrixMultiplication
import FourierSchur.CollectiveSwaps.Paths
import FourierSchur.Interactions.SharePulse
import FourierSchur.Uniformity.CosetMiddleCircuit
import FourierSchur.Uniformity.PositiveVariableMiddleDecode
import FourierSchur.MatrixMultiplication.EndAggregate

-- Main Xor Core
section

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

theorem Bound.mono {F : Map n m} (hF : Bound F u) (h : u ≤ v) : Bound F v :=
  fun w => (hF w).trans h

def Map.reverse (F : Map n m) : Map n m where
  scratch := F.scratch
  pos := F.pos
  gates w := dagger (F.gates w)

theorem Bound.reverse {F : Map n m} (hF : Bound F u) : Bound F.reverse u := by
  intro N a b c w
  exact (dagger_cost (F.gates w)).le.trans (hF w)

theorem Printed.reverse {F : ∀ i, Map (f i) (g i)} (hF : Printed F) :
    Printed (fun i => (F i).reverse) :=
  ⟨hF.input,hF.output,hF.scratch,fun hw ha hb hc w =>
    TMAdjoint.uniform_dagger (hF.emit hw ha hb hc w)⟩

theorem Computes.reverse {F : Map n m} {x : Bits n} {y : Bits m}
    (hF : Computes F x y) : Computes F.reverse x y := by
  intro N a b c w s hx hz
  obtain ⟨p,hp,hp'⟩ := hF w s hx hz
  obtain ⟨q,hq,hq'⟩ := hF w p (at_preserved hx hp'.2 w.2.1)
    (keeps_blank hp'.2 w.2.2.2.1 hz)
  have hs : q = s := by
    funext i
    rw [← observe_at q i,← observe_at s i]
    by_cases h : i.val < b ∨ b+m ≤ i.val
    · exact (hq'.2 _ h).trans (hp'.2 _ h)
    have hi : i.val-b < m := by omega
    let j : Fin m := ⟨i.val-b,hi⟩
    have e : i.val = b+j.val := by dsimp [j]; omega
    rw [e,hq'.1 j,hp'.1 j,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  subst q
  exact ⟨p,undo_action hq,hp'⟩

end FourierSchur.MainXor

end
end

-- Main Xor Bridge
section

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

theorem both_fit (F : Map n m) (G : Map m n) : n+m ≤ room F G := by
  unfold room
  omega

theorem leftWin (F : Map n m) (G : Map m n) :
    Windows (room F G) 0 n n m (n+m) F.scratch := by
  unfold room
  exact ⟨F.pos,Or.inl (by omega),by omega,le_rfl,by omega,by omega⟩

theorem rightWin (F : Map n m) (G : Map m n) :
    Windows (room F G) 0 m m n (m+n) G.scratch := by
  unfold room
  exact ⟨G.pos,Or.inl (by omega),by omega,le_rfl,by omega,by omega⟩

def bridge (F : Map n m) (G : Map m n) : Circuit (room F G) :=
  frontBridge (both_fit F G) (F.gates (leftWin F G)) (G.gates (rightWin F G))

theorem bridge_cost (hf : Bound F u) (hg : Bound G v) : (bridge F G).length ≤ u+v+m := by
  rw [bridge,bridge_length _ G.pos]
  exact Nat.add_le_add_right (Nat.add_le_add (hf (leftWin F G)) (hg (rightWin F G))) _

theorem bridge_run (hf : Computes F x y) (hg : Computes G y x) :
    run (bridge F G) (ReachPad ((Nat.le_add_right ..).trans (both_fit F G)) (ket x)) =
      ReachPad ((Nat.le_add_left ..).trans (both_fit F G)) (ket y) :=
  clean_bridge (both_fit F G) G.pos ((Nat.le_add_right ..).trans (both_fit F G))
    ((Nat.le_add_left ..).trans (both_fit F G))
    (leftWin F G).2.2.2.2.1.le (rightWin F G).2.2.2.2.1.le (hf (leftWin F G)) (hg (rightWin F G))

theorem bridge_reverse (hf : Computes F x y) (hg : Computes G y x) :
    run (dagger (bridge F G)) (ReachPad ((Nat.le_add_left ..).trans (both_fit F G)) (ket y)) =
      ReachPad ((Nat.le_add_right ..).trans (both_fit F G)) (ket x) :=
  undo_action (bridge_run hf hg)

variable {U : ∀ i, Map (f i) (g i)} {V : ∀ i, Map (g i) (f i)}

theorem room_fast (hf : Printed U) (hg : Printed V) :
    Fast (fun i => room (U i) (V i)) :=
  nplus (nplus (nplus hf.input hf.output) (max_fast hf.scratch hg.scratch)) (fast_const 3)

theorem bridge_print (hf : Printed U) (hg : Printed V) :
    Uniform parameters (fun i => room (U i) (V i)) (fun i => bridge (U i) (V i)) :=
  uniform_frontBridge (room_fast hf hg) hf.input hf.output
    (fun i => both_fit (U i) (V i)) (fun i => (V i).pos)
    (hf.emit (room_fast hf hg) (fast_const 0) hf.input (nplus hf.input hf.output)
      (fun i => leftWin (U i) (V i)))
    (hg.emit (room_fast hf hg) (fast_const 0) hf.output (nplus hf.output hf.input)
      (fun i => rightWin (U i) (V i)))

end FourierSchur.MainXor

end
end

-- Main Xor Chain
section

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

theorem history_succ (c r i : ℕ) : history c r (i+1) = history c r i + r := by
  unfold history
  rw [Nat.succ_mul,← Nat.add_assoc]

theorem source_succ (a c r i : ℕ) : source a c r (i+1) = history c r i := by
  simp [source]

theorem source_before (ha : a+r ≤ c) (i : ℕ) :
    source a c r i + r ≤ history c r i := by
  cases i with
  | zero => simpa [source,history] using ha
  | succ i => rw [source_succ,history_succ]

theorem history_room (w : Windows N a r b m c ((d+1)*r+s)) (hi : i ≤ d) :
    history c r (i+1)+s < N := by
  have h := Nat.mul_le_mul_right r (Nat.succ_le_succ hi)
  unfold history
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left h _) _)
    (by rw [Nat.add_assoc]; exact w.2.2.2.2.1)

theorem chainWindow (T : ℕ → Map r r) (h : ∀ i, (T i).scratch ≤ s)
    (w : Windows N a r b m c ((d+1)*r+s)) (i : ℕ) :
    Windows N (source a c r (min i d)) r (history c r (min i d)) r
      (history c r (min i d)+r) (T i).scratch := by
  have h₀ := source_before w.2.2.1 (min i d)
  have h₁ := history_room w (min_le_right i d)
  rw [history_succ] at h₁
  exact ⟨(T i).pos,Or.inl h₀,h₀.trans (Nat.le_add_right ..),le_rfl,
    lt_of_le_of_lt (Nat.add_le_add_left (h i) _) h₁,w.2.2.2.2.2⟩

theorem drainWindow (Z : Map r m) (h : Z.scratch ≤ s)
    (w : Windows N a r b m c ((d+1)*r+s)) :
    Windows N (source a c r d) r b m (history c r d) Z.scratch := by
  have h₁ := history_room w le_rfl
  rw [history_succ] at h₁
  have h₂ : b+m ≤ history c r d := w.2.2.2.1.trans (Nat.le_add_right ..)
  have h₃ : source a c r d + r ≤ b ∨ b+m ≤ source a c r d := by
    cases d with
    | zero => simpa [source] using w.2.1
    | succ d =>
      rw [source_succ]
      exact Or.inr (w.2.2.2.1.trans (Nat.le_add_right ..))
  exact ⟨Z.pos,h₃,source_before w.2.2.1 _,h₂,by omega,w.2.2.2.2.2⟩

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
      stepGate T h w i ++ walk T Z h hz w t ++ dagger (stepGate T h w i) := by
  simp only [walk,List.flatMap_cons,dagger,List.reverse_append,List.map_append,List.append_assoc]

theorem Bound.chain (hu : ∀ i < d, Bound (T i) u) (hv : Bound Z v)
    (h : ∀ i, (T i).scratch ≤ s) (hz : Z.scratch ≤ s) :
    Bound (Map.chain T Z d s h hz) (2*(d*u)+v) := by
  intro N a b c w
  have cost (j : ℕ) (hj : j ≤ d) :
      ((List.range j).flatMap (stepGate T h w)).length ≤ j*u := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (hu j hj (chainWindow T h w j))
  change (((List.range d).flatMap (stepGate T h w) ++ Z.gates (drainWindow Z hz w)
    ++ dagger ((List.range d).flatMap (stepGate T h w))) : Circuit N).length ≤ _
  simp only [List.length_append,dagger_cost]
  have hc := cost d le_rfl
  have he := hv (drainWindow Z hz w)
  omega

theorem walk_run {x : ℕ → Bits r} {y : Bits m}
    (ht : ∀ i < d, Computes (T i) (x i) (x (i+1))) (he : Computes Z (x d) y)
    (h : ∀ i, (T i).scratch ≤ s) (hz : Z.scratch ≤ s)
    (w : Windows N a r b m c ((d+1)*r+s)) (i j : ℕ) (e : i+j=d) :
    Transfer (walk T Z h hz w (List.range' i j))
      (source a c r i) b (history c r i) ((j+1)*r+s) (x i) y := by
  induction j generalizing i with
  | zero =>
    have eq : i=d := by omega
    subst i
    simp only [List.range'_zero,walk,List.flatMap_nil,dagger,List.reverse_nil,
      List.map_nil,List.nil_append,List.append_nil]
    exact transfer_more (he (drainWindow Z hz w)) (by omega)
  | succ j ih =>
    rw [List.range'_succ,walk_cons]
    have changeIndex (C : Circuit N) (k : ℕ) (hk : k = i)
        (hx : Transfer C (source a c r k) (history c r k) (history c r k+r)
          (T i).scratch (x i) (x (i+1))) :
        Transfer C (source a c r i) (history c r i) (history c r i+r)
          (T i).scratch (x i) (x (i+1)) := by
      subst k
      exact hx
    have ht' : Transfer (stepGate T h w i)
        (source a c r i) (history c r i) (history c r i+r) (T i).scratch (x i) (x (i+1)) := by
      unfold stepGate
      have H := ht i (by omega) (chainWindow T h w i)
      exact changeIndex _ (min i d) (min_eq_left (by omega)) H
    have hu' : Transfer (dagger (stepGate T h w i))
        (source a c r i) (history c r i) (history c r i+r) (T i).scratch (x i) (x (i+1)) := by
      unfold stepGate
      have H := Computes.reverse (ht i (by omega)) (chainWindow T h w i)
      change Transfer (dagger ((T i).gates (chainWindow T h w i))) _ _ _ _ _ _ at H
      exact changeIndex _ (min i d) (min_eq_left (by omega)) H
    have hg := ih (i+1) (by omega)
    rw [source_succ,history_succ] at hg
    have hb : b+m ≤ history c r i := w.2.2.2.1.trans (Nat.le_add_right ..)
    have ha := source_before w.2.2.1 i
    have hab : source a c r i + r ≤ b ∨ b+m ≤ source a c r i := by
      cases i with
      | zero => simpa [source] using w.2.1
      | succ i =>
        rw [source_succ]
        exact Or.inr (w.2.2.2.1.trans (Nat.le_add_right ..))
    intro t hx hw
    rw [Nat.succ_mul (j+1)] at hw
    have h₀ := blank_weaken hw (show r ≤ (j+1)*r+r+s by omega)
    have hf := blank_slice hw (show r+(T i).scratch ≤ (j+1)*r+r+s by have := h i; omega)
    have hs := blank_slice hw (show r+((j+1)*r+s) ≤ (j+1)*r+r+s by omega)
    obtain ⟨t₁,h₁,h₁'⟩ := ht' t hx hf
    obtain ⟨t₂,h₂,h₂'⟩ := hg t₁ (xor_load h₁' h₀) (keeps_blank h₁'.2 le_rfl hs)
    have hv := keeps_blank h₂'.2 (hb.trans (Nat.le_add_right _ _)) (keeps_blank h₁'.2 le_rfl hf)
    obtain ⟨t₃,h₃,h₃'⟩ := hu' t₂
      (at_preserved (at_preserved hx h₁'.2 (Or.inl ha)) h₂'.2 hab) hv
    refine ⟨t₃,?_,xor_restore hb h₀ h₁' h₂' h₃'⟩
    rw [run_append,run_append,h₁,h₂,h₃]

theorem Computes.chain {x : ℕ → Bits r} {y : Bits m}
    (ht : ∀ i < d, Computes (T i) (x i) (x (i+1))) (he : Computes Z (x d) y)
    (h : ∀ i, (T i).scratch ≤ s) (hz : Z.scratch ≤ s) :
    Computes (Map.chain T Z d s h hz) (x 0) y := by
  intro N a b c w
  have e := walk_run ht he h hz w 0 d (Nat.zero_add _)
  simp only [← List.range_eq_range',source,history,Nat.zero_mul,Nat.add_zero] at e
  exact e

theorem source_fast (ha : Fast f) (hc : Fast g) (hr : Fast h) (hi : Fast l) :
    Fast (fun q => source (f q) (g q) (h q) (l q)) :=
  A2TM.choose (p:=fun q => l q = 0) (nat_eq.comp (hi.pair (fast_const 0))) ha
    (nplus hc (nprod (nat_sub.comp (hi.pair (fast_const 1))) hr))

theorem Printed.chain {T : ∀ q, ℕ → Map (f q) (f q)} {Z : ∀ q, Map (f q) (g q)}
    {d s : ℕ → ℕ} (ht : ∀ {p j : ℕ → ℕ}, Fast p → Fast j → Printed (fun q => T (p q) (j q)))
    (he : Printed Z) (hd : Small d) (hs : Fast s)
    (h : ∀ q i, (T q i).scratch ≤ s q) (hz : ∀ q, (Z q).scratch ≤ s q) :
    Printed (fun q => Map.chain (T q) (Z q) (d q) (s q) (h q) (hz q)) := by
  have hr := he.input
  refine ⟨hr,he.output,nplus (nprod (nplus hd.binary (fast_const 1)) hr) hs,?_⟩
  intro W A B C hw ha hb hc w
  let D := fun q => stepGate (d:=d q) (T q) (h q) (w q)
  have hp := TMPair.unpair.fst
  have hj := TMPair.unpair.snd
  have hi := min_binary hj (hd.binary.comp hp)
  have ht₁ := source_fast (ha.comp hp) (hc.comp hp) (hr.comp hp) hi
  have ht₂ := nplus (hc.comp hp) (nprod hi (hr.comp hp))
  have ht₃ := nplus ht₂ (hr.comp hp)
  have hu : Uniform parameters W (rows D d) := by
    apply uniform_range_small D hw hd
    exact (ht hp hj).emit (hw.comp hp) ht₁ ht₂ ht₃
      (fun q => chainWindow (d:=d q.unpair.1) (T q.unpair.1) (h q.unpair.1)
        (w q.unpair.1) q.unpair.2)
  have hv := he.emit hw (source_fast ha hc hr hd.binary) hb (nplus hc (nprod hd.binary hr))
    (fun q => drainWindow (d:=d q) (Z q) (hz q) (w q))
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hu hv) (TMAdjoint.uniform_dagger hu)

end FourierSchur.MainXor

end
end

-- Main Xor Comp
section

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
    Windows N a n c r (c+r) F.scratch := by
  obtain ⟨_,_,_,_,_,_⟩ := w
  exact ⟨F.pos,Or.inl (by omega),by omega,le_rfl,by omega,by omega⟩

theorem after (F : Map n r) (G : Map r m)
    (w : Windows N a n b m c (r+max F.scratch G.scratch)) :
    Windows N c r b m (c+r) G.scratch := by
  obtain ⟨_,_,_,_,_,_⟩ := w
  exact ⟨G.pos,Or.inr (by omega),le_rfl,by omega,by omega⟩

def Map.comp (G : Map r m) (F : Map n r) : Map n m where
  scratch := r + max F.scratch G.scratch
  pos := G.pos
  gates w := F.gates (before F G w) ++ G.gates (after F G w) ++ F.gates (before F G w)

theorem Computes.comp (hG : Computes G z y) (hF : Computes F x z) :
    Computes (G.comp F) x y := by
  intro N a b c w s hx hz
  change Blank _ _ (r+max F.scratch G.scratch) at hz
  have h₀ := blank_weaken hz (Nat.le_add_right _ _)
  have hf := blank_slice hz (show r+F.scratch ≤ r+max F.scratch G.scratch by omega)
  have hu := blank_slice hz (show r+G.scratch ≤ r+max F.scratch G.scratch by omega)
  obtain ⟨s₁,h₁,he⟩ := hF (before F G w) s hx hf
  have hi := at_preserved hx he.2 (Or.inl w.2.2.1)
  obtain ⟨s₂,h₂,hp⟩ := hG (after F G w) s₁ (xor_load he h₀) (keeps_blank he.2 le_rfl hu)
  have hv := keeps_blank hp.2 (w.2.2.2.1.trans (Nat.le_add_right _ _)) (keeps_blank he.2 le_rfl hf)
  obtain ⟨s₃,h₃,hw⟩ := hF (before F G w) s₂ (at_preserved hi hp.2 w.2.1) hv
  refine ⟨s₃,?_,xor_restore w.2.2.2.1 h₀ he hp hw⟩
  change run (F.gates (before F G w) ++ G.gates (after F G w) ++ F.gates (before F G w)) _ = _
  rw [run_append,run_append,h₁,h₂,h₃]

theorem Bound.comp (hG : Bound G v) (hF : Bound F u) :
    Bound (G.comp F) (2*u+v) := by
  intro N a b c w
  change (F.gates (before F G w) ++ G.gates (after F G w) ++ F.gates (before F G w) : Circuit N).length ≤ _
  rw [List.length_append,List.length_append]
  have hf := hF (before F G w)
  have hg := hG (after F G w)
  omega

theorem Printed.comp {F : ∀ i, Map (f i) (h i)} {G : ∀ i, Map (h i) (g i)}
    (hG : Printed G) (hF : Printed F) :
    Printed (fun i => (G i).comp (F i)) := by
  refine ⟨hF.input,hG.output,nplus hF.output (max_fast hF.scratch hG.scratch),?_⟩
  intro W A B C hw ha hb hc w
  have hc' := nplus hc hF.output
  have h₁ := hF.emit hw ha hc hc' (fun i => before (F i) (G i) (w i))
  have h₂ := hG.emit hw hc hb hc' (fun i => after (F i) (G i) (w i))
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append h₁ h₂) h₁

end FourierSchur.MainXor

end
end

-- Main Xor Pair
section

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
    Windows N a n b r c F.scratch := by
  obtain ⟨_,_,_,_,_,_⟩ := w
  exact ⟨F.pos,by omega,by omega,by omega,by omega,by omega⟩

theorem pair₂ (F : Map n r) (G : Map n m)
    (w : Windows N a n b (r+m) c (max F.scratch G.scratch)) :
    Windows N a n (b+r) m c G.scratch := by
  obtain ⟨_,_,_,_,_,_⟩ := w
  exact ⟨G.pos,by omega,by omega,by omega,by omega,by omega⟩

def Map.pair (F : Map n r) (G : Map n m) : Map n (r+m) where
  scratch := max F.scratch G.scratch
  pos := Nat.add_pos_left F.pos _
  gates w := F.gates (pair₁ F G w) ++ G.gates (pair₂ F G w)

theorem xor_join {s t p : ℕ → Bool}
    (hz : BitXor b z s t) (hy : BitXor (b+r) y t p) : BitXor b (join z y) s p := by
  constructor
  · intro i
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin r ⊕ Fin m ≃ Fin (r+m)).surjective i
    cases j with
    | inl i =>
      change p (b+i.val) = (s (b+i.val) ^^ join z y (NandCompiler.left r m i))
      rw [NandCompiler.join_left,hy.2 _ (Or.inl (by omega)),hz.1 i]
    | inr i =>
      change p (b+(r+i.val)) = (s (b+(r+i.val)) ^^ join z y (NandCompiler.right r m i))
      rw [NandCompiler.join_right,← Nat.add_assoc,hy.1 i,hz.2 _ (Or.inr (by omega))]
  · intro i hi
    exact (hy.2 _ (by omega)).trans (hz.2 _ (by omega))

theorem Computes.pair (hF : Computes F x z) (hG : Computes G x y) :
    Computes (F.pair G) x (join z y) := by
  intro N a b c w s hx hz
  obtain ⟨p,hp,hh⟩ := hF (pair₁ F G w) s hx (blank_weaken hz (le_max_left ..))
  have ha := pair₁ F G w
  obtain ⟨q,hq,hq'⟩ := hG (pair₂ F G w) p (at_preserved hx hh.2 ha.2.1)
    (keeps_blank hh.2 ha.2.2.2.1 (blank_weaken hz (le_max_right ..)))
  refine ⟨q,?_,xor_join hh hq'⟩
  change run (F.gates (pair₁ F G w) ++ G.gates (pair₂ F G w)) _ = _
  rw [run_append,hp,hq]

theorem Bound.pair (hF : Bound F u) (hG : Bound G v) : Bound (F.pair G) (u+v) := by
  intro N a b c w
  change (F.gates (pair₁ F G w) ++ G.gates (pair₂ F G w)).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add (hF (pair₁ F G w)) (hG (pair₂ F G w))

theorem Printed.pair {F : ∀ i, Map (f i) (h i)} {G : ∀ i, Map (f i) (g i)}
    (hF : Printed F) (hG : Printed G) : Printed (fun i => (F i).pair (G i)) := by
  refine ⟨hF.input,nplus hF.output hG.output,max_fast hF.scratch hG.scratch,?_⟩
  intro W A B C hw ha hb hc w
  exact TMAdjoint.uniform_append
    (hF.emit hw ha hb hc (fun i => pair₁ (F i) (G i) (w i)))
    (hG.emit hw ha (nplus hb hF.output) hc (fun i => pair₂ (F i) (G i) (w i)))

end FourierSchur.MainXor

end
end

-- Main Xor Repeat
section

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
    Windows N a n (b+i.val*m) m c (F i).scratch := by
  have ht : (F i).scratch ≤ Finset.univ.sup (fun i => (F i).scratch) :=
    Finset.le_sup (f:=fun i => (F i).scratch) (Finset.mem_univ i)
  have hi := Nat.mul_le_mul_right m (show i.val+1 ≤ R from i.isLt)
  rw [Nat.succ_mul] at hi
  obtain ⟨_,_,_,_,_,_⟩ := w
  exact ⟨(F i).pos,by omega,by omega,by omega,by omega,by omega⟩

def Map.repeatPair (hR : 0<R) (F : Fin R → Map n m) : Map n (R*m) where
  scratch := Finset.univ.sup (fun i => (F i).scratch)
  pos := Nat.mul_pos hR (F ⟨0,hR⟩).pos
  gates w := (List.finRange R).flatMap (fun i => (F i).gates (repeatWindow hR F w i))

theorem repeat_scratch (hR : 0<R) (hw : ∀ i, (F i).scratch = u) :
    (Map.repeatPair hR F).scratch = u := by
  change Finset.univ.sup (fun i => (F i).scratch) = u
  apply Nat.le_antisymm (Finset.sup_le (fun i _ => (hw i).le))
  exact (hw ⟨0,hR⟩).ge.trans (Finset.le_sup (f:=fun i => (F i).scratch) (Finset.mem_univ _))

theorem repeat_side {i j : Fin R} (hi : i ≠ j) (k : Fin m) :
    b+j.val*m+k.val < b+i.val*m ∨ b+i.val*m+m ≤ b+j.val*m+k.val := by
  rcases lt_or_gt_of_ne hi with h|h
  · have hv := Nat.mul_le_mul_right m (show i.val+1 ≤ j.val from h)
    rw [Nat.succ_mul] at hv
    omega
  · have hv := Nat.mul_le_mul_right m (show j.val+1 ≤ i.val from h)
    rw [Nat.succ_mul] at hv
    omega

theorem repeat_run {x : Bits n} {y : Fin R → Bits m} (hR : 0<R)
    (w : Windows N a n b (R*m) c (Finset.univ.sup (fun i => (F i).scratch)))
    (hf : ∀ i, Computes (F i) x (y i)) (t : List (Fin R)) (ht : t.Nodup)
    (s : Bits N) (hx : AtBits (observe s) a x)
    (hz : Blank (observe s) c (Finset.univ.sup (fun i => (F i).scratch))) :
    ∃ q, run (t.flatMap (fun i => (F i).gates (repeatWindow hR F w i))) (ket s) = ket q ∧
      Keeps b (R*m) (observe s) (observe q) ∧
      ∀ j : Fin R, ∀ k : Fin m, observe q (b+j.val*m+k.val) =
        (observe s (b+j.val*m+k.val) ^^ if j ∈ t then y j k else false) := by
  induction t generalizing s with
  | nil =>
    refine ⟨s,rfl,fun _ _ => rfl,?_⟩
    simp
  | cons i t ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp ht
    have ww := repeatWindow hR F w i
    obtain ⟨p,hp,he⟩ := hf i ww s hx
      (blank_weaken hz (Finset.le_sup (f:=fun i => (F i).scratch) (Finset.mem_univ i)))
    obtain ⟨q,hq,hk,hq'⟩ := ih ht p (at_preserved hx he.2 ww.2.1)
      (keeps_blank he.2 ww.2.2.2.1 hz)
    refine ⟨q,?_,?_,?_⟩
    · rw [List.flatMap_cons,run_append,hp,hq]
    · intro j hj
      have hv := Nat.mul_le_mul_right m (show i.val+1 ≤ R from i.isLt)
      rw [Nat.succ_mul] at hv
      exact (hk _ hj).trans (he.2 _ (by omega))
    · intro j k
      rw [hq' j k]
      by_cases h : j=i
      · subst j
        rw [if_neg hi,Bool.xor_false,he.1 k,if_pos List.mem_cons_self]
      · rw [he.2 _ (repeat_side (Ne.symm h) k)]
        simp [h]

theorem Computes.repeatPair {x : Bits n} {y : Fin R → Bits m} (hR : 0<R)
    (hf : ∀ i, Computes (F i) x (y i)) :
    Computes (Map.repeatPair hR F) x (SchurCode.pack y) := by
  intro N a b c w s hx hz
  obtain ⟨q,hq,hk,he⟩ := repeat_run hR w hf _ (List.nodup_finRange R) s hx hz
  refine ⟨q,hq,?_,hk⟩
  intro j
  obtain ⟨⟨i,k⟩,rfl⟩ := (finProdFinEquiv : Fin R × Fin m ≃ Fin (R*m)).surjective j
  rw [SchurCode.pack_bit]
  have eq : b+(finProdFinEquiv (i,k)).val = b+i.val*m+k.val := by
    change b+(k.val+m*i.val) = _
    rw [Nat.mul_comm m]
    omega
  rw [eq,he i k,if_pos (List.mem_finRange i)]

theorem Bound.repeatPair (hR : 0<R) (hf : ∀ i, Bound (F i) u) :
    Bound (Map.repeatPair hR F) (R*u) := by
  intro N a b c w
  let gates := fun i => (F i).gates (repeatWindow hR F w i)
  have h (t : List (Fin R)) : (t.flatMap gates).length ≤ t.length*u := by
    induction t with
    | nil => simp
    | cons i t ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (t.length*u)]
      exact Nat.add_le_add (hf i (repeatWindow hR F w i)) ih
  have he := h (List.finRange R)
  rw [List.length_finRange] at he
  exact he

theorem sup_fast {f : Fin R → ℕ → ℕ} (hf : ∀ i, Fast (f i)) :
    Fast (fun q => Finset.univ.sup (fun i => f i q)) := by
  suffices h : ∀ t : Finset (Fin R), Fast (fun q => t.sup (fun i => f i q)) from h _
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using (fast_const (α:=ℕ) (0:ℕ))
  | @insert i t hi ih =>
    simp only [Finset.sup_insert]
    exact max_fast (hf i) ih

theorem print_empty (hf : Fast f) :
    Uniform parameters f (fun _ => []) := by
  have hk := SmallUniform.binary_k (w:=f) (fun _ => [])
  have he := (TMPlaceCore.fast_unsigned.comp hf).apply (u:=Prod.fst) hk
  apply (EffectiveLibraryTime.uniform_iff parameters _).mpr
  refine ⟨_,he,?_⟩
  intro t
  exact ⟨[],.nil,by rw [List.flatten_nil,List.append_nil]; rfl⟩

theorem print_list {U : ∀ q, Fin R → Circuit (f q)} (hf : Fast f)
    (hu : ∀ i, Uniform parameters f (fun q => U q i)) (t : List (Fin R)) :
    Uniform parameters f (fun q => t.flatMap (U q)) := by
  induction t with
  | nil => exact print_empty hf
  | cons i t ih => exact TMAdjoint.uniform_append (hu i) ih

theorem Printed.repeatPair {F : ∀ q, Fin R → Map (f q) (g q)} (hR : 0<R)
    (hf : ∀ i, Printed (fun q => F q i)) :
    Printed (fun q => Map.repeatPair hR (F q)) := by
  have h := hf ⟨0,hR⟩
  refine ⟨h.input,nprod (fast_const R) h.output,
    sup_fast (f:=fun i q => (F q i).scratch) (fun i => (hf i).scratch),?_⟩
  intro W A B C hw ha hb hc w
  refine print_list (U:=fun q i => (F q i).gates (repeatWindow hR (F q) (w q) i)) hw ?_
    (List.finRange R)
  intro i
  exact (hf i).emit hw ha (nplus hb (nprod (fast_const i.val) h.output)) hc
    (fun q => repeatWindow hR (F q) (w q) i)

end FourierSchur.MainXor

end
end

-- Main Xor Stack Guard
section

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
    Uniform parameters W D := by
  have hi := binary_k D
  have hh := (fast_unsigned.comp hw).apply (u:=Prod.fst) hi
  by_cases h : ∃ q, test q = true
  · obtain ⟨q₀,hq₀⟩ := h
    let u := fun x => if test x then x else q₀
    have hu : Fast u := ht.branch fast_id (fast_const q₀)
    have hg (x : ℕ) : test (u x) = true := by unfold u; split <;> assumption
    obtain ⟨y,hy,hv⟩ := (uniform_iff _ _).mp (hd u hu hg)
    have hy' : Writes (charge parameters D) (query parameters) y := by
      apply hy.reindex id (X + Polynomial.C (D q₀).length)
      intro t
      rw [eval_add,eval_X,eval_C]
      change (D (u t.1)).length + t.2 + _ ≤ ((D t.1).length + t.2 + _) + _
      simp only [id_eq]
      by_cases hx : test t.1 = true
      · have e : u t.1 = t.1 := if_pos hx
        have eq := congrArg (fun j => (D j).length) e
        omega
      · have e : u t.1 = q₀ := if_neg hx
        have eq := congrArg (fun j => (D j).length) e
        omega
    have hq := ht.apply (u:=Prod.fst) hi
    have hs := hy'.then_apply (show Poly TMParse.rest from TMParse.rest_fast)
    have hb := (hq.append hs).then_apply (poly_read (keep true))
    refine (uniform_iff _ _).mpr ⟨_,hh.append hb,?_⟩
    intro t
    change describes D t (unsigned (W t.1) ++
      read (keep true) (Γ'.bit (test t.1) :: TMParse.rest (y t)))
    rw [keep_if]
    obtain ⟨ts,hc,hts⟩ := hv t
    rw [hts,TMParse.rest_unsigned]
    unfold describes
    by_cases hx : test t.1 = true
    · refine ⟨ts,?_,by rw [if_pos hx]⟩
      have hk : u t.1 = t.1 := if_pos hx
      change List.Forall₂ (Describes t.2) (D (u t.1)) ts at hc
      rw [hk] at hc
      exact hc
    · exact ⟨[],by rw [he _ hx]; exact .nil,by simp [hx]⟩
  · refine (uniform_iff _ _).mpr ⟨_,hh,?_⟩
    intro t
    exact ⟨[],by rw [he _ (fun ht => h ⟨_,ht⟩)]; exact .nil,by simp; rfl⟩

theorem guard {test : ℕ → Bool} {D : ∀ x, Circuit (W x)}
    (ht : Fast test) (hw : Fast W) (hd : Uniform parameters W D) :
    Uniform parameters W (fun i => if test i then D i else []) := by
  refine mask ht hw (fun _ h => if_neg h) ?_
  intro u hu hv
  simp only [hv,if_true]
  exact uniform_reindex hd hu

def admissible (N a n b m c s : ℕ) : Bool :=
  decide (0<m) && (!(decide (b<a+n)) || !(decide (a<b+m))) &&
    !(decide (c<a+n)) && !(decide (c<b+m)) && decide (c+s<N) && !(decide (N<3))

theorem admissible_iff (N a n b m c s : ℕ) :
    admissible N a n b m c s = true ↔ Windows N a n b m c s := by
  simp [admissible,Windows,and_assoc]

theorem admissible_fast {I O S : ℕ → ℕ} (hw : Fast W) (ha : Fast A) (hi : Fast I)
    (hb : Fast B) (ho : Fast O) (hc : Fast C) (hs : Fast S) :
    Fast (fun q => admissible (W q) (A q) (I q) (B q) (O q) (C q) (S q)) := by
  have hl := nplus ha hi
  have hr := nplus hb ho
  have hd := (nat_lt.comp (hb.pair hl)).not.or (nat_lt.comp (ha.pair hr)).not
  have hx := ((nat_lt.comp ((fast_const 0).pair ho)).and hd).and (nat_lt.comp (hc.pair hl)).not
  have hy := hx.and (nat_lt.comp (hc.pair hr)).not
  exact (hy.and (nat_lt.comp ((nplus hc hs).pair hw))).and (nat_lt.comp (hw.pair (fast_const 3))).not

def issue {m : ℕ} (F : Map n m) (N a b c : ℕ) : Circuit N :=
  if h : admissible N a n b m c F.scratch then F.gates ((admissible_iff ..).mp h) else []

theorem issue_gates {m : ℕ} (F : Map n m) (hw : Windows N a n b m c F.scratch) :
    issue F N a b c = F.gates hw := by
  rw [issue,dif_pos ((admissible_iff ..).mpr hw)]

theorem issue_print {I O : ℕ → ℕ} {F : ∀ i, Map (I i) (O i)}
    (hf : ∀ u : ℕ → ℕ, Fast u → Printed (fun i => F (u i)))
    (hw : Fast W) (ha : Fast A) (hb : Fast B) (hc : Fast C) :
    Uniform parameters W (fun i => issue (F i) (W i) (A i) (B i) (C i)) := by
  have h := hf id fast_id
  have ht := admissible_fast hw ha h.input hb h.output hc h.scratch
  refine mask ht hw (fun _ e => dif_neg e) ?_
  intro u hu hv
  have hg := (hf u hu).emit (hw.comp hu) (ha.comp hu) (hb.comp hu) (hc.comp hu)
    (fun i => (admissible_iff ..).mp (hv i))
  have he (i : ℕ) : issue (F (u i)) (W (u i)) (A (u i)) (B (u i)) (C (u i)) =
      (F (u i)).gates ((admissible_iff ..).mp (hv i)) := issue_gates _ _
  simpa only [he] using hg

end FourierSchur.MainXor.Stack

end
end

-- Main Install Target
section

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
    (1:ℝ) ≤ (Nat.clog 2 (2*i*q):ℝ) := by
  have hi' : 0 < i := by omega
  have hq' : 0 < q := by omega
  have hh : 2 ≤ 2*i*q := (by omega : 2 ≤ 2*i).trans (Nat.le_mul_of_pos_right _ hq')
  refine ⟨Real.log_nonneg ?_,?_,?_⟩
  · exact_mod_cast (by omega : 1 ≤ 2*i*q)
  · rw [Real.log_le_iff_le_exp (by positivity)]
    let R := Nat.clog 2 (2*i*q)
    have hn : 2*i*q ≤ 2^R := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
    refine le_trans (b:=(2:ℝ)^R) (by exact_mod_cast hn) ?_
    have h₂ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    simpa only [← Real.exp_nat_mul,mul_one] using
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h₂ R)
  · exact_mod_cast (show 1 ≤ Nat.clog 2 (2*i*q) from Nat.clog_pos (by decide) hh)

theorem printFee_bound (hJ : 0 < J) (hc : 0 < c) (hi : 2 ≤ i) (hq : 10 ≤ q) :
    J * Real.log (2*(i:ℝ)*q)^c ≤ (((printFee J c).eval (Nat.clog 2 (2*i*q)):ℕ):ℝ) := by
  obtain ⟨h₀,hu,h₁⟩ := log_request hi hq
  have hr := (Real.rpow_le_rpow h₀ hu hc.le).trans
    (Real.rpow_le_rpow_of_exponent_le h₁ (Nat.le_ceil c))
  rw [Real.rpow_natCast] at hr
  rw [printFee,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    Nat.cast_mul ⌈J⌉₊,Nat.cast_pow]
  exact mul_le_mul (Nat.le_ceil J) hr (Real.rpow_nonneg h₀ _) (hJ.le.trans (Nat.le_ceil J))

theorem include_width (P : Polynomial ℕ) (hp : 0 < p)
    (hJ : 0 < J) (hc : 0 < c) (hi : 2 ≤ i) (hq : 10 ≤ q)
    (ht : t ≤ i*P.eval (Nat.clog 2 (2*i*q)))
    (ha : (a:ℝ) ≤ targetCost (weight p) J c (i,i,q)) :
    ((t+a:ℕ):ℝ) ≤ weight p i i * (((P+printFee J c).eval (Nat.clog 2 (2*i*q)):ℕ):ℝ) := by
  have hw := weight_lower hp (m:=i) (w:=i) (by omega) (by omega)
  have hb := (Nat.cast_le (α:=ℝ)).mpr ht
  rw [Nat.cast_mul] at hb
  rw [Nat.cast_add,Polynomial.eval_add,Nat.cast_add,mul_add]
  exact add_le_add (hb.trans (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)))
    (ha.trans (mul_le_mul_of_nonneg_left (printFee_bound hJ hc hi hq)
      ((Nat.cast_nonneg _).trans hw)))

end FourierSchur.MainInstall.Recursive

end
end

-- Main Tensor Live Support
section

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

theorem plain_active (U : Circuit n) : Active U (2*U.length) := by
  induction U with
  | nil => exact ⟨[],le_rfl,by simp⟩
  | cons G U ih =>
    obtain ⟨xs,hx,ht⟩ := ih
    refine ⟨List.ofFn (fun i => (G.wires (.inl i)).val) ++ xs,?_,?_⟩
    · rw [List.length_append,List.length_ofFn,List.length_cons]
      have := G.arity
      omega
    · intro F hf i
      rw [List.mem_append]
      rcases List.mem_cons.mp hf with rfl|h
      · exact Or.inl (List.mem_ofFn.mpr ⟨i,rfl⟩)
      · exact Or.inr (ht F h i)

theorem routed_active (r : Route k n) (C : Circuit k) : Active (r.apply C) k := by
  rw [Route.normalized]
  refine ⟨List.ofFn (fun i => (r.index i).val),by rw [List.length_ofFn],?_⟩
  intro G hg i
  obtain ⟨F,_,rfl⟩ := List.mem_map.mp hg
  exact List.mem_ofFn.mpr ⟨F.wires (.inl i),congrArg Fin.val (r.active F.wires i).symm⟩

def liveCost (T : Machine) (b : ℕ) := (T b.unpair.1).1

theorem billed_active (h : Billed (Extended (Lock T)) U g l) :
    Active U (2*g + (l.map (liveCost T)).sum) := by
  induction h with
  | gates C => exact plain_active C
  | @call b C hC =>
    obtain ⟨k,c,r,h,rfl⟩ := MainSwap.Direct.locate hC
    cases h
    simp only [List.map_singleton,List.sum_singleton,mul_zero,zero_add]
    exact routed_active r _
  | seq _ _ ih ik =>
    obtain ⟨xs,hx,hx'⟩ := ih
    obtain ⟨ys,hy,hy'⟩ := ik
    refine ⟨xs++ys,?_,?_⟩
    · rw [List.length_append,List.map_append,List.sum_append]
      omega
    · intro G hg i
      rw [List.mem_append]
      exact (List.mem_append.mp hg).imp (fun h => hx' _ h i) (fun h => hy' _ h i)

end FourierSchur.MainTensor.Live

end
end

-- Main Tensor Live Rates
section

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
    RecursionNode.volume ((entries K x).vals.map (restore (clock K x))) ≤ 2*(clock K x)^6*x.1 := by
  obtain ⟨p,ht,_⟩ := RowCircuitGenerator.public_precision K hx
  obtain ⟨hu,he,hL,_⟩ := RowCircuitGenerator.capacity K hx
  obtain ⟨_,hw,hw',hm⟩ := (RecursionNodePrint.usable_iff ..).mp hu
  have h := (RecursionNode.basis_geometry ht hw hw' hm he zero_lt_one hL).1
  rw [← RowCircuitGenerator.tape_eq (p:=p) (A:=1) (by simpa using ht) hu] at h
  simp only [entries,(RowCircuitGenerator.cap hx).2.2.1]
  exact h

theorem load_bound (hx : RowCircuitGenerator.valid x) (h : (names K x true).Perm (markers K x))
    (ht : ∀ z ∈ (entries K x).vals, actual V T lib (clock K x) e z (ts z)) :
    ((names K x true).map (liveCost T)).sum ≤ 2*(clock K x)^6*x.1*(((clock K x)^2)^e) := by
  rw [(h.map (liveCost T)).sum_eq,markers,List.map_map]
  refine (RowEncoding.total_fee (L:=clock K x) (e:=e) (entries K x).vals
    (f:=liveCost T ∘ label (clock K x)) ?_).trans (Nat.mul_le_mul_right _ (volume K hx))
  intro z hz
  rw [Function.comp_apply,liveCost,(tag_read _ _).2]
  exact (ht z hz).1.1

def capacity (c e L : ℕ) :=
  5 + 2*(L^(c+6)*(1+(L^2)^e)) + 2*L^6*(L^2)^e

def coefficient (K c e i : ℕ) := capacity c e (2000*(i+2+K))

theorem coefficient_poly (K c e : ℕ) : IsPolynomial (coefficient K c e) := by
  have h := (const 2000).mul ((index.add (const 2)).add (const K))
  have hP := (h.pow 2).pow e
  exact ((const 5).add ((const 2).mul ((h.pow (c+6)).mul ((const 1).add hP)))).add
    (((const 2).mul (h.pow 6)).mul hP)

theorem width_charge (h : Load T K e) (hx : RowCircuitGenerator.valid x)
    (hb : Billed (Extended (Lock T)) U k (names K x true))
    (hk : (k:ℝ) ≤ 2*(x.1:ℝ) + RowEncoding.count (clock K x) x.1 e c) :
    ∃ b : ℕ, Active U b ∧ b+1 ≤ x.1 * coefficient K c e (Nat.clog 2 (2*x.1*x.2.2)) := by

  let L := clock K x
  have he : coefficient K c e (Nat.clog 2 (2*x.1*x.2.2)) = capacity c e L := by
    simp [coefficient,L,clock,RowCircuitGenerator.ticks,RecursionNodePrint.bits,
      RowCircuitGenerator.natural,RowCircuitGenerator.reciprocal,hx]
  have hk' : k ≤ 2*x.1 + L^(c+6)*(1+(L^2)^e)*x.1 := by
    unfold RowEncoding.count at hk
    exact_mod_cast hk
  have hn : 2 ≤ x.1 := ((RowCircuitGenerator.valid_iff x).mp hx).1
  refine ⟨_,billed_active hb,?_⟩
  rw [he,capacity]
  refine (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hk') (h x hx))
    (show 1 ≤ x.1 by omega)).trans ?_
  change 2*(2*x.1 + L^(c+6)*(1+(L^2)^e)*x.1) + 2*L^6*x.1*((L^2)^e)+x.1 ≤ _
  exact le_of_eq (by ring)

end FourierSchur.MainTensor.Live

end
end

-- Main Space Family
section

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
    (hF : ComputesBits F x y) : Computes (Map.lift F) x y :=
  fun w => window_transfer w F.safe F.ready hF

theorem Bound.lift (F : BinaryMap n m) : Bound (Map.lift F) (12*F.count+m) :=
  fun w => (window_cost w F.safe F.ready).2

theorem Printed.lift {F : ∀ i, BinaryMap (f i) (g i)} (hF : WordPrinted F) :
    Printed (fun i => Map.lift (F i)) := by
  refine ⟨hF.input,hF.output,hF.printed.count,?_⟩
  intro W A B C hw ha hb hc w
  exact window_print (R:=fun i => (F i).rows) (O:=fun i => (F i).out)
    hw ha hF.input hb hF.output hc hF.printed.count (hF.printed.rows TMPair.unpair.snd)
    (hF.printed.ports (min_binary TMPair.unpair.snd
      (nat_sub.comp ((hF.output.comp TMPair.unpair.fst).pair (fast_const 1)))))
    w (fun i => (F i).safe) (fun i => (F i).ready)

def Map.read (hm : 0<m) (X : ℕ → ℕ) (hx : Accepts n m X) : Map n m :=
  Map.lift (BinaryMap.wiring hm X hx)

theorem Computes.read {x : Bits n} {y : Bits m} {X : ℕ → ℕ}
    (hm : 0<m) (hx : Accepts n m X)
    (he : ∀ i : Fin m, x ⟨X i.val,hx _ i.isLt⟩ = y i) :
    Computes (Map.read hm X hx) x y :=
  Computes.lift (ComputesBits.wiring hm hx he)

theorem Bound.read (hm : 0<m) (X : ℕ → ℕ) (hx : Accepts n m X) :
    Bound (Map.read hm X hx) m := by
  refine Bound.mono (Bound.lift (BinaryMap.wiring hm X hx)) ?_
  change 12*0+m ≤ m
  omega

theorem Printed.read {X : ℕ → ℕ → ℕ} (hf : Fast f) (hg : Fast g)
    (hm : ∀ i, 0<g i) (hx : ∀ i, Accepts (f i) (g i) (X i))
    (hs : TableBits (fun q : ℕ => X q.unpair.1)) :
    Printed (fun i => Map.read (hm i) (X i) (hx i)) :=
  Printed.lift ⟨hf,hg,BinaryPrinted.wiring hm hx hs⟩

end FourierSchur.MainXor

end
end

-- Main Space Bank
section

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
    ComputesBits (feed hm hM hw D) (frame X) (frame (applyFeed hm M D X)) :=
  ComputesBits.tab (D:=fun i => lin hm hw (D i).coeff (D i).source)
    (fun _ => lin_bound ..) hM (fun i => lin_run hm hw (D i.val).coeff (D i.val).source X)

theorem feed_print (hf : Fast f) (hl : Fast l) (hg : Small g)
    (hm : ∀ q, 0<f q) (hM : ∀ q, 0<l q) (hw : ∀ q, 0<g q) {D : ℕ → ℕ → Row I}
    (hd : RowsFast (fun q : ℕ => D q.unpair.1 q.unpair.2)) :
    BinaryPrinted (fun q => feed (hm q) (hM q) (hw q) (D q)) := by

  refine BinaryPrinted.tab (D:=fun q i => lin (hm q) (hw q) (D q i).coeff (D q i).source)
    (nprod hf hg.binary) hg.binary (linearFee_fast (Fintype.card I) hg.binary) hl
    (fun _ _ => lin_bound ..) hM ?_
  exact combine_print (A:=fun q : ℕ => (D q.unpair.1 q.unpair.2).coeff)
    (S:=fun q : ℕ => (D q.unpair.1 q.unpair.2).source)
    (hf.comp TMPair.unpair.fst) (hg.comp TMPair.unpair.fst)
    (fun q => hm q.unpair.1) (fun q => hw q.unpair.1) hd.coeff hd.source Finset.univ.toList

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
    groupBank (ungroupBank X) r = X r := by
  funext i
  simp only [groupBank, ungroupBank, Equiv.symm_apply_apply]

theorem group_run (hR : 0<R) (hm : 0<m) (hw : 0<w) (X : Bank (R*m) w) :
    ComputesBits (group hR hm hw) (frame X) (pack (fun r => frame (groupBank X r))) := by
  apply ComputesBits.wiring
  exact regroup (fun i => code (X i))

theorem ungroup_run (hR : 0<R) (hm : 0<m) (hw : 0<w) (X : Fin R → Bank m w) :
    ComputesBits (ungroup hR hm hw) (pack (fun r => frame (X r))) (frame (ungroupBank X)) := by
  apply ComputesBits.wiring
  exact unregroup (fun r i => code (X r i))

theorem group_print (hR : 0<R) (hm : ∀ q, 0<f q) (hw : ∀ q, 0<g q) :
    BinaryPrinted (fun q => group hR (hm q) (hw q)) :=
  ⟨fast_const 0,firstPair_fast,fun {_} hi => hi⟩

theorem ungroup_print (hR : 0<R) (hm : ∀ q, 0<f q) (hw : ∀ q, 0<g q) :
    BinaryPrinted (fun q => ungroup hR (hm q) (hw q)) :=
  ⟨fast_const 0,firstPair_fast,fun {_} hi => hi⟩

end FourierSchur.MainSpace

end
end
