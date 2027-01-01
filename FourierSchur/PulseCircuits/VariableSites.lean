import FourierSchur.PulseCircuits.Masks
import FourierSchur.AlphabetCircuits.HotControl
import FourierSchur.SparsePulses.Resources
import FourierSchur.SparsePulses.PlaceProgram
import FourierSchur.AlphabetCircuits.BankOuter

-- Pulse Slot Variable Sites
section

/-! Apply the one-letter Walsh circuit at precisely the occupied sites.
The list of gates does not depend on the mask. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model NandCompiler BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open Control (place flat split_pack place_run pack)
open GridFlagAux (turn)
open scoped Classical Matrix
variable {p w k K d n : ℕ}

def selected (d : ℕ) (C : Circuit (width (Fin d))) (s : Bits K) (L : List (Fin K)) :=
  siteList d C (L.filter s)

def splitAt (K n : ℕ) := turn (flat (width (Bits K)) n)

def onBit (K : ℕ) (s : Bits (width (Bits K))) (i : Fin K) :=
  s (loc (Fin K) 1 (i,0))

theorem switch (i : Fin K) (C : Circuit n) :
    ∃ E : Circuit (width (Bits K)+n), E.length ≤ 22*C.length ∧
    ∀ (ψ : Space (width (Bits K)+n)) (s : Bits (width (Bits K))),
      Model.split (splitAt K n) (run E ψ) s =
        if onBit K s i then run C (Model.split (splitAt K n) ψ s)
        else Model.split (splitAt K n) ψ s := by
  obtain ⟨D,hD,h⟩ := PulseSparsePlace.control C
  let e := splitAt K n
  let j : Fin (width (Bits K)) := loc (Fin K) 1 (i,0)
  refine ⟨place (Control.promote e (Control.bitLayout j)) D,
    (Control.place_length _ _).trans_le hD,?_⟩
  intro ψ s
  rw [Control.promote_control _ _ (run C) true D h,Control.bitLayout_index]
  rfl

theorem filtered (d : ℕ) (C : Circuit (width (Fin d))) (L : List (Fin K)) :
    let n := width (Tableaux.Word K d)
    ∃ E : Circuit (width (Bits K)+n), E.length ≤ L.length*(22*C.length) ∧
    ∀ (ψ : Space (width (Bits K)+n)) (s : Bits (width (Bits K))),
      Model.split (splitAt K n) (run E ψ) s =
        run (selected d C (onBit K s) L) (Model.split (splitAt K n) ψ s) := by
  intro n
  induction L with
  | nil => exact ⟨[],by simp,fun _ _ => rfl⟩
  | cons i L ih =>
    obtain ⟨E,hE,h⟩ := ih
    obtain ⟨F,hF,h'⟩ := switch i (place (BinaryQFT.localLayout (siteWires d i)) C)
    rw [Control.place_length] at hF
    refine ⟨E ++ F,?_,?_⟩
    · rw [append_cost,List.length_cons,add_mul,one_mul]
      exact Nat.add_le_add hE hF
    intro ψ s
    rw [run_append,h',h]
    cases he : onBit K s i <;>
      simp only [selected,List.filter_cons,he,if_true,Bool.false_eq_true,if_false,siteList,run_append]

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Witness
section

/-! Distinguishing the nonzero summands on the common wire set. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6900
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open scoped Classical
variable {K k l p w m B : ℕ} {a : Word p}

variable (c : Frame p w K k) (d : Frame p w K l)

def spectator (q : Requests p m) (t : Fin m) (B : ℕ) (i : KeyFor k l w a) :=
  code (d.fill i.1,c.rest q t B (exampleWord i))

theorem spectator_inj (q : Requests p m) (hu : Unique q) (t : Fin m)
    (ht : q t = some a) :
    Set.InjOn (spectator (a:=a) c d q t B) {i | used B i} := by
  intro x hx y hy e
  have he := Encoding.inj e
  have hs := congrArg Prod.fst he
  have hr := congrArg Prod.snd he
  have hword := c.rest_eq q t hr (((c.cell q hu _ t B).trans (data_empty q hu t ht x hx)).trans
    ((c.cell q hu _ t B).trans (data_empty q hu t ht y hy)).symm)
  have h₁ : x.1 = y.1 := d.inj hs
  exact (recover_sample x hx).symm.trans
    ((congrArg₂ (PulseSlot.recover a B) h₁ hword).trans (recover_sample y hy))

theorem rest_stable (q : Requests p m) (hu : Unique q) (t : Fin m)
    (ht : q t = some a) (i : KeyFor k l w a) (u : Tableaux.Word i.2.1.card (2*2^w))
    (h : (if i.2.1.card ≤ B then none else some u) = i.2.2.2) :
    c.rest q t B (family a i.2.1 i.2.2.1.val u) = c.rest q t B (exampleWord i) := by
  by_cases hs : i.2.1.card ≤ B
  · cases c with
    | sites s z =>
      have he := change_row s z a i.2.1 i.2.2.1.val i.2.2.1.property hu ht hs u (sample i)
      exact Prod.ext (Prod.ext he.1 he.2.1) (funext fun j => he.2.2.1 j.val j.property)
  rw [if_neg hs] at h
  unfold exampleWord sample
  rw [← h]
  rfl

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Matrix
section

/-! Matrix entries on the complete input register, including inactive sites. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model NandCompiler BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open Control (place flat split_pack place_run pack)
open GridFlagAux (turn)
open scoped Classical Matrix
variable {p w k K d n : ℕ}

open HighestWeight

theorem mask_read (s : Bits K) : onBit K (code s) = s :=
  funext fun i => code_loc s i 0

theorem selected_entry (C : Circuit (width (Fin d))) (s : Bits K)
    (x y : Tableaux.Word K d) :
    run (selected d C s (List.finRange K)) (ket (code x)) (code y) =
    ∏ i, (if s i then run C (ket (code (x i))) (code (y i))
          else ket (code (x i)) (code (y i))) := by
  rw [← OriginalAlphabet.product_ket (letterWires K d) (code x),selected,
    site_action _ _ _ ((List.nodup_finRange K).filter s),state_at]
  apply Finset.prod_congr rfl
  intro i _
  simp only [List.mem_filter,List.mem_finRange,true_and,read_word]
  split <;> rfl

def gated (K d : ℕ) (C : Circuit (width (Fin d)))
    (D : Circuit (width (Bits K)+width (Tableaux.Word K d))) :=
  ∀ (ψ : Space (width (Bits K)+width (Tableaux.Word K d))) (s : Bits (width (Bits K))),
    Model.split (splitAt K _) (run D ψ) s =
      run (selected d C (onBit K s) (List.finRange K)) (Model.split (splitAt K _) ψ s)

theorem gate (K d : ℕ) (C : Circuit (width (Fin d))) :
    ∃ D : Circuit (width (Bits K)+width (Tableaux.Word K d)), D.length ≤ K*(22*C.length) ∧ gated K d C D := by
  obtain ⟨D,hD,h⟩ := filtered d C (List.finRange K)
  rw [List.length_finRange] at hD
  exact ⟨D,hD,h⟩

theorem gate_entry {C : Circuit (width (Fin d))} {D} (h : gated K d C D)
    (s t : Bits K) (x y : Tableaux.Word K d) :
    run D (ket (code (s,x))) (code (t,y)) =
      if t = s then ∏ i, (if s i then run C (ket (code (x i))) (code (y i))
        else ket (code (x i)) (code (y i))) else 0 := by
  rw [GridFlagAux.code_pack,GridFlagAux.code_pack,← GridFlagAux.pack_turn,
    ← GridFlagAux.pack_turn (flat _ _) (code s),← split_pack]
  unfold gated splitAt at h
  rw [h,GridFlagAux.split_ket,mask_read]
  by_cases he : t = s
  · subst t
    rw [if_pos rfl,if_pos rfl,selected_entry]
  · rw [if_neg he,if_neg (fun h => he (Encoding.inj h)),map_zero]
    rfl

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Error
section

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
set_option maxRecDepth 7200
set_option maxHeartbeats 2600000
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic
open scoped Classical
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}
variable (c : Frame p w K k) (d : Frame p w K l)

def part (m : ℕ) (hk : k ≤ K) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Axis (2^p) (2^w) → ZMod (2^κ)) (x : Distribution k l (2^w) a)
    (i : KeyFor k l w a) : Slice K (2^widthN (K+m)) (2^w) κ τ :=
  ⟨i.2.1.card,mask_le hk i.2.1,(mask_le hk i.2.1).trans_lt (cap_count K m),
    register a dual y i.2.1.card v z,x i.1 i.2.1 i.2.2.1,i.2.2.2⟩

def routedInput (hk : k ≤ K) (q : Requests p m) (t : Fin m) (b : ℕ)
    (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Axis (2^p) (2^w) → ZMod (2^κ)) (x : Distribution k l (2^w) a) :=
  PulseCompact.join (spectator c d q t (b^2))
    (fun i => (part m hk dual y v z x i).start b (cap_letters w) (by positivity))

abbrev idleWidth (K p w m b : ℕ) (t : Fin m) :=
  width (Initial p w K × (Initial p w K × ((Fin m → Word (p+1+1)) ×
    (Fin K → Word (p+1) × Count (K+m) × Word (w+1)))) ×
    ({j : Fin m // j ≠ t} → Count (K+m) × (Fin (b^2) → Word (w+1))))

theorem routed_error (hk : k ≤ K) (q : Requests p m) (hq : PulseRoute.Unique q)
    (t : Fin m) (ht : q t = some a) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth K m b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Axis (2^p) (2^w) → ZMod (2^κ)) (x x' : Distribution k l (2^w) a) :
    let n := idleWidth K p w m b t
    let f := routedInput (a:=a) c d hk q t b dual y v z
    let L := width (Labels k l (2^p) (2^w))
    let g := assembled hr hb hk (address (k:=k) (l:=l) (r:=2^w) (a:=a)) dual y v z
    ‖defect (beside n V) (Nat.add_le_add_left e n) (f x) (f x')‖^2 =
      ‖defect (beside L U) (Nat.add_le_add_left h L) (g x) (g x')‖^2 := by
  intro n f L g
  have hz (X : Distribution k l (2^w) a) (i : KeyFor k l w a) (hi : ¬used (b^2) i) :
      (part m hk dual y v z X i).start b (cap_letters w) (by positivity) = 0 :=
    start_zero _ _ _ hi
  unfold f g routedInput assembled
  rw [used_error _ _ (spectator_inj c d q hq t ht) _ _ (hz x) (hz x') V e,beside,join_error _ (address_inj a) _ _ U h]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun u : ℝ => u^2) (hf (part m hk dual y v z x i) (part m hk dual y v z x' i)
    rfl rfl rfl)

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Transfer
section

/-! Exact transition amplitudes. The inactive sites enforce a Kronecker
delta, and the occupied sites give the power matrix in their original order. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model NandCompiler BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open Control (place flat split_pack place_run pack)
open GridFlagAux (turn)
open scoped Classical Matrix
variable {p w k K d n : ℕ}

open HighestWeight SiteWidth
variable {C : Circuit (width (CharAt p w))} {D : Circuit (width (Initial p w K))}
variable {U : Haar.Mat (2*(2^p*2^w))}

def Letter (C : Circuit (width (CharAt p w))) (U : Haar.Mat (2*(2^p*2^w))) :=
  ∀ x y : CharAt p w, run C (ket (code x)) (code y) = U y x

theorem transfer (hc : Letter (p:=p) (w:=w) C U) (h : gated K (2*(2^p*2^w)) C D)
    (s : Bits K) (z : Spare p w s) (u : Source p w (occupied s).card) (y : Source p w K) :
    run D (ket (code (s,live s z u))) (code (s,y)) =
      if (wordEquiv (occupied s) y).1 = z then
        powerMatrix (occupied s).card U (wordEquiv (occupied s) y).2 u else 0 := by
  rw [gate_entry h,if_pos rfl]
  have ht := restricted_prod (occupied s) z (fun i a => U a (u i)) y
  refine Eq.trans ?_ ht
  apply Finset.prod_congr rfl
  intro i _
  by_cases hs : s i = true
  · have hi : i ∈ occupied s := Finset.mem_filter.mpr ⟨Finset.mem_univ i,hs⟩
    rw [if_pos hs,hc,restricted,dif_pos hi]
    simp only [live,wordEquiv,Equiv.coe_fn_symm_mk,dif_pos hi]
  · have hi : i ∉ occupied s := fun hh => hs (Finset.mem_filter.mp hh).2
    rw [if_neg hs,restricted,dif_neg hi,Pi.single_apply]
    have hj : Function.Injective (code (A:=CharAt p w)) := fun _ _ he => Encoding.inj he
    simp [live,wordEquiv,hi,ket,hj.eq_iff]

theorem on_frame (c : Frame p w K k) (hc : Letter (p:=p) (w:=w) C U)
    (h : gated K (2*(2^p*2^w)) C D) (x y : Source p w k) :
    run D (ket (code (c.fill x))) (code (c.fill y)) = powerMatrix k U y x := by
  cases c with
  | sites s z =>
    rw [Frame.fill,Frame.fill,transfer hc h]
    simp only [live,Equiv.apply_symm_apply,if_true]

theorem in_frame (c : Frame p w K k) (hc : Letter (p:=p) (w:=w) C U)
    (h : gated K (2*(2^p*2^w)) C D) (x : Source p w k) (y : Initial p w K)
    (hy : run D (ket (code (c.fill x))) (code y) ≠ 0) :
    y ∈ Set.range c.fill := by
  obtain ⟨t,v⟩ := y
  cases c with
  | sites s z =>
    rw [Frame.fill] at hy
    have he : t = s := by
      by_contra hn
      rw [gate_entry h,if_neg hn] at hy
      exact hy rfl
    subst t
    rw [transfer hc h] at hy
    split at hy
    · next he =>
        refine ⟨(wordEquiv (occupied s) v).2,Prod.ext rfl ?_⟩
        change (wordEquiv (occupied s)).symm (z,(wordEquiv (occupied s) v).2) = v
        rw [← he,Prod.mk.eta,Equiv.symm_apply_apply]
    exact (hy rfl).elim

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Layout
section

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
set_option maxRecDepth 7200
set_option maxHeartbeats 2600000
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail
open PulseRoutePlace
open scoped Classical
variable {K k l p w m b N κ τ M : ℕ}
variable (c : Frame p w K k) (d : Frame p w K l)

abbrev MetaAt (p w K m : ℕ) := Initial p w K × Meta (p+1) w K m
abbrev After (K p w b κ τ : ℕ) :=
  Full (ControlData p w κ τ) (Signals (2^w) κ τ) (Initial p w K)
    (MetaAt p w K (2^p)) (Cell K w (2^p) b) (2^p)

def payload (b : ℕ) (u : PairWords k l (2^p) (2^w)) :
    Payload (Initial p w K) (MetaAt p w K (2^p)) (Cell K w (2^p) b) (2^p) :=
  let o := c.out (allGroups p) (b^2) u.1
  (d.fill u.2,(o.1,o.2.1),o.2.2)

def batch (b : ℕ) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (x : GridAmplitudes k l p w κ) : Space (width (After K p w b κ τ)) :=
  ∑ z, PulseRoutePlace.physical (controls dual y v z) (spread (controls dual y v z)) (payload c d b) (x z)

def callOn (t : Word p) (e : rowWidth K (2^p) b w κ τ ≤ M) (V : Circuit M) :=
  placed (ControlData p w κ τ) (Signals (2^w) κ τ) (Initial p w K) (MetaAt p w K (2^p))
    (Cell K w (2^p) b) t e V

theorem call_length (t : Word p) (e : rowWidth K (2^p) b w κ τ ≤ M)
    (V : Circuit M) : (callOn (K:=K) (w:=w) (κ:=κ) (τ:=τ) (b:=b) t e V).length = V.length :=
  placed_length _ _ _ _ _ t e V

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Arrange
section

/-! A single reversible loading pass with masks and spare digits on the wires. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6900
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open scoped Classical
variable {K k l p w m B : ℕ} {a : Word p}

open RoutingCircuit NandCompiler

abbrev Pair (p w K : ℕ) := Initial p w K × Initial p w K
abbrev Before (K p w κ τ : ℕ) := ControlData p w κ τ × Pair p w K

variable {b κ τ : ℕ}

def staged (b : ℕ) (x : Before K p w κ τ) :=
  ((x.1,spread x.1),x.2.2,finish (b^2) (allGroups p,x.2.1))

def arrange (b : ℕ) (x : Before K p w κ τ) : After K p w b κ τ :=
  let a := staged b x
  (a.1,a.2.1,(a.2.2.1,a.2.2.2.1),a.2.2.2.2)

def outCost (p w K b : ℕ) :=
  2+(2+(preCost p w K + forwardCost (p+1) w K (2^p) (b^2)))

def inCost (p w K b : ℕ) :=
  reverseCost (p+1) w K (2^p) (b^2) + postCost p w K

def arrangeCost (K p w b κ τ : ℕ) :=
  192*(outCost p w K b + inCost p w K b) +
    3*(width (Before K p w κ τ)+width (After K p w b κ τ))

theorem arrange_forward (K p w b κ τ : ℕ) :
    From (fun x : Before K p w κ τ => x) (arrange b) (outCost p w K b) := by
  let f := fun x : Before K p w κ τ => x
  have h := From.self f
  have hs := (send p w K (2^p) (b^2)).restrict (fun x : Before K p w κ τ => (allGroups p,x.2.1))
  have ht := ((PulseSparse.constant f (PulseSparse.codeQ (slots (allGroups p)))).pair
    h.snd.fst).trans hs
  have hu : From f (staged b) (outCost p w K b) :=
    ((h.fst.pair (wire_spread h.fst)).pair (h.snd.snd.pair ht)).weaken (by unfold outCost; omega)
  have g := From.self (staged (K:=K) (p:=p) (w:=w) (κ:=κ) (τ:=τ) b)
  have a := g.snd.snd
  exact (hu.trans (g.fst.pair (g.snd.fst.pair ((a.fst.pair a.snd.fst).pair a.snd.snd)))).weaken (by omega)

theorem arrange_backward (K p w b κ τ : ℕ) :
    From (arrange (K:=K) (p:=p) (w:=w) (κ:=κ) (τ:=τ) b) (fun x => x)
      (inCost p w K b) := by
  have h := From.self (arrange (K:=K) (p:=p) (w:=w) (κ:=κ) (τ:=τ) b)
  have a := h.snd.snd
  have hs := (retrieve p w K (2^p) (b^2)).restrict
    (fun x : Before K p w κ τ => (allGroups p,x.2.1))
  have ht := (a.fst.fst.pair (a.fst.snd.pair a.snd)).trans hs
  exact (h.fst.fst.pair (ht.snd.pair h.snd.fst)).weaken (by unfold inCost; omega)

theorem arrange_circuit (K p w b κ τ : ℕ) :
    Reach (fun x : Before K p w κ τ => ket (code x))
      (fun x => ket (code (arrange b x))) (arrangeCost K p w b κ τ) :=
  Reach.of_from (arrange_forward K p w b κ τ) (arrange_backward K p w b κ τ)

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Loader
section

/-! Load a clock generated by the physical gate list. All initial states of
both complete registers use the very same gates. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit NandCompiler PulseCompact PulseRoute RoutingRecord RoutingCircuit
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail
open scoped Classical
variable {K p w b κ τ : ℕ} {Y : Type} [Encoding Y]

def reorder (F : Pair p w K → Y) : Prop :=
  Reach (fun i => ket (code (F i))) (fun i => ket (code i)) (width Y)

theorem ordered (K p w : ℕ) : reorder (fun i : Pair p w K => i) :=
  (Reach.refl (fun i : Pair p w K => ket (code i))).mono (Nat.zero_le _)

theorem reversed (K p w : ℕ) : reorder (fun i : Pair p w K => i.swap) := by
  have h := Playback.rotate_bits (fun i : Pair p w K => code i.2) (fun i => code i.1)
  unfold reorder
  rw [show (fun i : Pair p w K => ket (code i)) = (fun i => ket (code (i.1,i.2))) from rfl]
  simp only [Prod.swap,GridFlagAux.code_pair]
  exact h

def loadCost (Y : Type) [Encoding Y] (K p w b κ τ : ℕ) :=
  192*(2+0)+3*(width (Tape p w κ × Y)+width (Before K p w κ τ)) +
    arrangeCost K p w b κ τ

theorem load_ket (F : Pair p w K → Y) (h : reorder F)
    (b : ℕ) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (Q : Circuit (τ+2)) (hQ : Q.length ≤ 2*(τ+2))
    (hr : run Q (ket (zeros (τ+2))) = ket (code v)) :
    Reach (fun i : Cells p w κ × Pair p w K => ket (code (tapeOf i.1,F i.2)))
      (fun i => ket (code (arrange b (controls dual y v i.1,i.2))))
      (loadCost Y K p w b κ τ) := by
  let x := fun i : Cells p w κ × Pair p w K => code (tapeOf i.1)
  let g := fun i : Cells p w κ × Pair p w K => (controls dual y v i.1,i.2)
  have h₁ := Playback.prepend_region ((show Reach _ _ _ from h).reindex
    (Prod.snd : Cells p w κ × Pair p w K → _)) x
  have h₂ := Playback.feed hr hQ x (fun i => code i.2) dual y
  have h₃ := (h₁.trans h₂).mono (Playback.fee (width (Tape p w κ)) (width Y) (width (Pair p w K)) τ)
  have h₄ : Reach (fun i : Cells p w κ × Pair p w K => ket (code (tapeOf i.1,F i.2)))
      (fun i => ket (code (g i))) (192*(2+0)+3*(width (Tape p w κ × Y)+width (Before K p w κ τ))) := by
    simp only [g,controls,GridFlagAux.code_pair]
    exact h₃
  exact h₄.trans ((arrange_circuit K p w b κ τ).reindex g)

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Carrier
section

/-! One input type for all positions and lengths. Both orientations
encode their data in exactly the same order before the loader. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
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
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

structure Bundle (p w K : ℕ) where
  k : ℕ
  l : ℕ
  c : Frame p w K k
  d : Frame p w K l
  state : W k l (2^p) (2^w)

def paired (c : Frame p w K k) (d : Frame p w K l) (i : Words k l p w) : Pair p w K :=
  (c.fill i.1,d.fill i.2)

def source (κ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (x : Bundle p w K) :=
  bare (paired x.c x.d) (wavesLeft (k:=x.k) (l:=x.l) (w:=w) κ hg dual y x.state)

theorem source_right (κ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (x : Bundle p w K) :
    source κ hg dual y x =
    bare (Prod.swap ∘ paired x.d x.c)
      (wavesRight (k:=x.k) (l:=x.l) (w:=w) κ hg dual y x.state) := by
  unfold source bare
  apply Finset.sum_congr rfl
  intro z _
  rw [← Equiv.sum_comp (Equiv.prodComm (Source p w x.k) (Source p w x.l))
    (fun i => (wavesRight (k:=x.k) (l:=x.l) (w:=w) κ hg dual y x.state z i) •
    NandCompiler.ket (code (tapeOf z,(Prod.swap ∘ paired x.d x.c) i)))]
  rfl

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Pair
section

/-! Every computational basis state of the full physical register can be
decoded. For each sector, the embedding is an isometry. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model NandCompiler BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open Control (place flat split_pack place_run pack)
open GridFlagAux (turn)
open scoped Classical Matrix
variable {p w k K d n : ℕ}

open HaarTail HaarLoops
variable {l : ℕ}

theorem pair_full (p w K : ℕ) : Function.Surjective (code (A:=Pair p w K)) := by
  suffices hb : Function.Bijective (code (A:=Pair p w K)) from hb.surjective
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun _ _ h => Encoding.inj h,?_⟩
  simp only [Pair,Initial,Source,Input,Bits,Tableaux.Word,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,width_product,width_function,show width Bool = 1 from rfl,
    show width (Fin (2*(2^p*2^w))) = p+w+1 by rw [← pow_add,← pow_succ',SortedJoin.width_word]]
  ring

theorem paired_inj (c : Frame p w K k) (f : Frame p w K l) :
    Function.Injective (paired c f) := by
  intro x y h
  exact Prod.ext (c.inj (congrArg Prod.fst h)) (f.inj (congrArg Prod.snd h))

def registerPair (c : Frame p w K k) (f : Frame p w K l) (v : States k l (2^p) (2^w)) :
    Space (width (Pair p w K)) := ∑ i, v.val i • ket (code (paired c f i))

theorem register_at (c : Frame p w K k) (f : Frame p w K l) (v : States k l (2^p) (2^w))
    (i : Words k l p w) :
    registerPair c f v (code (paired c f i)) = v.val i := by
  unfold registerPair
  rw [BinaryQFT.sum_at,Finset.sum_eq_single i]
  · simp [ket]
  · intro j _ hj
    have he : code (paired c f i) ≠ code (paired c f j) :=
      fun he => hj ((paired_inj c f (Encoding.inj he)).symm)
    simp [ket,he]
  · simp

theorem register_off (c : Frame p w K k) (f : Frame p w K l) (v : States k l (2^p) (2^w))
    (y : Pair p w K) (hy : y ∉ Set.range (paired c f)) :
    registerPair c f v (code y) = 0 := by
  unfold registerPair
  rw [BinaryQFT.sum_at]
  apply Finset.sum_eq_zero
  intro i _
  have he : code y ≠ code (paired c f i) := fun he => hy ⟨i,(Encoding.inj he).symm⟩
  simp [ket,he]

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Change
section

/-! Both mask-controlled tensor powers realize precisely the letter matrices
on the two active words. This includes the zero-length summands. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model NandCompiler BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open Control (place flat split_pack place_run pack)
open GridFlagAux (turn)
open scoped Classical Matrix
variable {p w k K d n : ℕ}

open HighestWeight HaarTail HaarLoops
variable {l : ℕ}
variable {A B : Circuit (width (CharAt p w))}
variable {C D : Circuit (width (Initial p w K))}
variable {U V : Haar.Mat (2*(2^p*2^w))}

def both (C D : Circuit n) : Circuit (n+n) :=
  place (flat n n) C ++ place (turn (flat n n)) D

theorem both_entry (C D : Circuit (width (Initial p w K))) (x y : Pair p w K) :
    run (both C D) (ket (code x)) (code y) =
      run C (ket (code x.1)) (code y.1) * run D (ket (code x.2)) (code y.2) := by
  obtain ⟨x,t⟩ := x
  obtain ⟨y,s⟩ := y
  rw [GridFlagAux.code_pack x t,GridFlagAux.code_pack y s]
  exact pair_coeff C D (code x) (code y) (code t) (code s)

theorem change_pair (c : Frame p w K k) (f : Frame p w K l)
    (ha : Letter (p:=p) (w:=w) A U) (hb : Letter (p:=p) (w:=w) B V)
    (hc : gated K (2*(2^p*2^w)) A C) (hd : gated K (2*(2^p*2^w)) B D)
    (v : States k l (2^p) (2^w)) :
    run (both C D) (registerPair c f v) = registerPair c f (HaarPair.paired U V v) := by
  apply PiLp.ext
  intro z
  obtain ⟨y,rfl⟩ := pair_full p w K z
  by_cases hy : y ∈ Set.range (paired c f)
  · obtain ⟨i,rfl⟩ := hy
    rw [register_at,registerPair,map_sum,BinaryQFT.sum_at]
    change _ = HaarPair.changeLeft U (HaarPair.changeRight V v.val) i
    rw [paired_amplitude]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,PiLp.smul_apply,smul_eq_mul,both_entry]
    simp only [paired,on_frame c ha hc,on_frame f hb hd]
    exact mul_comm _ _
  rw [register_off c f _ _ hy,registerPair,map_sum,BinaryQFT.sum_at]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul,PiLp.smul_apply,smul_eq_mul,both_entry]
  refine mul_eq_zero_of_right _ ?_
  by_contra h
  obtain ⟨x,hx⟩ := in_frame c ha hc j.1 y.1 (left_ne_zero_of_mul h)
  obtain ⟨u,hu⟩ := in_frame f hb hd j.2 y.2 (right_ne_zero_of_mul h)
  exact hy ⟨(x,u),Prod.ext hx hu⟩

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Walsh
section

/-! Reuse the same controlled letter gates before every choice of the
occupied sites, including an entirely inactive input. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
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
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open PulseGrid

def walshCost (K p : ℕ) (y : PulseChoice) := 22 * K * (if y.2.1 then p else 1)

theorem walsh (K p w : ℕ) (dual : Bool) (y : PulseChoice) :
    ∃ G : Circuit (width (Pair p w K)), G.length ≤ walshCost K p y ∧
      ∀ {k l : ℕ} (c : Frame p w K k) (f : Frame p w K l) (v : States k l (2^p) (2^w)),
        run G (registerPair c f v) =
          registerPair c f (routeBasis k l (chosen (2^w) ⟨p,rfl⟩ dual y) v) := by
  let A := letterCircuit (g:=2^p) (r:=2^w) (b:=p) (t:=w) rfl rfl y.2.1
  let X := if y.1 then [] else A
  let Y := if y.1 then A else []
  let op := chosen (g:=2^p) (2^w) ⟨p,rfl⟩ dual y
  let U := if y.1 then 1 else op.change.val
  let V := if y.1 then HaarPair.secondUnitary op.change dual else 1
  have hA : Letter (p:=p) (w:=w) X U := by
    intro i j
    unfold X U
    split
    · exact idle_entry i j
    exact letter_chosen (b:=p) (t:=w) rfl rfl dual y i j
  have hB : Letter (p:=p) (w:=w) Y V := by
    intro i j
    unfold Y V
    split
    · unfold A
      rw [letter_chosen (b:=p) (t:=w) rfl rfl dual y]
      unfold HaarPair.secondUnitary op
      split
      · rw [Haar.bar_eq,chosen_real]
      · rfl
    exact idle_entry i j
  obtain ⟨C,hC,hc⟩ := gate K (2*(2^p*2^w)) X
  obtain ⟨D,hD,hd⟩ := gate K (2*(2^p*2^w)) Y
  refine ⟨both C D,?_,fun c f v => change_pair c f hA hB hc hd v⟩
  rw [both,append_cost,Control.place_length,Control.place_length]
  refine (Nat.add_le_add hC hD).trans ?_
  simp only [X,Y,A,walshCost]
  cases h : y.1 <;> simp only [h,if_true,Bool.false_eq_true,if_false,List.length_nil,
    letter_length] <;> apply le_of_eq <;> ring

end FourierSchur.PulseSlot.Variable

end
end
