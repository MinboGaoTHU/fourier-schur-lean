import FourierSchur.AlphabetCircuits.ScheduleCutoff
import FourierSchur.PulseGeneration.EdgePhysical
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.CircuitPrimitives.FockUnitaryPulseFull
import FourierSchur.SparsePulses.PlaceProgram
import FourierSchur.Gaussian.Sign
import FourierSchur.PulseCircuits.Run
import FourierSchur.AlphabetCircuits.HotControl
import FourierSchur.CircuitPrimitives.SmallUniformPathUpdate
import FourierSchur.AlphabetCircuits.Generators
import FourierSchur.AlphabetCircuits.GridSurround
import FourierSchur.Gaussian.StatePreparation

-- Original Alphabet Schedule TM
section

/-! # A polynomial-time binary machine for random access to the G.1 schedule

Both natural input fields are binary. The machine does not take the
number of rounds, a table of labels or a list of times as input. The
fixed tree expansion is hardwired, as are the universal exponents. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress
open Computability EffectiveLibraryBits EffectiveLibraryTime EffectiveLibraryBinary
open A2TM HaarDynamics
open GridPrinter (fadd fmul)
open TMDiv (nat_mod nat_div)
variable {α : Type} [Data α] {i n J j : α → ℕ} {q : α → Bool}

theorem flip_fast (hq : Fast q) : Fast (fun x => !(q x)) := by
  have he : (fun x => !(q x)) = fun x => if q x then false else true := by
    funext x
    cases q x <;> rfl
  rw [he]
  exact hq.branch (fast_const false) (fast_const true)

theorem fast_mark (t : List (Mark PulseChoice)) : Fast (readMark t) := by
  induction t with
  | nil =>
    have he : readMark [] = fun _ => (HaarTail.firstChoice,false,false) := by
      funext i
      simp [readMark]
    rw [he]
    exact fast_const _
  | cons a t ih =>
    have he : readMark (a::t) = fun i => if i = 0 then a else readMark t (i-1) := by
      funext i
      cases i <;> simp [readMark]
    rw [he]
    have h := fast_id (α:=ℕ)
    exact A2TM.choose (nat_eq.comp (h.pair (fast_const 0))) (fast_const a)
      (ih.comp (RawShuffle.difference h (fast_const 1)))

theorem fast_iterations : Fast iterations := by
  have hi := fast_id (α:=ℕ)
  have h := fmul (WalkPrinter.power_fast hi (Small.const 2))
    (WalkPrinter.power_fast hi (Small.const (GridSymbol.gridExponent 1)))
  exact fmul (fast_const 2) (WalkPrinter.power_fast h (Small.const 5))

theorem fast_size : Fast size :=
  fmul (fast_id (α:=ℕ)) (fast_const marks.length)

theorem fast_block : Fast block := fadd fast_size fast_size

theorem fast_total : Fast total :=
  fmul (RawShuffle.difference (fmul (fast_const 2) (fast_id (α:=ℕ))) (fast_const 1))
    (fast_block.comp fast_iterations)

theorem fast_first : Fast startsAtOne := by
  have hs := fadd (fast_id (α:=ℕ)) (fast_const 1)
  exact flip_fast (nat_eq.comp ((nat_mod.comp (hs.pair (fast_const 2))).pair (fast_const 0)))

theorem fast_reverse (hn : Fast n) (hi : Fast i) :
    Fast (fun x => reverseIndex (n x) (i x)) :=
  A2TM.choose (nat_lt.comp (hi.pair hn)) hi
    (RawShuffle.difference (RawShuffle.difference hn (fast_const 1)) (RawShuffle.difference hi hn))

theorem fast_endpoint (hq : Fast q) (hn : Fast n) (hi : Fast i) :
    Fast (fun x => endpoint (q x) (n x) (i x)) :=
  A2TM.choose (nat_lt.comp (hi.pair hn)) hq (flip_fast hq)

theorem fdiv (hi : Fast i) (hn : Fast n) : Fast (fun x => i x / n x) :=
  nat_div.comp (hi.pair hn)

theorem fmod (hi : Fast i) (hn : Fast n) : Fast (fun x => i x % n x) :=
  nat_mod.comp (hi.pair hn)

theorem fast_item (hJ : Fast J) (hj : Fast j) (hi : Fast i) :
    Fast (fun x => item (J x) (j x) (i x)) := by
  have hn := fast_size.comp hJ
  have hr := fast_reverse hn hi
  have he := fast_endpoint (fast_first.comp hj) hn hi
  have ht := nat_le.comp (hn.pair hi)
  have hm := fdiv hr (fast_const marks.length)
  have hu := fmod hr (fast_const marks.length)
  exact hj.pair (hm.pair (he.pair (ht.pair ((fast_mark marks).comp hu))))

theorem fast_decode : Fast (fun x : ℕ × ℕ => decode x.1 x.2) := by
  have hi := fast_id (α:=ℕ × ℕ)
  have hJ := fast_iterations.comp hi.fst
  have hz := RawShuffle.difference (RawShuffle.difference (fast_total.comp hi.fst) (fast_const 1)) hi.snd
  have h := fast_block.comp hJ
  exact fast_item hJ (fdiv hz h) (fmod hz h)

def choice (L i : ℕ) := (decode L i).2.2.2.2.1

theorem fast_choice : Fast (fun x : ℕ × ℕ => choice x.1 x.2) :=
  fast_decode.snd.snd.snd.snd.fst

end FourierSchur.OriginalAlphabet.PulseAddress

end
end

-- Original Alphabet Schedule Guard
section

/-! # Selecting a generated subroutine by a computed bit

The generator is output sensitive. On an empty branch the expensive
subroutine sees only a fixed dummy size, and the output has the true
width followed by zero gates. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress
open Model Model.Generation Computability EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex binary_k)
open EffectiveLibraryScan (read poly_read)
open TMPlaceCore (fast_unsigned)
open Polynomial (X eval_X eval_add eval_C)
variable {N : ℕ → ℕ} {D : ∀ x, Circuit (N x)} {test : ℕ → Bool}

def guard (test : ℕ → Bool) (D : ∀ x, Circuit (N x)) (x : ℕ) :=
  if test x then D x else []

theorem guard_uniform (ht : Fast test) (hn : Fast N)
    (hd : Generation.Uniform parameters N D) :
    Generation.Uniform parameters N (guard test D) := by
  let k := fun x => if test x then x else 0
  have hk : Fast k := ht.branch fast_id (fast_const 0)
  let F := fun x => D (k x)
  obtain ⟨y,hy,hv⟩ := (uniform_iff _ F).mp (uniform_reindex hd hk)
  let G := guard test D
  have hw : Writes (charge parameters G) (query parameters) y := by
    apply hy.reindex id (X + Polynomial.C (D 0).length)
    intro t
    rw [eval_add,eval_X,eval_C]
    change (F t.1).length + t.2 + _ ≤ ((G t.1).length + t.2 + _) + _
    unfold F k G guard
    cases test t.1 <;> simp <;> omega
  have hi := binary_k G
  have hq := ht.apply (u:=fun t : ℕ × ℕ => t.1) hi
  have hs := hw.then_apply (show Poly TMParse.rest from TMParse.rest_fast)
  have hu := (hq.append hs).then_apply (poly_read (keep true))
  have hh := (fast_unsigned.comp hn).apply (u:=fun t : ℕ × ℕ => t.1) hi
  apply (uniform_iff _ _).mpr
  refine ⟨_,hh.append hu,?_⟩
  intro t
  change describes G t (unsigned (N t.1) ++
    read (keep true) (Γ'.bit (test t.1) :: TMParse.rest (y t)))
  rw [keep_if]
  obtain ⟨ts,hc,he⟩ := hv t
  rw [he,TMParse.rest_unsigned]
  unfold G guard describes
  by_cases h : test t.1 = true
  · refine ⟨ts,?_,?_⟩
    · have hk : k t.1 = t.1 := if_pos h
      change List.Forall₂ (Describes t.2) (D (k t.1)) ts at hc
      rw [hk] at hc
      simpa only [h,if_true] using hc
    · rw [if_pos h]
  · exact ⟨[],by simp [h],by simp [h]⟩

end FourierSchur.OriginalAlphabet.PulseAddress

end
end

-- Original Alphabet Raw Extension
section

/-! # Padding the canonical binary input on one common physical width -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RawShuffle
open Model PulseRoutePlace VacuumGrid
open HaarPair (Joint)
variable {k l j s b m n u v u' v' a M : ℕ}

theorem room (k l : ℕ) (e : s = 2^b) (h : j ≤ s) (hw : dataSize k l b ≤ M) :
    letters k l j ≤ M :=
  ((Nat.le_add_right _ _).trans_eq (plus (m:=k+l) (extra_eq e h))).trans hw

theorem packed_data (e : s = 2^b) (h : j ≤ s) (a : ℕ) (x : Joint k l j) :
    PulseRoutePlace.transport (wires (k+l) a (extra_eq e h))
      (clean _ a (pairEncode k l e (padJoint k l (OriginalAlphabet.inside h) x))) =
    ReachPad (room k l e h (Nat.le_add_right _ a)) (original x) := by
  have hp := congrArg (· + a) (plus (m:=k+l) (extra_eq e h))
  have hw := (Nat.le_add_right _ a).trans_eq hp
  have ht := transport_pad (separate (k+l) (extra_eq e h)) a rfl hp
    (Nat.le_add_right _ a) hw (pairEncode k l e (padJoint k l (OriginalAlphabet.inside h) x))
  rw [separate_encode,← ReachPad_add ((k+l)*extra j b),ReachPad_comp,ReachPad_add] at ht
  exact ht

theorem wires_eq (h : u+v = n) (h' : u'+v' = n) (he : u = u') :
    wires m a h = wires m a h' := by
  subst u'
  have hv : v' = v := by omega
  subst v'
  rfl

theorem norm_relabel {r d : ℕ} (e : Equiv.Perm (Fin M))
    (h : r ≤ M) (h' : d ≤ M) (x y : Space r) (u v : Space d) (C : Circuit M)
    (hx : PulseRoutePlace.transport e (ReachPad h' u) = ReachPad h x)
    (hy : PulseRoutePlace.transport e (ReachPad h' v) = ReachPad h y) :
    ‖PulseCompact.defect (relabel e C) h x y‖ = ‖PulseCompact.defect C h' u v‖ := by
  rw [PulseCompact.defect,PulseCompact.defect,← hx,← hy,run_relabel,← map_sub,
    LinearIsometryEquiv.norm_map]

theorem norm_clean {r d : ℕ} (e : Equiv.Perm (Fin (d+a)))
    (h : r ≤ d+a) (x y : Space r) (u v : Space d) (C : Circuit (d+a))
    (hx : PulseRoutePlace.transport e (clean _ a u) = ReachPad h x)
    (hy : PulseRoutePlace.transport e (clean _ a v) = ReachPad h y) :
    ‖PulseCompact.defect (relabel e C) h x y‖ =
    ‖PulseCompact.defect C (Nat.le_add_right d a) u v‖ := by
  refine norm_relabel _ _ _ _ _ _ _ _ ?_ ?_
  · rw [ReachPad_add]
    exact hx
  · rw [ReachPad_add]
    exact hy

theorem absorb (e : s = 2^b) (h : j ≤ s) (a : ℕ) (x y : Joint k l j)
    (C : Circuit (dataSize k l b + a)) :
    ‖PulseCompact.defect (relabel (wires (k+l) a (extra_eq e h)) C)
      (room k l e h (Nat.le_add_right _ a)) (original x) (original y)‖ =
    ‖PulseCompact.defect C (Nat.le_add_right _ a)
      (pairEncode k l e (padJoint k l (OriginalAlphabet.inside h) x))
      (pairEncode k l e (padJoint k l (OriginalAlphabet.inside h) y))‖ := by
  exact norm_clean (d:=dataSize k l b) _ _ _ _ _ _ _
    (packed_data e h a x) (packed_data e h a y)

end FourierSchur.OriginalAlphabet.RawShuffle

end
end

-- Pulse Sparse Bridge Transfer
section

/-!
# Equality of all coherent errors, including leakage into non-code and work states

The reference kernel is indexed by full occupation words. No dimension
factor, expansion by an l¹ bound, or postselection is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparse (support)
open PulseCompact (defect)
variable {p m k l K κ N r : ℕ} {A : Kernel p k l κ}
variable {e : width (Basis p m k l κ) ≤ N} {C : Circuit N}

def act (A : Kernel p k l κ) (x : Vec p k l κ) : Vec p k l κ :=
  WithLp.toLp 2 fun j => ∑ i, x i * A i j

theorem act_apply (A : Kernel p k l κ) (x : Vec p k l κ) (j : Dense p k l κ) :
    act A x j = ∑ i, x i * A i j := rfl

theorem act_small (ha : Growth K A) {x : Vec p k l κ} (hx : Small r x) :
    Small (r+K) (act A x) := by
  intro j hj
  rw [act_apply] at hj
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hi
  exact (ha i j h₂).trans (Nat.add_le_add_right (hx i h₁) K)

theorem coherent (hc : Represents m K A e C) {x y : Vec p k l κ}
    (hx : Small r x) (hr : r+K ≤ m) (hy : Small m y) :
    coeff e C (encode m x) (encode m y) = ⟪y,act A x⟫_ℂ := by
  rw [coeff,encode,encode,map_sum,map_sum,map_sum,sum_inner,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : y j = 0
  · simp [hj]
  rw [map_smul,inner_smul_left,inner_sum,RCLike.inner_apply']
  apply congrArg ((starRingEnd ℂ) (y j) * ·)
  rw [act_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x i = 0
  · simp [hi]
  rw [map_smul,map_smul,inner_smul_right]
  exact congrArg (x i * ·)
    (hc i j ((Nat.add_le_add_right (hx i hi) K).trans hr) (hy j hj))

def gap (A : Kernel p k l κ) (x y : Vec p k l κ) :=
  Real.sqrt (‖y‖^2 - 2 * (⟪y,act A x⟫_ℂ).re + ‖x‖^2)

theorem error_square (hc : Represents m K A e C) {x y : Vec p k l κ}
    (hx : Small r x) (hr : r+K ≤ m) (hy : Small m y) :
    ‖defect C e (encode m x) (encode m y)‖^2 =
      ‖y‖^2 - 2 * (⟪y,act A x⟫_ℂ).re + ‖x‖^2 := by
  rw [defect_square,coherent hc hx hr hy,encode_norm hy,
    encode_norm (hx.mono ((Nat.le_add_right r K).trans hr))]

theorem transfer_error (hc : Represents m K A e C) {x y : Vec p k l κ}
    (hx : Small r x) (hr : r+K ≤ m) (hy : Small m y) :
    ‖defect C e (encode m x) (encode m y)‖ = gap A x y := by
  rw [gap,← error_square hc hx hr hy,Real.sqrt_sq (norm_nonneg _)]

theorem leakage (hc : Represents m K A e C) (ha : Growth K A) {x : Vec p k l κ}
    (hx : Small r x) (hr : r+K ≤ m) :
    ‖defect C e (encode m x) (encode m (act A x))‖^2 =
      ‖x‖^2 - ‖act A x‖^2 := by
  rw [error_square hc hx hr ((act_small ha hx).mono hr),
    ← RCLike.re_to_complex,inner_self_eq_norm_sq (𝕜:=ℂ)]
  ring

theorem contraction (hc : Represents m K A e C) (ha : Growth K A) {x : Vec p k l κ}
    (hx : Small r x) (hr : r+K ≤ m) : ‖act A x‖ ≤ ‖x‖ := by
  have hv := sq_nonneg ‖defect C e (encode m x) (encode m (act A x))‖
  rw [leakage hc ha hx hr] at hv
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonneg.mp hv)

theorem transfer_split (hc : Represents m K A e C) {x y : Vec p k l κ}
    (hx : Small r x) (hr : r+K ≤ m) (hy : Small m y) :
    ‖defect C e (encode m x) (encode m y)‖^2 =
      ‖act A x-y‖^2 + (‖x‖^2 - ‖act A x‖^2) := by
  rw [error_square hc hx hr hy,norm_sub_rev (act A x),norm_sub_sq (𝕜:=ℂ),RCLike.re_to_complex]
  ring

theorem project_inner (y : Vec p k l κ) {z : Vec p k l κ} (hz : Small m z) :
    ⟪project m y,z⟫_ℂ = ⟪y,z⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : z i = 0
  · simp [hi]
  rw [project_apply,if_pos (hz i hi)]

theorem transfer_full (hc : Represents m K A e C) (ha : Growth K A) {x : Vec p k l κ}
    (hx : Small r x) (hr : r+K ≤ m) (y : Vec p k l κ) :
    ‖defect C e (encode m x) (storeVec m y)‖^2 + ‖y-project m y‖^2 =
      ‖y‖^2 - 2 * (⟪y,act A x⟫_ℂ).re + ‖x‖^2 := by
  have hf := capacity_loss m y
  rw [storeVec,encode_norm_sq (project_small _ _)] at hf
  rw [storeVec,error_square hc hx hr (project_small _ _),project_inner y ((act_small ha hx).mono hr)]
  linarith

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Signed Table
section

/-! # Branch semantics and cost for the signed fixed-point query -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Twos
open Model Control
open Printer (Operates assemble)
open PulseSlot.Signed (addresses weights decode)
variable {ι : Type} {p N : ι → ℕ}

theorem run_piece {C : ∀ x : Item p, Circuit (N x.1+1)}
    {U : ∀ x : Item p, UnitaryOn (N x.1)} (h : Operates C U) (x : Item p) (ψ t) :
    split (front (2*p x.1+4) (N x.1)) (run (piece C x) ψ) t =
    if t (addresses (p x.1) x.2) then U x (split (front (2*p x.1+4) (N x.1)) ψ t)
    else split (front (2*p x.1+4) (N x.1)) ψ t := by
  rw [piece,layout,promote_control _ _ _ _ _ (h x),bitLayout_index]

theorem action {C : ∀ x : Item p, Circuit (N x.1+1)}
    (V : ∀ x : Item p, Circuit (N x.1)) (h : Operates C (fun x => run (V x)))
    (x : ι) (ψ t) :
    split (front (2*p x+4) (N x)) (run (table C x) ψ) t =
      run (selected (fun i => V ⟨x,i⟩) (t ∘ addresses (p x)) (List.finRange (p x+1+2)))
        (split (front (2*p x+4) (N x)) ψ t) := by
  unfold table assemble count
  generalize List.finRange (p x+1+2) = l
  induction l generalizing ψ with
  | nil => rfl
  | cons i l ih =>
    have hi := run_piece h ⟨x,i⟩ ψ t
    simp only at hi
    rw [List.flatMap_cons,run_append,ih,hi,selected_cons,run_append]
    simp only [Function.comp_apply]
    cases t (addresses (p x) i) <;> rfl

theorem reverse {C : ∀ x : Item p, Circuit (N x.1+1)}
    (V : ∀ x : Item p, Circuit (N x.1)) (h : Operates C (fun x => run (V x)))
    (x : ι) (ψ t) :
    split (front (2*p x+4) (N x)) (run (dagger (table C x)) ψ) t =
      run (dagger (selected (fun i => V ⟨x,i⟩) (t ∘ addresses (p x)) (List.finRange (p x+1+2))))
        (split (front (2*p x+4) (N x)) ψ t) := by
  rw [run_dagger,run_dagger]
  apply (LinearIsometryEquiv.eq_symm_apply _).mpr
  rw [← action V h x,LinearIsometryEquiv.apply_symm_apply]

theorem rotation {C : ∀ x : Item p, Circuit (N x.1+1)}
    (R : ∀ x, ℝ → UnitaryOn (N x)) (h₀ : ∀ x v, R x 0 v = v)
    (hadd : ∀ x a b v, R x (a+b) v = R x a (R x b v))
    (h : Operates C (fun x => R x.1 (weights (p x.1) x.2))) (x : ι) (ψ t) :
    split (front (2*p x+4) (N x)) (run (table C x) ψ) t =
      R x (decode (p x) t) (split (front (2*p x+4) (N x)) ψ t) := by
  have hv : decode (p x) t =
      angle (weights (p x)) (t ∘ addresses (p x)) (List.finRange (p x+1+2)) :=
    Fin.sum_univ_def _
  rw [hv,table,assemble]
  unfold count
  generalize List.finRange (p x+1+2) = l
  induction l generalizing ψ with
  | nil =>
    have he : angle (weights (p x)) (t ∘ addresses (p x)) [] = 0 := rfl
    rw [he,h₀]
    rfl
  | cons i l ih =>
    have he : angle (weights (p x)) (t ∘ addresses (p x)) (i::l) =
        angle (weights (p x)) (t ∘ addresses (p x)) l +
        (if t (addresses (p x) i) then weights (p x) i else 0) := by
      simp only [angle,List.map_cons,List.sum_cons,add_comm,Function.comp_apply]
    have hi := run_piece h ⟨x,i⟩ ψ t
    simp only at hi
    rw [List.flatMap_cons,run_append,ih,hi,he,hadd]
    cases t (addresses (p x) i) <;> simp only [Bool.false_eq_true,if_false,if_true,h₀]

theorem length (C : ∀ x : Item p, Circuit (N x.1+1)) (x : ι) :
    (table C x).length = ∑ i : Fin (p x+1+2), (C ⟨x,i⟩).length := by
  rw [table,assemble,List.length_flatMap,Fin.sum_univ_def]
  simp only [piece,place_length]

end FourierSchur.OriginalAlphabet.Retained.Twos

end
end

-- Original Alphabet Signed Phase TM
section

/-! # A signed query phase from the binary precision alone -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Twos.Phase
open Computability Model Model.Generation Control EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryBinary (nat_add nat_le)
open Printer (binary unit full request)
open GridPrinter (fadd)
open Hot.Actual (pair_nat)
open TMPlaceCore (fast_unsigned cat)
open PulseSlot.Signed (weights)

abbrev Row := Item (id : ℕ → ℕ)

def slot (z : Row) : Retained.Phase.Item :=
  ⟨z.1,⟨min z.2.val (z.1+1),by exact Nat.lt_succ_of_le (min_le_right _ _)⟩⟩

theorem signed_weight (z : Row) :
    weight (slot z).1 (slot z).2 = weights z.1 z.2 := by
  rcases z with ⟨p,i⟩
  cases i using Fin.addCases (m:=p+1) (n:=2) with
  | left i =>
    have hs : slot ⟨p,i.castAdd 2⟩ = ⟨p,i.castAdd 1⟩ := by
      simp [slot]
      rfl
    rw [hs]
    simp [weights,weight]
  | right i =>
    have hs : slot ⟨p,i.natAdd (p+1)⟩ = ⟨p,Fin.natAdd (p+1) (0 : Fin 1)⟩ := by
      simp [slot]
      rfl
    rw [hs]
    simp [weights,weight]

def step (z : Row) := Retained.Phase.step (slot z)
def toUnit (w : ℕ) :=
  let p := w.unpair.1.unpair.1
  Nat.pair (Nat.pair p p) (min w.unpair.2 (p+1))

theorem fast_unit : Fast toUnit := by
  have hp := (TMPair.unpair.comp TMPair.unpair.fst).fst
  have hi := TMPair.unpair.snd
  have hs := fadd hp (fast_const 1)
  unfold toUnit
  simp only [min_def]
  exact pair_nat (pair_nat hp hp) (A2TM.choose (nat_le.comp (hi.pair hs)) hi hs)

def call (s : Tape) := unsigned (toUnit (TMParse.number s)) ++ TMParse.rest s

theorem poly_call : Poly call :=
  cat (fast_unsigned.comp (fast_unit.comp TMParse.number_fast)) TMParse.rest_fast

theorem step_uniform :
    Generation.Uniform (binary (unit Retained.Phase.tag (count id))) (fun _ => 2) step := by
  refine uniform_pullback Retained.Phase.unit_uniform slot _ call poly_call ?_
  intro z q
  unfold Retained.Phase.unitParam
  rw [call,request,request,TMParse.number_unsigned,TMParse.rest_unsigned]
  simp [toUnit,unit,full,slot,Retained.Phase.tag]

def program (p : ℕ) : Circuit (2*p+4+1) :=
  table (p:=id) (N:=fun _ => 1) step p

def rekey (s : Tape) :=
  unsigned (Nat.pair (TMParse.number s) (TMParse.number s+1)) ++ TMParse.rest s

theorem poly_rekey : Poly rekey :=
  cat (fast_unsigned.comp (pair_nat TMParse.number_fast
    (fadd TMParse.number_fast (fast_const 1)))) TMParse.rest_fast

theorem uniform :
    Generation.Uniform SmallEraseTM.parameters (fun p => 2*p+4+1) program := by
  have h := Twos.uniform (tag:=Retained.Phase.tag) (N:=fun _ : ℕ => 1) (p:=id)
    (C:=step) step_uniform (fun _ => by simp [step,Retained.Phase.step])
  refine uniform_pullback h id SmallEraseTM.parameters rekey poly_rekey ?_
  intro p q
  have ht : query SmallEraseTM.parameters (p,q) = unsigned p ++ unsigned q := by
    simp only [query,SmallEraseTM.parameters,EffectiveLibraryOutput.request,unsigned,List.append_assoc]
  rw [rekey,ht,request,TMParse.number_unsigned,TMParse.rest_unsigned]
  rfl

theorem inverse_uniform :
    Generation.Uniform SmallEraseTM.parameters (fun p => 2*p+4+1) (fun p => dagger (program p)) :=
  TMAdjoint.uniform_dagger uniform

end FourierSchur.OriginalAlphabet.Retained.Twos.Phase

end
end

-- Original Alphabet Schedule Precision
section

/-! # The exact common precision and repetition count, on binary inputs

Choose a fixed stronger accuracy exponent once so that the real ceiling
in the physical budget reduces to multiplication by a fixed integer.
This avoids evaluating a real ceiling at variable multiples of log 2. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress
open PaddedPhysical HaarFinalParam PulseGrid
open Computability EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open Hot.Actual (fast_cut)
open EffectiveLibraryBinary (nat_le)

def intercept (a : ℝ) :=
  quality 0 a countPower + 1 + 2 + 4*(a + (degree countPower:ℝ) + 2) + 2

def slope (A a : ℝ) := ⌈(A+2+intercept a)/Real.log 2⌉₊ + 1

def accuracy (A a : ℝ) := slope A a * Real.log 2 - intercept a - 2

theorem accuracy_large (A a : ℝ) : A ≤ accuracy A a := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc := (div_le_iff₀ hp).mp (Nat.le_ceil ((A+2+intercept a)/Real.log 2))
  unfold accuracy slope
  push_cast
  linarith

theorem clock_eq (A a : ℝ) (L : ℕ) :
    clockDepth a (quality ((accuracy A a+1)+1) a countPower) L countPower = slope A a * L := by
  unfold clockDepth DigitalPulse.Arithmetic.digits DigitalPulse.precision
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : (quality ((accuracy A a+1)+1) a countPower + 1 + 2 +
      4*(a + (degree countPower:ℝ) + 2) + 2) * L / Real.log 2 = ((slope A a*L:ℕ):ℝ) := by
    unfold accuracy intercept quality
    push_cast
    field_simp
    ring
  rw [he,Nat.ceil_natCast]

theorem digits_eq (A a : ℝ) (L : ℕ) :
    wordBits a ((accuracy A a+1)+1) L = 2*(slope A a*L) := by
  rw [wordBits,clock_eq]

theorem digits_pos (A a : ℝ) {L : ℕ} (hL : 0 < L) :
    0 < wordBits a ((accuracy A a+1)+1) L := by
  rw [digits_eq]
  exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.succ_pos _) hL)

theorem fast_digits (A a : ℝ) : Fast (wordBits a ((accuracy A a+1)+1)) := by
  have h : wordBits a ((accuracy A a+1)+1) = fun L => 2*(slope A a * L) :=
    funext (digits_eq A a)
  rw [h]
  exact fmul (fast_const 2) (fmul (fast_const _) fast_id)

theorem fast_rounds (A a : ℝ) :
    Fast (fun L => repetitions L (accuracy A a+1) a) :=
  WalkPrinter.power_fast fast_id
    (Small.const (countPower+4+smallPower ((accuracy A a+1)+1) (a+1)*4))

theorem small_clog : Small (Nat.clog 2) := by
  have hs := SmallEraseTM.bits_small.comp
    (RawShuffle.difference (fast_id (α:=ℕ)) (fast_const 1))
  have he : (fun x : ℕ => SmallCycleControl.bits (x-1)) = Nat.clog 2 := by
    funext x
    change Nat.clog 2 (x-1+1) = _
    cases x <;> simp
  rwa [he] at hs

variable {α : Type} [Data α] {L K d b : α → ℕ}
theorem small_width (hL : Fast L) (hd : Fast d) :
    Small (fun x => bits (L x) countPower (d x)) := by
  have hc := fmul (fast_const 4) (fast_cut countPower hL)
  have hh := A2TM.choose (nat_le.comp (hd.pair hc)) hc hd
  unfold bits
  simp only [max_def]
  exact small_clog.comp hh

theorem small_group (hK : Fast K) (hb : Small b) :
    Small (fun x => Moments.groupBits (K x) (b x)) := by
  have hc := (small_clog.comp hK).sub hb
  have he : (fun x => Moments.groupBits (K x) (b x)) = fun x =>
      b x - (b x - (Nat.clog 2 (K x) - b x)) := by
    funext x
    unfold Moments.groupBits
    omega
  rw [he]
  exact hb.sub (hb.sub hc)

theorem fast_groups (hK : Fast K) (hb : Small b) :
    Fast (fun x => Moments.groupCount (K x) (b x)) :=
  WalkPrinter.power_fast (fast_const 2) (hb.sub (small_group hK hb))

theorem fast_rank (hK : Fast K) (hb : Small b) :
    Fast (fun x => Moments.groupSize (K x) (b x)) :=
  WalkPrinter.power_fast (fast_const 2) (small_group hK hb)

end FourierSchur.OriginalAlphabet.PulseAddress

end
end

-- Original Alphabet Schedule Trace
section

/-! # Agreement with the physical label and time functions used by 7.4 -/
set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress
open PaddedPhysical HaarDynamics PulseGrid HaarTail GridSymbol
open FourierSchur.Pulse
variable {L i : ℕ}

theorem output (dual : Bool) (y : ℝ) (hi : i < total L) :
    backwards firstChoice (reverseWord (schedule L dual y)) i =
      neg (evaluate L (invert dual y) (decode L i)) := by
  have h : i < (schedule L dual y).length := by rw [count]; exact hi
  have he := physical_at firstChoice (schedule L dual y) h
  rw [schedule_at dual y hi] at he
  exact Option.some.inj he

theorem eval_label (L : ℕ) (v : Bool) (x : Code) :
    (evaluate L v x).1 = x.2.2.2.2.1 := by
  simp only [evaluate,reflect]
  split <;> rfl

theorem trace_choice (dual : Bool) (y : ℝ) (hi : i < total L) :
    traceLabels L dual y i = choice L i := by
  unfold traceLabels
  rw [output dual y hi,neg]
  unfold choice
  simp only [eval_label]

def duration (L : ℕ) (v : Bool) (u : ℝ) (i : ℕ) :=
  (evaluate L v (decode L i)).2 * u

theorem trace_duration (dual : Bool) (y u : ℝ) (hi : i < total L) :
    traceTimes L dual y u i = duration L (invert dual y) u i := by
  rw [traceTimes,times,output dual y hi,neg,neg_mul,neg_neg]
  rfl

theorem pulse_pair (dual : Bool) (y u : ℝ) (hi : i < (schedule L dual y).length) :
    (traceLabels L dual y i,traceTimes L dual y u i) =
    (choice L i,duration L (invert dual y) u i) := by
  rw [count] at hi
  rw [trace_choice dual y hi,trace_duration dual y u hi]

theorem same_labels (a b : Bool) (x y : ℝ) (hi : i < total L) :
    traceLabels L a x i = traceLabels L b y i := by
  rw [trace_choice a x hi,trace_choice b y hi]

end FourierSchur.OriginalAlphabet.PulseAddress

end
end

-- Original Alphabet Schedule Field
section

/-! # Printing the four fixed fields of a routed digital-pulse request

The clock and all sample cells need not be classical or blank. The same
four gates work for every clock word and every pair of sample blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Field
open Model BitCircuit Toffoli SmallUniform
open NandCompiler (ket join left right join_left join_right bits_ext separate left_inj right_inj)
open HaarDynamics PulseSlot
variable {n m τ : ℕ}

theorem flip_l (i : Fin n) (x : Bits n) (y : Bits m) :
    flipAt (left n m i) (join x y) = join (flipAt i x) y := by
  apply bits_ext
  · intro j
    by_cases h : j = i
    · subst j
      rw [flip_same,join_left,join_left,flip_same]
    rw [flip_other ((left_inj n m).ne h),join_left,join_left,flip_other h]
  intro j
  rw [flip_other (separate n m i j).symm,join_right,join_right]

theorem flip_r (i : Fin m) (x : Bits n) (y : Bits m) :
    flipAt (right n m i) (join x y) = join x (flipAt i y) := by
  apply bits_ext
  · intro j
    rw [flip_other (separate n m j i),join_left,join_left]
  intro j
  by_cases h : j = i
  · subst j
    rw [flip_same,join_right,join_right,flip_same]
  rw [flip_other ((right_inj n m).ne h),join_right,join_right,flip_other h]

theorem flip_bool (b : Bool) : flipAt 0 (code b) = code (!b) := by
  funext i
  have hi : i = 0 := by exact Subsingleton.elim (α:=Fin 1) i 0
  subst i
  rw [flip_same]
  rfl

def write (i : Fin n) (b : Bool) : Circuit n := if b then [bitNot i] else []

theorem write_run (i : Fin n) (b : Bool) (x y : Bits n) (h : flipAt i x = y) :
    run (write i b) (ket x) = ket (if b then y else x) := by
  cases b
  · rfl
  rw [write,if_pos rfl,if_pos rfl,not_run,h]

theorem write_cost (i : Fin n) (b : Bool) : (write i b).length ≤ 1 := by
  cases b <;> simp [write]

abbrev N (τ m : ℕ) := width (Header τ) + m

def a₀ (τ m : ℕ) : Fin (N τ m) := left _ m (left 1 _ 0)
def a₁ (τ m : ℕ) : Fin (N τ m) := left _ m (right 1 _ (left 1 _ 0))
def a₂ (τ m : ℕ) : Fin (N τ m) := left _ m (right 1 _ (right 1 _ (left 1 _ 0)))
def a₃ (τ m : ℕ) : Fin (N τ m) := left _ m (right 1 _ (right 1 _ (right 1 _ (left 1 _ 0))))

def cell (a b c d : Bool) (v : BitVec (τ+2)) (x : Bits m) : Bits (N τ m) :=
  join (join (code a) (join (code b) (join (code c) (join (code d) (code v))))) x

theorem cell_eq (a b c d : Bool) (v : BitVec (τ+2)) (x : Bits m) :
    cell a b c d v x = join (code (a,b,c,d,v)) x := by
  simp only [GridFlagAux.code_pair]
  rfl

def stage (τ m : ℕ) (dual : Bool) (q : PulseChoice) : Circuit (N τ m) :=
  write (a₀ τ m) q.1 ++ write (a₁ τ m) dual ++ write (a₂ τ m) q.2.1 ++ write (a₃ τ m) q.2.2.2

theorem cost (τ m : ℕ) (dual : Bool) (q : PulseChoice) : (stage τ m dual q).length ≤ 4 := by
  simp only [stage,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (write_cost _ _) (write_cost _ _))
    (write_cost _ _)) (write_cost _ _)

theorem fill (dual : Bool) (q : PulseChoice) (v : BitVec (τ+2)) (x : Bits m) :
    run (stage τ m dual q) (ket (cell false false false false v x)) =
      ket (cell q.1 dual q.2.1 q.2.2.2 v x) := by
  have h₀ : run (write (a₀ τ m) q.1) (ket (cell false false false false v x)) =
      ket (cell q.1 false false false v x) := by
    rw [write_run _ _ _ (cell true false false false v x)
      (by simp only [cell,a₀,flip_l,flip_bool,Bool.not_false])]
    cases q.1 <;> rfl
  have h₁ : run (write (a₁ τ m) dual) (ket (cell q.1 false false false v x)) =
      ket (cell q.1 dual false false v x) := by
    rw [write_run _ _ _ (cell q.1 true false false v x)
      (by simp only [cell,a₁,flip_l,flip_r,flip_bool,Bool.not_false])]
    cases dual <;> rfl
  have h₂ : run (write (a₂ τ m) q.2.1) (ket (cell q.1 dual false false v x)) =
      ket (cell q.1 dual q.2.1 false v x) := by
    rw [write_run _ _ _ (cell q.1 dual true false v x)
      (by simp only [cell,a₂,flip_l,flip_r,flip_bool,Bool.not_false])]
    cases q.2.1 <;> rfl
  have h₃ : run (write (a₃ τ m) q.2.2.2) (ket (cell q.1 dual q.2.1 false v x)) =
      ket (cell q.1 dual q.2.1 q.2.2.2 v x) := by
    rw [write_run _ _ _ (cell q.1 dual q.2.1 true v x)
      (by simp only [cell,a₃,flip_l,flip_r,flip_bool,Bool.not_false])]
    cases q.2.2.2 <;> rfl
  rw [stage,run_append,run_append,run_append,h₀,h₁,h₂,h₃]

end FourierSchur.OriginalAlphabet.PulseAddress.Field

end
end

-- Original Alphabet Raw Opening
section

/-! # From the ordinary binary input to the design packets and back

The low bits of every original letter are consecutive and in increasing
order. The clean tail supplies every additional bit for the enlarged
alphabet, the set flags and the coherent design seed. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RawShuffle
open Model PulseRoutePlace
open PaddedPhysical (countPower)
open RationalPair (library)
open GridPrinter.Request (Input parameters)
open Opening (seed dressed)
variable {k l L d j s n : ℕ}

theorem space_ready (e : s = 2^HaarFinalParam.bits L countPower d) : d ≤ s := by
  rw [e]
  exact (le_max_left d (4*HaarFinalParam.cut L countPower)).trans
    (Nat.le_pow_clog (by decide : 1 < 2) _)

theorem exact_bits (k l : ℕ) (hj : j ≤ d) :
    bits (k,l,L,d,j) = BitCircuit.width (Fin j) := by
  change min (Nat.clog 2 j) (HaarFinalParam.bits L countPower d+1) = Nat.clog 2 j
  exact min_eq_left ((Nat.clog_le_of_le_pow (hj.trans
    (space_ready (L:=L) (d:=d) rfl))).trans (Nat.le_succ _))

theorem both (C : Circuit n) (w : Equiv.Perm (Fin n)) (x y z : Space n)
    (hs : PulseRoutePlace.transport w x = z) (hc : run C x = y) :
    run (relabel w C) z = PulseRoutePlace.transport w y ∧
      run (dagger (relabel w C)) (PulseRoutePlace.transport w y) = z := by
  have h : run (relabel w C) z = PulseRoutePlace.transport w y := by
    rw [← hs,run_relabel,hc]
  exact ⟨h,by rw [← h,run_dagger,LinearIsometryEquiv.symm_apply_apply]⟩

theorem prepare_reset (e : s = 2^HaarFinalParam.bits L countPower d)
    (hL : 240 ≤ L) (hj : j ≤ d) (a : ℝ) (dual flip : Bool) (v : HaarPair.Space k l j d) :
    let x := (k,l,L,d,j)
    let D := library.sampler e hL a
    let h := hj.trans (space_ready e)
    let hv := pad k l (OriginalAlphabet.inside h) (space_ready e) v
    let start := ReachPad (room k l e h (Nat.le_add_right _ (seed a x))) (original v.val)
    let target := PulseRoutePlace.transport (perm a x)
      (packets e (Hot.key e hL a) (seededData dual D (Opening.dressed h flip hv)))
    let C := program a dual flip x
    run C start = target ∧ run (dagger C) target = start := by
  intro x D h hv start target C
  have ho := (Opening.prepare_reset e hL h a dual flip hv).1
  refine both (Opening.gates a dual flip x) (perm a x) _ _ start ?_ ho
  have he : perm a x = wires (k+l) (seed a x) (VacuumGrid.extra_eq e h) :=
    wires_eq (row x) (VacuumGrid.extra_eq e h) (exact_bits k l hj)
  rw [he]
  exact packed_data e h (seed a x) v.val

theorem charge (a : ℝ) (dual flip : Bool) (x : Input) (hb : 1 ≤ Opening.b x) :
    (program a dual flip x).length ≤
      (if flip then parityCost x.1 (Opening.b x) else 0) +
        VacuumGrid.walkPrice x.1 x.2.1 x.2.2.1 x.2.2.2.1 a :=
  (length a dual flip x).trans_le (Opening.charge a dual flip x hb)

end FourierSchur.OriginalAlphabet.RawShuffle

end
end

-- Pulse Sparse Bridge Ref
section

/-!
# The dense comparison register

One row is assigned to every logical address, including all the
oscillators in the vacuum. Its width is never charged to the sparse
algorithm. All labels, even nonzero dormant ones, can be retained.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparse (Frame Modes Requests support occupied blocked domain request)
open PulseSparsePlace (Live signal recover recover_signal read)
open PulseSlot (Header Signals)
open PulseRoute (Source mask slots sparse)
open PulseRoutePlace (DataRow)
variable {p m k l K B κ τ M : ℕ}

abbrev Reference (p m k l B κ τ : ℕ) :=
  Live (Fin k → Word p) (Signals 1 κ τ) (Source p 0 l)
    (Fin k → Word 1) (DataRow 0 k m B) (2^p)

def full (m K B : ℕ) (c : Header τ) (z : Modes p (4*κ)) (v : Source p 0 l)
    (x : Source p 0 k) : Reference p m k l B κ τ :=
  (((fun a => decide (a ∈ occupied (request K x)),mask x),fun a => signal c (z a)),
    v,saved B (request K x) x,fun a =>
      if a ∈ occupied (request K x) then subword m B a x else (0,fun _ => 0))

theorem full_agree (m K B : ℕ) (c : Header τ) (z w : Modes p (4*κ))
    (v v' : Source p 0 l) (x y : Source p 0 k) :
    Agree (full m K B c z v x) (full m K B c w v' y) ↔
      v = v' ∧ Compatible B (request K x) z w x y := by
  constructor
  · intro ha
    have hm : mask x = mask y := congrArg (fun a => a.1.2) ha.1
    refine ⟨congrArg (fun a => a.2.1) ha.1,?_,hm,?_⟩
    · intro a ho
      have hi : signal c (z a) = signal c (w a) := congrArg Prod.fst
        (ha.2 a (decide_eq_false ho))
      simpa only [recover_signal] using congrArg recover hi
    · rw [show saved B (request K x) y = saved B (request K y) y by rw [request_eq K hm]]
      exact congrArg (fun a => a.2.2) ha.1
  · rintro ⟨rfl,ho,hm,hs⟩
    have hq := request_eq K hm
    refine ⟨?_,?_⟩
    · simp only [untouched,full,hm,hs,← hq]
    · intro a ha
      have he : a ∉ occupied (request K x) := of_decide_eq_false ha
      simp only [PulseSparsePlace.read,full,← hq,if_neg he,ho _ he]

theorem recover_word (q : Requests p K) {x y : Source p 0 k}
    (hm : mask x = mask y) (hs : saved B q x = saved B q y)
    (hp : ∀ a ∈ occupied q, subword m B a x = subword m B a y) : x = y := by
  have hc (S : Finset (Word p)) : S.card ≤ 2^p := by simpa using Finset.card_le_univ S
  let z : Frame p 1 (2^p) K := ⟨0,q,hc _⟩
  have hz : blocked z = false := decide_eq_false (Nat.not_lt.mpr (hc _))
  have hq : z.q = q := rfl
  apply PulseRoute.sparse_inj B z
  refine Prod.ext ?_ (funext fun t => ?_)
  · have he : PulseRoute.spill B (slots z) x = PulseRoute.spill B (slots z) y := by
      rw [saved_eq B z hz,saved_eq B z hz,hq,hs]
    have ht := (PulseRoute.mask_congr B (slots z) hm).1
    simp only [sparse,PulseRoute.bank,he,hm,ht]
  · cases hn : slots z t with
    | none => rw [PulseRoute.sparse_none B z x t hn,PulseRoute.sparse_none B z y t hn]
    | some a =>
      have ha : a ∈ occupied q := by
        obtain ⟨ht,hk⟩ := (PulseRoute.slots_iff _ _ _).mp hn
        obtain ⟨_,b,hb,he⟩ := (PulseSparse.selected_iff _ _).mp ht
        exact PulseSparse.key_inj (he.symm.trans hk) ▸ hb
      refine Prod.ext (congrFun (PulseRoute.mask_congr B (slots z) hm).2.1 t)
        (funext fun j => ?_)
      have aux (v : Source p 0 k) :
          ((sparse B z v).2 t).2 j = (subword m B a v).2 j := by
        apply Fin.ext
        rw [PulseRoute.sparse_body _ _ _ _ hn]
        unfold subword
        dsimp only
        split <;> rfl
      rw [aux x,aux y,hp a ha]

theorem full_inj (m K B : ℕ) (c : Header τ) :
    Function.Injective (fun i : Dense p k l κ => full m K B c i.1 i.2.2 i.2.1) := by
  intro i j he
  dsimp only at he
  have ha : Agree (full m K B c i.1 i.2.2 i.2.1) (full m K B c j.1 j.2.2 j.2.1) := by
    rw [he]
    exact ⟨rfl,fun _ _ => rfl⟩
  obtain ⟨hv,_,hm,hs⟩ := (full_agree _ _ _ _ _ _ _ _ _ _).mp ha
  refine Prod.ext (funext fun a => ?_) (Prod.ext (recover_word (m:=m) _ hm hs ?_) hv)
  · have ht := congrArg (fun z => recover (z.1.2 a)) he
    simpa only [full,recover_signal] using ht
  · intro a ha
    have ht := congrArg (fun z => z.2.2.2 a) he
    simpa only [full,← request_eq K hm,if_pos ha] using ht

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Signed Phase
section

/-! # Exact action of the generated phase on the existing query register

The result holds before fixing a branch of the input state. In
particular there is no promise of a classical or separable clock. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Twos.Phase
open Model Control BinaryQFT ElementaryFixed BitCircuit
open PulseSlot.Signed (decode weights decode_quant decode_fixed)
open Retained.Phase (freq)
variable {p : ℕ} {x : ℝ}

theorem operates : Printer.Operates (p:=count id) (N:=fun _ : ℕ => 1) step
    (fun z => wave freq (weights z.1 z.2)) := by
  intro z ψ t
  simp only
  rw [← signed_weight z]
  exact Retained.Phase.step_action (slot z) ψ t

theorem length (p : ℕ) : (program p).length = p+3 := by
  rw [program,Twos.length]
  simp [step,Retained.Phase.step]

theorem run_program (p : ℕ) (ψ : Space (2*p+4+1)) (t : Bits (2*p+4)) :
    split (front (2*p+4) 1) (run (program p) ψ) t =
      wave freq (decode p t) (split (front (2*p+4) 1) ψ t) :=
  rotation (p:=id) (N:=fun _ : ℕ => 1) (fun _ => wave freq)
    (fun _ => wave_zero _) (fun _ => wave_add _) operates p ψ t

theorem run_inverse (p : ℕ) (ψ : Space (2*p+4+1)) (t : Bits (2*p+4)) :
    split (front (2*p+4) 1) (run (dagger (program p)) ψ) t =
      wave freq (-(decode p t)) (split (front (2*p+4) 1) ψ t) := by
  apply (wave freq (decode p t)).injective
  rw [← wave_add,add_neg_cancel,wave_zero,← run_program p,run_dagger,
    LinearIsometryEquiv.apply_symm_apply]

theorem encoded (p : ℕ) (ψ : Space (2*p+4+1)) (hx : |x| ≤ 1) :
    split (front (2*p+4) 1) (run (program p) ψ) (code (quant p x)) =
      wave freq (QueryPrecision.time p x) (split (front (2*p+4) 1) ψ (code (quant p x))) := by
  rw [run_program,decode_quant p hx]

theorem fixed (ψ : Space (2*p+4+1)) (w : W p) (hw : |val w| ≤ 1) :
    split (front (2*p+4) 1) (run (program p) ψ) (code w) =
      wave freq (val w) (split (front (2*p+4) 1) ψ (code w)) := by
  rw [run_program,decode_fixed w hw]

end FourierSchur.OriginalAlphabet.Retained.Twos.Phase

end
end

-- Original Alphabet Schedule Real TM
section

/-! # Arithmetic for pulse times on a binary finite-alphabet machine

A one-bit approximation already supplies a polynomially bounded exponent
for the size of each intermediate quantity. Thus the precision loss in a
fixed product does not require another input parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.RealTM
open EffectiveLibraryBits EffectiveLibraryBinary A2TM SmallEraseTM
variable {α : Type} [Data α] {f g : α → ℝ} {n : α → ℕ} {b : α → Bool}

theorem natural (hn : Fast n) : Exact (fun i => (n i:ℝ)) := by
  simpa using Exact.integer (nat_cast.comp hn)

theorem exact_bound (hf : Exact f) :
    ∃ m : α → ℕ, Small m ∧ ∀ i, |f i| ≤ 2^m i := by
  obtain ⟨r,hr,he⟩ := hf
  refine ⟨_,small_clog.comp (magnitude.comp hr.fst),fun i => ?_⟩
  obtain ⟨hd,hy⟩ := he i
  rw [hy,abs_div]
  have hh : (1:ℝ) ≤ (r i).2 := by exact_mod_cast (by omega : (1:ℤ) ≤ (r i).2)
  refine (div_le_self (abs_nonneg _) (hh.trans (le_abs_self _))).trans ?_
  have hn := Nat.le_pow_clog (by decide : 1 < 2) (r i).1.natAbs
  rw [← Int.cast_abs,← Int.natCast_natAbs]
  exact_mod_cast hn

theorem bound (hf : Printable f) :
    ∃ m : α → ℕ, Small m ∧ ∀ i, |f i| ≤ 2^m i := by
  obtain ⟨y,hy,he⟩ := hf (Small.const 0)
  obtain ⟨m,hm,hb⟩ := exact_bound hy
  refine ⟨_,hm.add (Small.const 1),fun i => ?_⟩
  have ht := abs_sub_le (f i) (y i) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at ht
  have h₁ := (he i).trans (err_one _)
  rw [pow_succ]
  linarith [hb i,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=m i)]

theorem mul (hf : Printable f) (hg : Printable g) :
    Printable (fun i => f i * g i) := by
  obtain ⟨m,hm,hf'⟩ := bound hf
  obtain ⟨n,hn,hg'⟩ := bound hg
  exact hf.mul hg (hm.add hn)
    (fun i => (hf' i).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)))
    (fun i => (hg' i).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)))

theorem pow (hf : Printable f) (k : ℕ) :
    Printable (fun i => f i ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact printable_exact Exact.one
  | succ k ih => simp only [pow_succ]; exact mul ih hf

theorem neg (hf : Printable f) : Printable (fun i => -f i) := by
  have h : (fun i => -f i) = fun i => 0-f i := by simp
  rw [h]
  intro p hp
  exact Printable.sub (printable_exact Exact.zero) hf hp

theorem add (hf : Printable f) (hg : Printable g) : Printable (fun i => f i + g i) := by
  have h : (fun i => f i + g i) = fun i => f i - -g i := by simp
  rw [h]
  intro p hp
  exact hf.sub (neg hg) hp

theorem branch (hb : Fast b) (hf : Printable f) (hg : Printable g) :
    Printable (fun i => if b i then f i else g i) := by
  intro p hp
  obtain ⟨x,hx,ex⟩ := hf hp
  obtain ⟨y,hy,ey⟩ := hg hp
  have hh : Fast (fun i => decide (b i = true)) := by simpa using hb
  refine ⟨_,Exact.branch hh hx hy,fun i => ?_⟩
  dsimp only
  split <;> first | exact ex i | exact ey i

end FourierSchur.OriginalAlphabet.PulseAddress.RealTM

end
end

-- Original Alphabet Schedule Request
section

/-! # The binary size record for a physical G.1 pulse

The six numeric fields are k, l, K, D, L-1 and the chronological index.
The computed fields include the two group dimensions, the common clock,
the exact number of repetitions and the physical mode choice. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Binary
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd)
open GridPrinter.Request (Input parse key parse_key parse_fast)
open PaddedPhysical (countPower repetitions)
open Hot.Actual (pair_nat)
open HaarFinalParam (bits)
open HaarDynamics (PulseChoice)

def request (k l K d L₀ i : ℕ) := Nat.pair (key (k,l,K,d,L₀)) i
def raw (z : ℕ) := parse z.unpair.1
def L (z : ℕ) := (raw z).2.2.2.2+1
def b (z : ℕ) := bits (L z) countPower (raw z).2.2.2.1
def g (z : ℕ) := Moments.groupCount (raw z).2.2.1 (b z)
def r (z : ℕ) := Moments.groupSize (raw z).2.2.1 (b z)
def κ (A a : ℝ) (z : ℕ) := PulseGrid.wordBits a ((accuracy A a+1)+1) (L z)
def times (A a : ℝ) (z : ℕ) := repetitions (L z) (accuracy A a+1) a
def index (z : ℕ) := z.unpair.2
def address (z : ℕ) := (L z,index z)
def which (z : ℕ) : PulseChoice := choice (address z).1 (address z).2
def grid (A a : ℝ) (z : ℕ) : Input :=
  ((raw z).1,(raw z).2.1,g z-1,r z-1,κ A a z-1)

theorem read (k l K d L₀ i : ℕ) :
    raw (request k l K d L₀ i) = (k,l,K,d,L₀) ∧
    index (request k l K d L₀ i) = i := by
  simp only [raw,request,index,Nat.unpair_pair,parse_key,and_self]

theorem sizes (A a : ℝ) (z : ℕ) :
    GridPrinter.Request.groups (grid A a z) = g z ∧
    GridPrinter.Request.rank (grid A a z) = r z ∧
    GridPrinter.Request.precision (grid A a z) = κ A a z := by
  have hg : 0 < g z := by unfold g Moments.groupCount; positivity
  have hr : 0 < r z := by unfold r Moments.groupSize; positivity
  have hk : 0 < κ A a z := digits_pos A a (Nat.succ_pos _)
  exact ⟨Nat.sub_add_cancel hg,Nat.sub_add_cancel hr,Nat.sub_add_cancel hk⟩

theorem raw_fast : Fast raw := parse_fast.comp TMPair.unpair.fst
theorem L_fast : Fast L := fadd raw_fast.snd.snd.snd.snd (fast_const 1)
theorem b_small : A2TM.Small b := small_width L_fast raw_fast.snd.snd.snd.fst
theorem g_fast : Fast g := fast_groups raw_fast.snd.snd.fst b_small
theorem r_fast : Fast r := fast_rank raw_fast.snd.snd.fst b_small
theorem κ_fast (A a : ℝ) : Fast (κ A a) := (fast_digits A a).comp L_fast
theorem times_fast (A a : ℝ) : Fast (times A a) := (fast_rounds A a).comp L_fast
theorem address_fast : Fast address := L_fast.pair TMPair.unpair.snd
theorem which_fast : Fast which := fast_choice.comp address_fast
theorem count_fast : Fast (fun z => total (L z)) := fast_total.comp L_fast

theorem grid_fast (A a : ℝ) : Fast (grid A a) := by
  have hg := RawShuffle.difference g_fast (fast_const 1)
  have hr := RawShuffle.difference r_fast (fast_const 1)
  have hk := RawShuffle.difference (κ_fast A a) (fast_const 1)
  exact raw_fast.fst.pair (raw_fast.snd.fst.pair (hg.pair (hr.pair hk)))

theorem key_fast : Fast key := by
  have h := fast_id (α:=Input)
  exact pair_nat (pair_nat h.fst h.snd.fst)
    (pair_nat (pair_nat h.snd.snd.fst h.snd.snd.snd.fst) h.snd.snd.snd.snd)

def width (A a : ℝ) (z : ℕ) := GridPrinter.Request.width (grid A a z)

theorem width_fast (A a : ℝ) : Fast (width A a) :=
  GridPrinter.Request.width_fast.comp (grid_fast A a)

end FourierSchur.OriginalAlphabet.PulseAddress.Binary

end
end

-- Original Alphabet Schedule Load
section

/-! # A physical clock register loader

Each bit uses either one X or two cancelling X gates. The resulting
stream has length between n and 2n, including when the signed time or
every data bit happens to vanish. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Clock
open Model BitCircuit SmallUniform Toffoli
open NandCompiler (ket zeros)
variable {n : ℕ}

def digit (i : Fin n) (b : Bool) : Circuit n :=
  if b then [bitNot i] else [bitNot i,bitNot i]

theorem digit_run (i : Fin n) (b : Bool) (x : Bits n) :
    run (digit i b) (ket x) = ket (if b then flipAt i x else x) := by
  cases b
  · change run ([bitNot i] ++ [bitNot i]) (ket x) = ket x
    rw [run_append,not_run,not_run,flip_twice]
  exact not_run i x

def rows (v : Bits n) (l : List (Fin n)) : Circuit n := l.flatMap (fun i => digit i (v i))
def circuit (v : Bits n) := rows v (List.finRange n)

theorem rows_run (v : Bits n) (l : List (Fin n)) (h : l.Nodup) (x : Bits n) :
    run (rows v l) (ket x) = ket (fun i => if i ∈ l then x i ^^ v i else x i) := by
  induction l generalizing x with
  | nil => simp [rows,Model.run]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    rw [show rows v (i::l) = digit i (v i) ++ rows v l from rfl,run_append,digit_run,ih hl]
    apply congrArg ket
    funext j
    by_cases hj : j = i
    · subst j
      cases v i <;> simp [hi,flip_same]
    cases v i <;> simp [hj,flip_other hj]

theorem xor_run (v x : Bits n) :
    run (circuit v) (ket x) = ket (fun i => x i ^^ v i) := by
  simp only [circuit,rows_run _ _ (List.nodup_finRange _),List.mem_finRange,if_true]

theorem prepare (v : Bits n) :
    run (circuit v) (ket (zeros n)) = ket v ∧
    run (dagger (circuit v)) (ket v) = ket (zeros n) := by
  have h : run (circuit v) (ket (zeros n)) = ket v := by
    rw [xor_run]
    simp [zeros]
  exact ⟨h,by rw [run_dagger,← h,LinearIsometryEquiv.symm_apply_apply]⟩

theorem length (v : Bits n) : n ≤ (circuit v).length ∧ (circuit v).length ≤ 2*n := by
  have h (l : List (Fin n)) : l.length ≤ (rows v l).length ∧ (rows v l).length ≤ 2*l.length := by
    induction l with
    | nil => simp [rows]
    | cons i l ih =>
      rw [show rows v (i::l) = digit i (v i) ++ rows v l from rfl,List.length_append,
        List.length_cons,digit]
      cases v i <;> simp only [Bool.false_eq_true,if_false,if_true,List.length_cons,List.length_nil] <;> omega
  simpa only [circuit,List.length_finRange] using h (List.finRange n)

end FourierSchur.OriginalAlphabet.PulseAddress.Clock

end
end

-- Pulse Sparse Bridge Table
section

/-! # Exact dense implementation of the logical matrix with the same work bits -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparse (Modes Requests support occupied request)
open PulseSparsePlace (rowWidth Live signal sweep Controls)
open PulseSlot (Header Signals)
open PulseRoute (Source)
open PulseRoutePlace (DataRow)
variable {p m k l K B κ τ M : ℕ}

theorem addresses_eq (q : Requests p K) :
    addresses q = (List.finRange (2^p)).filter (fun a => decide (a ∈ occupied q)) := by
  apply (occupied q).sortedLT_sort.pairwise.eq_of_mem_iff
    ((List.sortedLT_finRange (2^p)).pairwise.filter _)
  simp

theorem full_trace (m K B : ℕ) (c : Header τ) (z w : Modes p (4*κ))
    (v v' : Source p 0 l) (x y : Source p 0 k) (hm : PulseRoute.mask x = PulseRoute.mask y) :
    trace (full m K B c z v x) (full m K B c w v' y) (List.finRange (2^p)) =
      (addresses (request K x)).map (fun a =>
        (addressPort m B c z x a,addressPort m B c w y a)) := by
  rw [addresses_eq,← List.filterMap_eq_filter,List.map_filterMap]
  unfold trace
  apply congrArg (fun f => (List.finRange (2^p)).filterMap f)
  funext a
  by_cases ha : a ∈ occupied (request K x) <;>
    simp [full,PulseSparsePlace.read,← request_eq K hm,Option.guard,addressPort,ha]

def referenceProgram (p l : ℕ) (h : rowWidth k m B κ τ ≤ M) (D : Circuit (M+1)) :
    Circuit (width (Reference p m k l B κ τ) + (M - rowWidth k m B κ τ)) :=
  sweep (Fin k → Word p) (Signals 1 κ τ) (Source p 0 l)
    (Fin k → Word 1) (DataRow 0 k m B) h D (List.finRange (2^p))

theorem full_entry (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (c : Header τ) (z w : Modes p (4*κ))
    (v v' : Source p 0 l) (x y : Source p 0 k) :
    entry (Nat.le_add_right _ _) (referenceProgram p l h D)
      (full m K B c z v x) (full m K B c w v' y) =
      if v = v' then rowKernel K h U c z w x y else 0 := by
  let _ : ∀ n : ℕ, Fintype (BitVec n) := fun n =>
    Fintype.ofEquiv _ (BitVec.equivFin (m:=n)).toEquiv.symm
  rw [entry_tail,referenceProgram,sweep_entry (PulseSparsePlace.full_row k m B κ τ)
      h U D hd _ (List.nodup_finRange _),fits_all,full_agree]
  by_cases he : v = v'
  · rw [if_pos he,and_iff_right he,rowKernel]
    by_cases hp : Compatible B (request K x) z w x y
    · rw [if_pos hp,if_pos hp,full_trace _ _ _ _ _ _ _ _ _ _ hp.2.1]
    · rw [if_neg hp,if_neg hp]
  · rw [if_neg he,if_neg fun hv => he hv.1]

def before (m K B : ℕ) (c : Header τ) (i : Dense p k l κ) :=
  full m K B c i.1 i.2.2 i.2.1

def after (m K B : ℕ) (c : Header τ) (i : Dense p k l κ) :=
  full m K B c i.1 i.2.1 i.2.2

theorem before_inj (m K B : ℕ) (c : Header τ) :
    Function.Injective (before (κ:=κ) (p:=p) (k:=k) (l:=l) m K B c) :=
  full_inj m K B c

theorem after_inj (m K B : ℕ) (c : Header τ) :
    Function.Injective (after (κ:=κ) (p:=p) (k:=k) (l:=l) m K B c) := by
  intro i j he
  have h : ((i.1,i.2.2,i.2.1) : Dense p l k κ) = (j.1,j.2.2,j.2.1) :=
    full_inj m K B c he
  exact congrArg (fun a => (a.1,a.2.2,a.2.1)) h

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Signed Query
section

/-! # Passing from the generated list to the physical query bound

The row printer may depend on sizes, fractional precision and digit
position. The outer printer only reads a binary size code. Its output
is the same circuit used in the query bound, including the two reads
of the most significant bit. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Twos
open Computability Model Control PulseCompact VacuumGrid
open PulseSlot.Signed (addresses weights decode duration decoded)
open Printer (Operates binary full unit)
open scoped Classical Real
variable {ι : Type} {p N : ι → ℕ} {k l j d L : ℕ} {δ : ℝ}
variable {C : ∀ x : Item p, Circuit (N x.1+1)}

theorem bound {E : Type} [NormedAddCommGroup E] {n : ℕ}
    (V : ∀ x : Item p, Circuit (N x.1)) (h : Operates C (fun x => run (V x)))
    (x : ι) (f : E → Space n) (hw : n ≤ N x)
    (T : ℝ → E → E) (h₀ : ∀ v, T 0 v = v) (hadd : ∀ s t v, T (s+t) v = T s (T t v))
    (hn : ∀ s v, ‖T s v‖ = ‖v‖) (hδ : 0 ≤ δ)
    (hV : ∀ i v, ‖defect (V ⟨x,i⟩) hw (f v) (f (T (weights (p x) i) v))‖ ≤ ‖v‖ * δ)
    (u : Bits (2*p x+4)) (v : E) (ψ : Space (2*p x+4+N x))
    (hψ : split (front (2*p x+4) (N x)) ψ u = ReachPad hw (f v)) :
    ‖split (front (2*p x+4) (N x)) (run (table C x) ψ) u -
      ReachPad hw (f (T (decode (p x) u) v))‖ ≤ ‖v‖ * (((p x+3:ℕ):ℝ)*δ) := by
  have he := selected_error (weights (p x)) T h₀ hadd hn f hw (fun i => V ⟨x,i⟩) hδ
    hV (u ∘ addresses (p x)) (List.finRange (p x+1+2)) v
  have hu : angle (weights (p x)) (u ∘ addresses (p x)) (List.finRange (p x+1+2)) =
      decode (p x) u := (Fin.sum_univ_def _).symm
  rw [List.length_finRange,hu] at he
  rw [action V h,hψ]
  exact he

theorem implements (V : ∀ x : Item p, Circuit (N x.1))
    (h : Operates C (fun x => run (V x))) (x : ι)
    (dual : Bool) (hw : rawBits k l j ≤ N x) (A : ℝ) (hL : 240 ≤ L) (hp : p x+3 ≤ L^2)
    (hV : ∀ i (v : State k l j d), ‖defect (V ⟨x,i⟩) hw (data v)
      (data (evolution k l j d dual (weights (p x) i) v))‖ ≤ ‖v‖ * Real.exp (-(A+1)*L)) :
    PulseSlot.Signed.query (p x) k l j d dual hw (table C x) (Real.exp (-A*L)) := by
  intro u v ψ hu hψ
  have hd := bound V h x data hw (fun t v => evolution k l j d dual t v)
    (evolution_zero dual) (evolution_add dual) (evolution_norm dual)
    (Real.exp_pos _).le hV u v ψ hψ
  have he := hd.trans (mul_le_mul_of_nonneg_left (PulseSlot.Signed.digits hL hp A) (norm_nonneg v))
  by_cases hz : v = 0
  · simpa only [hz,map_zero] using he
  rw [decoded u (hu hz)] at he
  exact he

theorem cost (x : ι) (B : ℕ) (hc : ∀ i, (C ⟨x,i⟩).length ≤ B) :
    (table C x).length ≤ (p x+3)*B := by
  rw [length]
  refine (Finset.sum_le_sum (fun i _ => hc i)).trans_eq ?_
  simp

end FourierSchur.OriginalAlphabet.Retained.Twos

end
end

-- Original Alphabet Schedule Sine
section

/-! # Actual Chebyshev vertex and shifted grid-sample computation -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.RealTM
open EffectiveLibraryBits A2TM SmallEraseTM GridSymbol
open GridPrinter (fadd)
open scoped Real
variable {α : Type} [Data α] {L j m : α → ℕ} {e : α → Bool} {w : α → ℝ}

theorem vertex_index {L : ℕ} (hL : 1 ≤ L) (i : ℕ) :
    (decode L i).1+1 ≤ 2*L := by
  let n := block (iterations L)
  change (total L-1-i)/n + 1 ≤ 2*L
  by_cases h : n=0
  · rw [h,Nat.div_zero]
    omega
  have hp : 0 < n := by omega
  have ht : total L = (2*L-1)*n := rfl
  have hs : total L ≤ 2*L*n := ht.trans_le (Nat.mul_le_mul_right _ (by omega))
  have hb : 0 < 2*L*n := Nat.mul_pos (by omega) hp
  exact (Nat.div_lt_iff_lt_mul hp).mpr (by omega)

theorem angle_bound {L j : ℕ} (hL : 1 ≤ L) (hj : j+1 ≤ 2*L) :
    |π * ((j+1:ℕ):ℝ)/(2*L)| ≤ 4 := by
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  have hj' : ((j+1:ℕ):ℝ) ≤ 2*L := by exact_mod_cast hj
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  exact mul_le_mul Real.pi_le_four hj' (by positivity) (by norm_num)

theorem vertex_printable (hl : Small L) (hp : ∀ i, 1 ≤ L i)
    (hf : Fast j) (hj : ∀ i, j i+1 ≤ 2*L i) :
    Printable (fun i => vertex (L i) (j i)) := by
  have hz : Exact (fun i => zeta (L i)) :=
    (hl.exact.pow (Small.const (gridExponent 1))).inv
  have hπ : Printable (fun i => π * ((j i+1:ℕ):ℝ)) :=
    mul printable_pi (printable_exact (natural (fadd hf (fast_const 1))))
  have hh (i : α) : (1:ℝ) ≤ 2*L i := by
    exact_mod_cast (show 1 ≤ 2*L i by have := hp i; omega)
  have ht : Printable (fun i => π*((j i+1:ℕ):ℝ)/(2*L i)) :=
    hπ.divide (Exact.two.mul hl.exact) hh
  intro p hp₀
  exact mul (printable_exact hz) (pow (ht.sine (fun i => angle_bound (hp i) (hj i))) 2) hp₀

theorem no_lower_clip (L : ℕ) (x : ℝ) : GridCutoff.g L (max (-1) x) = GridCutoff.g L x := by
  rcases le_total x (-1) with h|h
  · rw [max_eq_left h,GridCutoff.left L h,GridCutoff.left L le_rfl]
  rw [max_eq_right h]

theorem sample_printable (hl : Small L) (hp : ∀ i, 1 ≤ L i)
    (he : Fast e) (hm : Fast m) (hw : Printable w) :
    Printable (fun i => GridCutoff.g (L i) (arg (e i) (m i) (w i))) := by
  simp only [arg,no_lower_clip]
  have ha : Printable (fun i => if e i then (1:ℝ) else 0) :=
    branch he (printable_exact Exact.one) (printable_exact Exact.zero)
  have hb : Printable (fun i => (m i:ℝ)+1) := printable_exact ((natural hm).add Exact.one)
  intro p hp₀
  exact Cutoff.printable_g hl hp
    (ha.sub (mul (mul hb (pow hw 4)) (add (printable_exact Exact.one) hw))) hp₀

end FourierSchur.OriginalAlphabet.PulseAddress.RealTM

end
end

-- Original Alphabet Schedule Switch
section

/-! # Basis-change circuits selected by the physical G.1 address

The incoming grid basis can be fixed independently of the address.
The outgoing one is computed from the actual chronological schedule,
including reversal and every commutator round. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Binary
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open TMPlaceCore (fast_unsigned cat)
open SmallEraseTM (parameters)
open GridPrinter.Request (switchGates)

def base (A a : ℝ) (z : ℕ) : Circuit (width A a z) := GridPrinter.Request.gates (grid A a z)

theorem base_uniform (A a : ℝ) :
    Generation.Uniform parameters (width A a) (base A a) := by
  let f := fun s => unsigned (GridPrinter.Request.key (grid A a (TMParse.number s))) ++ TMParse.rest s
  have hf : Poly f := cat (fast_unsigned.comp (key_fast.comp ((grid_fast A a).comp TMParse.number_fast))) TMParse.rest_fast
  refine uniform_pullback GridPrinter.Request.uniform (grid A a) parameters f hf ?_
  intro z q
  unfold f GridPrinter.Request.parameters
  rw [SmallEraseTM.query_eq,Retained.Printer.request,TMParse.number_unsigned,TMParse.rest_unsigned]
  rfl

def actionBit (z : ℕ) := (which z).2.2.1
theorem bit_fast : Fast actionBit := which_fast.snd.snd.fst

def front (A a : ℝ) (d : Bool) (z : ℕ) : Circuit (width A a z) :=
  switchGates d (actionBit z) (grid A a z)

theorem front_true (b : Bool) (x : GridPrinter.Request.Input) :
    switchGates true b x = if !b then dagger (GridPrinter.Request.gates x) else [] := by
  cases b <;> rfl

theorem uniform (A a : ℝ) (d : Bool) :
    Generation.Uniform parameters (width A a) (front A a d) := by
  cases d
  · have he : front A a false = guard actionBit (base A a) := by
      funext z
      simp only [front,guard,base]
      cases actionBit z <;> rfl
    rw [he]
    exact guard_uniform bit_fast (width_fast A a) (base_uniform A a)
  · have he : front A a true = guard (fun z => !(actionBit z)) (fun z => dagger (base A a z)) := by
      funext z
      exact front_true (actionBit z) (grid A a z)
    rw [he]
    exact guard_uniform (flip_fast bit_fast) (width_fast A a)
      (TMAdjoint.uniform_dagger (base_uniform A a))

theorem inverse_uniform (A a : ℝ) (d : Bool) :
    Generation.Uniform parameters (width A a) (fun z => dagger (front A a d z)) :=
  TMAdjoint.uniform_dagger (uniform A a d)

theorem switch_label (dual : Bool) (y : ℝ) {z : ℕ} (hz : index z < total (L z)) :
    actionBit z = (PulseGrid.traceLabels (L z) dual y (index z)).2.2.1 := by
  rw [trace_choice dual y hz]
  simp only [actionBit,which,address]

theorem programmed (A a : ℝ) (d dual : Bool) (y : ℝ) {z : ℕ} (hz : index z < total (L z)) :
    front A a d z = switchGates d (PulseGrid.traceLabels (L z) dual y (index z)).2.2.1
      (grid A a z) := by
  rw [front,switch_label dual y hz]

end FourierSchur.OriginalAlphabet.PulseAddress.Binary

end
end

-- Original Alphabet Schedule Load TM
section

/-! # A Definition 2.1 loader and eraser for a computed clock

The only machine input is a binary integer with numeric problem fields.
The charge of the gate stream itself pays for the unary scale L. Neither
the desired clock value nor any gate descriptions are request fields. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Clock
open Model Model.Generation Computability EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryBinary SmallEraseTM SmallUniform A2TM Toffoli
open TMPlaceCore (cat fast_unsigned)
variable {α : Type} [Data α] {n : α → ℕ} {v : α → ℤ} {p : α → Ix}

def load (n : ℕ) (v : ℤ) : Circuit n := circuit (BitCircuit.code (BitVec.ofInt n v))

def emitDigit (A : Numerators 1) (i : ℕ) (b : Bool) : Tape :=
  if b then recordOne i A else recordOne i A ++ recordOne i A

def emit (A : Numerators 1) (n : ℕ) (v : ℤ) :=
  (List.range n).flatMap (fun i => emitDigit A i ((BitVec.ofInt n v).toNat.testBit i))

theorem emit_stream {p : ℕ} {A : Numerators 1} (h : Accurate (perm (flipPerm 0)) A p)
    (n : ℕ) (v : ℤ) : Stream p (load n v) (emit A n v) := by
  apply Hot.stream_range
  intro i
  have hh := Stream.single (describe_not i A h)
  change Stream p (digit i ((BitVec.ofInt n v).toNat.testBit i.val))
    (emitDigit A i.val ((BitVec.ofInt n v).toNat.testBit i.val))
  cases (BitVec.ofInt n v).toNat.testBit i.val
  · exact Stream.append hh hh
  exact hh

theorem fast_word (hn : Small n) (hv : Fast v) :
    Fast (fun x => (BitVec.ofInt (n x) (v x)).toNat) := by
  have ht := TMDiv.int_mod.comp (hv.pair (nat_cast.comp (A2TMSqrt.power hn)))
  have he (x : α) : (BitVec.ofInt (n x) (v x)).toNat = (v x % ((2^n x:ℕ):ℤ)).natAbs := by
    rw [BitVec.toNat_ofInt]
    have := Int.emod_nonneg (v x) (by positivity : ((2^n x:ℕ):ℤ) ≠ 0)
    omega
  simp only [he]
  exact magnitude.comp ht

theorem fast_emit {A : Ix → Numerators 1} (hA : Fast A) (hn : Small n) (hv : Fast v)
    (hp : Fast p) : Fast (fun x => emit (A (p x)) (n x) (v x)) := by
  apply SmallEraseTM.fast_range hn (fun x i => emitDigit (A (p x)) i
    ((BitVec.ofInt (n x) (v x)).toNat.testBit i))
  have h := fast_id (α:=α × Ix)
  have hi := (Small.of_fast h.snd).binary
  have hb := SmallUniform.bit_fast.comp (((fast_word hn hv).comp h.fst).pair hi)
  have hs := fast_recordOne hi (hA.comp (hp.comp h.fst))
  exact hb.branch hs (cat hs hs)

abbrev Aux := Ix × ℕ
def feed (L : ℕ → ℕ) (z : ℕ) : Aux := (⟨L z⟩,z)

theorem uniform {L : ℕ → ℕ} {n : Aux → ℕ} {v : Aux → ℤ}
    (hl : Fast L) (hn : Small n) (hv : Fast v) (h : ∀ z, L z ≤ n (feed L z)) :
    Generation.Uniform parameters (fun z => n (feed L z))
      (fun z => load (n (feed L z)) (v (feed L z))) := by
  let C := fun z => load (n (feed L z)) (v (feed L z))
  have hu := unary_budget C hl (fun z => (h z).trans (length _).1)
  have hi := EffectiveLibraryInteger.tuple (f:=fun t : ℕ × ℕ => Ix.mk (L t.1))
    (g:=fun t => t.1) hu (binary_k C)
  have hp := (fast_id (α:=Ix × Ix)).snd.apply (u:=SmallEraseTM.input) (SmallEraseTM.parse C)
  have hx := EffectiveLibraryInteger.tuple (f:=fun t : ℕ × ℕ => feed L t.1)
    (g:=fun t => Ix.mk t.2) hi hp
  obtain ⟨A,hA,he⟩ := print_perm (flipPerm (0 : Fin 1))
  have hc := fast_id (α:=Aux × Ix)
  have ht := fast_emit hA (hn.comp hc.fst) (hv.comp hc.fst) hc.snd
  have hw := fast_unsigned.comp (hn.binary.comp hc.fst)
  apply (uniform_iff _ _).mpr
  refine ⟨_,(cat hw ht).apply (u:=fun t : ℕ × ℕ => (feed L t.1,Ix.mk t.2)) hx,?_⟩
  intro t
  obtain ⟨ts,hs,ht⟩ := emit_stream (he ⟨t.2⟩) (n (feed L t.1)) (v (feed L t.1))
  exact ⟨ts,hs,congrArg (fun s => unsigned (n (feed L t.1)) ++ s) ht⟩

end FourierSchur.OriginalAlphabet.PulseAddress.Clock

end
end

-- Pulse Sparse Bridge Compare
section

/-!
# Coherent physical comparison with an all-oscillator circuit

The same elementary controlled gate can be used on all logical rows in
the mathematical reference. Its gate count plays no role in the hardware
bound. The diagonal coefficient includes all modes and both data words.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseCompact (defect)
open PulseSparsePlace (rowWidth Controls)
open PulseSlot (Header)
variable {p m k l K B κ τ M N : ℕ} {R : Type} [Encoding R]

def amplitudes (f : Dense p k l κ → R) (x : Vec p k l κ) : Space (width R) :=
  ∑ i, x i • ket (code (f i))

theorem amplitudes_norm {f : Dense p k l κ → R} (hf : Function.Injective f)
    (x : Vec p k l κ) : ‖amplitudes f x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [amplitudes,UniformDigit.pythagoras,EuclideanSpace.norm_sq_eq]
  · apply Finset.sum_congr rfl
    intro i _
    rw [norm_smul,show ‖ket (code (f i))‖ = 1 from ExactThree.ket_norm _,mul_one]
  · intro i j hij
    have hne : code (f i) ≠ code (f j) := fun he => hij (hf (Encoding.inj he))
    rw [inner_smul_left,inner_smul_right,show ⟪ket (code (f i)), ket (code (f j))⟫_ℂ =
      ket (code (f j)) (code (f i)) from ExactThree.ket_inner _ _]
    simp [ket,EuclideanSpace.single,hne]

theorem amplitudes_sub (f : Dense p k l κ → R) (x y : Vec p k l κ) :
    amplitudes f (x-y) = amplitudes f x - amplitudes f y := by
  simp only [amplitudes,PiLp.sub_apply,sub_smul,Finset.sum_sub_distrib]

theorem dense_square {f : Dense p k l κ → R} (hf : Function.Injective f)
    (h : width R ≤ N) (C : Circuit N) (A : Kernel p k l κ)
    (hc : ∀ i j, entry h C (f i) (f j) = A i j) (x y : Vec p k l κ) :
    ‖defect C h (amplitudes f x) (amplitudes f y)‖^2 =
      ‖y‖^2 - 2 * (⟪y,act A x⟫_ℂ).re + ‖x‖^2 := by
  have he : coeff h C (amplitudes f x) (amplitudes f y) = ⟪y,act A x⟫_ℂ := by
    rw [coeff,amplitudes,amplitudes,map_sum,map_sum,map_sum,sum_inner,PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,inner_smul_left,inner_sum,RCLike.inner_apply']
    apply congrArg ((starRingEnd ℂ) (y j) * ·)
    rw [act_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul,inner_smul_right]
    exact congrArg (x i * ·) (hc i j)
  rw [defect_square,amplitudes_norm hf,amplitudes_norm hf,he]

def Realizes (A : Kernel p k l κ) (f : Dense p k l κ → R)
    (h : width R ≤ N) (C : Circuit N) : Prop :=
  Function.Injective f ∧ ∀ i j, entry h C (f i) (f j) = A i j

theorem Realizes.error {A : Kernel p k l κ} {f : Dense p k l κ → R}
    {h : width R ≤ N} {C : Circuit N} (hc : Realizes A f h C) (x y : Vec p k l κ) :
    ‖defect C h (amplitudes f x) (amplitudes f y)‖ = gap A x y := by
  rw [gap,← dense_square hc.1 h C A hc.2,Real.sqrt_sq (norm_nonneg _)]

theorem reference_first (p l K : ℕ) (h : rowWidth k m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (c : Header τ) :
    Realizes (ordinary p l K h U c) (before m K B c) (Nat.le_add_right _ _)
      (referenceProgram p l h D) :=
  ⟨before_inj m K B c,fun i j => full_entry K h U D hd c i.1 j.1 i.2.2 j.2.2 i.2.1 j.2.1⟩

theorem reference_second (p k K : ℕ) (h : rowWidth l m B κ τ ≤ M) (U : Circuit M)
    (D : Circuit (M+1)) (hd : Controls U D) (c : Header τ) :
    Realizes (other p k K h U c) (after m K B c) (Nat.le_add_right _ _)
      (referenceProgram p k h D) :=
  ⟨after_inj m K B c,fun i j => full_entry K h U D hd c i.1 j.1 i.2.1 j.2.1 i.2.2 j.2.2⟩

theorem exact_transfer {A : Kernel p k l κ} {f : Dense p k l κ → R}
    {h : width R ≤ M} {D : Circuit M} (hd : Realizes A f h D)
    {e : width (Basis p m k l κ) ≤ N} {C : Circuit N} (hc : Represents m K A e C)
    {r : ℕ} {x y : Vec p k l κ} (hx : Small r x) (hr : r+K ≤ m) (hy : Small m y) :
    ‖defect C e (encode m x) (encode m y)‖ =
      ‖defect D h (amplitudes f x) (amplitudes f y)‖ := by
  rw [transfer_error hc hx hr hy,hd.error]

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Timed Input
section

/-! # Computing the time field from the same five input sizes

The fractional precision is the linear function prescribed by the
operator-norm error estimate. Extra width, when present, is computed by
a fixed binary algorithm on the same input. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Timed
open Computability Model Model.Generation Control EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter.Request (Input parameters tag parse key parse_fast parse_key)
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Printer (request binary unit full)
variable {A C : ℝ} {P N W : Input → ℕ}

def precision (A C : ℝ) (x : Input) := timePrecision x.2.2.1 A C
def clock (A C : ℝ) (x : Input) := 2*precision A C x+4

theorem precision_fast (A C : ℝ) : Fast (precision A C) :=
  fmul (fast_const (2*⌈A+1+(4*C+2)⌉₊)) (fast_id (α:=Input)).snd.snd.fst

theorem clock_fast (A C : ℝ) : Fast (clock A C) :=
  fadd (fmul (fast_const 2) (precision_fast A C)) (fast_const 4)

theorem precision_le {x : Input} (hL : 1 ≤ x.2.2.1) (h : coefficient A C+1 ≤ x.2.2.1) :
    precision A C x + 3 ≤ x.2.2.1^2 := by
  have hd := digits_linear hL A C
  have he := Nat.mul_le_mul_right x.2.2.1 h
  rw [Nat.add_mul,Nat.one_mul] at he
  rw [precision,sq]
  omega

def phase (A C : ℝ) (x : Input) : Circuit (clock A C x+1) :=
  Twos.Phase.program (precision A C x)

theorem phase_uniform (A C : ℝ) :
    Generation.Uniform parameters (fun x => clock A C x+1) (phase A C) := by
  let f := fun t => unsigned (precision A C (parse (TMParse.number t))) ++ TMParse.rest t
  have hf : Poly f := cat
    (fast_unsigned.comp ((precision_fast A C).comp (parse_fast.comp TMParse.number_fast)))
    TMParse.rest_fast
  refine uniform_pullback Twos.Phase.uniform (precision A C) parameters f hf ?_
  intro x q
  have he : query SmallEraseTM.parameters (precision A C x,q) = unsigned (precision A C x) ++ unsigned q := by
    simp only [query,SmallEraseTM.parameters,EffectiveLibraryOutput.request,unsigned,List.append_assoc]
  unfold f parameters
  rw [request,TMParse.number_unsigned,TMParse.rest_unsigned,he]
  exact congrArg (fun w => unsigned (precision A C w) ++ unsigned q) (parse_key x)

theorem phase_inverse (A C : ℝ) :
    Generation.Uniform parameters (fun x => clock A C x+1) (fun x => dagger (phase A C x)) :=
  TMAdjoint.uniform_dagger (phase_uniform A C)

theorem rows_uniform {D : ∀ x : Twos.Item P, Circuit (N x.1+1)}
    (hp : Fast P) (hd : Generation.Uniform (binary (unit tag (Twos.count P))) _ D)
    (hpos : ∀ i, 0 < (D i).length) :
    Generation.Uniform parameters (fun x => 2*P x+4+N x) (Twos.table D) := by
  let f := fun t =>
    unsigned (Nat.pair (TMParse.number t) (P (parse (TMParse.number t))+1)) ++ TMParse.rest t
  have hf : Poly f :=
    cat (fast_unsigned.comp (pair_nat TMParse.number_fast
      (fadd (hp.comp (parse_fast.comp TMParse.number_fast)) (fast_const 1)))) TMParse.rest_fast
  refine uniform_pullback (Twos.uniform hd hpos) id parameters f hf ?_
  intro x q
  unfold f parameters
  rw [request,request,TMParse.number_unsigned,TMParse.rest_unsigned]
  exact congrArg (fun w => unsigned (Nat.pair (key x) (P w+1)) ++ unsigned q) (parse_key x)

def beside (W : Input → ℕ) (F : ∀ x, Circuit (N x)) (x : Input) :=
  place (front (W x) (N x)) (F x)

theorem beside_uniform {F : ∀ x, Circuit (N x)}
    (hW : Fast W) (hN : Fast N) (h : Generation.Uniform parameters N F) :
    Generation.Uniform parameters (fun x => W x+N x) (beside W F) := by
  have hi := fast_id (α:=Input × ℕ)
  exact Rewire.uniform h (fun x => front (W x) (N x)) id (RawShuffle.read_input F)
    _ (fadd hW hN) (fun _ => rfl) (fun x i => W x+i)
    (fadd (hW.comp hi.fst) hi.snd) (fun _ _ => rfl)

def extend (W : Input → ℕ) (F : ∀ x, Circuit (N x)) (x : Input) :=
  PulseGrid.extendCircuit (Nat.le_add_right (N x) (W x)) (F x)

theorem extend_uniform {F : ∀ x, Circuit (N x)}
    (hW : Fast W) (hN : Fast N) (h : Generation.Uniform parameters N F) :
    Generation.Uniform parameters (fun x => N x+W x) (extend W F) :=
  Rewire.uniform h (fun x => (flat (N x) (N x+W x-N x)).trans
    (finCongr (Nat.add_sub_of_le (Nat.le_add_right (N x) (W x)))))
    id (RawShuffle.read_input F) _ (fadd hN hW) (fun _ => rfl)
    (fun _ i => i) (fast_id (α:=Input × ℕ)).snd (fun _ _ => rfl)

end FourierSchur.OriginalAlphabet.Retained.Timed

end
end

-- Original Alphabet Schedule Duration TM
section

/-! # Computing the signed G.1 coefficient, with both fourth-root rescalings

The caller gives an exact rational retained time. The machine evaluates
the sign, the two square roots, the Chebyshev vertex, the envelope, the
commutator coefficients and the outward/returning sign. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.RealTM
open EffectiveLibraryBits A2TM SmallEraseTM PaddedPhysical
variable {α : Type} [Data α] {L i N : α → ℕ} {c w y : α → ℝ} {v b e : α → Bool}

theorem scale_printable (hy : Exact y) (hn : Fast N) :
    Printable (fun a => PaddedTime.scale (y a) (N a)) := by
  have h : Printable (fun a => |y a|/(N a:ℝ)) := printable_exact (hy.abs.div (natural hn))
  intro p hp
  exact Printable.sqrt h.sqrt hp

theorem invert_fast (hd : Fast b) (hy : Exact y) :
    Fast (fun a => invert (b a) (y a)) := by
  have he (a : α) : invert (b a) (y a) = if 0 ≤ y a then b a else !(b a) := by
    unfold invert
    split_ifs <;> first | rfl | linarith
  simp only [he]
  exact A2TM.choose (Exact.zero.le hy) hd (flip_fast hd)

theorem shape_printable (hv : Fast v) (hw : Printable w) (hc : Printable c) :
    Printable (fun a => shape (v a) (1+w a) (c a)) := by
  have hs : Exact (fun _ : α => (64:ℝ)⁻¹) := by
    simpa using (Small.const (α:=α) 64).exact.inv
  have hh : Printable (fun a => if v a then -(64:ℝ)⁻¹ else (64:ℝ)⁻¹) :=
    branch hv (printable_exact hs.neg) (printable_exact hs)
  intro p hp
  exact mul (mul (add (printable_exact Exact.one) hw) hc) hh hp

theorem value_printable (hc : Printable c) (hb : Fast b) (he : Fast e) :
    Printable (fun a => value (c a) (b a) (e a)) := by
  have hh : Printable (fun a => if b a then c a else 1) :=
    branch hb hc (printable_exact Exact.one)
  intro p hp
  exact branch he (neg hh) hh hp

theorem second (L : ℕ) (v : Bool) (x : Code) :
    let w := vertex L x.1
    let c := shape v (1+w) (GridCutoff.g L (arg x.2.2.1 x.2.1 w))
    let t := value c x.2.2.2.2.2.1 x.2.2.2.2.2.2 * w
    (evaluate L v x).2 = if x.2.2.2.1 then -t else t := by
  intro w c t
  simp only [evaluate,reflect]
  split <;> rfl

theorem eval_printable {u : α → Code} (hl : Small L) (hp : ∀ a, 1 ≤ L a)
    (hv : Fast v) (hu : Fast u) (hj : ∀ a, (u a).1+1 ≤ 2*L a) :
    Printable (fun a => (evaluate (L a) (v a) (u a)).2) := by
  let z := fun a => vertex (L a) (u a).1
  have hz : Printable z := vertex_printable hl hp hu.fst hj
  let d := fun a => shape (v a) (1+z a)
    (GridCutoff.g (L a) (arg (u a).2.2.1 (u a).2.1 (z a)))
  have hd : Printable d := shape_printable hv hz
    (sample_printable hl hp hu.snd.snd.fst hu.snd.fst hz)
  have hm := hu.snd.snd.snd.snd.snd
  let t := fun a => value (d a) (u a).2.2.2.2.2.1 (u a).2.2.2.2.2.2 * z a
  have ht : Printable t := mul (value_printable hd hm.fst hm.snd) hz
  simp only [second]
  intro p h
  exact branch hu.snd.snd.snd.fst (neg ht) ht h

theorem actual_printable (hl : Small L) (hp : ∀ a, 1 ≤ L a) (hi : Fast i)
    (hd : Fast b) (hy : Exact y) (hn : Fast N) :
    Printable (fun a => duration (L a) (invert (b a) (y a))
      (PaddedTime.scale (y a) (N a)) (i a)) := by
  have hu : Fast (fun a => decode (L a) (i a)) := by
    simpa only using fast_decode.comp (hl.binary.pair hi)
  intro p h
  exact mul (eval_printable hl hp (invert_fast hd hy) hu (fun a => vertex_index (hp a) (i a)))
    (scale_printable hy hn) h

end FourierSchur.OriginalAlphabet.PulseAddress.RealTM

end
end

-- Original Alphabet Schedule Switch Action
section

/-! # The printed grid switch on the actual physical spaces -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 275000
set_option synthInstance.maxSize 1000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Binary
open Model GridPrinter.Request
open PulseGrid PulseCoordinate PulseCompact HaarLoops HaarPulse HaarPulse.Pulse
open HaarQuadrature HaarDynamics FockUnitary
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed

theorem price (A a : ℝ) (d : Bool) (z : ℕ) :
    (front A a d z).length ≤ 4*g z*r z*r z*(κ A a z ^ 2 + 3*κ A a z + 2) := by
  have h := GridPrinter.Request.cost d (actionBit z) (grid A a z)
  obtain ⟨hg,hr,hk⟩ := sizes A a z
  rw [GridPrinter.Request.axes,hg,hr,hk] at h
  exact h

def DigitalAction (x : Input) (d q : Bool) (C : Circuit (GridPrinter.Request.width x)) : Prop :=
  let W := digitalWires (GridPrinter.Request.precision x) x.1 x.2.1 (groups x) (rank x)
  let U := gridDFTList (2^GridPrinter.Request.precision x) (States x.1 x.2.1 (groups x) (rank x)) (axesOrder x)
  ∀ v, run C (packGrid x (W v)) = packGrid x (W (switch U d q v))

def InitialAction (x : Input) (d q : Bool) (C : Circuit (GridPrinter.Request.width x)) : Prop :=
  ∀ v : W x.1 x.2.1 (groups x) (rank x),
  let f := fun b => packGrid x (initialGrid (GridPrinter.Request.precision x) x.1 x.2.1 (groups x) (rank x) b v)
  let err := ‖changeDefect (k:=x.1) (l:=x.2.1) (2^GridPrinter.Request.precision x) (axesOrder x) d q v‖
  ‖run C (f d) - f q‖ = err ∧ ‖run (dagger C) (f q) - f d‖ = err

theorem switch_action (x : Input) (d q : Bool) {C : Circuit (GridPrinter.Request.width x)}
    (h : C = switchGates d q x) : DigitalAction x d q C ∧ InitialAction x d q C := by
  subst C
  refine ⟨fun v => physical_run d q x v,?_⟩
  intro v f err
  rw [adjoint_error,and_self]
  exact initial_error d q x v

theorem physical (A a : ℝ) (d dual : Bool) (y : ℝ) {z : ℕ} (hz : index z < total (L z)) :
    let x := grid A a z
    let q := (traceLabels (L z) dual y (index z)).2.2.1
    DigitalAction x d q (front A a d z) ∧ InitialAction x d q (front A a d z) :=
  switch_action (grid A a z) d _ (programmed A a d dual y hz)

end FourierSchur.OriginalAlphabet.PulseAddress.Binary

end
end

-- Pulse Sparse Bridge Charge
section

/-!
# Cost of the clean sparse call on one common data and oscillator register

Header and orientation are compiled constants. Their installation and
erasure are included, even when the two pulse directions alternate.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparsePlace (Raw start local_circuit rowWidth first second first_sparse second_sparse
  Controls control rate)
open PulseSlot (Header)
variable {p m k l K B κ τ M N t T : ℕ}

theorem basis_width (p m k l κ : ℕ) :
    width (Basis p m k l κ) = m*(p+1+4*κ) + (k*(p+1)+l*(p+1)) := by
  change width (PulseSparse.Table p (4*κ) m) +
    (width (PulseRoute.Source p 0 k) + width (PulseRoute.Source p 0 l)) = _
  rw [width_function,Fintype.card_fin,width_product,SortedJoin.width_word,SortedJoin.width_word,
    PulseRoute.source_width,PulseRoute.source_width,add_zero]

theorem raw_width (p m k l κ τ : ℕ) :
    width (Raw p m k l κ τ) = τ+7 + width (Basis p m k l κ) := by
  rw [width_product,PulseSparsePlace.head_width,PulseSparse.raw_width,basis_width]
  unfold PulseSparse.rawWidth
  ring

def setupRate (p t κ τ : ℕ) :=
  192*4 + 3*(τ+7 + 2*(t*(p+1+4*κ)+((p+1)+(p+1))))

theorem setup_bound (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K) (p t κ τ : ℕ) :
    setupPrice p (t*K) k l κ τ ≤ K*setupRate p t κ τ := by
  have h₁ : 192*4 ≤ K*(192*4) := Nat.le_mul_of_pos_left _ hK
  have h₂ : τ+7 ≤ K*(τ+7) := Nat.le_mul_of_pos_left _ hK
  have h₃ := Nat.add_le_add (Nat.mul_le_mul_right (p+1) hk) (Nat.mul_le_mul_right (p+1) hl)
  rw [setupPrice,raw_width,basis_width]
  refine (Nat.add_le_add h₁ (Nat.mul_le_mul_left 3
    (Nat.add_le_add (Nat.add_le_add_left h₃ _) (Nat.add_le_add h₂ (Nat.add_le_add_left h₃ _))))).trans_eq ?_
  unfold setupRate
  ring

def Compared (A : Kernel p k l κ) : Prop :=
  ∃ (R : Type) (_ : Encoding R) (N : ℕ) (h : width R ≤ N) (D : Circuit N)
    (f : Dense p k l κ → R), Realizes A f h D

def Compiled (m K : ℕ) (A : Kernel p k l κ) (n : ℕ) : Prop :=
  Growth K A ∧ Compared A ∧ ∃ N, ∃ e : width (Basis p m k l κ) ≤ N, ∃ C : Circuit N,
    C.length ≤ n ∧ Represents m K A e C

theorem Compiled.mono {A : Kernel p k l κ} {n b : ℕ} (hc : Compiled m K A n) (hn : n ≤ b) :
    Compiled m K A b := by
  obtain ⟨ha,hb,N,e,C,ht,he⟩ := hc
  exact ⟨ha,hb,N,e,C,ht.trans hn,he⟩

def overhead (p d t T κ τ r : ℕ) := 2*setupRate p t κ τ + rate p d t T κ τ r

theorem compiled_first (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T)
    (h : rowWidth k (t*K) ((2*T)^2) κ τ ≤ M) (U : Circuit M) (c : Header τ) :
    Compiled (t*K) K (ordinary p l K h U c)
      (K*overhead p (Nat.clog 2 K) t T κ τ U.length) := by
  obtain ⟨D,_,hd⟩ := control U
  refine ⟨ordinary_growth _ _ _ _ _ _,⟨_,_,_,_,_,_,reference_first p l K h U D hd c⟩,?_⟩
  obtain ⟨N,e,C,hc,he,_⟩ := first_sparse hs hK ht hk hl hT h U
  obtain ⟨M',e',C',hc',he'⟩ := PulseSparsePlace.finish (setup p (t*K) k l κ c false) e C
  refine ⟨M',e',C',hc'.trans ?_,?_⟩
  · refine (Nat.add_le_add (Nat.mul_le_mul_left 2 (setup_bound hK hk hl _ _ _ _)) hc).trans_eq ?_
    unfold overhead
    ring
  · intro i j hi hj
    exact (entry_eq he' _ _).trans (raw_first he c i j hi hj)

theorem compiled_second (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T)
    (h : rowWidth l (t*K) ((2*T)^2) κ τ ≤ M) (U : Circuit M) (c : Header τ) :
    Compiled (t*K) K (other p k K h U c)
      (K*overhead p (Nat.clog 2 K) t T κ τ U.length) := by
  obtain ⟨D,_,hd⟩ := control U
  refine ⟨other_growth _ _ _ _ _ _,⟨_,_,_,_,_,_,reference_second p k K h U D hd c⟩,?_⟩
  obtain ⟨N,e,C,hc,he,_⟩ := second_sparse hs hK ht hk hl hT h U
  obtain ⟨M',e',C',hc',he'⟩ := PulseSparsePlace.finish (setup p (t*K) k l κ c true) e C
  refine ⟨M',e',C',hc'.trans ?_,?_⟩
  · refine (Nat.add_le_add (Nat.mul_le_mul_left 2 (setup_bound hK hk hl _ _ _ _)) hc).trans_eq ?_
    unfold overhead
    ring
  · intro i j hi hj
    exact (entry_eq he' _ _).trans (raw_second he c i j hi hj)

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Timed Ends
section

/-! # Preparing and erasing the design on the shared signed query register

The placement leaves the entire clock and all extra work wires in
place. Preparation, adjoint and their cost use the original binary
input sizes. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Timed
open Computability Model Control EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter.Request (Input parameters)
open Opening (seed width)
open PulseGrid (extend_length extend_action)
open PaddedPhysical (countPower)
open RationalPair (library)
open RawShuffle (space_ready room original perm)
variable {s k l L d j p m n w : ℕ} {W : Input → ℕ}

def registers (a : ℝ) (W : Input → ℕ) (x : Input) := width a x+W x

def setup (A C a : ℝ) (dual flip : Bool) (W : Input → ℕ) (x : Input) :
    Circuit (clock A C x + registers a W x) :=
  beside (clock A C) (Timed.extend W (RawShuffle.program a dual flip)) x

theorem uniform (A C a : ℝ) (dual flip : Bool) (hw : Fast W) :
    Generation.Uniform parameters (fun x => clock A C x+registers a W x)
      (setup A C a dual flip W) :=
  beside_uniform (clock_fast A C) (GridPrinter.fadd (Opening.fast_width a) hw)
    (extend_uniform hw (Opening.fast_width a) (RawShuffle.uniform a dual flip))

theorem inverse_uniform (A C a : ℝ) (dual flip : Bool) (hw : Fast W) :
    Generation.Uniform parameters (fun x => clock A C x+registers a W x)
      (fun x => dagger (setup A C a dual flip W x)) :=
  TMAdjoint.uniform_dagger (uniform A C a dual flip hw)

theorem base_uniform (A C a : ℝ) (dual flip : Bool) :
    Generation.Uniform parameters (fun x => clock A C x+width a x)
      (setup A C a dual flip (fun _ => 0)) ∧
    Generation.Uniform parameters (fun x => clock A C x+width a x)
      (fun x => dagger (setup A C a dual flip (fun _ => 0) x)) :=
  ⟨uniform A C a dual flip (fast_const 0),inverse_uniform A C a dual flip (fast_const 0)⟩

theorem length (A C a : ℝ) (dual flip : Bool) (W : Input → ℕ) (x : Input) :
    (setup A C a dual flip W x).length = (Opening.gates a dual flip x).length :=
  (place_length _ _).trans ((extend_length _ _).trans (RawShuffle.length _ _ _ _))

theorem split_inv (e : Layout n m p) (F : Circuit m) (ψ : Space n) (u : Bits p) :
    split e (run (dagger (place e F)) ψ) u = run (dagger F) (split e ψ u) := by
  rw [run_dagger,run_dagger]
  apply (LinearIsometryEquiv.eq_symm_apply _).mpr
  rw [← place_run,LinearIsometryEquiv.apply_symm_apply]

theorem placed (F : Circuit m) (x y : Space m) (h : run F x = y)
    (p w : ℕ) (u : Bits p) :
    let E := front p (m+w)
    let T := place E (PulseGrid.extendCircuit (Nat.le_add_right m w) F)
    let i := Nat.le_add_right m w
    (∀ ψ, split E ψ u = ReachPad i x → split E (run T ψ) u = ReachPad i y) ∧
    (∀ ψ, split E ψ u = ReachPad i y → split E (run (dagger T) ψ) u = ReachPad i x) := by
  intro E T i
  constructor
  · intro ψ hψ
    rw [place_run,hψ,extend_action,h]
  · intro ψ hψ
    rw [split_inv,hψ,run_dagger,LinearIsometryEquiv.symm_apply_eq,extend_action,h]

theorem prepare_reset (e : s = 2^HaarFinalParam.bits L countPower d)
    (hL : 240 ≤ L) (hj : j ≤ d) (A C a : ℝ) (dual flip : Bool)
    (W : Input → ℕ) (v : HaarPair.Space k l j d) :
    let x := (k,l,L,d,j)
    let D := library.sampler e hL a
    let h := hj.trans (space_ready e)
    let hv := pad k l (OriginalAlphabet.inside h) (space_ready e) v
    let i := Nat.le_add_right (width a x) (W x)
    let start := ReachPad i (ReachPad (room k l e h (Nat.le_add_right _ (seed a x))) (original v.val))
    let target := ReachPad i (PulseRoutePlace.transport (perm a x)
      (packets e (Hot.key e hL a) (seededData dual D (Opening.dressed h flip hv))))
    let T := setup A C a dual flip W x
    let E := front (clock A C x) (registers a W x)
    ∀ u, (∀ ψ, split E ψ u = start → split E (run T ψ) u = target) ∧
      (∀ ψ, split E ψ u = target → split E (run (dagger T) ψ) u = start) := by
  intro x D h hv i start target T E u
  exact placed (RawShuffle.program a dual flip x) _ _
    (RawShuffle.prepare_reset e hL hj a dual flip v).1 (clock A C x) (W x) u

end FourierSchur.OriginalAlphabet.Retained.Timed

end
end

-- Original Alphabet Schedule Word
section

/-! # A computable signed clock with the physical one-ulp bound

The floor of a general real is not used by the machine. It rounds a
sufficiently accurate rational and clips at the two physical endpoints.
The stored value is exactly fixed by the existing digital clock map. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Clock
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryBinary A2TM SmallEraseTM
open PulseCompact (clock clockWord)
variable {α : Type} [Data α] {n : α → ℕ} {z : α → ℤ} {t : α → ℝ}

def limit (n : ℕ) (z : ℤ) := min (max (-((2:ℤ)^n)) z) ((2:ℤ)^n)

theorem limit_fast (hn : Small n) (hz : Fast z) :
    Fast (fun x => limit (n x) (z x)) := by
  have h : Fast (fun x => (2:ℤ)^(n x)) := by simpa using nat_cast.comp (A2TMSqrt.power hn)
  have hh := int_neg.comp h
  have hm := A2TM.choose (p:=fun x => -(2:ℤ)^n x ≤ z x)
    (int_le.comp (hh.pair hz)) hz hh
  simp only [limit,min_def,max_def]
  exact A2TM.choose (int_le.comp (hm.pair h)) hm h

theorem limit_range (n : ℕ) (z : ℤ) : |limit n z| ≤ 2^n := by
  rw [limit,abs_le]
  have hp : (0:ℤ) ≤ 2^n := by positivity
  exact ⟨le_min (le_max_left _ _) (by omega),min_le_right _ _⟩

theorem limit_accurate {n : ℕ} {t : ℝ} {z : ℤ} (ht : |t| ≤ 1)
    (hz : AccurateReal t z n) : AccurateReal t (limit n z) n := by
  have hs : |t*2^n| ≤ 2^n := by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^n)]
    exact mul_le_of_le_one_left (by positivity) ht
  rw [AccurateReal,abs_le] at hz ⊢
  rw [abs_le] at hs
  unfold limit
  rw [Int.cast_min,Int.cast_max,Int.cast_neg,Int.cast_pow,Int.cast_ofNat]
  constructor
  · rw [le_sub_comm,sub_neg_eq_add]
    exact min_le_of_left_le (max_le (by linarith) (by linarith))
  rw [sub_le_comm]
  exact le_min (le_max_of_le_right (by linarith)) (by linarith)

def read (n : ℕ) (z : ℤ) := (z:ℝ)/2^n

theorem word (n : ℕ) (z : ℤ) : clockWord n (read n z) = BitVec.ofInt (n+2) z := by
  rw [clockWord,read,div_mul_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0),Int.floor_intCast]

theorem fixed {n : ℕ} {z : ℤ} (h : |z| ≤ 2^n) :
    |read n z| ≤ 1 ∧ clock n (read n z) = read n z := by
  have hz : |z| < (2:ℤ)^(n+2-1) := h.trans_lt (pow_lt_pow_right₀ (by norm_num) (by omega))
  refine ⟨?_,?_⟩
  · rw [read,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^n),div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast h
  rw [clock,word,ElementaryBits.exact_cast (by omega) hz]
  rfl

theorem machine (hn : Small n) (ht : Printable t) :
    ∃ v : α → ℤ, Fast v ∧ ∀ x,
      |v x| ≤ 2^(n x) ∧ (|t x| ≤ 1 → |read (n x) (v x) - t x| ≤ ((2:ℝ)^n x)⁻¹) := by
  obtain ⟨z,hz,he⟩ := ht.numerators hn
  refine ⟨_,limit_fast hn hz,fun x => ⟨limit_range _ _,fun h => ?_⟩⟩
  rw [abs_sub_comm,read,← one_div]
  exact (accurateReal_iff _ _ _).mp (limit_accurate h (he x))

end FourierSchur.OriginalAlphabet.PulseAddress.Clock

end
end

-- Original Alphabet Outer Grid
section

/-! # Decoding the additional two-generator contraction sequence

This is the outer linear G.1 word in the original alphabet reduction.
Its exponents, seed length and sample step differ from those of the
inner quartic word. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Outer
open GridSymbol
open FourierSchur.Pulse
variable {i J L : ℕ}

def zeta (L : ℕ) := ((L:ℝ)^(gridExponent 5))⁻¹
def iterations (L : ℕ) := 2*(L^2 * L^(gridExponent 5))^2
def vertex (L j : ℕ) := scale L (j+1) (zeta L)
def size (J : ℕ) := J*2
def block (J : ℕ) := size J + size J
def total (L : ℕ) := (2*L-1)*block (iterations L)

theorem iterations_eq (L : ℕ) : steps L 1 (zeta L) = iterations L := by
  unfold steps zeta iterations
  rw [div_inv_eq_mul]
  exact (congrArg (fun z : ℝ => ⌈z⌉₊) (by push_cast; rfl :
    2*((L:ℝ)^2 * (L:ℝ)^(gridExponent 5))^(1+1) =
      ((2*(L^2 * L^(gridExponent 5))^2 : ℕ):ℝ))).trans (Nat.ceil_natCast _)

def arg (e : Bool) (m : ℕ) (w : ℝ) := max (-1) ((if e then 1 else 0) -
  (m+1:ℝ)*w*(1+w))

def amplitude (L : ℕ) (e : Bool) (m : ℕ) (w : ℝ) :=
  (1+w)*w*GridCutoff.g L (arg e m w)*(1/2)

def seed (L : ℕ) := linearSeed (GridCutoff.g L)
  (QueryPulse.signal profiles amplitudes) (indices 2)
def seeds (L : ℕ) (e : Bool) (w : ℝ) (m : ℕ) : Word (Fin 2) :=
  [(0,amplitude L e m w),(1,amplitude L e m w)]
def segment (L J : ℕ) (w : ℝ) (e : Bool) : Word (Fin 2) :=
  gridWord (seed L) J 1 0 (if e then 1 else 0) w

theorem segment_eq (L J : ℕ) (w : ℝ) (e : Bool) :
    segment L J w e = (List.range J).flatMap (seeds L e w) := by
  have hi : indices 2 = [0,1] := by rfl
  simp only [segment,gridWord,add_zero,div_one,pow_one,
    seed,linearSeed,QueryPulse.signal,profiles,amplitudes,QueryCoefficients.value,hi,
    List.map_cons,List.map_nil,mul_one]
  rfl

theorem seeds_len (L : ℕ) (e : Bool) (w : ℝ) (m : ℕ) :
    (seeds L e w m).length = 2 := rfl

theorem segment_len (L J : ℕ) (w : ℝ) (e : Bool) :
    (segment L J w e).length = size J := by
  rw [segment_eq,row_size _ (seeds_len L e w)]
  rfl

def label (b : Bool) : Fin 2 := if b then 1 else 0
def side (j : ℕ) := decide (j%2=1)

theorem segment_at (L : ℕ) (w : ℝ) (e : Bool) (hi : i < size J) :
    (segment L J w e)[i]? = some (label (side i),amplitude L e (i/2) w) := by
  rw [segment_eq,row_at _ (seeds_len L e w) hi]
  have h : i%2 < 2 := Nat.mod_lt _ (by decide)
  unfold side
  rcases (show i%2=0 ∨ i%2=1 by omega) with he|he <;> rw [he] <;> rfl

def roundWord (L j : ℕ) :=
  let G := segment L (iterations L) (vertex L j)
  G (startsAtOne j) ++ reverseWord (G (!startsAtOne j))

theorem expansion (L : ℕ) (y : ℝ) :
    program L y = DuhamelTangent.scaled y
      ((List.range (2*L-1)).flatMap (roundWord L)).reverse := by
  change DuhamelTangent.scaled y (pulseWord (seed L) L 1 0 (zeta L)).reverse = _
  rw [pulseWord,iterations_eq]
  apply congrArg (fun f => DuhamelTangent.scaled y ((List.range (2*L-1)).flatMap f).reverse)
  funext j
  dsimp only
  by_cases h : (j+1)%2 = 0
  · rw [if_pos h,ratioWord,reverse_append,reverse_twice]
    simp only [roundWord,startsAtOne,decide_eq_true h,Bool.not_true,Bool.not_false]
    rfl
  · rw [if_neg h,ratioWord]
    simp only [roundWord,startsAtOne,decide_eq_false h,Bool.not_false,Bool.not_true]
    rfl

theorem round_len (L j : ℕ) : (roundWord L j).length = block (iterations L) := by
  rw [roundWord,List.length_append,reversed_size,segment_len,segment_len]
  rfl

theorem count (L : ℕ) (y : ℝ) : (program L y).length = total L := by
  rw [expansion,DuhamelTangent.scaled,List.length_map,List.length_reverse,
    row_size _ (round_len L)]
  rfl

end FourierSchur.OriginalAlphabet.PulseAddress.Outer

end
end

-- Pulse Sparse Bridge Error
section

/-!
# Charging the mass that lies outside a moving capacity cut

This estimate applies to any intermediate dense targets. They need
not lie in the subspace of modes reachable by the discrete gates.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseCompact (defect)
variable {p m k l K κ N M r : ℕ} {A : Kernel p k l κ}
variable {e : width (Basis p m k l κ) ≤ N} {C : Circuit N}

theorem Compared.square (hc : Compared A) (x y : Vec p k l κ) :
    gap A x y ^ 2 = ‖y‖^2 - 2 * (⟪y,act A x⟫_ℂ).re + ‖x‖^2 := by
  obtain ⟨R,_,N,h,D,f,hd⟩ := hc
  rw [← hd.error,dense_square hd.1 h D A hd.2]

theorem Compared.left (hc : Compared A) (z x y : Vec p k l κ) :
    gap A z y ≤ ‖z-x‖ + gap A x y := by
  obtain ⟨R,_,N,h,D,f,hd⟩ := hc
  rw [← hd.error,← hd.error]
  have he : defect D h (amplitudes f z) (amplitudes f y) =
      run D (ReachPad h (amplitudes f (z-x))) + defect D h (amplitudes f x) (amplitudes f y) := by
    simp only [amplitudes_sub,defect,map_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans_eq (by
    rw [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,amplitudes_norm hd.1])

def tail (r : ℕ) (x : Vec p k l κ) := ‖x-project r x‖

theorem decompose (r : ℕ) (x : Vec p k l κ) :
    ‖project r x‖^2 + tail r x ^ 2 = ‖x‖^2 := by
  have h := capacity_loss r x
  rwa [storeVec,encode_norm_sq (project_small _ _)] at h

theorem step_charge (hc : Represents m K A e C) (ha : Growth K A) (hb : Compared A)
    (hr : r+K ≤ m) (x y : Vec p k l κ) :
    ‖defect C e (encode m (project r x)) (encode m (project (r+K) y))‖^2 + tail (r+K) y ^ 2 ≤
      (tail r x + gap A x y)^2 := by
  have h := hb.left (project r x) x y
  rw [norm_sub_rev] at h
  have hn : 0 ≤ gap A (project r x) y := Real.sqrt_nonneg _
  refine le_trans ?_ (pow_le_pow_left₀ hn h 2)
  rw [error_square hc (project_small _ _) hr ((project_small _ _).mono hr),
    project_inner y (act_small ha (project_small _ _)),hb.square]
  linarith only [decompose (r+K) y]

theorem budget_step {n D d L t s a : ℝ}
    (hn : 0 ≤ n) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (htL : t ≤ L) (hD : D^2 ≤ n * (L^2 - t^2))
    (h : d^2 + s^2 ≤ (t+a)^2) :
    s ≤ L+a ∧ (D+d)^2 ≤ (n+1) * ((L+a)^2 - s^2) := by
  have ht' : s ≤ t+a := by
    nlinarith only [ht,ha,h,sq_nonneg d]
  have hL : 0 ≤ L^2 - t^2 := sub_nonneg.mpr (pow_le_pow_left₀ ht htL 2)
  have hq : 2*D*d ≤ (L^2-t^2) + n*d^2 := by
    have hu : 0 ≤ (L^2 - t^2) + n*d^2 := add_nonneg hL (mul_nonneg hn (sq_nonneg _))
    have hv : (2*D*d)^2 ≤ ((L^2-t^2)+n*d^2)^2 := by
      nlinarith only [sq_nonneg ((L^2-t^2)-n*d^2),mul_le_mul_of_nonneg_right hD (sq_nonneg d)]
    exact le_trans (le_abs_self _) (by
      rw [← abs_of_nonneg hu]
      exact sq_le_sq.mp hv)
  have hp : L^2 - t^2 + d^2 ≤ (L+a)^2 - s^2 := by
    nlinarith only [h,mul_le_mul_of_nonneg_right htL ha]
  refine ⟨ht'.trans (add_le_add_left htL _),?_⟩
  exact le_trans (by nlinarith only [hD,hq])
    (mul_le_mul_of_nonneg_left hp (by linarith only [hn] : 0 ≤ n+1))

theorem merge (a : ℕ) {h : a ≤ N} {j : a ≤ M} (U : Circuit N) (V : Circuit M) :
    ∃ W : Circuit (max N M), W.length = U.length + V.length ∧
      ∀ x y z : Space a,
        ‖defect W (h.trans (le_max_left N M)) x z‖ ≤ ‖defect U h x y‖ + ‖defect V j y z‖ := by
  have hN : N ≤ max N M := le_max_left _ _
  have hM : M ≤ max N M := le_max_right _ _
  obtain ⟨P,hP,eP⟩ := ReachPad_place hN U
  obtain ⟨Q,hQ,eQ⟩ := ReachPad_place hM V
  refine ⟨P++Q,by rw [List.length_append,hP,hQ],fun x y z => ?_⟩
  unfold defect
  rw [run_append,← dist_eq_norm]
  refine (dist_triangle _ (run Q (ReachPad (j.trans hM) y)) _).trans (add_le_add ?_ ?_)
  · rw [dist_eq_norm,← map_sub,LinearIsometryEquiv.norm_map,← ReachPad_comp h hN,eP,
      ← ReachPad_comp h hN,← map_sub,LinearIsometry.norm_map]
  · rw [dist_eq_norm,← ReachPad_comp j hM,eQ,← ReachPad_comp j hM,← map_sub,LinearIsometry.norm_map]

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Timed Circuit
section

/-! # One opening, an entire signed time table and one closing

The query width and the size of every control field are shared by the
three printed lists. Only the two outer lists contain the preparation
and uncomputation, even when a sign bit is read twice. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Timed
open Computability Model Control EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter.Request (Input parameters tag)
open Printer (binary unit)
open PaddedPhysical (countPower)
open RationalPair (library)
open RawShuffle (space_ready room original perm)
variable {s k l L d j n p : ℕ} {A C a : ℝ} {dual flip : Bool} {W : Input → ℕ}

def wrap (A C a : ℝ) (dual flip : Bool) (W : Input → ℕ)
    (U : ∀ x, Circuit (clock A C x+registers a W x)) (x : Input) :=
  setup A C a dual flip W x ++ U x ++ dagger (setup A C a dual flip W x)

theorem wrap_uniform {U : ∀ x, Circuit (clock A C x+registers a W x)}
    (dual flip : Bool) (hw : Fast W)
    (hu : Generation.Uniform parameters _ U) :
    Generation.Uniform parameters _ (wrap A C a dual flip W U) :=
  TMAdjoint.uniform_append (TMAdjoint.uniform_append (uniform A C a dual flip hw) hu)
    (inverse_uniform A C a dual flip hw)

abbrev Row (A C : ℝ) := Twos.Item (precision A C)
abbrev Local (A C a : ℝ) (W : Input → ℕ) :=
  ∀ z : Row A C, Circuit (registers a W z.1+1)

def gates (A C a : ℝ) (dual flip : Bool) (W : Input → ℕ) (D : Local A C a W) :=
  wrap A C a dual flip W (Twos.table (p:=precision A C) (N:=registers a W) D)

variable {D : Local A C a W}

theorem generated (dual flip : Bool) (hw : Fast W)
    (hd : Generation.Uniform (binary (unit tag (Twos.count (precision A C)))) _ D)
    (hpos : ∀ i, 0 < (D i).length) :
    Generation.Uniform parameters _ (gates A C a dual flip W D) :=
  wrap_uniform dual flip hw
    (rows_uniform (N:=registers a W) (precision_fast A C) hd hpos)

theorem inverse_generated (dual flip : Bool) (hw : Fast W)
    (hd : Generation.Uniform (binary (unit tag (Twos.count (precision A C)))) _ D)
    (hpos : ∀ i, 0 < (D i).length) :
    Generation.Uniform parameters _ (fun x => dagger (gates A C a dual flip W D x)) :=
  TMAdjoint.uniform_dagger (generated dual flip hw hd hpos)

theorem cost (dual flip : Bool) (x : Input) (B : ℕ) (hb : 1 ≤ Opening.b x)
    (hc : ∀ i, (D ⟨x,i⟩).length ≤ B) :
    (gates A C a dual flip W D x).length ≤
      2*((if flip then parityCost x.1 (Opening.b x) else 0) +
        VacuumGrid.walkPrice x.1 x.2.1 x.2.2.1 x.2.2.2.1 a) +
      (precision A C x+3)*B := by
  have ht := Twos.cost (p:=precision A C) (N:=registers a W) (C:=D) x B hc
  have he := Opening.charge a dual flip x hb
  unfold gates wrap
  erw [append_cost,append_cost,dagger_cost,length]
  have h := Nat.add_le_add (Nat.add_le_add he ht) he
  refine h.trans_eq ?_
  omega

def encoded (e : s = 2^HaarFinalParam.bits L countPower d) (hL : 240 ≤ L)
    (hj : j ≤ d) (a : ℝ) (dual flip : Bool) (v : State k l j d) :
    Space (Opening.width a (k,l,L,d,j)) :=
  let h := hj.trans (space_ready e)
  let hv := pad k l (OriginalAlphabet.inside h) (space_ready e) v
  PulseRoutePlace.transport (perm a (k,l,L,d,j))
    (packets e (Hot.key e hL a)
      (seededData dual (library.sampler e hL a) (Opening.dressed h flip hv)))

theorem split_error (E : Layout (p+n) n p) (F : Circuit n) (U : Circuit (p+n))
    (ψ : Space (p+n)) (t : Bits p) (y : Space n) :
    ‖split E (run (place E F ++ U ++ dagger (place E F)) ψ) t - y‖ =
      ‖split E (run U (run (place E F) ψ)) t - run F y‖ := by
  rw [run_append,run_append,split_inv,PulseGrid.adjoint_error,norm_sub_rev]

theorem raw_error (e : s = 2^HaarFinalParam.bits L countPower d)
    (hL : 240 ≤ L) (hj : j ≤ d) (A C a : ℝ) (dual flip : Bool) (W : Input → ℕ)
    (U : ∀ x, Circuit (clock A C x+registers a W x)) (v : State k l j d) :
    let x := (k,l,L,d,j)
    let h := hj.trans (space_ready e)
    let i : Opening.width a x ≤ registers a W x := Nat.le_add_right _ _
    let hw := room k l e h (Nat.le_add_right _ (Opening.seed a x))
    let E := front (clock A C x) (registers a W x)
    ∀ ψ t, ‖split E (run (wrap A C a dual flip W U x) ψ) t -
      ReachPad (hw.trans i) (original v.val)‖ =
      ‖split E (run (U x) (run (setup A C a dual flip W x) ψ)) t -
        ReachPad i (encoded e hL hj a dual flip v)‖ := by
  intro x h i hw E ψ t
  let F := RawShuffle.program a dual flip x
  have hv : run F (ReachPad hw (original v.val)) = encoded e hL hj a dual flip v :=
    (RawShuffle.prepare_reset e hL hj a dual flip v).1
  refine (split_error E (PulseGrid.extendCircuit i F) (U x) ψ t
    (ReachPad (hw.trans i) (original v.val))).trans ?_
  erw [← ReachPad_comp hw i,PulseGrid.extend_action,hv]
  rfl

end FourierSchur.OriginalAlphabet.Retained.Timed

end
end

-- Original Alphabet Schedule Clock
section

/-! # A complete signed pulse clock and its inverse, including physical precision -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Clock
open Model A2TM EffectiveLibraryBits SmallEraseTM
open PulseCompact (clock clockWord)
open NandCompiler (ket zeros)

def Prepared (n : ℕ) (t : ℝ) (C : Circuit (n+2)) : Prop :=
  n+2 ≤ C.length ∧ C.length ≤ 2*(n+2) ∧
  ∃ s : ℝ, |s| ≤ 1 ∧ clock n s = s ∧
    (|t| ≤ 1 → |s-t| ≤ ((2:ℝ)^n)⁻¹) ∧
    run C (ket (zeros (n+2))) = ket (BitCircuit.code (clockWord n s)) ∧
    run (dagger C) (ket (BitCircuit.code (clockWord n s))) = ket (zeros (n+2))

theorem ready {n : ℕ} {v : ℤ} {t : ℝ} (hr : |v| ≤ 2^n)
    (he : |t| ≤ 1 → |read n v - t| ≤ ((2:ℝ)^n)⁻¹) :
    Prepared n t (load (n+2) v) := by
  have hs := length (BitCircuit.code (BitVec.ofInt (n+2) v))
  refine ⟨hs.1,hs.2,read n v,(fixed hr).1,(fixed hr).2,he,?_⟩
  rw [word]
  exact prepare _

theorem generate {L : ℕ → ℕ} {n : Aux → ℕ} {t : Aux → ℝ}
    (hl : Fast L) (hn : Small n) (ht : Printable t) (h : ∀ z, L z ≤ n (feed L z)) :
    ∃ C : ∀ z, Circuit (n (feed L z)+2),
      Generation.Uniform parameters _ C ∧
      Generation.Uniform parameters _ (fun z => dagger (C z)) ∧
      ∀ z, Prepared (n (feed L z)) (t (feed L z)) (C z) := by
  obtain ⟨v,hv,he⟩ := machine hn ht
  have hu := uniform hl (hn.add (Small.const 2)) hv
    (fun z => (h z).trans (Nat.le_add_right _ _))
  exact ⟨_,hu,TMAdjoint.uniform_dagger hu,fun z => ready (he _).1 (he _).2⟩

end FourierSchur.OriginalAlphabet.PulseAddress.Clock

end
end

-- Original Alphabet Outer Decode
section

/-! # Chronological addressing of all padded contractions, including every repeated word -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Outer
open FourierSchur.Pulse
variable {i j L n : ℕ}

abbrev Code := ℕ × ℕ × Bool × Bool × Bool

def item (J j i : ℕ) : Code :=
  let r := reverseIndex (size J) i
  (j,r/2,endpoint (startsAtOne j) (size J) i,returning (size J) i,side r)

def decode (L i : ℕ) : Code :=
  let z := total L-1-i
  let J := iterations L
  item J (z/block J) (z%block J)

def amp (L : ℕ) (x : Code) := amplitude L x.2.2.1 x.2.1 (vertex L x.1)
def factor (L : ℕ) (x : Code) := if x.2.2.2.1 then -(amp L x) else amp L x
def pair (L : ℕ) (x : Code) := (label x.2.2.2.2, factor L x)

theorem factor_eq (L : ℕ) (x : Code) :
    pair L x = reflect x.2.2.2.1 (label x.2.2.2.2, amp L x) := by
  unfold pair factor reflect
  split <;> rfl

theorem round_at (L j : ℕ) (hi : i < block (iterations L)) :
    (roundWord L j)[i]? = some (pair L (item (iterations L) j i)) := by
  have ht : reverseIndex (size (iterations L)) i < size (iterations L) := reflected_lt hi
  unfold roundWord
  rw [paired _ (segment_len _ _ _) _ hi,segment_at _ _ _ ht,factor_eq]
  rfl

theorem program_at (y : ℝ) (hi : i < total L) :
    (program L y)[i]? =
      some (label (decode L i).2.2.2.2, factor L (decode L i)*y) := by
  let P := (List.range (2*L-1)).flatMap (roundWord L)
  have hp : P.length = total L := row_size _ (round_len L) _
  have hr : i < P.reverse.length := by rw [List.length_reverse,hp]; exact hi
  have hz : total L-1-i < total L := by omega
  have hb := right_pos (a:=2*L-1) (b:=block (iterations L)) hi
  have hr' : P.reverse[i]? = P[P.length-1-i]? := by
    rw [List.getElem?_eq_getElem hr,List.getElem_reverse,
      List.getElem?_eq_getElem (by omega : P.length-1-i < P.length)]
  rw [expansion,DuhamelTangent.scaled,List.getElem?_map,hr',hp]
  unfold P
  rw [row_at _ (round_len L) hz, round_at _ _ (Nat.mod_lt _ hb)]
  rfl

theorem copies_eq (u : Word (Fin 2)) (n : ℕ) :
    copies u n = (List.range n).flatMap (fun _ => u) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,ih,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]

def length (L : ℕ) (A C : ℝ) := rounds L A C * total L
def slot (L i : ℕ) := decode L (i%total L)
def time (L : ℕ) (A C y : ℝ) (i : ℕ) := factor L (slot L i)*(y/rounds L A C)
def switch (L i : ℕ) := (slot L i).2.2.2.2

theorem length_eq (L : ℕ) (A C y : ℝ) : (sequence L A C y).length = length L A C := by
  rw [sequence,copies_length,count]
  rfl

theorem sequence_at (A C y : ℝ) (hi : i < length L A C) :
    (sequence L A C y)[i]? = some (label (switch L i),time L A C y i) := by
  rw [sequence,copies_eq,row_at _ (fun _ => count L (y/rounds L A C)) hi]
  exact program_at _ (Nat.mod_lt _ (right_pos (a:=rounds L A C) (b:=total L) hi))

theorem amplitude_nonneg (L : ℕ) (x : Code) : 0 ≤ amp L x := by
  have hw : 0 ≤ vertex L x.1 := by
    unfold vertex zeta scale
    positivity
  unfold amp amplitude
  have : 0 ≤ GridCutoff.g L (arg x.2.2.1 x.2.1 (vertex L x.1)) := GridCutoff.nonneg _ _
  positivity

end FourierSchur.OriginalAlphabet.PulseAddress.Outer

end
end

-- Pulse Sparse Bridge Path
section

/-!
# A single physical circuit for every dense trajectory

At step i the comparison uses capacity r+iK where r is the initial
reserve. Both the common circuit and its gate count are independent of
the chosen amplitudes and intermediate targets.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseCompact (defect)
open Finset
variable {p m k l K κ N r t : ℕ}

def costAlong (A : ℕ → Kernel p k l κ) (x : ℕ → Vec p k l κ) (t : ℕ) :=
  ∑ i ∈ range t, gap (A i) (x i) (x (i+1))

theorem cost_succ (A : ℕ → Kernel p k l κ) (x : ℕ → Vec p k l κ) (t : ℕ) :
    costAlong A x (t+1) = costAlong A x t + gap (A t) (x t) (x (t+1)) :=
  sum_range_succ _ _

theorem cost_nonneg (A : ℕ → Kernel p k l κ) (x : ℕ → Vec p k l κ) (t : ℕ) :
    0 ≤ costAlong A x t :=
  sum_nonneg (fun _ _ => Real.sqrt_nonneg _)

def Track (r K t : ℕ) (A : ℕ → Kernel p k l κ)
    (e : width (Basis p m k l κ) ≤ N) (C : Circuit N) : Prop :=
  ∀ x : ℕ → Vec p k l κ, Small r (x 0) →
    (tail (r+t*K) (x t) ≤ costAlong A x t ∧
      ‖defect C e (encode m (x 0)) (encode m (project (r+t*K) (x t)))‖^2 ≤
        (t:ℝ) * (costAlong A x t ^ 2 - tail (r+t*K) (x t) ^ 2)) ∧
    ((∀ i, i ≤ t → Small (r+i*K) (x i)) →
      ‖defect C e (encode m (x 0)) (encode m (x t))‖ ≤ costAlong A x t)

theorem track_base (m r K : ℕ) (A : ℕ → Kernel p k l κ) :
    Track r K 0 A (le_refl (width (Basis p m k l κ))) [] := by
  intro x hx
  simp only [costAlong,range_zero,sum_empty,zero_mul,add_zero,tail,project_eq hx,
    defect,sub_self,norm_zero,Nat.cast_zero]
  change (_ ∧ ‖ReachPad (le_refl _) (encode m (x 0)) - ReachPad (le_refl _) (encode m (x 0))‖^2 ≤ _) ∧
    (_ → ‖ReachPad (le_refl _) (encode m (x 0)) - ReachPad (le_refl _) (encode m (x 0))‖ ≤ _)
  simp

theorem trajectory (r K t m : ℕ) (A : ℕ → Kernel p k l κ) (n : ℕ → ℕ)
    (hm : r + t*K ≤ m) (hc : ∀ i < t, Compiled m K (A i) (n i)) :
    ∃ N, ∃ e : width (Basis p m k l κ) ≤ N, ∃ C : Circuit N,
      C.length ≤ ∑ i ∈ range t, n i ∧ Track r K t A e C := by
  induction t with
  | zero => exact ⟨_,_,[],by simp,track_base m r K A⟩
  | succ t ih =>
    have hs : r + (t+1)*K = r + t*K + K := by rw [Nat.succ_mul,add_assoc]
    rw [hs] at hm
    obtain ⟨N,e,C,hn,hi⟩ := ih ((Nat.le_add_right _ _).trans hm)
      (fun i h => hc i (Nat.lt_succ_of_lt h))
    obtain ⟨ha,hb,M,f,D,hd,he⟩ := hc t (Nat.lt_succ_self _)
    obtain ⟨W,hw,hW⟩ := merge _ (h:=e) (j:=f) C D
    refine ⟨_,e.trans (le_max_left N M),W,?_,?_⟩
    · rw [hw,sum_range_succ]
      exact Nat.add_le_add hn hd
    intro x hx
    obtain ⟨⟨ht,hX⟩,hY⟩ := hi x hx
    rw [hs,cost_succ,Nat.cast_succ]
    constructor
    · have hq := step_charge he ha hb hm (x t) (x (t+1))
      obtain ⟨ht',hX'⟩ := budget_step (Nat.cast_nonneg t) (norm_nonneg _)
        (Real.sqrt_nonneg _) ht hX hq
      exact ⟨ht',(pow_le_pow_left₀ (norm_nonneg _) (hW _ _ _) 2).trans hX'⟩
    · intro hroute
      have h₁ := hY (fun i h => hroute i (Nat.le_succ_of_le h))
      have h₂ := transfer_error he (hroute t (Nat.le_succ _)) hm
        ((hroute (t+1) (le_refl _)).mono (hs.le.trans hm))
      exact (hW _ _ _).trans (add_le_add h₁ h₂.le)

theorem Track.projected {A : ℕ → Kernel p k l κ} {e : width (Basis p m k l κ) ≤ N}
    {C : Circuit N} (hc : Track r K t A e C) (x : ℕ → Vec p k l κ)
    (hx : Small r (x 0)) :
    ‖defect C e (encode m (x 0)) (encode m (project (r+t*K) (x t)))‖ ≤
      Real.sqrt t * costAlong A x t := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (cost_nonneg _ _ _))).mp
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact ((hc x hx).1.2).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (sq_nonneg _)) (Nat.cast_nonneg _))

theorem Track.endpoint {A : ℕ → Kernel p k l κ} {e : width (Basis p m k l κ) ≤ N}
    {C : Circuit N} (hc : Track r K t A e C) (x : ℕ → Vec p k l κ)
    (hx : Small r (x 0)) (hy : Small (r+t*K) (x t)) :
    ‖defect C e (encode m (x 0)) (encode m (x t))‖ ≤
      Real.sqrt t * costAlong A x t := by
  simpa only [project_eq hy] using hc.projected x hx

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Timed Evolution
section

/-! # Amplitude and reference error for the emitted gate list -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Timed
open Model Control PulseCompact
open PaddedPhysical (countPower)
open GridPrinter.Request (Input)
open PulseSlot.Signed (weights decode duration decoded)
open RawShuffle (original space_ready letters room)
open scoped Classical Real
variable {s k l L d j : ℕ} {A C a δ : ℝ} {W : Input → ℕ} {D : Local A C a W}

theorem wireRoom (e : s = 2^HaarFinalParam.bits L countPower d) (hj : j ≤ d)
    (a : ℝ) (W : Input → ℕ) (k l : ℕ) :
    letters k l j ≤ registers a W (k,l,L,d,j) :=
  (room k l e (hj.trans (space_ready e))
    (Nat.le_add_right _ (Opening.seed a (k,l,L,d,j)))).trans (Nat.le_add_right _ _)

def initial (v : State k l j d) := original v.val

theorem result (dual : Bool) (t : ℝ) (v : State k l j d) :
    initial (evolution k l j d dual t v) =
      original (QueryPrecision.evolution (fullHamiltonian k l j dual) d t v.val) :=
  congrArg (PulseRoutePlace.transport (RawShuffle.sequenced k l j)) (evolution_raw dual t v)

abbrev Family (A C a : ℝ) (W : Input → ℕ) :=
  ∀ z : Row A C, Circuit (registers a W z.1)

def localError (e : s = 2^HaarFinalParam.bits L countPower d)
    (hL : 240 ≤ L) (hj : j ≤ d) (k l : ℕ) (dual flip : Bool)
    (V : Family A C a W) (δ : ℝ) : Prop :=
  let x := (k,l,L,d,j)
  let hw : Opening.width a x ≤ registers a W x := Nat.le_add_right _ _
  let f := fun v : State k l j d => encoded e hL hj a dual flip v
  ∀ i v, ‖defect (V ⟨x,i⟩) hw (f v)
    (f (evolution k l j d dual (weights (precision A C x) i) v))‖ ≤ ‖v‖ * δ

theorem accumulated (e : s = 2^HaarFinalParam.bits L countPower d)
    (hL : 240 ≤ L) (hj : j ≤ d) (dual flip : Bool) (V : Family A C a W)
    (h : Printer.Operates (N:=registers a W) D (fun z => run (V z)))
    (hδ : 0 ≤ δ) (he : localError e hL hj k l dual flip V δ) :
    let x := (k,l,L,d,j)
    let E := front (clock A C x) (registers a W x)
    let hw := wireRoom e hj a W k l
    ∀ t (v : State k l j d) ψ, split E ψ t = ReachPad hw (initial v) →
    ‖split E (run (gates A C a dual flip W D x) ψ) t -
      ReachPad hw (initial (evolution k l j d dual (decode (precision A C x) t) v))‖ ≤
        ‖v‖ * (((precision A C x+3:ℕ):ℝ)*δ) := by
  intro x E hw t v ψ hψ
  let i : Opening.width a x ≤ registers a W x := Nat.le_add_right _ _
  let f := fun v : State k l j d => encoded e hL hj a dual flip v
  have hp : split E (run (setup A C a dual flip W x) ψ) t = ReachPad i (f v) := by
    apply (prepare_reset e hL hj A C a dual flip W v t).1
    erw [ReachPad_comp]
    exact hψ
  have ht := Twos.bound (p:=precision A C) (N:=registers a W) V h x f i
    (fun t v => evolution k l j d dual t v)
    (evolution_zero dual) (evolution_add dual) (evolution_norm dual) hδ he
    t v (run (setup A C a dual flip W x) ψ) hp
  exact (raw_error e hL hj A C a dual flip W (Twos.table (p:=precision A C)
    (N:=registers a W) D) (evolution k l j d dual (decode (precision A C x) t) v) ψ t).trans_le ht

theorem query (e : s = 2^HaarFinalParam.bits L countPower d)
    (hL : 240 ≤ L) (hj : j ≤ d) (dual flip : Bool) (V : Family A C a W)
    (h : Printer.Operates (N:=registers a W) D (fun z => run (V z)))
    (hp : coefficient A C + 1 ≤ L)
    (he : localError e hL hj k l dual flip V (Real.exp (-(A+1)*L))) :
    let x := (k,l,L,d,j)
    let E := front (clock A C x) (registers a W x)
    let hw := wireRoom e hj a W k l
    ∀ t (v : State k l j d) ψ, (v ≠ 0 → |PulseSlot.Signed.duration (precision A C x) t| ≤ 1) →
      split E ψ t = ReachPad hw (initial v) →
      ‖split E (run (gates A C a dual flip W D x) ψ) t -
        ReachPad hw (initial (evolution k l j d dual (PulseSlot.Signed.duration (precision A C x) t) v))‖ ≤
        ‖v‖ * Real.exp (-A*L) := by
  intro x E hw t v ψ hu hψ
  have hq := accumulated e hL hj dual flip V h (Real.exp_pos _).le he t v ψ hψ
  have hs := precision_le (x:=x) (A:=A) (C:=C) (show 1 ≤ L by omega) hp
  have hb := hq.trans (mul_le_mul_of_nonneg_left (PulseSlot.Signed.digits hL hs A) (norm_nonneg v))
  by_cases hz : v = 0
  · simpa only [hz,map_zero] using hb
  erw [PulseSlot.Signed.decoded t (hu hz)] at hb
  exact hb

end FourierSchur.OriginalAlphabet.Retained.Timed

end
end

-- Original Alphabet Schedule Tensor
section

/-! # The charged physical clock in the tensor evolution estimate

This version consumes the actual output of the time loader. No exact
comparison with the real floor map at a discontinuity is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Clock
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse PulseCoordinate PulseCompact
open NandCompiler (ket zeros)
open scoped Classical Matrix Matrix.Norms.L2Operator
variable {g r b n q τ : ℕ} {s t : ℝ}

theorem tensor_bound (p : Pulse g r) (a : Fin g) (u : Point g r)
    (he : |s-t| ≤ ((2:ℝ)^τ)⁻¹) (hn : n ≤ b^2) (hz : u ∉ bad p (q/2))
    (v : V n (2*r)) :
    ‖applyTensor n p a s u v - applyTensor n p a t u v‖ ≤
      ‖v‖ * ((b:ℝ)^2 * (((2:ℝ)^τ)⁻¹ * (q/2))) := by
  have hU (x : ℝ) : ideal (p.which && p.dual) x (PulseCoordinate.block p a u) ∈
      unitary (Matrix (Fin (2*r)) (Fin (2*r)) ℂ) := by
    apply hamiltonian_unitary
    rw [IsSelfAdjoint,star_smul,star_trivial,show star _ = _ from
      signed_self (p.which && p.dual) (show IsSelfAdjoint (PulseCoordinate.block p a u) from block_self p a u)]
  have hB : ‖PulseCoordinate.block p a u‖ ≤ (q:ℝ)/2 := le_of_not_gt fun e => hz ⟨a,e⟩
  have hT : ‖tensor n p a s u - tensor n p a t u‖ ≤
      (b:ℝ)^2 * (((2:ℝ)^τ)⁻¹ * (q/2)) :=
    (tensor_error n (hU s) (hU t)).trans
      (mul_le_mul (by exact_mod_cast hn)
        ((time_change _ _ (block_self p a u) _ _).trans
          (mul_le_mul he hB (norm_nonneg _) (by positivity)))
        (norm_nonneg _) (by positivity))
  have hh := Matrix.l2_opNorm_mulVec (tensor n p a s u - tensor n p a t u) v
  rw [Matrix.sub_mulVec] at hh
  rw [mul_comm ‖v‖]
  exact hh.trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))

def Acts (τ : ℕ) (t : ℝ) (C : Circuit (τ+2)) : Prop :=
  ∃ s : ℝ, |s| ≤ 1 ∧ clock τ s = s ∧ |s-t| ≤ ((2:ℝ)^τ)⁻¹ ∧
    run C (ket (zeros (τ+2))) = ket (code (clockWord τ s)) ∧
    run (dagger C) (ket (code (clockWord τ s))) = ket (zeros (τ+2)) ∧
    ∀ (g r b n q : ℕ) (p : Pulse g r) (a : Fin g) (u : Point g r),
      n ≤ b^2 → u ∉ bad p (q/2) → ∀ v : V n (2*r),
        ‖applyTensor n p a (clock τ s) u v - applyTensor n p a t u v‖ ≤
          ‖v‖ * ((b:ℝ)^2 * (((2:ℝ)^τ)⁻¹ * (q/2)))

theorem acts {C : Circuit (τ+2)} (hc : Prepared τ t C) (ht : |t| ≤ 1) : Acts τ t C := by
  obtain ⟨_,_,s,hs,he,h₁,h₂,h₃⟩ := hc
  refine ⟨s,hs,he,h₁ ht,h₂,h₃,?_⟩
  intro g r b n q p a u hn hz v
  rw [he]
  exact tensor_bound p a u (h₁ ht) hn hz v

end FourierSchur.OriginalAlphabet.PulseAddress.Clock

end
end

-- Original Alphabet Outer TM
section

/-! # A machine for the outer angle factor and the parity-conjugation bit -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Outer
open EffectiveLibraryBits EffectiveLibraryBinary A2TM SmallEraseTM
open GridPrinter (fadd fmul)
open GridSymbol
open scoped Real
variable {α : Type} [Data α] {i j L J : α → ℕ}

theorem fast_iterations : Fast iterations := by
  have hi := fast_id (α:=ℕ)
  have h := fmul (WalkPrinter.power_fast hi (Small.const 2))
    (WalkPrinter.power_fast hi (Small.const (gridExponent 5)))
  exact fmul (fast_const 2) (WalkPrinter.power_fast h (Small.const 2))

theorem fast_size : Fast size := fmul (fast_id (α:=ℕ)) (fast_const 2)
theorem fast_block : Fast block := fadd fast_size fast_size
theorem fast_total : Fast total :=
  fmul (RawShuffle.difference (fmul (fast_const 2) (fast_id (α:=ℕ))) (fast_const 1))
    (fast_block.comp fast_iterations)

theorem fast_rounds (A C : ℝ) : Fast (fun L => rounds L A C) :=
  WalkPrinter.power_fast fast_id (Small.const (exponent A C))

theorem fast_length (A C : ℝ) : Fast (fun L => length L A C) :=
  fmul (fast_rounds A C) fast_total

theorem fast_item (hJ : Fast J) (hj : Fast j) (hi : Fast i) :
    Fast (fun x => item (J x) (j x) (i x)) := by
  have hn := fast_size.comp hJ
  have hr := fast_reverse hn hi
  have he := fast_endpoint (fast_first.comp hj) hn hi
  have ht := nat_le.comp (hn.pair hi)
  have hm := fdiv hr (fast_const 2)
  have hu := nat_eq.comp ((fmod hr (fast_const 2)).pair (fast_const 1))
  exact hj.pair (hm.pair (he.pair (ht.pair hu)))

theorem fast_decode (hL : Fast L) (hi : Fast i) : Fast (fun x => decode (L x) (i x)) := by
  have hJ := fast_iterations.comp hL
  have hz := RawShuffle.difference (RawShuffle.difference (fast_total.comp hL) (fast_const 1)) hi
  have h := fast_block.comp hJ
  exact fast_item hJ (fdiv hz h) (fmod hz h)

theorem fast_slot (hL : Fast L) (hi : Fast i) : Fast (fun x => slot (L x) (i x)) :=
  fast_decode hL (fmod hi (fast_total.comp hL))

theorem fast_switch (hL : Fast L) (hi : Fast i) :
    Fast (fun x => switch (L x) (i x)) := (fast_slot hL hi).snd.snd.snd.snd

theorem vertex_index {L : ℕ} (hL : 1 ≤ L) (i : ℕ) : (decode L i).1+1 ≤ 2*L := by
  let n := block (iterations L)
  change (total L-1-i)/n + 1 ≤ 2*L
  by_cases h : n=0
  · rw [h,Nat.div_zero]
    omega
  have hp : 0 < n := by omega
  have ht : total L = (2*L-1)*n := rfl
  have hs : total L ≤ 2*L*n := ht.trans_le (Nat.mul_le_mul_right _ (by omega))
  have hb : 0 < 2*L*n := Nat.mul_pos (by omega) hp
  exact (Nat.div_lt_iff_lt_mul hp).mpr (by omega)

theorem vertex_printable (hl : Small L) (hp : ∀ x, 1 ≤ L x)
    (hf : Fast j) (hj : ∀ x, j x+1 ≤ 2*L x) :
    Printable (fun x => vertex (L x) (j x)) := by
  have hz : Exact (fun x => zeta (L x)) :=
    (hl.exact.pow (Small.const (gridExponent 5))).inv
  have hπ : Printable (fun x => π * ((j x+1:ℕ):ℝ)) :=
    RealTM.mul printable_pi (printable_exact (RealTM.natural (fadd hf (fast_const 1))))
  have hh (x : α) : (1:ℝ) ≤ 2*L x := by
    exact_mod_cast (show 1 ≤ 2*L x by have := hp x; omega)
  have ht : Printable (fun x => π*((j x+1:ℕ):ℝ)/(2*L x)) :=
    hπ.divide (Exact.two.mul hl.exact) hh
  intro p h
  exact RealTM.mul (printable_exact hz)
    (RealTM.pow (ht.sine (fun x => RealTM.angle_bound (hp x) (hj x))) 2) h

theorem amp_printable (hl : Small L) (hp : ∀ x, 1 ≤ L x) (hi : Fast i) :
    Printable (fun x => amp (L x) (slot (L x) (i x))) := by
  let a := fun x => slot (L x) (i x)
  have ha : Fast a := fast_slot hl.binary hi
  let z := fun x => vertex (L x) (a x).1
  have hz : Printable z := vertex_printable hl hp ha.fst (fun x => vertex_index (hp x) _)
  have hs : Printable (fun x => 1+z x) := RealTM.add (printable_exact Exact.one) hz
  have he : Printable (fun x => if (a x).2.2.1 then (1:ℝ) else 0) :=
    RealTM.branch ha.snd.snd.fst (printable_exact Exact.one) (printable_exact Exact.zero)
  have hm : Printable (fun x => ((a x).2.1:ℝ)+1) :=
    printable_exact ((RealTM.natural ha.snd.fst).add Exact.one)
  have hg : Printable (fun x => GridCutoff.g (L x) (arg (a x).2.2.1 (a x).2.1 (z x))) := by
    simp only [arg,RealTM.no_lower_clip]
    intro p h
    exact Cutoff.printable_g hl hp (he.sub (RealTM.mul (RealTM.mul hm hz) hs)) h
  intro p h
  exact RealTM.mul (RealTM.mul (RealTM.mul hs hz) hg)
    (printable_exact (Exact.one.div Exact.two)) h

end FourierSchur.OriginalAlphabet.PulseAddress.Outer

end
end

-- Pulse Sparse Bridge Basis
section

/-!
# All retained occupation digits, with one common unitary convention

A digit is not reset on reuse. Zero is sent to the prepared four-axis
Gaussian. The other columns of the same preparation circuit give a
complete orthonormal basis, including when the data are entangled.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparse (unfuse fuse)
open PulseSparsePlace (signal fields recover recover_signal lanes Planes withRow
  withRow_apply rotate rotate_run rotate_length rowWidth fourier localVacuum)
open PulseRoutePlace (DataRow)
open PulseCompact (gridBits defect)
open PulseSlot (Header)
open OriginalAlphabet.VacuumGrid (bank prepPrice prepError prepare_bank)
variable {k m B κ τ M u : ℕ}

def digitBits (x : Word (4*κ)) : Bits (gridBits 1 1 κ) :=
  code (fields (unfuse x) false,fields (unfuse x) true) ∘ lanes κ

theorem digit_inj (κ : ℕ) : Function.Injective (digitBits (κ:=κ)) := by
  intro x y he
  have hc : (fields (unfuse x) false,fields (unfuse x) true) =
      (fields (unfuse y) false,fields (unfuse y) true) := by
    apply Encoding.inj
    funext i
    obtain ⟨j,rfl⟩ := (lanes κ).surjective i
    exact congrFun he j
  let c : Header 0 := (false,false,false,false,0)
  have hh : signal c x = signal c y := Prod.ext rfl hc
  simpa only [recover_signal] using congrArg recover hh

theorem digit_zero (κ : ℕ) : digitBits (κ:=κ) 0 = zeros _ := by
  let c : Header 0 := (false,false,false,false,0)
  have hh := congrArg Prod.snd (PulseSparsePlace.signal_zero κ c)
  unfold digitBits
  change code (signal c (0 : Word (4*κ))).2 ∘ lanes κ = _
  rw [hh]
  exact (funext (PulseSparsePlace.lane_read 0)).trans (PulseSparsePlace.grid_zero κ)

def digitEquiv (κ : ℕ) : Word (4*κ) ≃ Bits (gridBits 1 1 κ) :=
  Equiv.ofBijective digitBits (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨digit_inj _,?_⟩
    rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    rw [gridBits,width_function,PulseGrid.axes]
    change 2^(4*κ) = 2^(4*(1*1)*1*κ)
    simp)

theorem digit_row (a : Word (4*κ)) (c : Header τ) (x : DataRow 0 k m B) :
    withRow (κ:=κ) c x (ket (digitBits a)) = ket (code (signal c a,x)) := by
  have hr : PulseRoutePlace.transport (lanes κ) (ket (digitBits a)) =
      ket (code (fields (unfuse a) false,fields (unfuse a) true)) := by
    rw [PulseRoutePlace.transport_ket]
    congr 1
    funext i
    simp [digitBits]
  rw [withRow_apply,hr,ShuffleLift.slot_ket,GridFlagAux.pack_turn,← GridFlagAux.code_pair,
    ShuffleLift.slot_ket]
  exact congrArg ket (GridFlagAux.code_pair (signal c a) x).symm

def column (P : Circuit (gridBits 1 1 κ)) (q : Bool) (a : Word (4*κ)) :=
  run (P ++ fourier κ q) (ket (digitBits a))

theorem column_inner (P : Circuit (gridBits 1 1 κ)) (q : Bool) (a b : Word (4*κ)) :
    ⟪column P q a,column P q b⟫_ℂ = if a = b then 1 else 0 := by
  rw [column,column,LinearIsometryEquiv.inner_map_map]
  change ⟪ExactThree.ket _,ExactThree.ket _⟫_ℂ = _
  rw [ExactThree.ket_inner]
  simp [ExactThree.ket,EuclideanSpace.single,(digit_inj κ).eq_iff]

def rowChange (k m B τ : ℕ) (P : Circuit (gridBits 1 1 κ)) (q : Bool) :=
  rotate k m B κ τ (P ++ fourier κ q)

theorem retained (P : Circuit (gridBits 1 1 κ)) (q : Bool)
    (a : Word (4*κ)) (c : Header τ) (x : DataRow 0 k m B) :
    run (rowChange k m B τ P q) (ket (code (signal c a,x))) =
      withRow (κ:=κ) c x (column P q a) := by
  rw [← digit_row,rowChange,rotate_run,column]

theorem returned (P : Circuit (gridBits 1 1 κ)) (q : Bool)
    (a : Word (4*κ)) (c : Header τ) (x : DataRow 0 k m B) :
    run (dagger (rowChange k m B τ P q)) (withRow (κ:=κ) c x (column P q a)) =
      ket (code (signal c a,x)) := by
  rw [← retained,run_dagger,LinearIsometryEquiv.symm_apply_apply]

end FourierSchur.PulseSparseBridge

end
end

-- Original Alphabet Timed Reference
section

/-! # Retained time query on arbitrary reference systems

The attributed physical width, gate count, family of generated lists
and error estimate all refer to the same program. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Timed
open Model PulseCompact Control
open PaddedPhysical (countPower)
open GridPrinter.Request (Input)
open RawShuffle (original letters)
open scoped Classical Real
universe u
variable {s k l L d j : ℕ} {A C a : ℝ} {W : Input → ℕ} {D : Local A C a W}

theorem reference (e : s = 2^HaarFinalParam.bits L countPower d)
    (hL : 240 ≤ L) (hj : j ≤ d) (dual flip : Bool) (V : Family A C a W)
    (h : Printer.Operates (N:=registers a W) D (fun z => run (V z)))
    (hp : coefficient A C + 1 ≤ L)
    (he : localError e hL hj k l dual flip V (Real.exp (-(A+1)*L))) :
    let x := (k,l,L,d,j)
    let p := precision A C x
    let hw := wireRoom e hj a W k l
    ∀ (I : Type u) (v : I → Bits (2*p+4) → State k l j d),
      (∀ i b, v i b ≠ 0 → |PulseSlot.Signed.duration p b| ≤ 1) →
      HasSum (fun i => ∑ b, ‖v i b‖^2) 1 →
      let y := fun i b => evolution k l j d dual (PulseSlot.Signed.duration p b) (v i b)
      let errors := fun i => ‖defect (gates A C a dual flip W D x)
        (Nat.add_le_add_left hw (clock A C x)) (input initial (v i)) (input initial (y i))‖^2
      Summable errors ∧ √(∑' i, errors i) ≤ Real.exp (-A*L) := by
  intro x p hw I v hv hn y errors
  exact coherent_reference (q:=clock A C x) initial hw (gates A C a dual flip W D x) v y
    (Real.exp_pos _).le hn
    (fun i b ψ hψ => query e hL hj dual flip V h hp he b (v i b) ψ (hv i b) hψ)

theorem physical (e : s = 2^HaarFinalParam.bits L countPower d)
    (hL : 240 ≤ L) (hj : j ≤ d) (dual flip : Bool) (V : Family A C a W)
    (h : Printer.Operates (N:=registers a W) D (fun z => run (V z)))
    (hp : coefficient A C + 1 ≤ L)
    (he : localError e hL hj k l dual flip V (Real.exp (-(A+1)*L))) :
    let x := (k,l,L,d,j)
    let E := front (clock A C x) (registers a W x)
    let hw := wireRoom e hj a W k l
    ∀ t (v : State k l j d) ψ, (v ≠ 0 → |PulseSlot.Signed.duration (precision A C x) t| ≤ 1) →
      split E ψ t = ReachPad hw (original v.val) →
      ‖split E (run (gates A C a dual flip W D x) ψ) t -
        ReachPad hw (original (QueryPrecision.evolution (fullHamiltonian k l j dual) d
          (PulseSlot.Signed.duration (precision A C x) t) v.val))‖ ≤ ‖v‖ * Real.exp (-A*L) := by
  intro x E hw t v ψ hu hψ
  rw [← result]
  exact query e hL hj dual flip V h hp he t v ψ hu hψ

end FourierSchur.OriginalAlphabet.Retained.Timed

end
end

-- Original Alphabet Outer Duration
section

/-! # Timing the inner quartic pulses of every outer contraction

The cutoff may vanish exactly. No numerical zero test on a computed real
is needed: the sign is determined from a rational and the known reversal
bit. When the envelope is zero the entire inner duration vanishes for
either choice of the sign. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Outer
open EffectiveLibraryBits A2TM SmallEraseTM PaddedPhysical
variable {α : Type} [Data α] {i j L N : α → ℕ} {y m : α → ℝ}

def signed (L : ℕ) (A C y : ℝ) (i : ℕ) :=
  if (slot L i).2.2.2.1 then -(y/rounds L A C) else y/rounds L A C

theorem time_eq (L : ℕ) (A C y : ℝ) (i : ℕ) :
    time L A C y i = amp L (slot L i)*signed L A C y i := by
  unfold time signed factor
  split <;> ring

theorem exact_signed (hl : Fast L) (hi : Fast i) (hy : Exact y) (A C : ℝ) :
    Exact (fun x => signed (L x) A C (y x) (i x)) := by
  have hr := (fast_rounds A C).comp hl
  have he := hy.div (RealTM.natural hr)
  have hh := (fast_slot hl hi).snd.snd.snd.fst
  have ht : Fast (fun x => decide ((slot (L x) (i x)).2.2.2.1 = true)) := by simpa using hh
  exact Exact.branch ht he.neg he

theorem sign_rule {m : ℝ} (hm : 0 ≤ m) (L i N : ℕ) (dual : Bool) (y : ℝ) :
    duration L (invert dual (m*y)) (PaddedTime.scale (m*y) N) i =
    duration L (invert dual y) (Real.sqrt (Real.sqrt (m*(|y|/N)))) i := by
  rw [PaddedTime.scale,abs_mul,abs_of_nonneg hm,mul_div_assoc]
  rcases hm.eq_or_lt with h|h
  · subst m
    simp [duration]
  have he : m*y < 0 ↔ y < 0 := by
    exact ⟨fun h₁ => lt_of_not_ge (fun h₂ => (mul_nonneg h.le h₂).not_gt h₁),
      mul_neg_of_pos_of_neg h⟩
  simp only [invert,he]

theorem inner_printable (hl : Small L) (hp : ∀ x, 1 ≤ L x)
    (hi : Fast i) (hy : Exact y) (hn : Fast N) (hm : Printable m)
    (hm' : ∀ x, 0 ≤ m x) (dual : Bool) :
    Printable (fun x => duration (L x) (invert dual (m x*y x))
      (PaddedTime.scale (m x*y x) (N x)) (i x)) := by
  simp only [sign_rule (hm' _)]
  have hz : Printable (fun x => m x*(|y x|/N x)) :=
    RealTM.mul hm (printable_exact (hy.abs.div (RealTM.natural hn)))
  have hu : Fast (fun x => PulseAddress.decode (L x) (i x)) := by
    simpa only using PulseAddress.fast_decode.comp (hl.binary.pair hi)
  intro p h
  exact RealTM.mul (RealTM.eval_printable hl hp (RealTM.invert_fast (fast_const dual) hy) hu
    (fun x => RealTM.vertex_index (hp x) (i x))) (Printable.sqrt hz.sqrt) h

theorem printable (hl : Small L) (hp : ∀ x, 1 ≤ L x)
    (hi : Fast i) (hj : Fast j) (hy : Exact y) (hn : Fast N) (A C : ℝ) :
    Printable (fun x => duration (L x) (invert true (time (L x) A C (y x) (j x)))
      (PaddedTime.scale (time (L x) A C (y x) (j x)) (N x)) (i x)) := by
  simp only [time_eq]
  intro p h
  exact inner_printable hl hp hi (exact_signed hl.binary hj hy A C) hn (amp_printable hl hp hj)
    (fun x => amplitude_nonneg (L x) (slot (L x) (j x))) true h

end FourierSchur.OriginalAlphabet.PulseAddress.Outer

end
end

-- Pulse Sparse Bridge Local
section

/-! # The digital gate in one reusable oscillator basis, including arbitrary correlations -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparsePlace (signal withRow rowWidth localCost localVacuum fourier fourier_cost rotate_length
  Aligned InBasis conjugate groupCost digital Local)
open PulseRoutePlace (DataRow)
open PulseCompact (gridBits totalWidth defect)
open PulseSlot (Header)
open OriginalAlphabet.VacuumGrid (bank prepPrice prepError prepare_bank)
variable {k m K B κ τ M N u b : ℕ}

def Gaussian (u : ℕ) (P : Circuit (gridBits 1 1 (2*u))) : Prop :=
  P.length ≤ prepPrice u 1 1 ∧ ‖run P (ket (zeros _)) - bank (2*u) 1 1‖ ≤ prepError u 1 1

theorem gaussian (hu : 2 ≤ u) :
    ∃ P : Circuit (gridBits 1 1 (2*u)), Gaussian u P := prepare_bank u 1 1 hu

theorem Gaussian.vacuum {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P) (q : Bool) :
    ‖column P q 0 - localVacuum (2*u) q‖ ≤ prepError u 1 1 := by
  rw [column,digit_zero,run_append,localVacuum,← map_sub,LinearIsometryEquiv.norm_map]
  exact hp.2

theorem Gaussian.aligned {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P) (q : Bool) :
    Aligned (k:=k) (m:=m) (B:=B) (τ:=τ) (u:=u) q (rowChange k m B τ P q) :=
  ⟨column P q 0,hp.vacuum q,fun c x => retained P q 0 c x⟩

theorem Gaussian.length {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (k m B τ : ℕ) (q : Bool) : (rowChange k m B τ P q).length ≤ localCost u := by
  rw [rowChange,rotate_length,append_cost]
  exact Nat.add_le_add hp.1 (fourier_cost _ _)

abbrev LocalState (k m B κ : ℕ) := EuclideanSpace ℂ (Word (4*κ) × DataRow 0 k m B)

def digits (c : Header τ) (x : LocalState k m B κ) :=
  ∑ i, x i • ket (code (signal c i.1,i.2))

def coordinates (P : Circuit (gridBits 1 1 κ)) (q : Bool) (c : Header τ)
    (x : LocalState k m B κ) :=
  ∑ i, x i • withRow (κ:=κ) c i.2 (column P q i.1)

theorem coherent_retained (P : Circuit (gridBits 1 1 κ)) (q : Bool) (c : Header τ)
    (x : LocalState k m B κ) :
    run (rowChange k m B τ P q) (digits c x) = coordinates P q c x := by
  simp only [digits,coordinates,map_sum,map_smul,retained]

theorem coherent_returned (P : Circuit (gridBits 1 1 κ)) (q : Bool) (c : Header τ)
    (x : LocalState k m B κ) :
    run (dagger (rowChange k m B τ P q)) (coordinates P q c x) = digits c x := by
  rw [← coherent_retained,run_dagger,LinearIsometryEquiv.symm_apply_apply]

def Rotation (k m : ℕ) (hb : 2 ≤ b) (P : Circuit (gridBits 1 1 (2*u))) (q : Bool)
    (h : totalWidth K 1 b (2*u) τ ≤ N) (U : Circuit N)
    (e : rowWidth k m (b^2) (2*u) τ ≤ M) (W : Circuit M) : Prop :=
  ∃ V : Circuit M, InBasis (rowChange k m (b^2) τ P q) e V W ∧
    PulseSlot.faithful (k:=k) (m:=m) (w:=0) (by simpa) hb h U e V

theorem Rotation.local_ok {hb : 2 ≤ b} {P : Circuit (gridBits 1 1 (2*u))} {q : Bool}
    {h : totalWidth K 1 b (2*u) τ ≤ N} {U : Circuit N}
    {e : rowWidth k m (b^2) (2*u) τ ≤ M} {W : Circuit M}
    (hw : Rotation k m hb P q h U e W) (hp : Gaussian u P) :
    Local k m hb q h U e W := by
  obtain ⟨V,hv,hu⟩ := hw
  exact ⟨_,V,hp.aligned q,hv,hu⟩

theorem Rotation.all_columns {hb : 2 ≤ b} {P : Circuit (gridBits 1 1 (2*u))} {q : Bool}
    {h : totalWidth K 1 b (2*u) τ ≤ N} {U : Circuit N}
    {e : rowWidth k m (b^2) (2*u) τ ≤ M} {W : Circuit M}
    (hw : Rotation k m hb P q h U e W) :
    ∃ V : Circuit M, PulseSlot.faithful (k:=k) (m:=m) (w:=0) (by simpa) hb h U e V ∧
      ∀ (c : Header τ) (x y : LocalState k m (b^2) (2*u)),
      ‖defect W e (digits c x) (digits c y)‖ =
        ‖defect V e (coordinates P q c x) (coordinates P q c y)‖ := by
  obtain ⟨V,hv,hu⟩ := hw
  refine ⟨V,hu,fun c x y => ?_⟩
  rw [hv,coherent_retained,coherent_retained]

theorem local_gate (k m : ℕ) (hb : 2 ≤ b) {P : Circuit (gridBits 1 1 (2*u))}
    (hp : Gaussian u P) (q : Bool)
    (h : totalWidth K 1 b (2*u) τ ≤ N) (U : Circuit N) :
    ∃ M, ∃ e : rowWidth k m (b^2) (2*u) τ ≤ M, ∃ W : Circuit M,
      W.length ≤ groupCost k m K b u τ U.length ∧ Rotation k m hb P q h U e W := by
  obtain ⟨M,e,V,hv,he⟩ := digital k m hb h U
  obtain ⟨W,hw,hr⟩ := conjugate (rowChange k m (b^2) τ P q) e V
  exact ⟨M,e,W,hw.trans_le (Nat.add_le_add (Nat.mul_le_mul_left 2 (hp.length _ _ _ _ _)) hv),
    V,hr,he⟩

end FourierSchur.PulseSparseBridge

end
end

-- Digital Pulse Edge TM Four
section

/-! # Definition 2.1 on all parameters of a physical sparse oscillator row

A sparse slot has exactly four axes.  All four digits lie between the
signal header and the data record.  The code below computes the offsets
from the binary widths and leaves every other wire untouched. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open PulseGrid PulseCompact PulseCoordinate PulseRoutePlace
open PulseSparsePlace (rowWidth order order_length lanes Planes fourier withRow rotate)
open PulseSlot (Header Signals)
open BitCircuit (width code)
open Control (place flat)
open NandCompiler (ket)
open Model.Generation SmallEraseTM EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul)
open scoped Classical
variable {n p k m B τ : ℕ}

abbrev fourWidth (k m B p τ : ℕ) := width (Header τ)+4*(p+1)+width (DataRow 0 k m B)

def fourAxis (p : ℕ) (q : Bool) : Circuit (4*(p+1)) :=
  if q then gridBank 3 p else []

def fourRow (k m B p τ : ℕ) (q : Bool) : Circuit (fourWidth k m B p τ) :=
  place (flat _ _) (SchurControl.carry (width (Header τ)) (fourAxis p q))

theorem fourWidth_eq (k m B p τ : ℕ) : fourWidth k m B p τ = rowWidth k m B (p+1) τ := by
  have h := Fintype.card_congr (lanes (p+1))
  rw [Fintype.card_fin,Fintype.card_fin,grid_width] at h
  simp only [mul_one] at h
  change width (Header τ)+4*(p+1)+width (DataRow 0 k m B) =
    width (Header τ)+width (Planes (p+1))+width (DataRow 0 k m B)
  rw [h]

theorem fourRow_length (k m B p τ : ℕ) (q : Bool) :
    (fourRow k m B p τ q).length ≤ 4*((p+1)^2+3*(p+1)+2) := by
  rw [fourRow,Control.place_length,SchurControl.length]
  cases q
  · exact Nat.zero_le _
  · exact (gridBank_size 3 p).2

theorem header_fast {t : ℕ → ℕ} (ht : Fast t) : Fast (fun i => width (Header (t i))) := by
  have he : (fun i => width (Header (t i))) = (fun i => t i+6) := by
    funext i
    change 1 + (1 + (1 + (1 + (t i+2)))) = t i+6
    omega
  rw [he]
  exact nat_add.comp (ht.pair (fast_const 6))

theorem data_fast {u v z : ℕ → ℕ} (hu : Fast u) (hv : Fast v) (hz : Fast z) :
    Fast (fun i => width (DataRow 0 (u i) (v i) (z i))) := by
  have h := nat_add.comp (hu.pair hv)
  have hc := OriginalAlphabet.Hot.Actual.fast_clog.comp (nat_add.comp (h.pair (fast_const 1)))
  have he : (fun i => width (DataRow 0 (u i) (v i) (z i))) =
      (fun i => PulseRoute.widthN (u i+v i)+z i) := by
    funext i
    simp only [DataRow,PulseRoute.Count,BitCircuit.width_product,BitCircuit.width_function,
      Fintype.card_fin,SortedJoin.width_word,zero_add,mul_one]
  rw [he]
  exact nat_add.comp (hc.pair hz)

theorem uniform_fourAxis {v : ℕ → ℕ} (hv : Fast v) (q : Bool) :
    Generation.Uniform parameters (fun i => 4*(v i+1)) (fun i => fourAxis (v i) q) := by
  cases q
  · exact uniform_blank (nat_mul.comp ((fast_const 4).pair (nat_add.comp (hv.pair (fast_const 1)))))
  · exact uniform_gridBank (fast_const 3) hv

theorem uniform_fourRow {w u v z t : ℕ → ℕ} (hw : Fast w) (hu : Fast u) (hv : Fast v)
    (hz : Fast z) (ht : Fast t) (q : Bool) :
    Generation.Uniform parameters (fun i => fourWidth (w i) (u i) (z i) (v i) (t i))
      (fun i => fourRow (w i) (u i) (z i) (v i) (t i) q) := by
  have hh := header_fast ht
  have hp := nat_mul.comp ((fast_const 4).pair (nat_add.comp (hv.pair (fast_const 1))))
  have hd := data_fast hw hu hz
  exact uniform_flat (SmallUniform.carry_uniform (uniform_fourAxis hv q) hh)
    (fun i => width (DataRow 0 (w i) (u i) (z i))) (nat_add.comp ((nat_add.comp (hh.pair hp)).pair hd))

end FourierSchur.DigitalPulse.Edge

end
end

-- Original Alphabet Signal Copy
section

/-! # An explicit CNOT list protecting all clock and signal bits of a pulse

The signal is the leading interval of the row. The copy never touches
the word registers or the workspace of the row processor. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.SignalCopy
open Model PulseSlot NandCompiler
open Toffoli (basis flipAt flip_other flip_same)
open SmallUniform (controlNot controlNot_action)
open Control (place flat)
open scoped InnerProductSpace
variable {M s n : ℕ}

def link (h : s ≤ M) (i : Fin s) : Gate (M+s) :=
  controlNot (left M s (Fin.castLE h i)) (right M s i) (separate M s _ i)

theorem setting (h : s ≤ M) (i : Fin s) (x : Bits M) (y : Bits s) :
    run [link h i] (ket (join x y)) =
      ket (join x (Function.update y i (y i ^^ x (Fin.castLE h i)))) := by
  let r := Fin.castLE h i
  change (controlNot (left M s r) (right M s i) (separate M s r i)).act (basis (join x y)) = _
  rw [controlNot_action,join_left]
  change _ = ket (join x (Function.update y i (y i ^^ x r)))
  cases hb : x r with
  | false =>
    simp only [Bool.false_eq_true,if_false,Bool.xor_false,Function.update_eq_self]
    rfl
  | true =>
    simp only [if_true,Bool.xor_true]
    change ket (flipAt (right M s i) (join x y)) = _
    apply congrArg ket
    apply bits_ext
    · intro j
      rw [flip_other (separate M s j i),join_left,join_left]
    · intro j
      by_cases hj : j = i
      · subst j
        rw [flip_same,join_right,join_right,Function.update_self]
      · rw [flip_other ((right_inj M s).ne hj),join_right,join_right,Function.update_of_ne hj]

def loc (hs : 1 ≤ s) (i : ℕ) : Fin s := ⟨min i (s-1),by omega⟩
def row (hs : 1 ≤ s) (h : s ≤ M) (i : ℕ) := [link h (loc hs i)]
def partialCopy (hs : 1 ≤ s) (h : s ≤ M) (n : ℕ) := (List.range n).flatMap (row hs h)
def program (hs : 1 ≤ s) (h : s ≤ M) := partialCopy hs h s

def upto (h : s ≤ M) (n : ℕ) (x : Bits M) : Bits s :=
  fun i => if i.val < n then x (Fin.castLE h i) else false

theorem advance (hs : 1 ≤ s) (h : s ≤ M) (hn : n < s) (x : Bits M) :
    Function.update (upto h n x) (loc hs n)
      (upto h n x (loc hs n) ^^ x (Fin.castLE h (loc hs n))) = upto h (n+1) x := by
  have hi : (loc hs n).val = n := min_eq_left (by omega)
  funext j
  by_cases he : j = loc hs n
  · subst j
    simp [upto,hi]
  rw [Function.update_of_ne he]
  have hj : j.val ≠ n := by
    intro hj
    exact he (Fin.ext (hj.trans hi.symm))
  simp only [upto,show (j.val < n+1) = (j.val < n) from propext (by omega)]

theorem partial_action (hs : 1 ≤ s) (h : s ≤ M) (hn : n ≤ s) (x : Bits M) :
    run (partialCopy hs h n) (ket (join x (zeros s))) = ket (join x (upto h n x)) := by
  induction n with
  | zero =>
    have hz : upto h 0 x = zeros s := by funext i; simp [upto,zeros]
    rw [hz]
    rfl
  | succ n ih =>
    have he : partialCopy hs h (n+1) = partialCopy hs h n ++ row hs h n := by
      simp [partialCopy,List.range_succ]
    rw [he,run_append,ih (by omega),row,setting,advance hs h hn]

theorem action (hs : 1 ≤ s) (h : s ≤ M) (x : Bits M) :
    run (program hs h) (ket (join x (zeros s))) = ket (join x (x ∘ Fin.castLE h)) := by
  have he : upto h s x = x ∘ Fin.castLE h := by funext i; simp [upto,i.isLt]
  rw [program,partial_action hs h le_rfl,he]

theorem length (hs : 1 ≤ s) (h : s ≤ M) : (program hs h).length = s := by
  simp [program,partialCopy,List.length_flatMap,row]

def protect (hs : 1 ≤ s) (h : s ≤ M) (V : Circuit M) :=
  program hs h ++ place (flat M s) V ++ dagger (program hs h)

theorem exact_protection (hs : 1 ≤ s) (h : s ≤ M) (V : Circuit M) :
    protectedRow (Fin.castLE h) V (protect hs h V) := by
  intro x y
  rw [protect,run_append,run_append,run_dagger,← LinearIsometryEquiv.inner_map_eq_flip,
    action,action]
  exact marked_element _ _ _ _ _

theorem protect_length (hs : 1 ≤ s) (h : s ≤ M) (V : Circuit M) :
    (protect hs h V).length = V.length+2*s := by
  rw [protect,append_cost,append_cost,dagger_cost,Control.place_length,length]
  omega

end FourierSchur.OriginalAlphabet.SignalCopy

end
end

-- Pulse Sparse Bridge Circuit
section

/-!
# Sparse implementation of the digital addressing stage of Algorithm 7.2

One Gaussian preparation list works for all steps, also when the chosen
word and coordinate basis vary. The local digital circuit and every
signed time word are supplied once. No gate depends on input amplitudes.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparsePlace (rowWidth groupCost rate rate_mono)
open PulseCompact (gridBits totalWidth defect)
open PulseSlot (header)
open HaarDynamics (PulseChoice)
variable {p m k l K τ M N u t T : ℕ}

def PulseKernel (p k l m : ℕ) (hT : 0 < T) (P : Circuit (gridBits 1 1 (2*u)))
    (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2))
    (h : totalWidth K 1 (2*T) (2*u) τ ≤ N) (U : Circuit N) (A : Kernel p k l (2*u)) : Prop :=
  if y.1 then
    ∃ M, ∃ e : rowWidth l m ((2*T)^2) (2*u) τ ≤ M, ∃ W : Circuit M,
      Rotation l m (by omega) P y.2.2.1 h U e W ∧
      A = other p k K e W (header dual y s)
  else
    ∃ M, ∃ e : rowWidth k m ((2*T)^2) (2*u) τ ≤ M, ∃ W : Circuit M,
      Rotation k m (by omega) P y.2.2.1 h U e W ∧
      A = ordinary p l K e W (header dual y s)

def pulseRate (p k l K t T u τ r : ℕ) :=
  overhead p (Nat.clog 2 K) t T (2*u) τ
    (max (groupCost k (t*K) K (2*T) u τ r) (groupCost l (t*K) K (2*T) u τ r))

theorem pulse (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T) {P : Circuit (gridBits 1 1 (2*u))}
    (hp : Gaussian u P) (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2))
    (h : totalWidth K 1 (2*T) (2*u) τ ≤ N) (U : Circuit N) :
    ∃ A, PulseKernel p k l (t*K) hT P dual y s h U A ∧
      Compiled (t*K) K A (K * pulseRate p k l K t T u τ U.length) := by
  have hb : 2 ≤ 2*T := by omega
  by_cases hy : y.1 = true
  · obtain ⟨M,e,W,hw,he⟩ := local_gate l (t*K) hb hp y.2.2.1 h U
    refine ⟨_,?_,(compiled_second hs hK ht hk hl hT e W (header dual y s)).mono ?_⟩
    · rw [PulseKernel,if_pos hy]
      exact ⟨M,e,W,he,rfl⟩
    · exact Nat.mul_le_mul_left K (Nat.add_le_add_left (rate_mono _ _ _ _ _ _
        (hw.trans (le_max_right _ _))) _)
  · obtain ⟨M,e,W,hw,he⟩ := local_gate k (t*K) hb hp y.2.2.1 h U
    refine ⟨_,?_,(compiled_first hs hK ht hk hl hT e W (header dual y s)).mono ?_⟩
    · rw [PulseKernel,if_neg hy]
      exact ⟨M,e,W,he,rfl⟩
    · exact Nat.mul_le_mul_left K (Nat.add_le_add_left (rate_mono _ _ _ _ _ _
        (hw.trans (le_max_left _ _))) _)

theorem schedule (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T) (hu : 2 ≤ u)
    (h : totalWidth K 1 (2*T) (2*u) τ ≤ N) (U : Circuit N) :
    ∃ P : Circuit (gridBits 1 1 (2*u)), Gaussian u P ∧
      ∀ (dual : Bool) (y : ℕ → PulseChoice) (s : ℕ → BitVec (τ+2)),
      ∃ A : ℕ → Kernel p k l (2*u),
        (∀ i, PulseKernel p k l (t*K) hT P dual (y i) (s i) h U (A i)) ∧
        ∃ M, ∃ e : width (Basis p (t*K) k l (2*u)) ≤ M, ∃ C : Circuit M,
          C.length ≤ t*(K * pulseRate p k l K t T u τ U.length) ∧
          Track 0 K t A e C := by
  obtain ⟨P,hp⟩ := gaussian hu
  refine ⟨P,hp,fun dual y s => ?_⟩
  choose A ha hc using fun i => pulse hs hK ht hk hl hT hp dual (y i) (s i) h U
  obtain ⟨M,e,C,hn,he⟩ := trajectory 0 K t (t*K) A _ (by simp) (fun i _ => hc i)
  exact ⟨A,ha,M,e,C,by simpa using hn,he⟩

end FourierSchur.PulseSparseBridge

end
end

-- Digital Pulse Edge TM Four Move
section

/-! # Readdressing an entire coherent register inside arbitrary spectator wires -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open PulseGrid PulseCompact PulseCoordinate PulseRoutePlace
open PulseSparsePlace (rowWidth order order_length lanes Planes fourier withRow rotate)
open PulseSlot (Header Signals)
open BitCircuit (width code)
open Control (place flat)
open NandCompiler (ket)
open Model.Generation SmallEraseTM EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul)
open scoped Classical
variable {n p k m B τ : ℕ}
open Control (pack pack_left pack_right split_pack place_run)
open GridFlagAux (turn)
variable {a b N M : ℕ}

def embedWires (e : Fin n ≃ Fin m) (u : Layout N n a) (v : Layout M m a) : Fin N ≃ Fin M :=
  u.symm.trans ((Equiv.sumCongr e (Equiv.refl (Fin a))).trans v)

theorem embedWires_read (e : Fin n ≃ Fin m) (u : Layout N n a) (v : Layout M m a)
    (y : Bits a) (z : Bits m) :
    pack v y z ∘ embedWires e u v = pack u y (z ∘ e) := by
  funext i
  obtain ⟨s,rfl⟩ := u.surjective i
  cases s with
  | inl j =>
    have h : embedWires e u v (u (.inl j)) = v (.inl (e j)) := by
      rw [embedWires,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [Function.comp_apply,h,pack_left,pack_left]
    rfl
  | inr j =>
    have h : embedWires e u v (u (.inr j)) = v (.inr j) := by
      rw [embedWires,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [Function.comp_apply,h,pack_right,pack_right]

theorem embedWires_split (e : Fin n ≃ Fin m) (u : Layout N n a) (v : Layout M m a)
    (ψ : Space N) (y : Bits a) :
    split v (transport (embedWires e u v) ψ) y = transport e (split u ψ y) := by
  apply PiLp.ext
  intro z
  rw [split_pack,transport_apply,transport_apply,split_pack,embedWires_read]

theorem embedWires_run {e : Fin n ≃ Fin m} {C : Circuit n} {D : Circuit m}
    (h : ∀ x, run D (transport e x) = transport e (run C x))
    (u : Layout N n a) (v : Layout M m a) (ψ : Space N) :
    run (place v D) (transport (embedWires e u v) ψ) =
      transport (embedWires e u v) (run (place u C) ψ) := by
  apply (split v).injective
  apply PiLp.ext
  intro y
  rw [place_run,embedWires_split,embedWires_split,place_run,h]

theorem transport_comp {l : ℕ} (e : Fin n ≃ Fin m) (f : Fin m ≃ Fin l) (ψ : Space n) :
    transport (e.trans f) ψ = transport f (transport e ψ) := rfl

theorem transport_dagger {e : Fin n ≃ Fin m} {C : Circuit n} {D : Circuit m}
    (h : ∀ x, run D (transport e x) = transport e (run C x)) (ψ : Space n) :
    run (dagger D) (transport e ψ) = transport e (run (dagger C) ψ) := by
  rw [run_dagger,run_dagger]
  apply (run D).injective
  rw [LinearIsometryEquiv.apply_symm_apply,h,LinearIsometryEquiv.apply_symm_apply]

end FourierSchur.DigitalPulse.Edge

end
end

-- Original Alphabet Signal TM
section

/-! # Uniform binary machine for protecting an arbitrary leading signal range -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.SignalCopy
open Model Model.Generation Computability EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryBinary (nat_le nat_sub)
open SmallUniform (rows indexed uniform_range uniform_two print_perm binary_k)
open SmallEraseTM (parameters)
open NandCompiler (left right separate)
open Toffoli (perm cx)
open GridPrinter (fadd fmul)
variable {s M : ℕ → ℕ}

def source (hs : ∀ x, 1 ≤ s x) (h : ∀ x, s x ≤ M x) (z : ℕ) :=
  left (M z.unpair.1) (s z.unpair.1)
    (Fin.castLE (h z.unpair.1) (loc (hs z.unpair.1) z.unpair.2))

def dest (M : ℕ → ℕ) (hs : ∀ x, 1 ≤ s x) (z : ℕ) :=
  right (M z.unpair.1) (s z.unpair.1) (loc (hs z.unpair.1) z.unpair.2)

theorem loc_fast (hs : ∀ x, 1 ≤ s x) (hf : Fast s) :
    Fast (fun z : ℕ => (loc (hs z.unpair.1) z.unpair.2).val) := by
  have h := nat_sub.comp ((hf.comp TMPair.unpair.fst).pair (fast_const 1))
  have hi := TMPair.unpair.snd
  change Fast (fun z : ℕ => min z.unpair.2 (s z.unpair.1-1))
  simp only [min_def]
  exact A2TM.choose (nat_le.comp (hi.pair h)) hi h

theorem row_uniform (hs : ∀ x, 1 ≤ s x) (h : ∀ x, s x ≤ M x) (hf : Fast s) (hM : Fast M) :
    Generation.Uniform parameters (fun z => M z.unpair.1+s z.unpair.1)
      (indexed (fun x => row (hs x) (h x))) := by
  have hi := loc_fast hs hf
  have hm := hM.comp TMPair.unpair.fst
  exact uniform_two (i:=source hs h) (j:=dest M hs) (perm cx) (print_perm cx)
    (fadd hm (hf.comp TMPair.unpair.fst)) hi (fadd hm hi) (fun _ => separate _ _ _ _)

theorem uniform (hs : ∀ x, 1 ≤ s x) (h : ∀ x, s x ≤ M x) (hf : Fast s) (hM : Fast M) :
    Generation.Uniform parameters (fun x => M x+s x) (fun x => program (hs x) (h x)) :=
  uniform_range (fun x => row (hs x) (h x)) (fadd hM hf) hf
    (fun x => (length (hs x) (h x)).symm.le) (row_uniform hs h hf hM)

theorem inverse_uniform (hs : ∀ x, 1 ≤ s x) (h : ∀ x, s x ≤ M x) (hf : Fast s) (hM : Fast M) :
    Generation.Uniform parameters (fun x => M x+s x) (fun x => dagger (program (hs x) (h x))) :=
  TMAdjoint.uniform_dagger (uniform hs h hf hM)

theorem protect_uniform (hs : ∀ x, 1 ≤ s x) (h : ∀ x, s x ≤ M x) (hf : Fast s) (hM : Fast M)
    {F : ∀ x, Circuit (M x)} (hF : Generation.Uniform parameters M F) :
    Generation.Uniform parameters (fun x => M x+s x) (fun x => protect (hs x) (h x) (F x)) := by
  have hv := Rewire.uniform (M:=fun x => M x+s x) hF (fun x => Control.flat (M x) (s x))
    id (binary_k F) _ (fadd hM hf) (fun _ => rfl) (fun _ i => i) (fast_id (α:=ℕ × ℕ)).snd
    (fun _ _ => rfl)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append (uniform hs h hf hM) hv)
    (inverse_uniform hs h hf hM)

end FourierSchur.OriginalAlphabet.SignalCopy

end
end

-- Pulse Sparse Bridge Vacuum
section

/-!
# Implicit vacuum at both boundaries of a sparse computation

The all-zero oscillator has no stored address. Building and erasing
the array of sentinel rows is charged to the physical circuit.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparse (support)
open PulseSparsePlace (Matches finish state)
open PulseCompact (gridBits totalWidth defect)
open HaarDynamics (PulseChoice)
open RoutingCircuit
variable {p m k l K κ τ M N u t T : ℕ}

abbrev Words (p k l : ℕ) := HaarTail.PairWords k l (2^p) 1
abbrev Data (p k l : ℕ) := EuclideanSpace ℂ (Words p k l)

def vacuum (κ : ℕ) (v : Data p k l) : Vec p k l κ :=
  WithLp.toLp 2 fun i => if i.1 = 0 then v i.2 else 0

def raw (v : Data p k l) : Space (width (Words p k l)) :=
  ∑ i, v i • ket (code i)

def initial (m κ : ℕ) (v : Words p k l) : Basis p m k l κ :=
  compress m (0,v)

theorem vacuum_small (κ : ℕ) (v : Data p k l) : Small 0 (vacuum κ v) := by
  intro i hi
  have he : i.1 = 0 := by
    by_contra hn
    exact hi (if_neg hn)
  simp [fits,he,support]

theorem vacuum_norm (κ : ℕ) (v : Data p k l) : ‖vacuum κ v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single 0]
  · simp [vacuum]
  · intro i _ hi
    simp [vacuum,hi]
  · simp

theorem vacuum_code (m κ : ℕ) (v : Data p k l) :
    encode m (vacuum κ v) = ∑ i, v i • ket (code (initial m κ i)) := by
  rw [encode,Fintype.sum_prod_type,Finset.sum_eq_single 0]
  · simp [vacuum,initial]
  · intro i _ hi
    simp [vacuum,hi]
  · simp

theorem initial_matches (m κ : ℕ) (v : Data p k l) :
    Matches (fun i => i) (initial m κ) (raw v) (encode m (vacuum κ v)) :=
  ⟨Words p k l,inferInstance,id,fun i => v i,rfl,vacuum_code m κ v⟩

def boundary (p m k l κ : ℕ) :=
  192*(2+0+0)+3*(width (Words p k l)+width (Basis p m k l κ))

theorem vacuum_setup (p m k l κ : ℕ) :
    Reach (fun i : Words p k l => ket (code i))
      (fun i => ket (code (initial m κ i))) (boundary p m k l κ) := by
  let input := fun i : Words p k l => i
  let init := initial (p:=p) (k:=k) (l:=l) m κ
  let zero : PulseSparse.Modes p (4*κ) := 0
  have hf : From input init (2+0) :=
    (PulseSparse.constant input (PulseSparse.rows m zero (support zero))).pair (From.self input)
  have hb : From init input 0 := (From.self init).snd
  exact Reach.of_from hf hb

def boundaryRate (p t κ : ℕ) := 192*2 + 3*(2*((p+1)+(p+1)) + t*(p+1+4*κ))

theorem boundary_bound (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K) (p t κ : ℕ) :
    boundary p (t*K) k l κ ≤ K*boundaryRate p t κ := by
  have hc : width (Words p k l) = k*(p+1)+l*(p+1) := by
    change width (PulseRoute.Source p 0 k) + width (PulseRoute.Source p 0 l) = _
    rw [PulseRoute.source_width,PulseRoute.source_width,add_zero]
  have h₁ : 192*2 ≤ K*(192*2) := Nat.le_mul_of_pos_left _ hK
  have h₂ := Nat.add_le_add (Nat.mul_le_mul_right (p+1) hk) (Nat.mul_le_mul_right (p+1) hl)
  rw [boundary,hc,basis_width]
  refine (Nat.add_le_add h₁ (Nat.mul_le_mul_left 3
    (Nat.add_le_add h₂ (Nat.add_le_add_left h₂ _)))).trans_eq ?_
  unfold boundaryRate
  ring

theorem wrap {A : ℕ → Kernel p k l κ} {e : width (Basis p (t*K) k l κ) ≤ M} {C : Circuit M}
    (hc : Track 0 K t A e C) :
    ∃ N, ∃ j : width (Words p k l) ≤ N, ∃ W : Circuit N,
      W.length ≤ 2*boundary p (t*K) k l κ + C.length ∧
      ∀ (v w : Data p k l) (x : ℕ → Vec p k l κ), x 0 = vacuum κ v →
        x t = vacuum κ w →
        ‖defect W j (raw v) (raw w)‖ ≤ Real.sqrt t * costAlong A x t := by
  obtain ⟨N,j,W,hw,he⟩ := finish (vacuum_setup p (t*K) k l κ) e C
  refine ⟨N,j,W,hw,fun v w x hv hq => ?_⟩
  rw [he _ _ _ _ (initial_matches (t*K) κ v) (initial_matches (t*K) κ w),← hv,← hq]
  exact hc.endpoint x (hv.symm ▸ vacuum_small κ v)
    (hq.symm ▸ (vacuum_small κ w).mono (Nat.zero_le _))

end FourierSchur.PulseSparseBridge

end
end

-- Digital Pulse Edge TM Four Apply
section

/-! # Exact switch of the physical sparse port, including entangled inputs and dirty data wires -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open PulseGrid PulseCompact PulseCoordinate PulseRoutePlace
open PulseSparsePlace (rowWidth order_length lanes Planes fourier withRow rotate)
open PulseSlot (Header Signals)
open BitCircuit (width code)
open Control (place flat)
open NandCompiler (ket)
open Model.Generation SmallEraseTM EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul)
open scoped Classical
variable {n p k m B τ : ℕ}
open GridFlagAux (turn)

theorem four_order : ∃ f : Fin (3+1) ≃ Axis 1 1, List.ofFn f = PulseSparsePlace.order :=
  list_order PulseSparsePlace.order (Finset.nodup_toList _) (by simp [PulseSparsePlace.order]) order_length

def fourOrder : Fin (3+1) ≃ Axis 1 1 := four_order.choose

theorem four_axis_exact (p : ℕ) (q : Bool) (x : Space (4*(p+1))) :
    run (fourier (p+1) q) (transport (gridWires p fourOrder) x) =
      transport (gridWires p fourOrder) (run (fourAxis p q) x) := by
  cases q
  · rfl
  · have h := bank_exact p fourOrder x
    rw [show List.ofFn fourOrder = PulseSparsePlace.order from four_order.choose_spec] at h
    exact h

def planeMap (p : ℕ) : Fin (4*(p+1)) ≃ Fin (width (Planes (p+1))) :=
  (gridWires p fourOrder).trans (lanes (p+1))

theorem planes_exact (p : ℕ) (q : Bool) (x : Space (4*(p+1))) :
    run (relabel (lanes (p+1)) (fourier (p+1) q)) (transport (planeMap p) x) =
      transport (planeMap p) (run (fourAxis p q) x) := by
  rw [planeMap,transport_comp,run_relabel,four_axis_exact,transport_comp]

def headerMap (p τ : ℕ) : Fin (width (Header τ)+4*(p+1)) ≃ Fin (width (Signals 1 (p+1) τ)) :=
  embedWires (planeMap p) (turn (flat (width (Header τ)) (4*(p+1))))
    (turn (flat (width (Header τ)) (width (Planes (p+1)))))

theorem header_exact (p τ : ℕ) (q : Bool) (x : Space (width (Header τ)+4*(p+1))) :
    run (beside (width (Header τ)) (relabel (lanes (p+1)) (fourier (p+1) q)))
      (transport (headerMap p τ) x) =
      transport (headerMap p τ) (run (SchurControl.carry (width (Header τ)) (fourAxis p q)) x) :=
  embedWires_run (planes_exact p q) (turn (flat (width (Header τ)) (4*(p+1))))
    (turn (flat (width (Header τ)) (width (Planes (p+1))))) x

def portMap (k m B p τ : ℕ) : Fin (fourWidth k m B p τ) ≃ Fin (rowWidth k m B (p+1) τ) :=
  embedWires (headerMap p τ) (flat _ (width (DataRow 0 k m B))) (flat _ (width (DataRow 0 k m B)))

theorem fourRow_exact (k m B p τ : ℕ) (q : Bool) (x : Space (fourWidth k m B p τ)) :
    run (rotate k m B (p+1) τ (fourier (p+1) q)) (transport (portMap k m B p τ) x) =
      transport (portMap k m B p τ) (run (fourRow k m B p τ q) x) :=
  embedWires_run (header_exact p τ q)
    (flat (width (Header τ)+4*(p+1)) (width (DataRow 0 k m B)))
    (flat (width (Signals 1 (p+1) τ)) (width (DataRow 0 k m B))) x

theorem fourRow_return (k m B p τ : ℕ) (q : Bool) (x : Space (fourWidth k m B p τ)) :
    run (dagger (rotate k m B (p+1) τ (fourier (p+1) q))) (transport (portMap k m B p τ) x) =
      transport (portMap k m B p τ) (run (dagger (fourRow k m B p τ q)) x) :=
  transport_dagger (fourRow_exact k m B p τ q) x

end FourierSchur.DigitalPulse.Edge

end
end

-- Original Alphabet Select
section

/-! # Coherent selection of bits with two controls per output wire

All source bits are retained. A selected word therefore admits exact
uncomputation even on a superposition of signed time registers. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Select
open Model NandCompiler
open SmallUniform (triple triple_action)
open SignalCopy (loc)
variable {s N : ℕ} {c r : Fin s → Fin N}

def row (h : ∀ i, c i ≠ r i) (i : Fin s) :=
  triple (left N s (c i)) (left N s (r i)) (right N s i)
    ((left_inj N s).ne (h i)) (separate _ _ _ _) (separate _ _ _ _)

def mask (c r : Fin s → Fin N) (x : Bits N) : Bits s :=
  fun i => x (c i) && x (r i)

theorem set (h : ∀ i, c i ≠ r i) (i : Fin s) (x : Bits N) (y : Bits s) :
    run (row h i) (ket (join x y)) =
      ket (join x (Function.update y i (y i ^^ mask c r x i))) := by
  rw [row,triple_action,join_right,join_left,join_left]
  apply congrArg ket
  apply bits_ext
  · intro j
    rw [Function.update_of_ne (separate _ _ _ _),join_left,join_left]
  · intro j
    rw [join_right]
    by_cases he : j = i
    · subst j
      rw [Function.update_self,Function.update_self,mask]
    rw [Function.update_of_ne ((right_inj N s).ne he),join_right,Function.update_of_ne he]

def part (hs : 1 ≤ s) (h : ∀ i, c i ≠ r i) (n : ℕ) :=
  (List.range n).flatMap fun i => row h (loc hs i)

def program (hs : 1 ≤ s) (h : ∀ i, c i ≠ r i) := part hs h s

def upto (n : ℕ) (v : Bits s) : Bits s := fun i => if i.val < n then v i else false

theorem advance {n : ℕ} (hs : 1 ≤ s) (hn : n < s) (v : Bits s) :
    Function.update (upto n v) (loc hs n)
      (upto n v (loc hs n) ^^ v (loc hs n)) = upto (n+1) v := by
  have hi : (loc hs n).val = n := min_eq_left (by omega)
  funext j
  by_cases he : j = loc hs n
  · subst j
    simp [upto,hi]
  rw [Function.update_of_ne he]
  have hj : j.val ≠ n := fun e => he (Fin.ext (e.trans hi.symm))
  simp only [upto,show (j.val < n+1) = (j.val < n) from propext (by omega)]

theorem part_action (hs : 1 ≤ s) (h : ∀ i, c i ≠ r i) (n : ℕ) (hn : n ≤ s) (x : Bits N) :
    run (part hs h n) (ket (join x (zeros s))) =
      ket (join x (upto n (mask c r x))) := by
  induction n with
  | zero =>
    have hz : upto 0 (mask c r x) = zeros s := by funext i; simp [upto,zeros]
    rw [hz]
    rfl
  | succ n ih =>
    have he : part hs h (n+1) = part hs h n ++ row h (loc hs n) := by
      simp [part,List.range_succ]
    rw [he,run_append,ih (by omega),set,advance hs hn]

theorem action (hs : 1 ≤ s) (h : ∀ i, c i ≠ r i) (x : Bits N) :
    run (program hs h) (ket (join x (zeros s))) = ket (join x (mask c r x)) := by
  have he : upto s (mask c r x) = mask c r x := by funext i; simp [upto,i.isLt]
  rw [program,part_action hs h s le_rfl,he]

theorem length (hs : 1 ≤ s) (h : ∀ i, c i ≠ r i) :
    (program hs h).length = s*5 := by
  simp [program,part,List.length_flatMap,row,triple]

end FourierSchur.OriginalAlphabet.Select

end
end
