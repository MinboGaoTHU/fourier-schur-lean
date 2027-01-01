import FourierSchur.AlphabetCircuits.ScheduleTM
import FourierSchur.PulseGeneration.EdgePhysical
import FourierSchur.SparsePulses.PlaceProgram
import FourierSchur.CircuitPrimitives.SmallUniformBlockAddress
import FourierSchur.PulseCircuits.Run
import FourierSchur.CircuitPrimitives.PulseCompactPhysical

-- Pulse Sparse Bridge Trajectory
section

/-!
# From dense oscillator errors to a sparse circuit on the two data words

The bound is uniform over arbitrary amplitudes and full dense intermediate
targets. It includes the complete sparse basis preparation and erasure.
This is the row-addressed digital stage of each pulse. The input and
output word-basis changes are separate gates.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparsePlace (rowWidth Controls control)
open PulseSlot (Header)
open PulseCompact (gridBits totalWidth defect)
open HaarDynamics (PulseChoice)
variable {p m k l K κ τ M N u t T : ℕ}

def totalRate (p k l K t T u τ n : ℕ) :=
  2*boundaryRate p t (2*u) + t*pulseRate p k l K t T u τ n

theorem sparse_trajectory (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T) (hu : 2 ≤ u)
    (h : totalWidth K 1 (2*T) (2*u) τ ≤ N) (U : Circuit N) :
    ∃ P : Circuit (gridBits 1 1 (2*u)), Gaussian u P ∧
      ∀ (dual : Bool) (y : ℕ → PulseChoice) (s : ℕ → BitVec (τ+2)),
      ∃ A : ℕ → Kernel p k l (2*u),
        (∀ i, PulseKernel p k l (t*K) hT P dual (y i) (s i) h U (A i)) ∧
        ∃ M, ∃ e : width (Words p k l) ≤ M, ∃ C : Circuit M,
          C.length ≤ K*totalRate p k l K t T u τ U.length ∧
          ∀ (v w : Data p k l) (x : ℕ → Vec p k l (2*u)), x 0 = vacuum (2*u) v →
            x t = vacuum (2*u) w →
            ‖defect C e (raw v) (raw w)‖ ≤ Real.sqrt t * costAlong A x t := by
  obtain ⟨P,hp,hh⟩ := schedule hs hK ht hk hl hT hu h U
  refine ⟨P,hp,fun dual y s => ?_⟩
  obtain ⟨A,ha,M,e,C,hc,he⟩ := hh dual y s
  obtain ⟨N',j,W,hw,hW⟩ := wrap he
  refine ⟨A,ha,N',j,W,hw.trans ?_,hW⟩
  refine (Nat.add_le_add (Nat.mul_le_mul_left 2 (boundary_bound hK hk hl _ _ _)) hc).trans_eq ?_
  unfold totalRate
  ring

theorem PulseKernel.reference {hT : 0 < T} {P : Circuit (gridBits 1 1 (2*u))}
    {dual : Bool} {y : PulseChoice} {s : BitVec (τ+2)}
    {h : totalWidth K 1 (2*T) (2*u) τ ≤ N} {U : Circuit N} {A : Kernel p k l (2*u)}
    (ha : PulseKernel p k l m hT P dual y s h U A) : Compared A ∧ Growth K A := by
  unfold PulseKernel at ha
  split at ha
  · obtain ⟨M,e,W,_,rfl⟩ := ha
    obtain ⟨D,_,hd⟩ := control W
    exact ⟨⟨_,_,_,_,_,_,reference_second p k K e W D hd _⟩,other_growth _ _ _ _ _ _⟩
  · obtain ⟨M,e,W,_,rfl⟩ := ha
    obtain ⟨D,_,hd⟩ := control W
    exact ⟨⟨_,_,_,_,_,_,reference_first p l K e W D hd _⟩,ordinary_growth _ _ _ _ _ _⟩

theorem cost_dense {A : ℕ → Kernel p k l κ} {x : ℕ → Vec p k l κ}
    {δ : ℕ → ℝ} (he : ∀ i < t, gap (A i) (x i) (x (i+1)) ≤ δ i) :
    costAlong A x t ≤ ∑ i ∈ Finset.range t, δ i :=
  Finset.sum_le_sum (fun i hi => he i (Finset.mem_range.mp hi))

end FourierSchur.PulseSparseBridge

end
end

-- Digital Pulse Edge TM Four Act
section

/-! # Nonzero occupations, vacuum and exact reset of the generated sparse Fourier layer

The state entering this layer can be a non-vacuum oscillator.  The
unconditional action statement is on the full row Hilbert space.
Specializing it to the columns of the sparse bridge keeps all digital
occupation labels, including superpositions of labels. -/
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
open PulseSparseBridge (column rowChange digitBits)
open PulseSparsePlace (rotate_run signal)
open RoutingRecord (Word)

def physicalPort (k m B p τ : ℕ) :=
  (transport (portMap k m B p τ)).symm

theorem fourRow_action (k m B p τ : ℕ) (q : Bool) (z : Space (rowWidth k m B (p+1) τ)) :
    run (fourRow k m B p τ q) (physicalPort k m B p τ z) =
      physicalPort k m B p τ (run (rotate k m B (p+1) τ (fourier (p+1) q)) z) := by
  apply (transport (portMap k m B p τ)).injective
  rw [← fourRow_exact,physicalPort,LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem fourRow_basis (p : ℕ) (q : Bool) (c : Header τ) (x : DataRow 0 k m B)
    (v : Space (gridBits 1 1 (p+1))) :
    run (fourRow k m B p τ q) (physicalPort k m B p τ (withRow c x v)) =
      physicalPort k m B p τ (withRow c x (run (fourier (p+1) q) v)) := by
  rw [fourRow_action,rotate_run]

theorem fourRow_restore (p : ℕ) (q : Bool) (c : Header τ) (x : DataRow 0 k m B)
    (v : Space (gridBits 1 1 (p+1))) :
    run (dagger (fourRow k m B p τ q))
        (physicalPort k m B p τ (withRow c x (run (fourier (p+1) q) v))) =
      physicalPort k m B p τ (withRow c x v) := by
  rw [← fourRow_basis,run_dagger,LinearIsometryEquiv.symm_apply_apply]

theorem fourRow_occupation (p : ℕ) (q : Bool) (c : Header τ) (x : DataRow 0 k m B)
    (a : Word (4*(p+1))) (P : Circuit (gridBits 1 1 (p+1))) :
    run (fourRow k m B p τ q)
        (physicalPort k m B p τ (withRow c x (run P (ket (digitBits a))))) =
      physicalPort k m B p τ (run (rowChange k m B τ P q) (ket (code (signal c a,x)))) := by
  rw [fourRow_basis,PulseSparseBridge.retained,column,run_append]

theorem fourRow_reverse (p : ℕ) (q : Bool) (c : Header τ) (x : DataRow 0 k m B)
    (a : Word (4*(p+1))) (P : Circuit (gridBits 1 1 (p+1))) :
    run (dagger (fourRow k m B p τ q))
        (physicalPort k m B p τ (withRow c x (column P q a))) =
      physicalPort k m B p τ (withRow c x (run P (ket (digitBits a)))) := by
  rw [column,run_append,fourRow_restore]

theorem fourRow_clean (p : ℕ) (q : Bool) (c : Header τ) (x : DataRow 0 k m B) :
    run (dagger (fourRow k m B p τ q))
      (physicalPort k m B p τ
        (withRow c x (run (fourier (p+1) q) (ket (NandCompiler.zeros _))))) =
      physicalPort k m B p τ (ket (code (signal (κ:=p+1) c 0,x))) := by
  rw [fourRow_restore,PulseSparsePlace.withRow_zero]

end FourierSchur.DigitalPulse.Edge

end
end

-- Original Alphabet Select TM
section

/-! # A single binary machine for all the controlled reads, including their adjoints -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Select
open Model EffectiveLibraryBits
open SmallUniform (indexed uniform_range uniform_triple)
open SmallEraseTM (parameters)
open NandCompiler (left right separate left_inj)
open SignalCopy (loc loc_fast)
open GridPrinter (fadd)
variable {s N : ℕ → ℕ} {c r : ∀ x, Fin (s x) → Fin (N x)}

def addr (hs : ∀ x, 1 ≤ s x) (c : ∀ x, Fin (s x) → Fin (N x)) (z : ℕ) :=
  (c z.unpair.1 (loc (hs z.unpair.1) z.unpair.2)).val

def gate (hs : ∀ x, 1 ≤ s x) (c : ∀ x, Fin (s x) → Fin (N x)) (z : ℕ) :=
  left (N z.unpair.1) (s z.unpair.1) (c z.unpair.1 (loc (hs z.unpair.1) z.unpair.2))

def step (hs : ∀ x, 1 ≤ s x) (h : ∀ x i, c x i ≠ r x i) (x i : ℕ) :=
  row (h x) (loc (hs x) i)

theorem step_uniform (hs : ∀ x, 1 ≤ s x) (h : ∀ x i, c x i ≠ r x i)
    (hf : Fast s) (hN : Fast N) (hc : Fast (addr hs c)) (hr : Fast (addr hs r)) :
    Generation.Uniform parameters (fun z => N z.unpair.1+s z.unpair.1)
      (indexed (step hs h)) := by
  have hm := hN.comp TMPair.unpair.fst
  exact uniform_triple (i:=gate hs c) (j:=gate hs r) (k:=SignalCopy.dest N hs)
    (fadd hm (hf.comp TMPair.unpair.fst)) hc hr (fadd hm (loc_fast hs hf))
    (fun _ => (left_inj _ _).ne (h _ _)) (fun _ => separate _ _ _ _)
    (fun _ => separate _ _ _ _)

theorem uniform (hs : ∀ x, 1 ≤ s x) (h : ∀ x i, c x i ≠ r x i)
    (hf : Fast s) (hN : Fast N) (hc : Fast (addr hs c)) (hr : Fast (addr hs r)) :
    Generation.Uniform parameters (fun x => N x+s x)
      (fun x => program (hs x) (h x)) := by
  refine uniform_range (step hs h) (fadd hN hf) hf ?_ (step_uniform hs h hf hN hc hr)
  intro x
  change s x ≤ (program (hs x) (h x)).length
  rw [length]
  omega

end FourierSchur.OriginalAlphabet.Select

end
end

-- Pulse Sparse Rotate Sum
section

/-!
# Expanding a product in a noncommutative algebra

Rows are taken in a fixed order. Each address occurs once, but there
is no commutativity assumption on the intervening work-space matrices.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseRotate
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge
open scoped Classical InnerProductSpace

open Finset
variable {I X R : Type} [Fintype I] [Fintype X] [DecidableEq I] [Semiring R]

def swapValue (i : I) : ((I → X) × X) ≃ ((I → X) × X) where
  toFun a := (Function.update a.1 i a.2,a.1 i)
  invFun a := (Function.update a.1 i a.2,a.1 i)
  left_inv a := by simp
  right_inv a := by simp

def absent (x : X) (ts : List I) (f : I → X) := ∀ i ∉ ts, f i = x

omit [Fintype I] [Fintype X] in
theorem absent_step (x b : X) (ts : List I) (i : I) (hi : i ∉ ts) (f : I → X) :
    absent x ts (Function.update f i b) ↔ b = x ∧ absent x (i::ts) f := by
  constructor
  · intro h
    refine ⟨by simpa using h i hi,?_⟩
    intro j hj
    have hh := h j (fun ht => hj (List.mem_cons_of_mem _ ht))
    rwa [Function.update_of_ne (show j ≠ i from fun he => hj (by simp [he]))] at hh
  · rintro ⟨rfl,h⟩ j hj
    by_cases he : j = i
    · simp [he]
    rw [Function.update_of_ne he]
    exact h j (by simp [he,hj])

omit [Fintype I] [Fintype X] [Semiring R] in
theorem rest_update (ts : List I) (i : I) (hi : i ∉ ts) (F : I → X → R) (f : I → X) (b : X) :
    ts.map (fun j => F j (Function.update f i b j)) = ts.map (fun j => F j (f j)) := by
  apply List.map_congr_left
  intro j hj
  rw [Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))]

theorem ordered_sum (x : X) (ts : List I) (hn : ts.Nodup) (F : I → X → R) :
    (ts.map (fun i => ∑ b, F i b)).prod =
      ∑ f : I → X, if absent x ts f then (ts.map (fun i => F i (f i))).prod else 0 := by
  induction ts with
  | nil =>
    have h (f : I → X) : absent x [] f ↔ f = fun _ => x := by simp [absent,funext_iff]
    simp [h]
  | cons i ts ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hn
    rw [List.map_cons,List.prod_cons,ih ht,Finset.mul_sum]
    let G : (I → X) × X → R := fun z =>
      F i z.2 * (if absent x ts z.1 then (ts.map (fun j => F j (z.1 j))).prod else 0)
    calc
      _ = ∑ z, G z := by simp only [Fintype.sum_prod_type,G,Finset.sum_mul]
      _ = ∑ z, G (swapValue i z) := (Equiv.sum_comp (swapValue i) G).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro f _
        simp only [G,swapValue,Equiv.coe_fn_mk,absent_step x _ ts i hi,rest_update ts i hi,
          List.map_cons,List.prod_cons]
        rw [Finset.sum_eq_single x]
        · by_cases he : absent x (i::ts) f <;> simp [he]
        · intro b _ hb
          simp [hb]
        · simp

theorem ordered_all (x : X) (ts : List I) (hn : ts.Nodup) (ha : ∀ i, i ∈ ts)
    (F : I → X → R) :
    (ts.map (fun i => ∑ b, F i b)).prod =
      ∑ f : I → X, (ts.map (fun i => F i (f i))).prod := by
  rw [ordered_sum x ts hn F]
  exact Finset.sum_congr rfl fun f _ => if_pos (fun i hi => (hi (ha i)).elim)

end FourierSchur.PulseSparseRotate

end
end

-- Pulse Sparse Rotate Product
section

/-! # Scalar weights and simultaneous bra and ket sums on a row sweep -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseRotate
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge
open scoped Classical InnerProductSpace

open Finset
open scoped ComplexConjugate
variable {I X J : Type} [Fintype J] [DecidableEq J]

abbrev Square (J : Type) := Matrix J J ℂ

theorem smul_prod (ts : List I) (w : I → ℂ) (F : I → Square J) :
    (ts.map (fun i => w i • F i)).prod = (ts.map w).prod • (ts.map F).prod := by
  induction ts with
  | nil => simp
  | cons i ts ih =>
    rw [List.map_cons,List.prod_cons,ih,Matrix.smul_mul,Matrix.mul_smul]
    simp only [List.map_cons,List.prod_cons,mul_smul]

variable [Fintype I] [DecidableEq I] [Fintype X]

theorem product_expansion (x : X) (ts : List I) (hn : ts.Nodup) (ha : ∀ i, i ∈ ts)
    (w : I → X → ℂ) (F : I → X → Square J) :
    (ts.map (fun i => ∑ b, w i b • F i b)).prod =
      ∑ f : I → X, (∏ i, w i (f i)) • (ts.map (fun i => F i (f i))).prod := by
  rw [ordered_all x ts hn ha (fun i b => w i b • F i b)]
  apply Finset.sum_congr rfl
  intro f _
  have ht : ts.toFinset = Finset.univ := by ext i; simp [ha i]
  rw [smul_prod ts (fun i => w i (f i)) (fun i => F i (f i)),
    ← List.prod_toFinset _ hn,ht]

theorem two_sided (x : X) (ts : List I) (hn : ts.Nodup) (ha : ∀ i, i ∈ ts)
    (a b : I → X → ℂ) (F : I → X → X → Square J) :
    (ts.map (fun i => ∑ z, ∑ w, (a i z * conj (b i w)) • F i z w)).prod =
      ∑ z : I → X, ∑ w : I → X, ((∏ i, a i (z i)) * conj (∏ i, b i (w i))) •
        (ts.map (fun i => F i (z i) (w i))).prod := by
  let e := Equiv.arrowProdEquivProdArrow I (fun _ => X) (fun _ => X)
  let W := fun i (u : X × X) => a i u.1 * conj (b i u.2)
  let H := fun i (u : X × X) => F i u.1 u.2
  have hp := product_expansion (x,x) ts hn ha W H
  simp only [W,H,Fintype.sum_prod_type] at hp
  rw [hp]
  let G := fun u : (I → X) × (I → X) =>
    ((∏ i, a i (u.1 i)) * conj (∏ i, b i (u.2 i))) •
      (ts.map (fun i => F i (u.1 i) (u.2 i))).prod
  refine Eq.trans ?_ (show ∑ u, G u = _ from Fintype.sum_prod_type G)
  rw [← Equiv.sum_comp e G]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.prod_mul_distrib,← map_prod]
  rfl

end FourierSchur.PulseSparseRotate

end
end

-- Pulse Sparse Rotate Gate
section

/-! # The exact pre- and post-circuits with arbitrary shared scratch -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseRotate
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge
open scoped Classical InnerProductSpace

open PulseSparsePlace (tailBits rowWidth signal InBasis withRow)
open PulseCompact (gridBits defect)
open PulseRoutePlace (DataRow)
open PulseSlot (Header)
open Control (flat place pack)
open ShuffleLift (slot)
open scoped ComplexConjugate
variable {n M κ k m B τ : ℕ}

def wires (e : n ≤ M) : Layout M n (M-n) :=
  (flat n (M-n)).trans (finCongr (Nat.add_sub_of_le e))

def extend (e : n ≤ M) (C : Circuit n) := place (wires e) C

theorem extend_length (e : n ≤ M) (C : Circuit n) : (extend e C).length = C.length :=
  Control.place_length _ _

theorem extend_action (e : n ≤ M) (C : Circuit n) (v : Space n) :
    run (extend e C) (ReachPad e v) = ReachPad e (run C v) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le e
  have aux (b : ℕ) (h : n+b = n+a) :
      place ((flat n b).trans (finCongr h)) C = place (flat n a) C := by
    obtain rfl := Nat.add_left_cancel h
    rfl
  rw [extend,wires,aux,ReachPad_add]
  exact CountLayout.active (flat n a) C v

def rotated (e : n ≤ M) (P : Circuit n) (V : Circuit M) : Circuit M :=
  extend e P ++ V ++ dagger (extend e P)

theorem rotated_length (e : n ≤ M) (P : Circuit n) (V : Circuit M) :
    (rotated e P V).length = 2*P.length + V.length := by
  rw [rotated,append_cost,append_cost,dagger_cost,extend_length]
  omega

theorem rotated_clean (e : n ≤ M) (P : Circuit n) (V : Circuit M) :
    InBasis P e V (rotated e P V) := by
  intro x y
  rw [defect,defect,rotated,run_append,run_append,run_dagger,
    ← (run (extend e P)).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,
    extend_action,extend_action]

theorem rotated_entry (e : n ≤ M) (P : Circuit n) (V : Circuit M) (x y : Space M) :
    ⟪y,run (rotated e P V) x⟫_ℂ = ⟪run (extend e P) y,run V (run (extend e P) x)⟫_ℂ := by
  rw [rotated,run_append,run_append,run_dagger,LinearIsometryEquiv.inner_map_eq_flip]

theorem slot_tail (e : n ≤ M) (s : Bits (M-n)) (x : Bits n) :
    slot (wires e) s (ket x) = ket (tailBits (Nat.add_sub_of_le e) x s) := by
  rw [ShuffleLift.slot_ket]
  rfl

def amp (P : Circuit (gridBits 1 1 κ)) (q : Bool) (a b : Word (4*κ)) :=
  column P q a (digitBits b)

theorem four_columns (P : Circuit (gridBits 1 1 κ)) (q : Bool) (a : Word (4*κ)) :
    column P q a = ∑ b : Word (4*κ), amp P q a b • ket (digitBits b) := by
  exact (expand _).symm.trans ((Equiv.sum_comp (digitEquiv κ)
    (fun x => column P q a x • ket x)).symm)

def rowKet (h : rowWidth k m B κ τ ≤ M) (c : Header τ) (x : DataRow 0 k m B)
    (a : Word (4*κ)) (s : Bits (M-rowWidth k m B κ τ)) :=
  ket (tailBits (Nat.add_sub_of_le h) (code (signal c a,x)) s)

theorem retained_dirty (h : rowWidth k m B κ τ ≤ M) (P : Circuit (gridBits 1 1 κ))
    (q : Bool) (c : Header τ) (x : DataRow 0 k m B) (a : Word (4*κ))
    (s : Bits (M-rowWidth k m B κ τ)) :
    run (extend h (rowChange k m B τ P q)) (rowKet h c x a s) =
      ∑ b : Word (4*κ), amp P q a b • rowKet h c x b s := by
  rw [rowKet,← slot_tail h,extend,ShuffleLift.slot_run,retained,four_columns]
  simp only [map_sum,map_smul,digit_row,slot_tail,rowKet]

end FourierSchur.PulseSparseRotate

end
end

-- Pulse Sparse Rotate Row
section

/-! # Exact conjugation formula for all active and passive row matrices -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseRotate
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge
open scoped Classical InnerProductSpace

open PulseSparsePlace (rowWidth signal)
open PulseCompact (gridBits)
open PulseRoutePlace (DataRow)
open PulseSlot (Header)
open scoped ComplexConjugate
variable {κ k m B τ M : ℕ}

theorem amp_orthogonal (P : Circuit (gridBits 1 1 κ)) (q : Bool) (a b : Word (4*κ)) :
    ∑ z, amp P q a z * conj (amp P q b z) = if a = b then 1 else 0 := by
  have h := column_inner P q b a
  rw [PiLp.inner_apply,← Equiv.sum_comp (digitEquiv κ)] at h
  simp only [RCLike.inner_apply,eq_comm (a:=b) (b:=a)] at h
  exact h

abbrev Scratch (k m B κ τ M : ℕ) := Bits (M-rowWidth k m B κ τ)

def rowMatrix (h : rowWidth k m B κ τ ≤ M) (V : Circuit M) (c : Header τ)
    (x y : DataRow 0 k m B) (a b : Word (4*κ)) : Square (Scratch k m B κ τ M) :=
  Matrix.of fun s t => ⟪rowKet h c y b t,run V (rowKet h c x a s)⟫_ℂ

theorem row_conjugate (h : rowWidth k m B κ τ ≤ M) (V : Circuit M) (c : Header τ)
    (P : Circuit (gridBits 1 1 κ)) (q : Bool)
    (x y : DataRow 0 k m B) (a b : Word (4*κ)) :
    rowMatrix h (rotated h (rowChange k m B τ P q) V) c x y a b =
      ∑ z, ∑ w, (amp P q a z * conj (amp P q b w)) • rowMatrix h V c x y z w := by
  apply Matrix.ext
  intro s t
  simp only [rowMatrix,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [rotated_entry,retained_dirty,retained_dirty,map_sum,inner_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [map_smul,inner_smul_right,sum_inner,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [inner_smul_left,mul_assoc]

theorem passive_conjugate {S : Type} [Fintype S] [DecidableEq S]
    (P : Circuit (gridBits 1 1 κ)) (q : Bool) (a b : Word (4*κ)) :
    (if a = b then (1 : Square S) else 0) =
    ∑ z : Word (4*κ), ∑ w : Word (4*κ),
      (amp P q a z * conj (amp P q b w)) • (if z = w then (1 : Square S) else 0) := by
  calc
    _ = (∑ z, amp P q a z * conj (amp P q b z)) • (1 : Square S) := by
      rw [amp_orthogonal]
      split <;> simp
    _ = _ := by
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_eq_single z]
      · simp
      · intro w _ hw
        simp [Ne.symm hw]
      · simp

end FourierSchur.PulseSparseRotate

end
end

-- Pulse Sparse Rotate Matrix
section

/-! # A sweep is an ordered product of matrices on the shared scratch -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseRotate
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge
open scoped Classical InnerProductSpace

open PulseSparse (Modes request occupied)
open PulseSparsePlace (rowWidth signal tailBits)
open PulseRoute (Source mask)
open PulseSlot (Header)
open scoped ComplexConjugate
variable {p κ k m K B τ M : ℕ}

def factor (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (V : Circuit M) (c : Header τ)
    (x y : Source p 0 k) (i : Word p) (a b : Word (4*κ)) : Square (Scratch k m B κ τ M) :=
  if i ∈ occupied (request K x) then
    rowMatrix h V c (subword m B i x) (subword m B i y) a b
  else if a = b then 1 else 0

def product (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (V : Circuit M) (c : Header τ)
    (x y : Source p 0 k) (z w : Modes p (4*κ)) (ts : List (Word p)) :=
  (ts.map (fun i => factor K h V c x y i (z i) (w i))).prod

theorem product_cons (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (V : Circuit M)
    (c : Header τ) (x y : Source p 0 k) (z w : Modes p (4*κ)) (i : Word p)
    (ts : List (Word p)) :
    product K h V c x y z w (i::ts) =
      factor K h V c x y i (z i) (w i) * product K h V c x y z w ts := rfl

theorem product_apply (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (V : Circuit M)
    (c : Header τ) (x y : Source p 0 k) (z w : Modes p (4*κ)) (ts : List (Word p))
    (s t : Scratch k m B κ τ M) :
    product K h V c x y z w ts s t =
      if ∀ i ∈ ts, i ∉ occupied (request K x) → z i = w i then
        transfer h V ((ts.filter (fun i => decide (i ∈ occupied (request K x)))).map
          (fun i => (addressPort m B c z x i,addressPort m B c w y i))) s t
      else 0 := by
  induction ts generalizing s with
  | nil =>
    simp [product,Matrix.one_apply,transfer,eq_comm]
  | cons i ts ih =>
    rw [product_cons,factor,List.filter_cons]
    simp only [List.forall_mem_cons,decide_eq_true_eq]
    by_cases hi : i ∈ occupied (request K x)
    · simp only [hi,not_true_eq_false,false_implies,true_and,if_true,List.map_cons]
      rw [Matrix.mul_apply]
      by_cases ht : ∀ j ∈ ts, j ∉ occupied (request K x) → z j = w j
      · rw [if_pos ht,transfer]
        apply Finset.sum_congr rfl
        intro r _
        rw [ih,if_pos ht,rowMatrix,Matrix.of_apply]
        exact congrArg (· * _) (ExactThree.ket_inner _ _)
      · rw [if_neg ht]
        apply Finset.sum_eq_zero
        intro r _
        rw [ih,if_neg ht,mul_zero]
    · simp only [hi,not_false_eq_true,true_implies,if_false]
      by_cases he : z i = w i
      · simp only [if_pos he,one_mul,and_iff_right he]
        exact ih s
      · rw [if_neg he,zero_mul,if_neg (fun ht => he ht.1)]
        rfl

def dataMatch (K B : ℕ) (x y : Source p 0 k) :=
  mask x = mask y ∧ saved B (request K x) x = saved B (request K x) y

theorem kernel_product (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (V : Circuit M)
    (c : Header τ) (x y : Source p 0 k) (z w : Modes p (4*κ)) :
    rowKernel K h V c z w x y =
      if dataMatch K B x y then
        product K h V c x y z w (List.finRange (2^p)) (zeros _) (zeros _)
      else 0 := by
  rw [rowKernel,addresses_eq,product_apply]
  simp only [List.mem_finRange,true_implies]
  by_cases hd : dataMatch K B x y
  · rw [if_pos hd]
    by_cases ha : ∀ i, i ∉ occupied (request K x) → z i = w i
    · rw [if_pos (show Compatible B (request K x) z w x y from ⟨ha,hd⟩),if_pos ha]
    · rw [if_neg (show ¬ Compatible B (request K x) z w x y from fun he => ha he.1),if_neg ha]
  · rw [if_neg (show ¬ Compatible B (request K x) z w x y from fun he => hd he.2),if_neg hd]

end FourierSchur.PulseSparseRotate

end
end

-- Pulse Sparse Rotate Logical
section

/-! # Factorwise conjugation on every logical address, with shared work -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseRotate
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge
open scoped Classical InnerProductSpace

open PulseSparse (Modes request occupied)
open PulseSparsePlace (rowWidth)
open PulseCompact (gridBits)
open PulseRoute (Source)
open PulseSlot (Header)
open scoped ComplexConjugate
variable {p κ k l m K B τ M : ℕ}

def tensor (P : Circuit (gridBits 1 1 κ)) (q : Bool) (z v : Modes p (4*κ)) :=
  ∏ i, amp P q (z i) (v i)

theorem factor_conjugate (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (V : Circuit M)
    (P : Circuit (gridBits 1 1 κ)) (q : Bool) (c : Header τ)
    (x y : Source p 0 k) (i : Word p) (a b : Word (4*κ)) :
    factor K h (rotated h (rowChange k m B τ P q) V) c x y i a b =
      ∑ u, ∑ v, (amp P q a u * conj (amp P q b v)) • factor K h V c x y i u v := by
  by_cases hi : i ∈ occupied (request K x)
  · simp only [factor,if_pos hi]
    exact row_conjugate _ _ _ _ _ _ _ _ _
  · simp only [factor,if_neg hi]
    exact passive_conjugate _ _ _ _

theorem product_conjugate (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (V : Circuit M)
    (P : Circuit (gridBits 1 1 κ)) (q : Bool) (c : Header τ)
    (x y : Source p 0 k) (z w : Modes p (4*κ)) :
    product K h (rotated h (rowChange k m B τ P q) V) c x y z w (List.finRange (2^p)) =
    ∑ u, ∑ v, (tensor P q z u * conj (tensor P q w v)) •
      product K h V c x y u v (List.finRange (2^p)) := by
  simp only [product,factor_conjugate K h V P q c x y]
  exact two_sided 0 _ (List.nodup_finRange _) List.mem_finRange
    (fun i => amp P q (z i)) (fun i => amp P q (w i)) (factor K h V c x y)

theorem rowKernel_conjugate (K : ℕ) (h : rowWidth k m B κ τ ≤ M) (V : Circuit M)
    (P : Circuit (gridBits 1 1 κ)) (q : Bool) (c : Header τ)
    (x y : Source p 0 k) (z w : Modes p (4*κ)) :
    rowKernel K h (rotated h (rowChange k m B τ P q) V) c z w x y =
      ∑ u, ∑ v, (tensor P q z u * conj (tensor P q w v)) * rowKernel K h V c u v x y := by
  by_cases hd : dataMatch K B x y
  · simp only [kernel_product,if_pos hd,product_conjugate K h V P q c x y,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul]
  · simp [kernel_product,hd]

def Change (P : Circuit (gridBits 1 1 κ)) (q : Bool) (A D : Kernel p k l κ) : Prop :=
  ∀ i j, A i j = ∑ u, ∑ v, (tensor P q i.1 u * conj (tensor P q j.1 v)) * D (u,i.2) (v,j.2)

theorem first_change (p l K : ℕ) (h : rowWidth k m B κ τ ≤ M) (V : Circuit M)
    (P : Circuit (gridBits 1 1 κ)) (q : Bool) (c : Header τ) :
    Change P q (ordinary p l K h (rotated h (rowChange k m B τ P q) V) c)
      (ordinary p l K h V c) := by
  intro i j
  by_cases he : i.2.2 = j.2.2
  · simp only [ordinary,if_pos he]
    exact rowKernel_conjugate _ _ _ _ _ _ _ _ _ _
  · simp [ordinary,he]

theorem second_change (p k K : ℕ) (h : rowWidth l m B κ τ ≤ M) (V : Circuit M)
    (P : Circuit (gridBits 1 1 κ)) (q : Bool) (c : Header τ) :
    Change P q (other p k K h (rotated h (rowChange l m B τ P q) V) c)
      (other p k K h V c) := by
  intro i j
  by_cases he : i.2.1 = j.2.1
  · simp only [other,if_pos he]
    exact rowKernel_conjugate _ _ _ _ _ _ _ _ _ _
  · simp [other,he]

end FourierSchur.PulseSparseRotate

end
end

-- Pulse Sparse Rotate Unit
section

/-! # Unitary tensor change on all logical modes and arbitrary attached data -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseRotate
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge
open scoped Classical InnerProductSpace

open PulseSparse (Modes)
open PulseCompact (gridBits)
open scoped ComplexConjugate
variable {p κ k l : ℕ}

theorem tensor_orthogonal (P : Circuit (gridBits 1 1 κ)) (q : Bool)
    (z w : Modes p (4*κ)) :
    ∑ v, tensor P q z v * conj (tensor P q w v) = if z = w then 1 else 0 := by
  have he := Fintype.prod_sum (fun i : Word p => fun b : Word (4*κ) =>
    amp P q (z i) b * conj (amp P q (w i) b))
  simp only [Finset.prod_mul_distrib,amp_orthogonal] at he
  simp only [tensor,map_prod,← he]
  by_cases hw : z = w
  · simp [hw]
  rw [if_neg hw]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

def turn (P : Circuit (gridBits 1 1 κ)) (q : Bool) (x : Vec p k l κ) : Vec p k l κ :=
  WithLp.toLp 2 fun i => ∑ u : Modes p (4*κ), x (u,i.2) * tensor P q u i.1

theorem turn_apply (P : Circuit (gridBits 1 1 κ)) (q : Bool) (x : Vec p k l κ)
    (i : Dense p k l κ) : turn P q x i = ∑ u, x (u,i.2) * tensor P q u i.1 := rfl

theorem sum_turn (P : Circuit (gridBits 1 1 κ)) (q : Bool) (x : Vec p k l κ)
    (f : Dense p k l κ → ℂ) :
    ∑ i, turn P q x i * f i =
      ∑ i, x i * ∑ u, tensor P q i.1 u * f (u,i.2) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [turn_apply,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem sum_turn_conj (P : Circuit (gridBits 1 1 κ)) (q : Bool) (x : Vec p k l κ)
    (f : Dense p k l κ → ℂ) :
    ∑ i, conj (turn P q x i) * f i =
      ∑ i, conj (x i) * ∑ u, conj (tensor P q i.1 u) * f (u,i.2) := by
  simpa only [map_sum,map_mul,starRingEnd_self_apply] using
    congrArg (starRingEnd ℂ) (sum_turn P q x (fun i => conj (f i)))

theorem inner_turn (P : Circuit (gridBits 1 1 κ)) (q : Bool) (x y : Vec p k l κ) :
    ⟪turn P q y,turn P q x⟫_ℂ = ⟪y,x⟫_ℂ := by
  simp only [PiLp.inner_apply,RCLike.inner_apply]
  rw [sum_turn P q x (fun i => conj (turn P q y i))]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (x i * ·)
  simp only [turn_apply,map_sum,map_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ w, conj (y (w,i.2)) * ∑ u, tensor P q i.1 u * conj (tensor P q w u) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [tensor_orthogonal]

theorem turn_norm (P : Circuit (gridBits 1 1 κ)) (q : Bool) (x : Vec p k l κ) :
    ‖turn P q x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ),inner_turn,inner_self_eq_norm_sq]

theorem turn_vacuum (P : Circuit (gridBits 1 1 κ)) (q : Bool)
    (v : PulseSparseBridge.Data p k l) (i : Dense p k l κ) :
    turn P q (vacuum κ v) i = v i.2 * tensor P q 0 i.1 := by
  simp [turn_apply,vacuum]

end FourierSchur.PulseSparseRotate

end
end

-- Pulse Sparse Rotate Inner
section

/-! # Exact defect identity before and after the full oscillator change of basis -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseRotate
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge
open scoped Classical InnerProductSpace

open PulseCompact (gridBits defect)
open PulseSparsePlace (rowWidth Controls)
open PulseSlot (Header)
open scoped ComplexConjugate
variable {p κ k l m K B τ M : ℕ}

theorem bilinear (A : Kernel p k l κ) (x y : Vec p k l κ) :
    ⟪y,act A x⟫_ℂ = ∑ i, x i * ∑ j, conj (y j) * A i j := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply,act_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Change.inner_eq {P : Circuit (gridBits 1 1 κ)} {q : Bool} {A D : Kernel p k l κ}
    (ha : Change P q A D) (x y : Vec p k l κ) :
    ⟪y,act A x⟫_ℂ = ⟪turn P q y,act D (turn P q x)⟫_ℂ := by
  rw [bilinear,bilinear,sum_turn P q x (fun i => ∑ j, conj (turn P q y j) * D i j)]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (x i * ·)
  conv_rhs =>
    enter [2,u]
    rw [sum_turn_conj P q y (fun j => D (u,i.2) j)]
  simp only [ha i,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Change.gap_eq {P : Circuit (gridBits 1 1 κ)} {q : Bool} {A D : Kernel p k l κ}
    (ha : Change P q A D) (x y : Vec p k l κ) :
    gap A x y = gap D (turn P q x) (turn P q y) := by
  rw [gap,gap,turn_norm,turn_norm,ha.inner_eq]

theorem first_reference (p l K : ℕ) (h : rowWidth k m B κ τ ≤ M) (V : Circuit M)
    (P : Circuit (gridBits 1 1 κ)) (q : Bool) (c : Header τ)
    (D : Circuit (M+1)) (hd : Controls V D) (x y : Vec p k l κ) :
    gap (ordinary p l K h (rotated h (rowChange k m B τ P q) V) c) x y =
      ‖defect (referenceProgram p l h D) (Nat.le_add_right _ _)
        (amplitudes (before m K B c) (turn P q x))
        (amplitudes (before m K B c) (turn P q y))‖ := by
  rw [(first_change p l K h V P q c).gap_eq,(reference_first p l K h V D hd c).error]

theorem second_reference (p k K : ℕ) (h : rowWidth l m B κ τ ≤ M) (V : Circuit M)
    (P : Circuit (gridBits 1 1 κ)) (q : Bool) (c : Header τ)
    (D : Circuit (M+1)) (hd : Controls V D) (x y : Vec p k l κ) :
    gap (other p k K h (rotated h (rowChange l m B τ P q) V) c) x y =
      ‖defect (referenceProgram p k h D) (Nat.le_add_right _ _)
        (amplitudes (after m K B c) (turn P q x))
        (amplitudes (after m K B c) (turn P q y))‖ := by
  rw [(second_change p k K h V P q c).gap_eq,(reference_second p k K h V D hd c).error]

end FourierSchur.PulseSparseRotate

end
end

-- Pulse Sparse Rotate Pulse
section

/-!
# Explicit left and right row circuits for each pulse

The caller supplies both digital gates. They may include read-only
coordinate copies or other work registers. Only their actual lengths
and widths enter this construction.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseRotate
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge
open scoped Classical InnerProductSpace

open PulseCompact (gridBits defect)
open PulseSparsePlace (rowWidth Controls localCost)
open PulseSlot (Header header)
open HaarDynamics (PulseChoice)
variable {p m k l K κ τ M N B u t T : ℕ}

def stage (p K : ℕ) (f : rowWidth k m B κ τ ≤ M) (g : rowWidth l m B κ τ ≤ N)
    (U : Circuit M) (V : Circuit N) (P : Circuit (gridBits 1 1 κ))
    (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2)) : Kernel p k l κ :=
  if y.1 then other p k K g (rotated g (rowChange l m B τ P y.2.2.1) V) (header dual y s)
  else ordinary p l K f (rotated f (rowChange k m B τ P y.2.2.1) U) (header dual y s)

def coordinateStage (p K : ℕ) (f : rowWidth k m B κ τ ≤ M) (g : rowWidth l m B κ τ ≤ N)
    (U : Circuit M) (V : Circuit N) (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2)) :
    Kernel p k l κ :=
  if y.1 then other p k K g V (header dual y s)
  else ordinary p l K f U (header dual y s)

theorem stage_gap (f : rowWidth k m B κ τ ≤ M) (g : rowWidth l m B κ τ ≤ N)
    (U : Circuit M) (V : Circuit N) (P : Circuit (gridBits 1 1 κ))
    (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2)) (K : ℕ) (x z : Vec p k l κ) :
    gap (stage p K f g U V P dual y s) x z =
      gap (coordinateStage p K f g U V dual y s) (turn P y.2.2.1 x) (turn P y.2.2.1 z) := by
  rw [stage,coordinateStage]
  split
  · exact (second_change _ _ _ _ _ _ _ _).gap_eq _ _
  · exact (first_change _ _ _ _ _ _ _ _).gap_eq _ _

def perStep (p K t T u τ a b : ℕ) :=
  overhead p (Nat.clog 2 K) t T (2*u) τ (2*localCost u + max a b)

theorem stages (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t) (hk : k ≤ K) (hl : l ≤ K)
    (hT : 0 < T) (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2)) :
    Compiled (t*K) K (stage p K f g U V P dual y s) (K*perStep p K t T u τ U.length V.length) := by
  rw [stage]
  split
  · apply (compiled_second hs hK ht hk hl hT _ _ _).mono
    rw [rotated_length]
    exact Nat.mul_le_mul_left K (Nat.add_le_add_left (PulseSparsePlace.rate_mono _ _ _ _ _ _
      (Nat.add_le_add (Nat.mul_le_mul_left 2 (hp.length _ _ _ _ _)) (le_max_right _ _))) _)
  · apply (compiled_first hs hK ht hk hl hT _ _ _).mono
    rw [rotated_length]
    exact Nat.mul_le_mul_left K (Nat.add_le_add_left (PulseSparsePlace.rate_mono _ _ _ _ _ _
      (Nat.add_le_add (Nat.mul_le_mul_left 2 (hp.length _ _ _ _ _)) (le_max_left _ _))) _)

theorem physical_path (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t) (hk : k ≤ K) (hl : l ≤ K)
    (hT : 0 < T) (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : ℕ → PulseChoice) (s : ℕ → BitVec (τ+2)) :
    ∃ A, ∃ e : width (Basis p (t*K) k l (2*u)) ≤ A, ∃ C : Circuit A,
      C.length ≤ t*(K*perStep p K t T u τ U.length V.length) ∧
      Track 0 K t (fun i => stage p K f g U V P dual (y i) (s i)) e C := by
  obtain ⟨A,e,C,hc,he⟩ := trajectory 0 K t (t*K) _ _ (by simp)
    (fun i _ => stages hs hK ht hk hl hT f g U V hp dual (y i) (s i))
  exact ⟨A,e,C,by simpa using hc,he⟩

end FourierSchur.PulseSparseRotate

end
end

-- Pulse Sparse Rotate Schedule
section

/-!
# Sparse time sequence charged against dense digital reference circuits

The full dense word and oscillator amplitudes can be correlated at every
time. Only the initial and final digits are required to be the vacuum.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseRotate
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge
open scoped Classical InnerProductSpace

open PulseCompact (gridBits defect)
open PulseSparsePlace (rowWidth Controls)
open PulseSlot (header)
open HaarDynamics (PulseChoice)
variable {p m k l K κ τ M N B u t T : ℕ}

def digitalError (K : ℕ) (f : rowWidth k m B κ τ ≤ M) (g : rowWidth l m B κ τ ≤ N)
    (U : Circuit M) (V : Circuit N) (P : Circuit (gridBits 1 1 κ))
    (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2)) (x z : Vec p k l κ) :=
  gap (coordinateStage p K f g U V dual y s) (turn P y.2.2.1 x) (turn P y.2.2.1 z)

theorem digital_first (K : ℕ) (f : rowWidth k m B κ τ ≤ M) (g : rowWidth l m B κ τ ≤ N)
    (U : Circuit M) (V : Circuit N) (P : Circuit (gridBits 1 1 κ))
    (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2)) (x z : Vec p k l κ)
    (hy : y.1 = false) (D : Circuit (M+1)) (hd : Controls U D) :
    digitalError K f g U V P dual y s x z =
      ‖defect (referenceProgram p l f D) (Nat.le_add_right _ _)
        (amplitudes (before m K B (header dual y s)) (turn P y.2.2.1 x))
        (amplitudes (before m K B (header dual y s)) (turn P y.2.2.1 z))‖ := by
  rw [digitalError,coordinateStage,if_neg (by simp [hy]),(reference_first p l K f U D hd _).error]

theorem digital_second (K : ℕ) (f : rowWidth k m B κ τ ≤ M) (g : rowWidth l m B κ τ ≤ N)
    (U : Circuit M) (V : Circuit N) (P : Circuit (gridBits 1 1 κ))
    (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2)) (x z : Vec p k l κ)
    (hy : y.1 = true) (D : Circuit (N+1)) (hd : Controls V D) :
    digitalError K f g U V P dual y s x z =
      ‖defect (referenceProgram p k g D) (Nat.le_add_right _ _)
        (amplitudes (after m K B (header dual y s)) (turn P y.2.2.1 x))
        (amplitudes (after m K B (header dual y s)) (turn P y.2.2.1 z))‖ := by
  rw [digitalError,coordinateStage,if_pos hy,(reference_second p k K g V D hd _).error]

def price (p K t T u τ a b : ℕ) :=
  2*boundaryRate p t (2*u) + t*perStep p K t T u τ a b

theorem schedule (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t) (hk : k ≤ K) (hl : l ≤ K)
    (hT : 0 < T) (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : ℕ → PulseChoice) (s : ℕ → BitVec (τ+2)) :
    ∃ A, ∃ e : width (Words p k l) ≤ A, ∃ C : Circuit A,
      C.length ≤ K*price p K t T u τ U.length V.length ∧
      ∀ (v w : PulseSparseBridge.Data p k l) (x : ℕ → Vec p k l (2*u)),
        x 0 = vacuum (2*u) v → x t = vacuum (2*u) w →
        ‖defect C e (raw v) (raw w)‖ ≤
          Real.sqrt t * ∑ i ∈ Finset.range t, digitalError K f g U V P dual (y i) (s i)
            (x i) (x (i+1)) := by
  obtain ⟨M',j,D,hD,hj⟩ := physical_path hs hK ht hk hl hT f g U V hp dual y s
  obtain ⟨A,e,C,hc,he⟩ := wrap hj
  refine ⟨A,e,C,hc.trans ?_,fun v w x hx hz => (he v w x hx hz).trans_eq ?_⟩
  · refine (Nat.add_le_add (Nat.mul_le_mul_left 2 (boundary_bound hK hk hl _ _ _)) hD).trans_eq ?_
    unfold price
    ring
  · simp only [costAlong,stage_gap,digitalError]

end FourierSchur.PulseSparseRotate

end
end

-- Pulse Sparse Sample Cells
section

/-! # The actual cell coordinates and the logical four-digit words are equivalent -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseSparse (Modes fuse unfuse)
open PulseSparsePlace (signal cellDigits cell_fields fields planes lanes)
open PulseCoordinate (Axis)
open PulseCompact (gridCode grid_inj)
open HaarDynamics (PulseChoice)
variable {p κ τ : ℕ}

abbrev Cells (p κ : ℕ) := Axis (2^p) 1 → ZMod (2^κ)
abbrev Cell (κ : ℕ) := Axis 1 1 → ZMod (2^κ)

def axes (p : ℕ) : Word p × Axis 1 1 ≃ Axis (2^p) 1 where
  toFun i := ((i.2.1.1,i.1,i.2.1.2.2.1,i.2.1.2.2.2),i.2.2)
  invFun i := (i.1.2.1,(i.1.1,0,i.1.2.2.1,i.1.2.2.2),i.2)
  left_inv := by
    rintro ⟨a,⟨q,g,i,j⟩,b⟩
    fin_cases g
    rfl
  right_inv _ := rfl

def restrict (z : Cells p κ) (i : Word p) : Cell κ := fun a => z (axes p (i,a))

def digits (z : Cells p κ) : Modes p (4*κ) := fun a => fuse (cellDigits a z)

theorem digits_signal (z : Cells p κ) (i : Word p) (dual : Bool) (y : PulseChoice)
    (s : BitVec (τ+2)) :
    signal (PulseSlot.header dual y s) (digits z i) = PulseSlot.signals (w:=0) i dual y s z :=
  PulseSparsePlace.cell_signal _ _ _ _ _

theorem digits_cell (z : Cells p κ) (i : Word p) :
    digitBits (digits z i) = gridCode (restrict z i) := by
  have he : (fields (unfuse (digits z i)) false,fields (unfuse (digits z i)) true) =
      planes (restrict z i) := by
    rw [digits,PulseSparse.unfuse_fuse,cell_fields,cell_fields]
    rfl
  rw [digitBits,he]
  exact funext (PulseSparsePlace.lane_read _)

theorem digits_inj : Function.Injective (digits (p:=p) (κ:=κ)) := by
  intro z w he
  funext a
  obtain ⟨⟨i,a⟩,rfl⟩ := (axes p).surjective a
  have hx : restrict z i = restrict w i := by
    apply grid_inj 1 1 κ
    rw [← digits_cell,← digits_cell,he]
  exact congrFun hx a

def cellEquiv (p κ : ℕ) : Cells p κ ≃ Modes p (4*κ) :=
  Equiv.ofBijective digits (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨digits_inj,?_⟩
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,ZMod.card,
      PulseGrid.axes,← pow_mul,← pow_mul]
    congr 1
    ring)

theorem restrict_update (z : Cells p κ) (i : Word p) (a : Axis 1 1) (u : ZMod (2^κ)) :
    restrict (Function.update z (axes p (i,a)) u) i = Function.update (restrict z i) a u := by
  funext b
  by_cases he : b = a
  · simp [restrict,he]
  simp [restrict,Function.update_of_ne,he]

theorem restrict_other (z : Cells p κ) (i j : Word p) (a : Axis 1 1) (u : ZMod (2^κ))
    (hne : j ≠ i) : restrict (Function.update z (axes p (i,a)) u) j = restrict z j := by
  funext b
  exact Function.update_of_ne (by simp [hne]) _ _

end FourierSchur.PulseSparseSample

end
end

-- Pulse Sparse Sample Vector
section

/-! # Isometric conversion from the paper's digital samples to the full mode space -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (gridBits)
open PulseSparse (Modes)
open PulseGrid (Digital)
open HaarLoops (States)
variable {p k l κ : ℕ}

def toVec (p k l κ : ℕ) : Digital (2^κ) k l (2^p) 1 →ₗᵢ[ℂ] Vec p k l κ where
  toFun v := WithLp.toLp 2 fun i => (v ((cellEquiv p κ).symm i.1)).val i.2
  map_add' v w := by ext i; rfl
  map_smul' a v := by ext i; rfl
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,PiLp.norm_sq_eq_of_L2]
    refine Fintype.sum_equiv (cellEquiv p κ).symm _ _ ?_
    intro z
    exact (EuclideanSpace.norm_sq_eq (v ((cellEquiv p κ).symm z)).val).symm

theorem toVec_apply (v : Digital (2^κ) k l (2^p) 1) (z : Cells p κ) (i : Words p k l) :
    toVec p k l κ v (digits z,i) = (v z).val i := by
  change (v ((cellEquiv p κ).symm (cellEquiv p κ z))).val i = _
  rw [Equiv.symm_apply_apply]

theorem turn_additive (P : Circuit (gridBits 1 1 κ)) (q : Bool) (x y : Vec p k l κ) :
    turn P q (x+y) = turn P q x + turn P q y := by
  ext i
  simp only [turn_apply,PiLp.add_apply,add_mul,Finset.sum_add_distrib]

theorem turn_scalars (P : Circuit (gridBits 1 1 κ)) (q : Bool) (a : ℂ) (x : Vec p k l κ) :
    turn P q (a • x) = a • turn P q x := by
  ext i
  simp only [turn_apply,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

def isometry (p k l : ℕ) (P : Circuit (gridBits 1 1 κ)) (q : Bool) :
    Vec p k l κ →ₗᵢ[ℂ] Vec p k l κ where
  toFun := turn P q
  map_add' := turn_additive P q
  map_smul' := turn_scalars P q
  norm_map' := turn_norm P q

def basis (p k l : ℕ) (P : Circuit (gridBits 1 1 κ)) (q : Bool) :
    Vec p k l κ ≃ₗᵢ[ℂ] Vec p k l κ :=
  LinearIsometryEquiv.ofSurjective (isometry p k l P q)
    (LinearMap.surjective_of_injective (f:=(isometry p k l P q).toLinearMap)
      (isometry p k l P q).injective)

def fromCells (P : Circuit (gridBits 1 1 κ)) (q : Bool) (p k l : ℕ) :
    Digital (2^κ) k l (2^p) 1 →ₗᵢ[ℂ] Vec p k l κ :=
  (basis p k l P q).symm.toLinearIsometry.comp (toVec p k l κ)

theorem turn_fromCells (P : Circuit (gridBits 1 1 κ)) (q : Bool)
    (v : Digital (2^κ) k l (2^p) 1) :
    turn P q (fromCells P q p k l v) = toVec p k l κ v :=
  (basis p k l P q).apply_symm_apply (toVec p k l κ v)

theorem cell_amplitude (P : Circuit (gridBits 1 1 κ)) (q : Bool)
    (v : Digital (2^κ) k l (2^p) 1) (z : Cells p κ) (i : Words p k l) :
    turn P q (fromCells P q p k l v) (digits z,i) = (v z).val i := by
  rw [turn_fromCells,toVec_apply]

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Read
section

/-! Recovering the original letters from a saved overflow word and the
collection of short subwords, with one arbitrary row withheld. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingRecord PulseRoute
open PulseSparse (Requests request occupied Modes)
open PulseSparseBridge (subword full Reference Fits untouched)
open scoped Classical
variable {k l m p K B b κ τ M : ℕ} {a : Word p} {t : Fin m}

theorem occupied_at (hk : k ≤ K) (x : Source p 0 k) (i : Fin k) :
    mask x i ∈ occupied (request K x) := by
  rw [PulseSparse.mem_occupied]
  refine ⟨Fin.castLE hk i,?_⟩
  rw [request,dif_pos (show (Fin.castLE hk i).val < k from i.isLt)]
  rfl

theorem card_mask {x y : Source p 0 k} (hm : mask x = mask y) (a : Word p) :
    (packed a x).1.card = (packed a y).1.card := by
  apply congrArg Finset.card
  ext i
  rw [packed_mem,packed_mem,hm]

theorem single_row (q : Requests p m) (hu : PulseRoute.Unique q) (ht : q t = some a)
    (x : Source p 0 k) (B : ℕ) : (bank B q x).2 t = subword m B a x := by
  refine Prod.ext (Fin.ext ?_) (funext fun j => Fin.ext ?_)
  · change (PulseRoute.length q x t).val = min (packed a x).1.card (k+m)
    rw [length_exact _ hu _ t a ht,min_eq_left]
    exact (Finset.card_le_univ _).trans (by simp)
  · rw [bank_some _ hu _ t a ht]
    unfold subword
    dsimp only
    split <;> rfl

theorem read_subword (x : Source p 0 k) (i : Fin k) (hl : (packed (mask x i) x).1.card ≤ B) :
    ∃ j : Fin B, (position (allGroups p) x i).val = j.val ∧
      (subword m B (mask x i) x).2 j = PulseRoute.body (x i) := by
  obtain ⟨r,_,hr⟩ := within (allGroups p) x i _ rfl
  let j : Fin B := ⟨r.val,r.isLt.trans_le hl⟩
  refine ⟨j,hr,?_⟩
  let a := mask x i
  let q := allGroups p
  have he : index q x i = destination q x a j :=
    (destination_iff _ _ _ _ _).mpr ⟨rfl,(length_exact q (all_unique _) x a a rfl).le.trans hl,hr⟩
  have hf : (bank B q x).2 a = subword (2^p) B a x := single_row q (all_unique _) rfl x B
  have hh := gathered B q x i (finProdFinEquiv (a,j)) ((cells_at q x a j).trans he.symm)
  change ((bank B q x).2 a).2 j = _ at hh
  rw [hf] at hh
  exact hh

theorem body_ext {x y : Source p 0 k} (hm : mask x = mask y) (i : Fin k)
    (hb : PulseRoute.body (x i) = PulseRoute.body (y i)) : x i = y i := by
  have hi : PulseRoute.inner (x i) = PulseRoute.inner (y i) :=
    Fin.ext (congrArg Fin.val hb)
  rw [← letters_recover (x i),← letters_recover (y i),hi]
  exact congrArg (fun a => PulseCompact.letters (2^0) a (PulseRoute.inner (y i))) (congrFun hm i)

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Axes
section

/-! # A complete order of all axes, grouped four at a time -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseSparsePlace (order)
open PulseCoordinate (Axis)
variable {p : ℕ}

def block (i : Word p) := order.map (fun a => axes p (i,a))

def sequence (p : ℕ) := (List.finRange (2^p)).flatMap block

theorem mem_block (i : Word p) (a : Axis (2^p) 1) :
    a ∈ block i ↔ ((axes p).symm a).1 = i := by
  rw [block,List.mem_map]
  constructor
  · rintro ⟨b,_,rfl⟩
    simp
  · intro h
    refine ⟨((axes p).symm a).2,by simp [order],?_⟩
    rw [← h,Prod.mk.eta,Equiv.apply_symm_apply]

theorem block_nodup (i : Word p) : (block i).Nodup := by
  apply List.Nodup.map (f:=fun a => axes p (i,a))
  · intro a b he
    exact congrArg Prod.snd ((axes p).injective he)
  · exact Finset.nodup_toList _

theorem sequence_nodup (p : ℕ) : (sequence p).Nodup := by
  rw [sequence,List.nodup_flatMap]
  refine ⟨fun i _ => block_nodup i,(List.nodup_finRange _).imp ?_⟩
  intro i j hij a hi hj
  exact hij (((mem_block i a).mp hi).symm.trans ((mem_block j a).mp hj))

theorem sequence_mem (p : ℕ) (a : Axis (2^p) 1) : a ∈ sequence p :=
  List.mem_flatMap.mpr ⟨_,List.mem_finRange _,(mem_block _ _).mpr rfl⟩

theorem sequence_finset (p : ℕ) : (sequence p).toFinset = Finset.univ := by
  ext a
  simp [sequence_mem p a]

theorem sequence_perm (p : ℕ) :
    (sequence p).Perm (Finset.univ : Finset (Axis (2^p) 1)).toList := by
  apply (List.perm_ext_iff_of_nodup (sequence_nodup p) (Finset.nodup_toList _)).mpr
  intro a
  simp [sequence_mem p a]

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Outside
section

/-! Two equivalent descriptions of the information outside an active address. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingRecord PulseRoute
open PulseSparse (Requests request occupied Modes)
open PulseSparseBridge (subword full Reference Fits untouched)
open scoped Classical
variable {k l m p K B b κ τ M : ℕ} {a : Word p} {t : Fin m}

open PulseSparseBridge (saved)

def fixedOutside (a : Word p) (B : ℕ) (x y : Source p 0 k) : Prop :=
  mask x = mask y ∧ (∀ i, mask x i ≠ a → x i = y i) ∧
    ((packed a x).1.card > B → x = y)

def sameRows (K m B : ℕ) (a : Word p) (x y : Source p 0 k) : Prop :=
  mask x = mask y ∧ saved B (request K x) x = saved B (request K y) y ∧
    ∀ d ∈ occupied (request K x), d ≠ a → subword m B d x = subword m B d y

theorem retrieve_body {x y : Source p 0 k} (hm : mask x = mask y) (i : Fin k)
    (hl : (packed (mask x i) x).1.card ≤ B)
    (he : subword m B (mask x i) x = subword m B (mask x i) y) : x i = y i := by
  obtain ⟨j,hj,hx⟩ := read_subword (m:=m) x i hl
  have hy : (packed (mask y i) y).1.card ≤ B := by rw [← hm,← card_mask hm]; exact hl
  obtain ⟨r,hr,hy⟩ := read_subword (m:=m) y i hy
  rw [← (mask_congr B (allGroups p) hm).1] at hr
  obtain rfl : j = r := Fin.ext (hj.symm.trans hr)
  rw [← hm] at hy
  apply body_ext hm i
  rw [← hx,he,hy]

theorem sameRows.outside {x y : Source p 0 k} (hk : k ≤ K)
    (h : sameRows K m B a x y) : fixedOutside a B x y := by
  obtain ⟨hm,hs,hr⟩ := h
  have spillEq (i : Fin k) (ht : ¬ (packed (mask x i) x).1.card ≤ B) : x i = y i := by
    have e := congrFun hs i
    simp only [saved,occupied_at hk x i,occupied_at hk y i,true_and] at e
    rw [← hm,← card_mask hm (mask x i),if_neg ht,if_neg ht] at e
    exact body_ext hm i e
  have outside (i : Fin k) (hi : mask x i ≠ a) : x i = y i := by
    by_cases ht : (packed (mask x i) x).1.card ≤ B
    · exact retrieve_body hm i ht (hr _ (occupied_at hk x i) hi)
    exact spillEq i ht
  refine ⟨hm,outside,fun hgt => funext fun i => ?_⟩
  by_cases hi : mask x i = a
  · exact spillEq i (by rw [hi]; exact hgt.not_ge)
  exact outside i hi

theorem fixedOutside.rows {x y : Source p 0 k} (hk : k ≤ K)
    (h : fixedOutside a B x y) : sameRows K m B a x y := by
  obtain ⟨hm,ho,ht⟩ := h
  refine ⟨hm,?_,?_⟩
  · funext i
    simp only [saved,occupied_at hk x i,occupied_at hk y i,true_and]
    rw [← hm,← card_mask hm (mask x i)]
    split
    · rfl
    next hl =>
      by_cases hi : mask x i = a
      · rw [hi] at hl
        rw [ht (lt_of_not_ge hl)]
      · rw [ho i hi]
  · intro d _ hd
    have hh := other_congr B (allGroups p) (all_unique p) a a rfl hm ho d hd
    rw [single_row _ (all_unique _) (a:=d) rfl,single_row _ (all_unique _) (a:=d) rfl] at hh
    have hdif := congrArg Prod.snd hh
    refine Prod.ext ?_ hdif
    change num (k+m) _ = num (k+m) _
    rw [card_mask hm]

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample DFT
section

/-! # A global one-axis Fourier step is the corresponding local row step -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseSparse (Modes)
open PulseCoordinate (Axis)
open PulseCompact (gridBits gridCode)
open PulseGrid (Digital axisDFT axis_eval axisCircuit axis_at gridSequence gridDFTList)
open HaarLoops (States)
open Finset
variable {p k l κ : ℕ}

abbrev Profiles (p κ : ℕ) := Modes p (4*κ) → Word p → Space (gridBits 1 1 κ)

def weight (a : Word p → Space (gridBits 1 1 κ)) (z : Cells p κ) :=
  ∏ i, a i (gridCode (restrict z i))

theorem weight_at (a : Word p → Space (gridBits 1 1 κ)) (z : Cells p κ) (i : Word p) :
    weight a z = a i (gridCode (restrict z i)) *
      ∏ j ∈ univ.erase i, a j (gridCode (restrict z j)) :=
  (mul_prod_erase _ (fun j => a j (gridCode (restrict z j))) (mem_univ i)).symm

theorem weight_update (a : Word p → Space (gridBits 1 1 κ)) (z : Cells p κ)
    (i : Word p) (v : Space (gridBits 1 1 κ)) :
    weight (Function.update a i v) z =
      v (gridCode (restrict z i)) * ∏ j ∈ univ.erase i, a j (gridCode (restrict z j)) := by
  rw [weight_at _ _ i,Function.update_self]
  exact congrArg (_ * ·) (prod_congr rfl (fun j hj => by
    rw [Function.update_of_ne (mem_erase.mp hj).1]))

theorem weight_coord (a : Word p → Space (gridBits 1 1 κ)) (z : Cells p κ)
    (i : Word p) (e : Axis 1 1) (b : ZMod (2^κ)) :
    weight a (Function.update z (axes p (i,e)) b) =
      a i (gridCode (Function.update (restrict z i) e b)) *
        ∏ j ∈ univ.erase i, a j (gridCode (restrict z j)) := by
  rw [weight_at _ _ i,restrict_update]
  exact congrArg (_ * ·) (prod_congr rfl (fun j hj => by
    rw [restrict_other _ _ _ _ _ (mem_erase.mp hj).1]))

theorem weight_axis (hκ : 0 < κ) (a : Word p → Space (gridBits 1 1 κ))
    (z : Cells p κ) (i : Word p) (e : Axis 1 1) :
    weight (Function.update a i (run (axisCircuit κ e) (a i))) z =
      ∑ b, Grid.gridDFT (z (axes p (i,e))) b * weight a (Function.update z (axes p (i,e)) b) := by
  rw [weight_update,axis_at hκ,Finset.sum_mul]
  apply sum_congr rfl
  intro b _
  rw [weight_coord,mul_assoc]
  rfl

def Holds (x : Vec p k l κ) (a : Profiles p κ) (v : Digital (2^κ) k l (2^p) 1) :=
  ∀ z i, (v z).val i = ∑ w, x (w,i) * weight (a w) z

def coordinate (i : Words p k l) : States k l (2^p) 1 →ₗ[ℂ] ℂ where
  toFun v := v.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem axis_value (v : Digital (2^κ) k l (2^p) 1) (z : Cells p κ)
    (i : Words p k l) (e : Axis (2^p) 1) :
    (axisDFT (2^κ) _ e v z).val i =
      ∑ b, Grid.gridDFT (z e) b * (v (Function.update z e b)).val i := by
  change coordinate i _ = _
  rw [axis_eval,map_sum]
  exact sum_congr rfl fun b _ => map_smul (coordinate i) _ _

theorem Holds.axis {x : Vec p k l κ} {a : Profiles p κ} {v : Digital (2^κ) k l (2^p) 1}
    (hv : Holds x a v) (hκ : 0 < κ) (i : Word p) (e : Axis 1 1) :
    Holds x (fun w => Function.update (a w) i (run (axisCircuit κ e) (a w i)))
      (axisDFT (2^κ) _ (axes p (i,e)) v) := by
  intro z j
  rw [axis_value]
  unfold Holds at hv
  simp only [hv,weight_axis hκ,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Ticket
section

/-! A one-request comparison table is sufficient. Its idle bits have exactly
the same equality relation as the physical table's inactive data rows. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingRecord PulseRoute
open PulseSparse (Requests request occupied Modes)
open PulseSparseBridge (subword full Reference Fits untouched)
open scoped Classical
variable {k l m p K B b κ τ M : ℕ} {a : Word p} {t : Fin m}

def ticket (t : Fin m) (a : Word p) : Requests p m :=
  fun i => if i = t then some a else none

theorem ticket_self (t : Fin m) (a : Word p) : ticket t a t = some a :=
  if_pos rfl

theorem ticket_unique (t : Fin m) (a : Word p) : PulseRoute.Unique (ticket t a) := by
  intro i j c hi hj
  by_cases hv : i = t
  · by_cases hw : j = t
    · exact hv.trans hw.symm
    simp [ticket,hw] at hj
  simp [ticket,hv] at hi

theorem idle_stored (t : Fin m) (x : Source p 0 k) (i : Fin k) (hi : mask x i ≠ a) (B : ℕ) :
    spill B (ticket t a) x i = PulseRoute.body (x i) := by
  have he : (back B (ticket t a) x i).1 ≠ true := by
    rw [Ne,flag_iff]
    rintro ⟨j,hj⟩
    obtain ⟨⟨s,j⟩,rfl⟩ := finProdFinEquiv.surjective j
    rw [cells_at] at hj
    have hs := ((destination_iff _ _ _ _ _).mp hj.symm).1
    by_cases h : s = t
    · rw [h,ticket_self] at hs
      exact hi (Option.some.inj hs.symm)
    simp [ticket,h] at hs
  exact if_neg he

theorem ticket_outside (t : Fin m) {x y : Source p 0 k} :
    rest (ticket t a) t B x = rest (ticket t a) t B y ↔ fixedOutside a B x y := by
  constructor
  · intro e
    have he := congrArg Prod.snd (congrArg Prod.fst e)
    have hm : mask x = mask y := by
      funext i
      have hi := congrArg Prod.fst (congrFun he i)
      exact hi
    have hs (i : Fin k) : spill B (ticket t a) x i = spill B (ticket t a) y i :=
      congrArg (fun z => z.2.2) (congrFun he i)
    have ho (i : Fin k) (hi : mask x i ≠ a) : x i = y i := by
      apply body_ext hm i
      rw [← idle_stored t x i hi B,← idle_stored t y i (a:=a) (by rw [← hm]; exact hi) B,hs]
    refine ⟨hm,ho,fun hgt => funext fun i => ?_⟩
    by_cases hi : mask x i = a
    · apply body_ext hm i
      have f := hs i
      rw [overflow_spill _ (ticket_unique t a) x i (by rw [hi]; exact hgt),
        overflow_spill _ (ticket_unique t a) y i (by rw [← hm,hi,← card_mask hm]; exact hgt)] at f
      exact f
    exact ho i hi
  · rintro ⟨hm,ho,ht⟩
    by_cases hl : (packed a x).1.card ≤ B
    · refine Prod.ext (meta_congr _ (ticket_unique t a) t a (ticket_self t a) hm hl ho)
        (funext fun j => other_congr B _ (ticket_unique t a) t a (ticket_self t a) hm ho j.val j.property)
    rw [ht (lt_of_not_ge hl)]

theorem rows_iff (t : Fin m) (hk : k ≤ K) (x y : Source p 0 k) :
    sameRows K m B a x y ↔ rest (ticket t a) t B x = rest (ticket t a) t B y := by
  rw [ticket_outside]
  exact ⟨sameRows.outside hk,fixedOutside.rows hk⟩
end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Transform
section

/-! # The actual positions and momenta at every group, including previously occupied modes -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseSparse (Modes)
open PulseSparsePlace (order)
open PulseCoordinate (Axis)
open PulseCompact (gridBits)
open PulseGrid (Digital axisDFT axisCircuit gridSequence gridDFTList)
open HaarLoops (States)
variable {p k l κ : ℕ} {x : Vec p k l κ} {a : Profiles p κ}
  {v : Digital (2^κ) k l (2^p) 1}

theorem Holds.localList (hv : Holds x a v) (hκ : 0 < κ) (i : Word p) (s : List (Axis 1 1)) :
    Holds x (fun w => Function.update (a w) i (run (gridSequence κ s) (a w i)))
      (gridDFTList (2^κ) _ (s.map fun e => axes p (i,e)) v) := by
  induction s with
  | nil =>
    have he : (fun w => Function.update (a w) i (run (gridSequence κ []) (a w i))) = a :=
      funext fun w => Function.update_eq_self i (a w)
    rw [he]
    exact hv
  | cons e es ih =>
    have h := ih.axis hκ i e
    simp only [Function.update_self,Function.update_idem] at h
    simp only [List.map_cons,gridDFTList,LinearIsometryEquiv.trans_apply,gridSequence,run_append]
    exact h

theorem list_append (s t : List (Axis (2^p) 1)) (v : Digital (2^κ) k l (2^p) 1) :
    gridDFTList (2^κ) _ (s++t) v = gridDFTList (2^κ) _ s (gridDFTList (2^κ) _ t v) := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    simp only [List.cons_append,gridDFTList,LinearIsometryEquiv.trans_apply,ih]

theorem Holds.groups (hv : Holds x a v) (hκ : 0 < κ) (ts : List (Word p)) (hn : ts.Nodup) :
    Holds x (fun w j => if j ∈ ts then run (gridSequence κ order) (a w j) else a w j)
      (gridDFTList (2^κ) _ (ts.flatMap block) v) := by
  induction ts with
  | nil =>
    simp only [List.not_mem_nil,if_false,List.flatMap_nil]
    exact hv
  | cons i ts ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hn
    rw [List.flatMap_cons,list_append]
    have h := (ih ht).localList hκ i order
    have he : (fun w j => if j ∈ i::ts then run (gridSequence κ order) (a w j) else a w j) =
        fun w => Function.update
          (fun j => if j ∈ ts then run (gridSequence κ order) (a w j) else a w j)
          i (run (gridSequence κ order) (a w i)) := by
      funext w j
      by_cases hj : j = i <;> simp [hj]
    rw [he]
    simp only [if_neg hi] at h
    exact h

def profiles (P : Circuit (gridBits 1 1 κ)) (q : Bool) : Profiles p κ :=
  fun w i => column P q (w i)

theorem profiles_weight (P : Circuit (gridBits 1 1 κ)) (q : Bool)
    (w : Modes p (4*κ)) (z : Cells p κ) :
    weight (profiles P q w) z = PulseSparseRotate.tensor P q w (digits z) := by
  simp only [weight,profiles,PulseSparseRotate.tensor,amp,digits_cell]

theorem holds_iff (P : Circuit (gridBits 1 1 κ)) (q : Bool) :
    Holds x (profiles P q) v ↔ turn P q x = toVec p k l κ v := by
  constructor
  · intro h
    apply PiLp.ext
    rintro ⟨w,i⟩
    obtain ⟨z,rfl⟩ := (cellEquiv p κ).surjective w
    change turn P q x (digits z,i) = toVec _ _ _ _ v (digits z,i)
    rw [turn_apply,toVec_apply,h]
    simp only [profiles_weight]
  · intro h z i
    rw [← toVec_apply,← h,turn_apply]
    simp only [profiles_weight]

theorem position_momentum (P : Circuit (gridBits 1 1 κ)) (hκ : 0 < κ) (hx : turn P false x = toVec p k l κ v) :
    turn P true x = toVec p k l κ (gridDFTList (2^κ) _ (sequence p) v) := by
  apply (holds_iff _ _).mp
  have h := ((holds_iff _ _).mpr hx).groups hκ (List.finRange (2^p)) (List.nodup_finRange _)
  simp only [List.mem_finRange,if_true] at h
  have he : (profiles P (p:=p) true) =
      (fun w j => run (gridSequence κ order) (profiles P false w j)) := by
    funext w j
    simp [profiles,column,PulseSparsePlace.fourier,run_append]
  rw [he]
  exact h

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Fit
section

/-! The complete spectator of a sparse row includes all four digits at every
other oscillator. The retained copy restores the missing local digits. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingRecord PulseRoute
open PulseSparse (Requests request occupied Modes)
open PulseSparseBridge (subword full Reference Fits untouched)
open scoped Classical
variable {k l m p K B b κ τ M : ℕ} {a : Word p} {t : Fin m}
open PulseSparsePlace (signal read recover recover_signal)
open PulseSparseBridge (request_eq)
variable {v v' : Source p 0 l} {x x' : Source p 0 k} {z z' : Modes p (4*κ)}

theorem fit_outside (c : Header τ)
    (h : Fits [a] (full m K B c z v x) (full m K B c z' v' x'))
    (hs : signal c (z a) = signal c (z' a)) :
    z = z' ∧ v = v' ∧ sameRows K m B a x x' := by
  have hm : mask x = mask x' := by
    have he := congrArg (fun u => u.1.2) h.1
    exact he
  have hr (j : Word p) (hj : j ≠ a) := h.2 j (Or.inl (by simpa using hj))
  refine ⟨funext fun j => ?_,congrArg (fun u => u.2.1) h.1,hm,
    congrArg (fun u => u.2.2) h.1,fun j hj he => ?_⟩
  · have he : signal c (z j) = signal c (z' j) := by
      by_cases hj : j = a
      · exact hj.symm ▸ hs
      exact congrArg Prod.fst (hr j hj)
    simpa only [recover_signal] using congrArg PulseSparsePlace.recover he
  · have hd := congrArg Prod.snd (hr j he)
    simpa only [PulseSparsePlace.read,full,← request_eq K hm,if_pos hj] using hd

theorem fit_inside (c : Header τ) (ha : a ∈ occupied (request K x))
    (h : sameRows K m B a x x') :
    Fits [a] (full m K B c z v x) (full m K B c z v x') := by
  obtain ⟨hm,hs,hr⟩ := h
  have hq := request_eq K hm
  refine ⟨?_,fun j hj => ?_⟩
  · unfold untouched full
    dsimp only
    rw [hs,hq,hm]
  · have he : j ≠ a := by
      rintro rfl
      rcases hj with hj|hj
      · exact hj (by simp)
      · exact (by decide : true ≠ false) ((decide_eq_true ha).symm.trans hj)
    by_cases hk : j ∈ occupied (request K x)
    · simp only [PulseSparsePlace.read,full,← hq,if_pos hk,hr j hk he]
    simp only [PulseSparsePlace.read,full,← hq,if_neg hk]

theorem fit_ticket (t : Fin m) (hk : k ≤ K) (c : Header τ) (ha : a ∈ occupied (request K x)) :
    Fits [a] (full m K B c z v x) (full m K B c z' v' x') ∧ signal c (z a) = signal c (z' a) ↔
      z = z' ∧ (v,rest (ticket t a) t B x) = (v',rest (ticket t a) t B x') := by
  conv_rhs => rw [Prod.mk.injEq,← rows_iff t hk]
  constructor
  · exact fun h => fit_outside c h.1 h.2
  · rintro ⟨rfl,rfl,h⟩
    exact ⟨fit_inside c ha h,rfl⟩
end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Switch
section

/-! # Full forward and inverse Fourier switches between consecutive pulses -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (gridBits)
open PulseGrid (Digital gridDFTList switch)
open HaarLoops (States)
variable {p k l κ : ℕ}

abbrev gridTransform (p k l κ : ℕ) :=
  gridDFTList (2^κ) (States k l (2^p) 1) (sequence p)

theorem forward (P : Circuit (gridBits 1 1 κ)) (hκ : 0 < κ)
    (v : Digital (2^κ) k l (2^p) 1) :
    turn P true (fromCells P false p k l v) = toVec p k l κ (gridTransform p k l κ v) :=
  position_momentum P hκ (turn_fromCells P false _)

theorem backward (P : Circuit (gridBits 1 1 κ)) (hκ : 0 < κ)
    (v : Digital (2^κ) k l (2^p) 1) :
    turn P false (fromCells P true p k l v) =
      toVec p k l κ ((gridTransform p k l κ).symm v) := by
  have he : fromCells P true p k l v =
      fromCells P false p k l ((gridTransform p k l κ).symm v) := by
    apply (basis p k l P true).injective
    change turn P true _ = turn P true _
    rw [turn_fromCells,forward P hκ,LinearIsometryEquiv.apply_symm_apply]
  rw [he,turn_fromCells]

theorem transition (P : Circuit (gridBits 1 1 κ)) (hκ : 0 < κ) (q q' : Bool)
    (v : Digital (2^κ) k l (2^p) 1) :
    turn P q' (fromCells P q p k l v) =
      toVec p k l κ (switch (gridTransform p k l κ) q q' v) := by
  cases q <;> cases q'
  · exact turn_fromCells _ _ _
  · exact forward _ hκ _
  · exact backward _ hκ _
  · exact turn_fromCells _ _ _

theorem transition_error (P : Circuit (gridBits 1 1 κ)) (hκ : 0 < κ) (q q' : Bool)
    (v w : Digital (2^κ) k l (2^p) 1) :
    ‖fromCells P q p k l v - fromCells P q' p k l w‖ =
      ‖switch (gridTransform p k l κ) q q' v - w‖ := by
  rw [← (basis p k l P q').norm_map,map_sub]
  change ‖turn P q' _ - turn P q' _‖ = _
  rw [transition _ hκ,turn_fromCells,← map_sub,LinearIsometry.norm_map]

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Isolated
section

/-! One physical controlled slot has a block diagonal clean compression, with
all its omitted work bits accounted for by the full defect. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingRecord PulseRoute
open PulseSparse (Requests request occupied Modes)
open PulseSparseBridge (subword full Reference Fits untouched)
open scoped Classical
variable {k l m p K B b κ τ M : ℕ} {a : Word p} {t : Fin m}
open PulseSparsePlace (signal read recover recover_signal)
open PulseSparseBridge (request_eq)
variable {v v' : Source p 0 l} {x x' : Source p 0 k} {z z' : Modes p (4*κ)}

open PulseSparsePlace (Live Controls sweep atSlot)
open PulseSparseBridge (entry entry_tail trace sweep_entry)
open PulseRoutePlace (DataRow)
open NandCompiler (zeros ket)
variable {E S V A R : Type} [Encoding E] [Encoding S] [Encoding V] [Encoding A] [Encoding R]

def noCross (e : width (S × R) ≤ M) (U : Circuit M) : Prop :=
  ∀ i j : S × R, i.1 ≠ j.1 → entry e U i j = 0

theorem noCross_of_copy (e : width (S × R) ≤ M) (U : Circuit M) (W : Circuit (M+width S))
    (hp : protectedRow (signalWire e) U W) :
    noCross (e.trans (Nat.le_add_right _ _)) W := by
  intro i j hij
  rw [copied_entry e U W hp,if_neg (Ne.symm hij)]

theorem isolated_entry [Fintype (S × R)] (hc : Function.Surjective (fun x : S × R => code x))
    (t : Fin m) (e : width (S × R) ≤ M) (U : Circuit M) (D : Circuit (M+1))
    (hd : Controls U D) (hn : noCross e U) (u w : Live E S V A R m)
    (ha : u.1.1.1 t = true) :
    entry (Nat.le_add_right _ _) (atSlot E S V A R t e D) u w =
    if Fits [t] u w ∧ u.1.2 t = w.1.2 t then
      entry e U (PulseSparsePlace.read t u) (PulseSparsePlace.read t w) else 0 := by
  have he : atSlot E S V A R t e D = sweep E S V A R e D [t] := by
    simp [sweep]
  rw [entry_tail,he,sweep_entry hc e U D hd _ (by simp),PulseSparseBridge.trace_cons,
    if_pos ha,PulseSparseBridge.trace_nil,one_transfer]
  by_cases h : Fits [t] u w
  · simp only [h,if_true,true_and]
    split
    · rfl
    next hne => exact hn _ _ hne
  simp only [h,false_and,if_false]

theorem skipped_slot (t : Fin m) (e : width (S × R) ≤ M) (U : Circuit M) (D : Circuit (M+1))
    (hd : Controls U D) (u : Live E S V A R m) (ha : u.1.1.1 t = false) :
    let v := ReachPad (Nat.le_add_right _ (M-width (S × R))) (ket (code u))
    run (atSlot E S V A R t e D) v = v := by
  have hh := PulseSparsePlace.run_ket t e U D hd u.1.1 u.1.2 u.2
  dsimp only at hh
  rw [if_neg (by simp [ha])] at hh
  exact hh

variable {N : ℕ}
open PulseCompact (totalWidth)
theorem stable_port (k m : ℕ) (hb : 2 ≤ b)
    (h : totalWidth K 1 b κ τ ≤ N) (U : Circuit N) :
    ∃ M, ∃ e : rowWidth k m b 0 κ τ ≤ M, ∃ V : Circuit M,
      V.length ≤ fullPrice K (2^widthN (k+m)) 2 1 b κ τ + U.length + 2*width (Signals 1 κ τ) ∧
      faithful (w:=0) (by simpa using hb) hb h U e V ∧ noCross e V := by
  have hr : 2*(2^0) ≤ b := by simpa using hb
  obtain ⟨M,e,V,hv,hf⟩ := compile (w:=0) k m hr hb h U
  obtain ⟨W,hw,hp,hh⟩ := protected_faithful hr hb h U e V hf
  exact ⟨_,_,W,hw.trans (Nat.add_le_add_right hv _),hh,noCross_of_copy e V W hp⟩

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Bank
section

/-! # Tensor bound for the actual common four-digit preparation -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseSparse (Modes)
open PulseCompact (gridBits gridCode)
open OriginalAlphabet.VacuumGrid (bank bank_norm bank_at prepError cellAmplitude)
open PulseCoordinate (Axis)
open Finset
variable {p k l κ u : ℕ}

abbrev Osc (p κ : ℕ) := EuclideanSpace ℂ (Modes p (4*κ))

def bundle (p : ℕ) (c : Space (gridBits 1 1 κ)) : Osc p κ :=
  WithLp.toLp 2 fun z => ∏ i, c (digitBits (z i))

theorem bundle_apply (p : ℕ) (c : Space (gridBits 1 1 κ)) (z : Modes p (4*κ)) :
    bundle p c z = ∏ i, c (digitBits (z i)) := rfl

def bundleWires (p κ : ℕ) : Modes p (4*κ) ≃ Bits (width (Word p → BitVec (gridBits 1 1 κ))) :=
  (Equiv.arrowCongr (Equiv.refl (Word p)) (digitEquiv κ)).trans
    (GridTensorCore.read (GridTensor.array (Word p) (gridBits 1 1 κ))).symm

theorem wire_at (p : ℕ) (c : Space (gridBits 1 1 κ)) (z : Modes p (4*κ)) :
    GridTensor.tensor (fun _ : Word p => c) (bundleWires p κ z) = bundle p c z := by
  rw [GridTensor.tensor,GridTensorCore.state_at,bundleWires,Equiv.trans_apply,
    Equiv.apply_symm_apply]
  rfl

theorem bundle_difference (p : ℕ) (c d : Space (gridBits 1 1 κ)) :
    ‖bundle p c - bundle p d‖ =
      ‖GridTensor.tensor (fun _ : Word p => c) - GridTensor.tensor (fun _ : Word p => d)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  apply Fintype.sum_equiv (bundleWires p κ)
  intro z
  simp only [PiLp.sub_apply,wire_at]

theorem bundle_bound (p : ℕ) (c d : Space (gridBits 1 1 κ)) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖bundle p c - bundle p d‖ ≤ 2^p * ‖c-d‖ := by
  obtain ⟨C,hC,h⟩ := GridTensorCore.parallel (X:=Unit) (GridTensor.array (Word p) (gridBits 1 1 κ))
    (fun _ => []) (fun _ _ => c) (fun _ _ => d) (fun _ => ‖c-d‖)
    (fun _ _ => hc) (fun _ _ => hd) (fun _ _ => le_rfl)
  have hnil : C = [] := List.length_eq_zero_iff.mp (by simpa using hC)
  subst C
  rw [bundle_difference]
  have e : (∑ _ : Word p, ‖c-d‖) = (2:ℝ)^p * ‖c-d‖ := by simp [Word]
  exact (h ()).trans_eq e

theorem bundle_bank (z : Cells p κ) :
    bundle p (bank κ 1 1) (digits z) = bank κ (2^p) 1 (gridCode z) := by
  simp only [bundle_apply,digits_cell,bank_at]
  rw [← Fintype.prod_prod_type' (f:=fun i a => cellAmplitude (2^κ) (restrict z i a))]
  exact Equiv.prod_comp (axes p) (fun i => cellAmplitude (2^κ) (z i))

theorem prepared (p : ℕ) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P) :
    ‖bundle p (column P false 0) - bundle p (bank (2*u) 1 1)‖ ≤ prepError u (2^p) 1 := by
  have hn : ‖column P false 0‖ = 1 := by
    rw [column,LinearIsometryEquiv.norm_map]
    exact ExactThree.ket_norm _
  have he : ‖column P false 0 - bank (2*u) 1 1‖ ≤ prepError u 1 1 := hp.vacuum false
  refine (bundle_bound p _ _ hn.le (bank_norm _ _ _)).trans
    ((mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2^p)).trans_eq ?_)
  rw [prepError,prepError,PulseGrid.axes,PulseGrid.axes]
  push_cast
  ring

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Labels
section

/-! An exact labelling of the two spaces used for the one-row comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingRecord PulseRoute
open PulseSparse (Requests request occupied Modes)
open PulseSparseBridge (subword full Reference Fits untouched)
open scoped Classical
variable {k l m p K B b κ τ M : ℕ} {a : Word p} {t : Fin m}
open PulseSparsePlace (signal Controls atSlot)
open PulseRoutePlace (DataRow)
open PulseSparseBridge (entry coeff)
open PulseCompact (gridBits gridCode concat beside defect)
open HaarDynamics (PulseChoice)
open PulseSparseSample (digits digits_signal digits_inj)
open NandCompiler (ket)

abbrev SparseInput (p k l κ : ℕ) := PulseSparseSample.Cells p κ × HaarTail.PairWords k l (2^p) 1

def fullLabel (m K b : ℕ) (c : Header τ) (i : SparseInput p k l κ) :=
  full m K (b^2) c (digits i.1) i.2.2 i.2.1

def oldLabel (t : Fin m) (a : Word p) (b : ℕ) (c : Header τ) (i : SparseInput p k l κ) :=
  concat (gridCode i.1)
    (tableBits (w:=0) (ticket t a) t b (signal c (digits i.1 a)) i.2.1 i.2.2)

theorem fullLabel_inj (m K b : ℕ) (c : Header τ) :
    Function.Injective (fun i : SparseInput p k l κ => code (fullLabel m K b c i)) := by
  intro i j h
  have he := PulseSparseBridge.full_inj (p:=p) (k:=k) (l:=l) (κ:=κ) m K (b^2) c
    (a₁:=(digits i.1,i.2)) (a₂:=(digits j.1,j.2)) (Encoding.inj h)
  have h₂ := congrArg Prod.snd he
  exact Prod.ext (digits_inj (congrArg Prod.fst he)) h₂

theorem oldLabel_inj (t : Fin m) (a : Word p) (b : ℕ) (c : Header τ) :
    Function.Injective (oldLabel (k:=k) (l:=l) (κ:=κ) t a b c) := by
  intro i j h
  unfold oldLabel concat at h
  obtain ⟨he,hz⟩ := (GridFlagAux.pack_eq _ _ _ _ _).mp h
  apply Prod.ext (PulseCompact.grid_inj _ _ _ hz)
  unfold tableBits at he
  have hw := Encoding.inj he
  have hr := congrArg (fun x => x.1.2) hw
  have hs := congrArg (fun x => x.2.2.2) hw
  exact Prod.ext (rest_eq _ _ hr hs) (congrArg (fun x => x.1.1) hw)

def tableIndex (i : SparseInput p k l κ) (x : GridAmplitudes k l p 0 κ) := x i.1 i.2

theorem ticket_sum (t : Fin m) (a : Word p) (b : ℕ) (dual : Bool) (y : PulseChoice)
    (s : BitVec (τ+2)) (x : GridAmplitudes k l p 0 κ) :
    ketSum (oldLabel (k:=k) (l:=l) (κ:=κ) t a b (header dual y s))
      (fun i => tableIndex i x) = inputGrid (w:=0) (ticket t a) t b a dual y s x := by
  unfold ketSum
  rw [Fintype.sum_prod_type]
  simp only [inputGrid,PulseCompact.allCells,PulseCompact.join,TensorCall.controlled,one_smul,
    tableState,map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn,oldLabel,tableIndex,
    digits_signal,concat]
  rfl

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Vacuum
section

/-! # Initial and final Gaussian costs in the physical sample convention -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseSparse (Modes)
open PulseCompact (gridBits)
open HaarLoops (States initial)
open HaarPulse.Pulse (family)
open PulseGrid (Digital encodeBasis)
open OriginalAlphabet.VacuumGrid (bank prepError projection)
open scoped ComplexConjugate
variable {p k l κ u : ℕ}

def attach (b : Osc p κ) (v : PulseSparseBridge.Data p k l) : Vec p k l κ :=
  WithLp.toLp 2 fun i => v i.2 * b i.1

theorem attach_norm (b : Osc p κ) (v : PulseSparseBridge.Data p k l) :
    ‖attach b v‖ = ‖b‖ * ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [EuclideanSpace.norm_sq_eq,mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change ‖v j * b i‖^2 = _
  rw [norm_mul,mul_pow,mul_comm]

theorem attach_sub (b c : Osc p κ) (v : PulseSparseBridge.Data p k l) :
    attach b v - attach c v = attach (b-c) v := by
  apply PiLp.ext
  intro i
  exact (mul_sub (v i.2) (b i.1) (c i.1)).symm

theorem initial_attach (κ : ℕ) (q : Bool) (v : States k l (2^p) 1) :
    toVec p k l κ (encodeBasis (2^κ) k l (2^p) 1 q ((family k l (2^p) 1).incl (initial _ _ v))) =
      attach (bundle p (bank κ 1 1)) v.val := by
  apply PiLp.ext
  rintro ⟨w,i⟩
  obtain ⟨z,rfl⟩ := (cellEquiv p κ).surjective w
  change toVec _ _ _ _ _ (digits z,i) = v.val i * bundle p (bank κ 1 1) (digits z)
  rw [toVec_apply,projection,bundle_bank,OriginalAlphabet.VacuumGrid.bank_at]
  exact mul_comm _ _

theorem vacuum_attach (P : Circuit (gridBits 1 1 κ)) (q : Bool)
    (v : PulseSparseBridge.Data p k l) :
    turn P q (vacuum κ v) = attach (bundle p (column P q 0)) v := by
  apply PiLp.ext
  intro i
  rw [turn_vacuum]
  rfl

def sample (P : Circuit (gridBits 1 1 κ)) (k l p : ℕ) (q : Bool)
    (v : HaarPulse.Pulse.W k l (2^p) 1) :=
  fromCells P q p k l (encodeBasis (2^κ) k l (2^p) 1 q v)

theorem vacuum_error {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (v : States k l (2^p) 1) :
    ‖vacuum (2*u) v.val - sample P k l p false ((family k l (2^p) 1).incl (initial _ _ v))‖ ≤
      prepError u (2^p) 1 * ‖v‖ := by
  rw [← (basis p k l P false).norm_map,map_sub]
  change ‖turn P false _ - turn P false _‖ ≤ _
  rw [sample,turn_fromCells,initial_attach,vacuum_attach,attach_sub,attach_norm]
  exact mul_le_mul_of_nonneg_right (prepared _ hp) (norm_nonneg _)

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Old
section

/-! Explicit clean matrix of the one-request routing table. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingRecord PulseRoute
open PulseSparse (Requests request occupied Modes)
open PulseSparseBridge (subword full Reference Fits untouched)
open scoped Classical
variable {k l m p K B b κ τ M : ℕ} {a : Word p} {t : Fin m}
open PulseSparsePlace (signal Controls atSlot)
open PulseRoutePlace (DataRow)
open PulseSparseBridge (entry coeff)
open PulseCompact (gridBits gridCode concat beside defect)
open HaarDynamics (PulseChoice)
open PulseSparseSample (digits digits_signal digits_inj)
open NandCompiler (ket)
open PulseSparseBridge (addressPort)

def idleTag (t : Fin m) (a : Word p) (b : ℕ) (i : SparseInput p k l κ) :=
  (i.2.2,rest (w:=0) (k:=k) (ticket t a) t (b^2) i.2.1)

def liveTag (m b : ℕ) (c : Header τ) (a : Word p) (i : SparseInput p k l κ) :=
  addressPort m (b^2) c (digits i.1) i.2.1 a

theorem labels_eq (t : Fin m) (a : Word p) (b : ℕ) (c : Header τ) (i : SparseInput p k l κ) :
    oldLabel t a b c i = concat (gridCode i.1)
      (concat (code (idleTag t a b i)) (code (liveTag m b c a i))) := by
  unfold oldLabel tableBits
  rw [single_row (ticket t a) (ticket_unique t a) (ticket_self t a),GridFlagAux.code_pair]
  rfl

def align (t : Fin m) (a : Word p) (b : ℕ) (i j : SparseInput p k l κ) : Prop :=
  i.1 = j.1 ∧ idleTag t a b i = idleTag t a b j

theorem unselected_align (hk : k ≤ K) (t : Fin m) (a : Word p) (b : ℕ)
    (i j : SparseInput p k l κ) (ha : a ∉ occupied (request K i.2.1))
    (he : align t a b i j) : i = j := by
  obtain ⟨hz,he⟩ := he
  have hv := congrArg Prod.fst he
  have hr := congrArg Prod.snd he
  have ho := (ticket_outside (t:=t) (a:=a) (B:=b^2) (x:=i.2.1) (y:=j.2.1)).mp hr
  refine Prod.ext hz (Prod.ext (funext fun r => ho.2.1 r ?_) hv)
  intro h
  exact ha (h ▸ occupied_at hk i.2.1 r)

theorem old_entry (t : Fin m) (a : Word p) (c : Header τ)
    (e : rowWidth k m b 0 κ τ ≤ M) (V : Circuit M) (i j : SparseInput p k l κ) :
    let r := idleWidth k l p 0 m b t
    let d := gridBits (2^p) 1 κ
    coeff (Nat.add_le_add_left (Nat.add_le_add_left e r) d) (beside d (beside r V))
      (ket (oldLabel t a b c i)) (ket (oldLabel t a b c j)) =
      if align t a b i j then entry e V (liveTag m b c a i) (liveTag m b c a j) else 0 := by
  intro r d
  rw [labels_eq,labels_eq,front_coeff (Nat.add_le_add_left e r) (beside r V),front_coeff e V]
  have hz : gridCode j.1 = gridCode i.1 ↔ i.1 = j.1 :=
    (PulseCompact.grid_inj _ _ _).eq_iff.trans eq_comm
  have hi : code (idleTag t a b j) = code (idleTag t a b i) ↔ idleTag t a b i = idleTag t a b j :=
    Encoding.inj.eq_iff.trans eq_comm
  by_cases h : i.1 = j.1
  · rw [if_pos (hz.mpr h)]
    by_cases he : idleTag t a b i = idleTag t a b j
    · rw [if_pos (hi.mpr he),if_pos (show align t a b i j from ⟨h,he⟩)]
      rfl
    rw [if_neg (mt hi.mp he),if_neg (fun h' : align t a b i j => he h'.2)]
  rw [if_neg (mt hz.mp h),if_neg (fun h' : align t a b i j => h h'.1)]

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Word
section

/-! # Actual word basis circuits on the two encoded word registers -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseGrid (wordRegister wordRegister_at routeCircuit route_length route_physical)
open PulseSparse (Modes)
open HaarDynamics (PulseChoice chosen)
open HaarLoops (States)
open HaarTail (routeBasis)
open PulseCompact (gridBits)
variable {p k l κ : ℕ}

abbrev DataState (p k l : ℕ) := PulseSparseBridge.Data p k l
abbrev DataGate (p k l : ℕ) := Circuit (width (Words p k l))

theorem word_bijective (p k l : ℕ) : Function.Bijective (code (A:=Words p k l)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨Encoding.inj,?_⟩
  have h : width (Words p k l) = k*(p+1)+l*(p+1) := by
    change width (PulseRoute.Source p 0 k) + width (PulseRoute.Source p 0 l) = _
    rw [PulseRoute.source_width,PulseRoute.source_width,add_zero]
  change Fintype.card ((Fin k → Fin (2*(2^p*1))) × (Fin l → Fin (2*(2^p*1)))) =
    Fintype.card (Fin (width (Words p k l)) → Bool)
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    h,mul_one,← pow_succ',← pow_mul,← pow_add]
  congr 1
  ring

theorem word_surj (p k l : ℕ) : Function.Surjective (wordRegister (Words p k l)) := by
  intro v
  refine ⟨WithLp.toLp 2 (fun i => v (code i)),?_⟩
  apply PiLp.ext
  intro b
  obtain ⟨i,rfl⟩ := (word_bijective p k l).surjective b
  exact wordRegister_at _ _

def dataEquiv (p k l : ℕ) : DataState p k l ≃ₗᵢ[ℂ] Space (width (Words p k l)) :=
  LinearIsometryEquiv.ofSurjective (wordRegister _) (word_surj p k l)

def action (U : DataGate p k l) : DataState p k l ≃ₗᵢ[ℂ] DataState p k l :=
  (dataEquiv p k l).trans ((run U).trans (dataEquiv p k l).symm)

theorem action_run (U : DataGate p k l) (v : DataState p k l) :
    run U (raw v) = raw (action U v) :=
  ((dataEquiv p k l).apply_symm_apply (run U (dataEquiv p k l v))).symm

def wordGate (p k l : ℕ) (y : PulseChoice) : DataGate p k l :=
  routeCircuit k l (b:=p) (t:=0) rfl rfl y

theorem action_route (p k l : ℕ) (dual : Bool) (y : PulseChoice) (v : States k l (2^p) 1) :
    action (wordGate p k l y) v.val =
      (routeBasis k l (chosen 1 ⟨p,rfl⟩ dual y) v).val := by
  apply (dataEquiv p k l).injective
  change raw _ = raw _
  rw [← action_run]
  exact route_physical (b:=p) (t:=0) rfl rfl dual y v

theorem wordGate_price {K : ℕ} (hk : k ≤ K) (hl : l ≤ K) (p : ℕ) (y : PulseChoice) :
    (wordGate p k l y).length ≤ K*(p+1) := by
  rw [wordGate,route_length]
  exact Nat.mul_le_mul (by split <;> assumption) (by split <;> omega)

def slice (x : Vec p k l κ) (z : Modes p (4*κ)) : DataState p k l :=
  WithLp.toLp 2 fun i => x (z,i)

def words (U : DataGate p k l) (x : Vec p k l κ) : Vec p k l κ :=
  WithLp.toLp 2 fun i => action U (slice x i.1) i.2

theorem words_slice (U : DataGate p k l) (x : Vec p k l κ) (z : Modes p (4*κ)) :
    slice (words U x) z = action U (slice x z) := rfl

theorem slice_ext {x y : Vec p k l κ} (h : ∀ z, slice x z = slice y z) : x = y := by
  apply PiLp.ext
  rintro ⟨z,i⟩
  exact congrArg (fun v => v i) (h z)

theorem norm_slices (x : Vec p k l κ) : ‖x‖^2 = ∑ z, ‖slice x z‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun z _ => (EuclideanSpace.norm_sq_eq (slice x z)).symm

theorem words_norm (U : DataGate p k l) (x : Vec p k l κ) : ‖words U x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_slices,norm_slices x]
  simp only [words_slice,LinearIsometryEquiv.norm_map]

theorem words_sub (U : DataGate p k l) (x y : Vec p k l κ) :
    words U x - words U y = words U (x-y) := by
  apply slice_ext
  intro z
  exact (map_sub (action U) (slice x z) (slice y z)).symm

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Active
section

/-! An active row of the sparse reference and the one-row analytic table
have equal matrix elements, including across distinct grid points. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingRecord PulseRoute
open PulseSparse (Requests request occupied Modes)
open PulseSparseBridge (subword full Reference Fits untouched)
open scoped Classical
variable {k l m p K B b κ τ M : ℕ} {a : Word p} {t : Fin m}
open PulseSparsePlace (signal Controls atSlot)
open PulseRoutePlace (DataRow)
open PulseSparseBridge (entry coeff)
open PulseCompact (gridBits gridCode concat beside defect)
open HaarDynamics (PulseChoice)
open PulseSparseSample (digits digits_signal digits_inj)
open NandCompiler (ket)
open PulseSparseBridge (addressPort)

def refAt (l : ℕ) (a : Word p) (e : rowWidth k m b 0 κ τ ≤ M) (D : Circuit (M+1)) :=
  atSlot (Fin k → Word p) (Signals 1 κ τ) (Source p 0 l)
    (Fin k → Word 1) (DataRow 0 k m (b^2)) a e D

def activeAt (K : ℕ) (a : Word p) (i : SparseInput p k l κ) : Prop :=
  a ∈ occupied (request K i.2.1)

theorem active_live {i : SparseInput p k l κ} (ha : activeAt K a i) (c : Header τ) :
    PulseSparsePlace.read a (fullLabel m K b c i) = liveTag m b c a i := by
  simp only [PulseSparsePlace.read,fullLabel,full,if_pos (show a ∈ occupied (request K i.2.1) from ha),
    liveTag,addressPort]

theorem active_alignment (t : Fin m) (hk : k ≤ K) (a : Word p) (b : ℕ) (c : Header τ)
    (i j : SparseInput p k l κ) (ha : activeAt K a i) :
    Fits [a] (fullLabel m K b c i) (fullLabel m K b c j) ∧
        (fullLabel m K b c i).1.2 a = (fullLabel m K b c j).1.2 a ↔ align t a b i j := by
  have hf := fit_ticket (v:=i.2.2) (v':=j.2.2) (x:=i.2.1) (x':=j.2.1)
    (z:=digits i.1) (z':=digits j.1) (B:=b^2) t hk c ha
  exact hf.trans (and_congr digits_inj.eq_iff Iff.rfl)

theorem active_entry (t : Fin m) (hk : k ≤ K) (a : Word p) (c : Header τ)
    (e : rowWidth k m b 0 κ τ ≤ M) (V : Circuit M) (D : Circuit (M+1))
    (hd : Controls V D) (hn : noCross e V) (i j : SparseInput p k l κ) (ha : activeAt K a i) :
    entry (Nat.le_add_right _ _) (refAt (k:=k) (m:=m) (b:=b) (τ:=τ) (κ:=κ) l a e D)
      (fullLabel m K b c i) (fullLabel m K b c j) =
      if align t a b i j then entry e V (liveTag m b c a i) (liveTag m b c a j) else 0 := by
  let _ : ∀ n : ℕ, Fintype (BitVec n) := fun n =>
    Fintype.ofEquiv _ (BitVec.equivFin (m:=n)).toEquiv.symm
  have hx : (fullLabel m K b c i).1.1.1 a = true := decide_eq_true ha
  rw [refAt,isolated_entry (PulseSparsePlace.full_row k m (b^2) κ τ) a e V D hd hn _ _ hx]
  have hf := active_alignment t hk a b c i j ha
  by_cases h : align t a b i j
  · rw [if_pos (hf.mpr h),if_pos h]
    have hm := ((ticket_outside (t:=t) (a:=a) (B:=b^2) (x:=i.2.1) (y:=j.2.1)).mp
      (congrArg Prod.snd h.2)).1
    have hj : activeAt K a j := by
      unfold activeAt
      rw [← PulseSparseBridge.request_eq K hm]
      exact ha
    rw [active_live ha,active_live hj]
  rw [if_neg (mt hf.mp h),if_neg h]
end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Apply
section

/-! # Lifting the paired-word change without touching the compressed table -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseSparse (Modes support rows)
open PulseCompact (gridBits beside beside_length defect)
open PulseSparsePlace (rowWidth)
open ShuffleLift (slot slot_run slot_ket)
open GridFlagAux (turn)
open Control (flat)
open HaarDynamics (PulseChoice)
variable {p m k l κ M K : ℕ}

def basisGate (m κ : ℕ) (U : DataGate p k l) : Circuit (width (Basis p m k l κ)) :=
  beside (width (PulseSparse.Table p (4*κ) m)) U

def tag (m : ℕ) (z : Modes p (4*κ)) : Space (width (Words p k l)) →ₗᵢ[ℂ] HW p m k l κ :=
  slot (GridFlagAux.turn (flat (width (PulseSparse.Table p (4*κ) m)) (width (Words p k l))))
    (code (rows m z (support z)))

theorem encoded (m : ℕ) (x : Vec p k l κ) :
    encode m x = ∑ z, tag m z (raw (slice x z)) := by
  rw [encode,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  simp only [raw,map_sum,map_smul,tag,slot_ket,GridFlagAux.pack_turn,← GridFlagAux.code_pair]
  rfl

theorem basisGate_action (m : ℕ) (U : DataGate p k l) (x : Vec p k l κ) :
    run (basisGate m κ U) (encode m x) = encode m (words U x) := by
  rw [encoded,encoded,map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [basisGate,beside,tag,slot_run,action_run,words_slice]

theorem basisGate_length (m κ : ℕ) (U : DataGate p k l) :
    (basisGate m κ U).length = U.length := beside_length _ _

theorem slice_project (m : ℕ) (x : Vec p k l κ) (z : Modes p (4*κ)) :
    slice (project m x) z = if (support z).card ≤ m then slice x z else 0 := by
  apply PiLp.ext
  intro i
  change project m x (z,i) = _
  rw [project_apply]
  by_cases hz : (support z).card ≤ m
  · rw [if_pos hz,if_pos (show fits m (z,i) from hz)]
    rfl
  · rw [if_neg hz,if_neg (show ¬ fits m (z,i) from hz)]
    rfl

theorem words_project (m : ℕ) (U : DataGate p k l) (x : Vec p k l κ) :
    words U (project m x) = project m (words U x) := by
  apply slice_ext
  intro z
  rw [words_slice,slice_project,slice_project,words_slice]
  split <;> simp

theorem words_tail (m : ℕ) (U : DataGate p k l) (x : Vec p k l κ) :
    tail m (words U x) = tail m x := by
  rw [tail,← words_project,words_sub,words_norm,tail]

theorem slice_turn (P : Circuit (gridBits 1 1 κ)) (q : Bool) (x : Vec p k l κ)
    (z : Modes p (4*κ)) :
    slice (PulseSparseRotate.turn P q x) z =
      ∑ w, PulseSparseRotate.tensor P q w z • slice x w := by
  apply PiLp.ext
  intro i
  change PulseSparseRotate.turn P q x (z,i) = _
  rw [turn_apply]
  have h (F : Modes p (4*κ) → DataState p k l) : (∑ w, F w) i = ∑ w, F w i :=
    map_sum (PiLp.proj 2 (𝕜:=ℂ) (fun _ : Words p k l => ℂ) i) F _
  rw [h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem words_turn (P : Circuit (gridBits 1 1 κ)) (q : Bool)
    (U : DataGate p k l) (x : Vec p k l κ) :
    PulseSparseRotate.turn P q (words U x) = words U (PulseSparseRotate.turn P q x) := by
  apply slice_ext
  intro z
  simp only [slice_turn,words_slice,map_sum,map_smul]

theorem word_charge {r : ℕ} {A : Kernel p k l κ}
    {e : width (Basis p m k l κ) ≤ M} {C : Circuit M}
    (hc : Represents m K A e C) (ha : Growth K A) (hb : Compared A)
    (hr : r+K ≤ m) (U : DataGate p k l) (x y : Vec p k l κ) :
    ‖defect (rotated e (basisGate m κ U) C) e
      (encode m (project r x)) (encode m (project (r+K) y))‖^2 + tail (r+K) y ^ 2 ≤
      (tail r x + gap A (words U x) (words U y))^2 := by
  rw [rotated_clean _ _ _ _ _,basisGate_action,basisGate_action,words_project,words_project]
  simpa only [words_tail] using step_charge hc ha hb hr (words U x) (words U y)

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Compare
section

/-! One controlled address on the full logical mode space is no worse than
the same row with a separate copy of every digit and all idle letters. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit RoutingRecord PulseRoute
open PulseSparse (Requests request occupied Modes)
open PulseSparseBridge (subword full Reference Fits untouched)
open scoped Classical
variable {k l m p K B b κ τ M : ℕ} {a : Word p} {t : Fin m}
open PulseSparsePlace (signal Controls atSlot)
open PulseRoutePlace (DataRow)
open PulseSparseBridge (entry coeff)
open PulseCompact (gridBits gridCode concat beside defect)
open HaarDynamics (PulseChoice)
open PulseSparseSample (digits digits_signal digits_inj)
open NandCompiler (ket)
open PulseSparseBridge (addressPort)
open HaarTail

def referenceState (m K b : ℕ) (c : Header τ) (x : GridAmplitudes k l p 0 κ) :=
  ketSum (fun i : SparseInput p k l κ => code (fullLabel m K b c i)) (fun i => tableIndex i x)

theorem slot_compare (t : Fin m) (hk : k ≤ K) (a : Word p) (dual : Bool)
    (y : PulseChoice) (s : BitVec (τ+2)) (e : rowWidth k m b 0 κ τ ≤ M)
    (V : Circuit M) (D : Circuit (M+1)) (hd : Controls V D) (hn : noCross e V)
    (x x' : GridAmplitudes k l p 0 κ)
    (hfix : ∀ z (i : PairWords k l (2^p) 1), (∀ j, mask (w:=0) (k:=k) (p:=p) i.1 j ≠ a) → x' z i = x z i) :
    let f := referenceState (k:=k) (l:=l) (p:=p) (κ:=κ) m K b (header dual y s)
    let g := inputGrid (k:=k) (l:=l) (w:=0) (κ:=κ) (ticket t a) t b a dual y s
    let r := idleWidth k l p 0 m b t
    let d := gridBits (2^p) 1 κ
    ‖defect (refAt (k:=k) (m:=m) (b:=b) (τ:=τ) (κ:=κ) l a e D) (Nat.le_add_right _ _)
      (f x) (f x')‖ ≤
    ‖defect (beside d (beside r V)) (Nat.add_le_add_left (Nat.add_le_add_left e r) d)
      (g x) (g x')‖ := by
  intro f g r d
  let c := header dual y s
  unfold f g referenceState
  rw [← ticket_sum t a b dual y s x,← ticket_sum t a b dual y s x']
  refine compare_skips (fullLabel_inj _ _ _ _) (oldLabel_inj _ _ _ _) _ _ _ _
    (activeAt K a) ?_ ?_ ?_ ?_
  · intro i hi j
    have he := active_entry (b:=b) (κ:=κ) t hk a c e V D hd hn i j hi
    exact he.trans (old_entry (k:=k) (m:=m) (b:=b) t a c e V i j).symm
  · intro i hi
    have hh : (fullLabel m K b c i).1.1.1 a = false := decide_eq_false hi
    exact skipped_slot a e V D hd (fullLabel m K b c i) hh
  · intro i hi j hij
    have he := old_entry (k:=k) (m:=m) (b:=b) t a c e V i j
    rw [if_neg (mt (unselected_align hk t a b i j hi) hij)] at he
    exact he
  · intro i hi
    refine hfix i.1 i.2 (fun j hj => hi ?_)
    rw [← hj]
    exact occupied_at hk i.2.1 j

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Path
section

/-!
# Telescoping with real data routing, moving capacity and approximate endpoints

The initial error may already have mass outside the zero-occupation
subspace. The same energy estimate carries this mass through the path.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect)
open Finset
variable {p k l m K κ M N r t : ℕ}

theorem projected_square (x : Vec p k l κ) (v : DataState p k l) (hr : r ≤ m) :
    ‖encode m (vacuum κ v) - encode m (project r x)‖^2 + tail r x ^ 2 =
      ‖vacuum κ v - x‖^2 := by
  have hv := (vacuum_small κ v).mono (Nat.zero_le r)
  rw [norm_sub_rev,norm_sub_rev (vacuum κ v) x,norm_sub_sq (𝕜:=ℂ),norm_sub_sq (𝕜:=ℂ),
    encode_inner (hv.mono hr) ((project_small r x).mono hr),project_inner _ hv,
    encode_norm (hv.mono hr),encode_norm ((project_small _ _).mono hr)]
  linarith only [decompose r x]

def accumulated (A : ℕ → Kernel p k l κ) (R : ℕ → DataGate p k l)
    (v : DataState p k l) (x : ℕ → Vec p k l κ) (t : ℕ) :=
  ‖vacuum κ v - x 0‖ + ∑ i ∈ range t, gap (A i) (words (R i) (x i)) (words (R i) (x (i+1)))

def Follows (K t : ℕ) (A : ℕ → Kernel p k l κ) (R : ℕ → DataGate p k l)
    (e : width (Basis p m k l κ) ≤ N) (C : Circuit N) : Prop :=
  ∀ (v : DataState p k l) (x : ℕ → Vec p k l κ),
    tail (t*K) (x t) ≤ accumulated A R v x t ∧
    ‖defect C e (encode m (vacuum κ v)) (encode m (project (t*K) (x t)))‖^2 ≤
      (t+1:ℝ) * (accumulated A R v x t ^ 2 - tail (t*K) (x t) ^ 2)

theorem follows_base (m K : ℕ) (A : ℕ → Kernel p k l κ) (R : ℕ → DataGate p k l) :
    Follows K 0 A R (le_refl (width (Basis p m k l κ))) [] := by
  intro v x
  rw [accumulated,zero_mul,range_zero,sum_empty,add_zero,Nat.cast_zero,zero_add,one_mul,defect]
  have h := projected_square (x 0) v (Nat.zero_le m)
  change _ ∧ ‖ReachPad (le_refl _) (encode m (vacuum κ v)) -
    ReachPad (le_refl _) (encode m (project 0 (x 0)))‖^2 ≤ _
  rw [← map_sub,LinearIsometry.norm_map]
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq h
  · exact (le_sub_iff_add_le).mpr h.le

theorem path (m K t : ℕ) (A : ℕ → Kernel p k l κ) (R : ℕ → DataGate p k l)
    (n : ℕ → ℕ) (hm : t*K ≤ m) (hc : ∀ i < t, Compiled m K (A i) (n i)) :
    ∃ N, ∃ e : width (Basis p m k l κ) ≤ N, ∃ C : Circuit N,
      C.length ≤ ∑ i ∈ range t, (2*(R i).length + n i) ∧ Follows K t A R e C := by
  induction t with
  | zero => exact ⟨_,_,[],by simp,follows_base m K A R⟩
  | succ t ih =>
    rw [Nat.succ_mul] at hm
    obtain ⟨N,e,C,hn,hi⟩ := ih ((Nat.le_add_right _ _).trans hm)
      (fun i h => hc i (Nat.lt_succ_of_lt h))
    obtain ⟨ha,hb,M,f,D,hd,he⟩ := hc t (Nat.lt_succ_self _)
    obtain ⟨W,hw,hW⟩ := merge _ (h:=e) (j:=f) C (rotated f (basisGate m κ (R t)) D)
    refine ⟨_,e.trans (le_max_left N M),W,?_,?_⟩
    · rw [hw,sum_range_succ,rotated_length,basisGate_length]
      exact Nat.add_le_add hn (Nat.add_le_add_left hd _)
    intro v x
    obtain ⟨ht,hX⟩ := hi v x
    have hs : accumulated A R v x (t+1) = accumulated A R v x t +
        gap (A t) (words (R t) (x t)) (words (R t) (x (t+1))) := by
      rw [accumulated,accumulated,sum_range_succ,add_assoc]
    rw [Nat.succ_mul,hs,Nat.cast_succ]
    have hq := word_charge he ha hb hm (R t) (x t) (x (t+1))
    obtain ⟨ht',hX'⟩ := budget_step (by positivity : 0 ≤ (t+1:ℝ)) (norm_nonneg _)
      (Real.sqrt_nonneg _) ht hX hq
    exact ⟨ht',(pow_le_pow_left₀ (norm_nonneg _) (hW _ _ _) 2).trans hX'⟩

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Step
section

/-! On the exact analytic trajectory the idle entries stay fixed for both
orientations. Thus the comparison applies without a circuit promise. -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

def sparseLeft (m K b κ τ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (u : ℝ) (v : W k l (2^p) (2^0)) :=
  referenceState (k:=k) (l:=l) (p:=p) (κ:=κ) m K b (header dual y (clockWord τ u))
    (wavesLeft (k:=k) (l:=l) (p:=p) (w:=0) κ hg dual y v)

theorem ref_stepLeft (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^0) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^0) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth k m b 0 κ τ ≤ M) (V : Circuit M) (hf : faithful (w:=0) (m:=m) hr hb h U e V)
    (D : Circuit (M+1)) (hd : Controls V D) (hn : noCross e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (u : ℝ)
    (j : Word p) (v : W k l (2^p) (2^0)) :
    let op := chosen (2^0) hg dual y
    let f := sparseLeft (k:=k) (l:=l) m K b κ τ hg dual y u
    ‖defect (refAt (k:=k) (m:=m) (b:=b) (κ:=κ) (τ:=τ) l j e D)
      (Nat.le_add_right _ _) (f v) (f (guardedBlock k l op b u j v))‖ ≤
      groupCost (r:=2^0) (g:=2^p) hr hb h U hg j dual y hk hl u v := by
  intro op f
  let i : Fin m := ⟨0,hm⟩
  let w := wavesLeft (k:=k) (l:=l) (p:=p) (w:=0) κ hg dual y
  have E : PulseCompact.groupCost (r:=2^0) (g:=2^p) hr hb h U hg j dual y hk hl u v =
      costLeft (k:=k) (l:=l) (r:=2^0) (g:=2^p) hr hb h U hg j dual y hk u v := by
    unfold PulseCompact.groupCost
    exact if_neg (by simp [hy])
  rw [E]
  have hs := slot_compare (k:=k) (l:=l) (b:=b) (κ:=κ) (τ:=τ) (p:=p) i hk j dual y (clockWord τ u)
    e V D hd hn (w v) (w (guardedBlock k l op b u j v))
    (PulseSparseSample.wavesLeft_idle (k:=k) (l:=l) (p:=p) (w:=0) κ hg dual y hy j b u v)
  have he := wavesLeft_error (k:=k) (l:=l) (p:=p) (w:=0) (a:=j) hk _ (ticket_unique i j) i (ticket_self i j)
    hr hb h U e V hf hg dual y u v
  exact hs.trans_eq he

def sparseRight (m K b κ τ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (u : ℝ) (v : W k l (2^p) (2^0)) :=
  referenceState (k:=l) (l:=k) (p:=p) (κ:=κ) m K b (header dual y (clockWord τ u))
    (wavesRight (k:=k) (l:=l) (p:=p) (w:=0) κ hg dual y v)

theorem ref_stepRight (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^0) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^0) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth l m b 0 κ τ ≤ M) (V : Circuit M) (hf : faithful (w:=0) (m:=m) hr hb h U e V)
    (D : Circuit (M+1)) (hd : Controls V D) (hn : noCross e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (u : ℝ)
    (j : Word p) (v : W k l (2^p) (2^0)) :
    let op := chosen (2^0) hg dual y
    let f := sparseRight (k:=k) (l:=l) m K b κ τ hg dual y u
    ‖defect (refAt (k:=l) (m:=m) (b:=b) (κ:=κ) (τ:=τ) k j e D)
      (Nat.le_add_right _ _) (f v) (f (guardedBlock k l op b u j v))‖ ≤
      groupCost (r:=2^0) (g:=2^p) hr hb h U hg j dual y hk hl u v := by
  intro op f
  let i : Fin m := ⟨0,hm⟩
  let w := wavesRight (k:=k) (l:=l) (p:=p) (w:=0) κ hg dual y
  have E : PulseCompact.groupCost (r:=2^0) (g:=2^p) hr hb h U hg j dual y hk hl u v =
      costRight (k:=k) (l:=l) (r:=2^0) (g:=2^p) hr hb h U hg j dual y hl u v := by
    unfold PulseCompact.groupCost
    exact if_pos hy
  rw [E]
  have hs := slot_compare (k:=l) (l:=k) (b:=b) (κ:=κ) (τ:=τ) (p:=p) i hl j dual y (clockWord τ u)
    e V D hd hn (w v) (w (guardedBlock k l op b u j v))
    (PulseSparseSample.wavesRight_idle (k:=k) (l:=l) (p:=p) (w:=0) κ hg dual y hy j b u v)
  have he := wavesRight_error (k:=k) (l:=l) (p:=p) (w:=0) (a:=j) hl _ (ticket_unique i j) i (ticket_self i j)
    hr hb h U e V hf hg dual y u v
  exact hs.trans_eq he

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Boundary
section

/-! # Removing all oscillator and control registers with both endpoint errors charged -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (finish rowWidth)
open HaarDynamics (PulseChoice)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

theorem Follows.error {A : ℕ → Kernel p k l κ} {R : ℕ → DataGate p k l}
    {e : width (Basis p m k l κ) ≤ N} {C : Circuit N}
    (hc : Follows K t A R e C) (hm : t*K ≤ m)
    (v w : DataState p k l) (x : ℕ → Vec p k l κ) :
    ‖defect C e (encode m (vacuum κ v)) (encode m (vacuum κ w))‖ ≤
      Real.sqrt (t+1) * accumulated A R v x t + ‖vacuum κ w - x t‖ := by
  obtain ⟨ht,hx⟩ := hc v x
  have h₁ : ‖defect C e (encode m (vacuum κ v)) (encode m (project (t*K) (x t)))‖ ≤
      Real.sqrt (t+1) * accumulated A R v x t := by
    apply (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) ((norm_nonneg _).trans ht))).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact hx.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity))
  have h₂ : ‖encode m (vacuum κ w) - encode m (project (t*K) (x t))‖ ≤ ‖vacuum κ w - x t‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (projected_square (x t) w hm)
  unfold defect
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ReachPad e (encode m (project (t*K) (x t)))) _).trans
    (add_le_add h₁ ?_)
  rw [← map_sub,LinearIsometry.norm_map,norm_sub_rev]
  exact h₂

theorem finish_path {A : ℕ → Kernel p k l κ} {R : ℕ → DataGate p k l}
    {e : width (Basis p m k l κ) ≤ M} {C : Circuit M}
    (hc : Follows K t A R e C) (hm : t*K ≤ m) :
    ∃ N, ∃ j : width (Words p k l) ≤ N, ∃ W : Circuit N,
      W.length ≤ 2*boundary p m k l κ + C.length ∧
      ∀ (v w : DataState p k l) (x : ℕ → Vec p k l κ),
        ‖defect W j (raw v) (raw w)‖ ≤
          Real.sqrt (t+1)*accumulated A R v x t + ‖vacuum κ w - x t‖ := by
  obtain ⟨N,j,W,hw,he⟩ := finish (vacuum_setup p m k l κ) e C
  refine ⟨N,j,W,hw,fun v w x => ?_⟩
  rw [he _ _ _ _ (initial_matches m κ v) (initial_matches m κ w)]
  exact hc.error hm v w x

def stepPrice (p K t T u τ a b : ℕ) :=
  2*(p+1) + perStep p K t T u τ a b

def allPrice (p K t T u τ a b : ℕ) :=
  2*boundaryRate p t (2*u) + t*stepPrice p K t T u τ a b

theorem circuit (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t) (hk : k ≤ K) (hl : l ≤ K)
    (hT : 0 < T) (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : ℕ → PulseChoice) (s : ℕ → BitVec (τ+2)) :
    ∃ J, ∃ e : width (Words p k l) ≤ J, ∃ C : Circuit J,
      C.length ≤ K*allPrice p K t T u τ U.length V.length ∧
      ∀ (v w : DataState p k l) (x : ℕ → Vec p k l (2*u)),
        ‖defect C e (raw v) (raw w)‖ ≤
          Real.sqrt (t+1) * (‖vacuum (2*u) v - x 0‖ + ∑ i ∈ range t,
            digitalError K f g U V P dual (y i) (s i)
              (words (wordGate p k l (y i)) (x i)) (words (wordGate p k l (y i)) (x (i+1)))) +
            ‖vacuum (2*u) w - x t‖ := by
  obtain ⟨J,e,C,hc,he⟩ := path (t*K) K t _ (fun i => wordGate p k l (y i)) _ le_rfl
    (fun i _ => stages hs hK ht hk hl hT f g U V hp dual (y i) (s i))
  obtain ⟨N',j,W,hw,he'⟩ := finish_path he le_rfl
  refine ⟨N',j,W,hw.trans ?_,fun v w x => ?_⟩
  · have h₁ : C.length ≤ t*(K*stepPrice p K t T u τ U.length V.length) := by
      refine hc.trans ?_
      have h₂ := Finset.sum_le_sum (s:=range t) (fun i _ =>
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 (wordGate_price hk hl p (y i)))
          (K*perStep p K t T u τ U.length V.length))
      refine h₂.trans_eq ?_
      rw [sum_const,card_range,smul_eq_mul]
      unfold stepPrice
      ring
    refine (Nat.add_le_add (Nat.mul_le_mul_left 2 (boundary_bound hK hk hl _ _ _)) h₁).trans_eq ?_
    unfold allPrice
    ring
  · simpa only [accumulated,stage_gap,digitalError] using he' v w x

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Play Sparse Step
section

/-! Compare the emitted sparse clock to the ideal unrounded step, including skipped slots. -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

theorem ref_stepLeft (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^0) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^0) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth k m b 0 κ τ ≤ M) (V : Circuit M) (hf : faithful (w:=0) (m:=m) hr hb h U e V)
    (D : Circuit (M+1)) (hd : Controls V D) (hn : noCross e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (sample u : ℝ)
    (j : Word p) (v : W k l (2^p) (2^0)) :
    let op := chosen (2^0) hg dual y
    let f := sparseLeft (k:=k) (l:=l) m K b κ τ hg dual y sample
    ‖defect (refAt (k:=k) (m:=m) (b:=b) (κ:=κ) (τ:=τ) l j e D)
      (Nat.le_add_right _ _) (f v) (f (guardedBlock k l op b u j v))‖ ≤
      PulseCompact.Program.groupCost (r:=2^0) (g:=2^p) hr hb h U hg j dual y hk hl sample u v := by
  intro op f
  let i : Fin m := ⟨0,hm⟩
  let w := wavesLeft (k:=k) (l:=l) (p:=p) (w:=0) κ hg dual y
  have E : PulseCompact.Program.groupCost (r:=2^0) (g:=2^p) hr hb h U hg j dual y hk hl sample u v =
      PulseCompact.Program.costLeft (k:=k) (l:=l) (r:=2^0) (g:=2^p) hr hb h U hg j dual y hk sample u v := by
    unfold PulseCompact.Program.groupCost
    exact if_neg (by simp [hy])
  rw [E]
  have hs := slot_compare (k:=k) (l:=l) (b:=b) (κ:=κ) (τ:=τ) (p:=p) i hk j dual y (clockWord τ sample)
    e V D hd hn (w v) (w (guardedBlock k l op b u j v))
    (PulseSparseSample.wavesLeft_idle (k:=k) (l:=l) (p:=p) (w:=0) κ hg dual y hy j b u v)
  have he := wavesLeft_error (k:=k) (l:=l) (p:=p) (w:=0) (a:=j) hk _ (ticket_unique i j) i (ticket_self i j)
    hr hb h U e V hf hg dual y sample u v
  exact hs.trans_eq he

theorem ref_stepRight (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^0) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^0) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth l m b 0 κ τ ≤ M) (V : Circuit M) (hf : faithful (w:=0) (m:=m) hr hb h U e V)
    (D : Circuit (M+1)) (hd : Controls V D) (hn : noCross e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (sample u : ℝ)
    (j : Word p) (v : W k l (2^p) (2^0)) :
    let op := chosen (2^0) hg dual y
    let f := sparseRight (k:=k) (l:=l) m K b κ τ hg dual y sample
    ‖defect (refAt (k:=l) (m:=m) (b:=b) (κ:=κ) (τ:=τ) k j e D)
      (Nat.le_add_right _ _) (f v) (f (guardedBlock k l op b u j v))‖ ≤
      PulseCompact.Program.groupCost (r:=2^0) (g:=2^p) hr hb h U hg j dual y hk hl sample u v := by
  intro op f
  let i : Fin m := ⟨0,hm⟩
  let w := wavesRight (k:=k) (l:=l) (p:=p) (w:=0) κ hg dual y
  have E : PulseCompact.Program.groupCost (r:=2^0) (g:=2^p) hr hb h U hg j dual y hk hl sample u v =
      PulseCompact.Program.costRight (k:=k) (l:=l) (r:=2^0) (g:=2^p) hr hb h U hg j dual y hl sample u v := by
    unfold PulseCompact.Program.groupCost
    exact if_pos hy
  rw [E]
  have hs := slot_compare (k:=l) (l:=k) (b:=b) (κ:=κ) (τ:=τ) (p:=p) i hl j dual y (clockWord τ sample)
    e V D hd hn (w v) (w (guardedBlock k l op b u j v))
    (PulseSparseSample.wavesRight_idle (k:=k) (l:=l) (p:=p) (w:=0) κ hg dual y hy j b u v)
  have he := wavesRight_error (k:=k) (l:=l) (p:=p) (w:=0) (a:=j) hl _ (ticket_unique i j) i (ticket_self i j)
    hr hb h U e V hf hg dual y sample u v
  exact hs.trans_eq he

end FourierSchur.PulseSlot.Playback

end
end

-- Pulse Sparse Sample Amplitude
section

/-! # Identification with the wave amplitudes of the actual guarded pulse -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (gridBits)
open PulseGrid (Digital encodeBasis inBasisCells changeDefect)
open PulseSlot (wavesLeft wavesRight)
open HaarDynamics (PulseChoice chosen)
open HaarPulse.Pulse (W)
open HaarLoops (States)
open HaarTail (routeBasis)
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {p k l κ : ℕ}

def wave (κ p k l : ℕ) (y : PulseChoice) (v : W k l (2^p) 1) : Vec p k l κ :=
  words (wordGate p k l y) (toVec p k l κ (encodeBasis (2^κ) k l (2^p) 1 y.2.2.1 v))

theorem toVec_slice (v : Digital (2^κ) k l (2^p) 1) (z : Cells p κ) :
    slice (toVec p k l κ v) (digits z) = (v z).val :=
  PiLp.ext fun i => toVec_apply v z i

theorem wave_at (κ : ℕ) (dual : Bool) (y : PulseChoice) (v : W k l (2^p) 1)
    (z : Cells p κ) (i : Words p k l) :
    wave κ p k l y v (digits z,i) =
      (routeBasis k l (chosen 1 ⟨p,rfl⟩ dual y)
        (encodeBasis (2^κ) k l (2^p) 1 y.2.2.1 v z)).val i := by
  change slice (wave κ p k l y v) (digits z) i = _
  rw [wave,words_slice,toVec_slice,action_route p k l dual]

theorem wave_left (κ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (v : W k l (2^p) 1) (z : Cells p κ) (i : Words p k l) :
    wave κ p k l y v (digits z,i) = wavesLeft (w:=0) κ hg dual y v z i := by
  rw [wave_at κ dual]
  rfl

theorem wave_right (κ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (v : W k l (2^p) 1) (z : Cells p κ) (i : Words p k l) :
    wave κ p k l y v (digits z,i) = wavesRight (w:=0) κ hg dual y v z i.swap := by
  rw [wave_at κ dual]
  rfl

theorem wave_difference (κ : ℕ) (dual : Bool) (y : PulseChoice) (v w : W k l (2^p) 1) :
    ‖wave κ p k l y v - wave κ p k l y w‖ =
      ‖inBasisCells κ k l (chosen 1 ⟨p,rfl⟩ dual y) v -
        inBasisCells κ k l (chosen 1 ⟨p,rfl⟩ dual y) w‖ := by
  have he (x : W k l (2^p) 1) : inBasisCells κ k l (chosen 1 ⟨p,rfl⟩ dual y) x =
      run (PulseCompact.beside (gridBits (2^p) 1 κ) (wordGate p k l y))
        (PulseGrid.digitalWires κ k l (2^p) 1 (encodeBasis (2^κ) k l (2^p) 1 y.2.2.1 x)) :=
    (PulseGrid.run_changed κ (b:=p) (t:=0) rfl rfl dual y false _).symm
  rw [he,he,← map_sub,LinearIsometryEquiv.norm_map,← map_sub,LinearIsometry.norm_map,
    wave,wave,words_sub,words_norm,← map_sub,LinearIsometry.norm_map]

theorem wave_change (P : Circuit (gridBits 1 1 κ)) (hκ : 0 < κ) (y : PulseChoice)
    (v : W k l (2^p) 1) :
    ‖turn P y.2.2.1 (words (wordGate p k l y) (sample P k l p false v)) -
      wave κ p k l y v‖ =
      ‖changeDefect (2^κ) (sequence p) false y.2.2.1 v‖ := by
  rw [words_turn,sample,transition _ hκ,wave,words_sub,words_norm,← map_sub,
    LinearIsometry.norm_map,changeDefect,PulseGrid.coordDiff]
  cases he : y.2.2.1
  · change ‖_ - _‖ = ‖(0 : Digital (2^κ) k l (2^p) 1)‖
    rw [PulseGrid.switch,if_pos rfl]
    change ‖encodeBasis _ _ _ _ _ false v - encodeBasis _ _ _ _ _ false v‖ = _
    rw [sub_self]
  · rfl

end FourierSchur.PulseSparseSample

end
end

-- Pulse Sparse Sample Norm
section

/-! # Square-summable charges over arbitrary reference systems and retained seeds -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseGrid (CoherentBound coherent_add coherent_zero)
open Finset
open scoped Real
variable {I E F : Type*} {n : ℕ} {ε δ : ℝ}

theorem dominate [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : I → Fin n → E} {g : I → Fin n → F}
    (h : CoherentBound f ε) (he : ∀ i z, ‖g i z‖ ≤ ‖f i z‖) :
    CoherentBound g ε := by
  have hp (i : I) : ∑ z, ‖g i z‖^2 ≤ ∑ z, ‖f i z‖^2 :=
    sum_le_sum fun z _ => pow_le_pow_left₀ (norm_nonneg _) (he i z) _
  have hs := Summable.of_nonneg_of_le (fun _ => sum_nonneg fun _ _ => sq_nonneg _) hp h.1
  exact ⟨hs,(Real.sqrt_le_sqrt (hs.tsum_le_tsum hp h.1)).trans h.2⟩

theorem as_norm [NormedAddCommGroup E] {f : I → Fin n → E}
    (h : CoherentBound f ε) : CoherentBound (fun i z => ‖f i z‖) ε :=
  dominate h (fun i z => le_of_eq (Real.norm_of_nonneg (norm_nonneg _)))

theorem scale {f : I → Fin n → ℝ} (h : CoherentBound f ε) {c : ℝ} (hc : 0 ≤ c) :
    CoherentBound (fun i z => c * f i z) (c*ε) := by
  have he (i : I) : ∑ z, ‖c * f i z‖^2 = c^2 * ∑ z, ‖f i z‖^2 := by
    simp only [norm_mul,Real.norm_of_nonneg hc,mul_pow,Finset.mul_sum]
  simp only [CoherentBound,he]
  refine ⟨h.1.mul_left _,?_⟩
  rw [tsum_mul_left,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc]
  exact mul_le_mul_of_nonneg_left h.2 hc

theorem sum_charges (t : ℕ) (f : ℕ → I → Fin n → ℝ) (d : ℕ → ℝ)
    (h : ∀ j < t, CoherentBound (f j) (d j)) :
    CoherentBound (fun i z => ∑ j ∈ range t, f j i z) (∑ j ∈ range t, d j) := by
  induction t with
  | zero => simpa only [range_zero,sum_empty] using coherent_zero I n ℝ
  | succ t ih =>
    simp only [sum_range_succ]
    exact coherent_add (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h t (Nat.lt_succ_self _))

end FourierSchur.PulseSparseSample

end
end

-- Pulse Sparse Sample Error
section

/-! # A one-step estimate in terms of the digital reference, guard, and grid changes -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (gridBits)
open PulseGrid (Digital encodeBasis inBasisCells changeDefect)
open PulseSparsePlace (rowWidth control)
open HaarDynamics (PulseChoice chosen)
open HaarPulse.Pulse (W)
variable {p m k l κ K B τ M N : ℕ}

theorem gap_triangle {A : Kernel p k l κ} (ha : Compared A) (x u v y : Vec p k l κ) :
    gap A x y ≤ ‖x-u‖ + gap A u v + ‖v-y‖ := by
  obtain ⟨R,_,N,h,D,f,hd⟩ := ha
  rw [← hd.error,← hd.error,← amplitudes_norm hd.1 (x-u),← amplitudes_norm hd.1 (v-y),
    amplitudes_sub,amplitudes_sub]
  exact PulseSparsePlace.lift_error h D _ _ _ _

theorem coordinate_compared (p K : ℕ) (f : rowWidth k m B κ τ ≤ M)
    (g : rowWidth l m B κ τ ≤ N) (U : Circuit M) (V : Circuit N)
    (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2)) :
    Compared (coordinateStage p K f g U V dual y s) := by
  rw [coordinateStage]
  split
  · obtain ⟨D,_,hd⟩ := control V
    exact ⟨_,_,_,_,_,_,reference_second p k K g V D hd _⟩
  · obtain ⟨D,_,hd⟩ := control U
    exact ⟨_,_,_,_,_,_,reference_first p l K f U D hd _⟩

def comparison (p K : ℕ) (f : rowWidth k m B κ τ ≤ M) (g : rowWidth l m B κ τ ≤ N)
    (U : Circuit M) (V : Circuit N) (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2))
    (x z : W k l (2^p) 1) :=
  gap (coordinateStage p K f g U V dual y s) (wave κ p k l y x) (wave κ p k l y z)

def drift (p k l κ : ℕ) (y : PulseChoice) (v : W k l (2^p) 1) :=
  ‖changeDefect (2^κ) (sequence p) false y.2.2.1 v‖

theorem local_error (hκ : 0 < κ) (K : ℕ) (f : rowWidth k m B κ τ ≤ M)
    (g : rowWidth l m B κ τ ≤ N) (U : Circuit M) (V : Circuit N)
    (P : Circuit (gridBits 1 1 κ)) (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2))
    (x z w : W k l (2^p) 1) :
    digitalError K f g U V P dual y s
      (words (wordGate p k l y) (sample P k l p false x))
      (words (wordGate p k l y) (sample P k l p false w)) ≤
    drift p k l κ y x + comparison p K f g U V dual y s x z +
      ‖wave κ p k l y z - wave κ p k l y w‖ + drift p k l κ y w := by
  rw [digitalError,comparison,drift,drift]
  refine (gap_triangle (coordinate_compared _ _ _ _ _ _ _ _ _) _
    (wave κ p k l y x) (wave κ p k l y z) _).trans ?_
  rw [wave_change _ hκ,add_assoc _ ‖wave κ p k l y z - wave κ p k l y w‖]
  apply add_le_add le_rfl
  refine (norm_sub_le_norm_sub_add_norm_sub _ (wave κ p k l y w) _).trans ?_
  rw [norm_sub_rev (wave κ p k l y w),wave_change _ hκ]

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Waves
section

/-! Sum over all physical modes by the exact grid-to-digits bijection,
with the second orientation exchanging the word factors. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

open PulseSparseBridge (amplitudes before after)
open PulseSparseSample (wave cellEquiv)
open NandCompiler (ket)

theorem wave_before (m K b κ : ℕ) (c : Header τ) (hg : ∃ j : ℕ, 2^p = 2^j)
    (dual : Bool) (y : PulseChoice) (v : W k l (2^p) 1) :
    amplitudes (before m K (b^2) c) (wave κ p k l y v) =
      ketSum (fun i : SparseInput p k l κ => code (fullLabel m K b c i))
        (fun i => tableIndex i (wavesLeft (k:=k) (l:=l) (w:=0) κ hg dual y v)) := by
  symm
  refine Fintype.sum_equiv (Equiv.prodCongr (cellEquiv p κ) (Equiv.refl _)) _ _ ?_
  rintro ⟨z,i⟩
  change wavesLeft (k:=k) (l:=l) (w:=0) κ hg dual y v z i • _ =
    wave κ p k l y v (PulseSparseSample.digits z,i) • _
  rw [PulseSparseSample.wave_left κ hg dual y v z i]
  rfl

theorem wave_after (m K b κ : ℕ) (c : Header τ) (hg : ∃ j : ℕ, 2^p = 2^j)
    (dual : Bool) (y : PulseChoice) (v : W k l (2^p) 1) :
    amplitudes (after m K (b^2) c) (wave κ p k l y v) =
      ketSum (fun i : SparseInput p l k κ => code (fullLabel m K b c i))
        (fun i => tableIndex i (wavesRight (k:=k) (l:=l) (w:=0) κ hg dual y v)) := by
  symm
  refine Fintype.sum_equiv (Equiv.prodCongr (cellEquiv p κ) (Equiv.prodComm _ _)) _ _ ?_
  rintro ⟨z,i⟩
  change wavesRight (k:=k) (l:=l) (w:=0) κ hg dual y v z i • _ =
    wave κ p k l y v (PulseSparseSample.digits z,i.swap) • _
  rw [PulseSparseSample.wave_right κ hg dual y v z i.swap]
  rfl

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Sparse Coherent
section

/-! Prefix estimates suffice even with an arbitrary external reference. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
noncomputable section
namespace FourierSchur.PulseSlot
open Model HaarTail PulseGrid PulseCompact
open scoped Classical
universe u
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {m n N d : ℕ} {I : Type u} {J : Type}

theorem chain_flatten (C : J → Circuit N) (l : List J) :
    chain C l = l.reverse.flatMap C := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [chain,ih]

theorem sweep_coherent (h : n ≤ N) (A : E → Space n) (C : Fin m → Circuit N)
    (T : Fin m → E ≃ₗᵢ[ℂ] E) (hc : ∀ i j x, T i (T j x) = T j (T i x))
    (x : I → Fin d → E) (δ : ℝ)
    (cost : Fin m → E → ℝ)
    (hst : ∀ a u, ‖defect (C a) h (A u) (A (T a u))‖ ≤ cost a u)
    (he : ∀ a (l : List (Fin m)), let r := fun i => ∑ z, (cost a (groupProduct T l (x i z)))^2
      Summable r ∧ Real.sqrt (∑' i, r i) ≤ δ) :
    CoherentBound (fun i z => ‖defect ((List.finRange m).flatMap C) h (A (x i z))
      (A (groupProduct T Finset.univ.toList (x i z)))‖) (m*δ) := by
  have hp : (List.finRange m).reverse.Perm Finset.univ.toList := by
    apply (List.reverse_perm (List.finRange m)).trans
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange m) (Finset.nodup_toList _)).mpr
    simp
  let v := fun l i z => ReachPad h (A (groupProduct T l (x i z)))
  have H (l : List (Fin m)) (a : Fin m) : CircuitBound (C a) (v l) (v (a::l)) δ := by
    have hcost : CoherentBound (fun i z => cost a (groupProduct T l (x i z))) δ := by
      simpa only [CoherentBound,Real.norm_eq_abs,sq_abs] using he a l
    refine PulseSparseSample.dominate hcost ?_
    intro i z
    exact (hst a (groupProduct T l (x i z))).trans (le_abs_self _)
  have ht := chain_error C (List.finRange m).reverse v H
  rw [chain_flatten,List.reverse_reverse,List.length_reverse,List.length_finRange] at ht
  have hh : v (List.finRange m).reverse = v Finset.univ.toList := by
    funext i z
    unfold v
    rw [product_order T hc hp]
  rw [hh] at ht
  exact PulseSparseSample.as_norm ht

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Schedule
section

/-! # Cumulative reference-system error for one sparse circuit -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

universe ι

theorem empty_defect (κ : ℕ) (v w : DataState p k l) :
    ‖defect [] le_rfl (raw v) (raw w)‖ = ‖vacuum κ v - vacuum κ w‖ := by
  have h : vacuum κ v - vacuum κ w = vacuum κ (v - w) := by
    apply PiLp.ext
    intro i
    by_cases hi : i.1 = 0 <;> simp [vacuum,hi]
  change ‖ReachPad le_rfl (dataEquiv p k l v) - ReachPad le_rfl (dataEquiv p k l w)‖ = _
  rw [← map_sub,LinearIsometry.norm_map,← map_sub,LinearIsometryEquiv.norm_map,h,vacuum_norm]

theorem assemble (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hT : 0 < T) (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : ℕ → PulseChoice) (s : ℕ → BitVec (τ+2)) (hu : 0 < u) :
    ∃ J, ∃ e : width (Words p k l) ≤ J, ∃ C : Circuit J,
      C.length ≤ K*allPrice p K t T u τ U.length V.length ∧
      ∀ {I : Type ι} {d : ℕ} (v w : I → Fin d → DataState p k l)
        (x z : ℕ → I → Fin d → W k l (2^p) 1)
        (a b : ℝ) (α δ γ β : ℕ → ℝ),
        CoherentBound (fun i q => vacuum (2*u) (v i q) - sample P k l p false (x 0 i q)) a →
        CoherentBound (fun i q => vacuum (2*u) (w i q) - sample P k l p false (x t i q)) b →
        (∀ j < t, CoherentBound (fun i q => drift p k l (2*u) (y j) (x j i q)) (α j)) →
        (∀ j < t, CoherentBound (fun i q => comparison p K f g U V dual (y j) (s j)
          (x j i q) (z j i q)) (δ j)) →
        (∀ j < t, CoherentBound (fun i q => wave (2*u) p k l (y j) (z j i q) -
          wave (2*u) p k l (y j) (x (j+1) i q)) (γ j)) →
        (∀ j < t, CoherentBound (fun i q => drift p k l (2*u) (y j) (x (j+1) i q)) (β j)) →
        CoherentBound (fun i q => defect C e (raw (v i q)) (raw (w i q)))
          (Real.sqrt (t+1)*(a + ∑ j ∈ range t, (α j + δ j + γ j + β j)) + b) := by
  by_cases ht : 0 < t
  · obtain ⟨J,e,C,hc,he⟩ := circuit hs hK ht hk hl hT f g U V hp dual y s
    refine ⟨J,e,C,hc,?_⟩
    intro I d v w x z a b α δ γ β ha hb hα hδ hγ hβ
    let costs := fun j i q => drift p k l (2*u) (y j) (x j i q) +
      comparison p K f g U V dual (y j) (s j) (x j i q) (z j i q) +
      ‖wave (2*u) p k l (y j) (z j i q) - wave (2*u) p k l (y j) (x (j+1) i q)‖ +
      drift p k l (2*u) (y j) (x (j+1) i q)
    have hcost := sum_charges t costs (fun j => α j + δ j + γ j + β j)
      (fun j hj => coherent_add (coherent_add (coherent_add (hα j hj) (hδ j hj))
        (as_norm (hγ j hj))) (hβ j hj))
    refine dominate (coherent_add (scale (coherent_add (as_norm ha) hcost)
      (Real.sqrt_nonneg (↑t + 1))) (as_norm hb)) ?_
    intro i q
    refine (he (v i q) (w i q) (fun j => sample P k l p false (x j i q))).trans ?_
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Real.sqrt_nonneg _)) le_rfl
    exact sum_le_sum fun j _ => local_error (by omega) K f g U V P dual (y j) (s j)
      (x j i q) (z j i q) (x (j+1) i q)
  · have hz : t = 0 := by omega
    subst t
    refine ⟨_,le_rfl,[],Nat.zero_le _,?_⟩
    intro I d v w x z a b α δ γ β ha hb _ _ _ _
    simp only [Nat.cast_zero,zero_add,Real.sqrt_one,range_zero,sum_empty,add_zero,one_mul]
    refine dominate (coherent_add (as_norm ha) (as_norm hb)) fun i q => ?_
    rw [empty_defect (2*u),Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    rw [norm_sub_rev (vacuum (2*u) (w i q)) (sample P k l p false (x 0 i q))]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Choice
section

/-! The comparison used by the actual sparse trajectory in either orientation. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

open PulseSparseBridge (referenceProgram reference_first reference_second)
open PulseSparseSample (comparison wave)
open PulseSparseRotate (coordinateStage)

theorem compareLeft (K : ℕ) (f : PulseSparsePlace.rowWidth k m (b^2) κ τ ≤ M)
    (g : PulseSparsePlace.rowWidth l m (b^2) κ τ ≤ N) (U : Circuit M) (V : Circuit N)
    (D : Circuit (M+1)) (hd : Controls U D)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = false)
    (s : BitVec (τ+2)) (v w : W k l (2^p) 1) :
    let A := fun x : W k l (2^p) 1 => referenceState (k:=k) (l:=l) (p:=p) (κ:=κ) m K b (header dual y s)
      (wavesLeft (k:=k) (l:=l) (w:=0) (p:=p) κ hg dual y x)
    let H := referenceProgram (m:=m) (B:=b^2) (k:=k) (κ:=κ) (τ:=τ) p l f D
    comparison (k:=k) (l:=l) (m:=m) (B:=b^2) (κ:=κ) (τ:=τ) p K f g U V dual y s v w =
      ‖defect H (Nat.le_add_right _ _) (A v) (A w)‖ := by
  intro A H
  have hr := reference_first (k:=k) (m:=m) (B:=b^2) (κ:=κ) (τ:=τ) p l K f U D hd (header dual y s)
  rw [comparison,coordinateStage,if_neg (by simp [hy])]
  refine (hr.error (wave κ p k l y v) (wave κ p k l y w)).symm.trans ?_
  exact congrArg₂ (fun x z => ‖defect H (Nat.le_add_right _ _) x z‖)
    (wave_before m K b κ (header dual y s) hg dual y v)
    (wave_before m K b κ (header dual y s) hg dual y w)

theorem compareRight (K : ℕ) (f : PulseSparsePlace.rowWidth k m (b^2) κ τ ≤ M)
    (g : PulseSparsePlace.rowWidth l m (b^2) κ τ ≤ N) (U : Circuit M) (V : Circuit N)
    (D : Circuit (N+1)) (hd : Controls V D)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true)
    (s : BitVec (τ+2)) (v w : W k l (2^p) 1) :
    let A := fun x : W k l (2^p) 1 => referenceState (k:=l) (l:=k) (p:=p) (κ:=κ) m K b (header dual y s)
      (wavesRight (k:=k) (l:=l) (w:=0) (p:=p) κ hg dual y x)
    let H := referenceProgram (m:=m) (B:=b^2) (k:=l) (κ:=κ) (τ:=τ) p k g D
    comparison (k:=k) (l:=l) (m:=m) (B:=b^2) (κ:=κ) (τ:=τ) p K f g U V dual y s v w =
      ‖defect H (Nat.le_add_right _ _) (A v) (A w)‖ := by
  intro A H
  have hr := reference_second (l:=l) (m:=m) (B:=b^2) (κ:=κ) (τ:=τ) p k K g V D hd (header dual y s)
  rw [comparison,coordinateStage,if_pos hy]
  refine (hr.error (wave κ p k l y v) (wave κ p k l y w)).symm.trans ?_
  exact congrArg₂ (fun x z => ‖defect H (Nat.le_add_right _ _) x z‖)
    (wave_after m K b κ (header dual y s) hg dual y v)
    (wave_after m K b κ (header dual y s) hg dual y w)

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Sparse Scan Left
section

/-! Coherent comparison of the entire physical left sweep. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

open PulseSparseBridge (referenceProgram amplitudes before)

universe u
variable {d : ℕ} {I : Type u}
theorem scanLeft (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^0) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^0) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth k m b 0 κ τ ≤ M) (V : Circuit M)
    (hf : faithful (w:=0) (m:=m) (k:=k) hr hb h U e V)
    (D : Circuit (M+1)) (hd : Controls V D) (hn : noCross e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = false)
    (x : I → Fin d → W k l (2^p) (2^0)) (u δ : ℝ)
    (he : ∀ (j : Word p) (as : List (Word p)), let T := guardedBlock k l (chosen (2^0) hg dual y) b u
       let r := fun i => ∑ z, (groupCost (g:=2^p) (r:=2^0) hr hb h U hg j dual y hk hl u (groupProduct T as (x i z)))^2
       Summable r ∧ Real.sqrt (∑' i, r i) ≤ δ) :
    let op := chosen (2^0) hg dual y
    let f := sparseLeft (k:=k) (l:=l) m K b κ τ hg dual y u
    let R := groupedPulse k l op b u
    let H := referenceProgram (m:=m) (B:=b^2) (k:=k) (κ:=κ) (τ:=τ) p l e D
    CoherentBound (fun i z => ‖defect H (Nat.le_add_right _ _) (f (x i z)) (f (R (x i z)))‖)
      ((2^p : ℕ) * δ) := by
  intro op f R H
  let T := guardedBlock k l op b u
  let C := fun j => refAt (k:=k) (m:=m) (b:=b) (κ:=κ) (τ:=τ) l (p:=p) j e D
  let cost := fun j => groupCost (g:=2^p) (r:=2^0) (k:=k) (l:=l) hr hb h U hg j dual y hk hl u
  exact sweep_coherent (m:=2^p) (Nat.le_add_right _ _) f C T
    (guardedBlock_commute op b u u) x δ cost
    (ref_stepLeft (p:=p) (κ:=κ) (τ:=τ) (b:=b) hm hk hl hr hb h U e V hf D hd hn
      hg dual y hy u) he
end FourierSchur.PulseSlot

end
end

-- Pulse Slot Sparse Scan Right
section

/-! Coherent comparison of the entire physical right sweep. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

open PulseSparseBridge (referenceProgram amplitudes after)

universe u
variable {d : ℕ} {I : Type u}
theorem scanRight (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^0) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^0) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth l m b 0 κ τ ≤ M) (V : Circuit M)
    (hf : faithful (w:=0) (m:=m) (k:=l) hr hb h U e V)
    (D : Circuit (M+1)) (hd : Controls V D) (hn : noCross e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true)
    (x : I → Fin d → W k l (2^p) (2^0)) (u δ : ℝ)
    (he : ∀ (j : Word p) (as : List (Word p)), let T := guardedBlock k l (chosen (2^0) hg dual y) b u
       let r := fun i => ∑ z, (groupCost (g:=2^p) (r:=2^0) hr hb h U hg j dual y hk hl u (groupProduct T as (x i z)))^2
       Summable r ∧ Real.sqrt (∑' i, r i) ≤ δ) :
    let op := chosen (2^0) hg dual y
    let f := sparseRight (k:=k) (l:=l) m K b κ τ hg dual y u
    let R := groupedPulse k l op b u
    let H := referenceProgram (m:=m) (B:=b^2) (k:=l) (κ:=κ) (τ:=τ) p k e D
    CoherentBound (fun i z => ‖defect H (Nat.le_add_right _ _) (f (x i z)) (f (R (x i z)))‖)
      ((2^p : ℕ) * δ) := by
  intro op f R H
  let T := guardedBlock k l op b u
  let C := fun j => refAt (k:=l) (m:=m) (b:=b) (κ:=κ) (τ:=τ) k (p:=p) j e D
  let cost := fun j => groupCost (g:=2^p) (r:=2^0) (k:=k) (l:=l) hr hb h U hg j dual y hk hl u
  exact sweep_coherent (m:=2^p) (Nat.le_add_right _ _) f C T
    (guardedBlock_commute op b u u) x δ cost
    (ref_stepRight (p:=p) (κ:=κ) (τ:=τ) (b:=b) hm hk hl hr hb h U e V hf D hd hn
      hg dual y hy u) he
end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Orbit
section

/-! # Basis changes and grouped pulses on the exact infinite-dimensional prefix -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

open HaarLoops (States initial)
open HaarPulse.Pulse (family)
open HaarDynamics HaarFinalParam
open HaarTail (groupedPulse)
open PulseGrid (clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prepError prep_clock)
open scoped Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type*} {L c D h d : ℕ} {a A C ε : ℝ}

def atStep (dual : Bool) (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1)
    (y : ℕ → PulseChoice) (time : ℕ → ℝ) (h : ℕ) (i : I) (z : Fin dist.n) :
    W k l (2^p) 1 :=
  pulseState (k:=k) (l:=l) (g:=2^p) (r:=1) dual dist (x i)
    ((chosen 1 ⟨p,rfl⟩ dual) ∘ y) time h z

def grouped (p k l L c : ℕ) (dual : Bool) (y : PulseChoice) (time : ℝ) :=
  groupedPulse k l (chosen 1 (g:=2^p) ⟨p,rfl⟩ dual y) (HaarTail.capacity 1 L c) time

theorem prefix_drift (hg : 2^p = Moments.groupCount K (bits L c D)) (hr : 1 = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1)
    (y : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (hk : k ≤ 2^p*1*1) (hl : l ≤ 2^p*1*1)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |time i| ≤ duration L c)
    (q : PulseChoice) (hA : 0 < A) :
    CoherentBound (fun i z => drift p k l (2*clockDepth a A L c) q
      (atStep dual dist x y time h i z)) (Real.exp (-(A*L))) := by
  have hs := (chosen_regime hL ha hD hg hr).2.1
  have hd := (clock_bounds hL ha hA).1
  have h₁ := PulseGrid.reference_error (k:=k) (l:=l) (g:=2^p) (r:=1) (h:=h)
    (clockDepth a A L c) hd (sequence p) (sequence_nodup p) (sequence_finset p)
    ((chosen 1 (chosen_count hg) dual) ∘ y) time
    hk hl (fun i _ => (chosen_allowed 1 (chosen_count hg) dual (y i)).phase)
    (duration_range hL c).1.le ht false q.2.2.1 dual dist x hx
  apply as_norm
  exact ⟨h₁.1,h₁.2.trans (PulseGrid.loss_clock hL ha hA hs hh)⟩

theorem prefix_guard (κ : ℕ) (hg : 2^p = Moments.groupCount K (bits L c D)) (hr : 1 = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1)
    (y : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L c) (hk : k ≤ 2^p*1*1) (hl : l ≤ 2^p*1*1)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |time i| ≤ duration L c)
    (hlg : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero (2^p*1) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hA : Real.exp (A+4*(a+1)) ≤ L) :
    let v := atStep dual dist x y time
    let G := grouped p k l L c dual (y h) (time h)
    CoherentBound (fun i z => wave κ p k l (y h) (G (v h i z)) -
      wave κ p k l (y h) (v (h+1) i z)) (2*Real.exp (-(A*L))) := by
  intro v G
  have hg' := PulseGrid.guard_transition (h:=h) κ hg hr dual dist x y time
    hL ha hlg hD hC hd hh hk hl hx ht hA
  exact dominate hg' fun i z =>
    (wave_difference κ dual (y h) (G (v h i z)) (v (h+1) i z)).le

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Play Sparse Scan Left
section

/-! Coherent sparse scan on a supplied time word. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

open PulseSparseBridge (referenceProgram amplitudes before)

universe u
variable {d : ℕ} {I : Type u}
theorem scanLeft (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^0) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^0) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth k m b 0 κ τ ≤ M) (V : Circuit M)
    (hf : faithful (w:=0) (m:=m) (k:=k) hr hb h U e V)
    (D : Circuit (M+1)) (hd : Controls V D) (hn : noCross e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = false)
    (x : I → Fin d → W k l (2^p) (2^0)) (sample u δ : ℝ)
    (he : ∀ (j : Word p) (as : List (Word p)), let T := guardedBlock k l (chosen (2^0) hg dual y) b u
       let r := fun i => ∑ z, (PulseCompact.Program.groupCost (g:=2^p) (r:=2^0) hr hb h U hg j dual y hk hl sample u (groupProduct T as (x i z)))^2
       Summable r ∧ Real.sqrt (∑' i, r i) ≤ δ) :
    let op := chosen (2^0) hg dual y
    let f := sparseLeft (k:=k) (l:=l) m K b κ τ hg dual y sample
    let R := groupedPulse k l op b u
    let H := referenceProgram (m:=m) (B:=b^2) (k:=k) (κ:=κ) (τ:=τ) p l e D
    CoherentBound (fun i z => ‖defect H (Nat.le_add_right _ _) (f (x i z)) (f (R (x i z)))‖)
      ((2^p : ℕ) * δ) := by
  intro op f R H
  let T := guardedBlock k l op b u
  let C := fun j => refAt (k:=k) (m:=m) (b:=b) (κ:=κ) (τ:=τ) l (p:=p) j e D
  let cost := fun j => PulseCompact.Program.groupCost (g:=2^p) (r:=2^0) (k:=k) (l:=l) hr hb h U hg j dual y hk hl sample u
  exact sweep_coherent (m:=2^p) (Nat.le_add_right _ _) f C T
    (guardedBlock_commute op b u u) x δ cost
    (ref_stepLeft (p:=p) (κ:=κ) (τ:=τ) (b:=b) hm hk hl hr hb h U e V hf D hd hn
      hg dual y hy sample u) he
end FourierSchur.PulseSlot.Playback

end
end

-- Pulse Slot Play Sparse Scan Right
section

/-! Coherent sparse scan on a supplied time word. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

open PulseSparseBridge (referenceProgram amplitudes after)

universe u
variable {d : ℕ} {I : Type u}
theorem scanRight (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^0) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^0) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth l m b 0 κ τ ≤ M) (V : Circuit M)
    (hf : faithful (w:=0) (m:=m) (k:=l) hr hb h U e V)
    (D : Circuit (M+1)) (hd : Controls V D) (hn : noCross e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true)
    (x : I → Fin d → W k l (2^p) (2^0)) (sample u δ : ℝ)
    (he : ∀ (j : Word p) (as : List (Word p)), let T := guardedBlock k l (chosen (2^0) hg dual y) b u
       let r := fun i => ∑ z, (PulseCompact.Program.groupCost (g:=2^p) (r:=2^0) hr hb h U hg j dual y hk hl sample u (groupProduct T as (x i z)))^2
       Summable r ∧ Real.sqrt (∑' i, r i) ≤ δ) :
    let op := chosen (2^0) hg dual y
    let f := sparseRight (k:=k) (l:=l) m K b κ τ hg dual y sample
    let R := groupedPulse k l op b u
    let H := referenceProgram (m:=m) (B:=b^2) (k:=l) (κ:=κ) (τ:=τ) p k e D
    CoherentBound (fun i z => ‖defect H (Nat.le_add_right _ _) (f (x i z)) (f (R (x i z)))‖)
      ((2^p : ℕ) * δ) := by
  intro op f R H
  let T := guardedBlock k l op b u
  let C := fun j => refAt (k:=l) (m:=m) (b:=b) (κ:=κ) (τ:=τ) k (p:=p) j e D
  let cost := fun j => PulseCompact.Program.groupCost (g:=2^p) (r:=2^0) (k:=k) (l:=l) hr hb h U hg j dual y hk hl sample u
  exact sweep_coherent (m:=2^p) (Nat.le_add_right _ _) f C T
    (guardedBlock_commute op b u u) x δ cost
    (ref_stepRight (p:=p) (κ:=κ) (τ:=τ) (b:=b) hm hk hl hr hb h U e V hf D hd hn
      hg dual y hy sample u) he
end FourierSchur.PulseSlot.Playback

end
end

-- Pulse Sparse Sample Input
section

/-! # Gaussian initialization and readout for an arbitrary coherent seed and reference -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

open HaarLoops (States initial)
open HaarPulse.Pulse (family)
open HaarDynamics HaarFinalParam
open HaarTail (groupedPulse)
open PulseGrid (clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prepError prep_clock)
open scoped Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type*} {L c D h d : ℕ} {a A C ε : ℝ}

open PulseGrid (initialGrid samplePrepared rotated_sq coherent_mono)

def rotatedData (dual : Bool) (dist : Haar.Design (2^p*1)) (x : States k l (2^p) 1)
    (z : Fin dist.n) : DataState p k l :=
  (rotated dual dist x z).val

theorem sample_distance (P : Circuit (gridBits 1 1 κ)) (x y : W k l (2^p) 1) :
    ‖sample P k l p false x - sample P k l p false y‖ =
      ‖initialGrid κ k l (2^p) 1 false x - initialGrid κ k l (2^p) 1 false y‖ := by
  rw [sample,sample,initialGrid,initialGrid,← map_sub,LinearIsometry.norm_map,
    ← map_sub (PulseGrid.digitalWires _ _ _ _ _),LinearIsometry.norm_map]

theorem start_error {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1)
    (y : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (he : prepError u (2^p) 1 ≤ ε) :
    CoherentBound (fun i z => vacuum (2*u) (rotatedData dual dist (x i) z) -
      sample P k l p false (atStep dual dist x y time 0 i z)) ε := by
  have hrot : CoherentBound (fun i z => rotated dual dist (x i) z) 1 := by
    simp only [CoherentBound,rotated_sq]
    exact ⟨hx.summable,by rw [hx.tsum_eq,Real.sqrt_one]⟩
  have h₀ : 0 ≤ prepError u (2^p) 1 := by
    unfold prepError
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Grid.spacing_pos _).le)
  have hc := scale (as_norm hrot) h₀
  rw [mul_one (prepError u (2^p) 1)] at hc
  have ht : CoherentBound (fun i z => vacuum (2*u) (rotatedData dual dist (x i) z) -
        sample P k l p false (atStep dual dist x y time 0 i z)) (prepError u (2^p) 1) :=
      dominate hc (fun i z => (vacuum_error hp (rotated dual dist (x i) z)).trans (le_abs_self _))
  exact ⟨ht.1,ht.2.trans he⟩

theorem end_error {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1)
    (y : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (he : prepError u (2^p) 1 ≤ ε)
    (w : I → Fin dist.n → W k l (2^p) 1) {η : ℝ}
    (hw : CoherentBound (fun i z => initialGrid (2*u) k l (2^p) 1 false (w i z) -
      samplePrepared (2*u) k l (2^p) 1 false dual dist (x i) z) η) :
    CoherentBound (fun i z => vacuum (2*u) (rotatedData dual dist (x i) z) -
      sample P k l p false (w i z)) (ε+η) := by
  have ha := start_error hp dual dist x y time hx he
  have hb : CoherentBound (fun i z => sample P k l p false (atStep dual dist x y time 0 i z) -
      sample P k l p false (w i z)) η := by
    refine dominate hw fun i z => ?_
    rw [norm_sub_rev,sample_distance]
    exact le_rfl
  exact dominate (coherent_add ha hb) fun i z => by rw [sub_add_sub_cancel]

end FourierSchur.PulseSparseSample

end
end

-- Pulse Sparse Sample Trace
section

/-! # Sparse trace bound with the actual oscillator clock and a prescribed reference error -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

open HaarLoops (States initial)
open HaarPulse.Pulse (family)
open HaarDynamics HaarFinalParam
open HaarTail (groupedPulse)
open PulseGrid (clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prepError prep_clock)
open scoped Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type*} {L c D h d : ℕ} {a A C ε : ℝ}

open PulseGrid (initialGrid samplePrepared)
universe ι

def ReferenceError (p K L c : ℕ) (f : rowWidth k m r (2*u) τ ≤ M)
    (g : rowWidth l m r (2*u) τ ≤ N) (U : Circuit M) (V : Circuit N)
    (dual : Bool) (y : ℕ → PulseChoice) (time : ℕ → ℝ) (s : ℕ → BitVec (τ+2))
    (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1) (j : ℕ) (δ : ℝ) : Prop :=
  let v := atStep dual dist x y time
  let G := grouped p k l L c dual (y j) (time j)
  CoherentBound (fun i z => comparison p K f g U V dual (y j) (s j)
    (v j i z) (G (v j i z))) δ

def overallError (t : ℕ) (ε η : ℝ) (δ : ℕ → ℝ) :=
  Real.sqrt (t+1) * (ε + ∑ j ∈ range t, (4*ε + δ j)) + (ε + η)

theorem trace (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L c D)) (hr : 1 = Moments.groupSize K (bits L c D))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hlg : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (he : Real.exp (A+4*(a+1)) ≤ L) (hu : u = clockDepth a A L c)
    (hT : T = L^(degree c)) (hh : t ≤ cap L c)
    (dual : Bool) (y : ℕ → PulseChoice) (time : ℕ → ℝ)
    (ht : ∀ i < t, |time i| ≤ duration L c)
    (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) (s : ℕ → BitVec (τ+2)) :
    ∃ J, ∃ e : width (Words p k l) ≤ J, ∃ Q : Circuit J,
      Q.length ≤ K*allPrice p K t T u τ U.length V.length ∧
      ∀ {I : Type ι} (dist : Haar.Design (2^p*1)) (x w : I → States k l (2^p) 1)
        (δ : ℕ → ℝ) (η : ℝ),
        (letI : NeZero (2^p*1) := chosen_nonzero hg hr
         dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) →
        HasSum (fun i => ‖x i‖^2) 1 → HasSum (fun i => ‖w i‖^2) 1 →
        (∀ j < t, ReferenceError p K L c f g U V dual y time s dist x j (δ j)) →
        CoherentBound (fun i z => initialGrid (2*u) k l (2^p) 1 false
          (atStep dual dist x y time t i z) -
          samplePrepared (2*u) k l (2^p) 1 false dual dist (w i) z) η →
        CoherentBound (fun i z => defect Q e (raw (rotatedData dual dist (x i) z))
          (raw (rotatedData dual dist (w i) z))) (overallError t (Real.exp (-(A*L))) η δ) := by
  subst u
  have hc := (clock_bounds hL ha hA).1
  obtain ⟨P,hp⟩ := gaussian hc
  have ht' : 0 < T := by rw [hT]; exact pow_pos (by omega) _
  obtain ⟨J,e,Q,hq,hv⟩ := assemble.{ι} hs hK hk hl ht' f g U V hp dual y s (by omega)
  refine ⟨J,e,Q,hq,?_⟩
  intro I dist x w δ η hd hx hw hδ hη
  let ε := Real.exp (-(A*L))
  let v := atStep dual dist x y time
  let z := fun j i b => grouped p k l L c dual (y j) (time j) (v j i b)
  have hs' := prep_clock hL ha hA hD hg hr
  have hk' : k ≤ 2^p*1*1 := by omega
  have hl' : l ≤ 2^p*1*1 := by omega
  have dr (j : ℕ) (hj : j ≤ t) (q : PulseChoice) :=
    prefix_drift (h:=j) hg hr dual dist x y time hL ha hD (hj.trans hh) hk' hl' hx
      (fun i hi => ht i (hi.trans_le hj)) q hA
  have hc' := hv (fun i b => rotatedData dual dist (x i) b)
    (fun i b => rotatedData dual dist (w i) b) v z ε (ε+η)
    (fun _ => ε) δ (fun _ => 2*ε) (fun _ => ε)
    (start_error hp dual dist x y time hx hs')
    (end_error hp dual dist w y time hw hs' (v t) hη)
    (fun j hj => dr j hj.le (y j)) hδ
    (fun j hj => prefix_guard (h:=j) (2*clockDepth a A L c) hg hr dual dist x y time hL ha hD
      (hj.le.trans hh) hk' hl' hx (fun i hi => ht i (hi.trans hj)) hlg hC hd he)
    (fun j hj => dr (j+1) hj (y j))
  have e' (j : ℕ) : ε + δ j + 2*ε + ε = 4*ε + δ j := by ring
  simp only [e'] at hc'
  exact hc'

end FourierSchur.PulseSparseSample

end
end

-- Pulse Sparse Sample Power
section

/-! # Absorbing the sparse projection surcharge in the shared precision -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

open HaarLoops (States initial)
open HaarPulse.Pulse (family)
open HaarDynamics HaarFinalParam
open HaarTail (groupedPulse)
open PulseGrid (clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prepError prep_clock)
open scoped Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type*} {L c D h d : ℕ} {a A C ε : ℝ}

open PulseGrid (initialGrid samplePrepared)
universe ι

open PulseGrid (quality quality_pos)

theorem power_room (ha : (power c:ℝ) ≤ a) (hA : 0 < A)
    (he : Real.exp (quality A a c + 4*(a+1)) ≤ L) : (2*c)^2 ≤ L := by
  have hc : (2:ℝ)*c ≤ a := by
    unfold power at ha
    push_cast at ha
    linarith
  have hp : (2:ℝ)*c ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
  have hd := pow_le_pow_left₀ (by positivity) hp 2
  rw [sq (Real.exp a),← Real.exp_add] at hd
  have hq := quality_pos hA ha
  have he' : ((2:ℝ)*c)^2 ≤ L :=
    hd.trans ((Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) c] :
      a+a ≤ quality A a c + 4*(a+1))).trans he)
  exact_mod_cast he'

theorem sqrt_budget (hL : 240 ≤ L) (h : t ≤ cap L c) (hs : (2*c)^2 ≤ L) :
    7*Real.sqrt (t+1) ≤ Real.exp L := by
  have ht : (t:ℝ) ≤ Real.exp L := by
    refine (Nat.cast_le.mpr h).trans ?_
    rw [cap,Nat.cast_pow]
    exact PaddedTime.power_exp (by omega) hs
  have he : 240 ≤ Real.exp L := by
    linarith [Real.add_one_le_exp L,show (240:ℝ) ≤ L by exact_mod_cast hL]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith

theorem absorb_prices {G H E : ℝ} (hG : 1 ≤ G) (hH : 1 ≤ H) (he : 0 ≤ E)
    (h : (t:ℝ) ≤ H) (hs : 7*Real.sqrt (t+1) ≤ Real.exp L)
    {δ : ℕ → ℝ} (hd : ∀ j < t, δ j ≤ G * E) :
    Real.sqrt (t+1)*(E + ∑ j ∈ range t, (4*E + δ j)) + E ≤
      Real.exp L * (H*(G*E)) := by
  have hge := le_mul_of_one_le_left he hG
  have hge' := he.trans hge
  have hhe := le_mul_of_one_le_left hge' hH
  have hsum : ∑ j ∈ range t, (4*E + δ j) ≤ 5*(H*(G*E)) := by
    refine (sum_le_sum (f:=fun j => 4*E + δ j) (g:=fun _ => 5*(G*E))
      (s:=range t) (fun j hj => by linarith [hd j (mem_range.mp hj)])).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right h hge']
  have hroot : 1 ≤ Real.sqrt (t+1) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simp)
  have haux := le_mul_of_one_le_left (hge'.trans hhe) hroot
  have hsum' : E + ∑ j ∈ range t, (4*E + δ j) ≤ 6*(H*(G*E)) := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (hge'.trans hhe))
  linarith [mul_le_mul_of_nonneg_left hsum' (Real.sqrt_nonneg (↑t+1))]

theorem budget (hg : 2^p = Moments.groupCount K (bits L c D))
    (hr : 1 = Moments.groupSize K (bits L c D))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hA : 0 < A) (he : Real.exp (quality A a c + 4*(a+1)) ≤ L)
    (hh : t ≤ cap L c) {δ : ℕ → ℝ}
    (hd : ∀ j < t, δ j ≤ (2:ℝ)^p * Real.exp (-(quality A a c*L))) :
    overallError t (Real.exp (-(quality A a c*L))) (Real.exp (-A*L)) δ ≤
      2*Real.exp (-A*L) := by
  have hg' : (2:ℝ)^p ≤ Real.exp ((a+1)*L) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,mul_one] using
      (chosen_regime hL ha hD hg hr).2.1
  have ha' : 0 ≤ a := (Nat.cast_nonneg (power c)).trans ha
  have hp : (t:ℝ) ≤ Real.exp ((c:ℝ)*L) := by
    rw [Real.exp_nat_mul]
    refine (Nat.cast_le.mpr hh).trans ?_
    rw [cap,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp L]) c
  have hs := sqrt_budget hL hh (power_room ha hA he)
  have h₁ := absorb_prices (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ (a+1)*L))
    (Real.one_le_exp_iff.mpr (by positivity)) (Real.exp_pos (-(quality A a c*L))).le hp hs
    (fun j hj => (hd j hj).trans (mul_le_mul_of_nonneg_right hg' (Real.exp_pos _).le))
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add] at h₁
  rw [show (L:ℝ) + (c*L + ((a+1)*L + -(quality A a c*L))) = -A*L by unfold quality; ring] at h₁
  unfold overallError
  linarith

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Estimate
section

/-! The sparse schedule's local error hypothesis follows from the actual
digital group bound, with no vacuum or reference-system restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

open PulseSparseSample (comparison ReferenceError atStep)
open HaarFinalParam HaarQuadrature
universe ι
variable {L c D h J u : ℕ} {A C : ℝ}

theorem sparse_reference (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L c D)) (hr : 1 = Moments.groupSize K (bits L c D))
    (hrb : 2*1 ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K 1 b κ τ ≤ J) (W₀ : Circuit J) (ha : achieved.{ι} hg hr hrb hb hw W₀ A C)
    (f : rowWidth k m b 0 κ τ ≤ M) (g : rowWidth l m b 0 κ τ ≤ N)
    (U : Circuit M) (V : Circuit N)
    (hf : faithful (k:=k) (m:=m) (w:=0) hrb hb hw W₀ f U) (hf' : noCross f U)
    (hg' : faithful (k:=l) (m:=m) (w:=0) hrb hb hw W₀ g V) (hg'' : noCross g V)
    {I : Type ι} (dual : Bool) (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1)
    (y : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hd : letI : NeZero (2^p*1) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ HaarFinalParam.cap L c) (hk' : k ≤ 2^p*1*1) (hl' : l ≤ 2^p*1*1)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |time i| ≤ duration L c)
    (hs : |time h| ≤ 1) :
    let v := atStep dual dist x y time h
    let op := chosen 1 (chosen_count hg) dual (y h)
    let T := groupedPulse k l op b (time h)
    CoherentBound (fun i z => comparison (m:=m) (B:=b^2) (κ:=κ) (τ:=τ) (k:=k) (l:=l)
      p K f g U V dual (y h) (clockWord τ (time h)) (v i z) (T (v i z)))
      ((2:ℝ)^p * Real.exp (-(A*L))) := by
  intro v op T
  have hhcost := fun (j : Word p) (as : List (Word p)) => ha (k:=k) (l:=l) (h:=h) dual dist x y time hd hh hk' hl' hx ht
    (y h) j (time h) as hk hl hs
  rw [← neg_mul,show (2:ℝ)^p = ((2^p:ℕ):ℝ) by simp]
  cases hy : (y h).1
  · obtain ⟨B,_,hb'⟩ := PulseSparsePlace.control U
    simp only [compareLeft (k:=k) (l:=l) (p:=p) (b:=b) (κ:=κ) (m:=m) (τ:=τ) K f g U V B hb' (chosen_count hg) dual (y h) hy]
    exact scanLeft (k:=k) (l:=l) (p:=p) (τ:=τ) (b:=b) (m:=m) (κ:=κ) hm hk hl hrb hb hw W₀ f U hf B hb' hf'
      (chosen_count hg) dual (y h) hy v (time h) _ hhcost
  · obtain ⟨B,_,hb'⟩ := PulseSparsePlace.control V
    simp only [compareRight (k:=k) (l:=l) (p:=p) (b:=b) (κ:=κ) (m:=m) (τ:=τ) K f g U V B hb' (chosen_count hg) dual (y h) hy]
    exact scanRight (k:=k) (l:=l) (p:=p) (τ:=τ) (b:=b) (m:=m) (κ:=κ) hm hk hl hrb hb hw W₀ g V hg' B hb' hg''
      (chosen_count hg) dual (y h) hy v (time h) _ hhcost
end FourierSchur.PulseSlot

end
end
