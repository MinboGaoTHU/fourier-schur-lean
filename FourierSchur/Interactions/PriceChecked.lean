import FourierSchur.TensorPowers.ControlledTransform
import FourierSchur.Interactions.LayoutReady
import FourierSchur.CircuitPrimitives.DyadicFlag
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.Hecke.InitialState
import FourierSchur.RowOperations.RowsRealize
import FourierSchur.RowOperations.RowRecursionSplitLength
import FourierSchur.SchurTransform.RefinementCircuit
import FourierSchur.Hecke.SuccessiveMeasurements
import FourierSchur.HarmonicAnalysis.PieriSpectrum
import FourierSchur.RowOperations.RowCutBound
import FourierSchur.CircuitPrimitives.CapacityInput
import FourierSchur.Interactions.CommutatorIdentity
import FourierSchur.Discretization.GridGroverInput
import FourierSchur.CircuitPrimitives.TwistFlatChart
import FourierSchur.Fourier.CosetCircuits
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.Synthesis.UniformSynthesis
import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.Arithmetic.ConditionalProbabilities

-- Interaction Layer Price Checked
section

/-! Charged counterparts of Layer.Valid and its physical realization. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.InteractionLayerPrice.Pulses
open QuerySegmentsLayer
open PrefixCoordinates QuerySegmentsFlow QuerySegmentsRotation QuerySegmentsRows
open QuerySegmentsBank QuerySegments QueryPulse QueryPhysical QueryFlow ElementaryFixed Model

attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {J X : Type} {n k d w L p r a M D G R b f m : ℕ} {δ A C : ℝ}
  {lib : Library}

variable [Fintype J] [Nonempty J]
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

def Checked (X : Type) (L p r : ℕ) (A C : ℝ) (y : Layer J k d w (bits L p r A C)) : Prop :=
  (∀ j, (y.z j).map Prod.fst =
    pattern L p y.s.q (y.s.g * meshSize L p 9 r (A+1) (5*C+1)) ∧
    (y.z j).length ≤ L^exponent p r A C ∧ ∀ u ∈ y.z j, |val u.2| ≤ 1) ∧
  ∀ {lib : Library} {a M D G R b f : ℕ} {δ : ℝ}, Bank lib a M d D G R δ →
    accuracy a M d D δ ≤ tolerance L p r A C → Wired P X a M D b f y →
    ∀ v : X → J → Full k d, (∀ x, ‖pack P (v x)‖ ≤ 1) → Admits y v →
      Paid lib (fun x => pack P (v x)) (fun x => pack P (step y v x))
        (tally L p r A C M b G 0 f)
            (L^exponent p r A C * (capBill M*G)) (peak M D G) (Real.exp (-A*L))

theorem stream {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {q g : ℕ} {Y : Fin q → Duhamel.End E} (F : Duhamel.Flow Y)
    (e : E →ₗᵢ[ℂ] Full k d) (hL : 4 ≤ L) (T : J → O k d)
    (hc : ∀ j, Compiled e F L p 9 r g (A+1) (5*C+1) (T j)) :
    ∃ z : J → RegisterWord q (bits L p r A C),
      (∀ j, (z j).map Prod.fst = pattern L p q (g * meshSize L p 9 r (A+1) (5*C+1)) ∧
      (z j).length ≤ L^exponent p r A C ∧ ∀ u ∈ z j, |val u.2| ≤ 1) ∧
      ∀ {lib : Library} {a M D G R b f : ℕ} {δ : ℝ}, Bank lib a M d D G R δ →
        accuracy a M d D δ ≤ tolerance L p r A C → Fits F e P X a M d D b f z →
        ∀ v : X → J → Full k d, (∀ x, ‖pack P (v x)‖ ≤ 1) →
          (∀ x j, ∃ u : E, e u = v x j) →
          Paid lib (fun x => pack P (v x)) (fun x => pack P (fun j => T j (v x j)))
            (tally L p r A C M b G 0 f)
            (L^exponent p r A C * (capBill M*G)) (peak M D G) (Real.exp (-A*L)) := by
  obtain ⟨z,hz,hc'⟩ := InteractionLayerPrice.compile_layer (X := X) F e P T hL hc
  refine ⟨z,hz,?_⟩
  intro lib a M D G R b f δ hB he hw v hv h
  choose u hu using h
  have heq : v = (fun x j => e (u x j)) := (funext fun x => funext (hu x)).symm
  rw [heq] at hv ⊢
  exact hc' hB he hw u hv

theorem sector_stream {T₀ : Submodule ℂ (WordCasimir.V (2*k) d)}
    {q g : ℕ} {Y : Fin q → Duhamel.End (Sector T₀)} (F : Duhamel.Flow Y)
    (e : Sector T₀ →ₗᵢ[ℂ] Full k d) (hL : 4 ≤ L) (T : J → O k d)
    (hc : ∀ j, Compiled (E := Sector T₀) (U := Full k d) (G := Y) e F L p 9 r g (A+1) (5*C+1) (T j)) :
    ∃ z : J → RegisterWord q (bits L p r A C),
      (∀ j, (z j).map Prod.fst = pattern L p q (g * meshSize L p 9 r (A+1) (5*C+1)) ∧
      (z j).length ≤ L^exponent p r A C ∧ ∀ u ∈ z j, |val u.2| ≤ 1) ∧
      ∀ {lib : Library} {a M D G R b f : ℕ} {δ : ℝ}, Bank lib a M d D G R δ →
        accuracy a M d D δ ≤ tolerance L p r A C → Fits (E := Sector T₀) (U := Full k d) (Y := Y) F e P X a M d D b f z →
        ∀ v : X → J → Full k d, (∀ x, ‖pack P (v x)‖ ≤ 1) →
          (∀ x j, ∃ u : Sector T₀, e u = v x j) →
          Paid lib (fun x => pack P (v x)) (fun x => pack P (fun j => T j (v x j)))
            (tally L p r A C M b G 0 f)
            (L^exponent p r A C * (capBill M*G)) (peak M D G) (Real.exp (-A*L)) := by
  exact stream (E := Sector T₀) (Y := Y) P F e hL T hc

theorem realize (hL : 4 ≤ L) (s : Stage k d) (T : J → O k d)
    (hh : ∀ j, Works w L p r (A+1) C s (T j)) :
    ∃ y : Layer J k d w (bits L p r A C), y.s = s ∧ y.T = T ∧ Checked P X L p r A C y := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  obtain ⟨hi,ha,_⟩ := (hh j₀).2
  have hc (j : J) : Compiled (E := Sector (s.T w)) (U := Full k d)
      (embed (source k) (s.T w)) (pulses s.H hi ha) L p 9 r s.g (A+1) (5*C+1) (T j) := by
    obtain ⟨_,_,hc⟩ := (hh j).2
    exact hc
  obtain ⟨z,hz,hc'⟩ := sector_stream (X := X) (T₀ := s.T w) (Y := QueryFlow.Y s.H hi)
    (L := L) (p := p) (r := r) (A := A) (C := C) (g := s.g)
    P (pulses s.H hi ha) (embed (source k) (s.T w)) hL T hc
  exact ⟨⟨s,T,fun j => (hh j).1,hi,ha,z⟩,rfl,rfl,hz,hc'⟩

omit [Nonempty J] in
theorem Checked.valid {y : Layer J k d w (bits L p r A C)}
    (h : Checked P X L p r A C y) : Valid P X L p r A C y := by
  refine ⟨h.1,?_⟩
  intro lib a M D G R b f δ hB he hw v hv ha
  have t := (h.2 hB he hw v hv ha).close hB.prices
  exact t.mono (by unfold tally price QueryPhysical.fee; exact le_of_eq (by ring)) le_rfl

end FourierSchur.InteractionLayerPrice.Pulses

end
end

-- Interaction Layer Wire Read
section

/-! Identification of a routed full-alphabet coupling with the physical
word interaction, with the correct signed time for each pair of arms. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerWire
open Finset QueryPrecision MixedConnection
open Collective (swapSum contractSum dual)
open QueryCapacityPack (Sector)
variable {S : Type} [Fintype S] [DecidableEq S] {n d : ℕ} (e : Fin n ≃ S)
    {o : S → Bool} {A B : Finset S} {a b : Bool}

def readIso (e : Fin n ≃ S) (d : ℕ) :
    Sector S d →ₗᵢ[ℂ] EuclideanSpace ℂ (Tableaux.Word n d) where
  toFun v := WithLp.toLp 2 (fun z => v (z ∘ e.symm))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    let eq : Tableaux.Word n d ≃ (S → Fin d) :=
      ⟨fun z => z ∘ e.symm,fun w => w ∘ e,fun z => by funext i; simp,fun w => by funext i; simp⟩
    exact Fintype.sum_equiv eq _ _ (fun _ => rfl)

theorem read_apply (v : Sector S d) (w : Tableaux.Word n d) :
    readIso e d v w = v (w ∘ e.symm) := rfl

theorem read_letter (s : S) (i j : Fin d) (v : Sector S d) :
    readIso e d (letter s i j v) = letter (e.symm s) i j (readIso e d v) := by
  apply PiLp.ext
  intro w
  rw [read_apply,letter_apply,letter_apply,read_apply,Function.update_comp_equiv,
    Equiv.symm_apply_apply,Function.comp_apply]

theorem read_pos (ha : ∀ i ∈ A, o i = false) (i j : Fin d) (v : Sector S d) :
    readIso e d (block o A i j v) = direct (A.map e.symm.toEmbedding) i j (readIso e d v) := by
  unfold direct block
  rw [_root_.sum_apply,map_sum,_root_.sum_apply,Finset.sum_map]
  refine Finset.sum_congr rfl fun s hs => ?_
  simpa only [oriented,ha s hs,Bool.false_eq_true,if_false] using! read_letter e s i j v

theorem read_neg (ha : ∀ i ∈ A, o i = true) (i j : Fin d) (v : Sector S d) :
    readIso e d (block o A i j v) = -direct (A.map e.symm.toEmbedding) j i (readIso e d v) := by
  unfold direct block
  rw [_root_.sum_apply,map_sum,_root_.sum_apply,Finset.sum_map,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [oriented,ha s hs,if_true,dual,_root_.neg_apply,map_neg,read_letter]
  rfl

theorem read_coupling (ha : ∀ i ∈ A, o i = a) (hb : ∀ i ∈ B, o i = b)
    (v : Sector S d) :
    readIso e d (coupling o A B univ v) =
      (if a ^^ b then (-1:ℂ) else 1) •
        interaction d (A.map e.symm.toEmbedding) (B.map e.symm.toEmbedding)
          (a ^^ b) (readIso e d v) := by
  cases a <;> cases b
  · rw [coupling,SiteConnection.omega,Finset.sum_comm]
    simp only [interaction,Bool.false_xor,Bool.false_eq_true,if_false,one_smul,
      swapSum,_root_.sum_apply,mul_apply_eq_comp,map_sum,read_pos e ha,read_pos e hb]
  · rw [coupling,SiteConnection.omega,Finset.sum_comm]
    simp only [interaction,Bool.false_xor,if_true,neg_smul,one_smul,
      contractSum,_root_.sum_apply,mul_apply_eq_comp,map_sum,read_pos e ha,read_neg e hb,
      map_neg,Finset.sum_neg_distrib]
  · rw [coupling,SiteConnection.omega]
    simp only [interaction,Bool.xor_false,if_true,neg_smul,one_smul,
      contractSum,_root_.sum_apply,mul_apply_eq_comp,map_sum,read_neg e ha,read_pos e hb,
      Finset.sum_neg_distrib]
  · rw [coupling,SiteConnection.omega]
    simp only [interaction,Bool.xor_self,Bool.false_eq_true,if_false,one_smul,
      swapSum,_root_.sum_apply,mul_apply_eq_comp,map_sum,read_neg e ha,read_neg e hb,
      map_neg,neg_neg]

theorem read_evolution (ha : ∀ i ∈ A, o i = a) (hb : ∀ i ∈ B, o i = b)
    (D t : ℝ) (v : Sector S d) :
    readIso e d (evolution (coupling o A B univ) D t v) =
      evolution (interaction d (A.map e.symm.toEmbedding) (B.map e.symm.toEmbedding) (a ^^ b))
        D (if a ^^ b then -t else t) (readIso e d v) := by
  rw [evolution,evolution,ModeDecomposition.rotation,ModeDecomposition.rotation]
  symm
  refine transport (readIso e d) _ _ ?_ v
  intro u
  rw [_root_.smul_apply,_root_.smul_apply,map_smul,read_coupling e ha hb]
  cases h : a ^^ b <;> simp [neg_div,neg_smul]

end FourierSchur.InteractionLayerWire

end
end

-- Interaction Layer Wire Charge
section

/-! The simultaneous middle conjugation. Disjoint rectangles decouple
even for rows whose projections onto the sites are identical. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerWire
open Finset TwistSites MixedConnection QuerySegmentsTemplate
open QuerySegmentsWire (weighted rotated)
open PrefixCoordinates (Sites)
open QueryCutLevelRows (Cuts Strip)
open QueryCutLevel (Level)
variable {k d n : ℕ} (xs : List (Strip k d))

def number (i : Fin xs.length) := numberOp Prod.fst (rhs xs i) (child xs i)
def plain (i : Fin xs.length) := coupling Prod.fst (lhs xs i) (rhs xs i) (interval xs i)
def field := ∑ i, number xs i
def hamiltonian := ∑ i, plain xs i

variable {xs}

theorem diagonal_commute (i j : Fin xs.length) : Commute (number xs i) (number xs j) := by
  change number xs i * number xs j = number xs j * number xs i
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  simp only [mul_apply_eq_comp,number,numberOp,count_apply]
  ring

theorem away (hx : Cuts xs) (hl : Level n xs) {i j : Fin xs.length} (hij : i ≠ j) :
    Commute (number xs i) (plain xs j) := by
  unfold number numberOp SiteConnection.count plain coupling
  refine Commute.sum_left _ _ _ fun a ha => ?_
  have hi : a ∈ interval xs i := (hl.masks _ (List.get_mem xs i)).1 ha
  rcases hx.1.pulse.2 hij with hs|hs
  · have hs' : Disjoint (rhs xs i) (lhs xs j ∪ rhs xs j) :=
      hs.mono_left subset_union_right
    rw [disjoint_union_right] at hs'
    exact (omega_other (block_commute Prod.fst hs'.1.symm)
      (block_commute Prod.fst hs'.2.symm) _ a a).symm
  · unfold SiteConnection.omega
    refine Commute.sum_right _ _ _ fun u hu => Commute.sum_right _ _ _ fun v hv => ?_
    exact (letters Prod.fst hs _ _ hi hi hu hv).mul_right
      (letters Prod.fst hs _ _ hi hi hv hu)

theorem joint (hx : Cuts xs) (θ : ℝ) :
    turn (field xs) θ (hamiltonian xs) =
      ∑ i, weighted Prod.fst (lhs xs i) (rhs xs i) (interval xs i) (child xs i) θ := by
  obtain ⟨n,_,hl⟩ := hx.2.1
  have he (i : Fin xs.length) :
      turn (field xs) θ (plain xs i) = turn (number xs i) θ (plain xs i) := by
    let u := (univ : Finset (Fin xs.length)).erase i
    have hc : Commute (number xs i) (∑ j ∈ u, number xs j) :=
      Commute.sum_right _ _ _ fun j _ => diagonal_commute i j
    have hp : Commute (∑ j ∈ u, number xs j) (plain xs i) :=
      Commute.sum_left _ _ _ fun j hj => away hx hl (mem_erase.mp hj).1
    rw [field,← add_sum_erase _ _ (mem_univ i),turn_sum hc,turn_fixed hp]
  rw [hamiltonian,turn,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => (he i).trans ?_
  exact rotated Prod.fst (hx.1.pulse.1 i) _ _ _

def charge (xs : List (Strip k d)) (x : Sites k → Fin d) : ℤ :=
  ∑ i, total Prod.fst (rhs xs i) (child xs i) x

theorem field_apply (v : Space (Sites k) (Fin d)) (x : Sites k → Fin d) :
    field xs v x = (charge xs x : ℂ) * v x := by
  simp only [field,number,numberOp,charge,_root_.sum_apply,WithLp.ofLp_sum,
    Finset.sum_apply,count_apply,Int.cast_sum,Finset.sum_mul]

def polarity (s : Sites k) : ℤ := if s.1 then -1 else 1

theorem charge_spec (hx : Cuts xs) (hl : Level n xs) (x : Sites k → Fin d) :
    charge xs x = ∑ s, if flag xs n s (x s) then polarity s else 0 := by
  obtain ⟨_,_,_,hm,hb⟩ := hx.2.2
  have hs := QueryKey.of_batch hm hb
  let active (i : Fin xs.length) (s : Sites k) := s ∈ rhs xs i ∧ x s ∈ child xs i
  have eq (i : Fin xs.length) : total Prod.fst (rhs xs i) (child xs i) x =
      ∑ s, if active i s then polarity s else 0 := by
    rw [total,Finset.sum_comm]
    calc
      _ = ∑ s ∈ rhs xs i, if active i s then polarity s else 0 := by
        refine Finset.sum_congr rfl fun s h => ?_
        simp [weight,active,h,polarity]
      _ = _ := Finset.sum_subset (subset_univ _) fun s _ h => if_neg (fun e => h e.1)
  simp only [charge,eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hf : flag xs n s (x s) = true ↔ ∃ i, active i s := by
    rw [flag_spec hl hs]
    constructor
    · rintro ⟨z,hz,h⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
      exact ⟨i,h⟩
    · rintro ⟨i,h⟩
      exact ⟨_,List.get_mem xs i,h⟩
  by_cases h : flag xs n s (x s) = true
  · obtain ⟨i,hi⟩ := hf.mp h
    rw [if_pos h,Finset.sum_eq_single_of_mem i (mem_univ _),if_pos hi]
    intro j _ hji
    apply if_neg
    intro hj
    rcases hx.1.pulse.2 hji with hd|hd
    · exact disjoint_left.mp hd (mem_union_right _ hj.1) (mem_union_right _ hi.1)
    · exact disjoint_left.mp hd ((hl.masks _ (List.get_mem xs j)).1 hj.2)
        ((hl.masks _ (List.get_mem xs i)).1 hi.2)
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun i _ => if_neg (fun hi => h (hf.mpr ⟨i,hi⟩))

end FourierSchur.InteractionLayerWire

end
end

-- Interaction Layer Wire Circuit
section

/-! The clean phase circuit. All letter tests are on the actual input
word and are uncomputed before moving to the next site. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerWire
open Model NandCompiler RoutingCircuit BitCircuit
open PrefixCoordinates (Sites)
open QueryCapacityPack (label)
open Transport (cis)
variable {k d n s t : ℕ} {X A J : Type}

theorem phase_bit [Encoding A] (a₀ : X → A) (b : X → Bool) (h : From a₀ b s)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1) :
    Reach (fun i => ket (code (a₀ i)))
      (fun i => (if b i then ξ else 1) • ket (code (a₀ i))) (384*s+3) := by
  let m := width A
  let a : X → Bits m := fun i => code (a₀ i)
  obtain ⟨f,⟨v,hv,g,hg⟩,hf⟩ := h
  obtain ⟨t,ht,p,hp'⟩ := FanInTwo.lower g
  have ht' : t ≤ 16*s := ht.trans (Nat.mul_le_mul_left _ hv)
  have hp (x : X) : p.eval (a x) 0 = b x := by
    unfold a
    rw [hp',hg,hf]
    rfl
  let u := 16*s+1
  have hu : 16*s+1 ≤ u := le_rfl
  change Reach (fun i => ket (a i)) (fun i => (if b i then ξ else 1) • ket (a i)) _
  let z : Wires 1 (m+u) := fun _ => right m u ⟨0,by omega⟩
  let w : Wires t (m+u) := fun i => right m u ⟨i.val+1,by omega⟩
  have hz : Function.Injective z := fun i j _ => Subsingleton.elim _ _
  have hw : Function.Injective w := by
    intro i j h
    have e : i.val + 1 = j.val + 1 := congrArg Fin.val (right_inj m u h)
    exact Fin.ext (by omega)
  have hzw : Apart z w := by
    intro i j h
    have e : 0 = j.val + 1 := congrArg Fin.val (right_inj m u h)
    omega
  obtain ⟨c,hc,ec⟩ := Bennett.compile_at p (left m u) z w hz hw
    (fun i _ => separate _ _ i _) (fun i _ => separate _ _ i _) hzw
  let g := DyadicFlag.signGate (z 0) true ξ hξ
  refine Reach.of_circuit (c ++ [g] ++ dagger c) (by unfold u; omega) ?_ ?_
  · rw [List.length_append,List.length_append,dagger_cost,List.length_singleton]
    have h1 : width Bool = 1 := rfl
    omega
  intro x
  let v := join (a x) (zeros u)
  have hv : ZeroOn w v := fun i => join_right _ _ _
  have ha : v ∘ left m u = a x := funext fun i => join_left _ _ i
  have hf : v (z 0) = false := join_right _ _ _
  obtain ⟨y,hy,ey,_⟩ := ec v hv
  have hb := ey 0
  rw [hf,ha,hp,Bool.false_xor] at hb
  have hg : run [g] (ket y) = (if b x then ξ else 1) • ket y := by
    change g.act (ket y) = _
    unfold g
    rw [DyadicFlag.sign_on,hb]
  rw [map_smul,clean_ket, run_append, run_append, hy, hg, map_smul,
    ← hy, run_dagger, LinearIsometryEquiv.symm_apply_apply]

theorem amplitude {v w : X → Space n} (h : Reach v w s) (a : X → ℂ) :
    Reach (fun x => a x • v x) (fun x => a x • w x) s := by
  obtain ⟨r,hr,c,hc,he⟩ := h.extract
  exact Reach.of_circuit c hr hc (by simp only [map_smul,he,implies_true])

theorem product {v : X → Space n} {I : Type} (a : I → X → ℂ)
    (h : ∀ i, Reach v (fun x => a i x • v x) s) (u : Finset I) :
    Reach v (fun x => (∏ i ∈ u, a i x) • v x) (u.card * s) := by
  induction u using Finset.induction_on with
  | empty => simpa using Reach.refl v
  | @insert i u hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.add_mul,one_mul]
    simpa only [Finset.prod_insert hi,smul_smul, mul_comm] using!
      ih.trans (amplitude (h i) (fun x => ∏ j ∈ u, a j x))

def site (xs : QueryKey.Layer (Sites k) d) (n : ℕ) (θ : ℝ) (s : Sites k)
    (x : Sites k → Fin d) : ℂ :=
  if flag xs n s (x s) then cis (if s.1 then -θ else θ) else 1

def phaseFee (k d : ℕ) := 2*k*(384*phaseRate d+3)

theorem phase_basis (e : Fin (2*k) ≃ Sites k) (τ : J → Bits t)
    (xs : QueryKey.Layer (Sites k) d) (hn : n ≤ Nat.clog 2 d) (θ : ℝ) :
    Reach (fun i : J × (Sites k → Fin d) => ket (label e τ i))
      (fun i => (∏ s, site xs n θ s i.2) • ket (label e τ i)) (phaseFee k d) := by
  let w := fun i : J × (Sites k → Fin d) => i.2 ∘ e
  have hcard : (Finset.univ : Finset (Sites k)).card = 2*k := by
    rw [Finset.card_univ,← Fintype.card_congr e,Fintype.card_fin]
  unfold phaseFee
  conv => arg 3; rw [← hcard]
  let v := fun i : J × (Sites k → Fin d) => ket (label e τ i)
  refine product (s:=384*phaseRate d+3) (I:=Sites k) (v:=v)
    (fun s i => site xs n θ s i.2) ?_ Finset.univ
  intro s
  have hcost : From w (fun i => flag xs n s (i.2 s)) (phaseRate d) := by
    simpa only [w,Function.comp_apply,Equiv.apply_symm_apply,Nat.zero_add] using!
      ((From.self w).get (e.symm s)).map (flag_cost xs hn s)
  have hξ : ‖cis (if s.1 then -θ else θ)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hk := @RectShift.front_ket
  unfold RectShift.front at hk
  simpa only [map_smul,hk,v,site,label,w] using!
    (phase_bit w _ hcost _ hξ).left (fun i => τ i.1)

end FourierSchur.InteractionLayerWire

end
end

-- Interaction Layer Wire Exp
section

/-! Evaluating a diagonal exponential and conjugating a pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
noncomputable section
namespace FourierSchur.InteractionLayerWire
open NormedSpace (exp exp_series_hasSum_exp')
open TwistSites ModeDecomposition

theorem coordinate {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (B : E →L[ℂ] E) (π : E →L[ℂ] ℂ) (z : ℂ)
    (h : ∀ u, π (B u) = z * π u) (v : E) :
    π (exp B v) = Complex.exp z * π v := by
  let f := π.comp (ContinuousLinearMap.apply ℂ E v)
  have hl := (exp_series_hasSum_exp' (𝕂:=ℂ) B).map f f.continuous
  have hr := (exp_series_hasSum_exp' (𝕂:=ℂ) z).mul_right (π v)
  have hp (n : ℕ) : π ((B^n) v) = z^n * π v := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_mul]; rfl
    | succ n ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,h,ih,mul_assoc]
  have he (n : ℕ) : f (((n.factorial:ℂ)⁻¹) • B^n) = (((n.factorial:ℂ)⁻¹) • z^n) * π v := by
    rw [map_smul]
    change (n.factorial:ℂ)⁻¹ • π ((B^n) v) = _
    rw [hp,smul_mul_assoc]
  rw [Complex.exp_eq_exp_ℂ]
  change f (exp B) = _
  exact hl.unique (by simpa only [Function.comp_def,he] using hr)

theorem conjugated {R : Type} [CStarAlgebra R] (N H : R) (θ a : ℝ) :
    rotation (turn N θ H) a =
      rotation N θ * rotation H a * rotation N (-θ) := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ ℂ R
  let u : Rˣ := ⟨rotation N θ,rotation N (-θ),by
    simpa only [neg_neg] using rot_cancel N (-θ),rot_cancel N θ⟩
  rw [ModeDecomposition.rotation,turn,← smul_mul_assoc,← mul_smul_comm]
  exact NormedSpace.exp_units_conj u _

end FourierSchur.InteractionLayerWire

end
end

-- Tensor Final
section

/-! # Lemma 3.3. Four unrestricted Fourier calls for variable tensor powers -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace FourierSchur.TensorFinal
open Model BitCircuit GateBounds
open TensorCall (Input exactInput exactOutput)
open ShearEndEncoder (threshold)
open scoped Classical ShearGatesPhysical

theorem charge {l a : ℕ} (ha : 2 ≤ a) (hl : l ≤ a^2)
    (s p κ : ℕ) (K τ g δ : ℝ) :
    4*g + TensorCall.overhead s l a δ +
      (2*(TensorBill.pass l a δ:ℝ)+ShearEndBudget.bound K τ a p κ) ≤
    4*g + TensorBudget.total s l a p κ K τ δ := by
  have h := (Nat.cast_le (α:=ℝ)).mpr (TensorBill.fee_bound ha hl δ)
  unfold TensorBill.fee at h
  push_cast at h
  unfold TensorBudget.total
  linarith only [h]

theorem lemma_3_3 {τ : ℝ} (hτ : Rank.omega < τ) {A c : ℝ} (hA : 0 < A) (_hc : 0 < c) :
    ∃ B : ℝ, ∃ C : ℕ, 0 < B ∧
    ∀ (l a p d : ℕ) (L g : ℝ) (ha : 2 ≤ a), 1 ≤ l → l ≤ a^2 → 1 ≤ L →
      (a:ℝ) ≤ Real.exp (c*L) → 1 ≤ p → (p:ℝ) ≤ L^c → d ≤ p →
      (full Main.data l).has g (Real.exp (-(A+12)*L)) →
      RoutedBoth (fun x : Input l a p d => exactInput ha x) (fun x => exactOutput ha x)
        (4*g+B*(a:ℝ)^τ*L^C) (Real.exp (-A*L)) := by
  obtain ⟨s,hs⟩ := TensorCall.fourier_calls
  obtain ⟨K,_,hk⟩ := TensorCall.shear hτ
  obtain ⟨C,B,hB,hb⟩ := TensorBudget.bound hτ s (A+10) c K (threshold (A+10) c+1)
  refine ⟨B,C,hB,fun l a p d L g ha hl hl' hL he hp hp' hd hf => ?_⟩
  let : NeZero l := ⟨by omega⟩
  let : NeZero a := ⟨by omega⟩
  let δ := Real.exp (-(A+10)*L)
  obtain ⟨hδ,hδ',hr,herr⟩ := TensorAccuracy.precision hA hL
  obtain ⟨κ,hκ,hκ'⟩ := TensorAccuracy.scale (A+10) c hL
  have hf' : (short Main.data l a).has g (δ/3) :=
    TensorAccuracy.restrict (GateBounds.mono hf le_rfl hr)
  have he₁ := TensorPayload.conversion ha hl' hδ hδ'
  have he₂ := hk l a p κ d (A+10) c L ha hp hl' hd (by linarith) hL he hκ
  have he₃ := TensorCall.middle d p ha (add_nonneg hδ.le hδ.le) he₁ he₂
  have h := TensorCall.hamiltonian ha (hs l a ha δ hδ hδ' g hf' code Encoding.inj he₃)
  obtain ⟨w,hx,hy,C₀,hC₀,hv⟩ := h
  have hb' := hb l a p κ L hl hl' ha hL he hp' hκ'
  refine ⟨w,hx,hy,C₀,hC₀.trans ((charge ha hl' s p κ K τ g δ).trans
    (add_le_add_right hb' _)),fun x => ?_⟩
  exact ⟨(hv x).1.trans herr,(hv x).2.trans herr⟩

end FourierSchur.TensorFinal

end
end

-- Interaction Layer Ledger Guard
section

/-! Carry the physical transcript through the extra equality test in
the direct sum over lengths. A guarded call must exhibit an original
device, its exact controlled action and its ordinary length bound.
It keeps the dimension of that device. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.InteractionLayerLedger
open Model Control QueryPhysical
variable {lib : Library} {n R g : ℕ} {c : Circuit n} {l : List ℕ}

def Controls (c : Circuit n) (d : Circuit (n+1)) : Prop :=
  ∀ (ψ : Space (n+1)) (v : Bits 1),
    Model.split (flat n 1) (run d ψ) v =
      if v 0 = true then run c (Model.split (flat n 1) ψ v) else Model.split (flat n 1) ψ v

inductive Guard (lib : Library) : ∀ n : ℕ, ℕ → Circuit n → Prop
  | seed {n b : ℕ} {c : Circuit n} (h : Extended lib n b c) : Guard lib n b c
  | active {n b : ℕ} {c : Circuit n} {d : Circuit (n+1)} (h : Extended lib n b c)
      (hd : d.length ≤ 22*c.length) (he : Controls c d) : Guard lib (n+1) b d

theorem guard_priced (hp : Priced lib R) : Priced (Guard lib) (22*R) := by
  intro n b c h
  cases h with
  | seed h =>
    exact (extended_priced hp _ _ _ h).trans (Nat.mul_le_mul_left _ (by omega))
  | active h hd he =>
    exact hd.trans ((Nat.mul_le_mul_left 22 (extended_priced hp _ _ _ h)).trans_eq (by ring))

theorem controls_append {c d : Circuit n} {a b : Circuit (n+1)}
    (ha : Controls c a) (hb : Controls d b) : Controls (c++d) (a++b) := by
  intro ψ v
  rw [run_append,hb,ha,run_append]
  split_ifs <;> rfl

theorem control (hc : Billed (Extended lib) c g l) :
    ∃ d : Circuit (n+1), ∃ f ≤ 22*g, Billed (Extended (Guard lib)) d f l ∧ Controls c d := by
  induction hc with
  | gates c =>
    obtain ⟨d,hd,he⟩ := controlled_circuit c true
    exact ⟨d,_,hd,.gates _,he⟩
  | @call b c hc =>
    obtain ⟨d,hd,he⟩ := controlled_circuit c true
    exact ⟨d,0,le_rfl,.call (.seed (.active hc hd he)),he⟩
  | seq _ _ ih ik =>
    obtain ⟨a,u,hu,ha,ea⟩ := ih
    obtain ⟨b,v,hv,hb,eb⟩ := ik
    exact ⟨a++b,u+v,by omega,ha.seq hb,controls_append ea eb⟩

end FourierSchur.InteractionLayerLedger

end
end

-- Interaction Layer Share Gate
section

/-! Shared pre- and post-routing. Only the vacuum is bypassed. A routing
valid for all positive sectors is controlled once and its marker erased. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model Control ShuffleLift
open GridFlagAux (turn)
open NandCompiler (zeros ket)
open SchurControl (store)
open SmallCycleControl (off registers bits tagged)
open SmallCapacity (flag fee mark)

variable {n m N M g : ℕ} {X : Type}

theorem bypass (c : Circuit N) (M : ℕ) :
    ∃ d : Circuit (registers M+N), d.length ≤ 22*c.length ∧
    ∀ (k : Fin (M+1)) (x : Space N),
      run d (tagged (flag 0 k) x) = tagged (flag 0 k) (if k = 0 then x else run c x) := by
  let s : Layout (registers M) 1 (bits M) := turn (flat (bits M) 1)
  let e := turn (flat (registers M) N)
  obtain ⟨d,hd,ed⟩ := controlled_circuit c false
  refine ⟨place (promote e s) d,by rw [place_length]; exact hd,?_⟩
  intro k x
  have h : flag 0 k (s (.inl 0)) = decide (k = 0) := by
    unfold flag
    rw [GridFlagAux.code_pair]
    exact pack_right (flat (bits M) 1) (BitCircuit.code (decide (k = 0))) (BitCircuit.code k) 0
  apply (Model.split e).injective
  apply PiLp.ext
  intro v
  rw [promote_control e s _ _ d ed]
  simp only [e,tagged,slot_block]
  by_cases hv : v = flag 0 k
  · subst v
    rw [h]
    by_cases hk : k = 0 <;> simp [hk]
  · simp [hv]

theorem pad_vacuum (h : n ≤ N) (a : ℂ) :
    ReachPad h (a • ket (zeros n)) = a • ket (zeros N) := by
  rw [map_smul,ReachPad_ket]
  congr 2
  funext i
  split <;> rfl

def gateCost (M g : ℕ) := fee M + 22*g + fee M

theorem route {x : X → Fin (M+1) → Space n} {y : X → Fin (M+1) → Space m} (a : X → ℂ)
    (hx : ∀ i, x i 0 = a i • ket (zeros n)) (hy : ∀ i, y i 0 = a i • ket (zeros m))
    (h : Reach (restrict x) (restrict y) g) :
    Reach (fun i => store off (x i)) (fun i => store off (y i)) (gateCost M g) := by
  refine ((mark 0 x).trans ?_).trans (mark 0 y).symm
  obtain ⟨N,hn,hm,hn',hm',c,hc,he⟩ := h
  obtain ⟨d,hd,ed⟩ := bypass c M
  refine ⟨registers M+N,Nat.add_le_add_left hn _,Nat.add_le_add_left hm _,by omega,by omega,
    d,hd.trans (Nat.mul_le_mul_left _ hc),?_⟩
  intro i
  simp only [store,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Reach.pad_front hn,Reach.pad_front hm]
  unfold tagged at ed
  rw [ed]
  by_cases hk : k = 0
  · subst k
    rw [if_pos rfl,hx,hy,pad_vacuum,pad_vacuum]
  · rw [if_neg hk]
    have hp : 0 < k.val := Nat.pos_of_ne_zero (fun e => hk (Fin.ext e))
    exact congrArg _ (he (i,⟨k,hp⟩))

def collect (a : X → ℂ) (u : X × Positive M → Space n) (i : X) :=
  store off (fun k => insert a u (i,k))

theorem inserted (a : X → ℂ) (u : X × Positive M → Space n) :
    restrict (fun i k => insert a u (i,k)) = u := by
  funext z
  exact dif_pos z.2.property

theorem collect_reach (a : X → ℂ) {u : X × Positive M → Space n} {v : X × Positive M → Space m}
    (h : Reach u v g) : Reach (collect a u) (collect a v) (gateCost M g) := by
  refine route (x:=fun i k => insert a u (i,k)) (y:=fun i k => insert a v (i,k))
    a (fun _ => by simp [insert]) (fun _ => by simp [insert]) ?_
  rw [inserted,inserted]
  exact h

theorem collect_schedule {p D : ℕ} {l : List (ℕ × ℕ)} (a : X → ℂ)
    {u v : X × Positive M → Space n} (hj : ∀ q ∈ l, 0 < q.2)
    (h : QueryPhysical.Schedule p D l u v) :
    QueryPhysical.Schedule p D l (collect a u) (collect a v) :=
  schedule (x:=fun i k => insert a u (i,k)) (y:=fun i k => insert a v (i,k))
    (SmallCycleControl.off_injective M) (fill a hj h)

end FourierSchur.InteractionLayerShare

end
end

-- Small Capacity Approx
section

/-! Length-only accounting for synthesis steps whose scratch registers
can have different widths, with all scratch returned in the error test. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
noncomputable section
namespace FourierSchur.SmallCapacity
open Model NandCompiler SmallCycleControl SchurControl
variable {X Y : Type} {m n k p q : ℕ} {g f δ ε : ℝ}

def Approx (x y : X → Space n) (g δ : ℝ) : Prop :=
  ∃ a, ∃ c : Circuit (n+a), (c.length:ℝ) ≤ g ∧
    ∀ i, ‖run c (clean n a (x i))-clean n a (y i)‖ ≤ δ

namespace Approx
variable {x y z : X → Space n}

theorem refl (x : X → Space n) : Approx x x 0 0 :=
  ⟨0,[],by simp,fun i => by change ‖clean n 0 (x i) - clean n 0 (x i)‖ ≤ _;simp⟩

theorem trans (u : Approx x y g δ) (v : Approx y z f ε) :
    Approx x z (g+f) (δ+ε) := by
  obtain ⟨a,c,hc,ec⟩ := u
  obtain ⟨b,d,hd,ed⟩ := v
  obtain ⟨s,hs,es⟩ := SignRoom.enlarge c (le_max_left a b)
  obtain ⟨t,ht,et⟩ := SignRoom.enlarge d (le_max_right a b)
  refine ⟨max a b,s++t,by rw [append_cost,hs,ht,Nat.cast_add];exact add_le_add hc hd,fun i => ?_⟩
  rw [run_append]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (run t (clean n (max a b) (y i))) _).trans ?_
  rw [← map_sub,(run t).norm_map,es,et]
  exact add_le_add (ec i) (ed i)

theorem surround {u v : X → Space m} (a : Reach x u p) (b : Reach v y q)
    (h : Approx u v g δ) : Approx x y (p+g+q) δ := by
  obtain ⟨z,c,hc,ec⟩ := h
  obtain ⟨w,d,hd,ed⟩ := SmallConvert.enclose a b (Nat.le_add_right m z) (Nat.le_add_right m z)
    c (fun _ => δ) (by simpa only [ReachPad_add] using ec)
  refine ⟨w,d,?_,ed⟩
  have ht := (Nat.cast_le (α:=ℝ)).mpr hd
  rw [Nat.cast_add,Nat.cast_add] at ht
  exact ht.trans (by gcongr)

theorem select (i : Digit k) (u v : X → Digit k → Space n)
    (same : ∀ b j, j ≠ i → u b j = v b j)
    (h : Approx (fun b => u b i) (fun b => v b i) g δ) :
    Approx (fun b => store off (u b)) (fun b => store off (v b))
      (fee k + 22*g + fee k) δ := by
  obtain ⟨z,c,hc,ec⟩ := h
  obtain ⟨d,hd,ed⟩ := choose_error i (Nat.le_add_right n z) c u v (fun _ => δ)
    same (by simpa only [ReachPad_add] using ec)
  obtain ⟨w,f,hf,ef⟩ := SmallConvert.enclose (mark i u) (mark i v).symm
    (Nat.add_le_add_left (Nat.le_add_right n z) (registers k))
    (Nat.add_le_add_left (Nat.le_add_right n z) (registers k)) d (fun _ => δ) ed
  refine ⟨w,f,?_,ef⟩
  have h₁ := (Nat.cast_le (α:=ℝ)).mpr hf
  have h₂ := (Nat.cast_le (α:=ℝ)).mpr hd
  push_cast at h₁ h₂
  linarith

end Approx

end FourierSchur.SmallCapacity

end
end

-- Small Convert Row
section

/-! Extract the largest coset digit and erase the old image list
reversibly. The leading register includes the clean recursion flag. -/
set_option autoImplicit false
set_option maxHeartbeats 540000
noncomputable section
namespace FourierSchur.SmallConvert
open BitCircuit RoutingCircuit LabelConversion Tableaux
open Model NandCompiler SmallCycleControl GridFlagAux
variable {n : ℕ}

def images (g : Perm n) : Fin n → Fin n := fun i => g i

def split (g : Perm (n+1)) : (Fin (n+1) × Bool) × (Fin n → Fin n) :=
  let p := Errors.removeDigit n g
  ((p.1,false),images p.2)

theorem forward (hn : 0 < n) :
    From images (@split n) (2+n*item n) := by
  have h := From.self (@images (n+1))
  have d := h.get (Fin.last n)
  have a : From images (fun g : Perm (n+1) => (Errors.removeDigit n g).1) 0 := by
    simp_rw [fun g => (Errors.removeDigit_spec g).1]
    exact d
  have f : From images (fun _ : Perm (n+1) => false) 2 :=
    ⟨_,HasCost.const _ false,fun _ => rfl⟩
  suffices e : From images (fun g : Perm (n+1) => images (Errors.removeDigit n g).2)
      (n*item n) from (a.pair f).pair e
  apply From.tab
  intro i
  have q := (d.pair (h.get i.castSucc)).map (lower_cost hn)
  have p : (fun g : Perm (n+1) => lower hn (images g (Fin.last n),images g i.castSucc)) =
      fun g => images (Errors.removeDigit n g).2 i := by
    funext g
    unfold images
    rw [(Errors.removeDigit_spec g).2 i,lower_ok]
  rw [← p]
  simpa only [Nat.zero_add] using q

theorem backward (n : ℕ) :
    From (@split n) images ((n+1)*item n) := by
  have h := From.self (@split n)
  apply From.tab
  intro i
  induction i using Fin.lastCases with
  | last =>
    have p : (fun g : Perm (n+1) => (split g).1.1) = fun g => images g (Fin.last n) :=
      funext fun g => (Errors.removeDigit_spec g).1
    rw [← p]
    exact h.fst.fst.weaken (Nat.zero_le _)
  | cast i =>
    have p : (fun g : Perm (n+1) => jump ((split g).1.1,(split g).2 i)) =
        fun g => images g i.castSucc := by
      funext g
      simp only [split,images,jump_ok,(Errors.removeDigit_spec g).1,(Errors.removeDigit_spec g).2 i]
    rw [← p]
    have q := (h.fst.fst.pair (h.snd.get i)).map (jump_cost n)
    exact q.weaken (by simp only [Nat.zero_add];exact le_rfl)

def rowCost (n : ℕ) := 100000*(n+1)*(digits n+1)^3

theorem row_bound (n : ℕ) : 192*(2+n*item n+(n+1)*item n)+3*(
    width (Fin (n+1) → Fin (n+1)) + width ((Fin (n+1) × Bool) × (Fin n → Fin n))) ≤
    rowCost n := by
  simp only [width_function,width_product,Fintype.card_fin]
  change 192*_+3*((n+1)*digits n+(digits n+1+n*Nat.clog 2 n)) ≤ _
  have m : Nat.clog 2 n ≤ digits n := Nat.clog_mono_right 2 (Nat.le_succ n)
  refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.mul_le_mul_left n m) _) _)) _) ?_
  unfold item rowCost
  nlinarith [Nat.zero_le (n*digits n),Nat.zero_le (n*digits n^2),
    Nat.zero_le (n*digits n^3),Nat.zero_le (digits n^3)]

theorem split_row (hn : 0 < n) :
    Reach (fun g : Perm (n+1) => ket (code (images g)))
      (fun g => ket (code (split g))) (rowCost n) :=
  (Reach.of_from (forward hn) (backward n)).mono (row_bound n)

end FourierSchur.SmallConvert

end
end

-- Small Growth Map
section

/-! Clean growth is a bijection on the active branch labels, even though
it need not be one on the padded register. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section
namespace FourierSchur.SmallGrowth
open SmallFourier SmallCornersBits BitCircuit SmallBatch
open SmallValid (Label Path label)
open scoped Classical
variable {k : ℕ}

abbrev Input (k : ℕ) := Label k × Slot k
abbrev Middle (k : ℕ) := Label k × CellPos k
def pre (p : Step k) : Input k := (label p.1,up p.1.1 p.2)
def post (p : Step k) := label (pair p)

def table (hk : 0 < k) (x : Label k) : Data k := SmallRows.diagram hk x.1
def growBoth (hk : 0 < k) (x : Input k) : Label (k+1) :=
  attach x.1 (fetch (table hk x.1,x.2))
def recover (hk : 0 < k) (y : Label (k+1)) : Input k :=
  (both hk y,locate (table hk (both hk y),last y))

theorem forward (hk : 0 < k) (p : Step k) : growBoth hk (pre p) = post p := by
  unfold growBoth pre table
  simp only [label,SmallRows.diagram_path,read_slot]
  exact attach_pair p

theorem inverse (hk : 0 < k) (p : Step k) : recover hk (post p) = pre p := by
  unfold recover post
  rw [← attach_pair,both_attach,last_attach]
  simp only [table,label,SmallRows.diagram_path,find_slot,pre]

def tableSpace (k : ℕ) := width (Path k) + SmallRows.diagramRoom k
def tableCost (k : ℕ) := 2*width (Path k) + SmallRows.diagramPrice k

theorem table_circuit (hk : 0 < k) :
    Realizes (table hk) (tableSpace k) (tableCost k) := by
  have h := (of_cost (HasCost.fst (Path k) (Path k))).comp (SmallRows.diagram_circuit hk)
  simp only [Nat.mul_zero,Nat.zero_add] at h
  exact h

end FourierSchur.SmallGrowth

end
end

-- Small Cost Score
section

/-! A polynomial in precision that bounds the cost of one fixed-point
factor, uniformly in the diagram and the slot. -/
set_option autoImplicit false
set_option maxHeartbeats 590000
noncomputable section
namespace FourierSchur.SmallCost
open ElementarySize
open SmallProbability (minusPrice width contentPrice deltaPrice divPrice termPrice multPrice scorePrice)
open SmallPrepare (precision)
open ElementaryRatio (divCharge)
open SmallCornersBits (cap)
variable {k L : ℕ}

theorem division_mono {w v p q : ℕ} (h : w ≤ v) (g : p ≤ q) :
    divCharge w p ≤ divCharge v q := by
  dsimp [divCharge,ElementaryRatio.divWidth,ElementarySearch.charge,ElementaryRatio.cmpCost,
    ElementaryRatio.wide]
  gcongr

theorem prec_poly : IsPolynomial precision :=
  ((const 12).mul index).add (const 3)

def content (b : ℕ) := b*2+b*2+minusPrice b
def delta (b : ℕ) := content b + content b + minusPrice b
def term (L : ℕ) :=
  let b := L+3
  let p := precision L
  delta b + delta b + divCharge b p + (p+1)*2 + 2 + (p+1)*3
def score (L : ℕ) := 2+(term L + multPrice (precision L))+2+(precision L+1)*3

theorem minus_poly {b : ℕ → ℕ} (h : IsPolynomial b) :
    IsPolynomial (fun i => minusPrice (b i)) :=
  ((const 2).add ((const 16).mul ((h.add (const 1)).pow 3))).add
    ((const 8).mul ((h.add (const 1)).pow 2))

theorem term_poly : IsPolynomial term := by
  have hw := index.add (const 3)
  have hv := hw.mul (const 2)
  have hu := (hv.add hv).add (minus_poly hw)
  have hd := (hu.add hu).add (minus_poly hw)
  have hb := (hd.add hd).add (divide_size hw prec_poly)
  have ha := prec_poly.add (const 1)
  exact ((hb.add (ha.mul (const 2))).add (const 2)).add (ha.mul (const 3))

theorem score_poly : IsPolynomial score := by
  have hu := ((const 2).mul prec_poly).add (const 2)
  have hv := hu.mul (const 2)
  have hm := (hv.add hv).add ((const 16).mul ((hu.add (const 1)).pow 3))
  exact (((const 2).add (term_poly.add hm)).add (const 2)).add
    ((prec_poly.add (const 1)).mul (const 3))

theorem term_le (h : LabelConversion.digits k ≤ L) :
    termPrice k (precision L) ≤ term L := by
  have e : width k ≤ L+3 := Nat.add_le_add_right h _
  have hm : minusPrice (width k) ≤ minusPrice (L+3) := by
    unfold minusPrice
    gcongr
  have hd : deltaPrice k ≤ delta (L+3) := by
    unfold deltaPrice delta contentPrice content
    gcongr
  have hf := division_mono e (le_refl (precision L))
  dsimp [termPrice,divPrice,term]
  gcongr

theorem cap_pos (k : ℕ) : 1 ≤ cap k := Nat.succ_pos _

theorem score_le (h : LabelConversion.digits k ≤ L) :
    scorePrice k (precision L) ≤ cap k * score L := by
  have ha := Nat.mul_le_mul_left (cap k) (term_le h)
  have hb := Nat.le_mul_of_pos_left (precision L + 1) (cap_pos k)
  unfold scorePrice score
  linarith only [ha,hb,cap_pos k]

end FourierSchur.SmallCost

end
end

-- Small Erase TM Fourier
section

/-! # A.7 and A.8. Definition 2.1 for the binary Fourier and digit circuits

Two input encodings are used. In the digit routine the binary input k
already has the desired number of bits. For the stand-alone binary QFT
the width itself is in binary. Its unary expansion is paid for by the
actual number of Hadamard gates. In both cases the inverse printer
operates on the very same gate list as the forward printer.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SmallEraseTM
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open A2TM BinaryQFT
open TMPlaceCore (cat fast_unsigned)
open SmallCycleControl (bits registers)
open Polynomial (X eval_X)

variable {α : Type} [Data α] {n d p j i : α → ℕ}

theorem fast_recordOne {A : α → Numerators 1} (hi : Fast i) (hA : Fast A) :
    Fast (fun x => recordOne (i x) (A x)) :=
  cat (cat (cat (fast_const _) (fast_unsigned.comp hi)) hA) (fast_const _)

theorem fast_recordTwo {A : α → Numerators 2} (hi : Fast i) (hj : Fast j) (hA : Fast A) :
    Fast (fun x => recordTwo (i x) (j x) (A x)) :=
  cat (cat (cat (fast_const _) (cat (fast_unsigned.comp hi) (fast_unsigned.comp hj))) hA)
    (fast_const _)

theorem fast_destination (hn : Small n) (hd : Small d) (hi : Small i) :
    Fast (fun x => destination (n x) (d x) (i x)) :=
  A2TM.choose (hi.lt hd) (((hn.sub (Small.const 1)).sub hi).binary) hi.binary

theorem fast_phaseTape (T : FourierTables) (hn : Small n) (hp : Small p) (hj : Small j)
    (hi : Small i) :
    Fast (fun x => phaseTape T (n x) (p x) (j x) (i x)) := by
  have he := (hj.sub (Small.const 1)).sub hi
  have ha := (hn.sub (hj.add (Small.const 1))).binary
  have hb := fast_destination hn (hn.sub hj) hi
  unfold A2TM.Small at he hp
  exact fast_recordTwo ha hb (T.fp.comp (he.pair hp))

theorem fast_range (hn : Small n) (f : α → ℕ → Tape)
    (hf : Fast (fun z : α × Ix => f z.1 z.2.val)) :
    Fast (fun x => (List.range (n x)).flatMap (f x)) := by
  have ht := (TMList.fast_emit hf).comp ((fast_id (α:=α)).pair hn.rows)
  simpa only [List.flatMap_map] using ht

theorem fast_rowTape (T : FourierTables) (hn : Small n) (hp : Small p) (hj : Small j) :
    Fast (fun x => rowTape T (n x) (p x) (j x)) := by
  have h := fast_id (α:=α × Ix)
  have hrow := fast_range hj (fun x => phaseTape T (n x) (p x) (j x))
    (fast_phaseTape T (hn.comp h.fst) (hp.comp h.fst) (hj.comp h.fst) (Small.of_fast h.snd))
  have hd := hn.sub (hj.add (Small.const 1))
  unfold A2TM.Small at hp
  have hh := fast_recordOne hd.binary (T.fh.comp hp)
  have hs := fast_recordTwo hd.binary hj.binary (T.fs.comp hp)
  exact cat (cat hrow hh) (A2TM.choose (hd.lt hj) hs (fast_const []))

theorem fast_transformTape (T : FourierTables) (hn : Small n) (hp : Small p) :
    Fast (fun x => transformTape T (n x) (p x)) := by
  have h := fast_id (α:=α × Ix)
  exact fast_range hn (fun x => rowTape T (n x) (p x))
    (fast_rowTape T (hn.comp h.fst) (hp.comp h.fst) (Small.of_fast h.snd))

theorem uniform_transform (w : ℕ → ℕ)
    (h : Writes (charge parameters (fun k => transform (w k))) (query parameters)
      (fun t => code (Ix.mk (w t.1),Ix.mk t.2))) :
    Generation.Uniform parameters w (fun k => transform (w k)) := by
  obtain ⟨T⟩ := fourier_tables
  have hi := fast_id (α:=Ix × Ix)
  have hn := Small.of_fast hi.fst
  have ht := cat (fast_unsigned.comp hn.binary) (fast_transformTape T hn (Small.of_fast hi.snd))
  apply (uniform_iff _ _).mpr
  refine ⟨_,ht.apply (u:=fun t : ℕ × ℕ => (Ix.mk (w t.1),Ix.mk t.2)) h,?_⟩
  intro t
  obtain ⟨ts,hs,he⟩ := transform_stream T (w t.1) t.2
  exact ⟨ts,hs,congrArg (fun s => unsigned (w t.1) ++ s) he⟩

theorem count_hadamards {m r : ℕ} (w v : Fin r ↪ Fin m) :
    r ≤ (compile w v).length := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    rw [compile,List.length_append,List.length_append,List.length_append,List.length_singleton]
    have h := ih (tail w) (upper w v)
    omega

theorem uniform_binary : Generation.Uniform parameters (fun m => m) transform := by
  apply uniform_transform
  have hs : Poly (fun t => unsigned (TMParse.number t)) :=
    fast_unsigned.comp TMParse.number_fast
  have hm : Writes (charge parameters transform) (query parameters) (fun t => unsigned t.1) := by
    have h := hs.apply (query_bound parameters transform)
    simpa only [query_eq,TMParse.number_unsigned] using h
  have hp : Writes (charge parameters transform) (query parameters) (fun t => unsigned t.2) := by
    have h := Poly.apply (show Poly TMParse.rest from TMParse.rest_fast) (query_bound parameters transform)
    simpa only [query_eq,TMParse.rest_unsigned] using h
  have hm' : Writes (charge parameters transform) (query parameters) (fun t => code (Ix.mk t.1)) := by
    apply EffectiveLibraryArithmetic.decode (n:=fun t : ℕ × ℕ => t.1) hm X
    intro t
    have he : t.1 ≤ (transform t.1).length := count_hadamards _ _
    rw [eval_X,charge]
    omega
  have hp' : Writes (charge parameters transform) (query parameters) (fun t => code (Ix.mk t.2)) :=
    EffectiveLibraryArithmetic.decode (n:=fun t : ℕ × ℕ => t.2) hp X
      (fun t => by rw [eval_X,charge]; omega)
  exact EffectiveLibraryInteger.tuple hm' hp'

theorem uniform_binary_inverse : Generation.Uniform parameters (fun m => m)
    (fun m => dagger (transform m)) :=
  TMAdjoint.uniform_dagger uniform_binary

theorem uniform_digit_fourier : Generation.Uniform parameters bits
    (fun k => transform (bits k)) :=
  uniform_transform bits (parse (fun k => transform (bits k)))

theorem uniform_digit : Generation.Uniform parameters registers
    (fun k => SmallErase.digit (bits k)) :=
  TMAdjoint.uniform_append uniform_tilt (EffectiveLibraryWidth.uniform_flag uniform_digit_fourier)

theorem uniform_digit_inverse : Generation.Uniform parameters registers
    (fun k => dagger (SmallErase.digit (bits k))) :=
  TMAdjoint.uniform_dagger uniform_digit

end FourierSchur.SmallEraseTM

end
end

-- Interaction Layer Route Sum
section

/-! One simultaneous query on arbitrary finite linear combinations.
Terms with equal controls are accumulated before applying the two width
promises. An independent coefficient is allowed for each spectator. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerRoute
open Model QueryPhysical QueryPrecision ElementaryFixed InteractionLayerLayout
variable {k j K p D : ℕ} {I : Type} [Fintype I]

theorem fits_sum (s : Finset (Fin k)) (a : I → ℂ)
    (v : I → EuclideanSpace ℂ (Tableaux.Word k j)) (hv : ∀ i, fits D s (v i)) :
    fits D s (∑ i, a i • v i) := by
  intro z
  let u (i : I) := (WordCasimir.vec k j).symm (fun w => v i w)
  have hu : (WordCasimir.vec k j).symm (fun w => (∑ i, a i • v i) w) =
      ∑ i, a i • u i := by
    apply (WordCasimir.vec k j).injective
    funext w
    simp only [u,LinearEquiv.apply_symm_apply,map_sum,map_smul,Finset.sum_apply,
      WithLp.ofLp_sum,Pi.smul_apply,PiLp.smul_apply]
  rw [hu]
  change SiteWidth.Width D (BlockWidth.slice s z (∑ i, a i • u i))
  rw [map_sum]
  simp only [map_smul]
  exact BlockWidth.width_sum _ a _ (fun i _ => hv i z)

theorem fits_zero (s : Finset (Fin k)) : fits D s (0 : EuclideanSpace ℂ (Tableaux.Word k j)) := by
  intro z
  change SiteWidth.Width D (BlockWidth.slice s z ((WordCasimir.vec k j).symm 0))
  rw [map_zero,map_zero]
  exact BlockWidth.width_zero

structure Packet (K j : ℕ) where
  neg : Bool
  lo : Bits K
  hi : Bits K
  v : Words K j

namespace Packet
def ctrl (p : ℕ) (s : Bool → ℝ) (u : Packet K j) : Controls p K :=
  (quant p (s u.neg),u.neg,u.lo,u.hi)

def good (D : ℕ) (u : Packet K j) :=
  fits D (left (ctrl 0 (fun _ => 0) u)) u.v ∧ fits D (right (ctrl 0 (fun _ => 0) u)) u.v

def before (p : ℕ) (s : Bool → ℝ) (u : Packet K j) := state (sectionAt (ctrl p s u) u.v)

def after (p D : ℕ) (s : Bool → ℝ) (u : Packet K j) :=
  state (sectionAt (ctrl p s u) (act D (ctrl p s u) (s u.neg) u.v))

theorem terms (s : Bool → ℝ) (u : Packet K j) :
    pulse D (fun c : Controls p K => s c.2.1) (sectionAt (ctrl p s u) u.v) =
      sectionAt (ctrl p s u) (act D (ctrl p s u) (s u.neg) u.v) := by
  funext c
  by_cases h : c = ctrl p s u
  · subst c
    rw [pulse,sectionAt,if_pos rfl,sectionAt,if_pos rfl]
    rfl
  · simp [sectionAt,pulse,h]

theorem state_sum (a : I → ℂ) (v : I → Sections p K j) :
    state (∑ i, a i • v i) = ∑ i, a i • state (v i) := by
  simp only [state,Finset.sum_apply,Pi.smul_apply,WithLp.ofLp_sum,PiLp.smul_apply,
    smul_eq_mul,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]

theorem apply_sum (s : Bool → ℝ) (u : I → Packet K j) (a : I → ℂ) :
    pulse D (fun c : Controls p K => s c.2.1) (∑ i, a i • sectionAt (ctrl p s (u i)) (u i).v) =
      ∑ i, a i • sectionAt (ctrl p s (u i))
        (act D (ctrl p s (u i)) (s (u i).neg) (u i).v) := by
  simp only [← terms]
  funext c
  simp only [pulse,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul]

theorem ideal (p : ℕ) (s : Bool → ℝ) (hs : ∀ b, |s b| ≤ 1)
    (u : I → Packet K j) (hu : ∀ i, (u i).good D) (a : I → ℂ) :
    idealStep p K j D (∑ i, a i • before p s (u i)) (∑ i, a i • after p D s (u i)) := by
  let v (i : I) := sectionAt (ctrl p s (u i)) (u i).v
  let w := ∑ i, a i • v i
  have live (c : Controls p K) (hc : w c ≠ 0) : ∃ i, c = ctrl p s (u i) := by
    by_contra! h
    exact hc (by simp [w,v,sectionAt,Finset.sum_apply,h])
  refine ⟨w,fun c => s c.2.1,?_,?_,(state_sum a v).symm,?_⟩
  · intro c hc
    obtain ⟨i,rfl⟩ := live c hc
    refine ⟨time_bound p (hs (u i).neg),?_⟩
    have hz (b : Controls p K) (l : I) :
        fits D (left b) (v l b) ∧ fits D (right b) (v l b) := by
      by_cases he : b = ctrl p s (u l)
      · subst b
        unfold v
        rw [sectionAt,if_pos rfl]
        exact hu l
      · simp only [v,sectionAt,if_neg he]
        exact ⟨fits_zero _,fits_zero _⟩
    simp only [w,Finset.sum_apply,Pi.smul_apply]
    exact ⟨fits_sum _ a _ (fun l => (hz _ l).1),fits_sum _ a _ (fun l => (hz _ l).2)⟩
  · intro c hc
    obtain ⟨i,rfl⟩ := live c hc
    exact ⟨hs (u i).neg,rfl⟩
  · unfold w v
    rw [apply_sum,state_sum]
    rfl

end Packet
end FourierSchur.InteractionLayerRoute

end
end

-- Append Port
section

/-! # Lemma 5.5. Shared labels and wire encodings for the Hecke calls -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.AppendPort
open Model NandCompiler RectShift RectRegisters
open CutWidthProjection
open AppendInsert (Source Bus lowerReg key restrict)
variable {M N v w r d h : ℕ}

/-- Resize only the capacity field. Both tableaux retain their positions. -/
def resize (q : Inputs M d v) (hN : q.1.val ≤ N) : RectEncoder.Label N d v :=
  ⟨⟨⟨q.1.val,by omega⟩,q.2.val.1.val,q.2.val.2⟩,q.2.val.1.property,q.2.property⟩

def label (q : Inputs M d v) : RectEncoder.Label M d v :=
  resize q (Nat.le_of_lt_succ q.1.isLt)

def lower (r d h : ℕ) (q : Source M r d h w) : Bits (BitCircuit.width (Bus M)) :=
  BitCircuit.code (lowerReg (key (r+d) q))

def column (hd : 1 ≤ d) (t : ℝ) (q : Inputs M d v) : Space (A M d + A M d) :=
  ∑ x, ∑ y, HeckeFactor.encode q.1.val d t (x,y) q.2.val •
    ket (join (RectOne.variableWord hd q.1 x) (RectOne.variableWord hd q.1 y))

theorem column_one (hd : 1 ≤ d) :
    column (M:=M) (v:=v) hd 1 = fun q => RectEncoder.output hd (label q) := rfl

def Change (M d v : ℕ) (hd : 1 ≤ d) (t g δ : ℝ) : Prop :=
  Move (fun q : Inputs M d v => RectEncoder.output hd (label q)) (column hd t) g δ

def weaken (r d h : ℕ) (x : Inputs M (r+d) w) : Source M r d h w :=
  ⟨x.1,InitHalving.jump (by omega) x.2.val,x.2.property⟩

def Extension (M r d h w : ℕ) (hu : 1 ≤ r+d) (hs : 1 ≤ r+(d+h)) (g δ : ℝ) : Prop :=
  Move (fun q : Source M r d h w =>
    front (lower r d h q) (RectEncoder.output hu (label (restrict r d h q))))
    (fun q => RectEncoder.output hs (label q)) g δ

end FourierSchur.AppendPort

end
end

-- Discrete Gaussian Error Small
section

/-! At c = 2 and c = 3 all registers may be left untouched. For c = 3
the nonnegative real overlap is needed since 5h is less than 2. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.DiscreteGaussianError
open MeasureTheory Grid GridGaussian Model ExactThree
open scoped Real

theorem cell_nonnegative (n : ℕ) (i : Bits n) : 0 ≤ (signedState n i).re := by
  let h := spacing (2^n)
  let j := signed (BinaryQFT.label n i)
  let f := fun x : ℝ => Real.exp (-x^2/2) / √(√π)
  have he : gaussian = fun x => (f x : ℂ) := by
    funext x
    rw [gaussian,envelope]
    unfold f
    rw [Complex.ofReal_div]
  change 0 ≤ (encode h gaussian j).re
  rw [he,encode,integral_complex_ofReal,Complex.real_smul,← Complex.ofReal_mul,
    Complex.ofReal_re]
  refine mul_nonneg (by positivity) (integral_nonneg (fun x => ?_))
  unfold f
  positivity

theorem empty_error (c a : ℕ) (hc : 2 ≤ c) (h : c ≤ 3) :
    ‖run [] (ket (zeroBits (2*c+a))) - clean (2*c) a (signedState (2*c))‖ ≤
      5 * spacing (2^(2*c)) := by
  have hh := spacing_pos (2^(2*c))
  change ‖ket (zeroBits (2*c+a)) - _‖ ≤ _
  rw [← GridGroverInput.padded_zero, ← map_sub, LinearIsometry.norm_map,
    ← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sub_sq (𝕜:=ℂ),ket_norm,ket_inner,
    RCLike.re_to_complex]
  refine le_trans (b:=(2:ℝ)) ?_ ?_
  · have hn := pow_le_pow_left₀ (norm_nonneg _) (signedState_norm (2*c)) 2
    linarith only [hn,cell_nonnegative (2*c) (zeroBits (2*c))]
  · have hm : (2:ℝ)^(2*c) ≤ 64 := by
      rcases (show c = 2 ∨ c = 3 by omega) with rfl|rfl <;> norm_num
    rw [mul_pow,spacing,Real.sq_sqrt (by positivity),← mul_div_assoc]
    push_cast
    rw [le_div_iff₀ (by positivity)]
    linarith only [hm,Real.pi_gt_three]

end FourierSchur.DiscreteGaussianError

end
end

-- Discrete Gaussian Error Window
section

/-! A cell window computed entirely with natural numbers. Its bounds do not
require comparing the fractional part of a quantity involving π to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.DiscreteGaussianError
open Grid GridGaussian GridWindow
open scoped Real

def radius (c : ℕ) := Nat.sqrt (2^(2*c) * budget (c+4) 0)

theorem radius_nat (c : ℕ) (hc : 2 ≤ c) :
    2 * (2^(2*c) * budget (c+4) 0) ≤ 3 * radius c ^ 2 ∧
    radius c ^ 2 ≤ 2^(2*c) * budget (c+4) 0 := by
  unfold radius
  refine ⟨?_,Nat.sqrt_le' _⟩
  let n := 2^(2*c) * budget (c+4) 0
  have hl : 4 ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt']
    have h : 4^2 ≤ (2:ℕ)^(2*c) :=
      (show 4^2 ≤ (2:ℕ)^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact h.trans (Nat.le_mul_of_pos_right _ (by unfold budget; omega))
  have hm : 4 * Nat.sqrt n ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul_right _ hl
  change 2 * n ≤ 3 * Nat.sqrt n ^ 2
  rw [sq]
  have hn := Nat.sqrt_le_add n
  omega

theorem radius_bounds (c : ℕ) (hc : 2 ≤ c) :
    4 * (budget (c+4) 0:ℝ) ≤ ((radius c : ℝ) * spacing (2^(2*c)))^2 ∧
    ((radius c : ℝ) * spacing (2^(2*c)))^2 ≤ 8 * (budget (c+4) 0:ℝ) := by
  have hlo : 2 * ((2:ℝ)^(2*c) * budget (c+4) 0) ≤ 3 * (radius c : ℝ) ^ 2 :=
    by exact_mod_cast (radius_nat c hc).1
  have hhi : (radius c : ℝ) ^ 2 ≤ (2:ℝ)^(2*c) * budget (c+4) 0 :=
    by exact_mod_cast (radius_nat c hc).2
  rw [mul_pow, spacing, Real.sq_sqrt (by positivity), ← mul_div_assoc]
  push_cast
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · linarith only [hlo, mul_le_mul_of_nonneg_left Real.pi_gt_three.le
      (sq_nonneg (radius c : ℝ))]
  · linarith only [hhi, mul_le_mul_of_nonneg_left Real.pi_le_four
      (sq_nonneg (radius c : ℝ))]

def Within (c : ℕ) (t : ℤ) : Prop := -(radius c : ℤ) ≤ t ∧ t < (radius c : ℤ)

instance withinDecidable (c : ℕ) (t : ℤ) : Decidable (Within c t) :=
  inferInstanceAs (Decidable (-(radius c : ℤ) ≤ t ∧ t < (radius c : ℤ)))

theorem inside {c : ℕ} (hc : 2 ≤ c) {t : ℤ} {x : ℝ}
    (hx : x ∈ cell (spacing (2^(2*c))) t) (hi : Within c t) :
    x^2 ≤ 8 * (budget (c+4) 0:ℝ) := by
  have hl : -(radius c:ℝ) ≤ t := by exact_mod_cast hi.1
  have hu : (t:ℝ)+1 ≤ radius c := by exact_mod_cast (Int.add_one_le_iff.mpr hi.2)
  refine le_trans ?_ (radius_bounds c hc).2
  apply sq_le_sq'
  · linarith only [hx.1, mul_le_mul_of_nonneg_right hl (spacing_pos (2^(2*c))).le]
  · linarith only [hx.2, mul_le_mul_of_nonneg_right hu (spacing_pos (2^(2*c))).le]

theorem outside {c : ℕ} (hc : 2 ≤ c) {t : ℤ} {x : ℝ}
    (hx : x ∈ cell (spacing (2^(2*c))) t) (hi : ¬ Within c t) :
    4 * (budget (c+4) 0:ℝ) ≤ x^2 := by
  refine (radius_bounds c hc).1.trans ?_
  have hd : t + 1 ≤ -(radius c:ℤ) ∨ (radius c:ℤ) ≤ t := by
    unfold Within at hi
    omega
  have hp := spacing_pos (2^(2*c))
  rcases hd with hl | hu
  · have he : (t:ℝ)+1 ≤ -(radius c:ℝ) := by exact_mod_cast hl
    rw [← neg_sq x]
    exact pow_le_pow_left₀ (by positivity)
      (by linarith only [hx.2, mul_le_mul_of_nonneg_right he hp.le]) _
  · have he : (radius c:ℝ) ≤ t := by exact_mod_cast hu
    exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right he hp.le).trans hx.1.le) _

end FourierSchur.DiscreteGaussianError

end
end

-- Row Recursion Price Time
section

/-! Common external scale and signed deformation for all four calls of
Algorithm 5.2. The same scale is used for the small boundary and the
large alphabet. The two inverse calls still have nonpositive h. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RowRecursionPrice
variable {L M u s w : ℕ} {C : ℝ}

def deformation (L u : ℕ) : ℝ := -((L:ℝ)^2 / delta L u)

theorem parameter_eq (L u : ℕ) :
    Real.exp (-Real.pi * deformation L u) = AppendInsert.parameter L (delta L u) := by
  unfold deformation AppendInsert.parameter
  congr 1
  ring

theorem time_ok (h : Input L M u s w) :
    -1 ≤ deformation L u ∧ deformation L u ≤ 0 ∧
    ((s+w:ℕ):ℝ) * |deformation L u| ≤ (L:ℝ)^10 := by
  obtain ⟨hl,hp,_⟩ := cut_ok h
  have hδ : (0:ℝ) < delta L u := by exact_mod_cast hp
  have hs : (L:ℝ)^2 ≤ delta L u := by exact_mod_cast hl
  have hq := (Encoding.extension_parameters (L:=L) h.upper h.narrow
    (by have := (scale h).1; omega : 0 < L^5) h.area).2
  have hq' : (s+w)*L^2 ≤ L^10 * delta L u := by
    have h5 : 5 ≤ L^3 := (by decide : 5 ≤ 2^3).trans (Nat.pow_le_pow_left h.scale 3)
    refine hq.trans (Nat.mul_le_mul_right _ ?_)
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h5)).trans_eq (by ring)
  unfold deformation
  refine ⟨neg_le_neg ((div_le_one hδ).mpr hs),neg_nonpos.mpr (by positivity),?_⟩
  rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ (L:ℝ)^2 / delta L u),
    ← mul_div_assoc,div_le_iff₀ hδ]
  exact_mod_cast hq'

theorem scale_ok (h : Input L M u s w) (ha : ((s*w:ℕ):ℝ) ≤ Real.exp (C*L)) :
    M ≤ (s+w)^2 ∧ (M:ℝ) ≤ Real.exp (C*L) ∧
    ((s+w:ℕ):ℝ) ≤ Real.exp ((C+1)*L) := by
  have hM := (Encoding.extension_parameters (L:=L) h.upper h.narrow
    (by decide : 0 < 1) h.area).1
  have hs := h.extend
  have hw := (scale h).2.2.1
  have hh := h.scale
  have hD : s+w ≤ 2*(s*w) := by
    have hb := Nat.le_mul_of_pos_left w (by omega : 0 < s)
    have hc := Nat.le_mul_of_pos_right s hw
    omega
  refine ⟨hM, (Nat.cast_le.mpr h.area).trans ha, ?_⟩
  have hz : (2:ℝ) ≤ Real.exp L := by
    have hr : (2:ℝ) ≤ L := by exact_mod_cast hh
    linarith [Real.add_one_le_exp L]
  rw [add_mul,one_mul,Real.exp_add]
  apply le_trans _ (mul_le_mul ha hz (by norm_num) (Real.exp_pos _).le)
  exact_mod_cast (hD.trans_eq (Nat.mul_comm 2 _))

/-- A single enlarged integer time parameter N works at every call site
and every k through the local capacity. This matches the input inequalities
of QueryNarrow.promises, with query exponent 10. -/
theorem admissible (h : Input L M u s w) (ha : ((s*w:ℕ):ℝ) ≤ Real.exp (C*L))
    {N : ℕ} (hl : L ≤ N) (hn : (C+1)*L ≤ N)
    (c : Change) (hc : c ∈ changes L M u s w) :
    0 < c.cap ∧ (c.cap:ℝ) ≤ Real.exp N ∧ c.cap ≤ (s+w)^2 ∧
    0 < c.limit ∧ c.limit ≤ s+w ∧ 0 < c.alphabet ∧ c.alphabet ≤ s+w ∧
    ((s+w:ℕ):ℝ) ≤ Real.exp N ∧ -1 ≤ deformation L u ∧ deformation L u ≤ 0 ∧
    ((s+w:ℕ):ℝ) * |deformation L u| ≤ (N:ℝ)^10 := by
  obtain ⟨hp,hm,hr,hr',hv,hv'⟩ := (changes_budget h).2.2 c hc
  obtain ⟨hs,hm',hd⟩ := scale_ok h ha
  obtain ⟨ht,ht',hh⟩ := time_ok h
  have hq : C * L ≤ (C+1)*L := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact ⟨hp, (Nat.cast_le.mpr hm).trans (hm'.trans (Real.exp_le_exp.mpr (hq.trans hn))),
    hm.trans hs,hv,by omega,hr,by omega,hd.trans (Real.exp_le_exp.mpr hn),ht,ht',
    hh.trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hl) _)⟩

end FourierSchur.RowRecursionPrice

end
end

-- Row Recursion Support
section

/-! Algorithm 5.2, line 4. Carry the length estimate through the actual
residual encoder, with both masks, the sparse lower data and all input
lengths retained. The width projection is used only in the analysis. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursion
open AppendInsert Matrix
open CutLaw (act act_apply)
open RowCut (Words)
open CutWidth (cutoff)
variable {M r d h w v Δ : ℕ} {t A C L : ℝ}

abbrev Upper (M r d : ℕ) := Σ _ : Key M, Slots M r d

def len (i : Upper M r d) : ℕ := i.2.2.1.1.val

theorem preserves_len {y : Upper M r d} {i : Stage M r d}
    (hn : upperEncoder M r d t y i ≠ 0) :
    len y = i.2.2.1.1.val := by
  rcases y with ⟨a,k,z,u⟩
  rcases i with ⟨a',k',z',v'⟩
  unfold upperEncoder encoder HeckeFactor.residual at hn
  by_cases ha : a = a'
  · subst a'
    rw [blockDiagonal'_apply_eq] at hn
    by_cases hk : k = k'
    · subst k'
      rw [blockDiagonal'_apply_eq] at hn
      by_cases hz : z = z'
      · subst z'
        rfl
      · exact (hn (blockDiagonal'_apply_ne _ _ _ hz)).elim
    · exact (hn (blockDiagonal'_apply_ne _ _ _ hk)).elim
  · exact (hn (blockDiagonal'_apply_ne _ _ _ ha)).elim

theorem good_pass (ψ : Words (Source M r d h w)) (y : Upper M r d)
    (hne : act (upperEncoder M r d t) (preGood M w r d h v t ψ) y ≠ 0) :
    len y ≤ d*v := by
  by_contra hi
  apply hne
  rw [act_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hn : upperEncoder M r d t y i = 0
  · rw [hn,zero_mul]
  · have hz : preGood M w r d h v t ψ i = 0 := by
      by_contra he
      exact hi ((preserves_len hn).trans_le (length_test ψ i he).2)
    rw [hz,mul_zero]

def spill (M r d h w v : ℕ) (t : ℝ) :=
  act (AppendInsert.project (fun i => d*v < len i) (upperWords M w r d h t))

theorem spill_le (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :
    ‖spill M r d h w v t ψ‖ ≤
      ‖act (upperWords M w r d h t) ψ -
        act (upperEncoder M r d t) (preGood M w r d h v t ψ)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro y _
  rw [spill,project_at,PiLp.sub_apply]
  split
  · rename_i hi
    have hz : act (upperEncoder M r d t) (preGood M w r d h v t ψ) y = 0 := by
      by_contra hn
      exact hi.not_ge (good_pass ψ y hn)
    rw [hz,sub_zero]
  · rw [norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

/-- Uniform bound on the norm, not just the probability, of the bypassed branch. -/
theorem spill_bound (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r + 2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    ‖spill M r (2*Δ) h w (cutoff M (r+2*Δ) w) (parameter L Δ) ψ‖ ≤
      Real.exp (-A*L) * ‖ψ‖ := by
  have hq := word_error (parameter_gt hL hΔ) hΔ hu hs ψ
  refine (spill_le _ _ ψ).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans
    (hq.trans ?_))
  exact mul_le_mul_of_nonneg_right
    ((accuracy hL hΔ (by omega : Δ ≤ M)).trans (exponential hL hC hA)) (norm_nonneg _)

end FourierSchur.RowRecursion

end
end

-- Half Frames
section

/-! # Algorithm 5.3. Returning the occupied words to the two tagged word registers -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.HalfFrames
open Model BitCircuit RoutingCircuit NandCompiler
open HalfRoute (Ix)
open GateBounds (bits)

variable {M d b : ℕ}

def plain (z : Ix M d) : InitPacking.Out M d := ⟨z.1,Sum.inl z.2⟩

def compact (hd : 2 ≤ d) (z : Ix M d) := InitFlatten.frame hd (plain z)

theorem forward (M : ℕ) (hd : 2 ≤ d) :
    From (@compact M d hd) (HalfRoute.data hd) 0 := by
  have h := From.self (@compact M d hd)
  exact (h.fst.pair h.snd.fst).pair (h.fst.pair h.snd.snd.fst)

theorem backward (M : ℕ) (hd : 2 ≤ d) :
    From (@HalfRoute.data M d hd) (compact hd) 2 := by
  have h := From.self (@HalfRoute.data M d hd)
  have hc := SchurFront.from_const (@HalfRoute.data M d hd)
    (false,(fun _ => 0 : CosetRoute.V M))
  exact h.fst.fst.pair (h.fst.snd.pair (h.snd.snd.pair hc))

def fee (M d : ℕ) := 192*(0+2) +
  3*(width (InitFlatten.Output M d) + width (HalfRoute.Layout M d))

theorem route (M : ℕ) (hd : 2 ≤ d) :
    Reach (fun z => ket (InitFlatten.encoding M d hd (plain z)))
      (fun z => ket (HalfRoute.enc M d hd z)) (fee M d) :=
  Reach.of_from (forward M hd) (backward M hd)

theorem charge (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    fee M d ≤ 100000*M*(b+1) := by
  have h₁ : bits d ≤ b := Nat.clog_le_of_le_pow (by omega)
  have h₂ : bits (M+1) ≤ b := Nat.clog_le_of_le_pow (by omega)
  have h₃ := Nat.mul_le_mul_left M h₁
  have h₄ := Nat.mul_le_mul_left M h₂
  have h₅ : bits (M+1) ≤ M*bits (M+1) := Nat.le_mul_of_pos_left _ (by omega)
  have h₆ := CosetFrame.source_width M
  have hx : width (InitFlatten.Output M d) =
      bits (M+1)+(M*bits d+(M*bits d+(1+CosetCode.m M))) := InitFlatten.pack_width M d
  have hw : width (HalfRoute.Side M d) = bits (M+1)+M*bits d := by
    rw [width_product,width_function,Fintype.card_fin]
    rfl
  rw [fee,hx,width_product,hw]
  nlinarith only [hm,h₃,h₄,h₅,h₆,Nat.zero_le (M*bits d)]

theorem clear (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    Reach (fun z => ket (InitMasks.enc M d hd (plain z)))
      (fun z => ket (HalfRoute.enc M d hd z)) (200000*M*(b+1)) := by
  refine (((InitMasks.add M hd).symm.reindex plain).trans (route M hd)).mono ?_
  have h := Nat.add_le_add (InitMasks.charge hm hd hb) (charge hm hd hb)
  exact h.trans_eq (by ring)

end FourierSchur.HalfFrames

end
end

-- Init Launch
section

/-! # Lemma 5.3. Initial physical state in the common labels of all halving steps -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.InitLaunch
open InitPromise InitSchedule InitCapacity

variable {M r v d B : ℕ} {L A C : ℝ}

abbrev Domain (M r v : ℕ) := {x : InitLayout.Input M // support r v x}

def prepared (hd : 2 ≤ d) (hr : r ≤ d) (x : Domain M r v) : InitCompiled.state M d :=
  InitCompiled.embed hd (InitPromise.clean M hr *ᵥ coeff r x.val)

theorem identity (hd : 2 ≤ d) (hr : r ≤ d) (x : Domain M r v) :
    InitCompiled.desired hd x.val = prepared hd hr x := by
  rw [InitCompiled.desired,prepared,coefficients x.property hr]

theorem launch (hm : 2 ≤ M) (hr : 0 < r) (hrm : r ≤ M) (hb : 0 < B)
    (hL : 1 ≤ L) (hA : 0 ≤ A) (hC : 0 ≤ C) (hu : (M:ℝ) ≤ Real.exp (C*L)) (v : ℕ) :
    let d := r + Encoding.up r B
    let q := precision A L
    ∃ J : ℕ, (∀ j < J, ¬ fits M q (size d j)) ∧ fits M q (size d J) ∧
      (J:ℝ) ≤ factor A C * L ∧ ∃ hd : M ≤ size d J, ∃ c : ℕ,
      (c:ℝ) ≤ 10^53 * M * (factor A C * L)^20 ∧
      Close (fun x : Domain M r v => InitWires.src x.val)
        (prepared (hm.trans hd) (hrm.trans hd)) c (Real.exp (-A*L)/2) := by
  intro d q
  obtain ⟨J,h₁,h₂,h₃,hd,c,hc,he⟩ := InitCompiled.first_stage hm hr hrm hb hL hA hC hu
  refine ⟨J,h₁,h₂,h₃,hd,c,hc,?_⟩
  have e : (fun x : Domain M r v => InitCompiled.desired (hm.trans hd) x.val) =
      prepared (hm.trans hd) (hrm.trans hd) :=
    funext (identity (hm.trans hd) (hrm.trans hd))
  rw [← e]
  exact he.reindex (fun x : Domain M r v => x.val)

end FourierSchur.InitLaunch

end
end

-- Query Narrow Script
section

/-! The entire signed interpolation script satisfies the forward
tableau-column promise, pointwise in each retained control. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section
open scoped Classical
namespace FourierSchur.QueryNarrow
open QuerySegmentsFlags PhaseLogCalls PhaseLogResult QuerySegmentsTargets
open TwoGroupsCoherent Tableaux
variable {X J : Type} {k d w : ℕ} [Nonempty (Fin d)]

theorem append (h : J → ℝ) (l r : List Query) (f : X → J → U k d) :
    evolve h k d (l++r) f = evolve h k d r (evolve h k d l f) ∧
    (Ready h (family k d) (domain w) (l++r) f ↔
      Ready h (family k d) (domain w) l f ∧
      Ready h (family k d) (domain w) r (evolve h k d l f)) := by
  induction l generalizing f with
  | nil => exact ⟨rfl,by rw [List.nil_append,Ready,evolve,true_and]⟩
  | cons q l ih =>
    rw [List.cons_append,evolve,evolve,Ready,Ready]
    exact ⟨(ih _).1,by rw [(ih _).2,and_assoc]⟩

def Through (w : ℕ) (h : J → ℝ) (l : List Query) (X : Type) (k d : ℕ)
    [Nonempty (Fin d)] : Prop :=
  ∀ f : X → J → U k d, OnBasis w f →
    Ready h (family k d) (domain w) l f ∧ OnBasis w (evolve h k d l f)

theorem series_safe {h : J → ℝ} (g : ℕ → List Query) (n : ℕ)
    (hg : ∀ i, Through w h (g i) X k d) : Through w h (series g n) X k d := by
  induction n with
  | zero =>
    intro f hf
    exact ⟨trivial,hf⟩
  | succ n ih =>
    intro f hf
    obtain ⟨hr,he⟩ := ih f hf
    obtain ⟨hs,ht⟩ := hg n _ he
    have hh := append (w:=w) h (series g n) (g n) f
    exact ⟨hh.2.mpr ⟨hr,hs⟩,by rw [series,hh.1];exact ht⟩

theorem script_ready (h : J → ℝ) (hh : ∀ j, h j ∈ Set.Icc (-1:ℝ) 0)
    {t : ℕ → ℝ} (ht : ∀ i, t i ∈ Set.Icc (-1:ℝ) 0) (m p : ℕ)
    {f : X → J → U k d} (hf : OnBasis w f) :
    Ready h (family k d) (domain w) (script t m p) f := by
  have e : Through w h (series (fun i => segment (t i) (t (i+1)) p) m) X k d := by
    apply series_safe
    intro i
    apply series_safe
    intro j a ha
    have hq := node_mem (ht i) (ht (i+1)) p (j+1)
    exact ⟨pair_ready h hh j hq ha,pair_end h hh j hq ha⟩
  obtain ⟨hr,he⟩ := e f hf
  unfold script
  exact (append (w:=w) h _ _ f).2.mpr ⟨hr,he,trivial⟩

theorem all_queries (h : J → ℝ) (hh : ∀ j, h j ∈ Set.Icc (-1:ℝ) 0)
    (n p : ℕ) (x : X → Coeff J k d)
    (hx : ∀ b j a, w < width a.1.val → x b j a = 0) :
    Ready h (family k d) (domain w) (PhaseLogResult.program n p (-1))
      (fun b => data (fun _ => 0) (x b)) := by
  apply script_ready h hh (cut_interval (by norm_num : (-1:ℝ) ≤ 0) n)
  intro b j
  exact ⟨x b j,hx b j,fun _ => rfl⟩

end FourierSchur.QueryNarrow

end
end

-- Query Narrow Used
section

/-! Under the row alignment condition a parent is protected against every
entry in its row. The bound then descends to all of its children. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.QueryNarrow
open Finset QuerySegmentsParents QuerySegmentsTemplate QuerySegmentsStatic
open QueryCutLevel QueryCut QuerySegmentsAncestry QueryFlow MixedConnection
variable {S : Type} [Fintype S] [DecidableEq S] {n d w : ℕ} {e : Fin n ≃ S}
  {o : S → Bool} {A B : Finset S} {xs ys : Row S d}

def Used (xs : Row S d) (A : Finset S) : Prop :=
  ∃ z ∈ xs, A = z.1.A ∨ A = z.1.B

theorem used_iff : Used xs A ↔ ∃ a : Parent (lhs xs) (rhs xs), a.val = A := by
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
    rcases h with h|h
    · exact ⟨QuerySegmentsParents.left _ _ i,h.symm⟩
    · exact ⟨QuerySegmentsParents.right _ _ i,h.symm⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨i,h⟩ := member _ _ a
    exact ⟨_,List.get_mem _ i,h⟩

theorem solid (hx : Regular o xs) (ha : Used xs A) : Solid o A := by
  obtain ⟨z,hz,h⟩ := ha
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
  rcases h with rfl|rfl
  · exact (hx.solid i).1
  · exact (hx.solid i).2

theorem separate (e : Fin n ≃ S) (hx : Regular o xs) (ha : Used xs A) (hb : Used xs B) :
    A = B ∨ Disjoint A B := by
  obtain ⟨a,rfl⟩ := used_iff.mp ha
  obtain ⟨b,rfl⟩ := used_iff.mp hb
  by_cases h : a = b
  · exact .inl (congrArg Subtype.val h)
  have hu := QuerySegmentsParents.unique (lhs xs) (rhs xs) e
  exact .inr ((disjoint_map _).mp (hu hx.pulse.1 hx.aligned a b h))

theorem safe_self (e : Fin n ≃ S) (hx : Regular o xs) (hb : Used xs B) : ∀ z ∈ xs, Safe o B z := by
  intro z hz A ha
  exact ⟨solid hx ⟨z,hz,ha⟩,separate e hx hb ⟨z,hz,ha⟩⟩

theorem descendant (ha : B ⊆ A) {v : Space S (Fin d)} (hv : v ∈ localWord e A d w) :
    v ∈ localWord e B d w := by
  obtain ⟨u,hu,rfl⟩ := hv
  apply (image_iff e).mpr
  exact QuerySegmentsWidth.child (Finset.map_subset_map.mpr ha) hu

theorem follows (hy : ∀ g ∈ xs, ∀ z ∈ ys, Covers g z) (hb : Used ys B)
    (ha : Used xs A) : Refines A B := by
  obtain ⟨z,hz,hb⟩ := hb
  obtain ⟨g,hg,ha⟩ := ha
  exact hy g hg z hz A ha B hb

end FourierSchur.QueryNarrow

end
end

-- Query Segments Complete
section

/-! # The gate and digit counts for a controlled query to the full operator S -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.QuerySegmentsLayer
open QuerySegmentsRows QueryPulseThreshold QuerySegmentsBank QueryPulse
open QueryPhysical PrefixCoordinates Model
open TwoGroupsCoherent (family)

variable {J X : Type} [Fintype J] [Nonempty J] {n k d w L r M D G R t : ℕ}
  [Nonempty (Fin d)] {A C δ : ℝ} {lib : Library}
  (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

theorem query (hA : 0 ≤ A) (hC : 1 ≤ C) (hL : threshold (A+6) C r ≤ L)
    (hk : 0 < k) (hkM : k ≤ M) (hM : (M:ℝ) ≤ Real.exp (C*L)) (hMD : M ≤ D^2)
    (hw : w ≤ D) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (h : J → ℝ) (hh : ∀ j, -1 ≤ h j ∧ h j ≤ 0 ∧ D * |h j| ≤ (L:ℝ)^r)
    (hB : Bank lib (callBits L (A+6) C r) M d D G R δ)
    (hδ : δ ≤ Real.exp (-callExponent (A+6) C r * L)) (ht : 2 ≤ t)
    (hG : G ≤ L^t) (hR : R ≤ L^t) :
    ∃ ys : List (Layer J k d w (QuerySegmentsLayer.bits L 2 r (A+6) (C+1))),
      ys.length ≤ L^6 ∧ (∀ y ∈ ys, Allowed D y.s) ∧
      (∀ y ∈ ys, Valid P X L 2 r (A+6) (C+1) y) ∧
      (∀ j, total ys j = op k d (family k d (h j))) ∧
      ∀ {b f : ℕ}, b ≤ L^t → f ≤ M*L^t →
        (∀ y ∈ ys, Wired P X (callBits L (A+6) C r) M D b f y) →
        ∀ v : X → J → Full k d, (∀ x, ‖pack P (v x)‖ ≤ 1) → (k ≤ w ∨ Width ys v) →
          TwoWay (fun x => pack P (v x))
            (fun x => pack P (fun j => op k d (family k d (h j)) (v x j)))
            (M * L^(pulseDegree (A+6) C r + 4*t + 18)) (Real.exp (-A*L)) := by
  have hk' := (Nat.cast_le.mpr hkM).trans hM
  have hd' := (Nat.cast_le.mpr hB.scale).trans hD
  have h₁ : (1:ℝ) ≤ D := by exact_mod_cast hB.letters.trans_le hB.scale
  have hd (j : J) := QueryPulseThreshold.data (k := k) (d := d) (w := w)
    (by linarith : 1 ≤ A+6) hC hL h₁
    (by exact_mod_cast hkM.trans hMD)
    (Nat.cast_le.mpr hB.scale) (Nat.cast_le.mpr hw)
    hD hk' (hh j).1 (hh j).2.1 (hh j).2.2
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hp := precision hL hM hd' (hB.letters.trans_le hB.scale) hδ
  obtain ⟨ys,hn,ha,hv,he,hr⟩ := controlled (X := X) P hk h (fun j => (hd j).1) (hd j₀).2 hB hp
  refine ⟨ys,hn.trans (QuerySegmentsBudget.rounds_bound hL hk' hd'),ha,hv,he,?_⟩
  intro b f hb hf hi v hv' hw'
  have hh' := hw'.elim (fun h => QuerySegmentsWidth.allowed_width h ha v) id
  exact QuerySegmentsBudget.bill hL hk' hd' hM ht hb hG hR hf (hr hi v hv' hh')

end FourierSchur.QuerySegmentsLayer

end
end

-- Interaction Layer Price Family
section

/-! Billed layer sequences, before and after transport through the shared
phase register. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.InteractionLayerPrice.Pulses
open QuerySegmentsLayer
open PrefixCoordinates QuerySegmentsFlow QuerySegmentsRotation QuerySegmentsRows
open QuerySegmentsBank QuerySegments QueryPulse QueryPhysical QueryFlow ElementaryFixed Model
open TwoGroupsCoherent (family)
open QuerySegmentsControl

variable {J X : Type} {n k d w L p r a M D G R b f m : ℕ} {δ A C : ℝ}
  {lib : Library}

variable [Fintype J] [Nonempty J] (P : PiLp 2 (fun _ : J => Full k d) →ₗᵢ[ℂ] Model.Space n)

omit [Nonempty J] in
theorem sequence (hB : Bank lib a M d D G R δ)
    (hh : accuracy a M d D δ ≤ tolerance L p r A C)
    {ys : List (Layer J k d w (bits L p r A C))}
    (hy : ∀ y ∈ ys, Checked P X L p r A C y)
    (hu : ∀ y ∈ ys, Wired P X a M D b f y) (v : X → J → Full k d)
    (hv : ∀ x, ‖pack P (v x)‖ ≤ 1) (hw : Width ys v) :
    Paid lib (fun x => pack P (v x))
      (fun x => pack P (fun j => total ys j (v x j)))
      (ys.length * tally L p r A C M b G 0 f)
      (ys.length * (L^exponent p r A C * (capBill M*G))) (peak M D G) (ys.length * Real.exp (-A*L)) := by
  induction ys generalizing v with
  | nil => simpa [total] using! (Paid.ordinary (lib:=lib) (H:=peak M D G) (Reach.refl (fun x => pack P (v x))).close)
  | cons y ys ih =>
    rw [Width] at hw
    have h₁ := (hy y (by simp)).2 hB hh (hu y (by simp)) v hv hw.1
    have h₂ := ih (fun z hz => hy z (List.mem_cons_of_mem _ hz))
      (fun z hz => hu z (List.mem_cons_of_mem _ hz)) (step y v)
      (fun x => (step_norm P y v x).trans_le (hv x)) hw.2
    have he (j : J) : total (y :: ys) j = total ys j * y.T j := by simp [total]
    simp only [he,mul_apply_eq_comp,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    rw [Nat.add_comm,Nat.add_comm (ys.length * (L^exponent p r A C * (capBill M*G))),add_comm ((ys.length:ℝ)*_)]
    exact h₁.trans h₂

theorem prepare [Nonempty (Fin d)] (hk : 0 < k) (hd : 0 < d) (hD : 0 < D)
    (h : J → ℝ) (hh : ∀ j, Data (2*k) d w L p r C (D:ℝ) (A+1) (h j))
    (hc : Capacity k L p) :
    ∃ ys : List (Layer J k d w (bits L p r A C)),
      ys.length ≤ rounds k d ∧ (∀ y ∈ ys, Allowed D y.s) ∧
      (∀ y ∈ ys, Checked P X L p r A C y) ∧
      ∀ j, total ys j = op k d (family k d (h j)) := by
  obtain ⟨ss,hn,ha,hs⟩ := family_rows hk hd (show (0:ℝ) < D by exact_mod_cast hD)
  obtain ⟨ts,ht,he⟩ := bundle ss (Works w L p r (A+1) C)
    (fun j => op k d (family k d (h j))) (fun j => hs (hh j) hc)
  obtain ⟨j₀⟩ := ‹Nonempty J›
  obtain ⟨ys,hy,hz,hv⟩ := QuerySegmentsControl.assemble Layer.s Layer.T (Checked P X L p r A C)
    (realize P (hh j₀).params.long) ht
  refine ⟨ys,?_,?_,hv,?_⟩
  · rw [← List.length_map (f := Layer.s),hy]
    exact hn
  · intro y h
    apply ha
    rw [← hy]
    exact List.mem_map_of_mem h
  · intro j
    specialize he j
    rw [← hz,List.map_map] at he
    exact he

end FourierSchur.InteractionLayerPrice.Pulses

end
end

-- Interaction Layer Evolve
section

/-! A physical slot in a capacity bucket. Active positions name actual sites,
the others are padded. The alphabet injection can start at any offset. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open QueryCapacityPack (Sector)
open Tableaux (Word)
open Finset MixedConnection
structure Chart (S : Type) (n d j : ℕ) where
  active : Finset (Fin n)
  axis : ↥active ↪ S
  alphabet : Fin j ↪ Fin d
  base : S → Fin d
  blank : Fin j

namespace Chart
variable {S : Type} {n d j : ℕ} (c : Chart S n d j)

def restore (w : Word n j) : S → Fin d :=
  Function.extend c.axis (fun a => c.alphabet (w a.val)) c.base

def Padded (w : Word n j) : Prop := ∀ i ∉ c.active, w i = c.blank

theorem at_axis (w : Word n j) (a : ↥c.active) :
    c.restore w (c.axis a) = c.alphabet (w a.val) :=
  c.axis.injective.extend_apply _ _ a

theorem away (w : Word n j) {s : S} (h : s ∉ Set.range c.axis) :
    c.restore w s = c.base s := Function.extend_apply' _ _ _ h

theorem padded_update (w : Word n j) (a : ↥c.active) (u : Fin j) :
    c.Padded (Function.update w a.val u) ↔ c.Padded w := by
  have e (i : Fin n) (h : i ∉ c.active) : Function.update w a.val u i = w i :=
    Function.update_of_ne (show i ≠ a.val from fun hi => h (hi.symm ▸ a.property)) _ _
  exact ⟨fun h i hi => (e _ hi).symm.trans (h i hi),fun h i hi => (e _ hi).trans (h i hi)⟩

variable [DecidableEq S]

theorem update (w : Word n j) (a : ↥c.active) (u : Fin j) :
    c.restore (Function.update w a.val u) =
      Function.update (c.restore w) (c.axis a) (c.alphabet u) := by
  funext s
  by_cases h : s ∈ Set.range c.axis
  · obtain ⟨b,rfl⟩ := h
    rw [at_axis]
    by_cases e : b = a
    · subst b
      rw [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne (show b.val ≠ a.val from fun he => e (Subtype.ext he)),
        Function.update_of_ne (c.axis.injective.ne e),at_axis]
  · rw [Function.update_of_ne (show s ≠ c.axis a from fun he => h ⟨a,he.symm⟩),
      away c _ h,away c _ h]

structure Side (A : Finset S) (L : Finset (Fin n)) : Prop where
  active : L ⊆ c.active
  image : ∀ a : ↥c.active, a.val ∈ L ↔ c.axis a ∈ A
  cover : ∀ i ∈ A, c.base i ∈ Set.range c.alphabet → i ∈ Set.range c.axis

variable [Fintype S]
abbrev Local (n j : ℕ) := EuclideanSpace ℂ (Word n j)

def restrict : Sector S d →ₗ[ℂ] Local n j where
  toFun v := WithLp.toLp 2 fun w => if c.Padded w then v (c.restore w) else 0
  map_add' v u := by
    apply PiLp.ext
    intro w
    simp only [PiLp.add_apply]
    split <;> simp
  map_smul' a v := by
    apply PiLp.ext
    intro w
    simp only [PiLp.smul_apply,RingHom.id_apply]
    split <;> simp

def slice : Sector S d →L[ℂ] Local n j := c.restrict.toContinuousLinearMap

theorem slice_apply (v : Sector S d) (w : Word n j) :
    c.slice v w = if c.Padded w then v (c.restore w) else 0 := rfl

theorem read_letter (a : ↥c.active) (u v : Fin j) (x : Sector S d) :
    c.slice (letter (c.axis a) (c.alphabet u) (c.alphabet v) x) =
      letter a.val u v (c.slice x) := by
  apply PiLp.ext
  intro w
  simp only [slice_apply,letter_apply,at_axis,c.alphabet.injective.eq_iff,
    padded_update,update]
  split_ifs <;> rfl

theorem miss (s : S) (hs : s ∉ Set.range c.axis) (h : c.base s ∉ Set.range c.alphabet)
    (u v : Fin j) (x : Sector S d) :
    c.slice (letter s (c.alphabet u) (c.alphabet v) x) = 0 := by
  apply PiLp.ext
  intro w
  rw [slice_apply,letter_apply,away c w hs,
    if_neg (show c.base s ≠ c.alphabet u from fun he => h ⟨u,he.symm⟩)]
  simp

end Chart
end FourierSchur.InteractionLayerEvolve

end
end

-- Interaction Layer Wire Phase
section

/-! Exact complex phases on arbitrary coherent input amplitudes. The
turn on the full Hilbert space is compiled into a product of one-bit
phases applied to reversible site predicates. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerWire
open PrefixCoordinates (Sites)
open QueryCutLevelRows (Cuts Strip)
open QueryCutLevel (Level)
open QuerySegmentsLayer (Full)
open ModeDecomposition (rotation)
variable {k d n t : ℕ} {J X : Type} {xs : List (Strip k d)}

theorem phase_apply (hx : Cuts xs) (hl : Level n xs)
    (θ : ℝ) (v : Full k d) (x : Sites k → Fin d) :
    rotation (field xs) θ v x = (∏ s, site xs n θ s x) * v x := by
  let π := PiLp.proj 2 (𝕜:=ℂ) (fun _ : Sites k → Fin d => ℂ) x
  let z := (θ:ℂ) * Complex.I
  have h (u : Full k d) : π ((z • field xs) u) = z * (charge xs x : ℂ) * π u := by
    rw [_root_.smul_apply,map_smul]
    change z * field xs u x = _ * u x
    rw [field_apply]
    exact (mul_assoc z (charge xs x : ℂ) (u x)).symm
  refine (coordinate _ _ _ h v).trans ?_
  rw [charge_spec hx hl,Int.cast_sum,Finset.mul_sum,Complex.exp_sum]
  refine congrArg (· * v x) (Finset.prod_congr rfl fun s _ => ?_)
  cases hs : s.1 <;> cases hf : flag xs n s (x s) <;>
    simp [site,hs,hf,z,polarity,Transport.cis]

theorem phase [Fintype J] (e : Fin (2*k) ≃ Sites k) {τ : J → Model.Bits t}
    (hτ : Function.Injective τ) (hx : Cuts xs) (θ : ℝ) (v : X → J → Full k d) :
    Reach (fun x => QueryCapacityPack.embed d e hτ (WithLp.toLp 2 (v x)))
      (fun x => QueryCapacityPack.embed d e hτ (WithLp.toLp 2 (fun j => rotation (field xs) θ (v x j))))
      (phaseFee k d) := by
  obtain ⟨n,hn,hl⟩ := hx.2.1
  obtain ⟨u,hu,c,hc,he⟩ := (phase_basis e τ xs hn θ).extract
  refine Reach.of_circuit c hu hc ?_
  intro x
  let a := fun i : J × (Sites k → Fin d) => NandCompiler.ket (QueryCapacityPack.label e τ i)
  change Model.run c (Model.clean _ u (∑ i : J × (Sites k → Fin d), v x i.1 i.2 • a i)) =
    Model.clean _ u (∑ i : J × (Sites k → Fin d), rotation (field xs) θ (v x i.1) i.2 • a i)
  simp only [a,map_sum,map_smul,he,phase_apply hx hl,smul_smul,mul_comm]

end FourierSchur.InteractionLayerWire

end
end

-- Interaction Layer Share Slots
section

/-! A fixed physical placement per occurrence. The live words, masks, times
and dormant occurrences can all vary with the coherent length. This
module builds one shared schedule and one paid circuit for those runs. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerShare
open Model Control QueryPhysical QueryCapacity
open NandCompiler (zeros ket)
open InteractionLayerLayout (sectionAt act section_ideal idle_ideal wires_le)
open InteractionLayerPrice (Paid peak assemble)
open QuerySegmentsBank (Bank)
open ElementaryFixed (quant)
variable {n p K j D M d G R : ℕ} {X : Type} {δ : ℝ} {lib : Library}

structure Slot (p n : ℕ) where
  size : ℕ × ℕ
  rest : ℕ
  wires : Model.Layout n (wiresCount p size.1 size.2) rest

def atSlot (D : ℕ) (s : Slot p n) (u v : Space n) :=
  ∀ z, idealStep p s.size.1 s.size.2 D (split s.wires u z) (split s.wires v z)

theorem blank_at (D : ℕ) (s : Slot p n) (hj : 0 < s.size.2) (a : ℂ) :
    atSlot D s (a • ket (zeros n)) (a • ket (zeros n)) :=
  blank s.wires D hj a

/-- An inactive fiber may have an arbitrary amplitude. The two live
masks and even their common pulse time can depend on the spectator. -/
theorem masked_at {u v : Space n} (s : Slot p n) (hj : 0 < s.size.2)
    (h : ∀ z, (∃ a : ℂ, split s.wires u z = a • ket (zeros _) ∧
        split s.wires v z = a • ket (zeros _)) ∨
      (∃ (c : Controls p s.size.1) (w : Words s.size.1 s.size.2) (t : ℝ),
        |t| ≤ 1 ∧ quant p t = c.1 ∧
        (fits D (left c) w ∧ fits D (right c) w) ∧
        split s.wires u z = state (sectionAt c w) ∧
        split s.wires v z = state (sectionAt c (act D c t w)))) : atSlot D s u v := by
  intro z
  rcases h z with ⟨a,ha,hb⟩ | ⟨c,w,t,ht,hq,hf,ha,hb⟩
  · rw [ha,hb]
    exact idle_ideal _ _ _ hj a
  · rw [ha,hb]
    exact section_ideal c w t ht hq hf

def Runs (D : ℕ) : List (Slot p n) → Space n → Space n → Prop
  | [], u, v => u = v
  | s :: l, u, v => ∃ m, atSlot D s u m ∧ Runs D l m v

theorem runs_schedule {l : List (Slot p n)} {u v : X → Space n} (h : ∀ i, Runs D l (u i) (v i)) :
    Schedule p D (l.map Slot.size) u v := by
  induction l generalizing u with
  | nil => exact funext h
  | cons s l ih =>
    simp only [Runs] at h
    choose w hw hl using h
    exact ⟨w,⟨s.rest,s.wires,hw⟩,ih hl⟩

theorem of_schedule {l : List (ℕ × ℕ)} {u v : X → Space n}
    (h : Schedule p D l u v) :
    ∃ a : List (Slot p n), a.map Slot.size = l ∧ ∀ i, Runs D a (u i) (v i) := by
  induction l generalizing u with
  | nil =>
    change u = v at h
    exact ⟨[],rfl,fun i => congrFun h i⟩
  | cons s l ih =>
    obtain ⟨w,⟨b,e,hb⟩,hl⟩ := h
    obtain ⟨a,ha,hw⟩ := ih hl
    exact ⟨⟨s,b,e⟩::a,by rw [List.map_cons,ha],fun i => ⟨w i,hb i,hw i⟩⟩

theorem positions (p : ℕ) {l : List (ℕ × ℕ)} (hs : Suitable M d l) :
    ∃ a : List (Slot p (wiresCount p M d)), a.map Slot.size = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons s l ih =>
    obtain ⟨a,ha⟩ := ih (fun K j hj => hs K j (List.mem_cons_of_mem _ hj))
    obtain ⟨_,hk,_,hj⟩ := hs s.1 s.2 List.mem_cons_self
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (wires_le p hk hj)
    let e : Model.Layout (wiresCount p M d) (wiresCount p s.1 s.2) b :=
      (flat _ b).trans (finCongr hb.symm)
    exact ⟨⟨s,b,e⟩::a,by rw [List.map_cons,ha]⟩

theorem request_sizes (hM : 0 < M) {sizes : Finset ℕ}
    (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d) : Suitable M d (requests M sizes) := by
  intro K j h
  obtain ⟨hK,hj'⟩ := requests_mem h
  exact ⟨bucket_pos hM hK,(bucket_spec hK).1,hj j hj'⟩

theorem run_paid (hB : Bank lib p M d D G R δ) {l : List (ℕ × ℕ)} (a : X → ℂ)
    {u v : X × Positive M → Space n} (hs : Suitable M d l) (hz : Schedule p D l u v)
    (hx : ∀ i, ‖collect a u i‖ ≤ 1) :
    Paid lib (collect a u) (collect a v) (work l*G) (work l*G) (peak M D G)
      (l.length * (δ + roundoff p M d D)) :=
  assemble hB hs (collect_schedule a (fun q hq => (hs q.1 q.2 hq).2.2.1) hz) hx

theorem shared_bank (hB : Bank lib p M d D G R δ) (a : X → ℂ)
    {sizes : Finset ℕ} (hs : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ d)
    {l : List (Slot p n)} (hl : l.map Slot.size = requests M sizes)
    {u v : X × Positive M → Space n}
    (h : ∀ (k : Positive M) (i : X), Runs D l (u (i,k)) (v (i,k)))
    (hx : ∀ i, ‖collect a u i‖ ≤ 1) :
    Paid lib (collect a u) (collect a v) (capBill M*G) (capBill M*G)
      (peak M D G) (accuracy p M d D δ) := by
  have hz := runs_schedule (u:=u) (v:=v) (fun i => h i.2 i.1)
  rw [hl] at hz
  have hp := request_sizes hB.sites hj
  have hb := requests_bill M hs
  have hg := Nat.mul_le_mul_right G hb
  have hh := hB.tolerance
  exact (run_paid hB a hp hz hx).mono hg hg le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((count_le _ hp).trans hb))
      (by unfold roundoff; positivity))

end FourierSchur.InteractionLayerShare

end
end

-- Small Capacity All
section

/-! Run one guarded block for each length. A telescoping estimate
works without any assumption on the rejected sectors of the oracle. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.SmallCapacity
open Model SmallCycleControl SchurControl
open scoped Classical
variable {X : Type} {n k : ℕ} {g δ : ℝ}

def stage (u v : X → Digit k → Space n) (s : Finset (Digit k)) (x : X) (i : Digit k) :=
  if i ∈ s then v x i else u x i

theorem stages (u v : X → Digit k → Space n)
    (h : ∀ i, Approx (fun x => u x i) (fun x => v x i) g δ)
    (s : Finset (Digit k)) :
    Approx (fun x => store off (u x)) (fun x => store off (stage u v s x))
      (s.card*(fee k+22*g+fee k)) (s.card*δ) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : stage u v ∅ = u := by funext x j; simp [stage]
    rw [e,Finset.card_empty,Nat.cast_zero,zero_mul,zero_mul]
    exact Approx.refl _
  | @insert i s hi ih =>
    have e : ∀ b j, j ≠ i → stage u v s b j = stage u v (insert i s) b j := by
      intro b j hj
      simp only [stage,Finset.mem_insert,hj,false_or]
    have a := Approx.select i (stage u v s) (stage u v (insert i s)) e
      (g:=g) (δ:=δ) (by simpa only [stage,hi,if_false,Finset.mem_insert_self,if_true] using h i)
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_mul,one_mul]
    exact ih.trans a

theorem all (u v : X → Digit k → Space n)
    (h : ∀ i, Approx (fun x => u x i) (fun x => v x i) g δ) :
    Approx (fun x => store off (u x)) (fun x => store off (v x))
      (((k:ℝ)+1)*(fee k+22*g+fee k)) (((k:ℝ)+1)*δ) := by
  have p : stage u v Finset.univ = v := by funext x j; simp [stage]
  have e : (Finset.univ : Finset (Digit k)).card = k+1 :=
    Finset.card_univ.trans (Fintype.card_fin _)
  have t := stages u v h Finset.univ
  rw [p,e,Nat.cast_add,Nat.cast_one] at t
  exact t

end FourierSchur.SmallCapacity

end
end

-- Small Convert Digits
section

/-! Iterate the reversible image list update. Each of the at most n
rows uses n polylog(n) gates, including the erasure circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace FourierSchur.SmallConvert
open BitCircuit LabelConversion Tableaux Model NandCompiler
open SmallCycleControl Control GridFlagAux ShuffleLift

theorem row_mono {n m : ℕ} (h : n ≤ m) : rowCost n ≤ rowCost m := by
  have hd : digits n ≤ digits m := Nat.clog_mono_right 2 (Nat.succ_le_succ h)
  unfold rowCost
  gcongr

theorem combine {n s : ℕ} (e :
    Reach (fun g : Perm (n+1) => ket (code (images g)))
      (fun g => ket (SmallDigits.digits (n+1) g)) s) :
    Reach (fun g : Perm (n+2) => ket (code (images g)))
      (fun g => ket (SmallDigits.digits (n+2) g)) (rowCost (n+1)+s) := by
  have h := (e.reindex (fun g : Perm (n+2) => (Errors.removeDigit (n+1) g).2)).left
    (fun g => off (Errors.removeDigit (n+1) g).1)
  simp only [slot_ket,pack_turn] at h
  have r := split_row (Nat.succ_pos n)
  have ep (g : Perm (n+2)) : code (split g) =
      join (off (Errors.removeDigit (n+1) g).1) (code (images (Errors.removeDigit (n+1) g).2)) :=
    GridFlagAux.code_pair _ _
  simp only [ep] at r
  simp only [SmallDigits.digits]
  exact r.trans h

theorem to_digits {n : ℕ} (hn : 0 < n) :
    Reach (fun g : Perm n => ket (code (images g)))
      (fun g => ket (SmallDigits.digits n g)) (n*rowCost n) := by
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl _)
  | succ n ih =>
    cases n with
    | zero =>
      have e : (fun g : Perm 1 => code (images g)) =
          fun g => SmallDigits.digits 1 g := by
        funext g
        exact Subsingleton.elim (α:=Bits 0) _ _
      simp_rw [congrFun e]
      exact (Reach.refl _).mono (Nat.zero_le _)
    | succ n =>
      refine (combine (ih (Nat.succ_pos n))).mono ?_
      rw [Nat.add_comm,← Nat.succ_mul]
      exact Nat.mul_le_mul_left _ (row_mono (Nat.le_succ _))

end FourierSchur.SmallConvert

end
end

-- Small Convert Packet
section

/-! Wire the physical Fourier input (length, image and zero fields)
to a dense array of n images and back. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.SmallConvert
open BitCircuit RoutingCircuit LabelConversion Model
open Tableaux hiding width
open RectWire (Packet)
variable {n : ℕ}

def packet (g : Perm n) : Packet n :=
  ⟨FourierCode.fields (FourierCode.images (n:=n) ⟨Fin.last n,g⟩)⟩

theorem packet_code (g : Perm n) :
    code (packet g) = (FourierCode.code n).input ⟨Fin.last n,g⟩ := by
  funext p
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m:=n*4+1) (n:=digits n)).surjective p
  refine (SchurCode.pack_bit (fun j => code ((packet g).data j)) a b).trans ?_
  rw [LabelConversion.code_fin]
  symm
  apply FourierCode.at_bit
  change b.val + digits n*a.val = _
  rw [Nat.mul_comm]
  rfl

theorem entry (g : Perm n) (i : Fin n) (j : Fin 4) :
    (packet g).data (finProdFinEquiv (i,j)).succ =
      if j = 0 then (g i).castSucc else 0 := by
  apply Fin.ext
  have h := FourierCode.record (FourierCode.images (n:=n) ⟨Fin.last n,g⟩) i j i.isLt
  by_cases hj : j = 0
  · rw [if_pos hj]
    simp only [FourierCode.images,if_pos hj] at h
    exact h
  · rw [if_neg hj]
    simp only [FourierCode.images,if_neg hj] at h
    exact h

theorem unpack (hn : 0 < n) :
    From (@packet n) images (n*(7*Nat.clog 2 n+9)) := by
  have a := (From.self (@packet n)).map (unpack_cost_zero _ _)
  apply From.tab
  intro i
  have h := (a.get (finProdFinEquiv (i,(0:Fin 4))).succ).map (SmallGrowth.crop_cost hn)
  simp only [Nat.zero_add,entry,ite_true,SmallGrowth.crop_old] at h
  exact h

theorem repack (n : ℕ) :
    From (@images n) packet ((n*4+1)*(digits n*2+2)) := by
  suffices h : From (@images n) (fun g => (packet g).data) ((n*4+1)*(digits n*2+2))
    from h.map (pack_cost_zero _ _)
  have c (x : Fin (n+1)) : From (@images n) (fun _ => x) (digits n*2+2) :=
    ⟨_,(HasCost.const _ x).mono (Nat.le_add_left _ _),fun _ => rfl⟩
  apply From.tab
  intro i
  cases i using Fin.cases with
  | zero => exact c (Fin.last n)
  | succ j =>
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective j
    by_cases hb : b = 0
    · simp only [entry,if_pos hb]
      exact (((From.self (@images n)).get a).map (SmallGrowth.enlarge n)).weaken (by omega)
    · simp only [entry,if_neg hb]
      exact c 0

end FourierSchur.SmallConvert

end
end

-- Small Growth Dual
section

/-! A common reversible circuit for both directions of table access. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
noncomputable section
namespace FourierSchur.SmallGrowth
open SmallCornersBits BitCircuit SmallBatch
open SmallValid (Label)
variable {k H : ℕ} {B C : Type} [Encoding B] [Encoding C]

def viaSpace (k : ℕ) (B : Type) [Encoding B] (H : ℕ) :=
  width (Data k × B) + (max (width (Label k) + tableSpace k) 0 + 16*H)
def viaCost (k : ℕ) (B C : Type) [Encoding B] [Encoding C] (H : ℕ) :=
  2*((2*width (Label k)+tableCost k)+width B)+(192*H+width C)

theorem via_table (hk : 0 < k) {f : Data k × B → C} (h : HasCost f H) :
    Realizes (fun p : Label k × B => f (table hk p.1,p.2)) (viaSpace k B H)
      (viaCost k B C H) := by
  have h₁ := (of_cost (HasCost.fst (Label k) B)).comp (table_circuit hk)
  have h₂ := of_cost (HasCost.snd (Label k) B)
  simp only [Nat.mul_zero,Nat.zero_add] at h₁ h₂
  have result := (h₁.fork h₂).comp (of_cost h)
  unfold viaSpace viaCost
  exact result

def forwardSpace (k : ℕ) := width (Middle k) +
  (max 0 (viaSpace k (Slot k) (fetchPrice k)) + 16*(attachPrice k+attachPrice k))
def forwardCost (k : ℕ) :=
  2*(width (Label k)+viaCost k (Slot k) (CellPos k) (fetchPrice k))+
    (192*(attachPrice k+attachPrice k)+width (Label (k+1)))

theorem forward_circuit (hk : 0 < k) :
    Realizes (growBoth hk) (forwardSpace k) (forwardCost k) := by
  have hh := of_cost (HasCost.fst (Label k) (Slot k))
  simp only [Nat.mul_zero,Nat.zero_add] at hh
  have h := hh.fork (via_table hk (fetch_cost k))
  have result := h.comp (of_cost (attach_cost k))
  unfold forwardSpace forwardCost growBoth
  exact result

def inverseSpace (k : ℕ) := width (Middle k) +
  (16*(cutPrice k+cutPrice k)+max 0 (viaSpace k (CellPos k) (locatePrice k)))
def inverseCost (k : ℕ) :=
  2*(192*(cutPrice k+cutPrice k)+width (Middle k))+
    (width (Label k)+viaCost k (CellPos k) (Slot k) (locatePrice k))

theorem inverse_circuit (hk : 0 < k) :
    Realizes (recover hk) (inverseSpace k) (inverseCost k) := by
  have hh := of_cost (HasCost.fst (Label k) (CellPos k))
  simp only [Nat.mul_zero,Nat.zero_add] at hh
  have h := hh.fork (via_table hk (locate_cost k))
  have g := (both_cost hk).pair (last_cost k)
  simp only [Nat.add_zero] at g
  have result := (of_cost g).comp h
  unfold inverseSpace inverseCost recover
  exact result

end FourierSchur.SmallGrowth

end
end

-- Small Growth Mass
section

/-! Reindex the ideal column over valid growth steps only. The equality
is in the physical bit Hilbert space, including all padded addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 610000
noncomputable section
namespace FourierSchur.SmallGrowth
open Model NandCompiler BitCircuit SmallFourier SmallCornersBits
open Tableaux (FourierLabel Shape)
open SmallColumn (ideal)
open SmallValid (label)
open SmallProbability (prob prob_else prob_up)
open Finset
open scoped Classical
variable {k : ℕ}

theorem valid (x : FourierLabel k) (u : Up x.1) :
    ideal x (address u) = (coefficient x.1 u.val : ℂ) := by
  rw [ideal,address,SmallPrepare.spread_at,prob_up]
  rfl

theorem invalid (x : FourierLabel k) (z : Addr k)
    (hz : ∀ u : Up x.1, z ≠ address u) : ideal x z = 0 := by
  have h : SmallPrepare.spread (prob x.1) z = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ Set.range (up x.1)
    · obtain ⟨u,rfl⟩ := hi
      exact if_neg (Ne.symm (hz u))
    · simp only [prob_else _ _ hi,ite_self]
  simp only [ideal,h,Real.sqrt_zero,Complex.ofReal_zero]

theorem address_injective (s : Shape k) : Function.Injective (address (s:=s)) :=
  fun _ _ h => (up s).injective (Encoding.inj h)

def amplitude (z : FourierLabel k → ℂ) (p : Step k) : ℂ :=
  (coefficient p.1.1 p.2.val : ℂ) * z p.1

theorem expand (z : FourierLabel k → ℂ) :
    intermediate z = ∑ p : Step k, amplitude z p • ket (code (pre p)) := by
  rw [Fintype.sum_sigma,intermediate,COneCoherent.super]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_along (address_injective x.1)]
  · refine sum_congr rfl fun u _ => ?_
    simp only [pre,amplitude,GridFlagAux.code_pair,valid,WithLp.ofLp_toLp]
    rw [mul_comm]
    rfl
  · intro i hi
    rw [invalid x i hi,mul_zero,zero_smul]

theorem assemble (z : FourierLabel k → ℂ) :
    SmallYoung.input (branch z) =
      ∑ p : Step k, amplitude z p • ket (code (post p)) := by
  rw [SmallYoung.input,sum_along (pair_injective k)]
  · simp only [branch_pair,post,amplitude]
  · intro L h
    have he : branch z L = 0 :=
      sum_eq_zero fun p _ => if_neg (Ne.symm (h p))
    rw [he,zero_smul]

end FourierSchur.SmallGrowth

end
end

-- Small Cost Tree
section

/-! The conditional mass tree uses linear space in the number of slots
times a polynomial in precision. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.SmallCost
open ElementarySize BitCircuit
open SmallPrepare (precision digits Scores Addr wide piece wordPrice ratioPrice capacity price)
variable {N L : ℕ}

def word (L : ℕ) :=
  2 + ((2*L+2 + (wide L*2 + 2) + wide L * 3)+16*(wide L+1)^3)
def ratio (L : ℕ) := word L+word L+ElementaryRatio.divCharge (wide L) (12*L+1) +
  CTwoRound.clipCost (wide L) (12*L+1)
def store (L : ℕ) := 2+ratio L+(precision L+1)+L
def tree (L : ℕ) := (L+1)*COneCost.per (store L) L

theorem wide_poly : IsPolynomial wide := (index.add prec_poly).add (const 3)

theorem word_poly : IsPolynomial word := by
  have hu := ((const 2).mul index).add (const 2)
  have hv := ((hu.add ((wide_poly.mul (const 2)).add (const 2))).add
    (wide_poly.mul (const 3)))
  exact (const 2).add (hv.add ((const 16).mul ((wide_poly.add (const 1)).pow 3)))

theorem ratio_poly : IsPolynomial ratio := by
  have h := ((const 12).mul index).add (const 1)
  have hv := (const 100).mul (((wide_poly.add h).add (const 2)).pow 3)
  exact ((word_poly.add word_poly).add (divide_size wide_poly h)).add hv

theorem tree_poly : IsPolynomial tree := by
  have h := (((const 2).add ratio_poly).add (prec_poly.add (const 1))).add index
  exact (index.add (const 1)).mul (COneCost.per_poly h)

theorem scores_width (N L : ℕ) :
    width (Scores N L) = N*(precision L+1) := by
  simp only [Scores,width_function,Fintype.card_fin,width_bitvec]

theorem addr_width (N : ℕ) : width (Addr N) = digits N := by
  change Fintype.card (Fin (digits N)) * 1 = _
  rw [Fintype.card_fin,mul_one]

theorem word_le (hp : 1 ≤ N) (h : digits N ≤ L) : wordPrice N L ≤ N * word L := by
  unfold wordPrice piece word
  rw [Nat.mul_add N 2]
  have ht := Nat.le_mul_of_pos_left 2 hp
  gcongr

theorem ratio_le (hp : 1 ≤ N) (h : digits N ≤ L) : ratioPrice N L ≤ N * ratio L := by
  have hu := Nat.le_mul_of_pos_left (ElementaryRatio.divCharge (wide L) (12*L+1)) hp
  have hv := Nat.le_mul_of_pos_left (CTwoRound.clipCost (wide L) (12*L+1)) hp
  unfold ratioPrice ratio
  linarith only [word_le hp h,hu,hv]

theorem store_le (hp : 1 ≤ N) (h : digits N ≤ L) : capacity N L ≤ N * store L := by
  rw [capacity,scores_width,addr_width,store]
  linarith only [ratio_le hp h,h.trans (Nat.le_mul_of_pos_left L hp),hp]

theorem tree_le (hp : 1 ≤ N) (h : digits N ≤ L) : price N L ≤ N * tree L := by
  have he : COneCost.per (capacity N L) L ≤ N * COneCost.per (store L) L := by
    unfold COneCost.per
    linarith only [store_le hp h,Nat.le_mul_of_pos_left (12*L+2) hp,
      Nat.le_mul_of_pos_left (COneRotation.budget L) hp]
  rw [price,tree,Nat.mul_left_comm N]
  exact Nat.mul_le_mul (Nat.add_le_add_right h _) he

end FourierSchur.SmallCost

end
end

-- Small Erase TM Layer
section

/-! # A.7. Generation of the digit erasure step on the entire tableau bank

The binary header counts all qubits, including two length-(k+1) tableau paths.
The generator never expands k to a unary counter. The only gates act on
the first register. This matters because the number of idle qubits can
be exponential in the input length and in the square root of the gate count.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SmallEraseTM
open Computability Model Model.Generation Control EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryBinary (nat_add nat_mul)
open SmallCycleControl (bits registers wires)
open SmallLayer (erase after)
open TMPlaceCore (fast_unsigned)
open A2TM BinaryQFT

theorem flat_description {n p : ℕ} (a : ℕ) {g : Gate n} {s : Tape}
    (h : Describes p g s) : Describes p (placeGate (flat n a) g) s := by
  obtain ⟨A,hA,rfl⟩ := h
  exact ⟨A,hA,rfl⟩

theorem flat_list {n p : ℕ} (a : ℕ) {C : Circuit n} {ts : List Tape}
    (hs : List.Forall₂ (Describes p) C ts) :
    List.Forall₂ (Describes p) (place (flat n a) C) ts := by
  induction hs with
  | nil => exact .nil
  | cons h _ ih => exact .cons (flat_description a h) ih

/-- Replacing the binary header does not charge the number of unused qubits. -/
theorem uniform_flat {width : ℕ → ℕ} {C : ∀ k, Circuit (width k)}
    (h : Generation.Uniform parameters width C) (a : ℕ → ℕ)
    (hw : Fast (fun k => width k + a k)) :
    Generation.Uniform parameters (fun k => width k + a k)
      (fun k => place (flat (width k) (a k)) (C k)) := by
  obtain ⟨y,hy,hc⟩ := (uniform_iff _ _).mp h
  have hp : Poly (fun s : Tape => unsigned (width (TMParse.number s) + a (TMParse.number s))) :=
    fast_unsigned.comp (hw.comp TMParse.number_fast)
  have hu : Writes (charge parameters C) (query parameters)
      (fun t => unsigned (width t.1 + a t.1)) := by
    have hu := hp.apply (query_bound parameters C)
    simpa only [query_eq,TMParse.number_unsigned] using hu
  have ht := TMParse.rest_fast.apply (u:=y) hy
  apply (uniform_iff _ _).mpr
  refine ⟨fun t => unsigned (width t.1 + a t.1) ++ TMParse.rest (y t),?_,?_⟩
  · have he : charge parameters (width:=fun k => width k + a k)
        (fun k => place (flat (width k) (a k)) (C k)) = charge parameters C := by
      funext t
      simp only [charge,place_length]
    rw [he]
    exact hu.append ht
  · intro t
    obtain ⟨ts,hs,he⟩ := hc t
    refine ⟨ts,flat_list _ hs,?_⟩
    simp only [he,TMParse.rest_unsigned]

theorem bits_small : Small bits := by
  have h := (show Fast (fun a : List Bool => Ix.mk a.length) from TMReadTape.unary_count).comp
    EffectiveLibraryBinary.bits
  simpa only [A2TM.Small,bit_length] using h

theorem table_width (k : ℕ) : after k = 4 * (k+1) * bits k := by
  change (k+1)*(bits k+bits k) + (k+1)*(bits k+bits k) = _
  ring

theorem erase_width (k : ℕ) : wires k = bits k + 1 + 4 * (k+1) * bits k := by
  change bits k + 1 + after k = _
  rw [table_width]

theorem width_formula_fast {f : ℕ → ℕ} (hf : Fast f) :
    Fast (fun k => f k + 1 + 4 * (k+1) * f k) := by
  have hk : Fast (fun k : ℕ => k+1) := nat_add.comp ((fast_id (α:=ℕ)).pair (fast_const 1))
  have hm := hf
  have hw := nat_mul.comp ((nat_mul.comp ((fast_const 4).pair hk)).pair hm)
  exact nat_add.comp ((nat_add.comp (hm.pair (fast_const 1))).pair hw)

theorem wires_fast : Fast wires :=
  Eq.mpr (congrArg (fun f : ℕ → ℕ => Fast f) (funext erase_width))
    (width_formula_fast bits_small.binary)

theorem uniform_erase : Generation.Uniform parameters wires erase :=
  uniform_flat uniform_digit after wires_fast

theorem uniform_erase_inverse : Generation.Uniform parameters wires
    (fun k => dagger (erase k)) :=
  TMAdjoint.uniform_dagger uniform_erase

/-- The first j Fourier rows contribute 1+...+j phases and Hadamards
    combined. Swaps start only after the halfway point. -/
theorem compile_length {n j : ℕ} (hn : j ≤ n) (w v : Fin j ↪ Fin n)
    (hw : ∀ i, (w i).val = n-j+i.val)
    (hv : ∀ i, (v i).val = destination n (n-j) i.val) :
    (compile w v).length = j*(j+1)/2 + (j-(n+1)/2) := by
  induction j with
  | zero => simp [compile]
  | succ j ih =>
    have hu := upper_destination hn w v hw hv
    have hr := ih (by omega) (tail w) (upper w v)
      (fun i => by rw [tail_at,hw,Fin.val_succ]; omega) hu
    have ha : (w 0).val = n-(j+1) := by simpa using hw 0
    have hb : (v (Fin.last j)).val = destination n (n-(j+1)) j := hv _
    have hs : w 0 = v (Fin.last j) ↔ j < (n+1)/2 := by
      rw [← Fin.val_inj,ha,hb,destination]
      split <;> omega
    rw [compile,List.length_append,List.length_append,List.length_append,
      hr,phaseRow_cost,List.length_singleton,
      show (j+1)*(j+1+1) = j*(j+1) + 2*(j+1) by ring,switchWires]
    split <;> simp only [List.length_nil,List.length_singleton] <;> omega

theorem transform_length (m : ℕ) :
    (transform m).length = m*(m+1)/2 + m/2 := by
  rw [show m/2 = m-(m+1)/2 by omega]
  apply compile_length le_rfl
  · intro i
    simp
  · intro i
    simp [destination]

theorem erase_length (k : ℕ) :
    (erase k).length = 1 + (bits k * (bits k + 1) / 2 + bits k / 2) := by
  rw [erase,place_length,SmallErase.digit,List.length_append,List.length_singleton,
    place_length,transform_length]

theorem erase_inverse_length (k : ℕ) :
    (dagger (erase k)).length = 1 + (bits k * (bits k + 1) / 2 + bits k / 2) := by
  rw [dagger_cost,erase_length]

end FourierSchur.SmallEraseTM

end
end

-- Interaction Layer Evolve Sum
section

/-! Coherently summing over dynamic scan keys. Different keys may use
different masks, but every slot derives its time from the same flag. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Model QueryPhysical InteractionLayerRoute InteractionLayerLayout
open NandCompiler (ket zeros)
open BitCircuit (code)
open ElementaryFixed (quant)
variable {K j p D : ℕ} {s : Bool → ℝ}

def Mixture (p K j D : ℕ) (s : Bool → ℝ)
    (x y : Space (wiresCount p K j)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (u : I → Packet K j) (a : I → ℂ),
    (∀ i, (u i).good D) ∧ x = ∑ i, a i • (u i).before p s ∧
      y = ∑ i, a i • (u i).after p D s

theorem Mixture.ideal (hs : ∀ b, |s b| ≤ 1)
    {x y : Space (wiresCount p K j)} (h : Mixture p K j D s x y) :
    idealStep p K j D x y := by
  obtain ⟨I,hI,u,a,hu,rfl,rfl⟩ := h
  exact Packet.ideal p s hs u hu a

theorem Mixture.sum {J : Type} [Fintype J] {x y : J → Space (wiresCount p K j)}
    (h : ∀ r, Mixture p K j D s (x r) (y r)) :
    Mixture p K j D s (∑ r, x r) (∑ r, y r) := by
  unfold Mixture at h
  choose I hI u a hp hx hy using h
  let _ : ∀ r, Fintype (I r) := hI
  refine ⟨Σ r, I r,inferInstance,fun t => u t.1 t.2,fun t => a t.1 t.2,
    fun t => hp t.1 t.2,?_,?_⟩
  · rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun r _ => hx r
  · rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun r _ => hy r

def spare (K : ℕ) (hj : 0 < j) : Packet K j :=
  ⟨false,zeros K,zeros K,
    EuclideanSpace.single (fun _ => (⟨0,hj⟩ : Fin j)) 1⟩

theorem spare_good (K D : ℕ) (hj : 0 < j) : (spare K hj).good D := by
  have hl : left ((spare K hj).ctrl 0 (fun _ => 0)) = ∅ := by
    simp [left,Packet.ctrl,spare,zeros]
  have hr : right ((spare K hj).ctrl 0 (fun _ => 0)) = ∅ := by
    simp [right,Packet.ctrl,spare,zeros]
  rw [Packet.good,hl,hr]
  exact ⟨fits_empty _ _,fits_empty _ _⟩

theorem spare_before (p K : ℕ) (s : Bool → ℝ) (hj : 0 < j) :
    (spare K hj).before p s =
      ket (code (((quant p (s false),false,zeros K,zeros K) : Controls p K),
        (fun _ : Fin (K+K) => (⟨0,hj⟩ : Fin j)))) := by
  rw [Packet.before,section_state]
  rw [Finset.sum_eq_single (fun _ : Fin (K+K) => (⟨0,hj⟩ : Fin j))]
  · simp [spare,Packet.ctrl]
  · intro w _ hw
    simp [spare,hw]
  · simp

theorem spare_after (p K D : ℕ) (s : Bool → ℝ) (hj : 0 < j) :
    (spare K hj).after p D s = (spare K hj).before p s := by
  have hr : right ((spare K hj).ctrl p s) = ∅ := by
    simp [right,Packet.ctrl,spare,zeros]
  rw [Packet.after,Packet.before,act,hr]
  simp [QueryPrecision.evolution,ModeDecomposition.rotation,QueryPrecision.interaction,Packet.ctrl,spare,
    Collective.swapSum,QueryPrecision.direct,MixedConnection.block]

theorem spare_mixture (p K D : ℕ) (s : Bool → ℝ) (hj : 0 < j) (a : ℂ) :
    Mixture p K j D s (a • (spare K hj).before p s) (a • (spare K hj).before p s) := by
  refine ⟨Unit,inferInstance,fun _ => spare K hj,fun _ => a,fun _ => spare_good _ _ _,?_,?_⟩
  · rw [Fintype.sum_unique]
  · rw [Fintype.sum_unique,spare_after]

end FourierSchur.InteractionLayerEvolve

end
end

-- Row Halving Empty
section

/-! Algorithm 5.3, line 12. The empty lower paths really occupy zero wires.
The inverse extension may use a nonzero number of padding wires, so include
a physical wire permutation and charge its forward and inverse cost. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowHalving
open Model NandCompiler BitCircuit RectShift
open CutWidthProjection (Inputs Input)
open AppendInsert (Bus)
variable {M r d h v : ℕ}

theorem row_weaken (r d h : ℕ) (q : Inputs M (r+d) v) (b : Bool) (i : Fin q.1.val) :
    CutRatioDelete.row (AppendPort.weaken r d h q).2.val b i =
      CutRatioDelete.row q.2.val b i := by
  cases b <;> rfl

theorem upper_id (r d h : ℕ) (q : Inputs M (r+d) v) :
    CutInsert.Upper (AppendPort.weaken r d h q).2.val q.2.val (fun _ => id) := by
  refine ⟨fun _ => strictMono_id, ?_, ?_⟩
  · intro b i
    exact ⟨fun _ => (row_weaken r d h q b i).trans_lt (CutRatioDelete.row_lt q.2.val b i),
      fun _ => ⟨i,rfl⟩⟩
  · intro b i
    exact row_weaken r d h q b i

theorem restrict_weaken (r d h : ℕ) (q : Inputs M (r+d) v) :
    AppendInsert.restrict r d h (AppendPort.weaken r d h q) = q := by
  obtain ⟨hm,hw,e⟩ := AppendInsert.restrict_eq (M:=M) (w:=v)
    (r:=r) (d:=d) (h:=h) (k:=q.1) (p:=(AppendPort.weaken r d h q).2) (upper_id r d h q)
  exact e

theorem sparse_empty (r d h : ℕ) (q : Inputs M (r+d) v) (b : Bool) :
    code (AppendRoute.sparse M (r+d) (AppendPort.weaken r d h q).2.val b) =
      zeros (width (AppendRoute.Reg M)) := by
  funext j
  obtain ⟨⟨i,l⟩,rfl⟩ := (loc (Fin M) (width (AppendRoute.Digit M))).surjective j
  rw [code_loc,LabelRankBits.code_fin]
  change _ = false
  unfold AppendRoute.sparse
  split
  · rename_i hi
    have lt : CutRatioDelete.row (AppendPort.weaken r d h q).2.val b ⟨i.val,hi⟩ < r+d :=
      (row_weaken r d h q b ⟨i.val,hi⟩).trans_lt (CutRatioDelete.row_lt q.2.val b ⟨i.val,hi⟩)
    simp [lt.not_ge]
  · simp

theorem empty_lower (r d h : ℕ) (q : Inputs M (r+d) v) :
    AppendPort.lower r d h (AppendPort.weaken r d h q) = zeros (width (Bus M)) := by
  unfold AppendPort.lower AppendInsert.key
  rw [AppendInsert.lowerReg_eq,AppendRoute.lower,GridFlagAux.code_pair,
      sparse_empty,sparse_empty,GridFlagAux.pack_zero]
  rfl

theorem add_prefix (n t : ℕ) :
    Reach (id : Space n → Space n) (front (zeros t)) (n+t) := by
  obtain ⟨c,hc,e⟩ := Reach.swap n t
  refine ⟨n+t,Nat.le_add_right n t,by omega,by omega,by omega,c,hc,?_⟩
  intro x
  change run c (ReachPad _ x) = _
  rw [← NandCompiler.expand x, ReachPad_add,map_sum,map_sum,RectMiddle.front_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,RectMiddle.front_smul,map_smul,clean_ket,front_ket,e]

end FourierSchur.RowHalving

end
end

-- Interaction Layer Length Zero
section

/-! The empty word contributes the exact identity. Its phase agrees
with nonempty columns, including in superpositions of several lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 670000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLength
open Tableaux HeckeEncoding HeckeTensor Matrix
open CutWidthProjection (Inputs Input)
open AppendPort (column)
open Model NandCompiler
variable {M d w : ℕ}

theorem empty_unit {s : Shape 0} (P Q : SYT s) : unit P Q = 1 := by
  funext r
  have h : r = s := Subtype.ext (by
    rw [Finset.card_eq_zero.mp r.property.1, Finset.card_eq_zero.mp s.property.1])
  subst r
  have e (A B : SYT s) : A = B :=
    Subtype.ext (Equiv.ext fun i => Fin.elim0 (A.val i))
  rw [unit_self, Pi.one_apply]
  ext i j
  rw [e i P,e j P,e Q P,Matrix.single_apply,Matrix.one_apply]
  simp

theorem empty_encode (d : ℕ) (t : ℝ) : HeckeFactor.encode 0 d t = HeckeFactor.encode 0 d 1 := by
  ext x q
  have e (s : Shape 0) (u v : Fin d → ℝ) : Z s u = Z s v := by
    let _ : IsEmpty (Cell s) := ⟨fun i => Fin.elim0 i.val.1⟩
    simp [Z]
  have a (u v : Fin d → ℝ) : half 0 u = half 0 v := by
    simp [half,D,Hecke.weight]
  simp only [HeckeFactor.encode,W,Matrix.of_apply,empty_unit,map_one,
    e q.1.val (principal t d) (principal 1 d),a (principal t d) (principal 1 d)]

theorem empty_column (hd : 1 ≤ d) (t : ℝ) (i : Inputs M d w) (hi : i.1.val = 0) :
    column hd t i = column hd 1 i := by
  have e : HeckeFactor.encode i.1.val d t = HeckeFactor.encode i.1.val d 1 :=
    hi.symm ▸ empty_encode d t
  simp only [column,e]

theorem change_empty (hd : 1 ≤ d) (t : ℝ) (w : ℕ) :
    AppendPort.Change 0 d w hd t 0 0 := by
  have e : column (M:=0) (v:=w) hd t = column hd 1 :=
    funext fun i => empty_column hd t i (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.1.isLt))
  rw [AppendPort.Change,e,AppendPort.column_one]
  simpa only [Nat.cast_zero] using RectShift.exact_move (Reach.refl
    (fun q : Inputs 0 d w => RectEncoder.output hd (AppendPort.label q)))

end FourierSchur.InteractionLayerLength

end
end

-- Row Recursion Boundary
section

/-! Algorithm 5.2, line 5. Exact reversible changes of word capacity on
both physical length-tagged registers. The two lengths need not agree,
and the new capacity need not be smaller than the old one. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RowRecursionBoundary
open BitCircuit RoutingCircuit Model NandCompiler RectRegisters
open FisherParallel (Raw)
open Tableaux (Word)
variable {X D : Type} [BitCircuit.Encoding D] {M N d : ℕ}

abbrev Token (d : ℕ) := Σ k : ℕ, Word k d
abbrev Entry (n d : ℕ) := Raw (Nat.clog 2 (n+1)) × Word n d

def headBits (n k : ℕ) : Raw (Nat.clog 2 (n+1)) :=
  ⟨fun i => k.testBit i.val⟩

def body (hd : 1 ≤ d) (n : ℕ) (z : Token d) : Word n d :=
  fun i => if hi : i.val < z.1 then z.2 ⟨i.val,hi⟩ else ⟨0,hd⟩

def entry (hd : 1 ≤ d) (n : ℕ) (z : Token d) : Entry n d :=
  (headBits n z.1, body hd n z)

theorem head_code (n k : ℕ) (hk : k ≤ n) :
    code (headBits n k) = code (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n+1)) := by
  funext i
  rw [LabelRankBits.code_fin]
  rfl

theorem entry_code (hd : 1 ≤ d) (n : ℕ) (z : Token d) (hz : z.1 ≤ n) :
    code (entry hd n z) =
      RectOne.variableWord hd (⟨z.1, Nat.lt_succ_of_le hz⟩ : Fin (n+1)) z.2 := by
  unfold entry
  rw [RectOne.pair_code, head_code n z.1 hz, RectOne.variableWord]
  split
  · rfl
  · have h : d = 1 := by omega
    subst d
    apply congrArg (join _)
    funext i
    have hi : i.val < width (Fin n → Fin 1) := i.isLt
    rw [width_function, RectCreate.fin_width, show Nat.clog 2 1 = 0 by decide, mul_zero] at hi
    omega

def fee (n : ℕ) := Nat.clog 2 (n+1) * 2 + n * 2

theorem route_one (hd : 1 ≤ d) {x : X → D} {z : X → Token d}
    (p : From x (fun i => entry hd M (z i)) 0)
    (hz : ∀ i, (z i).1 ≤ M) (N : ℕ) :
    From x (fun i => entry hd N (z i)) (fee N) := by
  unfold fee entry
  apply From.pair
  · have heads : From x (fun i => (headBits N (z i).1).val) (Nat.clog 2 (N+1)*2) := by
      apply From.tab
      intro j
      by_cases hl : j.val < Nat.clog 2 (M+1)
      · exact (p.fst.bit ⟨j.val,hl⟩).weaken (by decide)
      · have eq : (fun i => (headBits N (z i).1).val j) = fun _ => false := by
          funext i
          exact Nat.testBit_lt_two_pow ((Nat.lt_succ_of_le (hz i)).trans_le
            ((Nat.le_pow_clog (by decide) (M+1)).trans
              (Nat.pow_le_pow_right (by decide) (le_of_not_gt hl))))
        rw [eq]
        exact LabelRankBits.const x _
    exact heads.map (Fisher.raw_flags _)
  · apply From.tab
    intro j
    by_cases hj : j.val < M
    · exact (p.snd.get ⟨j.val,hj⟩).weaken (by decide)
    · have eq : (fun i => body hd N (z i) j) = fun _ => (⟨0,hd⟩ : Fin d) := by
        funext i
        rw [body,dif_neg (not_lt.mpr ((hz i).trans (le_of_not_gt hj)))]
      rw [eq]
      exact LabelRankBits.const x _

def pair (hd : 1 ≤ d) (n : ℕ) (x y : Token d) :=
  (entry hd n x,entry hd n y)

theorem route (hd : 1 ≤ d) (x y : X → Token d)
    (hx : ∀ i, (x i).1 ≤ M) (hy : ∀ i, (y i).1 ≤ M) (N : ℕ) :
    From (fun i => pair hd M (x i) (y i)) (fun i => pair hd N (x i) (y i))
      (fee N + fee N) := by
  have s := From.self (fun i => pair hd M (x i) (y i))
  exact (route_one hd s.fst hx N).pair (route_one hd s.snd hy N)

def price (M N d : ℕ) :=
  192 * (fee N + fee N + (fee M + fee M)) +
  3 * ((A M d + A M d) + (A N d + A N d))

def wire (hd : 1 ≤ d) (n : ℕ) (z : Token d) (hz : z.1 ≤ n) : Bits (A n d) :=
  RectOne.variableWord hd (⟨z.1,Nat.lt_succ_of_le hz⟩ : Fin (n+1)) z.2

theorem pair_code (hd : 1 ≤ d) (x y : Token d)
    (hx : x.1 ≤ M) (hy : y.1 ≤ M) :
    code (pair hd M x y) = join (wire hd M x hx) (wire hd M y hy) := by
  rw [pair,RectOne.pair_code,entry_code hd _ _ hx,entry_code hd _ _ hy]
  rfl

theorem repack (hd : 1 ≤ d) (x y : X → Token d)
    (hx : ∀ i, (x i).1 ≤ M) (hy : ∀ i, (y i).1 ≤ M)
    (hx' : ∀ i, (x i).1 ≤ N) (hy' : ∀ i, (y i).1 ≤ N) :
    Reach (fun i => ket (join (wire hd M (x i) (hx i)) (wire hd M (y i) (hy i))))
      (fun i => ket (join (wire hd N (x i) (hx' i)) (wire hd N (y i) (hy' i))))
      (price M N d) := by
  have h := Reach.of_from (route hd x y hx hy N) (route hd x y hx' hy' M)
  simp only [fun i => pair_code hd (x i) (y i) (hx i) (hy i),
    fun i => pair_code hd (x i) (y i) (hx' i) (hy' i)] at h
  exact h

end FourierSchur.RowRecursionBoundary

end
end

-- Row Recursion Child
section

/-! Algorithm 5.2, step 6. The residual paths are supplied to the
recursive encoder at the actual capacity min M (c*v). The original
length and both masks remain in a separate spectator register. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionChild
open Model NandCompiler BitCircuit RectShift CutWidthProjection AppendInsert
open RowCut (Words)
open RowRecursionSplit (marks)
variable {M r c v d h w : ℕ}

abbrev Live (M r c v : ℕ) := {y : Outputs M r c // postWidth y ≤ v}

abbrev TagReg (M : ℕ) := Fin (M+1) × Bus M

def tag (y : Outputs M r c) : TagReg M :=
  (y.1, marks M c y.2.1.2.1, marks M c y.2.1.2.2)

def res (i : Live M r c v) : Inputs M c v :=
  ⟨⟨i.val.2.1.1.val,lt_of_le_of_lt
    (Nat.le_of_lt_succ i.val.2.1.1.isLt) i.val.1.isLt⟩, i.val.2.2,i.property⟩

abbrev cap (M c v : ℕ) := min M (c*v)

theorem bound (i : Live M r c v) : (res i).1.val ≤ cap M c v :=
  le_min (Nat.le_of_lt_succ (res i).1.isLt) (length_le (res i).2.val (res i).2.property)

def input (i : Live M r c v) :=
  ket (NandCompiler.join (code (tag i.val)) (RectEncoder.input (AppendPort.resize (res i) (bound i))))

def output (hc : 1 ≤ c) (t : ℝ) (i : Live M r c v) :=
  front (code (tag i.val)) (AppendPort.column hc t (res i))

def start (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  ∑ i : Live M r (d+h) v, postGood M w r d h v t ψ i.val • input i

def encoded (hc : 1 ≤ d+h) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  ∑ i : Live M r (d+h) v, postGood M w r d h v t ψ i.val • output hc t i

/-- The recursive interface used at a child of height c and width v. -/
def Encoder (M c v : ℕ) (hc : 1 ≤ c) (g δ : ℝ) : Prop :=
  Move (fun q : RectEncoder.Label (cap M c v) c v => ket (RectEncoder.input q))
    (RectEncoder.output hc) g δ

end FourierSchur.RowRecursionChild

end
end

-- Row Recursion Flag
section

/-! Algorithm 5.2, line 4. Test both independent length fields on the actual
padded word registers. There is no equality or width promise on the two inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.RowRecursion
open Model NandCompiler BitCircuit RoutingCircuit FisherParallel
open RectRegisters (A)
variable {M d b n : ℕ}

def overflow (b : ℕ) (i j : Fin (M+1)) : Bool :=
  decide (b < i.val) || decide (b < j.val)

theorem overflow_spec (b : ℕ) (i j : Fin (M+1)) :
    overflow b i j = true ↔ b < max i.val j.val := by
  simp [overflow]

theorem pass_spec (b : ℕ) (i j : Fin (M+1)) :
    overflow b i j = false ↔ i.val ≤ b ∧ j.val ≤ b := by
  simp [overflow]

/-- The threshold may exceed M. Saturation never changes the strict test. -/
theorem test_cost {X D : Type} [BitCircuit.Encoding D] {x : X → D}
    {f : X → Fin (M+1)} (hf : From x f 0) (b : ℕ) :
    From x (fun i => decide (b < (f i).val)) (RectSlide.compareBill M) := by
  let cap : Fin (M+1) := ⟨min b M, by omega⟩
  have eq : (fun i => decide (b < (f i).val)) = fun i => decide (cap < f i) := by
    funext i
    have he : b < (f i).val ↔ cap < f i := by
      simp only [Fin.lt_def,cap]
      omega
    simp only [he]
  rw [eq]
  exact RectSlide.lt_cost hf cap

abbrev Block (M n : ℕ) := Fin (M+1) × Raw n
abbrev Registers (M n : ℕ) := Block M n × Block M n

def flag (b : ℕ) (x : Registers M n) := overflow b x.1.1 x.2.1

def tests (M : ℕ) := RectSlide.compareBill M + RectSlide.compareBill M + 1

theorem flag_cost (M n b : ℕ) :
    From (id : Registers M n → Registers M n) (flag b) (tests M) := by
  have self := From.self (id : Registers M n → Registers M n)
  exact ((test_cost self.fst.fst b).pair (test_cost self.snd.fst b)).map
    (HasCost.binary (· || ·))

def price (M n : ℕ) := 192 * tests M + 3 * (2 * width (Registers M n) + 1)

theorem mark (M n b : ℕ) :
    Reach (fun x : Registers M n => ket (code x))
      (fun x => ket (join (code x) (code (flag b x)))) (price M n) := by
  have f := (From.self (id : Registers M n → Registers M n)).pair (flag_cost M n b)
  have g := (From.self (fun x : Registers M n => (x,flag b x))).fst
  have h := Reach.of_from f g
  simp only [id_eq, HodgeLift.code_prod] at h
  refine h.mono ?_
  change 192 * (0 + tests M + 0) + 3 * (width (Registers M n) +
    (width (Registers M n) + 1)) ≤ _
  unfold price
  omega

def blockOf (_hd : 1 ≤ d) (x : SchurFront.VarWord M d) : Block M (CosetCode.n M d) :=
  (x.1, ⟨if h : 2 ≤ d then code (SchurFront.zeroWord h x.1 x.2) else zeros _⟩)

theorem block_code (hd : 1 ≤ d) (x : SchurFront.VarWord M d) :
    code (blockOf hd x) = RectOne.variableWord hd x.1 x.2 := by
  by_cases h : 2 ≤ d
  · simp only [blockOf,RectOne.variableWord,dif_pos h,HodgeLift.code_prod,SchurFront.variableWord]; rfl
  · simp only [blockOf,RectOne.variableWord,dif_neg h,HodgeLift.code_prod]; rfl

abbrev Words2 (M d : ℕ) := SchurFront.VarWord M d × SchurFront.VarWord M d

def wires (hd : 1 ≤ d) (x : Words2 M d) : Bits (A M d + A M d) :=
  join (RectOne.variableWord hd x.1.1 x.1.2) (RectOne.variableWord hd x.2.1 x.2.2)

def tagged (hd : 1 ≤ d) (b : ℕ) (x : Words2 M d) :=
  join (wires hd x) (code (overflow b x.1.1 x.2.1))

theorem mark_words (M b : ℕ) (hd : 1 ≤ d) :
    Reach (fun x : Words2 M d => ket (wires hd x))
      (fun x => ket (tagged hd b x)) (price M (CosetCode.n M d)) := by
  have hw : wires (M:=M) hd =
      fun x => code (blockOf hd x.1,blockOf hd x.2) := by
    funext x
    unfold wires
    rw [← block_code hd x.1,← block_code hd x.2]
    exact (HodgeLift.code_prod _ _).symm
  unfold tagged
  rw [hw]
  have hr := (mark M (CosetCode.n M d) b).reindex
    (fun x : Words2 M d => (blockOf hd x.1,blockOf hd x.2))
  exact hr

theorem price_bound (hm : 1 ≤ M) (hd : d ≤ 2*M) :
    price M (CosetCode.n M d) ≤ 5000 * M * (Nat.clog 2 (M+1) + 1) := by
  have he : width (Registers M (CosetCode.n M d)) =
      2 * (Nat.clog 2 (M+1) + M * Nat.clog 2 d) := by
    rw [two_mul,← show CosetCode.n M d = M * Nat.clog 2 d from ShuffleCost.word_width M d]
    rfl
  have hc : Nat.clog 2 d ≤ Nat.clog 2 (M+1) + 1 :=
    (Nat.clog_mono_right 2 (by omega : d ≤ 2*M+1)).trans (AppendRoute.size_le M)
  have h₁ := Nat.mul_le_mul_left M hc
  have h₂ := Nat.le_mul_of_pos_left (Nat.clog 2 (M+1) + 1) hm
  unfold price tests RectSlide.compareBill
  rw [he,Nat.mul_assoc 5000]
  omega

end FourierSchur.RowRecursion

end
end

-- Row Recursion Length
section

/-! Recover the full clock from either sparse row path and the upper clock.
The count is computed by a bounded-width modular addition at each slot. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.RowRecursionLength
open AppendInsert AppendRoute BitCircuit RoutingCircuit Finset LabelRankBits
open CutRatioDelete (row)
variable {M r d h w : ℕ}

theorem total (x : Source M r d h w) (b : Bool) :
    (restrict r d h x).1.val +
    (univ.filter fun i => 0 < record (key (r+d) x) b i).card = x.1.val := by
  obtain ⟨e,he⟩ := restrict_spec (r:=r) (d:=d) (h:=h) x
  let s := key (r+d) x
  let hk := Nat.le_of_lt_succ x.1.isLt
  have eq (i : Fin x.1.val) :
      0 < record s b (Fin.castLE hk i) ↔ ¬ row x.2.val b i < r+d := by
    rw [record,dif_pos (show (Fin.castLE hk i).val < s.1.val from i.isLt)]
    change 0 < digit M (marked (r+d) x.2.val b i).val ↔ _
    have hb : (marked (r+d) x.2.val b i).val ≤ 2*M := by omega
    rw [← marked_zero,Fin.lt_def,Fin.val_zero,digit_val hb,← Fin.val_inj,Fin.val_zero]
    omega
  have hc : (univ.filter fun i => ¬ row x.2.val b i < r+d).card =
      (univ.filter fun i => 0 < record s b i).card := by
    refine card_bij (fun i _ => Fin.castLE hk i) ?_ ?_ ?_
    · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(eq i).mpr (mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ hij => Fin.ext (congrArg (Fin.val (n:=M)) hij)
    · intro j hj
      have hp := (mem_filter.mp hj).2
      have hj' : j.val < x.1.val := by
        by_contra hn
        simp [record,s,key,hn] at hp
      let i : Fin x.1.val := ⟨j.val,hj'⟩
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,(eq i).mp hp⟩,rfl⟩
  rw [he.card b,← hc,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]

def price (M : ℕ) := Nat.clog 2 (M+1)*2 + M*(40*(Nat.clog 2 (M+1)+1)^2)
  + (7*Nat.clog 2 (M+1)+9)

theorem count {X D : Type} [BitCircuit.Encoding D] {a : X → D}
    {u k : X → Fin (M+1)} {x : X → Reg M}
    (hu : From a u 0) (hx : From a x 0)
    (he : ∀ z, (u z).val + (univ.filter fun i => 0 < x z i).card = (k z).val) :
    From a k (price M) := by
  let L := Nat.clog 2 (M+1)
  let t (S : Finset (Fin M)) (z : X) :=
    BitVec.ofNat L ((u z).val + ∑ i ∈ S, if 0 < x z i then 1 else 0)
  have aux (S : Finset (Fin M)) : From a (t S) (L*2 + S.card*(40*(L+1)^2)) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [t,sum_empty,Nat.add_zero,card_empty,Nat.zero_mul]
      simpa only [Nat.zero_add] using hu.map (TensorRows.cast _ L)
    | @insert i S hi ih =>
      have test := ((hx.get i).pair (const a (0 : Digit M))).map
        (show HasCost _ _ from fin_compare (2*M+1))
      have inc := (test.pair ((const a (BitVec.ofNat L 1)).pair
        (const a (BitVec.ofNat L 0)))).map (RoutingCircuit.select _)
      have g := (ih.pair inc).map (BitArithmetic.add L)
      have et : t (insert i S) = fun z => t S z + (if decide (0 < x z i) then
          BitVec.ofNat L 1 else BitVec.ofNat L 0) := by
        funext z
        simp only [t,sum_insert hi,decide_eq_true_eq]
        split <;> rw [← BitVec.ofNat_add] <;> congr 1 <;> omega
      rw [et,card_insert_of_notMem hi,Nat.succ_mul S.card (40*(L+1)^2)]
      refine g.weaken ?_
      simp only [width_bitvec]
      have hc : Nat.clog 2 (2*M+1) ≤ L+1 := size_le M
      have hp : L+1 ≤ (L+1)^2 := Nat.le_self_pow (by decide) _
      omega
  have eq : t univ = fun z => BitVec.ofNat L (k z).val := by
    funext z
    unfold t
    rw [← Finset.card_filter,he]
  have g := aux univ
  rw [eq,card_univ,Fintype.card_fin] at g
  exact RowRecursionSplit.of_vectors (Nat.succ_pos _) g

end FourierSchur.RowRecursionLength

end
end
