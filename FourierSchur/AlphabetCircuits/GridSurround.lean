import FourierSchur.CircuitPrimitives.SmallUniformBlockAddress
import FourierSchur.AlphabetCircuits.HotControl
import FourierSchur.Interactions.PriceChecked

-- Original Alphabet Grid Surround
section

/-! # Readdressing a complete digital evolution and charging both ancilla operations -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open Control (place flat)
open GridFlagAux (turn)
open PulseRoutePlace (relabel relabel_length padWires defect_norm)
variable {a b w m N : ℕ}

theorem align (e : Fin b ≃ Fin m) (a : ℕ) (h : w+m ≤ N) :
    b+a+w+(N-(w+m)) = a+N := by
  have he : b = m := by simpa using Fintype.card_congr e
  omega

theorem room (e : Fin b ≃ Fin m) (a : ℕ) (h : w+m ≤ N) : b+a+w ≤ a+N :=
  (Nat.le_add_right _ _).trans_eq (align e a h)

def orderCircuit (e : Fin b ≃ Fin m) (a : ℕ) (h : w+m ≤ N) (U : Circuit N) :=
  relabel (padWires (order e a w).symm (N-(w+m)) (by omega) (align e a h))
    (place (turn (flat a N)) U)

theorem order_length (e : Fin b ≃ Fin m) (a : ℕ) (h : w+m ≤ N) (U : Circuit N) :
    (orderCircuit e a h U).length = U.length := by
  rw [orderCircuit,relabel_length,Control.place_length]

theorem order_norm (e : Fin b ≃ Fin m) (a : ℕ) (h : w+m ≤ N) (U : Circuit N)
    (x y : Space (b+a+w)) :
    ‖defect (orderCircuit e a h U) (room e a h) x y‖ =
      ‖defect (place (turn (flat a N)) U) (Nat.add_le_add_left h a)
        (PulseRoutePlace.transport (order e a w) x)
        (PulseRoutePlace.transport (order e a w) y)‖ := by
  have ht (v : Space (b+a+w)) : PulseRoutePlace.transport (order e a w).symm
      (PulseRoutePlace.transport (order e a w) v) = v := by
    apply PiLp.ext
    intro i
    rw [PulseRoutePlace.transport_apply,PulseRoutePlace.transport_apply]
    simp only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
  have he := defect_norm (order e a w).symm (N-(w+m)) (by omega : (a+(w+m))+(N-(w+m)) = a+N)
    (align e a h) (Nat.add_le_add_left h a) (room e a h) (place (turn (flat a N)) U)
    (PulseRoutePlace.transport (order e a w) x) (PulseRoutePlace.transport (order e a w) y)
  rw [ht,ht] at he
  exact he

def surround (j : n ≤ N) (C : Circuit n) (U : Circuit N) :=
  extendCircuit j C ++ U ++ dagger (extendCircuit j C)

theorem surround_length (j : n ≤ N) (C : Circuit n) (U : Circuit N) :
    (surround j C U).length = 2*C.length+U.length := by
  rw [surround,append_cost,append_cost,dagger_cost,extend_length]
  omega

theorem surround_norm (i : b ≤ n) (j : n ≤ N) (C : Circuit n) (U : Circuit N) (x y : Space b) :
    ‖defect (surround j C U) (i.trans j) x y‖ =
      ‖defect U j (Model.run C (ReachPad i x)) (Model.run C (ReachPad i y))‖ := by
  rw [defect,surround,run_append,run_append,adjoint_error,
    ← ReachPad_comp i j,← ReachPad_comp i j,extend_action,extend_action]
  rw [norm_sub_rev]
  rfl

theorem seedRoom (e : Fin b ≃ Fin m) (a : ℕ) (h : w+m ≤ N) : b+a ≤ a+N :=
  (Nat.le_add_right (b+a) w).trans (room e a h)

def combine (e : Fin b ≃ Fin m) (a : ℕ) (h : w+m ≤ N) (C : Circuit (b+a)) (U : Circuit N) :=
  surround (seedRoom e a h) C (orderCircuit e a h U)

theorem combine_length (e : Fin b ≃ Fin m) (a : ℕ) (h : w+m ≤ N) (C : Circuit (b+a))
    (U : Circuit N) : (combine e a h C U).length = 2*C.length+U.length := by
  rw [combine,surround_length,order_length]

theorem combine_norm (e : Fin b ≃ Fin m) (a : ℕ) (h : w+m ≤ N) (C : Circuit (b+a))
    (U : Circuit N) (x y : Space b) :
    let T := fun v => PulseRoutePlace.transport (order e a w) (clean _ w (Model.run C (clean b a v)))
    ‖defect (combine e a h C U) ((Nat.le_add_right b a).trans (seedRoom e a h)) x y‖ =
      ‖defect (place (turn (flat a N)) U) (Nat.add_le_add_left h a) (T x) (T y)‖ := by
  intro T
  rw [combine,surround_norm (Nat.le_add_right b a),ReachPad_add]
  have ht (v : Space (b+a)) : ReachPad (seedRoom e a h) v =
      ReachPad (room e a h) (clean _ w v) := by
    rw [← ReachPad_add,ReachPad_comp]
  rw [defect,ht,ht]
  exact order_norm e a h U _ _

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Pulse Grid Chain Word
section

/-! # The complete digital gate word at the common grid and arithmetic precision -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseGrid
open Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature PaddedPhysical
open Model (run Circuit)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}
variable {y u : ℝ}

variable {W : ℕ → Fin g → ℕ}

def wordBits (a A : ℝ) (L : ℕ) := 2*clockDepth a (quality A a countPower) L countPower

def scheduledCircuit (κ k l L : ℕ) {b u : ℕ} (hg : g = 2^b) (hr : r = 2^u)
    (d dual : Bool) (y : ℝ) (U : ∀ s j, Circuit (W s j)) :=
  track κ k l (schedule L dual y).length hg hr (traceLabels L dual y) d U

def scheduledInput (κ k l L : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool)
    (dist : Haar.Design (g*r)) (y u : ℝ) (x : States k l g r) (s : ℕ)
    (as : List (Fin g)) (z : Fin dist.n) :=
  let op := chosen r hg dual
  let p := traceLabels L dual y
  let t := traceTimes L dual y u
  let v := pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist x (op ∘ p) t s
  prefixCells κ k l (capacity r L countPower) (op (p s)) (t s) as (v z)

abbrev LayerEstimates (κ k l L : ℕ) (hg : ∃ b : ℕ, g = 2^b) (dual : Bool)
    (dist : Haar.Design (g*r)) (y u : ℝ) (x : I → States k l g r)
    (U : ∀ s j, Circuit (W s j))
    (hW : ∀ s < (schedule L dual y).length, ∀ j, basisWidth κ k l g r ≤ W s j)
    (ε : ℝ) : Prop :=
  let v := fun s as i z => scheduledInput κ k l L hg dual dist y u (x i) s as z
  ∀ s (hs : s < (schedule L dual y).length) (as : List (Fin g)) (j : Fin g),
    CoherentBound (fun i z => defect (U s j) (hW s hs j) (v s as i z) (v s (j::as) i z)) ε

theorem word_discrete [NeZero g] [NeZero r]
    (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (d dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (hn : HasSum (fun i => ‖x i‖^2) 1)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (y u : ℝ) (hu : |u| ≤ ((L:ℝ)^(smallPower A (a+1)))⁻¹)
    (hA : 0 < A) (he : Real.exp (quality A a countPower + 4*(a+1)) ≤ L)
    (U : ∀ s j, Circuit (W s j)) {P : ℝ}
    (hc : ∀ s < (schedule L dual y).length, ∀ j, ((U s j).length:ℝ) ≤ P)
    (hW : ∀ s < (schedule L dual y).length, ∀ j, basisWidth (wordBits a A L) k l g r ≤ W s j)
    (hU : LayerEstimates (wordBits a A L) k l L (chosen_count hg) dual dist y u x U hW
      (Real.exp (-(quality A a countPower*L)))) :
    let κ := wordBits a A L
    let op := chosen r (chosen_count hg) dual
    let m := (schedule L dual y).length
    let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i)
      (op ∘ traceLabels L dual y) (traceTimes L dual y u) m
    let Q := scheduledCircuit κ k l L (b:=bits L countPower D - Moments.groupBits K (bits L countPower D))
      (u:=Moments.groupBits K (bits L countPower D)) hg hr d dual y U
    CoherentBound (fun i z => defect Q (trackPad κ k l g r m W)
      (samplePrepared κ k l g r d dual dist (x i) z) (initialGrid κ k l g r d (v i z)))
      (Real.exp (-A*L)) := by
  intro κ op m v Q
  have hh : m ≤ cap L countPower := (schedule_budget hL dual y).1
  have hq := quality_pos hA ha
  have h₁ := track_reference (k:=k) (l:=l) (h:=m)
    (ε:=Real.exp (-(quality A a countPower*L))) hg hr dual dist x
    (traceLabels L dual y) (traceTimes L dual y u) hL ha hl hD hC hd hh hk hk' hn
    (fun i _ => traceTimes_bound hL hu dual y i) hq he d U hc hW hU
  exact ⟨h₁.1,h₁.2.trans (track_budget hg hr hL ha hD hh A)⟩

end FourierSchur.PulseGrid

end
end

-- Small Uniform Sort Address
section

/-! # The two partner addresses at every stage of the actual batched sort are binary-time computable -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)

open Primitives (width width_pow)
open EffectiveLibraryBinary (nat_lt nat_le nat_eq)
variable {α : Type} [Data α] {s v j i d : α → ℕ}

theorem right_selector (hs : Fast s) (hd : Fast d) (hi : Fast i) :
    Fast (fun q => toRight (s q) (d q) (i q)) := by
  have h₁ := nat_eq.comp (hs.pair hd)
  have h₂ := nat_lt.comp (hi.pair hs)
  have h₃ := nat_lt.comp ((nplus hi hd).pair (nprod (fast_const 2) hs))
  have hh := TMDiv.nat_mod.comp ((TMDiv.nat_div.comp (hi.pair hd)).pair (fast_const 2))
  exact A2TM.choose h₁ h₂ (A2TM.choose h₃ (nat_eq.comp (hh.pair (fast_const 1))) (fast_const false))

theorem left_selector (hs : Fast s) (hd : Fast d) (hi : Fast i) :
    Fast (fun q => toLeft (s q) (d q) (i q)) := by
  have h₁ := nat_eq.comp (hs.pair hd)
  have h₂ := nat_le.comp (hs.pair hi)
  have h₃ := nat_le.comp (hd.pair hi)
  have hh := TMDiv.nat_mod.comp ((TMDiv.nat_div.comp (hi.pair hd)).pair (fast_const 2))
  exact A2TM.choose h₁ h₂ (A2TM.choose h₃ (nat_eq.comp (hh.pair (fast_const 0))) (fast_const false))

theorem right_fast (hs : Fast s) (hd : Fast d) (hi : Fast i) :
    Fast (fun q => lookRight (s q) (d q) (i q)) :=
  right_selector hs hd (TMDiv.nat_mod.comp (hi.pair (nprod (fast_const 2) hs)))

theorem left_fast (hs : Fast s) (hd : Fast d) (hi : Fast i) :
    Fast (fun q => lookLeft (s q) (d q) (i q)) :=
  left_selector hs hd (TMDiv.nat_mod.comp (hi.pair (nprod (fast_const 2) hs)))

theorem peer_fast (hs : Fast s) (hd : Fast d) (hi : Fast i) :
    Fast (fun q => peer (s q) (d q) (i q)) :=
  (right_fast hs hd hi).branch (nplus hi hd)
    ((left_fast hs hd hi).branch (nat_sub.comp (hi.pair hd)) hi)

def boundedStage (m j : ℕ) := width (min j (SmallValid.bits m))

theorem small_index : Small SmallValid.bits := by
  rw [← funext previous_bits]
  exact bits_small.comp (nat_sub.comp ((fast_id (α:=ℕ)).pair (fast_const 1)))

theorem min_binary {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun q => min (f q) (g q)) :=
  Fast.comp (f:=fun q => (f q,g q)) (g:=fun x : ℕ × ℕ => min x.1 x.2) min_fast (hf.pair hg)

theorem width_min {f g : α → ℕ} (hf : Fast f) (hg : Small g) :
    Fast (fun q => width (min (f q) (g q))) := by
  simp only [width_pow]
  have hh : Fast (fun q => min (f q) (g q)) := min_binary hf hg.binary
  exact A2TMSqrt.power (small_of_cap hh hg (fun _ => min_le_right _ _))

theorem stage_fast (hs : Fast s) (hj : Fast j) :
    Fast (fun q => boundedStage (s q) (j q)) := width_min hj (small_index.comp hs)

def networkLine (m j d i : ℕ) :=
  (lookRight (boundedStage m j) (boundedStage m d) i,
    lookLeft (boundedStage m j) (boundedStage m d) i,
    peer (boundedStage m j) (boundedStage m d) i)

theorem networkLine_fast (hs : Fast s) (hj : Fast j) (hd : Fast d) (hi : Fast i) :
    Fast (fun q => networkLine (s q) (j q) (d q) (i q)) :=
  let h := stage_fast hs hj
  let h' := stage_fast hs hd
  (right_fast h h' hi).pair ((left_fast h h' hi).pair (peer_fast h h' hi))

def pairLine (k j d i : ℕ) := networkLine (SmallValid.spanSize k + SmallValid.spanSize k) j d i

theorem pairLine_fast (hs : Fast s) (hj : Fast j) (hd : Fast d) (hi : Fast i) :
    Fast (fun q => pairLine (s q) (j q) (d q) (i q)) :=
  networkLine_fast (nplus (span_fast.comp hs) (span_fast.comp hs)) hj hd hi

theorem read_line {β : Type*} [LinearOrder β] (m j d i : ℕ)
    (hj : j < SmallValid.bits m) (hd : d ≤ j) (x : ℕ → β) :
    compareLayer (width j) (width d) x i =
      let p := networkLine m j d i
      if p.1 then min (x i) (x p.2.2) else if p.2.1 then max (x p.2.2) (x i) else x i := by
  simp only [networkLine,boundedStage,min_eq_left hj.le,min_eq_left (hd.trans hj.le),
    compareLayer,peer]
  split_ifs <;> rfl

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Decode
section

/-! # Exact removal of the retained design register in the full physical simulation -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open HaarFinalParam
open RationalPair (library)
open PaddedPhysical (countPower)
open Control (place flat)
open GridFlagAux (turn)
variable {N L d : ℕ} {ε δ : ℝ}
variable {I : Type*}

abbrev seedSize (L d : ℕ) (a : ℝ) :=
  library.length L d a * library.choices (bits L countPower d)

def walkPrice (k l L d : ℕ) (a : ℝ) :=
  seedSize L d a + (k+l)*(seedSize L d a*9)

def opening (k l L d : ℕ) (a : ℝ) (dual : Bool) :=
  Hot.preludeGates k l (bits L countPower d) (library.length L d a) dual

theorem opening_length (k l L d : ℕ) (a : ℝ) (dual : Bool) :
    (opening k l L d a dual).length = walkPrice k l L d a := by
  rw [opening,Hot.prelude_length,walkPrice,seedSize,mul_assoc]

def decode (e : g*r = 2^bits L countPower d) (a : ℝ) (dual : Bool)
    (h : gridBits g r κ + pairBits k l g r ≤ N) (U : Circuit N) :=
  combine (pairWire k l e) (seedSize L d a) h (opening k l L d a dual) U

theorem decode_length (e : g*r = 2^bits L countPower d) (a : ℝ) (dual : Bool)
    (h : gridBits g r κ + pairBits k l g r ≤ N) (U : Circuit N) :
    (decode e a dual h U).length = 2*walkPrice k l L d a + U.length := by
  rw [decode,combine_length,opening_length]

theorem data_room (e : g*r = 2^bits L countPower d) (a : ℝ)
    (h : gridBits g r κ + pairBits k l g r ≤ N) :
    dataSize k l (bits L countPower d) ≤ seedSize L d a + N :=
  (Nat.le_add_right _ _).trans (seedRoom (pairWire k l e) _ h)

theorem decode_square (e : g*r = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ) (dual : Bool)
    (h : gridBits g r κ + pairBits k l g r ≤ N) (U : Circuit N) (x y : States k l g r) :
    let D := library.sampler e hL a
    ‖defect (decode e a dual h U) (data_room e a h)
      (pairEncode k l e x.val) (pairEncode k l e y.val)‖^2 =
      ∑ z, ‖defect U h (blank κ k l g r dual D x z) (blank κ k l g r dual D y z)‖^2 := by
  intro D
  rw [decode,combine_norm]
  have ht (v : States k l g r) :
      PulseRoutePlace.transport (order (pairWire k l e) (seedSize L d a) (gridBits g r κ))
        (clean _ (gridBits g r κ) (Model.run (opening k l L d a dual)
          (clean _ (seedSize L d a) (pairEncode k l e v.val)))) =
      PulseCompact.join (Hot.key e hL a) (blank κ k l g r dual D v) := by
    have hp : Model.run (opening k l L d a dual)
        (clean _ (seedSize L d a) (pairEncode k l e v.val)) =
      packets e (Hot.key e hL a) (seededData dual D v) := (Hot.prelude_action k l dual e hL a v).1
    rw [hp,joined_blank]
  dsimp only
  rw [ht x,ht y,PulseCompact.join_error _ (Hot.key_injective e hL a)]

theorem clear (e : g*r = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ) (dual : Bool)
    (h : gridBits g r κ + pairBits k l g r ≤ N) (U : Circuit N)
    (x y : I → States k l g r)
    (he : let D := library.sampler e hL a
          CoherentBound (fun i z => defect U h
            (blank κ k l g r dual D (x i) z) (blank κ k l g r dual D (y i) z)) ε) :
    let f := fun i => ‖defect (decode e a dual h U) (data_room e a h)
      (pairEncode k l e (x i).val) (pairEncode k l e (y i).val)‖^2
    Summable f ∧ √(∑' i, f i) ≤ ε := by
  simp only [decode_square e hL a]
  exact he

theorem vacuum_steps (dual : Bool) (D : Haar.Design (g*r))
    (h : gridBits g r κ + pairBits k l g r ≤ N)
    (C : Circuit (gridBits g r κ + pairBits k l g r)) (U : Circuit N)
    (x y : I → States k l g r)
    (h₁ : CircuitBound C (fun i => blank κ k l g r dual D (x i))
      (fun i => samplePrepared κ k l g r false dual D (x i)) δ)
    (h₂ : CoherentBound (fun i z => defect U h
      (samplePrepared κ k l g r false dual D (x i) z)
      (samplePrepared κ k l g r false dual D (y i) z)) ε)
    (h₃ : CircuitBound C (fun i => blank κ k l g r dual D (y i))
      (fun i => samplePrepared κ k l g r false dual D (y i)) δ) :
    CoherentBound (fun i z => defect (surround h C U) h
      (blank κ k l g r dual D (x i) z) (blank κ k l g r dual D (y i) z)) (δ+ε+δ) := by
  let B := fun v : I → States k l g r => padColumns h (fun i => blank κ k l g r dual D (v i))
  let S := fun v : I → States k l g r => padColumns h (fun i => samplePrepared κ k l g r false dual D (v i))
  have hmid : CircuitBound U (S x) (S y) ε := h₂
  have hstart : CircuitBound (extendCircuit h C) (B x) (S x) δ := extend_bound h h₁
  have hend : CircuitBound (extendCircuit h C) (B y) (S y) δ := extend_bound h h₃
  exact circuit_append (circuit_append hstart hmid) (circuit_reverse hend)

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Original Alphabet Grid List
section

/-! # Variable clean widths and a serial list of signed physical evolutions -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact
variable {m n N B : ℕ} {δ : ℝ}
variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : J → Module.End ℂ E}

theorem serial_bound (C : Circuit m) (D : Circuit N) (h : n ≤ m) (j : n ≤ N)
    (x y z : Space n) :
    ‖defect (extendCircuit (le_max_left m N) C ++ extendCircuit (le_max_right m N) D)
      (h.trans (le_max_left m N)) x z‖ ≤ ‖defect C h x y‖ + ‖defect D j y z‖ := by
  let U := extendCircuit (le_max_left m N) C
  let V := extendCircuit (le_max_right m N) D
  let i := h.trans (le_max_left m N)
  change ‖run (U++V) (ReachPad i x) - ReachPad i z‖ ≤ _
  rw [run_append]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (run V (ReachPad i y)) _).trans
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact (congrArg₂ (· + ·) (extend_defect h (le_max_left m N) C x y)
    (extend_defect j (le_max_right m N) D y z)).le

theorem serial (T : Duhamel.Flow X) (R : E → Prop) (f : E → Space n)
    (hR : ∀ i t v, R v → R (T.P i t v))
    (p : FourierSchur.Pulse.Word J)
    (hp : ∀ a ∈ p, ∃ N, ∃ h : n ≤ N, ∃ U : Circuit N, U.length ≤ B ∧
      ∀ v, R v → ‖defect U h (f v) (f (T.P a.1 a.2 v))‖ ≤ δ) :
    ∃ N, ∃ h : n ≤ N, ∃ U : Circuit N, U.length ≤ p.length*B ∧
      ∀ v, R v → ‖defect U h (f v) (f (Duhamel.evolve T p 1 v))‖ ≤ p.length * δ := by
  induction p with
  | nil =>
    refine ⟨n,le_refl _,[],by simp,fun v _ => ?_⟩
    simp [defect,Model.run,Duhamel.evolve]
  | cons a p ih =>
    obtain ⟨m,h,C,hC,hc⟩ := hp a (List.mem_cons_self ..)
    obtain ⟨N,j,D,hD,hd⟩ := ih (fun b hb => hp b (List.mem_cons_of_mem _ hb))
    refine ⟨max m N,h.trans (le_max_left _ _),
      extendCircuit (le_max_left m N) C ++ extendCircuit (le_max_right m N) D,?_,?_⟩
    · rw [append_cost,extend_length,extend_length,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add hD hC
    intro v hv
    obtain ⟨i,t⟩ := a
    rw [Duhamel.evolve,Module.End.mul_apply,mul_one,List.length_cons,Nat.cast_succ,
      add_mul,one_mul,add_comm]
    exact (serial_bound C D h j _ (f (T.P i t v)) _).trans
      (add_le_add (hc v hv) (hd _ (hR i t v hv)))

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Pulse Grid Chain Once
section

/-! # One word: the actual compiled sequence against the ideal prepared output -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseGrid
open Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature PaddedPhysical
open Model (run Circuit)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}
variable {y u : ℝ}

variable {W : ℕ → Fin g → ℕ}

theorem defect_trans {m N : ℕ} {ε δ : ℝ} (Q : Circuit N) (h : m ≤ N)
    (x y w : I → Fin n → Model.Space m)
    (h₁ : CoherentBound (fun i z => defect Q h (x i z) (y i z)) ε)
    (h₂ : CoherentBound (fun i z => y i z - w i z) δ) :
    CoherentBound (fun i z => defect Q h (x i z) (w i z)) (ε+δ) :=
  coherent_triangle (x:=fun i z => run Q (ReachPad h (x i z)))
    (y:=padColumns h y) (z:=padColumns h w) h₁ (pad_error h h₂)

theorem word_once [NeZero g] [NeZero r]
    (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (d dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (hx : ∀ i, SetZero (x i)) (hn : HasSum (fun i => ‖x i‖^2) 1)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (y u : ℝ) (hu : |u| ≤ ((L:ℝ)^(smallPower A (a+1)))⁻¹)
    (hA : 0 < A) (he : Real.exp (quality A a countPower + 4*(a+1)) ≤ L)
    (U : ∀ s j, Circuit (W s j)) {P : ℝ}
    (hc : ∀ s < (schedule L dual y).length, ∀ j, ((U s j).length:ℝ) ≤ P)
    (hW : ∀ s < (schedule L dual y).length, ∀ j, basisWidth (wordBits a A L) k l g r ≤ W s j)
    (hU : LayerEstimates (wordBits a A L) k l L (chosen_count hg) dual dist y u x U hW
      (Real.exp (-(quality A a countPower*L)))) :
    let κ := wordBits a A L
    let m := (schedule L dual y).length
    let Q := scheduledCircuit κ k l L (b:=bits L countPower D - Moments.groupBits K (bits L countPower D))
      (u:=Moments.groupBits K (bits L countPower D)) hg hr d dual y U
    CoherentBound (fun i z => defect Q (trackPad κ k l g r m W)
      (samplePrepared κ k l g r d dual dist (x i) z)
      (samplePrepared κ k l g r d dual dist (orbit dual y (x i) (u^4)) z))
      (2*Real.exp (-A*L)) := by
  intro κ m Q
  let op := chosen r (chosen_count hg) dual
  let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i)
      (op ∘ traceLabels L dual y) (traceTimes L dual y u) m
  have h₁ := word_discrete (k:=k) (l:=l) (A:=A) hg hr d dual dist x hn hL ha hl hD hC hd
    hk hk' y u hu hA he U hc hW hU
  have h₂ := orbit_reference (k:=k) (l:=l) (A:=A) κ d hg hr dual dist x hx hn hL ha hl
    hD hC hd hk hk' y u hu
  rw [two_mul]
  exact defect_trans (I:=I) (n:=dist.n) Q (trackPad κ k l g r m W)
    (fun i z => samplePrepared κ k l g r d dual dist (x i) z)
    (fun i z => initialGrid κ k l g r d (v i z))
    (fun i z => samplePrepared κ k l g r d dual dist (orbit dual y (x i) (u^4)) z)
    h₁ h₂

end FourierSchur.PulseGrid

end
end

-- Small Uniform Chronology
section

/-! # A chronological NAND program with binary addresses and no implicit wiring -/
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

abbrev Step := Bool × Bool × ℕ × ℕ
def fixedStep (v : Bool) : Step := (true,v,0,0)
def nand (x y : ℕ) : Step := (false,false,x,y)
def permitted (n : ℕ) (r : Step) : Prop := r.1 = false → r.2.2.1 < n ∧ r.2.2.2 < n
def valueAt (v : ℕ → Bool) (r : Step) :=
  if r.1 then r.2.1 else !(v r.2.2.1 && v r.2.2.2)
def Live (n t : ℕ) (r : ℕ → Step) := ∀ i < t, permitted (n+i) (r i)
def Runs (n t : ℕ) (r : ℕ → Step) (v : ℕ → Bool) :=
  ∀ i < t, v (n+i) = valueAt v (r i)

abbrev View := ℕ × ℕ × ℕ × Bool × Bool
def recordTap (s : Tap N) : View := (s.x.val,s.y.val,s.z.val,s.fixed,s.mark)

def locate (f g d : ℕ) (a : ℕ → ℕ) (r : Step) : View :=
  if r.1 then (f,g,d,true,r.2.1) else
  let i := a r.2.2.1
  let j := a r.2.2.2
  if i = j then (i,g,d,false,true) else (i,j,d,false,false)

def decodeStep (ρ : Fin n → Fin n) (r : Step) (h : permitted n r) : Op n :=
  if hr : r.1 = true then Op.const r.2.1 else
    let b := h (Bool.eq_false_iff.mpr hr)
    Op.nand (ρ ⟨r.2.2.1,b.1⟩) (ρ ⟨r.2.2.2,b.2⟩)

theorem decodeStep_eval (ρ : Fin n → Fin n) (r : Step) (h : permitted n r)
    (v : ℕ → Bool) (x : Bits n) (he : ∀ i, x (ρ i) = v i.val) :
    (decodeStep ρ r h).eval x = valueAt v r := by
  unfold decodeStep valueAt
  split <;> simp only [Op.eval,he]

theorem decodeStep_record (ρ : Fin n → Fin n) (r : Step) (h : permitted n r)
    (e : BankMap n m (t+1) N) (a : ℕ → ℕ)
    (he : ∀ i, (e.input (ρ i)).val = a i.val) :
    recordTap (bankTap e (decodeStep ρ r h)) =
      locate e.extra.val (e.target 0).val (e.temp 0).val a r := by
  unfold decodeStep locate
  split
  · rfl
  · simp only [bankTap,asTap,Fin.ext_iff,he]
    split <;> simp only [recordTap,he]

def extendMap (ρ : Fin n → Fin n) (j : Fin (n+1)) : Fin (n+1) :=
  if h : j.val < n then (ρ ⟨j.val,h⟩).succ else 0

theorem extend_read {α : Type*} (ρ : Fin n → Fin n) (x : Fin n → α)
    (v : ℕ → α) (hv : ∀ i, x (ρ i) = v i.val) (i : Fin (n+1)) :
    Fin.cons (α:=fun _ => α) (v n) x (extendMap ρ i) = v i.val := by
  unfold extendMap
  split
  · simp only [Fin.cons_succ,hv]
  · rename_i hi
    rw [Fin.cons_zero,show i.val = n by omega]

def nextStep (r : ℕ → Step) (i : ℕ) := r (i+1)

theorem live_tail {r : ℕ → Step} (h : Live n (t+1) r) :
    Live (n+1) t (nextStep r) := by
  intro i hi
  rw [nextStep,show n+1+i = n+(i+1) by omega]
  exact h _ (Nat.succ_lt_succ hi)

theorem run_tail {r : ℕ → Step} {v : ℕ → Bool} (h : Runs n (t+1) r v) :
    Runs (n+1) t (nextStep r) v := by
  intro i hi
  rw [nextStep,show n+1+i = n+(i+1) by omega]
  exact h _ (Nat.succ_lt_succ hi)

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Chain Finite
section

/-! # Reusing one finite gate list for the entire coherent seed trajectory -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseGrid
open Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature PaddedPhysical
open Model (run Circuit)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}
variable {y u : ℝ}

universe w
variable {N price : ℕ}

def finiteWordInput (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D))
    (k l : ℕ) (a A C : ℝ) (h price : ℕ)
    (dual d : Bool) (p : ℕ → PulseChoice) (t : ℕ → ℝ) : Prop :=
  let κ := 2*clockDepth a (quality A a c) L c
  ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ V : Circuit M, (V.length:ℝ) ≤ h*(price:ℝ) ∧
    ∀ {I : Type w} (dist : Haar.Design (g*r)) (x : I → States k l g r),
      (letI : NeZero (g*r) := chosen_nonzero hg hr
       dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) →
      k ≤ g*r*r → l ≤ g*r*r → HasSum (fun i => ‖x i‖^2) 1 →
      let op := chosen r (chosen_count hg) dual
      let v := fun j i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t j
      let X := fun j i z => initialGrid κ k l g r d (v j i z)
      CoherentBound (fun i z => defect V e (X 0 i z) (X h i z)) (Real.exp (-A*L))

def finiteTrajectory (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (k l : ℕ) (a A C : ℝ) (price : ℕ) (dual d : Bool) (y : ℝ) : Prop :=
  let κ := wordBits a ((A+1)+1) L
  ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ V : Circuit M,
    V.length ≤ L^(countPower+4+smallPower ((A+1)+1) (a+1)*4+countPower) * price ∧
    ∀ {I : Type w} (dist : Haar.Design (g*r)) (x : I → States k l g r),
      (letI : NeZero (g*r) := chosen_nonzero hg hr
       dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L)))) →
      k ≤ g*r*r → l ≤ g*r*r → (∀ i, SetZero (x i)) → HasSum (fun i => ‖x i‖^2) 1 →
      let Y := QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y
      CoherentBound (fun i z => defect V e
        (samplePrepared κ k l g r d dual dist (x i) z)
        (samplePrepared κ k l g r d dual dist (Y (x i)) z)) (Real.exp (-A*L))

theorem repeat_charge (hL : 240 ≤ L) (A a : ℝ) (dual : Bool) (y : ℝ)
    (V : Circuit N) (hv : (V.length:ℝ) ≤ (schedule L dual y).length * (price:ℝ)) :
    (repetition V (repetitions L (A+1) a)).length ≤
      L^(countPower+4+smallPower ((A+1)+1) (a+1)*4+countPower) * price := by
  have hv' : V.length ≤ (schedule L dual y).length * price := by exact_mod_cast hv
  rw [repetition_length]
  refine (Nat.mul_le_mul_left _ hv').trans ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right price (schedule_count hL (A+1) a dual y)

end FourierSchur.PulseGrid

end
end

-- Small Uniform Chronology Compile
section

/-! # Lowering chronological rows preserves every physical address and every output bit -/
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

variable {r : ℕ → Step} {o : ℕ → ℕ}

def Results (n m t : ℕ) (o : ℕ → ℕ) := ∀ i < m+1, o i < n+t

def Behavior (ρ : Fin n → Fin n) (r : ℕ → Step) (o : ℕ → ℕ) (p : Program n (m+1) t) :=
  ∀ (v : ℕ → Bool) (x : Bits n), (∀ i, x (ρ i) = v i.val) → Runs n t r v →
    ∀ i, p.eval x i = v (o i.val)

def Layout (ρ : Fin n → Fin n) (r : ℕ → Step) (o : ℕ → ℕ) (p : Program n (m+1) t) :=
  ∀ (N : ℕ) (e : BankMap n m t N) (a : ℕ → ℕ),
    (∀ i, (e.input (ρ i)).val = a i.val) → (∀ i, (e.temp i).val = a (n+i.val)) →
    ∀ fallback : Tap N, (∀ i : Fin t, recordTap ((traceOf p e).cmds.getD i.val fallback) =
      locate e.extra.val (e.target 0).val (a (n+i.val)) a (r i.val)) ∧
    ∀ j, ((traceOf p e).send.src j).val = a (o j.val)

theorem behavior_step {p : Program (n+1) (m+1) t} (ρ : Fin n → Fin n)
    (h : Live n (t+1) r) (hp : Behavior (extendMap ρ) (nextStep r) o p) :
    Behavior ρ r o (.step (decodeStep ρ (r 0) (h 0 (by omega))) p) := by
  intro v x hx hv i
  rw [Program.eval,decodeStep_eval _ _ _ v _ hx,← show v n = valueAt v (r 0) from hv 0 (by omega)]
  exact hp v _ (extend_read ρ x v hx) (run_tail hv) i

theorem layout_step {p : Program (n+1) (m+1) t} (ρ : Fin n → Fin n)
    (h : Live n (t+1) r) (hp : Layout (extendMap ρ) (nextStep r) o p) :
    Layout ρ r o (.step (decodeStep ρ (r 0) (h 0 (by omega))) p) := by
  intro N e a hi ht fallback
  have hi' (i : Fin (n+1)) : ((advance e).input (extendMap ρ i)).val = a i.val := by
    simp only [advance,extendMap]
    split
    · simp only [Fin.cons_succ,hi]
    · rw [Fin.cons_zero,show i.val = n by omega]; exact ht 0
  have ht' (i : Fin t) : ((advance e).temp i).val = a (n+1+i.val) := by
    rw [show n+1+i.val = n+i.succ.val by rw [Fin.val_succ]; omega]
    exact ht i.succ
  have hh := hp N (advance e) a hi' ht' fallback
  refine ⟨?_,hh.2⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    change recordTap (bankTap e (decodeStep ρ (r 0) _)) =
      locate e.extra.val (e.target 0).val (a (n+(0 : Fin (t+1)).val)) a (r 0)
    rw [decodeStep_record _ _ _ e a hi,ht]
  | succ i =>
    have h' := hh.1 i
    rw [show n+1+i.val = n+i.succ.val by rw [Fin.val_succ]; omega] at h'
    exact h'

theorem lower_chronology (hr : Live n t r) (ho : Results n m t o) (ρ : Fin n → Fin n) :
    ∃ p : Program n (m+1) t, Behavior ρ r o p ∧ Layout ρ r o p := by
  induction t generalizing n r with
  | zero =>
    let b := fun j : Fin (m+1) => ρ ⟨o j.val,ho _ j.isLt⟩
    refine ⟨.outputs b,?_,?_⟩
    · intro v x hx _ i
      exact hx ⟨_,ho _ i.isLt⟩
    · intro N e a hi _ fallback
      exact ⟨fun i => Fin.elim0 i,fun i => hi ⟨_,ho _ i.isLt⟩⟩
  | succ t ih =>
    have ho' : Results (n+1) m t o := by
      intro i hi
      rw [show n+1+t = n+(t+1) by omega]
      exact ho i hi
    obtain ⟨p,hp,hp'⟩ := ih (live_tail hr) ho' (extendMap ρ)
    exact ⟨_,behavior_step ρ hr hp,layout_step ρ hr hp'⟩

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Finite
section

/-! # A clean block evolution on the padded words using the fixed two-qubit library -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open HaarFinalParam
open RationalPair (library)
open PaddedPhysical (countPower SetZero blockHamiltonian smallPower block_self)
variable {K L d price : ℕ} {A a y : ℝ}

def oscillatorDepth (L : ℕ) (a A : ℝ) :=
  clockDepth a (quality (A+1+1+1) a countPower) L countPower

def blockPrice (k l g r L d price : ℕ) (a A : ℝ) :=
  2*walkPrice k l L d a + (2*prepPrice (oscillatorDepth L a A) g r +
    L^(countPower+4+smallPower (A+1+1+1) (a+1)*4+countPower)*price)

def data (k l : ℕ) (e : g*r = 2^bits L countPower d) (x : States k l g r) :=
  pairEncode k l e x.val

def target (k l g r : ℕ) (dual : Bool) (y : ℝ) :=
  QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y

theorem target_norm (dual : Bool) (y : ℝ) (x : States k l g r) :
    ‖target k l g r dual y x‖ = ‖x‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary
    (QueryPrecision.evolution_unitary (show IsSelfAdjoint (blockHamiltonian k l (g*r) dual) from
      block_self k l (g*r) dual) (g*r:ℕ) y) x

theorem depth_error (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (A : ℝ) :
    let B := quality (A+1+1+1) a countPower
    Real.exp (-(B*L)) + Real.exp (-(A+1)*L) + Real.exp (-(B*L)) ≤ Real.exp (-A*L) := by
  intro B
  have ht : Real.exp (-(B*L)) ≤ Real.exp (-(A+1)*L) := by
    rw [Real.exp_le_exp,← neg_mul]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold B quality
    linarith [Nat.cast_nonneg (α:=ℝ) (power countPower),Nat.cast_nonneg (α:=ℝ) countPower]
  have hm : 3 ≤ Real.exp L := by
    linarith only [show (240:ℝ) ≤ L by exact_mod_cast hL, Real.add_one_le_exp L]
  calc
    _ ≤ 3*Real.exp (-(A+1)*L) := by linarith only [ht]
    _ ≤ Real.exp L * Real.exp (-(A+1)*L) := mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
    _ = Real.exp (-A*L) := by rw [← Real.exp_add]; congr 1; ring

theorem finite_block
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (hD : (d:ℝ) ≤ Real.exp (a*L)) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (dual : Bool) (y : ℝ)
    (hf : finiteTrajectory.{0} hg hr k l a (A+1) (designCoefficient a) price dual false y) :
    let e := size_eq hg hr
    ∃ M, ∃ h : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      V.length ≤ blockPrice k l g r L d price a A ∧
      ∀ x : States k l g r, SetZero x → ‖x‖ = 1 →
        ‖defect V h (data k l e x) (data k l e (target k l g r dual y x))‖ ≤ Real.exp (-A*L) := by
  intro e
  let B := quality (A+1+1+1) a countPower
  let κ := 2*oscillatorDepth L a A
  let D := library.sampler e hL a
  let _ : NeZero (g*r) := chosen_nonzero hg hr
  have hb : 0 < B := quality_pos (by linarith) ha
  obtain ⟨M,h,V,hV,he⟩ := hf
  obtain ⟨C,hC,_,hc⟩ := endpoints (I:=Unit) (k:=k) (l:=l) hg hr hL ha hb hD
  let U := surround h C V
  refine ⟨seedSize L d a+M,data_room e a h,decode e a dual h U,?_,?_⟩
  · rw [decode_length]
    exact Nat.add_le_add_left ((surround_length h C V).trans_le
      (Nat.add_le_add (Nat.mul_le_mul_left 2 hC) hV)) _
  intro x hx hxn
  let X : Unit → States k l g r := fun _ => x
  let Y : Unit → States k l g r := fun _ => target k l g r dual y x
  have hX : HasSum (fun i => ‖X i‖^2) 1 := by simp [X,hxn]
  have hY : HasSum (fun i => ‖Y i‖^2) 1 := by
    have hy : ∀ i, ‖Y i‖ = 1 := fun _ => (target_norm dual y x).trans hxn
    simp only [hy,one_pow]
    simp
  have h₁ := (hc dual D X hX).1
  have h₂ := he D X (library.sampler_good e hL a) hk hk' (fun _ => hx) hX
  have h₃ := (hc dual D Y hY).1
  have hw := vacuum_steps (κ:=κ) (k:=k) (l:=l) dual D h C V X Y h₁ h₂ h₃
  have hn := (clear (κ:=κ) (k:=k) (l:=l) e hL a dual h U X Y hw).2
  rw [tsum_fintype,Fintype.sum_unique,Real.sqrt_sq (norm_nonneg _)] at hn
  exact hn.trans (depth_error hL ha A)

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Small Uniform Chronology Address
section

/-! # Exact access to the generated tap and destination at an arbitrary binary index -/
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

def physical (k m n i : ℕ) : ℕ :=
  if i < labelBits k then i else labelBits k+1+area m n+(i-labelBits k)

theorem input_number (i : Fin k) : (NandCompiler.left k m i).val = i.val := rfl

theorem temp_number (i : Fin (pairNodes k m)) :
    (replyTemp k m n i).val = labelBits k+1+area m n+i.val := rfl

theorem physical_before (i : Fin (labelBits k)) :
    physical k m n i.val = i.val := if_pos i.isLt

theorem physical_after (i : ℕ) :
    physical k m n (labelBits k+i) = labelBits k+1+area m n+i := by
  unfold physical
  rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right _ _)),Nat.add_sub_cancel_left]

theorem input_address (j : Fin (n+1)) (i : Fin (labelBits k)) :
    ((responseBank k m j).input (id i)).val = physical k m n i.val := by
  rw [response_input,physical_before]
  exact input_number i

theorem temp_address (j : Fin (n+1)) (i : Fin (pairNodes k m)) :
    ((responseBank k m j).temp i).val = physical k m n (labelBits k+i.val) := by
  rw [response_temp,physical_after]
  exact temp_number i

theorem fresh_number (k m : ℕ) (j : Fin (n+1)) :
    ((responseBank k m j).extra).val = labelBits k := rfl

def chronological (k m n j i : ℕ) (r : Step) : View :=
  if i < pairNodes k m then
    locate (labelBits k) (labelBits k+1+j) (physical k m n (labelBits k+i)) (physical k m n) r
  else (0,1,2,true,false)

variable {r : ℕ → Step} {o : ℕ → ℕ} {p : ReplyProgram k m}
theorem chronological_command (j : Fin (n+1)) (hp : Layout (n:=labelBits k) (m:=m) (t:=pairNodes k m) id r o p) (i : ℕ) :
    recordTap (@tapAt (replyWidth k m n) (wide_response k m n) (traceOf p (responseBank k m j)).cmds i) =
      chronological k m n j.val i (r i) := by
  have h := hp (replyWidth k m n) (responseBank k m j) (physical k m n) (input_address (k:=k) (m:=m) (n:=n) j) (temp_address (k:=k) (m:=m) (n:=n) j)
    (@idleTap (replyWidth k m n) (wide_response k m n))
  rw [chronological]
  split
  · rename_i hi
    have ht := h.1 ⟨i,hi⟩
    have hx : ((responseBank k m j).target 0).val = labelBits k+1+j.val := by
      rw [response_target]
      change labelBits k+1+(0*(n+1)+j.val) = _
      rw [Nat.zero_mul,Nat.zero_add]
    rw [fresh_number,hx] at ht
    exact ht
  · rename_i hi
    have he : (traceOf p (responseBank k m j)).cmds.length ≤ i := by rw [traceOf_count]; exact Nat.le_of_not_gt hi
    rw [tapAt,List.getD_eq_getElem?_getD,List.getElem?_eq_none he]
    rfl

theorem chronological_source (j : Fin (n+1)) (hp : Layout (n:=labelBits k) (m:=m) (t:=pairNodes k m) id r o p) (i : Fin (m+1)) :
    ((traceOf p (responseBank k m j)).send.src i).val = physical k m n (o i.val) :=
  (hp (replyWidth k m n) (responseBank k m j) (physical k m n) (input_address (k:=k) (m:=m) (n:=n) j) (temp_address (k:=k) (m:=m) (n:=n) j)
    (@idleTap (replyWidth k m n) (wide_response k m n))).2 i

variable {s b v l j i : ℕ → ℕ}

def pointer (b h i : ℕ) := if i < b then i else b+1+h+(i-b)

theorem pointer_fast (hb : Fast b) (hs : Fast s) (hi : Fast i) :
    Fast (fun q => pointer (b q) (s q) (i q)) :=
  A2TM.choose (p:=fun q => i q < b q) (nat_lt.comp (hi.pair hb)) hi
    (nplus (nplus (succ_fast.comp hb) hs) (nat_sub.comp (hi.pair hb)))

theorem physical_fast (hs : Fast s) (hb : Fast b) (hv : Fast v) (hi : Fast i) :
    Fast (fun q => physical (s q) (b q) (v q) (i q)) := by
  have he (q : ℕ) : physical (s q) (b q) (v q) (i q) =
      pointer (labelBits (s q)) (area (b q) (v q)) (i q) := rfl
  rw [funext he]
  exact pointer_fast (labelBits_fast.comp hs) (area_fast hb hv) hi

theorem record_fast (hs : Fast s) (hb : Fast b) (hv : Fast v) (hj : Fast j) (hi : Fast i)
    {z : ℕ → Step} (hz : Fast z) :
    Fast (fun q => chronological (s q) (b q) (v q) (j q) (i q) (z q)) := by
  have hl := labelBits_fast.comp hs
  have hg := nplus (succ_fast.comp hl) hj
  have hd := physical_fast hs hb hv (nplus hl hi)
  have hx := physical_fast hs hb hv hz.snd.snd.fst
  have hy := physical_fast hs hb hv hz.snd.snd.snd
  have hf := hl.pair (hg.pair (hd.pair ((fast_const true).pair hz.snd.fst)))
  have he := hx.pair (hg.pair (hd.pair (fast_const (false,true))))
  have hn := hx.pair (hy.pair (hd.pair (fast_const (false,false))))
  have hp := nat_lt.comp (hi.pair (pairNodes_fast hs hb))
  exact A2TM.choose hp (hz.fst.branch hf (A2TM.choose (nat_eq.comp (hx.pair hy)) he hn))
    (fast_const (0,1,2,true,false))

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Pulse
section

/-! # Actual parity pulses and exact ancilla reset at every contraction subcall -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open HaarFinalParam
open PaddedPhysical (countPower SetZero)
variable {j K L d price b B : ℕ} {A a y δ : ℝ}

theorem pulse_call (e : g*r = 2^bits L countPower d) (hj : 1 ≤ j) (h : j ≤ g*r)
    (i : Fin 2) (t : ℝ)
    (hb : ∃ M, ∃ hw : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      V.length ≤ B ∧ ∀ x : States k l g r, SetZero x → ‖x‖ = 1 →
        ‖defect V hw (data k l e x) (data k l e (target k l g r true t x))‖ ≤ δ) :
    ∃ M, ∃ hw : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      V.length ≤ 2*parityCost k (bits L countPower d) + B ∧
      ∀ x : States k l g r, SetZero x ∧ ‖x‖ = 1 →
        ‖defect V hw (data k l e x) (data k l e ((pulseFlow k l h).P i t x))‖ ≤ δ := by
  obtain ⟨M,hw,V,hV,hv⟩ := hb
  by_cases hi : i = 0
  · refine ⟨M,hw,V,hV.trans (Nat.le_add_left ..),?_⟩
    intro x hx
    rw [pulse_actual,if_pos hi]
    exact hv x hx.1 hx.2
  obtain ⟨C,hC,hc⟩ := parity_circuit k l e h hj
  refine ⟨M,hw,surround hw C V,?_,?_⟩
  · rw [surround_length]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 hC) hV
  intro x hx
  have hh := hv (parity k l (g*r) (inside h) x) (parity_zero h x hx.1)
    ((ContinuousLinearMap.norm_map_of_mem_unitary (parity_unitary _ _ _ _) x).trans hx.2)
  rw [surround_norm (le_refl _) hw,ReachPad_self,ReachPad_self,pulse_actual,if_neg hi]
  simp only [data,hc,parity_squared]
  exact hh

theorem sequence_circuit
    (e : g*r = 2^bits L countPower d) (hj : 1 ≤ j) (h : j ≤ g*r)
    (p : FourierSchur.Pulse.Word (Fin 2))
    (hb : ∀ z ∈ p, ∃ M, ∃ hw : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      V.length ≤ B ∧ ∀ x : States k l g r, SetZero x → ‖x‖ = 1 →
        ‖defect V hw (data k l e x) (data k l e (target k l g r true z.2 x))‖ ≤ δ) :
    ∃ M, ∃ hw : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      V.length ≤ p.length*(2*parityCost k (bits L countPower d)+B) ∧
      ∀ x : States k l g r, SetZero x ∧ ‖x‖ = 1 →
        ‖defect V hw (data k l e x)
          (data k l e (Duhamel.evolve (pulseFlow k l h) p 1 x))‖ ≤ p.length * δ :=
  serial (E:=States k l g r) (pulseFlow k l h) (fun x => SetZero x ∧ ‖x‖ = 1) (data k l e)
    (fun i t x hx => ⟨pulse_zero h i t x hx.1, ((pulseFlow k l h).norm i t x).trans hx.2⟩)
    p (fun z hz => pulse_call (k:=k) (l:=l) e hj h z.1 z.2 (hb z hz))

theorem data_dist (e : g*r = 2^bits L countPower d) (x y : States k l g r) :
    ‖data k l e x - data k l e y‖ = ‖x-y‖ := by
  rw [data,data,← map_sub,LinearIsometryEquiv.norm_map]
  rfl

theorem adjust {M : ℕ} (e : g*r = 2^bits L countPower d)
    (hw : dataSize k l (bits L countPower d) ≤ M) (V : Circuit M)
    (x y z : States k l g r) :
    ‖defect V hw (data k l e x) (data k l e z)‖ ≤
      ‖defect V hw (data k l e x) (data k l e y)‖ + ‖y-z‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ReachPad hw (data k l e y)) _).trans ?_
  rw [← map_sub (ReachPad hw) (data k l e y),LinearIsometry.norm_map,data_dist]
  exact le_rfl

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Small Uniform Chronology Issue
section

/-! # A single indexed gate machine for all tapes with binary instruction fields -/
set_option autoImplicit false
set_option maxHeartbeats 9000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

theorem tap_fields {w : ℕ → ℕ} {t : ∀ q, Tap (w q)}
    (h : Fast (fun q => recordTap (t q))) : TapFast t :=
  ⟨h.fst,h.snd.fst,h.snd.snd.fst,h.snd.snd.snd.fst,h.snd.snd.snd.snd⟩

variable {s b v : ℕ → ℕ} {j : ∀ q, Fin (v q+1)}
variable {r : ℕ → ℕ → Step} {o : ℕ → ℕ → ℕ} {p : ∀ q, ReplyProgram (s q) (b q)}

theorem use_fast {α : Type} [Data α] {a b : ℕ → α} (h : ∀ i, a i = b i) (hb : Fast b) :
    Fast a := (funext h).symm ▸ hb

def Issued (h : 3 ≤ N) (e : BankMap n m t N) (p : Program n (m+1) t)
    (f : ℕ → View) (g : ℕ → ℕ) : Prop :=
  (∀ i, recordTap (tapAt h (traceOf p e).cmds i) = f i) ∧
    (∀ i, ((traceOf p e).send.src i).val = g i.val)

theorem issued_at {r₀ : ℕ → Step} {o₀ : ℕ → ℕ} {P : ReplyProgram k m}
    (J : Fin (n+1)) (hP : Layout (n:=labelBits k) (m:=m) (t:=pairNodes k m) id r₀ o₀ P) :
    Issued (wide_response k m n) (responseBank k m J) P
      (fun i => chronological k m n J.val i (r₀ i)) (fun i => physical k m n (o₀ i)) :=
  ⟨chronological_command J hP,chronological_source J hP⟩

theorem read_binary {w l t r : ℕ → ℕ}
    (h : ∀ q, 3 ≤ w q) (e : ∀ q, BankMap (l q) (r q) (t q) (w q))
    (p : ∀ q, Program (l q) (r q+1) (t q)) (f : ℕ → ℕ → View) (g : ℕ → ℕ → ℕ)
    (hc : ∀ q, Issued (h q) (e q) (p q) (f q) (g q))
    (hf : Fast (fun z : ℕ => f z.unpair.1 z.unpair.2))
    (hg : Fast (fun z : ℕ => g z.unpair.1 (min z.unpair.2 (r z.unpair.1)))) :
    NANDFields h e p := by
  refine ⟨?_,?_⟩
  · apply tap_fields
    exact use_fast (fun z : ℕ => (hc z.unpair.1).1 z.unpair.2) hf
  · exact use_fast (fun z : ℕ => (hc z.unpair.1).2 (item (r z.unpair.1) z.unpair.2)) hg

theorem chronological_read
    (hp : ∀ q, Layout (n:=labelBits (s q)) (m:=b q) (t:=pairNodes (s q) (b q)) id (r q) (o q) (p q))
    (hf : Fast (fun z : ℕ => chronological (s z.unpair.1) (b z.unpair.1) (v z.unpair.1)
      (j z.unpair.1).val z.unpair.2 (r z.unpair.1 z.unpair.2)))
    (hg : Fast (fun z : ℕ => physical (s z.unpair.1) (b z.unpair.1) (v z.unpair.1)
      (o z.unpair.1 (min z.unpair.2 (b z.unpair.1))))) :
    replySources (s:=s) (r:=b) (v:=v) j p := by
  exact (read_binary (w:=fun q => replyWidth (s q) (b q) (v q))
      (l:=fun q => labelBits (s q)) (r:=b) (t:=fun q => pairNodes (s q) (b q))
      (fun q => wide_response (s q) (b q) (v q))
      (fun q => responseBank (s q) (b q) (j q)) p
      (fun q i => chronological (s q) (b q) (v q) (j q).val i (r q i))
      (fun q i => physical (s q) (b q) (v q) (o q i))
      (fun q => issued_at (j q) (hp q)) hf hg)
theorem chronological_fields (hs : Fast s) (hb : Fast b) (hv : Fast v)
    (hj : Fast (fun q => (j q).val)) (hp : ∀ q, Layout (n:=labelBits (s q)) (m:=b q) (t:=pairNodes (s q) (b q)) id (r q) (o q) (p q))
    (hr : Fast (fun z : ℕ => r z.unpair.1 z.unpair.2))
    (ho : Fast (fun z : ℕ => o z.unpair.1 (min z.unpair.2 (b z.unpair.1)))) :
    replySources (s:=s) (r:=b) (v:=v) j p := by
  have hf := record_fast (hs.comp TMPair.unpair.fst) (hb.comp TMPair.unpair.fst)
    (hv.comp TMPair.unpair.fst) (hj.comp TMPair.unpair.fst) TMPair.unpair.snd hr
  have hg := physical_fast (hs.comp TMPair.unpair.fst) (hb.comp TMPair.unpair.fst)
    (hv.comp TMPair.unpair.fst) ho
  exact chronological_read (j:=j) hp hf hg

theorem from_chronological (hs : Fast s) (hb : Fast b) (hv : Fast v)
    (hj : Fast (fun q => (j q).val)) (hp : ∀ q, Layout (n:=labelBits (s q)) (m:=b q) (t:=pairNodes (s q) (b q)) id (r q) (o q) (p q))
    (hr : Fast (fun z : ℕ => r z.unpair.1 z.unpair.2))
    (ho : Fast (fun z : ℕ => o z.unpair.1 (min z.unpair.2 (b z.unpair.1)))) :
    SlotFast (s:=s) (r:=b) (v:=v) j p := by
  exact from_sources (s:=s) (r:=b) (v:=v) (j:=j) (p:=p) hs hb hv hj
    (chronological_fields hs hb hv hj hp hr ho)

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Restricted
section

/-! # Complete digital swap or restricted contraction at the rescaled time -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open HaarFinalParam
open PaddedPhysical (countPower SetZero)
variable {j K L d price : ℕ} {A a y : ℝ}

def restrictedPrice (k l g r L d price : ℕ) (a A : ℝ) :=
  L^bill A a * (2*parityCost k (bits L countPower d)+blockPrice k l g r L d price a (A+1+1))

theorem block_le_price (hL : 240 ≤ L) :
    blockPrice k l g r L d price a (A+1+1) ≤ restrictedPrice k l g r L d price a A := by
  have hp : 0 < L := by omega
  exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (pow_pos hp _))

theorem finite_restricted
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (hd : 1 ≤ d) (hD : (d:ℝ) ≤ Real.exp (a*L)) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (he : (2*bill A a)^2 ≤ L) (hj : 1 ≤ j) (h : j ≤ g*r) (dual : Bool)
    (hy : |y| ≤ ((g*r:ℕ):ℝ)/d)
    (hf : ∀ t : ℝ, |t| ≤ ((g*r:ℕ):ℝ)/d →
      finiteTrajectory.{0} hg hr k l a (A+1+1+1) (designCoefficient a) price dual false t) :
    let e := size_eq hg hr
    ∃ M, ∃ hw : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      V.length ≤ restrictedPrice k l g r L d price a A ∧
      ∀ x : States k l g r, SetZero x → ‖x‖ = 1 →
        ‖defect V hw (data k l e x)
          (data k l e (QueryPrecision.evolution (restricted k l h dual) (g*r:ℕ) y x))‖ ≤
          Real.exp (-A*L) := by
  intro e
  have hb (t : ℝ) (ht : |t| ≤ ((g*r:ℕ):ℝ)/d) :=
    finite_block (k:=k) (l:=l) (A:=A+1+1) hg hr hL ha (by linarith) hD hk hk' dual t (hf t ht)
  cases dual
  · obtain ⟨M,hw,V,hV,hv⟩ := hb y hy
    refine ⟨M,hw,V,hV.trans (block_le_price hL),?_⟩
    intro x hx hn
    exact (hv x hx hn).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
  · let p := sequence L (A+1) (a+1) y
    have hs' := (chosen_regime hL ha hD hg hr).2.1
    have hd' : d ≤ g*r := width_le hg hr
    have ht : 1 ≤ ((g*r:ℕ):ℝ)/d :=
      (one_le_div (by exact_mod_cast hd : (0:ℝ) < d)).mpr (by exact_mod_cast hd')
    obtain ⟨hp,hs⟩ := sequence_cost hL hd e hy (A+1) (a+1)
    obtain ⟨M,hw,V,hV,hv⟩ := sequence_circuit (k:=k) (l:=l) e hj h p
      (fun z hz => hb z.2 ((hs z hz).trans ht))
    refine ⟨M,hw,V,hV.trans (Nat.mul_le_mul_right _ hp),?_⟩
    intro x hx hn
    have hprog := (contraction_program h hL hd e hs' hy (bill_exponent he) x hn).2.2
    exact (adjust e hw V x (Duhamel.evolve (pulseFlow k l h) p 1 x) _).trans
      ((add_le_add (hv x ⟨hx,hn⟩) hprog).trans (error_sum hL he hp))

theorem finite_original
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (hd : 1 ≤ d) (hD : (d:ℝ) ≤ Real.exp (a*L)) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (he : (2*bill A a)^2 ≤ L) (hj : 1 ≤ j) (h : j ≤ d) (dual : Bool)
    {x : ℝ} (hx : |x| ≤ 1)
    (hf : ∀ t : ℝ, |t| ≤ ((g*r:ℕ):ℝ)/d →
      finiteTrajectory.{0} hg hr k l a (A+1+1+1) (designCoefficient a) price dual false t) :
    let e := size_eq hg hr
    let hw := width_le hg hr
    let f := fun v => data k l e (pad k l (inside (h.trans hw)) hw v)
    ∃ M, ∃ hp : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      V.length ≤ restrictedPrice k l g r L d price a A ∧
      ∀ v : HaarPair.Space k l j d, ‖v‖ = 1 →
        ‖defect V hp (f v) (f (QueryPrecision.evolution (interaction k l j d dual) d x v))‖ ≤
          Real.exp (-A*L) := by
  intro e hw f
  have hs : 0 < g*r := hd.trans hw
  obtain ⟨M,hp,V,hV,hv⟩ := finite_restricted (k:=k) (l:=l)
    hg hr hL ha hA hd hD hk hk' he hj (h.trans hw) dual (PaddedTime.rescale hx (g*r) d) hf
  refine ⟨M,hp,V,hV,?_⟩
  intro v hn
  have hu := hv (pad k l (inside (h.trans hw)) hw v) (pad_setZero _ hw v) ((pad_norm _ hw v).trans hn)
  rw [exact_evolution _ hw hs] at hu
  exact hu

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Small Uniform Chronology Family
section

/-! # From a binary formula for each NAND address to the physical two-block family -/
set_option autoImplicit false
set_option maxHeartbeats 105000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open SmallValid (Raw)
abbrev Scripts := ℕ → ℕ → ℕ → ℕ → Step
abbrev Outputs := ℕ → ℕ → ℕ → ℕ → ℕ

def ScriptSafe (r : Scripts) (o : Outputs) :=
  ∀ k i j, Live (labelBits k) (pairNodes k (subRows k)) (r k i j) ∧
    Results (labelBits k) (subRows k) (pairNodes k (subRows k)) (o k i j)
def ScriptAnswer (r : Scripts) (o : Outputs) :=
  ∀ k, ∀ hk : 0 < k, ∀ i (j : Fin (subCols k+1)) (z : Raw k), ∃ x : ℕ → Bool,
    (∀ a : Fin (labelBits k), BitCircuit.code (A:=Raw k) z a = x a.val) ∧
    Runs (labelBits k) (pairNodes k (subRows k)) (r k i j.val) x ∧
    ∀ l : Fin (subRows k+1), x (o k i j.val l.val) = responsesAt (blocksOf hk) i z j l

def BinaryRows {α : Type} [Data α] (r : ℕ → ℕ → ℕ → ℕ → α) :=
  ∀ {a b c d : ℕ → ℕ}, Fast a → Fast b → Fast c → Fast d →
    Fast (fun q => r (a q) (b q) (c q) (d q))

variable {r : Scripts} {o : Outputs}

def compileAt (h : ScriptSafe r o) (k i j : ℕ) : ReplyProgram k (subRows k) :=
  (lower_chronology (h k i j).1 (h k i j).2 id).choose

def compileAll (h : ScriptSafe r o) : Programs := fun k i j => compileAt h k i j.val

theorem compileAll_valid (h : ScriptSafe r o) (hr : ScriptAnswer r o) :
    ProgramsValid (compileAll h) := by
  intro k hk i j z
  obtain ⟨v,hv,he,hf⟩ := hr k hk i j z
  have hp := (lower_chronology (h k i j.val).1 (h k i j.val).2 id).choose_spec.1
  exact funext fun l => (hp v _ hv he l).trans (hf l)

theorem compileAll_layout (h : ScriptSafe r o) (k i j : ℕ) :
    Layout (n:=labelBits k) (m:=subRows k) (t:=pairNodes k (subRows k)) id (r k i j) (o k i j) (compileAt h k i j) :=
  (lower_chronology (h k i j).1 (h k i j).2 id).choose_spec.2

theorem compileAll_fast (h : ScriptSafe r o) (hr : BinaryRows r) (ho : BinaryRows o) :
    ProgramsFast (compileAll h) := by
  let K := fun z : ℕ => z.unpair.1.unpair.1
  let I := fun z : ℕ => z.unpair.1.unpair.2
  let J := fun z : ℕ => item (subCols (K z)) z.unpair.2
  have hK : Fast K := TMPair.unpair.fst.comp TMPair.unpair.fst
  have hI : Fast I := TMPair.unpair.snd.comp TMPair.unpair.fst
  have hJ : Fast (fun z => (J z).val) := min_binary TMPair.unpair.snd (subCols_fast.comp hK)
  have hm := subRows_fast.comp hK
  apply from_chronological (s:=K) (b:=fun z => subRows (K z)) (v:=fun z => subCols (K z))
    (j:=J) (r:=fun z => r (K z) (I z) (J z).val) (o:=fun z => o (K z) (I z) (J z).val)
    (p:=fun z => compileAt h (K z) (I z) (J z).val)
    hK hm (subCols_fast.comp hK) hJ (fun z => compileAll_layout h _ _ _)
  · exact hr (hK.comp TMPair.unpair.fst) (hI.comp TMPair.unpair.fst)
      (hJ.comp TMPair.unpair.fst) TMPair.unpair.snd
  · exact ho (hK.comp TMPair.unpair.fst) (hI.comp TMPair.unpair.fst)
      (hJ.comp TMPair.unpair.fst) (min_binary TMPair.unpair.snd (hm.comp TMPair.unpair.fst))

theorem chronological_queries (h : ScriptSafe r o) (hr : ScriptAnswer r o)
    (hf : BinaryRows r) (hg : BinaryRows o) :
    QueryValid (compilePairs (compileAll h)) ∧ QueryGenerated (compilePairs (compileAll h)) :=
  ⟨compilePairs_valid (compileAll_valid h hr),compilePairs_uniform (compileAll_fast h hf hg)⟩

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Input
section

/-! # Static address changes and the original binary word registers with clean work qubits -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open NandCompiler (ket zeros expand)
open Control (flat pack)
open PulseRoutePlace (relabel relabel_length padWires transport_ket defect_norm)
variable {j s b M N w : ℕ}

theorem expand_encode (e : s = 2^b) (x : HaarPair.Joint k l (2*s)) :
    pairEncode k l e x = ∑ i, x i • ket ((pairIndex k l e).symm i) := by
  refine (expand (pairEncode k l e x)).symm.trans ?_
  exact Fintype.sum_equiv (pairIndex k l e) _ _ (fun i => by
    rw [pairEncode_apply,Equiv.symm_apply_apply])

def raw (k l j : ℕ) (x : HaarPair.Joint k l j) := wordRegister (Words k l j) x

theorem expand_state (e : s = 2^b) (h : j ≤ s) (x : HaarPair.Joint k l j) :
    PulseRoutePlace.transport (expandWires k l e h)
      (clean _ (zeroBitsCount k l j b) (raw k l j x)) =
      pairEncode k l e (padJoint k l (inside h) x) := by
  rw [expand_encode]
  change PulseRoutePlace.transport (expandWires k l e h)
    (ShuffleLift.slot (flat _ _) (zeros _) (∑ i, x i • ket (code i))) = _
  simp only [map_sum,map_smul,ShuffleLift.slot_ket,transport_ket]
  refine Fintype.sum_of_injective _ (pairWords k l (inside h)).injective _ _ ?_ ?_
  · intro y hy
    rw [padJoint_out _ _ _ hy,zero_smul]
  · rintro ⟨u,v⟩
    have hp : padJoint k l (inside h) x (pairWords k l (inside h) (u,v)) = x (u,v) :=
      padJoint_read (inside h) x u v
    rw [hp,← expand_word e h (u,v),Equiv.symm_apply_apply]

theorem expand_size (k l : ℕ) (e : s = 2^b) (h : j ≤ s) :
    rawBits k l j + zeroBitsCount k l j b = dataSize k l b := by
  simpa using Fintype.card_congr (expandWires k l e h)

theorem original_room (e : s = 2^b) (h : j ≤ s) (hw : dataSize k l b ≤ M) :
    rawBits k l j ≤ M := ((Nat.le_add_right _ _).trans_eq (expand_size k l e h)).trans hw

def unpadCircuit (e : s = 2^b) (h : j ≤ s) (hw : dataSize k l b ≤ M) (V : Circuit M) :=
  relabel (padWires (expandWires k l e h).symm (M-dataSize k l b)
    (Nat.add_sub_of_le hw) (by rw [expand_size k l e h,Nat.add_sub_of_le hw])) V

theorem unpad_length (e : s = 2^b) (h : j ≤ s) (hw : dataSize k l b ≤ M) (V : Circuit M) :
    (unpadCircuit e h hw V).length = V.length := relabel_length _ _

theorem unpad_norm (e : s = 2^b) (h : j ≤ s) (hw : dataSize k l b ≤ M)
    (V : Circuit M) (x y : HaarPair.Joint k l j) :
    ‖defect (unpadCircuit e h hw V) (original_room e h hw) (raw k l j x) (raw k l j y)‖ =
      ‖defect V hw (pairEncode k l e (padJoint k l (inside h) x))
        (pairEncode k l e (padJoint k l (inside h) y))‖ := by
  let S := expandWires k l e h
  have hp (z : HaarPair.Joint k l j) : PulseRoutePlace.transport S.symm
      (pairEncode k l e (padJoint k l (inside h) z)) =
        ReachPad (Nat.le_add_right (rawBits k l j) (zeroBitsCount k l j b)) (raw k l j z) := by
    rw [← expand_state,ReachPad_add]
    apply PiLp.ext
    intro i
    rw [PulseRoutePlace.transport_apply,PulseRoutePlace.transport_apply]
    unfold S
    simp only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
  have hs := (expand_size k l e h).le.trans hw
  have ht := defect_norm S.symm (M-dataSize k l b) (Nat.add_sub_of_le hw)
    (show rawBits k l j + zeroBitsCount k l j b + (M-dataSize k l b) = M by
      rw [expand_size k l e h,Nat.add_sub_of_le hw]) hw hs V
    (pairEncode k l e (padJoint k l (inside h) x)) (pairEncode k l e (padJoint k l (inside h) y))
  rw [hp,hp,defect,ReachPad_comp,ReachPad_comp] at ht
  exact ht

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Small Uniform Chronology Loop
section

/-! # Total execution and exact slicing of a bounded straight-line program -/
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

variable {r : ℕ → Step} {v : ℕ → Bool}

theorem lives_piece (h : Live n t r) (a b : ℕ) (hb : a+b ≤ t) :
    Live (n+a) b (fun i => r (a+i)) := by
  intro i hi
  rw [Nat.add_assoc]
  exact h _ (by omega)

theorem runs_piece (h : Runs n t r v) (a b : ℕ) (hb : a+b ≤ t) :
    Runs (n+a) b (fun i => r (a+i)) v := by
  intro i hi
  rw [Nat.add_assoc]
  exact h _ (by omega)

theorem value_fixed {s : Step} {w : ℕ → Bool} (h : permitted n s)
    (hw : ∀ i < n, v i = w i) : valueAt v s = valueAt w s := by
  unfold valueAt
  split
  · rfl
  · rename_i he
    obtain ⟨hx,hy⟩ := h (Bool.eq_false_iff.mpr he)
    rw [hw _ hx,hw _ hy]

theorem execute (h : Live n t r) (x : ℕ → Bool) :
    ∃ v, (∀ i < n, v i = x i) ∧ Runs n t r v := by
  induction t with
  | zero => exact ⟨x,fun _ _ => rfl,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ t ih =>
    obtain ⟨v,hv,he⟩ := ih (fun i hi => h i (by omega))
    let w := Function.update v (n+t) (valueAt v (r t))
    have hprev (i : ℕ) (hi : i < n+t) : w i = v i := Function.update_of_ne hi.ne _ _
    refine ⟨w,fun i hi => (hprev i (by omega)).trans (hv i hi),?_⟩
    intro i hi
    rw [value_fixed (h i hi) (fun j hj => hprev j (by omega))]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi'|rfl
    · exact (hprev _ (by omega)).trans (he i hi')
    · exact Function.update_self _ _ _

def tile (s : ℕ) (f : ℕ → ℕ → Step) (i : ℕ) := f (i/s) (i%s)

theorem tile_at (f : ℕ → ℕ → Step) {s i : ℕ} (hi : i < s) (a : ℕ) :
    tile s f (s*a+i) = f a i := by
  have h := Nat.zero_lt_of_lt hi
  unfold tile
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ h,Nat.div_eq_of_lt hi,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]

theorem tile_safe {s : ℕ} {f : ℕ → ℕ → Step}
    (h : ∀ a < t, Live (n+s*a) s (f a)) :
    Live n (s*t) (tile s f) := by
  intro i hi
  have hp : 0 < s := Nat.pos_of_ne_zero (by intro he; simp [he] at hi)
  have hj : i/s < t := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [Nat.mul_comm])
  have h' := h _ hj _ (Nat.mod_lt i hp)
  rw [Nat.add_assoc,Nat.div_add_mod] at h'
  exact h'

theorem tile_run {s : ℕ} {f : ℕ → ℕ → Step}
    (h : Runs n (s*t) (tile s f) v) (a : ℕ) (ha : a < t) : Runs (n+s*a) s (f a) v := by
  have hb : s*a+s ≤ s*t := (Nat.mul_succ s a).symm.trans_le (Nat.mul_le_mul_left _ ha)
  intro i hi
  have hh := runs_piece h _ _ hb i hi
  dsimp only at hh
  rwa [tile_at f hi] at hh

variable {α : Type} [Data α] {s i : α → ℕ}
theorem tile_fast {f : α → ℕ → ℕ → Step} (hs : Fast s) (hi : Fast i)
    (h : ∀ {a b : α → ℕ}, Fast a → Fast b → Fast (fun q => f q (a q) (b q))) :
    Fast (fun q => tile (s q) (f q) (i q)) :=
  h (TMDiv.nat_div.comp (hi.pair hs)) (TMDiv.nat_mod.comp (hi.pair hs))

theorem fast_nand {x y : α → ℕ} (hx : Fast x) (hy : Fast y) :
    Fast (fun q => nand (x q) (y q)) :=
  (fast_const false).pair ((fast_const false).pair (hx.pair hy))

theorem fast_fixed {x : α → Bool} (hx : Fast x) :
    Fast (fun q => fixedStep (x q)) :=
  (fast_const true).pair (hx.pair (fast_const ((0,0) : ℕ × ℕ)))

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Time Schedule
section

/-! # Controlled digit circuits on a common workspace, with retained amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained
open Model Control PulseGrid PulseCompact
open GridFlagAux (turn)
variable {E : Type} [NormedAddCommGroup E] {p n N B : ℕ} {δ : ℝ}

theorem common_width (w : Fin p → ℝ) (f : E → Space n) (T : ℝ → E → E)
    (h : ∀ i, ∃ M, ∃ hw : n ≤ M, ∃ V : Circuit M,
      V.length ≤ B ∧ ∀ v, ‖defect V hw (f v) (f (T (w i) v))‖ ≤ ‖v‖*δ) :
    ∃ M, ∃ hw : n ≤ M, ∃ V : Fin p → Circuit M, ∀ i,
      (V i).length ≤ B ∧ ∀ v, ‖defect (V i) hw (f v) (f (T (w i) v))‖ ≤ ‖v‖*δ := by
  choose M hw V hV using h
  let N := max n (Finset.univ.sup M)
  have hn : n ≤ N := le_max_left ..
  have hi (i : Fin p) : M i ≤ N :=
    (Finset.le_sup (f:=M) (Finset.mem_univ i)).trans (le_max_right ..)
  refine ⟨N,hn,fun i => extendCircuit (hi i) (V i),fun i => ⟨?_,?_⟩⟩
  · exact (extend_length _ _).trans_le (hV i).1
  · intro v
    exact (extend_defect (hw i) (hi i) (V i) _ _).trans_le ((hV i).2 v)

def front (p N : ℕ) := turn (flat p N)

def tick (V : Circuit N) (b : Bool) : Circuit N := if b then V else []

theorem controlled_digit (i : Fin p) (V : Circuit N) :
    ∃ D : Circuit (p+N), D.length ≤ 22*V.length ∧
      ∀ ψ t, split (front p N) (run D ψ) t =
        run (tick V (t i)) (split (front p N) ψ t) := by
  obtain ⟨C,hC,hc⟩ := controlled_circuit V true
  let L := front p N
  refine ⟨place (promote L (bitLayout i)) C,(place_length _ _).trans_le hC,?_⟩
  intro ψ t
  rw [promote_control L (bitLayout i) (run V) true C hc,bitLayout_index]
  cases t i <;> rfl

def selected (V : Fin p → Circuit N) (t : Bits p) (is : List (Fin p)) :=
  is.flatMap fun i => tick (V i) (t i)

theorem selected_cons (V : Fin p → Circuit N) (t : Bits p) (i : Fin p) (is : List (Fin p)) :
    selected V t (i::is) = tick (V i) (t i) ++ selected V t is := by
  rw [selected,List.flatMap_cons]; rfl

theorem controlled_list (V : Fin p → Circuit N) (hV : ∀ i, (V i).length ≤ B) (is : List (Fin p)) :
    ∃ C : Circuit (p+N), C.length ≤ is.length * (22*B) ∧
      ∀ ψ t, split (front p N) (run C ψ) t =
        run (selected V t is) (split (front p N) ψ t) := by
  induction is with
  | nil => exact ⟨[],Nat.zero_le _,fun _ _ => rfl⟩
  | cons i is ih =>
    obtain ⟨C,hC,hc⟩ := ih
    obtain ⟨D,hD,hd⟩ := controlled_digit i (V i)
    refine ⟨D++C,?_,?_⟩
    · rw [append_cost,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add hC (hD.trans (Nat.mul_le_mul_left 22 (hV i)))
    · intro ψ t
      rw [run_append,hc,hd,selected_cons,run_append]

theorem tick_bound (w : ℝ) (T : ℝ → E → E) (h₀ : ∀ v, T 0 v = v)
    (f : E → Space n) (hw : n ≤ N) (V : Circuit N) (hδ : 0 ≤ δ)
    (hV : ∀ v, ‖defect V hw (f v) (f (T w v))‖ ≤ ‖v‖ * δ) (v : E) (b : Bool) :
    ‖defect (tick V b) hw (f v) (f (T (if b then w else 0) v))‖ ≤ ‖v‖ * δ := by
  cases b
  · simp [tick,defect,Model.run,h₀,mul_nonneg (norm_nonneg v) hδ]
  · exact hV v

theorem selected_error (w : Fin p → ℝ) (T : ℝ → E → E)
    (h₀ : ∀ v, T 0 v = v) (hadd : ∀ s t v, T (s+t) v = T s (T t v))
    (hn : ∀ s v, ‖T s v‖ = ‖v‖) (f : E → Space n) (hw : n ≤ N)
    (V : Fin p → Circuit N) (hδ : 0 ≤ δ)
    (hV : ∀ i v, ‖defect (V i) hw (f v) (f (T (w i) v))‖ ≤ ‖v‖ * δ)
    (t : Bits p) (is : List (Fin p)) (v : E) :
    ‖defect (selected V t is) hw (f v) (f (T (angle w t is) v))‖ ≤ ‖v‖ * (is.length * δ) := by
  induction is generalizing v with
  | nil => simp [selected,angle,h₀,defect,Model.run]
  | cons i is ih =>
    let a := if t i then w i else 0
    have ha : angle w t (i::is) = angle w t is + a := by
      simp only [angle,a,List.map_cons,List.sum_cons,add_comm]
    have h₁ := tick_bound (w i) T h₀ f hw (V i) hδ (hV i) v (t i)
    have h₂ := ih (T a v)
    rw [hn] at h₂
    rw [ha,hadd,selected_cons,defect,run_append]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (run (selected V t is) (ReachPad hw (f (T a v)))) _).trans ?_
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    refine (add_le_add h₁ h₂).trans_eq ?_
    rw [List.length_cons,Nat.cast_succ]
    ring

end FourierSchur.OriginalAlphabet.Retained

end
end

-- Small Uniform Chronology Logic
section

/-! # Explicit addressed NAND rows for a comparison step and a controlled data selector -/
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

variable {x y c : ℕ} {v : ℕ → Bool}

def cmpBody (n x y c i : ℕ) : Step :=
  if i = 0 then nand x y else
  if i = 1 then nand x n else
  if i = 2 then nand y n else
  if i = 3 then nand (n+1) (n+2) else
  if i = 4 then nand (n+3) (n+3) else
  if i = 5 then nand (n+4) c else
  nand (n+5) (n+2)

def selectBody (n x y c i : ℕ) : Step :=
  if i = 0 then nand c c else
  if i = 1 then nand c x else
  if i = 2 then nand n y else
  nand (n+1) (n+2)

theorem cmp_safe (hx : x < n) (hy : y < n) (hc : c < n) :
    Live n 7 (cmpBody n x y c) := by
  intro i hi
  interval_cases i <;> norm_num [permitted,cmpBody,nand] <;> omega

theorem select_safe (hx : x < n) (hy : y < n) (hc : c < n) :
    Live n 4 (selectBody n x y c) := by
  intro i hi
  interval_cases i <;> norm_num [permitted,selectBody,nand] <;> omega

theorem cmp_result (h : Runs n 7 (cmpBody n x y c) v) :
    v (n+6) = if v x = v y then v c else v y := by
  have h₀ : v n = !(v x && v y) := h 0 (by decide)
  have h₁ : v (n+1) = !(v x && v n) := h 1 (by decide)
  have h₂ : v (n+2) = !(v y && v n) := h 2 (by decide)
  have h₃ : v (n+3) = !(v (n+1) && v (n+2)) := h 3 (by decide)
  have h₄ : v (n+4) = !(v (n+3) && v (n+3)) := h 4 (by decide)
  have h₅ : v (n+5) = !(v (n+4) && v c) := h 5 (by decide)
  have h₆ : v (n+6) = !(v (n+5) && v (n+2)) := h 6 (by decide)
  rw [h₆,h₅,h₄,h₃,h₂,h₁,h₀]
  cases v x <;> cases v y <;> cases v c <;> rfl

theorem select_result (h : Runs n 4 (selectBody n x y c) v) :
    v (n+3) = if v c then v x else v y := by
  have h₀ : v n = !(v c && v c) := h 0 (by decide)
  have h₁ : v (n+1) = !(v c && v x) := h 1 (by decide)
  have h₂ : v (n+2) = !(v n && v y) := h 2 (by decide)
  have h₃ : v (n+3) = !(v (n+1) && v (n+2)) := h 3 (by decide)
  rw [h₃,h₂,h₁,h₀]
  cases v x <;> cases v y <;> cases v c <;> rfl

variable {α : Type} [Data α] {l a b d i : α → ℕ}
theorem fast_if_eq {z : ℕ} {β : Type} [Data β] {f g : α → β}
    (hi : Fast i) (hf : Fast f) (hg : Fast g) :
    Fast (fun q => if i q = z then f q else g q) :=
  A2TM.choose (p:=fun q => i q = z) (nat_eq.comp (hi.pair (fast_const z))) hf hg

theorem cmp_fast (hl : Fast l) (ha : Fast a) (hb : Fast b) (hd : Fast d) (hi : Fast i) :
    Fast (fun q => cmpBody (l q) (a q) (b q) (d q) (i q)) :=
  fast_if_eq (z:=0) hi (fast_nand ha hb)
    (fast_if_eq (z:=1) hi (fast_nand ha hl)
    (fast_if_eq (z:=2) hi (fast_nand hb hl)
    (fast_if_eq (z:=3) hi (fast_nand (nplus hl (fast_const 1)) (nplus hl (fast_const 2)))
    (fast_if_eq (z:=4) hi (fast_nand (nplus hl (fast_const 3)) (nplus hl (fast_const 3)))
    (fast_if_eq (z:=5) hi (fast_nand (nplus hl (fast_const 4)) hd)
      (fast_nand (nplus hl (fast_const 5)) (nplus hl (fast_const 2))))))))

theorem select_fast (hl : Fast l) (ha : Fast a) (hb : Fast b) (hd : Fast d) (hi : Fast i) :
    Fast (fun q => selectBody (l q) (a q) (b q) (d q) (i q)) :=
  fast_if_eq (z:=0) hi (fast_nand hd hd)
    (fast_if_eq (z:=1) hi (fast_nand hd ha)
    (fast_if_eq (z:=2) hi (fast_nand hl hb)
      (fast_nand (nplus hl (fast_const 1)) (nplus hl (fast_const 2)))))

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Rewire TM
section

/-! # Definition 2.1 under an effective relabeling of all active wires

Only the forward tape, the input parameters and the requested precision
are read. The transformed tape retains every numerator in the same order.
The machine calculates the two actual addresses for a binary gate and
only the first address for a unary gate. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Rewire
open Computability Model Model.Generation Control EffectiveLibraryBits EffectiveLibraryTime
open TMAdjointGate (Entry large fast_raw raw)
open TMAdjoint (rows packet code_rows)
open TMPlaceCore (cat fast_unsigned)
open TMList SKInput
open EffectiveLibraryInteger (tuple)
variable {η ι : Type} [Data η] {m n r : ℕ}

def gateTape (addr : η → ℕ → ℕ) (z : η × Entry) : Tape :=
  let e := z.2
  let a := unsigned (addr z.1 (TMParse.wire e.g 0))
  let b := unsigned (addr z.1 (TMParse.wire e.g 1))
  (if large e then [Γ'.bra] ++ unsigned 2 ++ (a ++ b)
    else [Γ'.bra] ++ unsigned 1 ++ a) ++ code e.A ++ [Γ'.ket]

theorem fast_gate {addr : η → ℕ → ℕ} (ha : Fast (fun z : η × ℕ => addr z.1 z.2)) :
    Fast (gateTape addr) := by
  have hi := fast_id (α:=η × Entry)
  have he := fast_raw.comp hi.snd
  have h₁ := fast_unsigned.comp (ha.comp (hi.fst.pair he.snd.fst))
  have h₂ := fast_unsigned.comp (ha.comp (hi.fst.pair he.snd.snd.fst))
  exact cat (cat (he.fst.branch (cat (fast_const _) (cat h₁ h₂)) (cat (fast_const _) h₁))
    he.snd.snd.snd) (fast_const _)

theorem gate_wire (e : Layout m n r) (g : Gate n) (a : ℕ → ℕ)
    (ha : ∀ i : Fin n, a i.val = (e (.inl i)).val) (j : ℕ) (hj : j < g.active) :
    a (TMParse.wire g j) = TMParse.wire (placeGate e g) j := by
  change a (TMParse.wire g (Fin.mk j hj).val) =
    TMParse.wire (placeGate e g) (Fin.mk j hj).val
  rw [TMParse.wire_valid g ⟨j,hj⟩,TMParse.wire_valid (placeGate e g) ⟨j,hj⟩]
  exact ha _

omit [Data η] in
theorem gate_correct (e : Layout m n r) (addr : η → ℕ → ℕ) (x : η)
    (ha : ∀ i : Fin n, addr x i.val = (e (.inl i)).val) (s : Slot n) (p : ℕ) :
    Describes p (placeGate e s.g) (gateTape addr (x,packet s p)) := by
  let g := placeGate e s.g
  refine ⟨s.read p,s.acc p,?_⟩
  refine Eq.trans ?_ (TMMatrix.record_eq g (s.read p)).symm
  rcases s.g.arity with h|h
  · rw [(TMParse.one_heading g h).1,← gate_wire e _ _ ha 0 (by omega)]
    simp only [gateTape,packet,large,h,show decide ((1:ℕ) = 2) = false by decide,
      Bool.false_eq_true,if_false]
    rfl
  · rw [TMParse.two_heading g h,← gate_wire e _ _ ha 0 (by omega),← gate_wire e _ _ ha 1 (by omega)]
    simp only [gateTape,packet,large,h,decide_true,if_true]
    rfl

omit [Data η] in
theorem records (e : Layout m n r) (addr : η → ℕ → ℕ) (x : η)
    (ha : ∀ i : Fin n, addr x i.val = (e (.inl i)).val) (L : List (Slot n)) (p : ℕ) :
    List.Forall₂ (Describes p) (place e (L.map Slot.g))
      (L.map fun s => gateTape addr (x,packet s p)) := by
  induction L with
  | nil => exact .nil
  | cons s L ih => exact .cons (gate_correct e addr x ha s p) ih

variable {params : Encoding ι Bool} {N M R : ι → ℕ} {C : ∀ x, Circuit (N x)}

theorem width_writes (h : Generation.Uniform params N C) :
    Writes (charge params C) (query params) (fun t => code (N t.1)) := by
  obtain ⟨y,hy,hs⟩ := (uniform_iff params C).mp h
  refine writes_congr (TMParse.number_fast.apply (u:=y) hy) ?_
  intro t
  obtain ⟨ts,_,ht⟩ := hs t
  rw [ht,TMParse.number_unsigned]

theorem uniform (h : Generation.Uniform params N C)
    (e : ∀ x, Layout (M x) (N x) (R x)) (header : ι → η)
    (hh : Writes (charge params C) (query params) (fun t => code (header t.1)))
    (size : η → ℕ) (hs : Fast size) (es : ∀ x, size (header x) = M x)
    (addr : η → ℕ → ℕ) (ha : Fast (fun z : η × ℕ => addr z.1 z.2))
    (ea : ∀ x, ∀ i : Fin (N x), addr (header x) i.val = (e x (.inl i)).val) :
    Generation.Uniform params M (fun x => place (e x) (C x)) := by
  obtain ⟨L,hL,hW⟩ := SKInput.input C h
  have ht := TMParse.split_writes (N:=fun t : ι × ℕ => N t.1) (fun t => L t.1) Prod.snd hW
  have hr : Writes (charge params C) (query params) (fun t => code (rows (L t.1) t.2)) :=
    writes_congr ht (fun _ => code_rows _ _)
  have hb := (fast_id (α:=ℕ × Rows Entry)).snd.apply (u:=fun t : ι × ℕ => rows (L t.1) t.2) hr
  have he := (TMList.fast_emit (fast_gate ha)).apply
    (u:=fun t : ι × ℕ => (header t.1,(rows (L t.1) t.2).2)) (tuple hh hb)
  have hw := (fast_unsigned.comp hs).apply (u:=fun t : ι × ℕ => header t.1) hh
  apply (uniform_iff _ _).mpr
  have hc : charge params (fun x => place (e x) (C x)) = charge params C := by
    funext t
    rw [charge,charge,place_length]
  rw [hc]
  refine ⟨_,hw.append he,?_⟩
  intro t
  refine ⟨(L t.1).map fun s => gateTape addr (header t.1,packet s t.2),?_,?_⟩
  · simp only [← hL]
    exact records (e t.1) addr (header t.1) (ea t.1) (L t.1) t.2
  · simp only [rows,es,List.flatMap_def,List.map_map,Function.comp_def]
    rfl

end FourierSchur.OriginalAlphabet.Rewire

end
end

-- Small Uniform Chronology Compare
section

/-! # Words of any binary width are compared by a fixed flat list of seven NANDs per bit -/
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

theorem residue_bit (x n : ℕ) :
    x % 2^(n+1) = x % 2^n + (if x.testBit n then 2^n else 0) := by
  rw [Nat.mod_pow_succ,Nat.testBit_eq_decide_div_mod_eq]
  have h := Nat.mod_lt (x / 2^n) (by decide : 0 < 2)
  interval_cases x / 2^n % 2 <;> simp

theorem residue_step (x y n : ℕ) :
    (if x.testBit n = y.testBit n then decide (x%2^n < y%2^n)
      else y.testBit n) = decide (x%2^(n+1) < y%2^(n+1)) := by
  have hx := Nat.mod_lt x (Nat.two_pow_pos n)
  have hy := Nat.mod_lt y (Nat.two_pow_pos n)
  rw [residue_bit,residue_bit y]
  apply Bool.eq_iff_iff.mpr
  cases x.testBit n <;> cases y.testBit n <;> simp <;> omega

def Accepts (n w : ℕ) (a : ℕ → ℕ) := ∀ i < w, a i < n
def Encodes (v : ℕ → Bool) (w : ℕ) (a : ℕ → ℕ) (x : ℕ) :=
  ∀ i < w, v (a i) = x.testBit i

def comparatorBody (n : ℕ) (a b : ℕ → ℕ) (i : ℕ) :=
  cmpBody (n+1+7*i) (a i) (b i) (n+7*i)

def compareRows (n : ℕ) (a b : ℕ → ℕ) (i : ℕ) :=
  if i = 0 then fixedStep false else tile 7 (comparatorBody n a b) (i-1)

variable {w x y : ℕ} {a b : ℕ → ℕ} {v : ℕ → Bool}

theorem compare_safe (ha : Accepts n w a) (hb : Accepts n w b) :
    Live n (1+7*w) (compareRows n a b) := by
  have h : Live (n+1) (7*w) (tile 7 (comparatorBody n a b)) := by
    apply tile_safe
    intro i hi
    have := ha i hi
    have := hb i hi
    exact cmp_safe (by omega) (by omega) (by omega)
  intro i hi
  cases i with
  | zero => simp [compareRows,permitted,fixedStep]
  | succ i =>
    rw [compareRows,if_neg (Nat.succ_ne_zero i),Nat.succ_sub_one,show n+i.succ=n+1+i by omega]
    exact h i (by omega)

theorem compare_prefix (h : Runs n (1+7*w) (compareRows n a b) v)
    (ha : Encodes v w a x) (hb : Encodes v w b y) (k : ℕ) (hk : k ≤ w) :
    v (n+7*k) = decide (x%2^k < y%2^k) := by
  have h' : Runs (n+1) (7*w) (tile 7 (comparatorBody n a b)) v := by
    intro i hi
    have hh := h (i+1) (by omega)
    rw [compareRows,if_neg (Nat.succ_ne_zero i),Nat.add_sub_cancel,
      show n+(i+1)=n+1+i by omega] at hh
    exact hh
  induction k with
  | zero =>
    have h₀ : v n = false := h 0 (by omega)
    simp [h₀,Nat.mod_one]
  | succ k ih =>
    have h₁ := cmp_result (tile_run h' k hk)
    rw [show n+7*(k+1) = n+1+7*k+6 by omega,h₁,ha k hk,hb k hk,ih (by omega)]
    exact residue_step _ _ _

theorem compare_result (h : Runs n (1+7*w) (compareRows n a b) v)
    (ha : Encodes v w a x) (hb : Encodes v w b y) (hx : x < 2^w) (hy : y < 2^w) :
    v (n+7*w) = decide (x < y) := by
  simpa only [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using compare_prefix h ha hb w le_rfl

variable {α : Type} [Data α] {l d : α → ℕ}
def TableBits (a : α → ℕ → ℕ) : Prop :=
  ∀ {i : α → ℕ}, Fast i → Fast (fun q => a q (i q))

theorem compare_fast {a b : α → ℕ → ℕ} (hl : Fast l) (ha : TableBits a) (hb : TableBits b)
    (hi : Fast d) : Fast (fun q => compareRows (l q) (a q) (b q) (d q)) := by
  apply fast_if_eq (z:=0) hi (fast_const _)
  apply tile_fast (f:=fun q => comparatorBody (l q) (a q) (b q)) (fast_const 7)
    (nat_sub.comp (hi.pair (fast_const 1)))
  intro i j hi hj
  have h := nprod (fast_const 7) hi
  exact cmp_fast (nplus (nplus hl (fast_const 1)) h) (ha hi) (hb hi) (nplus hl h) hj

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Prelude TM
section

/-! # Uniform generation of the complete design prelude and its inverse

The seed is placed strictly after the two words, then one controlled
walk is printed for each site. The four integer parameters are binary.
If either seed dimension vanishes, the printer never expands the other
one into a unary loop counter. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot.Prelude
open Computability Model Model.Generation Control EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryInteger (tuple)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq)
open SmallEraseTM (Stream)
open A2TM
open RationalPair (library)
open FourierSchur.OriginalAlphabet.Hot.Basis (Input parameters fast_ofNum fast_choices fast_size)
open TMPlaceCore (fast_unsigned)
open Polynomial (X eval_X)

def n (x : Input) := x.2.2.2.1
def m (x : Input) := library.choices x.2.2.1
def offset (x : Input) := dataSize x.1 x.2.1 x.2.2.1
abbrev work (x : Input) := n x * m x
def bare (x : Input) : Circuit (work x) := seeds (n x) (m x)
def first (x : Input) : Circuit (Basis.size x) :=
  place (GridFlagAux.turn (flat (offset x) (work x))) (bare x)
def prelude (x : Input) : Circuit (Basis.size x) :=
  preludeGates x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

theorem read_input : Writes (charge parameters bare) (query parameters) (fun t => code t.1) := by
  have hk : Writes (charge parameters bare) (query parameters) (fun t => code (Basis.toNum t.1)) := by
    have h := Poly.apply (show Poly (fun s => code (TMParse.number s)) from TMParse.number_fast)
      (query_bound parameters bare)
    change Writes _ _ (fun t => code (TMParse.number (Basis.Query t))) at h
    simpa only [Basis.query_eq,TMParse.number_unsigned] using h
  have he := fast_ofNum.apply (u:=fun t : Input × ℕ => Basis.toNum t.1) hk
  simpa only [Basis.of_to] using he

theorem fast_n : Fast n := (fast_id (α:=Input)).snd.snd.snd.fst
theorem fast_m : Fast m := fast_choices
theorem fast_work : Fast work := nat_mul.comp (fast_n.pair fast_m)

theorem fast_offset : Fast offset := by
  have h := fast_id (α:=Input)
  exact nat_mul.comp ((nat_add.comp (h.fst.pair h.snd.fst)).pair
    (nat_add.comp (h.snd.snd.fst.pair (fast_const 1))))

def rows (x : Input) := if m x = 0 then 0 else n x
def cols (x : Input) := if n x = 0 then 0 else m x-1

theorem fast_rows : Fast rows :=
  A2TM.choose (nat_eq.comp (fast_m.pair (fast_const 0))) (fast_const 0) fast_n

theorem fast_cols : Fast cols :=
  A2TM.choose (nat_eq.comp (fast_n.pair (fast_const 0))) (fast_const 0)
    (nat_sub.comp (fast_m.pair (fast_const 1)))

theorem counters (x : Input) : rows x ≤ work x ∧ cols x ≤ work x := by
  constructor
  · unfold rows work
    split
    · exact Nat.zero_le _
    · exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by assumption))
  · unfold cols work
    split
    · exact Nat.zero_le _
    · exact (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by assumption)))

theorem read_unary {v : Input → ℕ} (hv : Fast v) (h : ∀ x, v x ≤ work x) :
    Writes (charge parameters bare) (query parameters) (fun t => code (Ix.mk (v t.1))) := by
  have hw := (fast_unsigned.comp hv).apply (u:=fun t : Input × ℕ => t.1) read_input
  apply EffectiveLibraryArithmetic.decode (n:=fun t : Input × ℕ => v t.1) hw X
  intro t
  rw [eval_X,charge,bare,seeds_length]
  exact (h t.1).trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))

def header (t : Input × ℕ) : Header := (⟨rows t.1⟩,⟨cols t.1⟩,⟨t.2⟩)

theorem read_header : Writes (charge parameters bare) (query parameters) (fun t => code (header t)) := by
  have hr := read_unary fast_rows (fun x => (counters x).1)
  have hc := read_unary fast_cols (fun x => (counters x).2)
  have hp : Writes (charge parameters bare) (query parameters) (fun t => unsigned t.2) := by
    have h := Poly.apply (show Poly TMParse.rest from TMParse.rest_fast) (query_bound parameters bare)
    change Writes _ _ (fun t => TMParse.rest (Basis.Query t)) at h
    simpa only [Basis.query_eq,TMParse.rest_unsigned] using h
  have hq : Writes (charge parameters bare) (query parameters) (fun t => code (Ix.mk t.2)) :=
    EffectiveLibraryArithmetic.decode (n:=fun t : Input × ℕ => t.2) hp X
      (fun t => by rw [eval_X,charge]; omega)
  exact tuple hr (tuple hc hq)

theorem bare_tape (T : Tables) (x : Input) (q : ℕ) :
    Stream q (bare x) (seedTape T (rows x) (cols x) q) := by
  by_cases hw : work x = 0
  · have h := List.eq_nil_of_length_eq_zero ((seeds_length (n x) (m x)).trans hw)
    have hr := Nat.eq_zero_of_le_zero ((counters x).1.trans_eq hw)
    rw [bare,h,hr]
    exact Stream.empty _ _
  have hm : m x ≠ 0 := right_ne_zero_of_mul hw
  have hn : n x ≠ 0 := left_ne_zero_of_mul hw
  rw [bare,rows,cols,if_neg hm,if_neg hn]
  change Stream q (seeds (n x) (m x)) (seedTape T (n x) (m x-1) q)
  generalize m x = v at hm ⊢
  cases v with
  | zero => contradiction
  | succ u => exact seed_stream T (n x) u q

theorem bare_uniform : Generation.Uniform parameters work bare := by
  obtain ⟨T⟩ := tables_exist
  have hi := fast_id (α:=Header)
  have he := (seed_fast T (Small.of_fast hi.fst) (Small.of_fast hi.snd.fst)
    (Small.of_fast hi.snd.snd)).apply (u:=header) read_header
  have hw := (fast_unsigned.comp fast_work).apply (u:=fun t : Input × ℕ => t.1) read_input
  apply (uniform_iff _ _).mpr
  refine ⟨_,hw.append he,?_⟩
  intro t
  obtain ⟨ts,hh,ht⟩ := bare_tape T t.1 t.2
  exact ⟨ts,hh,congrArg (fun s => unsigned (work t.1) ++ s) ht⟩

theorem first_uniform : Generation.Uniform parameters Basis.size first := by
  have hi := fast_id (α:=Input × ℕ)
  exact Rewire.uniform (M:=Basis.size) bare_uniform
    (fun x => GridFlagAux.turn (flat (offset x) (work x))) id read_input
    Basis.size fast_size (fun _ => rfl) (fun x j => offset x+j)
    (nat_add.comp ((fast_offset.comp hi.fst).pair hi.snd)) (fun _ _ => rfl)

theorem uniform : Generation.Uniform parameters Basis.size prelude :=
  TMAdjoint.uniform_append first_uniform Basis.uniform

theorem inverse_uniform : Generation.Uniform parameters Basis.size (fun x => dagger (prelude x)) :=
  TMAdjoint.uniform_dagger uniform

end FourierSchur.OriginalAlphabet.Hot.Prelude

end
end

-- Original Alphabet Time Address
section

/-! # Routing the last control wire to a specified digit of the time register

A data wire with local number j goes to p+2+j. The last wire instead
goes to digit i in the same time register. The old width comes from the
subroutine's printed header. The new header and addresses are binary.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Printer
open Computability Model Model.Generation Control EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryInteger (tuple)
open EffectiveLibraryBinary (nat_eq nat_add nat_sub)
open TMPlaceCore (fast_unsigned)
open TMList
variable {ι : Type} {p N : ι → ℕ} {tag : ι ↪ ℕ}

def binary (f : ι ↪ ℕ) : Encoding ι Bool where
  encode x := encodeNat (f x)
  decode t := Function.partialInv f (decodeNat t)
  decode_encode x := by simp [Function.partialInv_left f.injective]

def full (tag : ι ↪ ℕ) (p : ι → ℕ) : ι ↪ ℕ where
  toFun x := Nat.pair (tag x) (p x)
  inj' x y h := tag.injective (by simpa using congrArg (fun n => n.unpair.1) h)

abbrev Digit (p : ι → ℕ) := (x : ι) × Fin (p x+2)

def unit (tag : ι ↪ ℕ) (p : ι → ℕ) : Digit p ↪ ℕ where
  toFun x := Nat.pair (full tag p x.1) x.2.val
  inj' := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    have he := congrArg Nat.unpair h
    simp only [Nat.unpair_pair,Prod.mk.injEq] at he
    obtain rfl := (full tag p).injective he.1
    rw [Fin.ext he.2]

theorem request (f : ι ↪ ℕ) (x : ι) (q : ℕ) :
    query (binary f) (x,q) = unsigned (f x) ++ unsigned q := by
  simp only [query,binary,EffectiveLibraryOutput.request,unsigned,List.append_assoc]

theorem read_key {n : ι → ℕ} (f : ι ↪ ℕ) (c : ∀ x, Circuit (n x)) :
    Writes (charge (binary f) c) (query (binary f)) (fun t => code (f t.1)) := by
  have h := Poly.apply (show Poly (fun s => code (TMParse.number s)) from TMParse.number_fast)
    (query_bound (binary f) c)
  refine writes_congr h ?_
  rintro ⟨x,q⟩
  rw [request,TMParse.number_unsigned]

abbrev Info := ℕ × ℕ × ℕ

def facts (N : ι → ℕ) (x : Digit p) : Info := (p x.1+2,x.2.val,N x.1)
def size (a : Info) := a.1+a.2.2
def addr (a : Info) (j : ℕ) := if j=a.2.2 then a.2.1 else a.1+j

theorem obtain_info {C : ∀ x : Digit p, Circuit (N x.1+1)}
    (h : Generation.Uniform (binary (unit tag p)) _ C) :
    Writes (charge (binary (unit tag p)) C) (query (binary (unit tag p)))
      (fun t => code (facts N t.1)) := by
  have hw := Rewire.width_writes h
  have hk := read_key (unit tag p) C
  have hu := TMPair.unpair
  have hp := nat_add.comp ((TMPair.unpair.comp hu.fst).snd.pair (fast_const 2))
  have he := (hp.pair hu.snd).apply (u:=fun t : Digit p × ℕ => unit tag p t.1) hk
  have hn := (nat_sub.comp ((fast_id (α:=ℕ)).pair (fast_const 1))).apply
    (u:=fun t : Digit p × ℕ => N t.1.1 + 1) hw
  have h₁ := (fast_id (α:=ℕ × ℕ)).fst.apply he
  have h₂ := (fast_id (α:=ℕ × ℕ)).snd.apply he
  refine writes_congr (tuple h₁ (tuple h₂ hn)) ?_
  intro t
  change code (((Nat.pair (Nat.pair (tag t.1.1) (p t.1.1)) t.1.2.val).unpair.1.unpair.2 + 2),
    (Nat.pair (full tag p t.1.1) t.1.2.val).unpair.2, N t.1.1+1-1) = _
  simp only [facts,Nat.unpair_pair,Nat.add_sub_cancel]

theorem fast_size : Fast size := by
  have h := fast_id (α:=Info)
  exact nat_add.comp (h.fst.pair h.snd.snd)

theorem fast_address : Fast (fun z : Info × ℕ => addr z.1 z.2) := by
  have h := fast_id (α:=Info × ℕ)
  exact A2TM.choose (nat_eq.comp (h.snd.pair h.fst.snd.snd)) h.fst.snd.fst
    (nat_add.comp (h.fst.fst.pair h.snd))

def layout (N : ι → ℕ) (x : Digit p) :=
  promote (front (p x.1+2) (N x.1)) (bitLayout x.2)

theorem address (N : ι → ℕ) (x : Digit p) (j : Fin (N x.1+1)) :
    addr (facts N x) j.val = (layout N x (.inl j)).val := by
  obtain ⟨a,rfl⟩ := (flat (N x.1) 1).surjective j
  cases a with
  | inl j =>
    change (if j.val=N x.1 then x.2.val else p x.1+2+j.val) = _
    rw [if_neg j.isLt.ne]
    simp [layout,promote,front,flat,GridFlagAux.turn]
  | inr j =>
    rw [Subsingleton.elim j 0]
    change (if N x.1+0=N x.1 then x.2.val else p x.1+2+(N x.1+0)) = _
    simp [layout,promote,front,flat,GridFlagAux.turn]
    exact congrArg Fin.val (bitLayout_index x.2).symm

def piece (C : ∀ x : Digit p, Circuit (N x.1+1)) (x : Digit p) :=
  place (layout N x) (C x)

theorem piece_uniform {C : ∀ x : Digit p, Circuit (N x.1+1)}
    (h : Generation.Uniform (binary (unit tag p)) _ C) :
    Generation.Uniform (binary (unit tag p)) _ (piece C) :=
  Rewire.uniform h (layout N) (facts N) (obtain_info h) size fast_size
    (fun _ => rfl) addr fast_address (address N)

theorem piece_inverse {C : ∀ x : Digit p, Circuit (N x.1+1)}
    (h : Generation.Uniform (binary (unit tag p)) _ C) :
    Generation.Uniform (binary (unit tag p)) _ (fun x => dagger (piece C x)) :=
  TMAdjoint.uniform_dagger (piece_uniform h)

end FourierSchur.OriginalAlphabet.Retained.Printer

end
end

-- Small Uniform Chronology Select
section

/-! # Concatenation and a multiplexed word transfer with four gates per bit -/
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

variable {w x y c : ℕ} {a b : ℕ → ℕ} {v : ℕ → Bool} {f g : ℕ → Step}

def concatAt (t : ℕ) (f g : ℕ → Step) (i : ℕ) := if i < t then f i else g (i-t)

theorem concat_safe (hf : Live n t f) (hg : Live (n+t) u g) :
    Live n (t+u) (concatAt t f g) := by
  intro i hi
  unfold concatAt
  split
  · exact hf i (by omega)
  · rw [show n+i = n+t+(i-t) by omega]
    exact hg _ (by omega)

theorem concat_run (h : Runs n (t+u) (concatAt t f g) v) :
    Runs n t f v ∧ Runs (n+t) u g v := by
  constructor
  · intro i hi
    have he := h i (by omega)
    rwa [concatAt,if_pos hi] at he
  · intro i hi
    have he := h (t+i) (by omega)
    rwa [concatAt,if_neg (by omega),Nat.add_sub_cancel_left,← Nat.add_assoc] at he

def moveRows (n c : ℕ) (a b : ℕ → ℕ) :=
  tile 4 (fun i => selectBody (n+4*i) (a i) (b i) c)
def moved (n i : ℕ) := n+4*i+3

theorem move_safe (ha : Accepts n w a) (hb : Accepts n w b) (hc : c < n) :
    Live n (4*w) (moveRows n c a b) := by
  apply tile_safe
  intro i hi
  have := ha i hi
  have := hb i hi
  exact select_safe (by omega) (by omega) (by omega)

theorem move_action (h : Runs n (4*w) (moveRows n c a b) v) (i : ℕ) (hi : i < w) :
    v (moved n i) = if v c then v (a i) else v (b i) :=
  select_result (tile_run h i hi)

theorem move_result (h : Runs n (4*w) (moveRows n c a b) v)
    (ha : Encodes v w a x) (hb : Encodes v w b y) :
    Encodes v w (moved n) (if v c then x else y) := by
  intro i hi
  rw [move_action h i hi,ha i hi,hb i hi]
  split <;> rfl

theorem moved_before (n w : ℕ) : Accepts (n+4*w) w (moved n) := by
  intro i hi
  unfold moved
  omega

theorem Accepts.weaken {u : ℕ} (h : Accepts n w a) (hle : n ≤ u) : Accepts u w a :=
  fun i hi => (h i hi).trans_le hle

variable {α : Type} [Data α] {l d i : α → ℕ}
def TableRows (A : α → ℕ → Step) : Prop :=
  ∀ {j : α → ℕ}, Fast j → Fast (fun q => A q (j q))

theorem concat_fast {f g : α → ℕ → Step} (hl : Fast l) (hf : TableRows f)
    (hg : TableRows g) (hi : Fast i) :
    Fast (fun q => concatAt (l q) (f q) (g q) (i q)) :=
  A2TM.choose (p:=fun q => i q < l q) (nat_lt.comp (hi.pair hl)) (hf hi)
    (hg (nat_sub.comp (hi.pair hl)))

theorem move_fast {a b : α → ℕ → ℕ} (hl : Fast l) (hd : Fast d)
    (ha : TableBits a) (hb : TableBits b) (hi : Fast i) :
    Fast (fun q => moveRows (l q) (d q) (a q) (b q) (i q)) := by
  apply tile_fast (f:=fun q j => selectBody (l q+4*j) (a q j) (b q j) (d q)) (fast_const 4) hi
  intro j u hj hu
  exact select_fast (nplus hl (nprod (fast_const 4) hj)) (ha hj) (hb hj) hd hu

theorem moved_fast (hl : Fast l) (hi : Fast i) : Fast (fun q => moved (l q) (i q)) :=
  nplus (nplus hl (nprod (fast_const 4) hi)) (fast_const 3)

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Design Input TM
section

/-! # Direct binary computation of the padded dimension and the design walk length

The calibration for a fixed library and the desired error exponent are
fixed natural constants of the machine. No design length or alphabet
width occurs in the size request. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Hot.Actual
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryBinary (nat_add nat_sub nat_mul nat_eq nat_le)
open A2TM HaarFinalParam
open RationalPair (library)
open PaddedPhysical (countPower)
open FourierSchur.OriginalAlphabet.Hot.Basis (Input parameters)
open TMPlaceCore (fast_unsigned cat)
variable {α : Type} [Data α] {L d b T q : α → ℕ}

theorem fast_clog : Fast (Nat.clog 2) := by
  have hs := SmallEraseTM.bits_small.binary.comp
    (nat_sub.comp ((fast_id (α:=ℕ)).pair (fast_const 1)))
  have he : (fun x : ℕ => SmallCycleControl.bits (x-1)) = Nat.clog 2 := by
    funext x
    change Nat.clog 2 (x-1+1) = _
    cases x with
    | zero => simp
    | succ n => simp
  rw [← he]
  exact hs

theorem fast_cut (c : ℕ) (hL : Fast L) : Fast (fun a => cut (L a) c) := by
  have hc := WalkPrinter.power_fast hL (Small.const c)
  exact nat_mul.comp ((nat_add.comp ((nat_add.comp (hc.pair hL)).pair (fast_const 2))).pair
    (WalkPrinter.power_fast hL (Small.const 2)))

theorem fast_bits (c : ℕ) (hL : Fast L) (hd : Fast d) :
    Fast (fun a => bits (L a) c (d a)) := by
  have hc := nat_mul.comp ((fast_const 4).pair (fast_cut c hL))
  have hh := A2TM.choose (nat_le.comp (hd.pair hc)) hc hd
  unfold bits
  simp only [max_def]
  exact fast_clog.comp hh

theorem fast_choices (hb : Fast b) : Fast (fun a => library.choices (b a)) :=
  nat_mul.comp ((nat_sub.comp (hb.pair (fast_const 1))).pair (fast_const (library.count+1)))

theorem fast_steps (hb : Fast b) (ht : Fast T) (hq : Fast q) :
    Fast (fun a => library.steps (b a) (T a) (q a)) := by
  have h₁ := WalkPrinter.power_fast hb (Small.const 3)
  have h₂ := nat_mul.comp ((fast_const library.constant).pair
    (WalkPrinter.power_fast ht (Small.const 4044)))
  have h₃ := nat_add.comp ((nat_mul.comp (h₁.pair h₂)).pair (fast_const 1))
  have h₄ := nat_mul.comp ((fast_const 2).pair h₃)
  exact nat_mul.comp ((nat_mul.comp (h₄.pair (fast_choices hb))).pair hq)

theorem fast_length (a : ℝ) (hL : Fast L) (hd : Fast d) :
    Fast (fun z => library.length (L z) (d z) a) := by
  have hc := fast_cut countPower hL
  have ho := nat_mul.comp ((fast_const 4).pair hc)
  have hq := nat_mul.comp ((nat_mul.comp ((fast_const (designCoefficient a)).pair hc)).pair hL)
  exact fast_steps (fast_bits countPower hL hd) ho hq

theorem pair_nat {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => Nat.pair (f x) (g x)) := TMPair.pair.comp (hf.pair hg)

theorem bool_nat : Fast (fun x : Bool => x.toNat) := by
  have he : (fun x : Bool => x.toNat) = fun x => if x then 1 else 0 := by
    funext x
    cases x <;> rfl
  rw [he]
  exact (fast_id (α:=Bool)).branch (fast_const (1:ℕ)) (fast_const (0:ℕ))

theorem fast_toNum : Fast Basis.toNum := by
  have hi := fast_id (α:=Input)
  have hk := pair_nat hi.fst hi.snd.fst
  have hb := pair_nat hi.snd.snd.fst hi.snd.snd.snd.fst
  have ht := bool_nat.comp hi.snd.snd.snd.snd
  exact pair_nat hk (pair_nat hb ht)

def sizes (a : ℝ) (x : Input) : Input :=
  (x.1,x.2.1,bits x.2.2.1 countPower x.2.2.2.1,library.length x.2.2.1 x.2.2.2.1 a,x.2.2.2.2)

theorem fast_sizes (a : ℝ) : Fast (sizes a) := by
  have hi := fast_id (α:=Input)
  have hL := hi.snd.snd.fst
  have hd := hi.snd.snd.snd.fst
  exact hi.fst.pair (hi.snd.fst.pair ((fast_bits countPower hL hd).pair
    ((fast_length a hL hd).pair hi.snd.snd.snd.snd)))

def remap (f : Input → Input) (s : Tape) :=
  unsigned (Basis.toNum (f (Basis.ofNum (TMParse.number s)))) ++ TMParse.rest s

theorem remap_poly {f : Input → Input} (h : Fast f) : Poly (remap f) :=
  cat (fast_unsigned.comp (fast_toNum.comp (h.comp
    (Basis.fast_ofNum.comp TMParse.number_fast)))) TMParse.rest_fast

theorem pull {f : Input → Input} (h : Fast f) {N : Input → ℕ} {C : ∀ x, Circuit (N x)}
    (hu : Generation.Uniform parameters N C) :
    Generation.Uniform parameters (fun x => N (f x)) (fun x => C (f x)) := by
  refine uniform_pullback hu f parameters (remap f) (remap_poly h) ?_
  intro x q
  change remap f (Basis.Query (x,q)) = Basis.Query (f x,q)
  rw [remap,Basis.query_eq,TMParse.number_unsigned,TMParse.rest_unsigned,Basis.of_to,Basis.query_eq]

end FourierSchur.OriginalAlphabet.Hot.Actual

end
end

-- Original Alphabet Grid Phase TM
section

/-! # Uniform entry printers for the two physical half-cell corrections

The slope is divided by the remaining power of two before the numerical
evaluation. The last gate includes the scalar phase of the grid Fourier
transform, so that it remains correct inside a controlled call. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.OriginalAlphabet.GridPrinter
open Model Model.Generation BinaryQFT EffectiveLibraryBits A2TM SmallEraseTM
open scoped Real
variable {α : Type} [Data α] {n q : α → ℕ}

def slope (n : ℕ) (b : Bits 1) := -π / 2^n * (b 0).toNat

def last (n : ℕ) (b : Bits 1) := π * (b 0).toNat + -π / (4 * 2^n)

theorem base_bound (n : ℕ) : 0 ≤ π / 2^n ∧ π / 2^n ≤ π :=
  ⟨by positivity,div_le_self Real.pi_pos.le (one_le_pow₀ (by norm_num))⟩

theorem slope_bound (n : ℕ) (b : Bits 1) : |slope n b| ≤ 4 := by
  cases h : b 0 <;> simp [slope,h,neg_div,abs_of_nonneg (base_bound n).1]
  exact (base_bound _).2.trans Real.pi_le_four

theorem last_eq (n : ℕ) (b : Bits 1) :
    last n b = π * (b 0).toNat - π / 2^(n+2) := by
  rw [last,pow_add,neg_div,show (2:ℝ)^n*2^2 = 4*2^n by ring,sub_eq_add_neg]

theorem last_bound (n : ℕ) (b : Bits 1) : |last n b| ≤ 4 := by
  obtain ⟨h₁,h₂⟩ := base_bound (n+2)
  rw [last_eq,abs_le]
  cases h : b 0 <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.cast_zero,Nat.cast_one,
    mul_zero,mul_one] <;> constructor <;> linarith [Real.pi_le_four]

theorem base_print (hn : Small n) : Printable (fun a => π / 2^(n a)) :=
  @Printable.divide α _ _ _ (@printable_pi α _) (Exact.two.pow hn)
    (fun _ => one_le_pow₀ (by norm_num))

theorem slope_print (hn : Small n) (b : Bits 1) : Printable (fun a => slope (n a) b) := by
  cases h : b 0
  · simp only [slope,h,Bool.toNat_false,Nat.cast_zero,mul_zero]
    exact @printable_exact α _ _ Exact.zero
  · simp only [slope,h,Bool.toNat_true,Nat.cast_one,mul_one,neg_div]
    exact @Printable.neg α _ _ (@base_print α _ n hn)

theorem last_print (hn : Small n) (b : Bits 1) : Printable (fun a => last (n a) b) := by
  have hp : Printable (fun _ : α => π * (b 0).toNat) := by
    cases h : b 0
    · simp only [Bool.toNat_false,Nat.cast_zero,mul_zero]
      exact @printable_exact α _ _ Exact.zero
    · simp only [Bool.toNat_true,Nat.cast_one,mul_one]
      exact @printable_pi α _
  simp only [last_eq]
  exact @Printable.sub α _ _ _ hp (@base_print α _ _ (hn.add (Small.const 2)))

theorem diagonal (θ : α → Bits 1 → ℝ) (hq : Small q)
    (hp : ∀ b, Printable (fun a => θ a b)) (hb : ∀ a b, |θ a b| ≤ 4) :
    ∃ A : α → Numerators 1, Fast A ∧ ∀ a, Accurate (diag (θ a)) (A a) (q a) := by
  apply matrix_printer _ hq
  intro x y
  have he (a : α) : entry 1 (diag (θ a)) x y =
      Complex.exp ((θ a x : ℂ) * Complex.I) * (EuclideanSpace.single y 1 : Space 1) x := rfl
  by_cases h : x = y
  · subst y
    simp only [he,PiLp.single_apply,if_true,mul_one,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    exact ⟨@Printable.cosine α _ _ (hp x) (fun a => hb a x),
      @Printable.sine α _ _ (hp x) (fun a => hb a x)⟩
  · simp only [he,PiLp.single_apply,if_neg h,mul_zero,Complex.zero_re,Complex.zero_im]
    exact ⟨@printable_exact α _ _ Exact.zero,@printable_exact α _ _ Exact.zero⟩

structure Tables where
  row : Ix × Ix → Numerators 1
  endGate : Ix × Ix → Numerators 1
  row_fast : Fast row
  end_fast : Fast endGate
  row_ok : ∀ x, Accurate (diag (slope x.1.val)) (row x) x.2.val
  end_ok : ∀ x, Accurate (diag (last x.1.val)) (endGate x) x.2.val

theorem tables : Nonempty Tables := by
  have h := fast_id (α:=Ix × Ix)
  have hn := Small.of_fast h.fst
  have hq := Small.of_fast h.snd
  obtain ⟨S,hS,s⟩ := diagonal (fun x : Ix × Ix => slope x.1.val) hq
    (slope_print hn) (fun _ => slope_bound _)
  obtain ⟨E,hE,e⟩ := diagonal (fun x : Ix × Ix => last x.1.val) hq
    (last_print hn) (fun _ => last_bound _)
  exact ⟨S,E,hS,hE,s,e⟩

end FourierSchur.OriginalAlphabet.GridPrinter

end
end

-- Original Alphabet Time Requests
section

/-! # The actual binary requests for every time digit

The integer attached to an input is paired with the fractional precision.
The digit printer receives that pair together with the number of the
current time wire. Its output precision is the original matrix precision.
The unary loop counter is charged to the aggregate circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Printer
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryLoop EffectiveLibraryScan A2TM
open EffectiveLibraryInteger (tuple unsigned_iff)
open EffectiveLibraryBinary (nat_add)
open TMPlaceCore (fast_unsigned cat)
open TMList
open Polynomial (X eval_X)
variable {ι : Type} {p N : ι → ℕ} {tag : ι ↪ ℕ}

abbrev Step (p : ι → ℕ) := {a : (ι × ℕ) × ℕ // a.2 < p a.1.1+2}

def sub (p : ι → ℕ) (t : Step p) : Digit p × ℕ :=
  (⟨t.val.1.1,t.val.2,t.property⟩,t.val.1.2)

def aux (tag : ι ↪ ℕ) (p : ι → ℕ) (t : ι × ℕ) := code (full tag p t.1,t.2)
def stepInput (tag : ι ↪ ℕ) (p : ι → ℕ) (t : Step p) :=
  pack (aux tag p t.val.1) (unary t.val.2)

theorem read_q {n : ι → ℕ} (f : ι ↪ ℕ) (c : ∀ x, Circuit (n x)) :
    Writes (charge (binary f) c) (query (binary f)) (fun t => unsigned t.2) := by
  have h := Poly.apply (show Poly TMParse.rest from TMParse.rest_fast) (query_bound (binary f) c)
  refine writes_congr h ?_
  rintro ⟨x,q⟩
  rw [request,TMParse.rest_unsigned]

theorem read_aux (tag : ι ↪ ℕ) (p : ι → ℕ) (V : ∀ x, Circuit (N x)) :
    Writes (charge (binary (full tag p)) V) (query (binary (full tag p))) (aux tag p) :=
  tuple (read_key _ _) (unsigned_iff.mp (read_q _ _))

theorem read_digits (tag : ι ↪ ℕ) (p : ι → ℕ) (V : ∀ x, Circuit (N x))
    (hlen : ∀ x, p x+2 ≤ (V x).length) :
    Writes (charge (binary (full tag p)) V) (query (binary (full tag p)))
      (fun t => unary (p t.1+2)) := by
  have he := (fast_unsigned.comp (nat_add.comp (TMPair.unpair.snd.pair (fast_const 2)))).apply
    (u:=fun t : ι × ℕ => full tag p t.1) (read_key _ V)
  apply EffectiveLibraryArithmetic.decode _ X
  · intro t
    rw [eval_X,charge]
    have := hlen t.1
    omega
  · refine writes_congr he ?_
    intro t
    change unsigned ((Nat.pair (tag t.1) (p t.1)).unpair.2+2) = _
    rw [Nat.unpair_pair]

abbrev StepCost (tag : ι ↪ ℕ) (p : ι → ℕ) (V : ∀ x, Circuit (N x)) :=
  fun t : Step p => charge (binary (full tag p)) V t.val.1

theorem make_request (tag : ι ↪ ℕ) (p : ι → ℕ) (V : ∀ x, Circuit (N x))
    (hlen : ∀ x, p x+2 ≤ (V x).length) :
    Writes (StepCost tag p V) (stepInput tag p) (fun t => query (binary (unit tag p)) (sub p t)) := by
  obtain ⟨Q,hQ⟩ := (read_aux tag p V).output_bound
  let z := fun t : Step p => ((full tag p t.val.1.1,t.val.1.2),Ix.mk t.val.2)
  have hz : Writes (StepCost tag p V) (stepInput tag p) (fun t => code (z t)) := by
    apply poly_id.apply (Q:=2*Q+1+X)
    intro t
    simp only [stepInput,pack_length,unary_length,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_ofNat,Polynomial.eval_one,eval_X,StepCost]
    have ha := hQ t.val.1
    have hb := hlen t.val.1.1
    have hc := t.property
    unfold charge at *
    omega
  have hi := fast_id (α:=(ℕ × ℕ) × Ix)
  have hk := TMPair.pair.comp (hi.fst.fst.pair (Small.of_fast hi.snd).binary)
  have hu := cat (fast_unsigned.comp hk) (fast_unsigned.comp hi.fst.snd)
  refine writes_congr (hu.apply (u:=z) hz) ?_
  intro t
  rw [sub,request]
  rfl

theorem call (tag : ι ↪ ℕ) (p : ι → ℕ) (V : ∀ x, Circuit (N x))
    (hlen : ∀ x, p x+2 ≤ (V x).length)
    (D : ∀ x : Digit p, Circuit (N x.1)) (hD : ∀ x : Digit p, (D x).length ≤ (V x.1).length)
    {y : Digit p × ℕ → Tape}
    (hy : Writes (charge (binary (unit tag p)) D) (query (binary (unit tag p))) y) :
    Writes (StepCost tag p V) (stepInput tag p) (fun t => y (sub p t)) := by
  have h := make_request tag p V hlen
  obtain ⟨Q,hQ⟩ := h.output_bound
  refine h.trans (hy.reindex (sub p) (X+Q) ?_)
  intro t
  have hr := hQ t
  have hd := hD (sub p t).1
  simp only [query,List.length_append,List.length_map] at hr
  simp only [StepCost,sub,charge,Polynomial.eval_add,eval_X] at hr hd ⊢
  omega

end FourierSchur.OriginalAlphabet.Retained.Printer

end
end

-- Small Uniform Chronology Pair
section

/-! # A uniform minimum or maximum on two input words with a fixed output bank -/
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

def countPair (w : ℕ) := (1+7*w)+4*w
def pairResult (n w : ℕ) := moved (n+(1+7*w))
def pairRows (n w : ℕ) (low : Bool) (a b : ℕ → ℕ) :=
  concatAt (1+7*w) (compareRows n a b)
    (moveRows (n+(1+7*w)) (n+7*w) (if low then a else b) (if low then b else a))

variable {w x y : ℕ} {a b : ℕ → ℕ} {v : ℕ → Bool}

theorem pair_safe (ha : Accepts n w a) (hb : Accepts n w b) (low : Bool) :
    Live n (countPair w) (pairRows n w low a b) := by
  have h := Nat.le_add_right n (1+7*w)
  apply concat_safe (compare_safe ha hb)
  apply move_safe
  · split <;> first | exact ha.weaken h | exact hb.weaken h
  · split <;> first | exact ha.weaken h | exact hb.weaken h
  · omega

theorem pair_before (n w : ℕ) : Accepts (n+countPair w) w (pairResult n w) := by
  rw [countPair,← Nat.add_assoc]
  exact moved_before _ _

theorem pair_action {low : Bool} (h : Runs n (countPair w) (pairRows n w low a b) v)
    (ha : Encodes v w a x) (hb : Encodes v w b y) (hx : x < 2^w) (hy : y < 2^w) :
    Encodes v w (pairResult n w) (if low then min x y else max x y) := by
  obtain ⟨hc,hm⟩ := concat_run h
  have he := compare_result hc ha hb hx hy
  unfold pairResult
  cases low
  · have ht := move_result (a:=b) (b:=a) hm hb ha
    rw [he] at ht
    rcases lt_or_ge x y with hs|hs
    · simpa only [Bool.false_eq_true,if_false,decide_eq_true hs,if_true,max_eq_right hs.le] using ht
    · simpa only [Bool.false_eq_true,if_false,decide_eq_false (not_lt.mpr hs),max_eq_left hs] using ht
  · have ht := move_result (a:=a) (b:=b) hm ha hb
    rw [he] at ht
    rcases lt_or_ge x y with hs|hs
    · simpa only [if_true,decide_eq_true hs,min_eq_left hs.le] using ht
    · simpa only [if_true,decide_eq_false (not_lt.mpr hs),Bool.false_eq_true,if_false,min_eq_right hs] using ht

variable {α : Type} [Data α] {l d u : α → ℕ} {a' b' : α → ℕ → ℕ} {q : α → Bool}

theorem table_if (hq : Fast q) (ha : TableBits a') (hb : TableBits b') :
    TableBits (fun z => if q z then a' z else b' z) := by
  intro i hi
  simp only [ite_apply]
  exact hq.branch (ha hi) (hb hi)

theorem countPair_fast (hd : Fast d) : Fast (fun z => countPair (d z)) :=
  nplus (nplus (fast_const 1) (nprod (fast_const 7) hd)) (nprod (fast_const 4) hd)

theorem pairResult_fast (hl : Fast l) (hd : Fast d) :
    TableBits (fun z => pairResult (l z) (d z)) :=
  fun {_} hi => moved_fast (nplus hl (nplus (fast_const 1) (nprod (fast_const 7) hd))) hi

theorem pairRows_fast (hl : Fast l) (hd : Fast d) (hq : Fast q) (ha : TableBits a') (hb : TableBits b') :
    TableRows (fun z => pairRows (l z) (d z) (q z) (a' z) (b' z)) := by
  intro i hi
  have h := nprod (fast_const 7) hd
  have h' := nplus (fast_const 1) h
  apply concat_fast (f:=fun z => compareRows (l z) (a' z) (b' z))
    (g:=fun z => moveRows (l z+(1+7*d z)) (l z+7*d z)
      (if q z then a' z else b' z) (if q z then b' z else a' z)) h' _ _ hi
  · exact fun {_} hj => compare_fast hl ha hb hj
  · exact fun {_} hj => move_fast (nplus hl h') (nplus hl h)
      (table_if hq ha hb) (table_if hq hb ha) hj

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Shift TM
section

/-! # Writing every wire and every phase in the half-cell shift -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace FourierSchur.OriginalAlphabet.GridPrinter
open Model Model.Generation BinaryQFT EffectiveLibraryBits A2TM SmallEraseTM
open TMPlaceCore (cat fast_unsigned)
open scoped Real
variable {α : Type} [Data α] {n q : α → ℕ} {m k p : ℕ}

theorem record (i : Fin m) (U : UnitaryOn 1) (A : Numerators 1) (h : Accurate U A p) :
    Describes p (localGate (oneWire i) (.inl rfl) U) (recordOne i.val A) := by
  let g := localGate (oneWire i) (.inl rfl) U
  refine ⟨A,h,?_⟩
  have hw : TMParse.wire g 0 = i.val := by
    change (localLayout (oneWire i) (.inl 0)).val = i.val
    rw [layout_active]; rfl
  rw [TMMatrix.record_eq g A,(TMParse.one_heading g rfl).1,hw]
  rfl

theorem ramp_stream (T : Tables) (w : Fin k ↪ Fin m) (f : ℕ → Tape)
    (hf : ∀ i : Fin k, f i.val = recordOne (w i).val (T.row (⟨k-i.val⟩,⟨p⟩))) :
    Stream p (ramp w (-π / 2^k)) ((List.range k).flatMap f) := by
  induction k generalizing f with
  | zero => exact Stream.empty _ _
  | succ k ih =>
    rw [ramp,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    apply Stream.cons
    · have h := hf 0
      simp only [Fin.val_zero,Nat.sub_zero] at h
      rw [h]
      exact record (w 0) (diag (slope (k+1))) _ (T.row_ok (⟨k+1⟩,⟨p⟩))
    · rw [show 2 * (-π / 2^(k+1)) = -π / 2^k by rw [pow_succ]; field_simp]
      apply ih
      intro i
      rw [tail_at,← Nat.succ_sub_succ_eq_sub k i.val]
      exact hf i.succ

def shift : (k : ℕ) → Circuit k
  | 0 => []
  | k+1 => gridShift k

def slopeTape (T : Tables) (k p i : ℕ) : Tape :=
  recordOne i (T.row (⟨k-i⟩,⟨p⟩))

def tape (T : Tables) (k p : ℕ) : Tape :=
  (List.range k).flatMap (slopeTape T k p) ++
    if k=0 then [] else recordOne (k-1) (T.endGate (⟨k⟩,⟨p⟩))

theorem stream (T : Tables) (k p : ℕ) : Stream p (shift k) (tape T k p) := by
  cases k with
  | zero => exact Stream.empty _ _
  | succ k =>
    rw [shift,gridShift,adjustment,tape,if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel]
    apply Stream.append
    · exact ramp_stream T (Function.Embedding.refl _) _ (fun i => rfl)
    · exact Stream.single (record (Fin.last k) (diag (last (k+1))) _ (T.end_ok (⟨k+1⟩,⟨p⟩)))

theorem tape_fast (T : Tables) (hn : Small n) (hq : Small q) :
    Fast (fun x => tape T (n x) (q x)) := by
  have hi := fast_id (α:=α × Ix)
  have hj := Small.of_fast hi.snd
  have hd := (hn.comp hi.fst).sub hj
  have hp := hq.comp hi.fst
  have h₁ := fast_range hn (fun x => slopeTape T (n x) (q x))
    (fast_recordOne hj.binary (T.row_fast.comp (Fast.pair (show Fast _ from hd) (show Fast _ from hp))))
  have h₂ := fast_recordOne (hn.sub (Small.const 1)).binary
    (T.end_fast.comp (Fast.pair (show Fast _ from hn) (show Fast _ from hq)))
  exact cat h₁ (A2TM.choose (hn.eq (Small.const 0)) (fast_const []) h₂)

end FourierSchur.OriginalAlphabet.GridPrinter

end
end

-- Original Alphabet Time Table
section

/-! # Definition 2.1 for a table of controlled subroutines on the same time register

The same generator is invoked once per row, at the original precision.
The output has a single width header. Taking the dagger reverses the
entire table and conjugate-transposes all gates. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.Printer
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryLoop EffectiveLibraryScan A2TM
open EffectiveLibraryInteger (tuple unsigned_iff)
open TMPlaceCore (fast_unsigned)
open TMList
open Polynomial (X eval_X)
variable {ι : Type} {p N : ι → ℕ} {tag : ι ↪ ℕ}

def assemble (D : ∀ x : Digit p, Circuit (N x.1)) (x : ι) : Circuit (N x) :=
  (List.finRange (p x+2)).flatMap (fun i => D ⟨x,i⟩)

theorem one_bound (D : ∀ x : Digit p, Circuit (N x.1)) (x : Digit p) :
    (D x).length ≤ (assemble D x.1).length := by
  rcases x with ⟨x,i⟩
  have hi : i ∈ List.finRange (p x+2) := List.mem_finRange _
  unfold assemble
  let W : Fin (p x+2) → Circuit (N x) := fun j => D ⟨x,j⟩
  change (W i).length ≤ ((List.finRange (p x+2)).flatMap W).length
  generalize List.finRange (p x+2) = l at hi ⊢
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp hi with rfl|h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem total_bound (D : ∀ x : Digit p, Circuit (N x.1))
    (hd : ∀ x, 0 < (D x).length) (x : ι) :
    p x+2 ≤ (assemble D x).length := by
  unfold assemble
  have he : p x+2 = (List.finRange (p x+2)).length := by simp
  refine he.trans_le ?_
  generalize List.finRange (p x+2) = l
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,add_comm l.length]
    exact Nat.add_le_add (hd _) ih

def body (y : Digit p × ℕ → Tape) (t : ι × ℕ) (i : ℕ) : Tape :=
  if h : i < p t.1+2 then TMParse.rest (y (⟨t.1,i,h⟩,t.2)) else []

theorem body_writes {D : ∀ x : Digit p, Circuit (N x.1)}
    (hlen : ∀ x, p x+2 ≤ (assemble D x).length)
    {y : Digit p × ℕ → Tape}
    (hy : Writes (charge (binary (unit tag p)) D) (query (binary (unit tag p))) y) :
    Writes (charge (binary (full tag p)) (assemble D)) (query (binary (full tag p)))
      (fun t => (List.range (p t.1+2)).flatMap (body y t)) := by
  apply writes_flat_tabulate (f:=body y) (read_aux tag p (assemble D))
    (read_digits tag p (assemble D) hlen)
  have he := call tag p (assemble D) hlen D (one_bound D) hy
  refine writes_congr (he.then_apply (show Poly TMParse.rest from TMParse.rest_fast)) ?_
  intro t
  rw [body,dif_pos t.property]
  rfl

theorem header_writes {D : ∀ x : Digit p, Circuit (N x.1)}
    (hlen : ∀ x, p x+2 ≤ (assemble D x).length)
    (h : Generation.Uniform (binary (unit tag p)) _ D) :
    Writes (charge (binary (full tag p)) (assemble D)) (query (binary (full tag p)))
      (fun t => unsigned (N t.1)) := by
  have he := call tag p (assemble D) hlen D (one_bound D) (Rewire.width_writes h)
  let first := fun t : ι × ℕ => (⟨(t,0),by simp⟩ : Step p)
  have ha := read_aux tag p (assemble D)
  have hb := writes_pack ha (ha.then_apply (Poly.const []))
  apply unsigned_iff.mpr
  exact hb.trans (he.reindex first X (fun t => by rw [eval_X]))

theorem assemble_uniform {D : ∀ x : Digit p, Circuit (N x.1)}
    (h : Generation.Uniform (binary (unit tag p)) _ D)
    (hlen : ∀ x, p x+2 ≤ (assemble D x).length) :
    Generation.Uniform (binary (full tag p)) N (assemble D) := by
  obtain ⟨y,hy,hv⟩ := (uniform_iff _ _).mp h
  apply (uniform_iff _ _).mpr
  refine ⟨_,(header_writes hlen h).append (body_writes hlen hy),?_⟩
  intro t
  have hc : ∀ i : Fin (p t.1+2), SmallEraseTM.Stream t.2 (D ⟨t.1,i⟩) (body y t i.val) := by
    intro i
    obtain ⟨ts,he,ht⟩ := hv (⟨t.1,i⟩,t.2)
    rw [body,dif_pos i.isLt]
    refine ⟨ts,he,?_⟩
    change TMParse.rest (y (⟨t.1,i⟩,t.2)) = _
    rw [ht,TMParse.rest_unsigned]
  obtain ⟨ts,he,ht⟩ := Hot.stream_range (n:=p t.1+2) (m:=N t.1) (p:=t.2) (fun i => D ⟨t.1,i⟩) (body y t) hc
  exact ⟨ts,he,congrArg (fun s => unsigned (N t.1) ++ s) ht⟩

def table (C : ∀ x : Digit p, Circuit (N x.1+1)) (x : ι) : Circuit (p x+2+N x) :=
  assemble (N:=fun x => p x+2+N x) (piece C) x

theorem uniform {C : ∀ x : Digit p, Circuit (N x.1+1)}
    (h : Generation.Uniform (binary (unit tag p)) _ C) (hc : ∀ x, 0 < (C x).length) :
    Generation.Uniform (binary (full tag p)) _ (table C) := by
  apply assemble_uniform (N:=fun x => p x+2+N x) (piece_uniform h)
  apply total_bound
  intro x
  rw [piece,Control.place_length]
  exact hc x

theorem inverse_uniform {C : ∀ x : Digit p, Circuit (N x.1+1)}
    (h : Generation.Uniform (binary (unit tag p)) _ C) (hc : ∀ x, 0 < (C x).length) :
    Generation.Uniform (binary (full tag p)) _ (fun x => dagger (table C x)) :=
  TMAdjoint.uniform_dagger (uniform h hc)

end FourierSchur.OriginalAlphabet.Retained.Printer

end
end

-- Small Uniform Chronology Layer
section

/-! # Parallel compare and exchange on every wire of a bounded sorting stage -/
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

variable {w d b i j L : ℕ} {v : ℕ → Bool}
theorem right_in_block (hr : lookRight b d i = true) :
    i%(2*b)+d < 2*b := by
  unfold lookRight toRight at hr
  split_ifs at hr <;> simp only [decide_eq_true_eq] at hr <;> omega

theorem peer_inside (h : 2*b ∣ L) (hi : i < L) : peer b d i < L := by
  unfold peer
  split
  · rename_i hr
    have hi' := right_in_block hr
    obtain ⟨e,rfl⟩ := h
    have hd : i/(2*b) < e := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*b)).mpr
      (by rwa [Nat.mul_comm])
    have he := Nat.mul_le_mul_left (2*b) (Nat.succ_le_of_lt hd)
    rw [Nat.mul_succ] at he
    have hx := Nat.mod_add_div i (2*b)
    omega
  · split <;> omega

theorem peer_layer (x : ℕ → ℕ) (b d i : ℕ) :
    compareLayer b d x i =
      if lookRight b d i then min (x i) (x (peer b d i)) else max (x i) (x (peer b d i)) := by
  unfold compareLayer peer
  split_ifs <;> first | rfl | exact max_comm _ _ | exact (max_self _).symm

abbrev DataBank := ℕ → ℕ → ℕ
def Available (n L w : ℕ) (a : DataBank) := ∀ i < L, Accepts n w (a i)
def Contains (v : ℕ → Bool) (L w : ℕ) (a : DataBank) (x : ℕ → ℕ) :=
  ∀ i < L, x i < 2^w ∧ Encodes v w (a i) (x i)

def layerRows (n w b d : ℕ) (a : DataBank) :=
  tile (countPair w) (fun i => pairRows (n+countPair w*i) w
    (lookRight b d i) (a i) (a (peer b d i)))
def layerResult (n w : ℕ) (i : ℕ) := pairResult (n+countPair w*i) w
def layerSize (L w : ℕ) := countPair w * L

variable {a : DataBank} {x : ℕ → ℕ}

theorem layer_safe (ha : Available n L w a) (h : 2*b ∣ L) (d : ℕ) :
    Live n (layerSize L w) (layerRows n w b d a) := by
  apply tile_safe
  intro i hi
  exact pair_safe ((ha i hi).weaken (Nat.le_add_right _ _))
    ((ha _ (peer_inside (d:=d) h hi)).weaken (Nat.le_add_right _ _)) _

theorem layer_before (n w L : ℕ) : Available (n+layerSize L w) L w (layerResult n w) := by
  intro i hi
  apply (pair_before _ _).weaken
  unfold layerSize
  rw [Nat.add_assoc,← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

theorem layer_action (ha : Contains v L w a x) (hb : 2*b ∣ L)
    (h : Runs n (layerSize L w) (layerRows n w b d a) v) :
    Contains v L w (layerResult n w) (compareLayer b d x) := by
  intro i hi
  obtain ⟨hx,ha'⟩ := ha i hi
  obtain ⟨hy,hb'⟩ := ha _ (peer_inside (d:=d) hb hi)
  rw [peer_layer]
  refine ⟨?_,pair_action (tile_run h i hi) ha' hb' hx hy⟩
  split
  · exact (min_le_left _ _).trans_lt hx
  · exact max_lt hx hy

variable {α : Type} [Data α] {l e f g : α → ℕ} {A : α → DataBank}

def BinaryBank (A : α → DataBank) :=
  ∀ {i : α → ℕ}, Fast i → TableBits (fun q => A q (i q))

theorem layerRows_fast (hl : Fast l) (he : Fast e) (hf : Fast f) (hg : Fast g) (hA : BinaryBank A) :
    TableRows (fun q => layerRows (l q) (e q) (f q) (g q) (A q)) := by
  intro i hi
  apply tile_fast (f:=fun q j => pairRows (l q+countPair (e q)*j) (e q)
    (lookRight (f q) (g q) j) (A q j) (A q (peer (f q) (g q) j))) (countPair_fast he) hi
  intro j m hj hm
  exact pairRows_fast (nplus hl (nprod (countPair_fast he) hj)) he
    (right_fast hf hg hj) (hA hj) (hA (peer_fast hf hg hj)) hm

theorem layerResult_fast (hl : Fast l) (he : Fast e) :
    BinaryBank (fun q => layerResult (l q) (e q)) :=
  fun {_} hi => pairResult_fast (nplus hl (nprod (countPair_fast he) hi)) he

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Centered TM
section

/-! # Definition 2.1 for the physical grid transform of one oscillator axis -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.GridPrinter
open Computability Model Model.Generation BinaryQFT EffectiveLibraryBits EffectiveLibraryTime
open A2TM SmallEraseTM
open TMPlaceCore (cat fast_unsigned)
open Polynomial (X eval_X)

theorem width_bound (k : ℕ) : k ≤ (shift k).length := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k => rw [shift,gridShift,adjustment_cost]; omega

theorem read : Writes (charge parameters shift) (query parameters)
    (fun t => code (Ix.mk t.1,Ix.mk t.2)) := by
  have hm : Writes (charge parameters shift) (query parameters) (fun t => unsigned t.1) := by
    have hs : Poly (fun t => unsigned (TMParse.number t)) :=
      fast_unsigned.comp TMParse.number_fast
    have h := hs.apply (query_bound parameters shift)
    simpa only [query_eq,TMParse.number_unsigned] using h
  have hp : Writes (charge parameters shift) (query parameters) (fun t => unsigned t.2) := by
    have h := Poly.apply (show Poly TMParse.rest from TMParse.rest_fast) (query_bound parameters shift)
    simpa only [query_eq,TMParse.rest_unsigned] using h
  have hm' : Writes (charge parameters shift) (query parameters) (fun t => code (Ix.mk t.1)) :=
    EffectiveLibraryArithmetic.decode (n:=fun t : ℕ × ℕ => t.1) hm X
      (fun t => by rw [eval_X,charge]; have := width_bound t.1; omega)
  have hp' : Writes (charge parameters shift) (query parameters) (fun t => code (Ix.mk t.2)) :=
    EffectiveLibraryArithmetic.decode (n:=fun t : ℕ × ℕ => t.2) hp X
      (fun t => by rw [eval_X,charge]; omega)
  exact EffectiveLibraryInteger.tuple hm' hp'

theorem shift_uniform : Generation.Uniform parameters id shift := by
  obtain ⟨T⟩ := tables
  have hi := fast_id (α:=Ix × Ix)
  have hn := Small.of_fast hi.fst
  have ht := cat (fast_unsigned.comp hn.binary) (tape_fast T hn (Small.of_fast hi.snd))
  apply (uniform_iff _ _).mpr
  refine ⟨_,ht.apply (u:=fun t : ℕ × ℕ => (Ix.mk t.1,Ix.mk t.2)) read,?_⟩
  intro t
  obtain ⟨ts,hs,he⟩ := stream T t.1 t.2
  exact ⟨ts,hs,congrArg (fun s => unsigned t.1 ++ s) he⟩

theorem centered_eq :
    PulseGrid.centered = fun k => shift k ++ dagger (transform k) ++ shift k := by
  funext k
  cases k <;> rfl

theorem centered_uniform : Generation.Uniform parameters id PulseGrid.centered := by
  rw [centered_eq]
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append shift_uniform uniform_binary_inverse)
    shift_uniform

theorem centered_inverse_uniform :
    Generation.Uniform parameters id (fun k => dagger (PulseGrid.centered k)) :=
  TMAdjoint.uniform_dagger centered_uniform

theorem physical (k : ℕ) (hk : 0 < k) :
    (PulseGrid.centered k).length ≤ k^2+3*k+2 ∧ ∀ x y : Bits k,
      entry k (run (PulseGrid.centered k)) y x =
        Grid.gridDFT (label k y) (label k x) :=
  ⟨PulseGrid.centered_length k,PulseGrid.centered_entry hk⟩

end FourierSchur.OriginalAlphabet.GridPrinter

end
end

-- Small Uniform Chronology Stack
section

/-! # A rectangular tape of parallel sorting stages with explicit intermediate addresses -/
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

variable {w L i : ℕ} {v : ℕ → Bool} {a : DataBank} {x : ℕ → ℕ}
abbrev StageIndex := ℕ → ℕ × ℕ
def applyStages (d : StageIndex) (x : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => x
  | i+1 => compareLayer (d i).1 (d i).2 (applyStages d x i)

def offsetStage (n L w i : ℕ) := n+layerSize L w*i
def stackResult (n L w : ℕ) (a : DataBank) (i : ℕ) :=
  if i = 0 then a else layerResult (offsetStage n L w (i-1)) w
def stackRows (n L w : ℕ) (a : DataBank) (d : StageIndex) :=
  tile (layerSize L w) (fun i => layerRows (offsetStage n L w i) w (d i).1 (d i).2
    (stackResult n L w a i))

theorem offsetStage_succ (n L w i : ℕ) :
    offsetStage n L w (i+1) = offsetStage n L w i+layerSize L w := by
  rw [offsetStage,offsetStage,Nat.mul_succ,Nat.add_assoc]

theorem stackResult_succ (n L w i : ℕ) (a : DataBank) :
    stackResult n L w a (i+1) = layerResult (offsetStage n L w i) w := by
  simp [stackResult]

theorem stack_before (ha : Available n L w a) (i : ℕ) :
    Available (offsetStage n L w i) L w (stackResult n L w a i) := by
  cases i with
  | zero => simpa [stackResult,offsetStage] using ha
  | succ i =>
    rw [offsetStage_succ,stackResult_succ]
    exact layer_before _ _ _

variable {d : StageIndex}
def Aligned (L t : ℕ) (d : StageIndex) := ∀ i < t, 2*(d i).1 ∣ L

theorem stack_safe (ha : Available n L w a) (hd : Aligned L t d) :
    Live n (layerSize L w*t) (stackRows n L w a d) := by
  apply tile_safe
  intro i hi
  exact layer_safe (stack_before ha i) (hd i hi) _

theorem stack_prefix (ha : Contains v L w a x) (hd : Aligned L t d)
    (h : Runs n (layerSize L w*t) (stackRows n L w a d) v) (hi : i ≤ t) :
    Contains v L w (stackResult n L w a i) (applyStages d x i) := by
  induction i with
  | zero => simpa [stackResult,applyStages] using ha
  | succ i ih =>
    rw [stackResult_succ,applyStages]
    exact layer_action (ih (by omega)) (hd i hi) (tile_run h i hi)

variable {α : Type} [Data α] {l z e u : α → ℕ} {A : α → DataBank} {D : α → StageIndex}
theorem layerSize_fast (hz : Fast z) (he : Fast e) :
    Fast (fun q => layerSize (z q) (e q)) :=
  nprod (countPair_fast he) hz

theorem offsetStage_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hu : Fast u) :
    Fast (fun q => offsetStage (l q) (z q) (e q) (u q)) :=
  nplus hl (nprod (layerSize_fast hz he) hu)

theorem stackResult_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hA : BinaryBank A)
    (hu : Fast u) : BinaryBank (fun q => stackResult (l q) (z q) (e q) (A q) (u q)) := by
  intro i hi j hj
  simp only [stackResult,ite_apply]
  exact fast_if_eq (z:=0) hu (hA hi hj)
    (layerResult_fast (offsetStage_fast hl hz he (nat_sub.comp (hu.pair (fast_const 1)))) he hi hj)

def BinaryStages (D : α → StageIndex) :=
  ∀ {i : α → ℕ}, Fast i → Fast (fun q => D q (i q))

theorem stackRows_fast (hl : Fast l) (hz : Fast z) (he : Fast e)
    (hA : BinaryBank A) (hd : BinaryStages D) :
    TableRows (fun q => stackRows (l q) (z q) (e q) (A q) (D q)) := by
  intro i hi
  apply tile_fast (f:=fun q j => layerRows (offsetStage (l q) (z q) (e q) j) (e q)
    (D q j).1 (D q j).2 (stackResult (l q) (z q) (e q) (A q) j)) (layerSize_fast hz he) hi
  intro j m hj hm
  exact layerRows_fast (offsetStage_fast hl hz he hj) he (hd hj).fst (hd hj).snd
    (stackResult_fast hl hz he hA hj) hm

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Bank TM
section

/-! # Uniform forward and inverse grid transforms on consecutive oscillator registers

The size input is a binary triple (κ-1, number of axes minus two,
number of data wires). Every actual nonempty oscillator grid has at
least four axes. The data wires are untouched and may be arbitrarily
numerous. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.OriginalAlphabet.GridPrinter
open Computability Model Model.Generation Control EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryBinary (nat_add nat_mul)
open EffectiveLibraryInteger (tuple)
open TMPlaceCore (cat fast_unsigned)
open PulseGrid Hot Retained.Printer
open SmallEraseTM (parameters)
open scoped Classical

def bank (s k : ℕ) : Circuit (s*k) :=
  batch (rows s k) (fun _ => centered k) (List.finRange s)

def forward (s k n : ℕ) : Circuit (s*k+n) := place (flat (s*k) n) (bank s k)

theorem bank_length (s k : ℕ) : (bank s k).length = s*(centered k).length := by
  rw [bank,batch_length _ _ _ (centered k).length (fun _ => rfl),List.length_finRange]

theorem forward_length (s k n : ℕ) : (forward s k n).length ≤ s*(k^2+3*k+2) := by
  rw [forward,place_length,bank_length]
  exact Nat.mul_le_mul_left _ (centered_length k)

def tag := Function.Embedding.refl ℕ
def bits (x : ℕ) := x.unpair.1+1
def count (x : ℕ) := x.unpair.2.unpair.1
def data (x : ℕ) := x.unpair.2.unpair.2
def grid (x : ℕ) := (count x+2)*bits x
def width (x : ℕ) := grid x+data x

abbrev Pos := Digit count
def params := binary (unit tag count)
def base (x : Pos) := centered (bits x.1)
def row (x : Pos) := place (bankLayout (rows (count x.1+2) (bits x.1)) x.2) (base x)

theorem fadd {α : Type} [Data α] {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun z => f z + g z) := nat_add.comp (hf.pair hg)
theorem fmul {α : Type} [Data α] {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun z => f z * g z) := nat_mul.comp (hf.pair hg)
theorem bits_fast : Fast bits := fadd TMPair.unpair.fst (fast_const 1)

theorem count_fast : Fast count := (TMPair.unpair.comp TMPair.unpair.snd).fst
theorem data_fast : Fast data := (TMPair.unpair.comp TMPair.unpair.snd).snd

theorem grid_fast : Fast grid :=
  fmul (fadd count_fast (fast_const 2)) bits_fast

theorem width_fast : Fast width := fadd grid_fast data_fast

def slotQuery (s : Tape) :=
  unsigned (bits (TMParse.number s).unpair.1.unpair.1) ++ TMParse.rest s

theorem base_uniform : Generation.Uniform params _ base := by
  have hh : Poly slotQuery :=
    cat (fast_unsigned.comp (bits_fast.comp ((TMPair.unpair.comp TMPair.unpair.fst).fst.comp
      TMParse.number_fast))) TMParse.rest_fast
  refine uniform_pullback centered_uniform (fun x : Pos => bits x.1) params slotQuery hh ?_
  intro x q
  rw [slotQuery,params,request,TMParse.number_unsigned,TMParse.rest_unsigned,SmallEraseTM.query_eq]
  change unsigned (bits (Nat.pair (Nat.pair x.1 (count x.1)) x.2.val).unpair.1.unpair.1) ++ _ =
    unsigned (bits x.1) ++ _
  rw [Nat.unpair_pair,Nat.unpair_pair]

def addr (v : ℕ × ℕ) (j : ℕ) := j+bits v.1*v.2

theorem row_uniform : Generation.Uniform params _ row := by
  have hk := read_key (unit tag count) base
  have hu := TMPair.unpair
  have hi := ((TMPair.unpair.comp hu.fst).fst.pair hu.snd).apply
    (u:=fun t : Pos × ℕ => unit tag count t.1) hk
  have hh : Writes (charge params base) (query params) (fun t => code (t.1.1,t.1.2.val)) := by
    refine TMList.writes_congr hi ?_
    intro t
    change code ((Nat.pair (Nat.pair t.1.1 (count t.1.1)) t.1.2.val).unpair.1.unpair.1,
      (Nat.pair (full tag count t.1.1) t.1.2.val).unpair.2) = _
    simp only [Nat.unpair_pair]
  have hf := fast_id (α:=(ℕ × ℕ) × ℕ)
  have ha := fadd hf.snd (fmul (bits_fast.comp hf.fst.fst) hf.fst.snd)
  exact Rewire.uniform (M:=fun x : Pos => grid x.1) base_uniform
    (fun x => bankLayout (rows (count x.1+2) (bits x.1)) x.2)
    (fun x => (x.1,x.2.val)) hh (fun z => grid z.1)
    (grid_fast.comp (fast_id (α:=ℕ × ℕ)).fst) (fun _ => rfl) addr ha
    (fun x i => (rows_at x.2 i).symm)

theorem bank_uniform : Generation.Uniform parameters grid (fun x => bank (count x+2) (bits x)) := by
  have hp : ∀ x, 0 < (row x).length := by
    intro x
    rw [row,place_length,base,centered_eq,List.length_append,List.length_append]
    have hw := width_bound (bits x.1)
    have hb : 0 < bits x.1 := Nat.succ_pos _
    omega
  have hb := assemble_uniform (tag:=tag) (p:=count) (N:=grid) (D:=row)
    row_uniform (total_bound (N:=grid) row hp)
  let f := fun s : Tape =>
    unsigned (Nat.pair (TMParse.number s) (count (TMParse.number s))) ++ TMParse.rest s
  have hf : Poly f :=
    cat (fast_unsigned.comp (Hot.Actual.pair_nat TMParse.number_fast
      (count_fast.comp TMParse.number_fast))) TMParse.rest_fast
  refine uniform_pullback hb id parameters f hf ?_
  intro x q
  rw [SmallEraseTM.query_eq,request]
  simp only [f,TMParse.number_unsigned,TMParse.rest_unsigned]
  rfl

def program (x : ℕ) : Circuit (width x) := forward (count x+2) (bits x) (data x)

theorem uniform : Generation.Uniform parameters width program :=
  SmallEraseTM.uniform_flat bank_uniform data width_fast

theorem inverse_uniform : Generation.Uniform parameters width (fun x => dagger (program x)) :=
  TMAdjoint.uniform_dagger uniform

end FourierSchur.OriginalAlphabet.GridPrinter

end
end

-- Small Uniform Chronology Schedule
section

/-! # Binary rectangular indices for all merge layers, including the idle suffixes -/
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

open Primitives (width width_pow)
open SmallValid (bits)
variable {j i : ℕ}

def gridInstruction (m j i : ℕ) := (boundedStage m j,
  if i ≤ j then boundedStage m (j-i) else 0)
def gridIndex (m t : ℕ) := gridInstruction m (t / bits m) (t % bits m)

theorem grid_indexed (hj : j < bits m) (hi : i < bits m) :
    gridIndex m (bits m*j+i) = (width j,if i ≤ j then width (j-i) else 0) := by
  have h := Nat.zero_lt_of_lt hj
  unfold gridIndex
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ h,Nat.div_eq_of_lt hi,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
  unfold gridInstruction boundedStage
  rw [min_eq_left hj.le,min_eq_left (by omega : j-i ≤ bits m)]

theorem grid_aligned (m : ℕ) : Aligned (width (bits m)) (bits m*bits m) (gridIndex m) := by
  intro t ht
  have h : 0 < bits m := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at ht
    omega
  have hj := (Nat.div_lt_iff_lt_mul h).mpr ht
  have hi := Nat.mod_lt t h
  have hu := grid_indexed hj hi
  rw [Nat.div_add_mod] at hu
  rw [hu]
  change 2*width (t/bits m) ∣ width (bits m)
  rw [width_pow,width_pow,← pow_succ']
  exact pow_dvd_pow _ hj

theorem idle_layer (b : ℕ) (x : ℕ → ℕ) : compareLayer b 0 x = x := by
  funext i
  simp [compareLayer]

def mergePart (j i : ℕ) (x : ℕ → ℕ) :=
  ((List.range (j+1)).reverse.take i).foldl
    (fun a r => compareLayer (width j) (width r) a) x

theorem mergePart_step (j i : ℕ) (x : ℕ → ℕ) :
    mergePart j (i+1) x =
      compareLayer (width j) (if i ≤ j then width (j-i) else 0) (mergePart j i x) := by
  rw [mergePart,mergePart]
  split
  · rename_i hi
    rw [List.take_succ_eq_append_getElem (by simpa using (Nat.lt_succ_of_le hi) :
      i < (List.range (j+1)).reverse.length),List.foldl_append,
      List.foldl_cons,List.foldl_nil,List.getElem_reverse,List.getElem_range,List.length_range,
      Nat.add_sub_cancel]
  · rename_i hi
    have h : (List.range (j+1)).reverse.length ≤ i := by simp;omega
    rw [List.take_of_length_le (h.trans (Nat.le_succ i)),List.take_of_length_le h,idle_layer]

theorem mergePart_done (hj : j < i) (x : ℕ → ℕ) : mergePart j i x = singleMerge j 1 x := by
  rw [mergePart,List.take_of_length_le (by simpa using hj :
    (List.range (j+1)).reverse.length ≤ i),singleMerge]
  simp only [mul_one]

theorem grid_part (hj : j < bits m) (hi : i ≤ bits m) (x : ℕ → ℕ) :
    applyStages (gridIndex m) x (bits m*j+i) =
      mergePart j i (applyStages (gridIndex m) x (bits m*j)) := by
  induction i with
  | zero => simp [mergePart]
  | succ i ih =>
    rw [Nat.add_succ,applyStages,grid_indexed hj hi,ih (by omega),mergePart_step]

theorem grid_initial (hj : j ≤ bits m) (x : ℕ → ℕ) :
    applyStages (gridIndex m) x (bits m*j) = sortedGrid j x := by
  induction j with
  | zero => simp [applyStages,sortedGrid]
  | succ j ih =>
    rw [Nat.mul_succ,grid_part hj le_rfl,mergePart_done hj,ih (by omega),singleMerge_eq,sortedGrid]

theorem grid_evaluation (m : ℕ) (x : ℕ → ℕ) :
    applyStages (gridIndex m) x (bits m*bits m) = gridSort (bits m) x := by
  rw [grid_initial le_rfl,gridSort_eq]

variable {α : Type} [Data α] {z k l : α → ℕ}
theorem gridInstruction_fast (hz : Fast z) (hk : Fast k) (hl : Fast l) :
    Fast (fun q => gridInstruction (z q) (k q) (l q)) :=
  (stage_fast hz hk).pair
    (A2TM.choose (p:=fun q => l q ≤ k q) (EffectiveLibraryBinary.nat_le.comp (hl.pair hk))
      (stage_fast hz (nat_sub.comp (hk.pair hl))) (fast_const 0))

theorem gridIndex_fast (hz : Fast z) : BinaryStages (fun q => gridIndex (z q)) := by
  intro i hi
  have h := small_index.binary.comp hz
  exact gridInstruction_fast hz (TMDiv.nat_div.comp (hi.pair h)) (TMDiv.nat_mod.comp (hi.pair h))

end FourierSchur.SmallUniform

end
end
