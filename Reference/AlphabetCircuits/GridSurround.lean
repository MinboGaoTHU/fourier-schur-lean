import Reference.CircuitPrimitives.SmallUniformBlockAddress
import Reference.AlphabetCircuits.HotControl
import Reference.Interactions.PriceChecked

-- Original Alphabet Grid Surround
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    b+a+w+(N-(w+m)) = a+N := by sorry

theorem room (e : Fin b ≃ Fin m) (a : ℕ) (h : w+m ≤ N) : b+a+w ≤ a+N := by sorry

def orderCircuit (e : Fin b ≃ Fin m) (a : ℕ) (h : w+m ≤ N) (U : Circuit N) :=
  relabel (padWires (order e a w).symm (N-(w+m)) (by omega) (align e a h))
    (place (turn (flat a N)) U)

theorem order_length (e : Fin b ≃ Fin m) (a : ℕ) (h : w+m ≤ N) (U : Circuit N) :
    (orderCircuit e a h U).length = U.length := by sorry

theorem order_norm (e : Fin b ≃ Fin m) (a : ℕ) (h : w+m ≤ N) (U : Circuit N)
    (x y : Space (b+a+w)) :
    ‖defect (orderCircuit e a h U) (room e a h) x y‖ =
      ‖defect (place (turn (flat a N)) U) (Nat.add_le_add_left h a)
        (PulseRoutePlace.transport (order e a w) x)
        (PulseRoutePlace.transport (order e a w) y)‖ := by sorry

def surround (j : n ≤ N) (C : Circuit n) (U : Circuit N) :=
  extendCircuit j C ++ U ++ dagger (extendCircuit j C)

theorem surround_length (j : n ≤ N) (C : Circuit n) (U : Circuit N) :
    (surround j C U).length = 2*C.length+U.length := by sorry

theorem surround_norm (i : b ≤ n) (j : n ≤ N) (C : Circuit n) (U : Circuit N) (x y : Space b) :
    ‖defect (surround j C U) (i.trans j) x y‖ =
      ‖defect U j (Model.run C (ReachPad i x)) (Model.run C (ReachPad i y))‖ := by sorry

theorem seedRoom (e : Fin b ≃ Fin m) (a : ℕ) (h : w+m ≤ N) : b+a ≤ a+N := by sorry

def combine (e : Fin b ≃ Fin m) (a : ℕ) (h : w+m ≤ N) (C : Circuit (b+a)) (U : Circuit N) :=
  surround (seedRoom e a h) C (orderCircuit e a h U)

theorem combine_length (e : Fin b ≃ Fin m) (a : ℕ) (h : w+m ≤ N) (C : Circuit (b+a))
    (U : Circuit N) : (combine e a h C U).length = 2*C.length+U.length := by sorry

theorem combine_norm (e : Fin b ≃ Fin m) (a : ℕ) (h : w+m ≤ N) (C : Circuit (b+a))
    (U : Circuit N) (x y : Space b) :
    let T := fun v => PulseRoutePlace.transport (order e a w) (clean _ w (Model.run C (clean b a v)))
    ‖defect (combine e a h C U) ((Nat.le_add_right b a).trans (seedRoom e a h)) x y‖ =
      ‖defect (place (turn (flat a N)) U) (Nat.add_le_add_left h a) (T x) (T y)‖ := by sorry

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Pulse Grid Chain Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (Real.exp (-A*L)) := by sorry

end FourierSchur.PulseGrid

end
end

-- Small Uniform Sort Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => toRight (s q) (d q) (i q)) := by sorry

theorem left_selector (hs : Fast s) (hd : Fast d) (hi : Fast i) :
    Fast (fun q => toLeft (s q) (d q) (i q)) := by sorry

theorem right_fast (hs : Fast s) (hd : Fast d) (hi : Fast i) :
    Fast (fun q => lookRight (s q) (d q) (i q)) := by sorry

theorem left_fast (hs : Fast s) (hd : Fast d) (hi : Fast i) :
    Fast (fun q => lookLeft (s q) (d q) (i q)) := by sorry

theorem peer_fast (hs : Fast s) (hd : Fast d) (hi : Fast i) :
    Fast (fun q => peer (s q) (d q) (i q)) := by sorry

def boundedStage (m j : ℕ) := width (min j (SmallValid.bits m))

theorem small_index : Small SmallValid.bits := by sorry

theorem min_binary {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun q => min (f q) (g q)) := by sorry

theorem width_min {f g : α → ℕ} (hf : Fast f) (hg : Small g) :
    Fast (fun q => width (min (f q) (g q))) := by sorry

theorem stage_fast (hs : Fast s) (hj : Fast j) :
    Fast (fun q => boundedStage (s q) (j q)) := by sorry

def networkLine (m j d i : ℕ) :=
  (lookRight (boundedStage m j) (boundedStage m d) i,
    lookLeft (boundedStage m j) (boundedStage m d) i,
    peer (boundedStage m j) (boundedStage m d) i)

theorem networkLine_fast (hs : Fast s) (hj : Fast j) (hd : Fast d) (hi : Fast i) :
    Fast (fun q => networkLine (s q) (j q) (d q) (i q)) := by sorry

def pairLine (k j d i : ℕ) := networkLine (SmallValid.spanSize k + SmallValid.spanSize k) j d i

theorem pairLine_fast (hs : Fast s) (hj : Fast j) (hd : Fast d) (hi : Fast i) :
    Fast (fun q => pairLine (s q) (j q) (d q) (i q)) := by sorry

theorem read_line {β : Type*} [LinearOrder β] (m j d i : ℕ)
    (hj : j < SmallValid.bits m) (hd : d ≤ j) (x : ℕ → β) :
    compareLayer (width j) (width d) x i =
      let p := networkLine m j d i
      if p.1 then min (x i) (x p.2.2) else if p.2.1 then max (x p.2.2) (x i) else x i := by sorry

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Decode
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (opening k l L d a dual).length = walkPrice k l L d a := by sorry

def decode (e : g*r = 2^bits L countPower d) (a : ℝ) (dual : Bool)
    (h : gridBits g r κ + pairBits k l g r ≤ N) (U : Circuit N) :=
  combine (pairWire k l e) (seedSize L d a) h (opening k l L d a dual) U

theorem decode_length (e : g*r = 2^bits L countPower d) (a : ℝ) (dual : Bool)
    (h : gridBits g r κ + pairBits k l g r ≤ N) (U : Circuit N) :
    (decode e a dual h U).length = 2*walkPrice k l L d a + U.length := by sorry

theorem data_room (e : g*r = 2^bits L countPower d) (a : ℝ)
    (h : gridBits g r κ + pairBits k l g r ≤ N) :
    dataSize k l (bits L countPower d) ≤ seedSize L d a + N := by sorry

theorem decode_square (e : g*r = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ) (dual : Bool)
    (h : gridBits g r κ + pairBits k l g r ≤ N) (U : Circuit N) (x y : States k l g r) :
    let D := library.sampler e hL a
    ‖defect (decode e a dual h U) (data_room e a h)
      (pairEncode k l e x.val) (pairEncode k l e y.val)‖^2 =
      ∑ z, ‖defect U h (blank κ k l g r dual D x z) (blank κ k l g r dual D y z)‖^2 := by sorry

theorem clear (e : g*r = 2^bits L countPower d) (hL : 240 ≤ L) (a : ℝ) (dual : Bool)
    (h : gridBits g r κ + pairBits k l g r ≤ N) (U : Circuit N)
    (x y : I → States k l g r)
    (he : let D := library.sampler e hL a
          CoherentBound (fun i z => defect U h
            (blank κ k l g r dual D (x i) z) (blank κ k l g r dual D (y i) z)) ε) :
    let f := fun i => ‖defect (decode e a dual h U) (data_room e a h)
      (pairEncode k l e (x i).val) (pairEncode k l e (y i).val)‖^2
    Summable f ∧ √(∑' i, f i) ≤ ε := by sorry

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
      (blank κ k l g r dual D (x i) z) (blank κ k l g r dual D (y i) z)) (δ+ε+δ) := by sorry

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Original Alphabet Grid List
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (h.trans (le_max_left m N)) x z‖ ≤ ‖defect C h x y‖ + ‖defect D j y z‖ := by sorry

theorem serial (T : Duhamel.Flow X) (R : E → Prop) (f : E → Space n)
    (hR : ∀ i t v, R v → R (T.P i t v))
    (p : FourierSchur.Pulse.Word J)
    (hp : ∀ a ∈ p, ∃ N, ∃ h : n ≤ N, ∃ U : Circuit N, U.length ≤ B ∧
      ∀ v, R v → ‖defect U h (f v) (f (T.P a.1 a.2 v))‖ ≤ δ) :
    ∃ N, ∃ h : n ≤ N, ∃ U : Circuit N, U.length ≤ p.length*B ∧
      ∀ v, R v → ‖defect U h (f v) (f (Duhamel.evolve T p 1 v))‖ ≤ p.length * δ := by sorry

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Pulse Grid Chain Once
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    CoherentBound (fun i z => defect Q h (x i z) (w i z)) (ε+δ) := by sorry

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
      (2*Real.exp (-A*L)) := by sorry

end FourierSchur.PulseGrid

end
end

-- Small Uniform Chronology
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (decodeStep ρ r h).eval x = valueAt v r := by sorry

theorem decodeStep_record (ρ : Fin n → Fin n) (r : Step) (h : permitted n r)
    (e : BankMap n m (t+1) N) (a : ℕ → ℕ)
    (he : ∀ i, (e.input (ρ i)).val = a i.val) :
    recordTap (bankTap e (decodeStep ρ r h)) =
      locate e.extra.val (e.target 0).val (e.temp 0).val a r := by sorry

def extendMap (ρ : Fin n → Fin n) (j : Fin (n+1)) : Fin (n+1) :=
  if h : j.val < n then (ρ ⟨j.val,h⟩).succ else 0

theorem extend_read {α : Type*} (ρ : Fin n → Fin n) (x : Fin n → α)
    (v : ℕ → α) (hv : ∀ i, x (ρ i) = v i.val) (i : Fin (n+1)) :
    Fin.cons (α:=fun _ => α) (v n) x (extendMap ρ i) = v i.val := by sorry

def nextStep (r : ℕ → Step) (i : ℕ) := r (i+1)

theorem live_tail {r : ℕ → Step} (h : Live n (t+1) r) :
    Live (n+1) t (nextStep r) := by sorry

theorem run_tail {r : ℕ → Step} {v : ℕ → Bool} (h : Runs n (t+1) r v) :
    Runs (n+1) t (nextStep r) v := by sorry

end FourierSchur.SmallUniform

end
end

-- Pulse Grid Chain Finite
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      L^(countPower+4+smallPower ((A+1)+1) (a+1)*4+countPower) * price := by sorry

end FourierSchur.PulseGrid

end
end

-- Small Uniform Chronology Compile
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Behavior ρ r o (.step (decodeStep ρ (r 0) (h 0 (by omega))) p) := by sorry

theorem layout_step {p : Program (n+1) (m+1) t} (ρ : Fin n → Fin n)
    (h : Live n (t+1) r) (hp : Layout (extendMap ρ) (nextStep r) o p) :
    Layout ρ r o (.step (decodeStep ρ (r 0) (h 0 (by omega))) p) := by sorry

theorem lower_chronology (hr : Live n t r) (ho : Results n m t o) (ρ : Fin n → Fin n) :
    ∃ p : Program n (m+1) t, Behavior ρ r o p ∧ Layout ρ r o p := by sorry

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Finite
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖target k l g r dual y x‖ = ‖x‖ := by sorry

theorem depth_error (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (A : ℝ) :
    let B := quality (A+1+1+1) a countPower
    Real.exp (-(B*L)) + Real.exp (-(A+1)*L) + Real.exp (-(B*L)) ≤ Real.exp (-A*L) := by sorry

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
        ‖defect V h (data k l e x) (data k l e (target k l g r dual y x))‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Small Uniform Chronology Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem input_number (i : Fin k) : (NandCompiler.left k m i).val = i.val := by sorry

theorem temp_number (i : Fin (pairNodes k m)) :
    (replyTemp k m n i).val = labelBits k+1+area m n+i.val := by sorry

theorem physical_before (i : Fin (labelBits k)) :
    physical k m n i.val = i.val := by sorry

theorem physical_after (i : ℕ) :
    physical k m n (labelBits k+i) = labelBits k+1+area m n+i := by sorry

theorem input_address (j : Fin (n+1)) (i : Fin (labelBits k)) :
    ((responseBank k m j).input (id i)).val = physical k m n i.val := by sorry

theorem temp_address (j : Fin (n+1)) (i : Fin (pairNodes k m)) :
    ((responseBank k m j).temp i).val = physical k m n (labelBits k+i.val) := by sorry

theorem fresh_number (k m : ℕ) (j : Fin (n+1)) :
    ((responseBank k m j).extra).val = labelBits k := by sorry

def chronological (k m n j i : ℕ) (r : Step) : View :=
  if i < pairNodes k m then
    locate (labelBits k) (labelBits k+1+j) (physical k m n (labelBits k+i)) (physical k m n) r
  else (0,1,2,true,false)

variable {r : ℕ → Step} {o : ℕ → ℕ} {p : ReplyProgram k m}
theorem chronological_command (j : Fin (n+1)) (hp : Layout (n:=labelBits k) (m:=m) (t:=pairNodes k m) id r o p) (i : ℕ) :
    recordTap (@tapAt (replyWidth k m n) (wide_response k m n) (traceOf p (responseBank k m j)).cmds i) =
      chronological k m n j.val i (r i) := by sorry

theorem chronological_source (j : Fin (n+1)) (hp : Layout (n:=labelBits k) (m:=m) (t:=pairNodes k m) id r o p) (i : Fin (m+1)) :
    ((traceOf p (responseBank k m j)).send.src i).val = physical k m n (o i.val) := by sorry

variable {s b v l j i : ℕ → ℕ}

def pointer (b h i : ℕ) := if i < b then i else b+1+h+(i-b)

theorem pointer_fast (hb : Fast b) (hs : Fast s) (hi : Fast i) :
    Fast (fun q => pointer (b q) (s q) (i q)) := by sorry

theorem physical_fast (hs : Fast s) (hb : Fast b) (hv : Fast v) (hi : Fast i) :
    Fast (fun q => physical (s q) (b q) (v q) (i q)) := by sorry

theorem record_fast (hs : Fast s) (hb : Fast b) (hv : Fast v) (hj : Fast j) (hi : Fast i)
    {z : ℕ → Step} (hz : Fast z) :
    Fast (fun q => chronological (s q) (b q) (v q) (j q) (i q) (z q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        ‖defect V hw (data k l e x) (data k l e ((pulseFlow k l h).P i t x))‖ ≤ δ := by sorry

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
          (data k l e (Duhamel.evolve (pulseFlow k l h) p 1 x))‖ ≤ p.length * δ := by sorry

theorem data_dist (e : g*r = 2^bits L countPower d) (x y : States k l g r) :
    ‖data k l e x - data k l e y‖ = ‖x-y‖ := by sorry

theorem adjust {M : ℕ} (e : g*r = 2^bits L countPower d)
    (hw : dataSize k l (bits L countPower d) ≤ M) (V : Circuit M)
    (x y z : States k l g r) :
    ‖defect V hw (data k l e x) (data k l e z)‖ ≤
      ‖defect V hw (data k l e x) (data k l e y)‖ + ‖y-z‖ := by sorry

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Small Uniform Chronology Issue
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (h : Fast (fun q => recordTap (t q))) : TapFast t := by sorry

variable {s b v : ℕ → ℕ} {j : ∀ q, Fin (v q+1)}
variable {r : ℕ → ℕ → Step} {o : ℕ → ℕ → ℕ} {p : ∀ q, ReplyProgram (s q) (b q)}

theorem use_fast {α : Type} [Data α] {a b : ℕ → α} (h : ∀ i, a i = b i) (hb : Fast b) :
    Fast a := by sorry

def Issued (h : 3 ≤ N) (e : BankMap n m t N) (p : Program n (m+1) t)
    (f : ℕ → View) (g : ℕ → ℕ) : Prop :=
  (∀ i, recordTap (tapAt h (traceOf p e).cmds i) = f i) ∧
    (∀ i, ((traceOf p e).send.src i).val = g i.val)

theorem issued_at {r₀ : ℕ → Step} {o₀ : ℕ → ℕ} {P : ReplyProgram k m}
    (J : Fin (n+1)) (hP : Layout (n:=labelBits k) (m:=m) (t:=pairNodes k m) id r₀ o₀ P) :
    Issued (wide_response k m n) (responseBank k m J) P
      (fun i => chronological k m n J.val i (r₀ i)) (fun i => physical k m n (o₀ i)) := by sorry

theorem read_binary {w l t r : ℕ → ℕ}
    (h : ∀ q, 3 ≤ w q) (e : ∀ q, BankMap (l q) (r q) (t q) (w q))
    (p : ∀ q, Program (l q) (r q+1) (t q)) (f : ℕ → ℕ → View) (g : ℕ → ℕ → ℕ)
    (hc : ∀ q, Issued (h q) (e q) (p q) (f q) (g q))
    (hf : Fast (fun z : ℕ => f z.unpair.1 z.unpair.2))
    (hg : Fast (fun z : ℕ => g z.unpair.1 (min z.unpair.2 (r z.unpair.1)))) :
    NANDFields h e p := by sorry

theorem chronological_read
    (hp : ∀ q, Layout (n:=labelBits (s q)) (m:=b q) (t:=pairNodes (s q) (b q)) id (r q) (o q) (p q))
    (hf : Fast (fun z : ℕ => chronological (s z.unpair.1) (b z.unpair.1) (v z.unpair.1)
      (j z.unpair.1).val z.unpair.2 (r z.unpair.1 z.unpair.2)))
    (hg : Fast (fun z : ℕ => physical (s z.unpair.1) (b z.unpair.1) (v z.unpair.1)
      (o z.unpair.1 (min z.unpair.2 (b z.unpair.1))))) :
    replySources (s:=s) (r:=b) (v:=v) j p := by sorry

theorem chronological_fields (hs : Fast s) (hb : Fast b) (hv : Fast v)
    (hj : Fast (fun q => (j q).val)) (hp : ∀ q, Layout (n:=labelBits (s q)) (m:=b q) (t:=pairNodes (s q) (b q)) id (r q) (o q) (p q))
    (hr : Fast (fun z : ℕ => r z.unpair.1 z.unpair.2))
    (ho : Fast (fun z : ℕ => o z.unpair.1 (min z.unpair.2 (b z.unpair.1)))) :
    replySources (s:=s) (r:=b) (v:=v) j p := by sorry

theorem from_chronological (hs : Fast s) (hb : Fast b) (hv : Fast v)
    (hj : Fast (fun q => (j q).val)) (hp : ∀ q, Layout (n:=labelBits (s q)) (m:=b q) (t:=pairNodes (s q) (b q)) id (r q) (o q) (p q))
    (hr : Fast (fun z : ℕ => r z.unpair.1 z.unpair.2))
    (ho : Fast (fun z : ℕ => o z.unpair.1 (min z.unpair.2 (b z.unpair.1)))) :
    SlotFast (s:=s) (r:=b) (v:=v) j p := by sorry

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Restricted
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    blockPrice k l g r L d price a (A+1+1) ≤ restrictedPrice k l g r L d price a A := by sorry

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
          Real.exp (-A*L) := by sorry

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
          Real.exp (-A*L) := by sorry

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Small Uniform Chronology Family
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ProgramsValid (compileAll h) := by sorry

theorem compileAll_layout (h : ScriptSafe r o) (k i j : ℕ) :
    Layout (n:=labelBits k) (m:=subRows k) (t:=pairNodes k (subRows k)) id (r k i j) (o k i j) (compileAt h k i j) := by sorry

theorem compileAll_fast (h : ScriptSafe r o) (hr : BinaryRows r) (ho : BinaryRows o) :
    ProgramsFast (compileAll h) := by sorry

theorem chronological_queries (h : ScriptSafe r o) (hr : ScriptAnswer r o)
    (hf : BinaryRows r) (hg : BinaryRows o) :
    QueryValid (compilePairs (compileAll h)) ∧ QueryGenerated (compilePairs (compileAll h)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    pairEncode k l e x = ∑ i, x i • ket ((pairIndex k l e).symm i) := by sorry

def raw (k l j : ℕ) (x : HaarPair.Joint k l j) := wordRegister (Words k l j) x

theorem expand_state (e : s = 2^b) (h : j ≤ s) (x : HaarPair.Joint k l j) :
    PulseRoutePlace.transport (expandWires k l e h)
      (clean _ (zeroBitsCount k l j b) (raw k l j x)) =
      pairEncode k l e (padJoint k l (inside h) x) := by sorry

theorem expand_size (k l : ℕ) (e : s = 2^b) (h : j ≤ s) :
    rawBits k l j + zeroBitsCount k l j b = dataSize k l b := by sorry

theorem original_room (e : s = 2^b) (h : j ≤ s) (hw : dataSize k l b ≤ M) :
    rawBits k l j ≤ M := by sorry

def unpadCircuit (e : s = 2^b) (h : j ≤ s) (hw : dataSize k l b ≤ M) (V : Circuit M) :=
  relabel (padWires (expandWires k l e h).symm (M-dataSize k l b)
    (Nat.add_sub_of_le hw) (by rw [expand_size k l e h,Nat.add_sub_of_le hw])) V

theorem unpad_length (e : s = 2^b) (h : j ≤ s) (hw : dataSize k l b ≤ M) (V : Circuit M) :
    (unpadCircuit e h hw V).length = V.length := by sorry

theorem unpad_norm (e : s = 2^b) (h : j ≤ s) (hw : dataSize k l b ≤ M)
    (V : Circuit M) (x y : HaarPair.Joint k l j) :
    ‖defect (unpadCircuit e h hw V) (original_room e h hw) (raw k l j x) (raw k l j y)‖ =
      ‖defect V hw (pairEncode k l e (padJoint k l (inside h) x))
        (pairEncode k l e (padJoint k l (inside h) y))‖ := by sorry

end FourierSchur.OriginalAlphabet.VacuumGrid

end
end

-- Small Uniform Chronology Loop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live (n+a) b (fun i => r (a+i)) := by sorry

theorem runs_piece (h : Runs n t r v) (a b : ℕ) (hb : a+b ≤ t) :
    Runs (n+a) b (fun i => r (a+i)) v := by sorry

theorem value_fixed {s : Step} {w : ℕ → Bool} (h : permitted n s)
    (hw : ∀ i < n, v i = w i) : valueAt v s = valueAt w s := by sorry

theorem execute (h : Live n t r) (x : ℕ → Bool) :
    ∃ v, (∀ i < n, v i = x i) ∧ Runs n t r v := by sorry

def tile (s : ℕ) (f : ℕ → ℕ → Step) (i : ℕ) := f (i/s) (i%s)

theorem tile_at (f : ℕ → ℕ → Step) {s i : ℕ} (hi : i < s) (a : ℕ) :
    tile s f (s*a+i) = f a i := by sorry

theorem tile_safe {s : ℕ} {f : ℕ → ℕ → Step}
    (h : ∀ a < t, Live (n+s*a) s (f a)) :
    Live n (s*t) (tile s f) := by sorry

theorem tile_run {s : ℕ} {f : ℕ → ℕ → Step}
    (h : Runs n (s*t) (tile s f) v) (a : ℕ) (ha : a < t) : Runs (n+s*a) s (f a) v := by sorry

variable {α : Type} [Data α] {s i : α → ℕ}
theorem tile_fast {f : α → ℕ → ℕ → Step} (hs : Fast s) (hi : Fast i)
    (h : ∀ {a b : α → ℕ}, Fast a → Fast b → Fast (fun q => f q (a q) (b q))) :
    Fast (fun q => tile (s q) (f q) (i q)) := by sorry

theorem fast_nand {x y : α → ℕ} (hx : Fast x) (hy : Fast y) :
    Fast (fun q => nand (x q) (y q)) := by sorry

theorem fast_fixed {x : α → Bool} (hx : Fast x) :
    Fast (fun q => fixedStep (x q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Time Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (V i).length ≤ B ∧ ∀ v, ‖defect (V i) hw (f v) (f (T (w i) v))‖ ≤ ‖v‖*δ := by sorry

def front (p N : ℕ) := turn (flat p N)

def tick (V : Circuit N) (b : Bool) : Circuit N := if b then V else []

theorem controlled_digit (i : Fin p) (V : Circuit N) :
    ∃ D : Circuit (p+N), D.length ≤ 22*V.length ∧
      ∀ ψ t, split (front p N) (run D ψ) t =
        run (tick V (t i)) (split (front p N) ψ t) := by sorry

def selected (V : Fin p → Circuit N) (t : Bits p) (is : List (Fin p)) :=
  is.flatMap fun i => tick (V i) (t i)

theorem selected_cons (V : Fin p → Circuit N) (t : Bits p) (i : Fin p) (is : List (Fin p)) :
    selected V t (i::is) = tick (V i) (t i) ++ selected V t is := by sorry

theorem controlled_list (V : Fin p → Circuit N) (hV : ∀ i, (V i).length ≤ B) (is : List (Fin p)) :
    ∃ C : Circuit (p+N), C.length ≤ is.length * (22*B) ∧
      ∀ ψ t, split (front p N) (run C ψ) t =
        run (selected V t is) (split (front p N) ψ t) := by sorry

theorem tick_bound (w : ℝ) (T : ℝ → E → E) (h₀ : ∀ v, T 0 v = v)
    (f : E → Space n) (hw : n ≤ N) (V : Circuit N) (hδ : 0 ≤ δ)
    (hV : ∀ v, ‖defect V hw (f v) (f (T w v))‖ ≤ ‖v‖ * δ) (v : E) (b : Bool) :
    ‖defect (tick V b) hw (f v) (f (T (if b then w else 0) v))‖ ≤ ‖v‖ * δ := by sorry

theorem selected_error (w : Fin p → ℝ) (T : ℝ → E → E)
    (h₀ : ∀ v, T 0 v = v) (hadd : ∀ s t v, T (s+t) v = T s (T t v))
    (hn : ∀ s v, ‖T s v‖ = ‖v‖) (f : E → Space n) (hw : n ≤ N)
    (V : Fin p → Circuit N) (hδ : 0 ≤ δ)
    (hV : ∀ i v, ‖defect (V i) hw (f v) (f (T (w i) v))‖ ≤ ‖v‖ * δ)
    (t : Bits p) (is : List (Fin p)) (v : E) :
    ‖defect (selected V t is) hw (f v) (f (T (angle w t is) v))‖ ≤ ‖v‖ * (is.length * δ) := by sorry

end FourierSchur.OriginalAlphabet.Retained

end
end

-- Small Uniform Chronology Logic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live n 7 (cmpBody n x y c) := by sorry

theorem select_safe (hx : x < n) (hy : y < n) (hc : c < n) :
    Live n 4 (selectBody n x y c) := by sorry

theorem cmp_result (h : Runs n 7 (cmpBody n x y c) v) :
    v (n+6) = if v x = v y then v c else v y := by sorry

theorem select_result (h : Runs n 4 (selectBody n x y c) v) :
    v (n+3) = if v c then v x else v y := by sorry

variable {α : Type} [Data α] {l a b d i : α → ℕ}
theorem fast_if_eq {z : ℕ} {β : Type} [Data β] {f g : α → β}
    (hi : Fast i) (hf : Fast f) (hg : Fast g) :
    Fast (fun q => if i q = z then f q else g q) := by sorry

theorem cmp_fast (hl : Fast l) (ha : Fast a) (hb : Fast b) (hd : Fast d) (hi : Fast i) :
    Fast (fun q => cmpBody (l q) (a q) (b q) (d q) (i q)) := by sorry

theorem select_fast (hl : Fast l) (ha : Fast a) (hb : Fast b) (hd : Fast d) (hi : Fast i) :
    Fast (fun q => selectBody (l q) (a q) (b q) (d q) (i q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Rewire TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (gateTape addr) := by sorry

theorem gate_wire (e : Layout m n r) (g : Gate n) (a : ℕ → ℕ)
    (ha : ∀ i : Fin n, a i.val = (e (.inl i)).val) (j : ℕ) (hj : j < g.active) :
    a (TMParse.wire g j) = TMParse.wire (placeGate e g) j := by sorry

omit [Data η] in
theorem gate_correct (e : Layout m n r) (addr : η → ℕ → ℕ) (x : η)
    (ha : ∀ i : Fin n, addr x i.val = (e (.inl i)).val) (s : Slot n) (p : ℕ) :
    Describes p (placeGate e s.g) (gateTape addr (x,packet s p)) := by sorry

omit [Data η] in
theorem records (e : Layout m n r) (addr : η → ℕ → ℕ) (x : η)
    (ha : ∀ i : Fin n, addr x i.val = (e (.inl i)).val) (L : List (Slot n)) (p : ℕ) :
    List.Forall₂ (Describes p) (place e (L.map Slot.g))
      (L.map fun s => gateTape addr (x,packet s p)) := by sorry

variable {params : Encoding ι Bool} {N M R : ι → ℕ} {C : ∀ x, Circuit (N x)}

theorem width_writes (h : Generation.Uniform params N C) :
    Writes (charge params C) (query params) (fun t => code (N t.1)) := by sorry

theorem uniform (h : Generation.Uniform params N C)
    (e : ∀ x, Layout (M x) (N x) (R x)) (header : ι → η)
    (hh : Writes (charge params C) (query params) (fun t => code (header t.1)))
    (size : η → ℕ) (hs : Fast size) (es : ∀ x, size (header x) = M x)
    (addr : η → ℕ → ℕ) (ha : Fast (fun z : η × ℕ => addr z.1 z.2))
    (ea : ∀ x, ∀ i : Fin (N x), addr (header x) i.val = (e x (.inl i)).val) :
    Generation.Uniform params M (fun x => place (e x) (C x)) := by sorry

end FourierSchur.OriginalAlphabet.Rewire

end
end

-- Small Uniform Chronology Compare
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    x % 2^(n+1) = x % 2^n + (if x.testBit n then 2^n else 0) := by sorry

theorem residue_step (x y n : ℕ) :
    (if x.testBit n = y.testBit n then decide (x%2^n < y%2^n)
      else y.testBit n) = decide (x%2^(n+1) < y%2^(n+1)) := by sorry

def Accepts (n w : ℕ) (a : ℕ → ℕ) := ∀ i < w, a i < n
def Encodes (v : ℕ → Bool) (w : ℕ) (a : ℕ → ℕ) (x : ℕ) :=
  ∀ i < w, v (a i) = x.testBit i

def comparatorBody (n : ℕ) (a b : ℕ → ℕ) (i : ℕ) :=
  cmpBody (n+1+7*i) (a i) (b i) (n+7*i)

def compareRows (n : ℕ) (a b : ℕ → ℕ) (i : ℕ) :=
  if i = 0 then fixedStep false else tile 7 (comparatorBody n a b) (i-1)

variable {w x y : ℕ} {a b : ℕ → ℕ} {v : ℕ → Bool}

theorem compare_safe (ha : Accepts n w a) (hb : Accepts n w b) :
    Live n (1+7*w) (compareRows n a b) := by sorry

theorem compare_prefix (h : Runs n (1+7*w) (compareRows n a b) v)
    (ha : Encodes v w a x) (hb : Encodes v w b y) (k : ℕ) (hk : k ≤ w) :
    v (n+7*k) = decide (x%2^k < y%2^k) := by sorry

theorem compare_result (h : Runs n (1+7*w) (compareRows n a b) v)
    (ha : Encodes v w a x) (hb : Encodes v w b y) (hx : x < 2^w) (hy : y < 2^w) :
    v (n+7*w) = decide (x < y) := by sorry

variable {α : Type} [Data α] {l d : α → ℕ}
def TableBits (a : α → ℕ → ℕ) : Prop :=
  ∀ {i : α → ℕ}, Fast i → Fast (fun q => a q (i q))

theorem compare_fast {a b : α → ℕ → ℕ} (hl : Fast l) (ha : TableBits a) (hb : TableBits b)
    (hi : Fast d) : Fast (fun q => compareRows (l q) (a q) (b q) (d q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Prelude TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem read_input : Writes (charge parameters bare) (query parameters) (fun t => code t.1) := by sorry

theorem fast_n : Fast n := by sorry

theorem fast_m : Fast m := by sorry

theorem fast_work : Fast work := by sorry

theorem fast_offset : Fast offset := by sorry

def rows (x : Input) := if m x = 0 then 0 else n x
def cols (x : Input) := if n x = 0 then 0 else m x-1

theorem fast_rows : Fast rows := by sorry

theorem fast_cols : Fast cols := by sorry

theorem counters (x : Input) : rows x ≤ work x ∧ cols x ≤ work x := by sorry

theorem read_unary {v : Input → ℕ} (hv : Fast v) (h : ∀ x, v x ≤ work x) :
    Writes (charge parameters bare) (query parameters) (fun t => code (Ix.mk (v t.1))) := by sorry

def header (t : Input × ℕ) : Header := (⟨rows t.1⟩,⟨cols t.1⟩,⟨t.2⟩)

theorem read_header : Writes (charge parameters bare) (query parameters) (fun t => code (header t)) := by sorry

theorem bare_tape (T : Tables) (x : Input) (q : ℕ) :
    Stream q (bare x) (seedTape T (rows x) (cols x) q) := by sorry

theorem bare_uniform : Generation.Uniform parameters work bare := by sorry

theorem first_uniform : Generation.Uniform parameters Basis.size first := by sorry

theorem uniform : Generation.Uniform parameters Basis.size prelude := by sorry

theorem inverse_uniform : Generation.Uniform parameters Basis.size (fun x => dagger (prelude x)) := by sorry

end FourierSchur.OriginalAlphabet.Hot.Prelude

end
end

-- Original Alphabet Time Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    query (binary f) (x,q) = unsigned (f x) ++ unsigned q := by sorry

theorem read_key {n : ι → ℕ} (f : ι ↪ ℕ) (c : ∀ x, Circuit (n x)) :
    Writes (charge (binary f) c) (query (binary f)) (fun t => code (f t.1)) := by sorry

abbrev Info := ℕ × ℕ × ℕ

def facts (N : ι → ℕ) (x : Digit p) : Info := (p x.1+2,x.2.val,N x.1)
def size (a : Info) := a.1+a.2.2
def addr (a : Info) (j : ℕ) := if j=a.2.2 then a.2.1 else a.1+j

theorem obtain_info {C : ∀ x : Digit p, Circuit (N x.1+1)}
    (h : Generation.Uniform (binary (unit tag p)) _ C) :
    Writes (charge (binary (unit tag p)) C) (query (binary (unit tag p)))
      (fun t => code (facts N t.1)) := by sorry

theorem fast_size : Fast size := by sorry

theorem fast_address : Fast (fun z : Info × ℕ => addr z.1 z.2) := by sorry

def layout (N : ι → ℕ) (x : Digit p) :=
  promote (front (p x.1+2) (N x.1)) (bitLayout x.2)

theorem address (N : ι → ℕ) (x : Digit p) (j : Fin (N x.1+1)) :
    addr (facts N x) j.val = (layout N x (.inl j)).val := by sorry

def piece (C : ∀ x : Digit p, Circuit (N x.1+1)) (x : Digit p) :=
  place (layout N x) (C x)

theorem piece_uniform {C : ∀ x : Digit p, Circuit (N x.1+1)}
    (h : Generation.Uniform (binary (unit tag p)) _ C) :
    Generation.Uniform (binary (unit tag p)) _ (piece C) := by sorry

theorem piece_inverse {C : ∀ x : Digit p, Circuit (N x.1+1)}
    (h : Generation.Uniform (binary (unit tag p)) _ C) :
    Generation.Uniform (binary (unit tag p)) _ (fun x => dagger (piece C x)) := by sorry

end FourierSchur.OriginalAlphabet.Retained.Printer

end
end

-- Small Uniform Chronology Select
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live n (t+u) (concatAt t f g) := by sorry

theorem concat_run (h : Runs n (t+u) (concatAt t f g) v) :
    Runs n t f v ∧ Runs (n+t) u g v := by sorry

def moveRows (n c : ℕ) (a b : ℕ → ℕ) :=
  tile 4 (fun i => selectBody (n+4*i) (a i) (b i) c)
def moved (n i : ℕ) := n+4*i+3

theorem move_safe (ha : Accepts n w a) (hb : Accepts n w b) (hc : c < n) :
    Live n (4*w) (moveRows n c a b) := by sorry

theorem move_action (h : Runs n (4*w) (moveRows n c a b) v) (i : ℕ) (hi : i < w) :
    v (moved n i) = if v c then v (a i) else v (b i) := by sorry

theorem move_result (h : Runs n (4*w) (moveRows n c a b) v)
    (ha : Encodes v w a x) (hb : Encodes v w b y) :
    Encodes v w (moved n) (if v c then x else y) := by sorry

theorem moved_before (n w : ℕ) : Accepts (n+4*w) w (moved n) := by sorry

theorem Accepts.weaken {u : ℕ} (h : Accepts n w a) (hle : n ≤ u) : Accepts u w a := by sorry

variable {α : Type} [Data α] {l d i : α → ℕ}
def TableRows (A : α → ℕ → Step) : Prop :=
  ∀ {j : α → ℕ}, Fast j → Fast (fun q => A q (j q))

theorem concat_fast {f g : α → ℕ → Step} (hl : Fast l) (hf : TableRows f)
    (hg : TableRows g) (hi : Fast i) :
    Fast (fun q => concatAt (l q) (f q) (g q) (i q)) := by sorry

theorem move_fast {a b : α → ℕ → ℕ} (hl : Fast l) (hd : Fast d)
    (ha : TableBits a) (hb : TableBits b) (hi : Fast i) :
    Fast (fun q => moveRows (l q) (d q) (a q) (b q) (i q)) := by sorry

theorem moved_fast (hl : Fast l) (hi : Fast i) : Fast (fun q => moved (l q) (i q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Design Input TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem fast_clog : Fast (Nat.clog 2) := by sorry

theorem fast_cut (c : ℕ) (hL : Fast L) : Fast (fun a => cut (L a) c) := by sorry

theorem fast_bits (c : ℕ) (hL : Fast L) (hd : Fast d) :
    Fast (fun a => bits (L a) c (d a)) := by sorry

theorem fast_choices (hb : Fast b) : Fast (fun a => library.choices (b a)) := by sorry

theorem fast_steps (hb : Fast b) (ht : Fast T) (hq : Fast q) :
    Fast (fun a => library.steps (b a) (T a) (q a)) := by sorry

theorem fast_length (a : ℝ) (hL : Fast L) (hd : Fast d) :
    Fast (fun z => library.length (L z) (d z) a) := by sorry

theorem pair_nat {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => Nat.pair (f x) (g x)) := by sorry

theorem bool_nat : Fast (fun x : Bool => x.toNat) := by sorry

theorem fast_toNum : Fast Basis.toNum := by sorry

def sizes (a : ℝ) (x : Input) : Input :=
  (x.1,x.2.1,bits x.2.2.1 countPower x.2.2.2.1,library.length x.2.2.1 x.2.2.2.1 a,x.2.2.2.2)

theorem fast_sizes (a : ℝ) : Fast (sizes a) := by sorry

def remap (f : Input → Input) (s : Tape) :=
  unsigned (Basis.toNum (f (Basis.ofNum (TMParse.number s)))) ++ TMParse.rest s

theorem remap_poly {f : Input → Input} (h : Fast f) : Poly (remap f) := by sorry

theorem pull {f : Input → Input} (h : Fast f) {N : Input → ℕ} {C : ∀ x, Circuit (N x)}
    (hu : Generation.Uniform parameters N C) :
    Generation.Uniform parameters (fun x => N (f x)) (fun x => C (f x)) := by sorry

end FourierSchur.OriginalAlphabet.Hot.Actual

end
end

-- Original Alphabet Grid Phase TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem base_bound (n : ℕ) : 0 ≤ π / 2^n ∧ π / 2^n ≤ π := by sorry

theorem slope_bound (n : ℕ) (b : Bits 1) : |slope n b| ≤ 4 := by sorry

theorem last_eq (n : ℕ) (b : Bits 1) :
    last n b = π * (b 0).toNat - π / 2^(n+2) := by sorry

theorem last_bound (n : ℕ) (b : Bits 1) : |last n b| ≤ 4 := by sorry

theorem base_print (hn : Small n) : Printable (fun a => π / 2^(n a)) := by sorry

theorem slope_print (hn : Small n) (b : Bits 1) : Printable (fun a => slope (n a) b) := by sorry

theorem last_print (hn : Small n) (b : Bits 1) : Printable (fun a => last (n a) b) := by sorry

theorem diagonal (θ : α → Bits 1 → ℝ) (hq : Small q)
    (hp : ∀ b, Printable (fun a => θ a b)) (hb : ∀ a b, |θ a b| ≤ 4) :
    ∃ A : α → Numerators 1, Fast A ∧ ∀ a, Accurate (diag (θ a)) (A a) (q a) := by sorry

structure Tables where
  row : Ix × Ix → Numerators 1
  endGate : Ix × Ix → Numerators 1
  row_fast : Fast row
  end_fast : Fast endGate
  row_ok : ∀ x, Accurate (diag (slope x.1.val)) (row x) x.2.val
  end_ok : ∀ x, Accurate (diag (last x.1.val)) (endGate x) x.2.val

theorem tables : Nonempty Tables := by sorry

end FourierSchur.OriginalAlphabet.GridPrinter

end
end

-- Original Alphabet Time Requests
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Writes (charge (binary f) c) (query (binary f)) (fun t => unsigned t.2) := by sorry

theorem read_aux (tag : ι ↪ ℕ) (p : ι → ℕ) (V : ∀ x, Circuit (N x)) :
    Writes (charge (binary (full tag p)) V) (query (binary (full tag p))) (aux tag p) := by sorry

theorem read_digits (tag : ι ↪ ℕ) (p : ι → ℕ) (V : ∀ x, Circuit (N x))
    (hlen : ∀ x, p x+2 ≤ (V x).length) :
    Writes (charge (binary (full tag p)) V) (query (binary (full tag p)))
      (fun t => unary (p t.1+2)) := by sorry

abbrev StepCost (tag : ι ↪ ℕ) (p : ι → ℕ) (V : ∀ x, Circuit (N x)) :=
  fun t : Step p => charge (binary (full tag p)) V t.val.1

theorem make_request (tag : ι ↪ ℕ) (p : ι → ℕ) (V : ∀ x, Circuit (N x))
    (hlen : ∀ x, p x+2 ≤ (V x).length) :
    Writes (StepCost tag p V) (stepInput tag p) (fun t => query (binary (unit tag p)) (sub p t)) := by sorry

theorem call (tag : ι ↪ ℕ) (p : ι → ℕ) (V : ∀ x, Circuit (N x))
    (hlen : ∀ x, p x+2 ≤ (V x).length)
    (D : ∀ x : Digit p, Circuit (N x.1)) (hD : ∀ x : Digit p, (D x).length ≤ (V x.1).length)
    {y : Digit p × ℕ → Tape}
    (hy : Writes (charge (binary (unit tag p)) D) (query (binary (unit tag p))) y) :
    Writes (StepCost tag p V) (stepInput tag p) (fun t => y (sub p t)) := by sorry

end FourierSchur.OriginalAlphabet.Retained.Printer

end
end

-- Small Uniform Chronology Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live n (countPair w) (pairRows n w low a b) := by sorry

theorem pair_before (n w : ℕ) : Accepts (n+countPair w) w (pairResult n w) := by sorry

theorem pair_action {low : Bool} (h : Runs n (countPair w) (pairRows n w low a b) v)
    (ha : Encodes v w a x) (hb : Encodes v w b y) (hx : x < 2^w) (hy : y < 2^w) :
    Encodes v w (pairResult n w) (if low then min x y else max x y) := by sorry

variable {α : Type} [Data α] {l d u : α → ℕ} {a' b' : α → ℕ → ℕ} {q : α → Bool}

theorem table_if (hq : Fast q) (ha : TableBits a') (hb : TableBits b') :
    TableBits (fun z => if q z then a' z else b' z) := by sorry

theorem countPair_fast (hd : Fast d) : Fast (fun z => countPair (d z)) := by sorry

theorem pairResult_fast (hl : Fast l) (hd : Fast d) :
    TableBits (fun z => pairResult (l z) (d z)) := by sorry

theorem pairRows_fast (hl : Fast l) (hd : Fast d) (hq : Fast q) (ha : TableBits a') (hb : TableBits b') :
    TableRows (fun z => pairRows (l z) (d z) (q z) (a' z) (b' z)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Shift TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Describes p (localGate (oneWire i) (.inl rfl) U) (recordOne i.val A) := by sorry

theorem ramp_stream (T : Tables) (w : Fin k ↪ Fin m) (f : ℕ → Tape)
    (hf : ∀ i : Fin k, f i.val = recordOne (w i).val (T.row (⟨k-i.val⟩,⟨p⟩))) :
    Stream p (ramp w (-π / 2^k)) ((List.range k).flatMap f) := by sorry

def shift : (k : ℕ) → Circuit k
  | 0 => []
  | k+1 => gridShift k

def slopeTape (T : Tables) (k p i : ℕ) : Tape :=
  recordOne i (T.row (⟨k-i⟩,⟨p⟩))

def tape (T : Tables) (k p : ℕ) : Tape :=
  (List.range k).flatMap (slopeTape T k p) ++
    if k=0 then [] else recordOne (k-1) (T.endGate (⟨k⟩,⟨p⟩))

theorem stream (T : Tables) (k p : ℕ) : Stream p (shift k) (tape T k p) := by sorry

theorem tape_fast (T : Tables) (hn : Small n) (hq : Small q) :
    Fast (fun x => tape T (n x) (q x)) := by sorry

end FourierSchur.OriginalAlphabet.GridPrinter

end
end

-- Original Alphabet Time Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (D x).length ≤ (assemble D x.1).length := by sorry

theorem total_bound (D : ∀ x : Digit p, Circuit (N x.1))
    (hd : ∀ x, 0 < (D x).length) (x : ι) :
    p x+2 ≤ (assemble D x).length := by sorry

def body (y : Digit p × ℕ → Tape) (t : ι × ℕ) (i : ℕ) : Tape :=
  if h : i < p t.1+2 then TMParse.rest (y (⟨t.1,i,h⟩,t.2)) else []

theorem body_writes {D : ∀ x : Digit p, Circuit (N x.1)}
    (hlen : ∀ x, p x+2 ≤ (assemble D x).length)
    {y : Digit p × ℕ → Tape}
    (hy : Writes (charge (binary (unit tag p)) D) (query (binary (unit tag p))) y) :
    Writes (charge (binary (full tag p)) (assemble D)) (query (binary (full tag p)))
      (fun t => (List.range (p t.1+2)).flatMap (body y t)) := by sorry

theorem header_writes {D : ∀ x : Digit p, Circuit (N x.1)}
    (hlen : ∀ x, p x+2 ≤ (assemble D x).length)
    (h : Generation.Uniform (binary (unit tag p)) _ D) :
    Writes (charge (binary (full tag p)) (assemble D)) (query (binary (full tag p)))
      (fun t => unsigned (N t.1)) := by sorry

theorem assemble_uniform {D : ∀ x : Digit p, Circuit (N x.1)}
    (h : Generation.Uniform (binary (unit tag p)) _ D)
    (hlen : ∀ x, p x+2 ≤ (assemble D x).length) :
    Generation.Uniform (binary (full tag p)) N (assemble D) := by sorry

def table (C : ∀ x : Digit p, Circuit (N x.1+1)) (x : ι) : Circuit (p x+2+N x) :=
  assemble (N:=fun x => p x+2+N x) (piece C) x

theorem uniform {C : ∀ x : Digit p, Circuit (N x.1+1)}
    (h : Generation.Uniform (binary (unit tag p)) _ C) (hc : ∀ x, 0 < (C x).length) :
    Generation.Uniform (binary (full tag p)) _ (table C) := by sorry

theorem inverse_uniform {C : ∀ x : Digit p, Circuit (N x.1+1)}
    (h : Generation.Uniform (binary (unit tag p)) _ C) (hc : ∀ x, 0 < (C x).length) :
    Generation.Uniform (binary (full tag p)) _ (fun x => dagger (table C x)) := by sorry

end FourierSchur.OriginalAlphabet.Retained.Printer

end
end

-- Small Uniform Chronology Layer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    i%(2*b)+d < 2*b := by sorry

theorem peer_inside (h : 2*b ∣ L) (hi : i < L) : peer b d i < L := by sorry

theorem peer_layer (x : ℕ → ℕ) (b d i : ℕ) :
    compareLayer b d x i =
      if lookRight b d i then min (x i) (x (peer b d i)) else max (x i) (x (peer b d i)) := by sorry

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
    Live n (layerSize L w) (layerRows n w b d a) := by sorry

theorem layer_before (n w L : ℕ) : Available (n+layerSize L w) L w (layerResult n w) := by sorry

theorem layer_action (ha : Contains v L w a x) (hb : 2*b ∣ L)
    (h : Runs n (layerSize L w) (layerRows n w b d a) v) :
    Contains v L w (layerResult n w) (compareLayer b d x) := by sorry

variable {α : Type} [Data α] {l e f g : α → ℕ} {A : α → DataBank}

def BinaryBank (A : α → DataBank) :=
  ∀ {i : α → ℕ}, Fast i → TableBits (fun q => A q (i q))

theorem layerRows_fast (hl : Fast l) (he : Fast e) (hf : Fast f) (hg : Fast g) (hA : BinaryBank A) :
    TableRows (fun q => layerRows (l q) (e q) (f q) (g q) (A q)) := by sorry

theorem layerResult_fast (hl : Fast l) (he : Fast e) :
    BinaryBank (fun q => layerResult (l q) (e q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Centered TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Definition 2.1 for the physical grid transform of one oscillator axis -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet.GridPrinter
open Computability Model Model.Generation BinaryQFT EffectiveLibraryBits EffectiveLibraryTime
open A2TM SmallEraseTM
open TMPlaceCore (cat fast_unsigned)
open Polynomial (X eval_X)

theorem width_bound (k : ℕ) : k ≤ (shift k).length := by sorry

theorem read : Writes (charge parameters shift) (query parameters)
    (fun t => code (Ix.mk t.1,Ix.mk t.2)) := by sorry

theorem shift_uniform : Generation.Uniform parameters id shift := by sorry

theorem centered_eq :
    PulseGrid.centered = fun k => shift k ++ dagger (transform k) ++ shift k := by sorry

theorem centered_uniform : Generation.Uniform parameters id PulseGrid.centered := by sorry

theorem centered_inverse_uniform :
    Generation.Uniform parameters id (fun k => dagger (PulseGrid.centered k)) := by sorry

theorem physical (k : ℕ) (hk : 0 < k) :
    (PulseGrid.centered k).length ≤ k^2+3*k+2 ∧ ∀ x y : Bits k,
      entry k (run (PulseGrid.centered k)) y x =
        Grid.gridDFT (label k y) (label k x) := by sorry

end FourierSchur.OriginalAlphabet.GridPrinter

end
end

-- Small Uniform Chronology Stack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    offsetStage n L w (i+1) = offsetStage n L w i+layerSize L w := by sorry

theorem stackResult_succ (n L w i : ℕ) (a : DataBank) :
    stackResult n L w a (i+1) = layerResult (offsetStage n L w i) w := by sorry

theorem stack_before (ha : Available n L w a) (i : ℕ) :
    Available (offsetStage n L w i) L w (stackResult n L w a i) := by sorry

variable {d : StageIndex}
def Aligned (L t : ℕ) (d : StageIndex) := ∀ i < t, 2*(d i).1 ∣ L

theorem stack_safe (ha : Available n L w a) (hd : Aligned L t d) :
    Live n (layerSize L w*t) (stackRows n L w a d) := by sorry

theorem stack_prefix (ha : Contains v L w a x) (hd : Aligned L t d)
    (h : Runs n (layerSize L w*t) (stackRows n L w a d) v) (hi : i ≤ t) :
    Contains v L w (stackResult n L w a i) (applyStages d x i) := by sorry

variable {α : Type} [Data α] {l z e u : α → ℕ} {A : α → DataBank} {D : α → StageIndex}
theorem layerSize_fast (hz : Fast z) (he : Fast e) :
    Fast (fun q => layerSize (z q) (e q)) := by sorry

theorem offsetStage_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hu : Fast u) :
    Fast (fun q => offsetStage (l q) (z q) (e q) (u q)) := by sorry

theorem stackResult_fast (hl : Fast l) (hz : Fast z) (he : Fast e) (hA : BinaryBank A)
    (hu : Fast u) : BinaryBank (fun q => stackResult (l q) (z q) (e q) (A q) (u q)) := by sorry

def BinaryStages (D : α → StageIndex) :=
  ∀ {i : α → ℕ}, Fast i → Fast (fun q => D q (i q))

theorem stackRows_fast (hl : Fast l) (hz : Fast z) (he : Fast e)
    (hA : BinaryBank A) (hd : BinaryStages D) :
    TableRows (fun q => stackRows (l q) (z q) (e q) (A q) (D q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Original Alphabet Grid Bank TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem bank_length (s k : ℕ) : (bank s k).length = s*(centered k).length := by sorry

theorem forward_length (s k n : ℕ) : (forward s k n).length ≤ s*(k^2+3*k+2) := by sorry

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
    Fast (fun z => f z + g z) := by sorry

theorem fmul {α : Type} [Data α] {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun z => f z * g z) := by sorry

theorem bits_fast : Fast bits := by sorry

theorem count_fast : Fast count := by sorry

theorem data_fast : Fast data := by sorry

theorem grid_fast : Fast grid := by sorry

theorem width_fast : Fast width := by sorry

def slotQuery (s : Tape) :=
  unsigned (bits (TMParse.number s).unpair.1.unpair.1) ++ TMParse.rest s

theorem base_uniform : Generation.Uniform params _ base := by sorry

def addr (v : ℕ × ℕ) (j : ℕ) := j+bits v.1*v.2

theorem row_uniform : Generation.Uniform params _ row := by sorry

theorem bank_uniform : Generation.Uniform parameters grid (fun x => bank (count x+2) (bits x)) := by sorry

def program (x : ℕ) : Circuit (width x) := forward (count x+2) (bits x) (data x)

theorem uniform : Generation.Uniform parameters width program := by sorry

theorem inverse_uniform : Generation.Uniform parameters width (fun x => dagger (program x)) := by sorry

end FourierSchur.OriginalAlphabet.GridPrinter

end
end

-- Small Uniform Chronology Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    gridIndex m (bits m*j+i) = (width j,if i ≤ j then width (j-i) else 0) := by sorry

theorem grid_aligned (m : ℕ) : Aligned (width (bits m)) (bits m*bits m) (gridIndex m) := by sorry

theorem idle_layer (b : ℕ) (x : ℕ → ℕ) : compareLayer b 0 x = x := by sorry

def mergePart (j i : ℕ) (x : ℕ → ℕ) :=
  ((List.range (j+1)).reverse.take i).foldl
    (fun a r => compareLayer (width j) (width r) a) x

theorem mergePart_step (j i : ℕ) (x : ℕ → ℕ) :
    mergePart j (i+1) x =
      compareLayer (width j) (if i ≤ j then width (j-i) else 0) (mergePart j i x) := by sorry

theorem mergePart_done (hj : j < i) (x : ℕ → ℕ) : mergePart j i x = singleMerge j 1 x := by sorry

theorem grid_part (hj : j < bits m) (hi : i ≤ bits m) (x : ℕ → ℕ) :
    applyStages (gridIndex m) x (bits m*j+i) =
      mergePart j i (applyStages (gridIndex m) x (bits m*j)) := by sorry

theorem grid_initial (hj : j ≤ bits m) (x : ℕ → ℕ) :
    applyStages (gridIndex m) x (bits m*j) = sortedGrid j x := by sorry

theorem grid_evaluation (m : ℕ) (x : ℕ → ℕ) :
    applyStages (gridIndex m) x (bits m*bits m) = gridSort (bits m) x := by sorry

variable {α : Type} [Data α] {z k l : α → ℕ}
theorem gridInstruction_fast (hz : Fast z) (hk : Fast k) (hl : Fast l) :
    Fast (fun q => gridInstruction (z q) (k q) (l q)) := by sorry

theorem gridIndex_fast (hz : Fast z) : BinaryStages (fun q => gridIndex (z q)) := by sorry

end FourierSchur.SmallUniform

end
end
