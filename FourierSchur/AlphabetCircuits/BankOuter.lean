import FourierSchur.SparsePulses.SampleFull
import FourierSchur.AlphabetCircuits.ScheduleTM
import FourierSchur.SparsePulses.PlaceProgram
import FourierSchur.PulseCircuits.Run
import FourierSchur.PulseGeneration.EdgePhysical
import FourierSchur.AlphabetCircuits.ScheduleCutoff
import FourierSchur.SparsePulses.BridgeTrajectory

-- Original Alphabet Bank Outer
section

/-! # One generated time tape for the whole original-alphabet contraction

This tape contains an inner G.1 word for each outer linear-generator
call. Repetitions of the same inner word can read the same stored cells.
The outer and inner indices are both computed inside the printer. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank.Contraction
open Model EffectiveLibraryBits A2TM
open SmallEraseTM (Printable parameters)
open Clock (Aux)
open GridPrinter (fmul fadd)
open PaddedPhysical (countPower invert)

def outerCount (R a : ℝ) (x : ℕ) := Outer.length (level x) (R+1) (a+1)
def cells (R a : ℝ) (x : ℕ) := outerCount R a x * count x
def width (R B a : ℝ) (x : ℕ) := cells R a x * (ticks B a x+2)

theorem outer_pos (R a : ℝ) (x : ℕ) : 0 < outerCount R a x := by
  have hl : 0 < level x := Nat.succ_pos _
  have hi : 0 < Outer.iterations (level x) := by unfold Outer.iterations; positivity
  have hs : 0 < Outer.size (Outer.iterations (level x)) := Nat.mul_pos hi (by decide)
  exact Nat.mul_pos (pow_pos hl _) (Nat.mul_pos (by omega : 0 < 2*level x-1)
    (Nat.add_pos_left hs _))

theorem cells_pos (R a : ℝ) (x : ℕ) : 0 < cells R a x :=
  Nat.mul_pos (outer_pos R a x) (count_pos x)
theorem cells_fast (R a : ℝ) : Fast (cells R a) :=
  fmul ((Outer.fast_length (R+1) (a+1)).comp level_fast) count_fast

def main (q : Aux) := q.2.unpair.1
def ordinal (q : Aux) := q.2.unpair.2
def inner (q : Aux) := ordinal q % count (main q)
def outer (q : Aux) := ordinal q / count (main q)
def inputAux (q : Aux) : Aux := (q.1,Digit.tag (pulse (main q) 0) (main q).unpair.2)

theorem main_fast : Fast main := TMPair.unpair.fst.comp (fast_id (α:=Aux)).snd
theorem ordinal_fast : Fast ordinal := TMPair.unpair.snd.comp (fast_id (α:=Aux)).snd
theorem inner_fast : Fast inner := fmod ordinal_fast (count_fast.comp main_fast)
theorem outer_fast : Fast outer := fdiv ordinal_fast (count_fast.comp main_fast)
theorem input_fast : Fast inputAux := by
  have he := TMPair.unpair.comp main_fast
  exact (fast_id (α:=Aux)).fst.pair (Hot.Actual.pair_nat
    (Hot.Actual.pair_nat he.fst (fast_const 0)) he.snd)

def target (A C R B a : ℝ) (q : Aux) :=
  let y := Outer.time (Digit.level q) (R+1) (a+1) (Digit.input A C (inputAux q)) (outer q)
  duration (Digit.level q) (invert true y) (PaddedTime.scale y (Digit.pulses B a q)) (inner q)

theorem printable (A C R B a : ℝ) : Printable (target A C R B a) := by
  intro p hp
  exact Outer.printable Digit.level_small (fun _ => Nat.succ_pos _) inner_fast outer_fast
    ((Digit.input_exact A C).comp input_fast) (Digit.pulses_fast B a) (R+1) (a+1) hp

def outerTime (A C R a : ℝ) (x u : ℕ) :=
  Outer.time (level x) (R+1) (a+1) (padded A C x) u

def time (A C R B a : ℝ) (x i : ℕ) :=
  Digit.time B a true (pulse x (i%count x)) (outerTime A C R a x (i/count x))

theorem exact_input (A C : ℝ) (x i : ℕ) :
    Digit.input A C (inputAux (⟨offset x⟩,Nat.pair x i)) = padded A C x := by
  simp only [inputAux,main,Nat.unpair_pair,padded,Digit.input,Digit.bits,Digit.level,
    Digit.base,Digit.padded,level,weight,Digit.tag]

theorem target_at (A C R B a : ℝ) (x i : ℕ) :
    target A C R B a (⟨offset x⟩,Nat.pair x i) = time A C R B a x i := by
  have ht : Binary.index (pulse x (i%count x)) < total (Binary.L (pulse x (i%count x))) := by
    rw [(time_slot _ _).1,(time_slot _ _).2]
    exact Nat.mod_lt _ (count_pos x)
  rw [time,Digit.time,trace_duration _ _ _ ht,target,exact_input]
  simp only [Digit.level,Digit.pulses,outer,inner,main,ordinal,outerTime,level,
    Binary.times,Binary.index,Binary.L,Binary.raw,pulse,Nat.unpair_pair,offset]

theorem generated (A C R B a : ℝ) :
    ∃ Q : ∀ x, Circuit (width R B a x),
    Generation.Uniform parameters (width R B a) Q ∧
    Generation.Uniform parameters (width R B a) (fun x => dagger (Q x)) ∧
    ∀ x, Prepared (cells R a x) (ticks B a x)
      (fun i => time A C R B a x i.val) (Q x) := by
  have hh : 0 < slope B a := by unfold slope; exact Nat.succ_pos _
  obtain ⟨Q,hQ,hQ',he⟩ := direct (cells_pos R a) (cells_fast R a) offset_fast
    (slope B a) hh (printable A C R B a)
  refine ⟨Q,hQ,hQ',fun x => ?_⟩
  have h := he x
  have eq := funext (fun i : Fin (cells R a x) => target_at A C R B a x i.val)
  rw [eq] at h
  exact h

end FourierSchur.OriginalAlphabet.PulseAddress.Bank.Contraction

end
end

-- Pulse Slot Physical Load
section

/-! Attach the printed header before the common stable sort, and use its adjoint on return. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model BitCircuit NandCompiler PulseCompact PulseRoute RoutingRecord RoutingCircuit
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail
open scoped Classical
variable {k l p w b κ τ : ℕ} {Y : Type} [Encoding Y]

def reorder (F : Words k l p w → Y) : Prop :=
  Reach (fun i => ket (code (F i))) (fun i => ket (code i)) (width Y)

theorem ordered (k l p w : ℕ) : reorder (fun i : Words k l p w => i) :=
  (Reach.refl (fun i : Words k l p w => ket (code i))).mono (Nat.zero_le _)

theorem reversed (k l p w : ℕ) : reorder (fun i : Words k l p w => i.swap) := by
  have h := rotate_bits (fun i : Words k l p w => code i.2) (fun i => code i.1)
  unfold reorder
  rw [show (fun i : Words k l p w => ket (code i)) = (fun i => ket (code (i.1,i.2))) from rfl]
  simp only [Prod.swap,GridFlagAux.code_pair]
  exact h

theorem fee (a c m τ : ℕ) :
    c+(a+m+width (Header τ)+(2*(τ+2)+4)) ≤
      192*(2+0)+3*(a+c+(width (Header τ)+a+m)) := by
  change c+(a+m+(1+(1+(1+(1+(τ+2)))))+(2*(τ+2)+4)) ≤
      192*(2+0)+3*(a+c+((1+(1+(1+(1+(τ+2)))))+a+m))
  omega

theorem load_ket (F : Words k l p w → Y) (h : reorder F)
    (b : ℕ) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (Q : Circuit (τ+2)) (hQ : Q.length ≤ 2*(τ+2))
    (hr : run Q (ket (zeros (τ+2))) = ket (code v)) :
    Reach (fun i : Cells p w κ × Words k l p w => ket (code (tapeOf i.1,F i.2)))
      (fun i => ket (code (arrange b (controls dual y v i.1,i.2))))
      (loadCost Y k l p w b κ τ) := by
  let x := fun i : Cells p w κ × Words k l p w => code (tapeOf i.1)
  let g := fun i : Cells p w κ × Words k l p w => (controls dual y v i.1,i.2)
  have h₁ := prepend_region ((show Reach _ _ _ from h).reindex
    (Prod.snd : Cells p w κ × Words k l p w → _)) x
  have h₂ := feed hr hQ x (fun i => code i.2) dual y
  have h₃ := (h₁.trans h₂).mono (fee (width (Tape p w κ)) (width Y) (width (Words k l p w)) τ)
  have h₄ : Reach (fun i : Cells p w κ × Words k l p w => ket (code (tapeOf i.1,F i.2)))
      (fun i => ket (code (g i))) (192*(2+0)+3*(width (Tape p w κ × Y)+width (Before k l p w κ τ))) := by
    simp only [g,controls,GridFlagAux.code_pair]
    exact h₃
  exact h₄.trans ((arrange_circuit k l p w b κ τ).reindex g)

theorem load (F : Words k l p w → Y) (h : reorder F)
    (b : ℕ) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (Q : Circuit (τ+2)) (hQ : Q.length ≤ 2*(τ+2))
    (hr : run Q (ket (zeros (τ+2))) = ket (code v)) :
    Reach (bare (κ:=κ) F) (batch b dual y v) (loadCost Y k l p w b κ τ) := by
  obtain ⟨N,a,c,ha,hc,U,hU,H⟩ := load_ket (κ:=κ) F h b dual y v Q hQ hr
  refine ⟨N,a,c,ha,hc,U,hU,?_⟩
  intro x
  unfold bare batch PulseRoutePlace.physical
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun i _ => ?_))
  exact congrArg (fun v => x z i • v) (H (z,i))

end FourierSchur.PulseSlot.Playback

end
end

-- Pulse Slot Physical Sparse
section

/-! Sparse header preparation uses the very same literal time gates as
the dense sort. The orientation flag sits between the table and the data. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model BitCircuit NandCompiler
open OriginalAlphabet.PulseAddress
open PulseSparseBridge (Basis preset setupPrice)
open HaarDynamics (PulseChoice)
open PulseCompact (beside beside_length)
variable {τ n : ℕ} {I : Type}

theorem flag (side : Bool) (x : I → Bits n) :
    Reach (fun i => ket (x i)) (fun i => ket (join (code side) (x i))) (n+1+1) := by
  obtain ⟨C,hC,H⟩ := Reach.swap n 1
  have hrot : Reach (fun i => ket (x i)) (fun i => ket (join (code false) (x i))) (n+1) := by
    refine ⟨n+1,Nat.le_add_right _ _,by change 1+n ≤ _; omega,by omega,by omega,C,hC,?_⟩
    intro i
    rw [ReachPad_add,clean_ket]
    exact H _ _
  apply hrot.trans
  refine ⟨1+n,le_rfl,le_rfl,Nat.le_add_right _ _,Nat.le_add_right _ _,
    Control.place (Control.flat 1 n) (Field.write 0 side),?_,?_⟩
  · rw [Control.place_length]
    exact Field.write_cost _ _
  intro i
  rw [ReachPad_self,ReachPad_self]
  apply first_run
  have h := Field.write_run 0 side (code false) (code true) (Field.flip_bool false)
  cases side <;> exact h

theorem setup (p m k l κ : ℕ) (dual : Bool) (q : PulseChoice) (v : BitVec (τ+2)) (side : Bool) :
    Reach (fun i : Basis p m k l κ => ket (code i))
      (fun i => ket (code (preset (header dual q v) side i))) (setupPrice p m k l κ τ) := by
  let A := PulseSparse.Table p (4*κ) m
  let Y := HaarTail.PairWords k l (2^p) 1
  let x := fun i : Basis p m k l κ => code i.1
  let y := fun i : Basis p m k l κ => code i.2
  have h₁ := prepend_region (flag side y) x
  have h₂ := write_prefix (Clock.prepare (code v)).1 (fun i => join (x i) (join (code side) (y i))) dual q
  have hu : width A + width Y = width (Basis p m k l κ) := rfl
  have h₃ := h₁.trans h₂
  have hcost : width Y+1+1+(width A+(1+width Y)+width (Header τ)+
      ((Clock.circuit (code v)).length+4)) ≤ setupPrice p m k l κ τ := by
    rw [setupPrice,PulseSparseBridge.raw_width,← hu]
    have hh : width (Header τ) = τ+6 := by
      change 1+(1+(1+(1+(τ+2)))) = _
      omega
    have hc : (Clock.circuit (code v)).length ≤ 2*(τ+2) := (Clock.length _).2
    omega
  rw [show (fun i : Basis p m k l κ => ket (code i)) =
    (fun i => ket (code (i.1,i.2))) from rfl]
  simp only [preset,GridFlagAux.code_pair]
  exact h₃.mono hcost

end FourierSchur.PulseSlot.Playback

end
end

-- Original Alphabet Bank Physical
section

/-! # Error and total number of physical clock cells

Each clock is bounded before rounding, including the nested linear and
quartic contraction path. The binary request does not contain any
chronological index or any pulse coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 910000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank
open Model SmallEraseTM PaddedPhysical
open HaarFinalParam (duration_range)
open PulseCompact (clock)
open PulseSlot.Signed (weights)
variable {x u : ℕ}

def dimension (x : ℕ) := (Binary.raw (pulse x 0)).2.2.2.1
def domain (x : ℕ) := Binary.g (pulse x 0)*Binary.r (pulse x 0)

theorem domain_eq (x : ℕ) :
    domain x = 2^HaarFinalParam.bits (level x) countPower (dimension x) := by
  unfold domain
  rw [Binary.g,Binary.r,Moments.group_partition,Binary.b,(time_slot x 0).1]
  rfl

theorem adjusted (A C : ℝ) (x : ℕ) :
    |padded A C x| ≤ ((domain x:ℕ):ℝ)/dimension x := PaddedTime.rescale (weight_le A C x) _ _

theorem count_bound (hl : 240 ≤ level x) : count x ≤ level x ^ countPower := by
  rw [count,← PulseAddress.count (level x) false 0]
  exact (schedule_budget hl false 0).1

theorem as_trace (B a : ℝ) (dual : Bool) (x i : ℕ) (y : ℝ) :
    Digit.time B a dual (pulse x i) y = PulseGrid.traceTimes (level x) dual y
      (PaddedTime.scale y (repetitions (level x) (accuracy B a+1) a)) i := by
  rw [Digit.time,Binary.times,(time_slot x i).1,(time_slot x i).2]

theorem bounded (B a : ℝ) (dual : Bool) {y : ℝ} (hl : 240 ≤ level x)
    (hd : 1 ≤ dimension x) (hy : |y| ≤ ((domain x:ℕ):ℝ)/dimension x) (i : ℕ) :
    |Digit.time B a dual (pulse x i) y| ≤ 1 := by
  have he := (PaddedTime.fixed_subdivision hl hd (domain_eq x)
    (smallPower ((accuracy B a+1)+1) (a+1))).2 y hy
  rw [as_trace]
  exact (PulseGrid.traceTimes_bound (A:=(accuracy B a+1)+1) (a:=a+1)
    hl he.1 dual _ i).trans (duration_range hl countPower).2

namespace Contraction

def power (R a : ℝ) := exponent (R+1) (a+1) + QueryPulse.expn 1 + countPower

theorem outer_bound (A C R a : ℝ) (hl : 240 ≤ level x) (hd : 1 ≤ dimension x)
    (hu : u < outerCount R a x) :
    |outerTime A C R a x u| ≤ ((domain x:ℕ):ℝ)/dimension x := by
  have hm := Outer.sequence_at (R+1) (a+1) (padded A C x) hu
  have hv := (sequence_cost hl hd (domain_eq x) (adjusted A C x) (R+1) (a+1)).2 _
    (List.mem_of_getElem? hm)
  have hs : dimension x ≤ domain x := by
    rw [domain_eq,HaarFinalParam.bits]
    exact (le_max_left _ _).trans (Nat.le_pow_clog (by decide) _)
  exact hv.trans ((one_le_div (by exact_mod_cast hd : (0:ℝ)<dimension x)).mpr
    (by exact_mod_cast hs))

theorem time_bound (A C R B a : ℝ) (hl : 240 ≤ level x) (hd : 1 ≤ dimension x)
    (i : Fin (cells R a x)) : |time A C R B a x i.val| ≤ 1 := by
  have hu : i.val / count x < outerCount R a x :=
    (Nat.div_lt_iff_lt_mul (count_pos x)).mpr i.isLt
  exact bounded B a true hl hd (outer_bound A C R a hl hd hu) _

theorem cells_bound (R a : ℝ) (hl : 240 ≤ level x) (hd : 1 ≤ dimension x) :
    cells R a x ≤ level x ^ power R a := by
  have h := (sequence_cost hl hd (domain_eq x) (adjusted 0 0 x) (R+1) (a+1)).1
  rw [Outer.length_eq] at h
  rw [power,pow_add]
  exact Nat.mul_le_mul h (count_bound hl)

end Contraction

def Ready (n m : ℕ) (t : Fin n → ℝ) (Q : Circuit (n*(m+2))) : Prop :=
  n*(m+2) ≤ Q.length ∧ Q.length ≤ n*(2*(m+2)) ∧
  ∃ s : Fin n → ℝ, (∀ i, |s i| ≤ 1 ∧ clock m (s i) = s i ∧
      |s i-t i| ≤ ((2:ℝ)^m)⁻¹) ∧
    run Q (blank n m) = loaded n m s ∧ run (dagger Q) (loaded n m s) = blank n m

theorem Ready.of_prepared {n m : ℕ} {t : Fin n → ℝ} {Q : Circuit (n*(m+2))}
    (hp : Prepared n m t Q) (ht : ∀ i, |t i| ≤ 1) : Ready n m t Q := by
  obtain ⟨h₁,h₂,s,hs,he⟩ := hp
  exact ⟨h₁,h₂,s,fun i => ⟨(hs i).1,(hs i).2.1,(hs i).2.2 (ht i)⟩,he⟩

end FourierSchur.OriginalAlphabet.PulseAddress.Bank

end
end

-- Pulse Slot Play Before
section

/-! The precise uniform clock gate list is run before either physical sort. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Playback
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

theorem beforeLeft (k l p w b κ τ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j)
    (dual : Bool) (y : PulseChoice) (u : ℝ) :
    Reach (inBasisCells κ k l (chosen (2^w) hg dual y))
      (stageLeft (k:=k) (l:=l) (w:=w) b κ τ hg dual y u)
      (loadCost (Words k l p w) k l p w b κ τ) := by

  have e := load (k:=k) (l:=l) (κ:=κ) (w:=w) (p:=p) (Y:=Words k l p w)
    id (ordered k l p w) b dual y (clockWord τ u)
    (Clock.circuit _) (Clock.length _).2 (Clock.prepare _).1
  have eq : inBasisCells κ k l (chosen (2^w) hg dual y) =
      fun v => bare (k:=k) (l:=l) (w:=w) (p:=p) id
        (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y v) :=
    funext (fromLeft (k:=k) (l:=l) (w:=w) κ hg dual y)
  rw [eq]
  exact e.reindex (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y)

theorem beforeRight (k l p w b κ τ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j)
    (dual : Bool) (y : PulseChoice) (u : ℝ) :
    Reach (inBasisCells κ k l (chosen (2^w) hg dual y))
      (stageRight (k:=k) (l:=l) (w:=w) b κ τ hg dual y u)
      (loadCost (Words k l p w) l k p w b κ τ) := by
  have e := load (k:=l) (l:=k) (κ:=κ) (w:=w) (p:=p) (Y:=Words k l p w)
    Prod.swap (reversed l k p w) b dual y (clockWord τ u)
    (Clock.circuit _) (Clock.length _).2 (Clock.prepare _).1
  have eq : inBasisCells κ k l (chosen (2^w) hg dual y) =
      fun v => bare (k:=l) (l:=k) (w:=w) (p:=p) Prod.swap
        (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y v) :=
    funext (fromRight (k:=k) (l:=l) (w:=w) κ hg dual y)
  rw [eq]
  exact e.reindex (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y)

end FourierSchur.PulseSlot.Playback

end
end

-- Pulse Slot Gate Bridge Charge
section

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseBridge.Printed
open Model NandCompiler BitCircuit RoutingRecord
open scoped Classical InnerProductSpace

open PulseSparsePlace (Raw start local_circuit rowWidth first second first_sparse second_sparse
  Controls control rate)
open PulseSlot (Header)
variable {p m k l K B κ τ M N t T : ℕ}

theorem compiled_first (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T)
    (h : rowWidth k (t*K) ((2*T)^2) κ τ ≤ M) (U : Circuit M) (dual : Bool) (y : HaarDynamics.PulseChoice) (s : BitVec (τ+2)) :
    Compiled (t*K) K (ordinary p l K h U (PulseSlot.header dual y s))
      (K*overhead p (Nat.clog 2 K) t T κ τ U.length) := by
  let c := PulseSlot.header dual y s
  obtain ⟨D,_,hd⟩ := control U
  refine ⟨ordinary_growth _ _ _ _ _ _,⟨_,_,_,_,_,_,reference_first p l K h U D hd c⟩,?_⟩
  obtain ⟨N,e,C,hc,he,_⟩ := first_sparse hs hK ht hk hl hT h U
  obtain ⟨M',e',C',hc',he'⟩ := PulseSparsePlace.finish (PulseSlot.Playback.setup p (t*K) k l κ dual y s false) e C
  refine ⟨M',e',C',hc'.trans ?_,?_⟩
  · refine (Nat.add_le_add (Nat.mul_le_mul_left 2 (setup_bound hK hk hl _ _ _ _)) hc).trans_eq ?_
    unfold overhead
    ring
  · intro i j hi hj
    exact (entry_eq he' _ _).trans (raw_first he c i j hi hj)

theorem compiled_second (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t)
    (hk : k ≤ K) (hl : l ≤ K) (hT : 0 < T)
    (h : rowWidth l (t*K) ((2*T)^2) κ τ ≤ M) (U : Circuit M) (dual : Bool) (y : HaarDynamics.PulseChoice) (s : BitVec (τ+2)) :
    Compiled (t*K) K (other p k K h U (PulseSlot.header dual y s))
      (K*overhead p (Nat.clog 2 K) t T κ τ U.length) := by
  let c := PulseSlot.header dual y s
  obtain ⟨D,_,hd⟩ := control U
  refine ⟨other_growth _ _ _ _ _ _,⟨_,_,_,_,_,_,reference_second p k K h U D hd c⟩,?_⟩
  obtain ⟨N,e,C,hc,he,_⟩ := second_sparse hs hK ht hk hl hT h U
  obtain ⟨M',e',C',hc',he'⟩ := PulseSparsePlace.finish (PulseSlot.Playback.setup p (t*K) k l κ dual y s true) e C
  refine ⟨M',e',C',hc'.trans ?_,?_⟩
  · refine (Nat.add_le_add (Nat.mul_le_mul_left 2 (setup_bound hK hk hl _ _ _ _)) hc).trans_eq ?_
    unfold overhead
    ring
  · intro i j hi hj
    exact (entry_eq he' _ _).trans (raw_second he c i j hi hj)

end FourierSchur.PulseSparseBridge.Printed

end
end

-- Original Alphabet Bank Digits
section

/-! # From the binary problem size to every signed-time digit

Flat chronological ordering uses the inner G.1 index fastest, then the
outer contraction (where present), then the retained-time bit. No digit
or pulse address is part of the input to this machine. -/
set_option autoImplicit false
set_option maxHeartbeats 1020000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank.All
open Model A2TM EffectiveLibraryBits
open SmallEraseTM (parameters Printable)
open GridPrinter (fadd fmul)
open GridPrinter.Request (parse parse_fast)
open Hot.Actual (pair_nat)
open Clock (Aux)
open PaddedPhysical (countPower)
variable {R a : ℝ} {dual : Bool} {x : ℕ}

def row (x h : ℕ) := Nat.pair x h
def off (x : ℕ) := (parse x).2.2.2.2
def L (x : ℕ) := off x+1
def d (x : ℕ) := (parse x).2.2.2.1
def p (A C : ℝ) (x : ℕ) := timePrecision (L x) A C
def digits (A C : ℝ) (x : ℕ) := p A C x + 1 + 2
def stride (R a : ℝ) (dual : Bool) (x : ℕ) :=
  if dual then Contraction.cells R a (row x 0) else count (row x 0)
def cells (A C R a : ℝ) (dual : Bool) (x : ℕ) := digits A C x * stride R a dual x
def ticks (B a : ℝ) (x : ℕ) := slope B a * L x
def width (A C R B a : ℝ) (dual : Bool) (x : ℕ) :=
  cells A C R a dual x * (ticks B a x+2)

theorem row_level (x h : ℕ) : level (row x h) = L x := by
  simp only [row,level,offset,Nat.unpair_pair,L,off]
theorem row_offset (x h : ℕ) : offset (row x h) = off x := by
  simp only [row,offset,Nat.unpair_pair,off]
theorem row_dim (x h : ℕ) : dimension (row x h) = d x := by
  simp only [dimension,Binary.raw,pulse,row,Nat.unpair_pair,d]
theorem row_count (x h : ℕ) : count (row x h) = count (row x 0) := by
  simp only [count,row_level]
theorem row_cells (R a : ℝ) (x h : ℕ) :
    Contraction.cells R a (row x h) = Contraction.cells R a (row x 0) := by
  simp only [Contraction.cells,Contraction.outerCount,count,row_level]

theorem off_fast : Fast off := parse_fast.snd.snd.snd.snd
theorem L_fast : Fast L := fadd off_fast (fast_const 1)
theorem digits_fast (A C : ℝ) : Fast (digits A C) :=
  fadd (fadd (fmul (fast_const (2*⌈A+1+(4*C+2)⌉₊)) L_fast) (fast_const 1)) (fast_const 2)

theorem stride_pos (R a : ℝ) (dual : Bool) (x : ℕ) : 0 < stride R a dual x := by
  unfold stride
  split
  · exact Contraction.cells_pos _ _ _
  · exact count_pos _
theorem stride_fast (R a : ℝ) (dual : Bool) : Fast (stride R a dual) := by
  have hr : Fast (fun x : ℕ => row x 0) := pair_nat fast_id (fast_const 0)
  cases dual
  · exact count_fast.comp hr
  · exact (Contraction.cells_fast R a).comp hr
theorem cells_fast (A C R a : ℝ) (dual : Bool) : Fast (cells A C R a dual) :=
  fmul (digits_fast A C) (stride_fast R a dual)
theorem cells_pos (A C R a : ℝ) (dual : Bool) (x : ℕ) : 0 < cells A C R a dual x :=
  Nat.mul_pos (Nat.succ_pos _) (stride_pos R a dual x)

def digit (R a : ℝ) (dual : Bool) (x i : ℕ) := i / stride R a dual x
def slot (R a : ℝ) (dual : Bool) (x i : ℕ) := i % stride R a dual x
def recode (R a : ℝ) (dual : Bool) (z : ℕ) :=
  Nat.pair (row z.unpair.1 (digit R a dual z.unpair.1 z.unpair.2))
    (slot R a dual z.unpair.1 z.unpair.2)

theorem recode_fast (R a : ℝ) (dual : Bool) : Fast (recode R a dual) := by
  have hs := (stride_fast R a dual).comp TMPair.unpair.fst
  exact pair_nat (pair_nat TMPair.unpair.fst (fdiv TMPair.unpair.snd hs))
    (fmod TMPair.unpair.snd hs)

def value (A C R B a : ℝ) (dual : Bool) (x i : ℕ) :=
  let z := row x (digit R a dual x i)
  let j := slot R a dual x i
  if dual then Contraction.time A C R B a z j else time A C B a false z j

def data (A C R B a : ℝ) (dual : Bool) (q : Aux) :=
  let z := lifted (recode R a dual) q
  if dual then Contraction.target A C R B a z else target A C B a false z

theorem printable (A C R B a : ℝ) (dual : Bool) : Printable (data A C R B a dual) := by
  cases dual
  · have hu := lifted_fast (recode_fast R a false)
    have hv := (lifted_fast plain_fast).comp hu
    intro p hp
    exact RealTM.actual_printable (Digit.level_small.comp hv) (fun _ => Nat.succ_pos _)
      (TMPair.unpair.snd.comp (Digit.base_fast.comp hv)) (fast_const false)
      ((Digit.input_exact A C).comp hv) ((Digit.pulses_fast B a).comp hv) hp
  · have hu := lifted_fast (recode_fast R a true)
    intro p hp
    exact Outer.printable (Digit.level_small.comp hu) (fun _ => Nat.succ_pos _)
      (Contraction.inner_fast.comp hu) (Contraction.outer_fast.comp hu)
      ((Digit.input_exact A C).comp (Contraction.input_fast.comp hu))
      ((Digit.pulses_fast B a).comp hu) (R+1) (a+1) hp

theorem slot_lt (R a : ℝ) (dual : Bool) (x i : ℕ) :
    slot R a dual x i < stride R a dual x := Nat.mod_lt _ (stride_pos R a dual x)

theorem digit_lt (A C : ℝ) (i : Fin (cells A C R a dual x)) :
    digit R a dual x i.val < digits A C x :=
  (Nat.div_lt_iff_lt_mul (stride_pos R a dual x)).mpr i.isLt

theorem data_at (A C R B a : ℝ) (dual : Bool) (x i : ℕ) :
    data A C R B a dual (⟨off x⟩,Nat.pair x i) = value A C R B a dual x i := by
  simp only [data,value,lifted,recode,Nat.unpair_pair]
  cases dual
  · let z := row x (digit R a false x i)
    have hs : slot R a false x i < count z := by
      rw [row_count]
      exact slot_lt R a false x i
    have he := target_at A C B a false z ⟨_,hs⟩
    rw [show offset z = off x from row_offset _ _] at he
    exact he
  · have he := Contraction.target_at A C R B a (row x (digit R a true x i))
      (slot R a true x i)
    rw [row_offset] at he
    exact he

theorem value_bound (A C R B a : ℝ) (dual : Bool) (hl : 240 ≤ L x) (hd : 1 ≤ d x)
    (i : ℕ) : |value A C R B a dual x i| ≤ 1 := by
  cases dual
  · let z := row x (digit R a false x i)
    have he : 1 ≤ dimension z := by rw [row_dim]; exact hd
    exact time_bound A C B a false (x:=z) (by rw [row_level]; exact hl) he _
  · let z := row x (digit R a true x i)
    have hs : slot R a true x i < Contraction.cells R a z := by
      rw [row_cells]
      exact slot_lt R a true x i
    exact Contraction.time_bound A C R B a (x:=z)
      (by rw [row_level]; exact hl) (by rw [row_dim]; exact hd) ⟨_,hs⟩

end FourierSchur.OriginalAlphabet.PulseAddress.Bank.All

end
end

-- Pulse Slot Play Run
section

/-! Full dense group scan with the clock present through both routing passes. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Playback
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
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

theorem runLeft (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth k (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (sample u : ℝ) :
    let op := chosen (2^w) hg dual y
    let T := guardedBlock k l op b u
    let D := fun j as v => PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u (groupProduct T as v)
    executes.{u} (inBasisCells κ k l op) (fun x => groupedPulse k l op b u x)
      D (2^p) (2*loadCost (Words k l p w) k l p w b κ τ + 2^p*V.length) := by
  intro op T D
  let f := stageLeft (k:=k) (l:=l) (w:=w) b κ τ hg dual y sample
  let G := fun j => PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u
  let c := put (k:=k) (w:=w) (κ:=κ) (τ:=τ) (b:=b) (p:=p) l e V
  have hc (j : Word p) : (c j).length ≤ V.length :=
    le_of_eq (put_length (k:=k) (w:=w) (κ:=κ) (τ:=τ) (b:=b) l e V j)
  exact run_all.{u} f T G (Nat.le_add_right _ _) c hc
    (stepLeft (w:=w) (p:=p) hk hl hr hb h U e V hf hg dual y hy sample u)
    (inBasisCells κ k l op) (Playback.beforeLeft k l p w b κ τ hg dual y sample)

theorem runRight (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth l (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (sample u : ℝ) :
    let op := chosen (2^w) hg dual y
    let T := guardedBlock k l op b u
    let D := fun j as v => PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u (groupProduct T as v)
    executes.{u} (inBasisCells κ k l op) (fun x => groupedPulse k l op b u x)
      D (2^p) (2*loadCost (Words k l p w) l k p w b κ τ + 2^p*V.length) := by
  intro op T D
  let f := stageRight (k:=k) (l:=l) (w:=w) b κ τ hg dual y sample
  let G := fun j => PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u
  let c := put (k:=l) (w:=w) (κ:=κ) (τ:=τ) (b:=b) (p:=p) k e V
  have hc (j : Word p) : (c j).length ≤ V.length :=
    le_of_eq (put_length (k:=l) (w:=w) (κ:=κ) (τ:=τ) (b:=b) k e V j)
  exact run_all.{u} f T G (Nat.le_add_right _ _) c hc
    (stepRight (w:=w) (p:=p) hk hl hr hb h U e V hf hg dual y hy sample u)
    (inBasisCells κ k l op) (Playback.beforeRight k l p w b κ τ hg dual y sample)

end FourierSchur.PulseSlot.Playback

end
end

-- Original Alphabet Bank Access
section

/-! # The tape cells indexed by the actual finite evolution

The lookup uses signed digit, outer generator and chronological G.1 index.
In the swap case there is exactly one outer generator. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank.All
open PaddedPhysical (countPower repetitions)
open HaarFinalParam (bits)
open PulseSlot.Signed (weights)
open PulseGrid (traceLabels traceTimes)
variable {A C R B a : ℝ} {dual : Bool} {x : ℕ}

def outer (R a : ℝ) (dual : Bool) (x : ℕ) :=
  if dual then Outer.length (L x) (R+1) (a+1) else 1

theorem stride_eq (R a : ℝ) (dual : Bool) (x : ℕ) :
    stride R a dual x = outer R a dual x * total (L x) := by
  cases dual <;> simp [stride,outer,Contraction.cells,Contraction.outerCount,count,row_level]

theorem block_lt {h t u v : ℕ} (hh : h < t) (hu : u < v) : h*v+u < t*v := by
  have he := Nat.mul_le_mul_right v (Nat.succ_le_of_lt hh)
  rw [Nat.succ_mul] at he
  exact (Nat.add_lt_add_left hu _).trans_le he

theorem block_div {u v : ℕ} (h : ℕ) (hu : u < v) : (h*v+u)/v = h := by
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hu),Nat.div_eq_of_lt hu,zero_add]

theorem slot_valid (u : Fin (outer R a dual x)) (i : Fin (total (L x))) :
    u.val*total (L x)+i.val < stride R a dual x := by
  rw [stride_eq]
  exact block_lt u.isLt i.isLt

def address (h : Fin (digits A C x)) (u : Fin (outer R a dual x)) (i : Fin (total (L x))) :
    Fin (cells A C R a dual x) :=
  ⟨h.val*stride R a dual x + (u.val*total (L x)+i.val),block_lt h.isLt (slot_valid u i)⟩

theorem unpack (h : Fin (digits A C x)) (u : Fin (outer R a dual x)) (i : Fin (total (L x))) :
    digit R a dual x (address h u i).val = h.val ∧
    slot R a dual x (address h u i).val = u.val*total (L x)+i.val :=
  ⟨block_div _ (slot_valid u i),Nat.mul_add_mod_of_lt (slot_valid u i)⟩

def inputTime (h : Fin (digits A C x)) :=
  weights (p A C x) h * ((2^bits (L x) countPower (d x):ℕ):ℝ) / d x

def angle (h : Fin (digits A C x)) (u : Fin (outer R a dual x)) :=
  if dual then Outer.time (L x) (R+1) (a+1) (inputTime h) u.val else inputTime h

theorem row_padded (h : Fin (digits A C x)) :
    padded A C (row x h.val) = inputTime h := by
  change weight A C (row x h.val) * (domain (row x h.val):ℝ) / dimension (row x h.val) = _
  rw [weight,domain_eq,row_level,row_dim,inputTime]
  simp only [row,Nat.unpair_pair,p]
  exact congrArg (fun t : ℝ => t * ((2^bits (L x) countPower (d x):ℕ):ℝ) / d x)
    (Digit.signed (p A C x) h)

theorem outer_entry (h : Fin (digits A C x)) (u : Fin (outer R a true x)) :
    (sequence (L x) (R+1) (a+1) (inputTime h))[u.val]? =
      some (Outer.label (Outer.switch (L x) u.val),angle h u) :=
  Outer.sequence_at (R+1) (a+1) _ u.isLt

theorem inner_entry (h : Fin (digits A C x)) (u : Fin (outer R a dual x))
    (i : Fin (total (L x))) :
    (traceLabels (L x) dual (angle h u) i.val,
      value A C R B a dual x (address h u i).val) =
      (choice (L x) i.val,traceTimes (L x) dual (angle h u)
        (PaddedTime.scale (angle h u) (repetitions (L x) (accuracy B a+1) a)) i.val) := by
  obtain ⟨he,hf⟩ := unpack h u i
  rw [trace_choice dual _ i.isLt,Prod.mk.injEq,eq_self,true_and]
  simp only [value,he,hf]
  cases dual
  · have hu : u.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show u.val < 1 from u.isLt))
    simp only [Bool.false_eq_true,↓reduceIte,hu,zero_mul,zero_add,time,as_trace,
      row_level,row_padded,angle]
  · simp only [↓reduceIte,Contraction.time,Contraction.outerTime,as_trace,row_level,
      count,row_padded,angle,block_div _ i.isLt,Nat.mul_add_mod_of_lt i.isLt]

end FourierSchur.OriginalAlphabet.PulseAddress.Bank.All

end
end

-- Original Alphabet Bank Price
section

/-! # Total resource bound for packing and erasing all retained-time words -/
set_option autoImplicit false
set_option maxHeartbeats 760000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank.All
open Model SmallEraseTM
open PaddedPhysical (countPower)
variable {A C R B a : ℝ} {dual : Bool} {x : ℕ}

def power (R a : ℝ) (dual : Bool) := if dual then Contraction.power R a else countPower
def rate (A C : ℝ) := 2*⌈A+1+(4*C+2)⌉₊
def price (A C R B a : ℝ) (dual : Bool) (x : ℕ) :=
  ((rate A C+3)*(slope B a+2)) * L x ^ (power R a dual+2)

theorem stride_bound (R a : ℝ) (dual : Bool) (hl : 240 ≤ L x) (hd : 1 ≤ d x) :
    stride R a dual x ≤ L x ^ power R a dual := by
  have hl' : 240 ≤ level (row x 0) := by rw [row_level]; exact hl
  have hd' : 1 ≤ dimension (row x 0) := by rw [row_dim]; exact hd
  cases dual
  · simpa only [row_level,stride,power,Bool.false_eq_true,↓reduceIte] using count_bound hl'
  · simpa only [row_level,stride,power,Bool.false_eq_true,↓reduceIte] using Contraction.cells_bound R a hl' hd'

theorem plus_le (x k c : ℕ) : k*L x+c ≤ (k+c)*L x := by
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right c (Nat.succ_pos _)) _

theorem width_bound (A C R B a : ℝ) (dual : Bool) (hl : 240 ≤ L x) (hd : 1 ≤ d x) :
    width A C R B a dual x ≤ price A C R B a dual x := by
  have hp : digits A C x ≤ (rate A C+3)*L x := plus_le x (rate A C) 3
  have ht := plus_le x (slope B a) 2
  refine (Nat.mul_le_mul (Nat.mul_le_mul hp (stride_bound R a dual hl hd)) ht).trans_eq ?_
  rw [price,pow_add]
  ring

theorem length_bound {Q : Circuit (width A C R B a dual x)}
    (hl : 240 ≤ L x) (hd : 1 ≤ d x)
    (hq : Q.length ≤ cells A C R a dual x * (2*(ticks B a x+2))) :
    Q.length + (dagger Q).length ≤ 4*price A C R B a dual x := by
  have hh := width_bound A C R B a dual hl hd
  rw [width] at hh
  rw [Nat.mul_left_comm] at hq
  rw [dagger_cost]
  omega

theorem generated (A C R B a : ℝ) (dual : Bool) :
    ∃ Q : ∀ x, Circuit (width A C R B a dual x),
    Generation.Uniform parameters (width A C R B a dual) Q ∧
    Generation.Uniform parameters (width A C R B a dual) (fun x => dagger (Q x)) ∧
    ∀ x, 240 ≤ L x → 1 ≤ d x →
      (Q x).length + (dagger (Q x)).length ≤ 4*price A C R B a dual x ∧
      Ready (cells A C R a dual x) (ticks B a x)
        (fun i => value A C R B a dual x i.val) (Q x) := by
  have hh : 0 < slope B a := Nat.succ_pos _
  obtain ⟨Q,hQ,hQ',he⟩ := direct (cells_pos A C R a dual) (cells_fast A C R a dual)
    off_fast (slope B a) hh (printable A C R B a dual)
  refine ⟨Q,hQ,hQ',fun x hl hd => ?_⟩
  have h := he x
  rw [funext (fun i : Fin (cells A C R a dual x) => data_at A C R B a dual x i.val)] at h
  exact ⟨length_bound (A:=A) (C:=C) (R:=R) (B:=B) (a:=a) (dual:=dual) hl hd h.2.1,
    Ready.of_prepared h (fun i => value_bound A C R B a dual hl hd i.val)⟩

end FourierSchur.OriginalAlphabet.PulseAddress.Bank.All

end
end

-- Pulse Slot Play Dense
section

/-! The grid acts on the ideal real-time trajectory in both orientations. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Playback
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
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

theorem dense_run (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (sample u : ℝ) :
    let op := chosen (2^w) hg dual y
    let T := guardedBlock k l op b u
    let D := fun j as v => PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u (groupProduct T as v)
    executes.{u} (inBasisCells κ k l op) (fun x => groupedPulse k l op b u x)
      D (2^p) (bundlePrice K k l p w b κ τ U.length) := by
  intro op T D
  cases hy : y.1
  · obtain ⟨M,e,V,hV,hf⟩ := compile (w:=w) k (2^p) hr hb h U
    apply (runLeft.{u} (w:=w) (p:=p) hk hl hr hb h U e V hf hg dual y hy sample u).weaken
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hV) _).trans (le_max_left _ _)
  · obtain ⟨M,e,V,hV,hf⟩ := compile (w:=w) l (2^p) hr hb h U
    apply (runRight.{u} (w:=w) (p:=p) hk hl hr hb h U e V hf hg dual y hy sample u).weaken
    have e₁ : loadCost (Words k l p w) l k p w b κ τ =
        loadCost (Words l k p w) l k p w b κ τ := by
      let a := width (Source p w k)
      let d := width (Source p w l)
      have hw : width (Words k l p w) = width (Words l k p w) := Nat.add_comm a d
      have ht : width (Tape p w κ × Words k l p w) =
          width (Tape p w κ × Words l k p w) := congrArg (width (Tape p w κ) + ·) hw
      unfold loadCost
      rw [ht]
    rw [e₁]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hV) _).trans (le_max_right _ _)

end FourierSchur.PulseSlot.Playback

end
end

-- Original Alphabet Bank Evolution
section

/-! # All signed-time inputs of the physical tensor evolution

One machine prints a gate list from the five binary fields k,l,K,D,L-1.
The quantitative conclusion simultaneously matches every local tensor,
including the two sign-bit occurrences and the nested contraction loops. -/
set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank.All
open DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open Model SmallEraseTM HaarDynamics HaarPulse PulseCoordinate PulseCompact
open PaddedPhysical (repetitions countPower)
open PulseGrid (traceTimes traceLabels)
open scoped Classical Matrix Matrix.Norms.L2Operator
variable {A C R B a : ℝ} {dual : Bool} {x : ℕ}

def targetTime (B a' : ℝ) (h : Fin (digits A C x)) (u : Fin (outer R a dual x)) :=
  traceTimes (L x) dual (angle h u)
    (PaddedTime.scale (angle h u) (repetitions (L x) (accuracy B a'+1) a'))

def Reads (A C R B a : ℝ) (dual : Bool) (x : ℕ)
    (s : Fin (cells A C R a dual x) → ℝ) : Prop :=
  ∀ (h : Fin (digits A C x)) (u : Fin (outer R a dual x)) (i : Fin (total (L x))),
    let z := s (address h u i)
    let t := targetTime B a h u i.val
    |z| ≤ 1 ∧ clock (ticks B a x) z = z ∧ |z-t| ≤ ((2:ℝ)^ticks B a x)⁻¹ ∧
    traceLabels (L x) dual (angle h u) i.val = choice (L x) i.val ∧
    ∀ (g r b n q : ℕ) (op : PulseChoice → Pulse g r) (j : Fin g) (v : Point g r),
      let P := op (choice (L x) i.val)
      n ≤ b^2 → v ∉ bad P (q/2) → ∀ w : V n (2*r),
        ‖applyTensor n P j (clock (ticks B a x) z) v w - applyTensor n P j t v w‖ ≤
          ‖w‖ * ((b:ℝ)^2 * (((2:ℝ)^ticks B a x)⁻¹ * (q/2)))

theorem reads {s : Fin (cells A C R a dual x) → ℝ}
    (hs : ∀ i, |s i| ≤ 1 ∧ clock (ticks B a x) (s i) = s i ∧
      |s i-value A C R B a dual x i.val| ≤ ((2:ℝ)^ticks B a x)⁻¹) :
    Reads A C R B a dual x s := by
  intro h u i z t
  obtain ⟨h₁,h₂,h₃⟩ := hs (address h u i)
  have he := inner_entry (B:=B) h u i
  have ht : value A C R B a dual x (address h u i).val = t := congrArg Prod.snd he
  rw [ht] at h₃
  refine ⟨h₁,h₂,h₃,trace_choice dual _ i.isLt,?_⟩
  intro g r b n q op j v P hn hz w
  dsimp only [z]
  rw [h₂]
  exact Clock.tensor_bound P j v h₃ hn hz w

def Runs (A C R B a : ℝ) (dual : Bool) (x : ℕ) (Q : Circuit (width A C R B a dual x)) : Prop :=
  let n := cells A C R a dual x
  let m := ticks B a x
  Q.length + (dagger Q).length ≤ 4*price A C R B a dual x ∧
  ∃ s, Reads A C R B a dual x s ∧ run Q (blank n m) = loaded n m s ∧
      run (dagger Q) (loaded n m s) = blank n m

theorem algorithm (A C R B a : ℝ) (dual : Bool) :
    ∃ Q : ∀ x, Circuit (width A C R B a dual x),
    Generation.Uniform parameters (width A C R B a dual) Q ∧
    Generation.Uniform parameters (width A C R B a dual) (fun x => dagger (Q x)) ∧
    ∀ x, 240 ≤ L x → 1 ≤ d x → Runs A C R B a dual x (Q x) := by
  obtain ⟨Q,hQ,hQ',he⟩ := generated A C R B a dual
  refine ⟨Q,hQ,hQ',fun x hl hd => ?_⟩
  obtain ⟨hc,_,_,s,hs,hf,hg⟩ := he x hl hd
  exact ⟨hc,s,reads hs,hf,hg⟩

end FourierSchur.OriginalAlphabet.PulseAddress.Bank.All

end
end

-- Pulse Slot Play Trajectory
section

/-! The prefix uses the true durations of earlier pulses and the printed clock of this one. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 315000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
universe u
variable {K k l g r p w b N κ τ M h L c D : ℕ} {a A C : ℝ}

theorem table_run (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hk : k ≤ K) (hl : l ≤ K)
    (hrb : 2*r ≤ b) (hb : 2 ≤ b) (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N)
    (dual : Bool) (y : PulseChoice) (sample t : ℝ) :
    let op := chosen r (chosen_count hg) dual y
    let T := guardedBlock k l op b t
    let E := fun j as v => PulseCompact.Program.groupCost hrb hb hw U (chosen_count hg) j dual y hk hl sample t (groupProduct T as v)
    executes.{u} (inBasisCells κ k l op) (fun x => groupedPulse k l op b t x)
      E g (routingPrice K k l L c D b κ τ U.length) := by
  subst g r
  exact dense_run.{u} (p:=bits L c D - Moments.groupBits K (bits L c D))
    (w:=Moments.groupBits K (bits L c D)) hk hl hrb hb hw U (chosen_count (K:=K) (L:=L) (c:=c) (D:=D) rfl) dual y sample t

theorem table_prefix (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hk : k ≤ K) (hl : l ≤ K)
    (hrb : 2*r ≤ b) (hb : 2 ≤ b) (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N)
    (dual : Bool) (y : PulseChoice) (sample s : ℝ) :
    ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ V : Circuit M,
      V.length ≤ routingPrice K k l L c D b κ τ U.length ∧
      ∀ (_ : PulseCompact.Program.Resolution τ sample s) {A C : ℝ}, PulseCompact.Program.achieved.{u} hg hr hrb hb hw U A C →
      ∀ {I : Type u} {h : ℕ} (dist : Haar.Design (g*r)) (x : I → States k l g r)
        (p : ℕ → PulseChoice) (t : ℕ → ℝ),
      (letI : NeZero (g*r) := chosen_nonzero hg hr
       dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) →
      h ≤ cap L c → k ≤ g*r*r → l ≤ g*r*r → HasSum (fun i => ‖x i‖^2) 1 →
      (∀ i < h, |t i| ≤ duration L c) →
      let op := chosen r (chosen_count hg) dual
      let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h
      let f := inBasisCells κ k l (op y)
      let R := groupedPulse k l (op y) b s
      CoherentBound (fun i z => defect V e (f (v i z)) (f (R (v i z)))) (g*Real.exp (-(A*L))) := by
  obtain ⟨M,e,V,hV,H⟩ := table_run.{u} hg hr hk hl hrb hb hw U dual y sample s
  refine ⟨M,e,V,hV,?_⟩
  intro hs A C ha I h dist x p t hd hh hk' hl' hx ht op v f R
  rw [← neg_mul]
  exact H (fun i z => v i z) (Real.exp (-A*L))
    (fun j as => ha (k:=k) (l:=l) (h:=h) dual dist x p t hd hh hk' hl' hx ht y j sample s as hk hl hs)

end FourierSchur.PulseSlot.Playback

end
end

-- Original Alphabet Tape
section

/-! # Attaching the printed pulse tape to an arbitrary physical data vector

The joint state occupies ordinary contiguous wires. All ancillary bits,
including the entire tape, are initially clean. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Tape
open Model Control
open NandCompiler (ket zeros)
open Retained (front)
open PulseAddress.Bank (blank loaded)
variable {n w m r p : ℕ}

def attach (v : Space n) (u : Space w) : Space (n+w) :=
  (split (front n w)).symm (WithLp.toLp 2 (fun b => v b • u))

theorem attach_at (v : Space n) (u : Space w) (b : Bits n) :
    split (front n w) (attach v u) b = v b • u := by
  rw [attach,LinearIsometryEquiv.apply_symm_apply]

theorem clean_at (v : Space n) (w : ℕ) (b : Bits n) :
    split (front n w) (clean n w v) b = v b • ket (zeros w) := by
  apply PiLp.ext
  intro x
  rw [split_pack,front,GridFlagAux.pack_turn,← split_pack]
  have he : split (flat n w) (clean n w v) x = if x = zeros w then v else 0 :=
    clean_block v x
  rw [he]
  by_cases h : x = zeros w <;> simp [h,ket]

theorem run_load (v : Space n) (Q : Circuit w) {u : Space w}
    (hu : run Q (ket (zeros w)) = u) :
    run (place (front n w) Q) (ReachPad (Nat.le_add_right n w) v) = attach v u := by
  apply (split (front n w)).injective
  apply PiLp.ext
  intro b
  rw [place_run,ReachPad_add,clean_at,map_smul,hu,attach_at]

theorem clean_blank (r m : ℕ) : blank r m = ket (zeros (r*(m+2))) :=
  GridTensor.state_zero (Hot.rows r (m+2))

def together (p : ℕ) (F : Circuit n) (Q : Circuit w) : Circuit (p+(n+w)) :=
  place (front p (n+w)) (PulseGrid.extendCircuit (Nat.le_add_right n w) F) ++
    place (front p (n+w)) (place (front n w) Q)

theorem cost (p : ℕ) (F : Circuit n) (Q : Circuit w) :
    (together p F Q).length = F.length + Q.length := by
  rw [together,List.length_append,place_length,place_length,place_length,PulseGrid.extend_length]

theorem act (p : ℕ) (F : Circuit n) (Q : Circuit w) (v y : Space n) (u : Space w)
    (hf : run F v = y) (hu : run Q (ket (zeros w)) = u) :
    let E := front p (n+w)
    let a := ReachPad (Nat.le_add_right n w) v
    ∀ t, (∀ ψ, split E ψ t = a → split E (run (together p F Q) ψ) t = attach y u) ∧
      (∀ ψ, split E ψ t = attach y u → split E (run (dagger (together p F Q)) ψ) t = a) := by
  intro E a t
  have h (ψ : Space (p+(n+w))) : split E (run (together p F Q) ψ) t =
      run (place (front n w) Q)
        (run (PulseGrid.extendCircuit (Nat.le_add_right n w) F) (split E ψ t)) := by
    rw [together,run_append,place_run,place_run]
  have hz : run (place (front n w) Q)
      (run (PulseGrid.extendCircuit (Nat.le_add_right n w) F) a) = attach y u := by
    rw [show a = _ from rfl,PulseGrid.extend_action,hf,run_load y Q hu]
  constructor
  · intro ψ hψ
    rw [h,hψ,hz]
  · intro ψ hψ
    apply (run (PulseGrid.extendCircuit (Nat.le_add_right n w) F)).injective
    apply (run (place (front n w) Q)).injective
    rw [← h,hz,run_dagger,LinearIsometryEquiv.apply_symm_apply,hψ]

end FourierSchur.OriginalAlphabet.Tape

end
end

-- Pulse Slot Play Schedule
section

/-! Chronological dense product for clocks decoded from actual gate lists. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 315000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse
open DigitalPulse HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
universe u
variable {K k l g r p w b N κ τ M h L c D : ℕ} {a A C : ℝ}

theorem dense_track [NeZero r] (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hk : k ≤ K) (hl : l ≤ K)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (haL : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (he : Real.exp (A+4*(a+1)) ≤ L)
    (hw : totalWidth K r (capacity r L c) (2*clockDepth a A L c) τ ≤ N) (U : Circuit N)
    (hU : PulseCompact.Program.achieved.{u} hg hr (capacity_room r hL c) (capacity_two hL c) hw U A C)
    (dual d : Bool) (p : ℕ → PulseChoice) (t : ℕ → ℝ) (hh : h ≤ cap L c)
    (ht : ∀ i < h, |t i| ≤ duration L c) (sample : ℕ → ℝ)
    (hc : ∀ i < h, PulseCompact.Program.Resolution τ (sample i) (t i)) :
    let κ := 2*clockDepth a A L c
    ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ V : Circuit M,
      (V.length:ℝ) ≤ h*(perPulse K k l g r L c D κ τ U.length:ℝ) ∧
      ∀ {I : Type u} (dist : Haar.Design (g*r)) (x : I → States k l g r),
      (letI : NeZero (g*r) := chosen_nonzero hg hr
       dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) →
      k ≤ g*r*r → l ≤ g*r*r → HasSum (fun i => ‖x i‖^2) 1 →
      let op := chosen r (chosen_count hg) dual
      let v := fun j i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t j
      let X := fun j i z => initialGrid κ k l g r d (v j i z)
      CoherentBound (fun i z => defect V e (X 0 i z) (X h i z))
        (h*(4*Real.exp (-(A*L)) + g*Real.exp (-(A*L)))) := by
  intro κ
  choose W e V H using fun s : ℕ =>
    table_prefix.{u} hg hr hk hl (capacity_room r hL c) (capacity_two hL c) hw U dual (p s) (sample s) (t s)
  let b := bits L c D - Moments.groupBits K (bits L c D)
  let w := Moments.groupBits K (bits L c D)
  let B := fun s => physicalStep κ k l (b:=b) (t:=w) hg hr (p s) d
  let Q := fun s => wrap (e s) (B s) (V s)
  let n := basisWidth κ k l g r
  refine ⟨trackWidth n h W,track_base n h W,timeCircuit n h Q,?_,?_⟩
  · apply time_price
    intro s _
    exact Nat.cast_le.mpr (show (Q s).length ≤ perPulse K k l g r L c D κ τ U.length by
      rw [show Q s = wrap (e s) (B s) (V s) from rfl,wrap_length]
      exact Nat.add_le_add (Nat.mul_le_mul_left 2
        (physical_charge κ k l (b:=b) (u:=w) hg hr (p s) d)) (H s).1)
  intro I dist x hd hk' hl' hx op v X
  refine time_error Q (fun j _ => e j) X ?_
  intro j hj
  have hj' := Nat.le_of_lt hj
  have hf := (H j).2 (hc j hj) hU
    (h:=j) dist x p t hd (hj'.trans hh) hk' hl' hx (fun i hi => ht i (hi.trans hj))
  exact transition (k:=k) (l:=l) (h:=j) hg hr dual dist x p t hL ha haL hD hC hd
    (Nat.le_trans hj hh) hk' hl' hx (fun i hi => ht i (Nat.lt_of_lt_of_le hi hj)) hA he d (V j) (e j) hf

end FourierSchur.PulseSlot.Playback

end
end

-- Original Alphabet Select State
section

/-! # Coherent reading beside the design seed and the two physical words -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Select
open Model Control
open NandCompiler (left right separate ket join join_left join_right zeros expand clean_ket)
open ShuffleLift (slot slot_ket slot_block)
open Retained (front)
open GridTensorCore (read read_at)
open PulseCompact (clockWord)
variable {p m n τ r : ℕ}

def control (m : ℕ) (j : Fin n → Fin p) (i : Fin n) := left p (m+n) (j i)
def source (p m n : ℕ) (i : Fin n) := right p (m+n) (right m n i)
theorem distinct (m : ℕ) (j : Fin n → Fin p) (i : Fin n) :
    control m j i ≠ source p m n i := separate _ _ _ _

def select (m : ℕ) (hn : 1 ≤ n) (j : Fin n → Fin p) :=
  program hn (distinct m j)
def enabled (j : Fin n → Fin p) (t : Bits p) (w : Bits n) : Bits n :=
  fun i => t (j i) && w i

def prepared (t : Bits p) (w : Bits n) (v : Space m) :=
  slot (front p (m+n)) t (slot (flat m n) w v)
def active (j : Fin n → Fin p) (t : Bits p) (w : Bits n) (v : Space m) :=
  slot (flat (p+(m+n)) n) (enabled j t w) (prepared t w v)

theorem prepared_ket (t : Bits p) (w : Bits n) (b : Bits m) :
    prepared t w (ket b) = ket (join t (join b w)) := by
  rw [prepared,slot_ket,slot_ket,front,GridFlagAux.pack_turn]
  rfl

theorem select_ket (hn : 1 ≤ n) (j : Fin n → Fin p) (t : Bits p) (w : Bits n) (b : Bits m) :
    run (select m hn j) (clean _ n (prepared t w (ket b))) =
      active j t w (ket b) := by
  rw [active,prepared_ket,clean_ket,slot_ket,select,action]
  have he : mask (control m j) (source p m n) (join t (join b w)) = enabled j t w := by
    funext i
    rw [mask,control,source,join_left,join_right,join_right]
    rfl
  rw [he]
  rfl

theorem select_run (hn : 1 ≤ n) (j : Fin n → Fin p) (t : Bits p) (w : Bits n) (v : Space m) :
    run (select m hn j) (clean _ n (prepared t w v)) = active j t w v := by
  rw [← expand v]
  simp only [active,prepared,map_sum,map_smul]
  exact Finset.sum_congr rfl fun b _ =>
    congrArg (fun z => v b • z) (select_ket hn j t w b)

theorem attach_ket (w : Bits n) (v : Space m) :
    Tape.attach v (ket w) = slot (flat m n) w v := by
  apply (split (flat m n)).injective
  apply PiLp.ext
  intro b
  rw [slot_block]
  apply PiLp.ext
  intro i
  rw [split_pack,← GridFlagAux.pack_turn,← split_pack]
  have he := Tape.attach_at v (ket w) i
  rw [front] at he
  rw [he]
  by_cases h : b = w <;> simp [h,ket]

def words (τ : ℕ) (s : Fin r → ℝ) : Bits (r*(τ+2)) :=
  (read (Hot.rows r (τ+2))).symm (fun i => BitCircuit.code (clockWord τ (s i)))

theorem read_words (s : Fin r → ℝ) (i : Fin r) (b : Fin (τ+2)) :
    words τ s (Hot.rows r (τ+2) ⟨i,b⟩) = BitCircuit.code (clockWord τ (s i)) b := by
  rw [← read_at (Hot.rows r (τ+2)) (words τ s) i b,words,Equiv.apply_symm_apply]

theorem loaded_ket (τ : ℕ) (s : Fin r → ℝ) :
    PulseAddress.Bank.loaded r τ s = ket (words τ s) := by
  apply PiLp.ext
  intro b
  rw [PulseAddress.Bank.loaded,GridTensorCore.state_at]
  by_cases hb : b = words τ s
  · subst b
    simp [words,ket]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ((read (Hot.rows r (τ+2))).injective.ne hb)
  rw [words,Equiv.apply_symm_apply] at hi
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ket,hi])]
  simp [ket,hb]

end FourierSchur.OriginalAlphabet.Select

end
end

-- Original Alphabet Tape Request
section

/-! # Reusing the binary size fields of the retained signed query

The clock accuracy is strengthened once, by a constant depending only on
the fixed target exponents. The grouping bound is the total number of
letters in the two physical words. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Tape
open Computability Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter.Request (Input parameters key parse parse_fast parse_key)
open PulseAddress (accuracy accuracy_large slope)
open PulseAddress.Bank
open TMPlaceCore (cat fast_unsigned)
open Retained
open PaddedPhysical (countPower)
variable {k l L d j : ℕ} {A C a : ℝ} {dual : Bool}

def request (x : Input) := key (x.1,x.2.1,x.1+x.2.1,x.2.2.2.1,x.2.2.1-1)
def inner (A : ℝ) := A+1+3
def outer (A a : ℝ) := PulseAddress.accuracy (inner A) a-3
def tapeWidth (A C a : ℝ) (dual : Bool) := All.width A C (outer A a) (inner A) a dual
def work (A C a : ℝ) (dual : Bool) (x : Input) := tapeWidth A C a dual (request x)
def price (A C a : ℝ) (dual : Bool) (x : Input) :=
  All.price A C (outer A a) (inner A) a dual (request x)

theorem accurate (A a : ℝ) :
    A+1 ≤ outer A a ∧ outer A a+1+1+1 = PulseAddress.accuracy (inner A) a := by
  have hh := accuracy_large (inner A) a
  constructor <;> unfold outer inner at * <;> linarith

theorem level (hL : 1 ≤ L) : All.L (request (k,l,L,d,j)) = L := by
  simp only [All.L,All.off,request,parse_key,Nat.sub_add_cancel hL]
theorem dimension (k l L d j : ℕ) : All.d (request (k,l,L,d,j)) = d := by
  simp only [All.d,request,parse_key]
theorem sync (A C : ℝ) (hL : 1 ≤ L) :
    All.p A C (request (k,l,L,d,j)) = Timed.precision A C (k,l,L,d,j) := by
  rw [All.p,level hL]
  rfl

theorem request_fast : Fast request := by
  have h := fast_id (α:=Input)
  exact PulseAddress.Binary.key_fast.comp
    (h.fst.pair (h.snd.fst.pair ((GridPrinter.fadd h.fst h.snd.fst).pair
      (h.snd.snd.snd.fst.pair (RawShuffle.difference h.snd.snd.fst (fast_const 1))))))

theorem size_fast (A C a : ℝ) (dual : Bool) : Fast (tapeWidth A C a dual) :=
  GridPrinter.fmul (All.cells_fast A C (outer A a) a dual)
    (GridPrinter.fadd (GridPrinter.fmul (fast_const (slope (inner A) a)) All.L_fast)
      (fast_const 2))

theorem work_fast (A C a : ℝ) (dual : Bool) : Fast (work A C a dual) :=
  (size_fast A C a dual).comp request_fast

abbrev Loader (A C a : ℝ) (dual : Bool) := ∀ x, Circuit (work A C a dual x)
def Runs (A C a : ℝ) (dual : Bool) (x : Input) (Q : Circuit (work A C a dual x)) :=
  All.Runs A C (outer A a) (inner A) a dual (request x) Q

theorem loaded (A C a : ℝ) (dual : Bool) :
    ∃ Q : Loader A C a dual,
      Generation.Uniform parameters _ Q ∧
      ∀ x : Input, 240 ≤ x.2.2.1 → 1 ≤ x.2.2.2.1 → Runs A C a dual x (Q x) := by
  obtain ⟨Q,hQ,_,he⟩ := All.algorithm A C (outer A a) (inner A) a dual
  let f := fun s => unsigned (request (parse (TMParse.number s))) ++ TMParse.rest s
  have hf : Poly f := cat (fast_unsigned.comp (request_fast.comp
    (parse_fast.comp TMParse.number_fast))) TMParse.rest_fast
  refine ⟨fun x => Q (request x),uniform_pullback hQ request parameters f hf ?_,?_⟩
  · intro x p
    unfold f parameters
    rw [Retained.Printer.request,TMParse.number_unsigned,TMParse.rest_unsigned,SmallEraseTM.query_eq]
    exact congrArg (fun w => unsigned (request w) ++ unsigned p) (parse_key x)
  · rintro ⟨k,l,L,d,j⟩ hl hd
    refine he _ ?_ ?_
    · rw [level (show 1 ≤ L from le_trans (by decide) hl)]
      exact hl
    · rw [dimension]
      exact hd

end FourierSchur.OriginalAlphabet.Tape

end
end

-- Original Alphabet Tape Setup
section

/-! # Generated preparation and reset with the local evolution tape

A single reversible physical program loads the design seed, acts on the two
words and sets every clock. Its inverse restores the entire workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Tape
open Model Control Retained
open GridPrinter.Request (Input parameters)
open PulseAddress.Bank
open PaddedPhysical (countPower)
open HaarFinalParam (bits cut cut_pos)
variable {k l L d j : ℕ} {A C a : ℝ} {dual flip : Bool}

def width (A C a : ℝ) (dual : Bool) (x : Input) :=
  Timed.clock A C x + (Opening.width a x + work A C a dual x)

def gates (A C a : ℝ) (dual flip : Bool) (Q : Loader A C a dual) (x : Input) :
    Circuit (width A C a dual x) :=
  together (Timed.clock A C x) (RawShuffle.program a dual flip x) (Q x)

theorem uniform (flip : Bool) {Q : Loader A C a dual}
    (hQ : Generation.Uniform parameters _ Q) :
    Generation.Uniform parameters _ (gates A C a dual flip Q) := by
  have h := work_fast A C a dual
  exact TMAdjoint.uniform_append (Timed.uniform A C a dual flip h)
    (Timed.beside_uniform (Timed.clock_fast A C) (GridPrinter.fadd (Opening.fast_width a) h)
      (Timed.beside_uniform (Opening.fast_width a) h hQ))

def budget (A C a : ℝ) (dual flip : Bool) (x : Input) :=
  2*((if flip then parityCost x.1 (Opening.b x) else 0) +
    VacuumGrid.walkPrice x.1 x.2.1 x.2.2.1 x.2.2.2.1 a) + 4*price A C a dual x

theorem cost_total (flip : Bool) (x : Input) (hl : 240 ≤ x.2.2.1) (Q : Loader A C a dual)
    (he : Runs A C a dual x (Q x)) :
    (gates A C a dual flip Q x).length + (dagger (gates A C a dual flip Q x)).length ≤
      budget A C a dual flip x := by
  have hb : 1 ≤ Opening.b x := by
    have hp := cut_pos hl countPower
    exact Nat.clog_pos (by decide) (by omega :
      1 < max x.2.2.2.1 (4*cut x.2.2.1 countPower))
  have hh := RawShuffle.charge a dual flip x hb
  have hq : (Q x).length + (dagger (Q x)).length ≤ 4*price A C a dual x := he.1
  rw [dagger_cost] at hq
  rw [dagger_cost,gates,budget]
  erw [cost]
  omega

def index (A C a : ℝ) (dual : Bool) (x : Input) :=
  All.cells A C (outer A a) a dual (request x)
def depth (A a : ℝ) (x : Input) := All.ticks (inner A) a (request x)

def Endpoint (A C a : ℝ) (dual flip : Bool) (k l : ℕ) (hL : 240 ≤ L) (hj : j ≤ d)
    (V : Circuit (width A C a dual (k,l,L,d,j))) : Prop :=
  let x := (k,l,L,d,j)
  let e : 2^bits L countPower d = 2^bits L countPower d := rfl
  let E := front (Timed.clock A C x) (Timed.registers a (work A C a dual) x)
  let hw := Timed.wireRoom e hj a (work A C a dual) k l
  V.length + (dagger V).length ≤ budget A C a dual flip x ∧
  ∃ s : Fin (index A C a dual x) → ℝ,
    All.Reads A C (outer A a) (inner A) a dual (request x) s ∧
    ∀ (v : State k l j d) t,
      let start := ReachPad hw (Timed.initial v)
      let y := attach (Timed.encoded e hL hj a dual flip v)
        (PulseAddress.Bank.loaded _ (depth A a x) s)
      (∀ ψ, split E ψ t = start → split E (run V ψ) t = y) ∧
      (∀ ψ, split E ψ t = y → split E (run (dagger V) ψ) t = start)

theorem endpoint (flip : Bool) (Q : Loader A C a dual) (hL : 240 ≤ L) (hj : j ≤ d)
    (he : Runs A C a dual (k,l,L,d,j) (Q (k,l,L,d,j))) :
    Endpoint A C a dual flip k l hL hj (gates A C a dual flip Q (k,l,L,d,j)) := by
  let x := (k,l,L,d,j)
  let e : 2^bits L countPower d = 2^bits L countPower d := rfl
  obtain ⟨s,hs,hf,_⟩ := he.2
  refine ⟨cost_total flip x hL Q he,s,hs,?_⟩
  intro v t start y
  rw [clean_blank] at hf
  have hh := act (Timed.clock A C x) (RawShuffle.program a dual flip x) (Q x) _ _ _
    (RawShuffle.prepare_reset e hL hj a dual flip v).1 hf t
  erw [ReachPad_comp] at hh
  exact hh

theorem generated (A C a : ℝ) (dual flip : Bool) :
    ∃ V : ∀ x, Circuit (width A C a dual x),
      Generation.Uniform parameters _ V ∧
      Generation.Uniform parameters _ (fun x => dagger (V x)) ∧
      ∀ (k l L d j : ℕ) (hL : 240 ≤ L) (_hd : 1 ≤ d) (hj : j ≤ d),
        Endpoint A C a dual flip k l hL hj (V (k,l,L,d,j)) := by
  obtain ⟨Q,hQ,he⟩ := loaded A C a dual
  have h := uniform flip hQ
  exact ⟨_,h,TMAdjoint.uniform_dagger h,fun k l L d j hl hd hj =>
    endpoint flip Q hl hj (he (k,l,L,d,j) hl hd)⟩

end FourierSchur.OriginalAlphabet.Tape

end
end

-- Original Alphabet Select Address
section

/-! # Computing the two physical control addresses from binary problem sizes

An addressed word uses the signed parameter digit, repeated for every
outer and inner pulse and for all bits of its local fixed-point clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.OriginalAlphabet.Select
open Model EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter.Request (Input parse parse_fast parameters key parse_key change_width)
open PulseAddress (fdiv)
open PulseAddress.Bank
open Retained
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)

def pin (p i : ℕ) : Fin (2*p+4) :=
  if h : i < p+1 then ⟨i,by omega⟩ else Fin.last (2*p+3)

theorem pin_eq (p : ℕ) (i : Fin (p+1+2)) :
    pin p i.val = PulseSlot.Signed.addresses p i := by
  cases i using Fin.addCases (m:=p+1) (n:=2) with
  | left j =>
    rw [PulseSlot.Signed.addresses,Fin.append_left,Fin.val_castAdd,pin,dif_pos j.isLt]
  | right j =>
    rw [PulseSlot.Signed.addresses,Fin.append_right,Fin.val_natAdd,pin,dif_neg (by omega)]

theorem pin_fast {p i : ℕ → ℕ} (hp : Fast p) (hi : Fast i) :
    Fast (fun z => (pin (p z) (i z)).val) := by
  have he (a b : ℕ) : (pin a b).val = if b < a+1 then b else 2*a+3 := by
    unfold pin
    split <;> rfl
  simp only [he]
  exact A2TM.choose (nat_lt.comp (hi.pair (fadd hp (fast_const 1)))) hi
    (fadd (fmul (fast_const 2) hp) (fast_const 3))

def retained (A C a : ℝ) (dual : Bool) (x : Input) (i : Fin (Tape.work A C a dual x)) :
    Fin (Timed.clock A C x) :=
  pin (Timed.precision A C x)
    (All.digit (Tape.outer A a) a dual (Tape.request x) (i.val/(Tape.depth A a x+2)))

theorem work_pos (A C a : ℝ) (dual : Bool) (x : Input) : 1 ≤ Tape.work A C a dual x :=
  Nat.mul_pos (All.cells_pos A C (Tape.outer A a) a dual (Tape.request x)) (Nat.succ_pos _)

theorem width_fast (A C a : ℝ) (dual : Bool) : Fast (Tape.width A C a dual) :=
  fadd (Timed.clock_fast A C) (fadd (Opening.fast_width a) (Tape.work_fast A C a dual))

theorem depth_fast (A a : ℝ) : Fast (Tape.depth A a) :=
  fmul (fast_const (PulseAddress.slope (Tape.inner A) a)) (All.L_fast.comp Tape.request_fast)

def width (A C a : ℝ) (dual : Bool) (x : Input) :=
  Tape.width A C a dual x + Tape.work A C a dual x

def gates (A C a : ℝ) (dual : Bool) (x : Input) : Circuit (width A C a dual x) :=
  select (Opening.width a x) (work_pos A C a dual x) (retained A C a dual x)

theorem hs (A C a : ℝ) (dual : Bool) (z : ℕ) : 1 ≤ Tape.work A C a dual (parse z) :=
  work_pos A C a dual (parse z)

def c (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  control (Opening.width a (parse z)) (retained A C a dual (parse z))
def r (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  source (Timed.clock A C (parse z)) (Opening.width a (parse z)) (Tape.work A C a dual (parse z))

theorem control_at {m n p : ℕ} (j : Fin n → Fin p) (i : Fin n) :
    (control m j i).val = (j i).val := rfl

theorem fast_c (A C a : ℝ) (dual : Bool) :
    Fast (addr (hs A C a dual) (c A C a dual)) := by
  have hp := parse_fast.comp TMPair.unpair.fst
  have hi := SignalCopy.loc_fast (hs A C a dual) ((Tape.work_fast A C a dual).comp parse_fast)
  have hτ := fadd ((depth_fast A a).comp hp) (fast_const 2)
  have hu := (All.stride_fast (Tape.outer A a) a dual).comp (Tape.request_fast.comp hp)
  unfold addr c
  simp only [control_at]
  unfold retained All.digit
  exact pin_fast ((Timed.precision_fast A C).comp hp) (fdiv (fdiv hi hτ) hu)

theorem fast_r (A C a : ℝ) (dual : Bool) :
    Fast (addr (hs A C a dual) (r A C a dual)) := by
  have hp := parse_fast.comp TMPair.unpair.fst
  have hi := SignalCopy.loc_fast (hs A C a dual) ((Tape.work_fast A C a dual).comp parse_fast)
  exact fadd ((Timed.clock_fast A C).comp hp) (fadd ((Opening.fast_width a).comp hp) hi)

theorem parse_uniform (A C a : ℝ) (dual : Bool) :
    Generation.Uniform SmallEraseTM.parameters (fun z => width A C a dual (parse z))
      (fun z => gates A C a dual (parse z)) :=
  uniform (hs A C a dual) (c:=c A C a dual) (r:=r A C a dual)
    (fun _ => distinct _ _) ((Tape.work_fast A C a dual).comp parse_fast)
    ((width_fast A C a dual).comp parse_fast) (fast_c A C a dual) (fast_r A C a dual)

theorem gates_uniform (A C a : ℝ) (dual : Bool) :
    Generation.Uniform parameters (width A C a dual) (gates A C a dual) := by
  have hu := uniform_pullback (parse_uniform A C a dual) key parameters id
    EffectiveLibraryScan.poly_id (by
      intro x p
      rw [parameters,Printer.request,SmallEraseTM.query_eq]
      rfl)
  refine change_width hu ?_ ?_
  · intro x
    exact congrArg (width A C a dual) (parse_key x)
  · intro x
    rw [parse_key]

theorem gates_length (A C a : ℝ) (dual : Bool) (x : Input) :
    (gates A C a dual x).length = Tape.work A C a dual x * 5 :=
  length (work_pos A C a dual x) (distinct (Opening.width a x) (retained A C a dual x))

end FourierSchur.OriginalAlphabet.Select

end
end

-- Pulse Slot Gate Rotate Pulse
section

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseRotate.Printed
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge
open scoped Classical InnerProductSpace

open PulseCompact (gridBits defect)
open PulseSparsePlace (rowWidth Controls localCost)
open PulseSlot (Header header)
open HaarDynamics (PulseChoice)
variable {p m k l K κ τ M N B u t T : ℕ}

theorem stages (hs : K < 2^p) (hK : 0 < K) (ht : 0 < t) (hk : k ≤ K) (hl : l ≤ K)
    (hT : 0 < T) (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) {P : Circuit (gridBits 1 1 (2*u))} (hp : Gaussian u P)
    (dual : Bool) (y : PulseChoice) (s : BitVec (τ+2)) :
    Compiled (t*K) K (stage p K f g U V P dual y s) (K*perStep p K t T u τ U.length V.length) := by
  rw [stage]
  split
  · apply (PulseSparseBridge.Printed.compiled_second hs hK ht hk hl hT _ _ dual y s).mono
    rw [rotated_length]
    exact Nat.mul_le_mul_left K (Nat.add_le_add_left (PulseSparsePlace.rate_mono _ _ _ _ _ _
      (Nat.add_le_add (Nat.mul_le_mul_left 2 (hp.length _ _ _ _ _)) (le_max_right _ _))) _)
  · apply (PulseSparseBridge.Printed.compiled_first hs hK ht hk hl hT _ _ dual y s).mono
    rw [rotated_length]
    exact Nat.mul_le_mul_left K (Nat.add_le_add_left (PulseSparsePlace.rate_mono _ _ _ _ _ _
      (Nat.add_le_add (Nat.mul_le_mul_left 2 (hp.length _ _ _ _ _)) (le_max_left _ _))) _)

end FourierSchur.PulseSparseRotate.Printed

end
end

-- Original Alphabet Select Words
section

/-! # Each disabled pulse receives the signed zero word

The positive digits and both occurrences of the sign are read from
their physical addresses. The inactive local times have zero error. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.OriginalAlphabet.Select
open Model EffectiveLibraryBits Retained
open GridPrinter.Request (Input)
open PulseAddress.Bank
open PulseCompact (clockWord clock)
open GridTensorCore (read read_at)
variable {A C a : ℝ} {dual : Bool} {x : Input}

def take (A C a : ℝ) (dual : Bool) (x : Input) (t : Bits (Timed.clock A C x))
    (s : Fin (Tape.index A C a dual x) → ℝ) (i : Fin (Tape.index A C a dual x)) :=
  if t (pin (Timed.precision A C x)
    (All.digit (Tape.outer A a) a dual (Tape.request x) i.val)) then s i else 0

theorem bit_zero (τ : ℕ) (b : Fin (τ+2)) :
    BitCircuit.code (clockWord τ 0) b = false := by
  change (clockWord τ 0).getLsbD b.val = false
  simp [clockWord]

theorem rows_div {n w : ℕ} (i : Fin n) (b : Fin w) :
    (Hot.rows n w ⟨i,b⟩).val / w = i.val := by
  change (b.val+w*i.val)/w = _
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt b.isLt),Nat.div_eq_of_lt b.isLt,zero_add]

theorem enabled_words (A C a : ℝ) (dual : Bool) (x : Input) (t : Bits (Timed.clock A C x))
    (s : Fin (Tape.index A C a dual x) → ℝ) :
    enabled (retained A C a dual x) t (words (Tape.depth A a x) s) =
      words (Tape.depth A a x) (take A C a dual x t s) := by
  apply (read (Hot.rows (Tape.index A C a dual x) (Tape.depth A a x+2))).injective
  funext i b
  erw [read_at,read_at,enabled,retained,rows_div,read_words,read_words,take]
  split
  · simp_all only [Bool.true_and]
  · simp_all only [Bool.false_and,bit_zero,Bool.not_eq_true]

theorem taken (A C a : ℝ) (dual : Bool) (x : Input) (t : Bits (Timed.clock A C x))
    (s : Fin (Tape.index A C a dual x) → ℝ)
    (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)))
    (i : Fin (PulseAddress.total (All.L (Tape.request x)))) :
    take A C a dual x t s (All.address h u i) =
      if t (pin (Timed.precision A C x) h.val) then s (All.address h u i) else 0 := by
  unfold take
  erw [(All.unpack h u i).1]

theorem sync_pin (A C : ℝ) {k l L d j : ℕ} (hL : 1 ≤ L)
    (h : Fin (All.digits A C (Tape.request (k,l,L,d,j)))) :
    ∃ i : Fin (Timed.precision A C (k,l,L,d,j)+1+2), i.val = h.val ∧
      pin (Timed.precision A C (k,l,L,d,j)) h.val =
        PulseSlot.Signed.addresses (Timed.precision A C (k,l,L,d,j)) i := by
  have hh : h.val < All.p A C (Tape.request (k,l,L,d,j))+1+2 := h.isLt
  rw [Tape.sync A C hL] at hh
  exact ⟨⟨h.val,hh⟩,rfl,pin_eq (Timed.precision A C (k,l,L,d,j)) ⟨h.val,hh⟩⟩

end FourierSchur.OriginalAlphabet.Select

end
end

-- Original Alphabet Select Load
section

/-! # A single generated forward and reverse loader for the signed query

The original clean work space is extended by exactly one extra time tape.
Each controlled read uses a five-gate Toffoli decomposition. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.OriginalAlphabet.Select
open Model Control Retained
open GridPrinter.Request (Input parameters)
open ShuffleLift (slot slot_run)
open NandCompiler (ket zeros)
open PulseAddress.Bank
variable {A C a : ℝ} {dual flip : Bool} {n p m : ℕ}

theorem together_slot (F : Circuit m) (Q : Circuit n) (t : Bits p) (v y : Space m) (u : Space n)
    (hf : run F v = y) (hu : run Q (ket (zeros n)) = u) :
    run (Tape.together p F Q) (slot (front p (m+n)) t (ReachPad (Nat.le_add_right m n) v)) =
      slot (front p (m+n)) t (Tape.attach y u) := by
  rw [Tape.together,run_append,slot_run,slot_run,PulseGrid.extend_action,hf,Tape.run_load y Q hu]

def load (A C a : ℝ) (dual flip : Bool) (Q : Tape.Loader A C a dual) (x : Input) :
    Circuit (width A C a dual x) :=
  List.append (α:=Gate (width A C a dual x))
    (Timed.extend (Tape.work A C a dual) (Tape.gates A C a dual flip Q) x) (gates A C a dual x)

theorem load_uniform (flip : Bool) {Q : Tape.Loader A C a dual}
    (hQ : Generation.Uniform parameters _ Q) :
    Generation.Uniform parameters _ (load A C a dual flip Q) :=
  TMAdjoint.uniform_append (Timed.extend_uniform (Tape.work_fast A C a dual)
    (width_fast A C a dual) (Tape.uniform flip hQ)) (gates_uniform A C a dual)

def budget (A C a : ℝ) (dual flip : Bool) (x : Input) :=
  Tape.budget A C a dual flip x + 10*Tape.work A C a dual x

theorem cost (flip : Bool) (x : Input) (hl : 240 ≤ x.2.2.1) (Q : Tape.Loader A C a dual)
    (he : Tape.Runs A C a dual x (Q x)) :
    (load A C a dual flip Q x).length + (dagger (load A C a dual flip Q x)).length ≤
      budget A C a dual flip x := by
  have h := Tape.cost_total flip x hl Q he
  rw [dagger_cost] at h
  erw [dagger_cost,budget,load,List.length_append,Timed.extend]
  erw [PulseGrid.extend_length,gates_length]
  omega

def result (A C a : ℝ) (dual : Bool) (x : Input) (t : Bits (Timed.clock A C x))
    (s : Fin (Tape.index A C a dual x) → ℝ) (y : Space (Opening.width a x)) :=
  slot (flat (Tape.width A C a dual x) (Tape.work A C a dual x))
    (words (Tape.depth A a x) (take A C a dual x t s))
    (prepared t (words (Tape.depth A a x) s) y)

theorem load_run (Q : Tape.Loader A C a dual) (x : Input)
    (v y : Space (Opening.width a x)) (s : Fin (Tape.index A C a dual x) → ℝ)
    (hv : run (RawShuffle.program a dual flip x) v = y)
    (hs : run (Q x) (blank (Tape.index A C a dual x) (Tape.depth A a x)) =
      loaded (Tape.index A C a dual x) (Tape.depth A a x) s)
    (t : Bits (Timed.clock A C x)) :
    let n := Tape.work A C a dual x
    let m := Opening.width a x
    let F := front (Timed.clock A C x) (m+n)
    run (load A C a dual flip Q x) (clean _ n (slot F t (ReachPad (Nat.le_add_right m n) v))) =
      result A C a dual x t s y := by
  intro n m F
  rw [Tape.clean_blank,loaded_ket] at hs
  have ht := together_slot (RawShuffle.program a dual flip x) (Q x) t v y _ hv hs
  erw [attach_ket] at ht
  erw [load,run_append,Timed.extend,← ReachPad_add]
  erw [PulseGrid.extend_action,Tape.gates,ht,ReachPad_add]
  have he := select_run (work_pos A C a dual x) (retained A C a dual x) t
    (words (Tape.depth A a x) s) y
  erw [active,enabled_words] at he
  exact he

end FourierSchur.OriginalAlphabet.Select

end
end

-- Original Alphabet Select Tensor
section

/-! # Selected local clocks drive the physical tensor

The inactive branch is compared directly to the zero-duration operation.
The same estimates as for an active branch hold uniformly in the time bits. -/
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Select
open DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open Model HaarDynamics HaarPulse PulseCoordinate PulseCompact Retained
open GridPrinter.Request (Input)
open PulseAddress.Bank
open scoped Classical Matrix Matrix.Norms.L2Operator
variable {A C a : ℝ} {dual : Bool} {x : Input}

def Controls (A C a : ℝ) (dual : Bool) (x : Input)
    (s : Fin (Tape.index A C a dual x) → ℝ) : Prop :=
  ∀ (t : Bits (Timed.clock A C x))
    (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)))
    (i : Fin (PulseAddress.total (All.L (Tape.request x)))),
    let z := take A C a dual x t s (All.address h u i)
    let τ := Tape.depth A a x
    let v := if t (pin (Timed.precision A C x) h.val)
      then All.targetTime (Tape.inner A) a h u i.val else 0
    |z| ≤ 1 ∧ clock τ z = z ∧ |z-v| ≤ ((2:ℝ)^τ)⁻¹ ∧
    ∀ (g r b n q : ℕ) (op : PulseChoice → Pulse g r) (j : Fin g) (y : Point g r),
      let P := op (PulseGrid.traceLabels (All.L (Tape.request x)) dual (All.angle h u) i.val)
      n ≤ b^2 → y ∉ bad P (q/2) → ∀ w : V n (2*r),
        ‖applyTensor n P j (clock τ z) y w - applyTensor n P j v y w‖ ≤
          ‖w‖ * ((b:ℝ)^2 * (((2:ℝ)^τ)⁻¹ * (q/2)))

theorem zero_clock (τ : ℕ) : clock τ 0 = 0 := by simp [clock,clockWord]

theorem controls {s : Fin (Tape.index A C a dual x) → ℝ}
    (hs : All.Reads A C (Tape.outer A a) (Tape.inner A) a dual (Tape.request x) s) :
    Controls A C a dual x s := by
  intro t h u i z τ v
  have ht : |z| ≤ 1 ∧ clock τ z = z ∧ |z-v| ≤ ((2:ℝ)^τ)⁻¹ := by
    obtain ⟨h₁,h₂,h₃,_⟩ := hs h u i
    simp only [z,taken,v]
    split
    · exact ⟨h₁,h₂,h₃⟩
    · rw [zero_clock,sub_self,abs_zero]
      exact ⟨zero_le_one,rfl,by positivity⟩
  refine ⟨ht.1,ht.2.1,ht.2.2,?_⟩
  intro g r b n q op j y P hn hz w
  rw [ht.2.1]
  exact PulseAddress.Clock.tensor_bound P j y ht.2.2 hn hz w

end FourierSchur.OriginalAlphabet.Select

end
end

-- Original Alphabet Select Result
section

/-! # Actual physical controls for every signed-time digit of the original words

The printer is independent of the time, amplitude vector, represented
state and reference system. It receives just k,l,L,D,j and precision.
The gate count includes both directions of every auxiliary computation. -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Select
open Model Control Retained
open GridPrinter.Request (Input parameters)
open ShuffleLift (slot)
open PulseAddress.Bank
open PaddedPhysical (countPower)
open HaarFinalParam (bits)
variable {k l L d j : ℕ} {A C a : ℝ} {dual flip : Bool}

def start (A C a : ℝ) (dual : Bool) (hj : j ≤ d)
    (t : Bits (Timed.clock A C (k,l,L,d,j))) (v : State k l j d) :
    Space (width A C a dual (k,l,L,d,j)) :=
  let x := (k,l,L,d,j)
  let e : 2^bits L countPower d = 2^bits L countPower d := rfl
  let E := front (Timed.clock A C x) (Opening.width a x + Tape.work A C a dual x)
  let hw := RawShuffle.room k l e (hj.trans (RawShuffle.space_ready e))
    (Nat.le_add_right _ (Opening.seed a x))
  let init := ReachPad (Nat.le_add_right (Opening.width a x) (Tape.work A C a dual x))
    (ReachPad hw (Timed.initial v))
  clean _ (Tape.work A C a dual x) (slot E t init)

def output (A C a : ℝ) (dual flip : Bool) (hL : 240 ≤ L) (hj : j ≤ d)
    (s : Fin (Tape.index A C a dual (k,l,L,d,j)) → ℝ)
    (t : Bits (Timed.clock A C (k,l,L,d,j))) (v : State k l j d) :
    Space (width A C a dual (k,l,L,d,j)) :=
  let e : 2^bits L countPower d = 2^bits L countPower d := rfl
  result A C a dual (k,l,L,d,j) t s (Timed.encoded e hL hj a dual flip v)

theorem single (Q : Tape.Loader A C a dual) (hL : 240 ≤ L) (hj : j ≤ d) (flip : Bool)
    (he : Tape.Runs A C a dual (k,l,L,d,j) (Q (k,l,L,d,j))) :
    let x := (k,l,L,d,j)
    ∃ s : Fin (Tape.index A C a dual x) → ℝ, Controls A C a dual x s ∧
    ∀ (t : Bits (Timed.clock A C x)) (v : State k l j d),
      run (load A C a dual flip Q x) (start A C a dual hj t v) =
        output A C a dual flip hL hj s t v := by
  intro x
  let e : 2^bits L countPower d = 2^bits L countPower d := rfl
  obtain ⟨s,hs,hf,_⟩ := he.2
  refine ⟨s,controls hs,fun t v => ?_⟩
  let hw := RawShuffle.room k l e (hj.trans (RawShuffle.space_ready e))
    (Nat.le_add_right _ (Opening.seed a x))
  let init := ReachPad hw (Timed.initial v)
  let dest := Timed.encoded e hL hj a dual flip v
  have hv : run (RawShuffle.program a dual flip x) init = dest :=
    (RawShuffle.prepare_reset e hL hj a dual flip v).1
  exact load_run (flip:=flip) Q x init dest s hv hf t

def Implements (A C a : ℝ) (dual flip : Bool) (k l : ℕ) (hL : 240 ≤ L) (hj : j ≤ d)
    (V : Circuit (width A C a dual (k,l,L,d,j))) : Prop :=
  let x := (k,l,L,d,j)
  V.length + (dagger V).length ≤ budget A C a dual flip x ∧
  ∃ s : Fin (Tape.index A C a dual x) → ℝ, Controls A C a dual x s ∧
  ∀ (I : Type) [Fintype I] (t : I → Bits (Timed.clock A C x))
    (v : I → State k l j d) (μ : I → ℂ),
    let ψ := ∑ i, μ i • start A C a dual hj (t i) (v i)
    let φ := ∑ i, μ i • output A C a dual flip hL hj s (t i) (v i)
    run V ψ = φ ∧ run (dagger V) φ = ψ

theorem linear {n : ℕ} {I : Type} [Fintype I] (V : Circuit n) (f g : I → Space n)
    (μ : I → ℂ) (h : ∀ i, run V (f i) = g i) :
    run V (∑ i, μ i • f i) = ∑ i, μ i • g i ∧
    run (dagger V) (∑ i, μ i • g i) = ∑ i, μ i • f i := by
  have hh : run V (∑ i, μ i • f i) = ∑ i, μ i • g i := by simp only [map_sum,map_smul,h]
  exact ⟨hh,by rw [run_dagger,← hh,LinearIsometryEquiv.symm_apply_apply]⟩

theorem generated (A C a : ℝ) (dual flip : Bool) :
    ∃ V : ∀ x, Circuit (width A C a dual x), Generation.Uniform parameters _ V ∧
      Generation.Uniform parameters _ (fun x => dagger (V x)) ∧
      ∀ (k l L d j : ℕ) (hL : 240 ≤ L) (_hd : 1 ≤ d) (hj : j ≤ d),
        Implements A C a dual flip k l hL hj (V (k,l,L,d,j)) := by
  obtain ⟨Q,hQ,he⟩ := Tape.loaded A C a dual
  have hu := load_uniform flip hQ
  refine ⟨_,hu,TMAdjoint.uniform_dagger hu,?_⟩
  intro k l L d j hl hd hj
  let x := (k,l,L,d,j)
  have hw := he x hl hd
  obtain ⟨s,hs,hr⟩ := single Q hl hj flip hw
  refine ⟨cost flip x hl Q hw,s,hs,?_⟩
  intro I _ t v μ ψ φ
  exact linear (load A C a dual flip Q x)
    (fun i => start A C a dual hj (t i) (v i))
    (fun i => output A C a dual flip hl hj s (t i) (v i)) μ (fun i => hr (t i) (v i))

end FourierSchur.OriginalAlphabet.Select

end
end

-- Original Alphabet Commands
section

/-! # The static physical commands of the original-alphabet evolution

Each pulse has six Boolean wires. Four go to the digital Header, one
specifies the grid basis, and one requests the outer parity conjugation.
The last bit is always zero on the swap path. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Commands
open Model EffectiveLibraryBits
open SmallEraseTM (parameters)
open SmallUniform (bitNot)
open PulseAddress
open Clock (circuit digit rows)
open HaarDynamics (PulseChoice)
open NandCompiler (ket zeros)
variable {n : ℕ}

theorem digit_eq (i : Fin n) (b : Bool) : digit i b = [bitNot i] ++ Field.write i (!b) := by
  cases b <;> rfl

theorem digit_uniform (i : Fin n) {b : ℕ → Bool} (hb : Fast b) :
    Generation.Uniform parameters (fun _ => n) (fun z => digit i (b z)) := by
  have he : (fun z => digit i (b z)) = fun z => [bitNot i] ++ Field.write i (!(b z)) :=
    funext fun z => digit_eq i (b z)
  rw [he]
  exact TMAdjoint.uniform_append
    (SmallUniform.uniform_not (i:=fun _ => i) (fast_const n) (fast_const i.val))
    (Field.write_uniform (i:=fun _ => i) (fast_const n) (flip_fast hb) (fast_const i.val))

theorem rows_uniform {v : ℕ → Bits n} (hv : ∀ i, Fast (fun z => v z i))
    (l : List (Fin n)) (hl : l ≠ []) :
    Generation.Uniform parameters (fun _ => n) (fun z => rows (v z) l) := by
  induction l with
  | nil => exact False.elim (hl rfl)
  | cons i l ih =>
    by_cases h : l = []
    · subst l
      simp only [rows,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact digit_uniform i (hv i)
    exact TMAdjoint.uniform_append (digit_uniform i (hv i)) (ih h)

def flags (dual : Bool) (q : PulseChoice) (parity : Bool) : Bits 6 :=
  ![q.1,dual,q.2.1,q.2.2.2,q.2.2.1,parity]

theorem flags_fast (dual : Bool) {q : ℕ → PulseChoice} {parity : ℕ → Bool}
    (hq : Fast q) (hp : Fast parity) (i : Fin 6) :
    Fast (fun z => flags dual (q z) (parity z) i) := by
  fin_cases i
  · exact hq.fst
  · exact fast_const dual
  · exact hq.snd.fst
  · exact hq.snd.snd.snd
  · exact hq.snd.snd.fst
  · exact hp

theorem flags_uniform (dual : Bool) {q : ℕ → PulseChoice} {parity : ℕ → Bool}
    (hq : Fast q) (hp : Fast parity) :
    Generation.Uniform parameters (fun _ => 6)
      (fun z => circuit (flags dual (q z) (parity z))) :=
  rows_uniform (flags_fast dual hq hp) (List.finRange 6) (by decide)

def header {τ : ℕ} (f : Bits 6) (v : BitVec (τ+2)) : PulseSlot.Header τ :=
  (f 0,f 1,f 2,f 3,v)

theorem signal {τ : ℕ} (dual : Bool) (q : PulseChoice) (parity : Bool) (v : BitVec (τ+2)) :
    header (flags dual q parity) v = PulseSlot.header dual q v ∧
    flags dual q parity 4 = q.2.2.1 ∧ flags dual q parity 5 = parity := ⟨rfl,rfl,rfl⟩

end FourierSchur.OriginalAlphabet.Commands

end
end

-- Original Alphabet Commands Bank
section

/-! # One generated Boolean command array for every nested pulse -/
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 980000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Commands
open Model EffectiveLibraryBits PulseAddress
open SmallEraseTM (parameters)
open GridTensorCore (read state)
open NandCompiler (ket zeros)
open HaarDynamics (PulseChoice)
open PulseAddress.Bank
variable {A C R a : ℝ} {dual : Bool} {x : ℕ}

def mode (R a : ℝ) (dual : Bool) (x i : ℕ) :=
  choice (All.L x) (All.slot R a dual x i % total (All.L x))

def switch (R a : ℝ) (dual : Bool) (x i : ℕ) :=
  if dual then Outer.switch (All.L x) (All.slot R a dual x i / total (All.L x)) else false

def entry (R a : ℝ) (dual : Bool) (x i : ℕ) :=
  flags dual (mode R a dual x i) (switch R a dual x i)

theorem exact_entry (h : Fin (All.digits A C x)) (u : Fin (All.outer R a dual x))
    (i : Fin (total (All.L x))) :
    entry R a dual x (All.address h u i).val =
      flags dual (PulseGrid.traceLabels (All.L x) dual (All.angle h u) i.val)
        (if dual then Outer.switch (All.L x) u.val else false) := by
  rw [entry,mode,switch,(All.unpack h u i).2,All.block_div _ i.isLt,
    Nat.mul_add_mod_of_lt i.isLt,trace_choice dual _ i.isLt]

theorem slot_fast (R a : ℝ) (dual : Bool) :
    Fast (fun z : ℕ => All.slot R a dual z.unpair.1 z.unpair.2) :=
  fmod TMPair.unpair.snd ((All.stride_fast R a dual).comp TMPair.unpair.fst)

theorem mode_fast (R a : ℝ) (dual : Bool) :
    Fast (fun z : ℕ => mode R a dual z.unpair.1 z.unpair.2) := by
  have h := All.L_fast.comp TMPair.unpair.fst
  unfold mode
  simpa only using fast_choice.comp (h.pair (fmod (slot_fast R a dual) (fast_total.comp h)))

theorem switch_fast (R a : ℝ) (dual : Bool) :
    Fast (fun z : ℕ => switch R a dual z.unpair.1 z.unpair.2) := by
  have h := All.L_fast.comp TMPair.unpair.fst
  cases dual
  · exact fast_const false
  · exact Outer.fast_switch h (fdiv (slot_fast R a true) (fast_total.comp h))

def width (A C R a : ℝ) (dual : Bool) (x : ℕ) := All.cells A C R a dual x * 6
def gates (A C R a : ℝ) (dual : Bool) :=
  Bank.circuit (All.cells A C R a dual)
    (W:=fun _ => 6) (fun x i => Clock.circuit (entry R a dual x i))

theorem uniform (A C R a : ℝ) (dual : Bool) :
    Generation.Uniform parameters (width A C R a dual) (gates A C R a dual) := by
  exact Bank.uniform (W:=fun _ => 6) (D:=fun x i => Clock.circuit (entry R a dual x i))
    (All.cells_pos A C R a dual) (All.cells_fast A C R a dual) (fast_const 6)
    (flags_uniform dual (mode_fast R a dual) (switch_fast R a dual))
    (fun x i => (by decide : 0 < 6).trans_le (Clock.length _).1)

theorem cost (A C R a : ℝ) (dual : Bool) (x : ℕ) :
    (gates A C R a dual x).length ≤ All.cells A C R a dual x * 12 :=
  (Bank.length_bank (m:=6) (n:=All.cells A C R a dual x) (l:=6) (u:=12)
    (fun i => Clock.circuit (entry R a dual x i.val)) (fun _ => Clock.length _)).2

def contents (A C R a : ℝ) (dual : Bool) (x : ℕ) : Bits (width A C R a dual x) :=
  (read (Hot.rows (All.cells A C R a dual x) 6)).symm
    (fun i => entry R a dual x i.val)

theorem read_at (A C R a : ℝ) (dual : Bool) (x : ℕ) (i : Fin (All.cells A C R a dual x)) :
    read (Hot.rows (All.cells A C R a dual x) 6) (contents A C R a dual x) i =
      entry R a dual x i.val := by
  rw [contents,Equiv.apply_symm_apply]

theorem ket_miss {n : ℕ} {x y : Bits n} (h : y ≠ x) : ket x y = 0 := by simp [ket,h]

theorem run_gates (A C R a : ℝ) (dual : Bool) (x : ℕ) :
    run (gates A C R a dual x) (ket (zeros (width A C R a dual x))) =
      ket (contents A C R a dual x) := by
  let n := All.cells A C R a dual x
  let L := Hot.rows n 6
  let f := fun i : Fin n => entry R a dual x i.val
  have hb : ket (zeros (width A C R a dual x)) = state L (fun _ => ket (zeros 6)) :=
    (GridTensor.state_zero L).symm
  have hh : (fun i : Fin n => run (Clock.circuit (f i)) (ket (zeros 6))) =
      fun i => ket (f i) := funext fun i => (Clock.prepare (f i)).1
  erw [hb]
  refine (Bank.run_bank (fun i => Clock.circuit (f i)) (fun _ => ket (zeros 6))).trans ?_
  rw [hh]
  apply PiLp.ext
  intro b
  rw [GridTensorCore.state_at]
  by_cases hb : b = contents A C R a dual x
  · subst b
    simp [read_at,f,n,ket]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ((read L).injective.ne hb)
  have he : read L (contents A C R a dual x) i = f i := read_at _ _ _ _ _ _ _
  rw [he] at hi
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (ket_miss hi)]
  exact (ket_miss hb).symm

end FourierSchur.OriginalAlphabet.Commands

end
end

-- Original Alphabet Commands TM
section

/-! # Joint uniform generation of the amplitudes, signed clocks and commands -/
set_option autoImplicit false
set_option maxHeartbeats 1020000
set_option maxRecDepth 4900
noncomputable section
namespace FourierSchur.OriginalAlphabet.Commands
open Model Model.Generation Control Retained EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter.Request (Input parse key parse_fast parse_key parameters)
open PulseAddress.Bank
open TMPlaceCore (fast_unsigned cat)
open NandCompiler (ket zeros)
open ShuffleLift (slot)
variable {A C a : ℝ} {dual : Bool}

def extra (A C a : ℝ) (dual : Bool) (x : Input) := Tape.index A C a dual x * 6
def size (A C a : ℝ) (dual : Bool) (x : Input) :=
  Select.width A C a dual x + extra A C a dual x
def stage (A C a : ℝ) (dual : Bool) (x : Input) : Circuit (extra A C a dual x) :=
  gates A C (Tape.outer A a) a dual (Tape.request x)
def staticBits (A C a : ℝ) (dual : Bool) (x : Input) : Bits (extra A C a dual x) :=
  contents A C (Tape.outer A a) a dual (Tape.request x)

theorem extra_fast (A C a : ℝ) (dual : Bool) : Fast (extra A C a dual) :=
  GridPrinter.fmul ((All.cells_fast A C (Tape.outer A a) a dual).comp Tape.request_fast)
    (fast_const 6)

theorem dynamic_fast (A C a : ℝ) (dual : Bool) : Fast (Select.width A C a dual) :=
  GridPrinter.fadd (Select.width_fast A C a dual) (Tape.work_fast A C a dual)

theorem stage_uniform (A C a : ℝ) (dual : Bool) :
    Generation.Uniform parameters _ (stage A C a dual) := by
  let f := fun s => unsigned (Tape.request (parse (TMParse.number s))) ++ TMParse.rest s
  have hf : Poly f := cat (fast_unsigned.comp (Tape.request_fast.comp
    (parse_fast.comp TMParse.number_fast))) TMParse.rest_fast
  refine uniform_pullback (uniform A C (Tape.outer A a) a dual) Tape.request parameters f hf ?_
  intro x p
  unfold f parameters
  rw [Printer.request,TMParse.number_unsigned,TMParse.rest_unsigned,SmallEraseTM.query_eq]
  exact congrArg (fun w => unsigned (Tape.request w) ++ unsigned p) (parse_key x)

def combine (A C a : ℝ) (dual : Bool) (V : ∀ x, Circuit (Select.width A C a dual x)) (x : Input) :
    Circuit (size A C a dual x) :=
  Timed.extend (extra A C a dual) V x ++
    Timed.beside (Select.width A C a dual) (stage A C a dual) x

theorem combined_uniform {V : ∀ x, Circuit (Select.width A C a dual x)}
    (hv : Generation.Uniform parameters _ V) :
    Generation.Uniform parameters _ (combine A C a dual V) :=
  TMAdjoint.uniform_append
    (Timed.extend_uniform (extra_fast A C a dual) (dynamic_fast A C a dual) hv)
    (Timed.beside_uniform (dynamic_fast A C a dual) (extra_fast A C a dual) (stage_uniform A C a dual))

theorem combined_cost (V : ∀ x, Circuit (Select.width A C a dual x)) (x : Input) :
    (combine A C a dual V x).length ≤ (V x).length + Tape.index A C a dual x*12 := by
  erw [combine,List.length_append,Timed.extend,Timed.beside,PulseGrid.extend_length,place_length]
  exact Nat.add_le_add_left (cost A C (Tape.outer A a) a dual (Tape.request x)) _

def endState (A C a : ℝ) (dual : Bool) (x : Input) :=
  slot (flat (Select.width A C a dual x) (extra A C a dual x)) (staticBits A C a dual x)

theorem combined_run (V : ∀ x, Circuit (Select.width A C a dual x)) (x : Input)
    {v w : Space (Select.width A C a dual x)} (h : run (V x) v = w) :
    run (combine A C a dual V x) (clean _ (extra A C a dual x) v) =
      endState A C a dual x w := by
  have hu : run (stage A C a dual x) (ket (zeros (extra A C a dual x))) =
      ket (staticBits A C a dual x) := run_gates _ _ _ _ _ _
  erw [combine,run_append,Timed.extend,Timed.beside,← ReachPad_add,PulseGrid.extend_action,h,
    Tape.run_load w _ hu,Select.attach_ket]
  rfl

end FourierSchur.OriginalAlphabet.Commands

end
end

-- Pulse Slot Gate Sample Boundary
section

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample.Printed
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (finish rowWidth)
open HaarDynamics (PulseChoice)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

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
    (fun i _ => PulseSparseRotate.Printed.stages hs hK ht hk hl hT f g U V hp dual (y i) (s i))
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

end FourierSchur.PulseSparseSample.Printed

end
end

-- Pulse Slot Gate Sample Schedule
section

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample.Printed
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
  · obtain ⟨J,e,C,hc,he⟩ := Printed.circuit hs hK ht hk hl hT f g U V hp dual y s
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

end FourierSchur.PulseSparseSample.Printed

end
end

-- Pulse Slot Gate Sample Trace
section

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample.Printed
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
  obtain ⟨J,e,Q,hq,hv⟩ := Printed.assemble.{ι} hs hK hk hl ht' f g U V hp dual y s (by omega)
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

end FourierSchur.PulseSparseSample.Printed

end
end

-- Pulse Slot Gate Sample Full
section

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample.Printed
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

open PulseGrid (quality quality_pos traceTimes traceLabels traceTimes_bound orbit_reference
  repetition repetition_length repeat_reference)
open PaddedPhysical (countPower smallPower orbit orbit_norm SetZero schedule_budget orbit_end)
set_option maxHeartbeats 1900000

theorem once (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hlg : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (he : Real.exp (quality A a countPower + 4*(a+1)) ≤ L)
    (hu : u = clockDepth a (quality A a countPower) L countPower)
    (hT : T = L^(degree countPower)) (dual : Bool) (y : ℝ)
    (ht : t = (PaddedPhysical.schedule L dual y).length)
    (σ : ℝ) (hσ : |σ| ≤ ((L:ℝ)^(smallPower A (a+1)))⁻¹)
    (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) (s : ℕ → BitVec (τ+2)) :
    ∃ J, ∃ e : width (Words p k l) ≤ J, ∃ Q : Circuit J,
      Q.length ≤ K*allPrice p K t T u τ U.length V.length ∧
      ∀ {I : Type ι} (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1),
        (letI : NeZero (2^p*1) := chosen_nonzero hg hr
         dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L)))) →
        (∀ i, SetZero (x i)) → HasSum (fun i => ‖x i‖^2) 1 →
        (∀ j < t, ReferenceError p K L countPower f g U V dual (traceLabels L dual y)
          (traceTimes L dual y σ) s dist x j ((2:ℝ)^p * Real.exp (-(quality A a countPower*L)))) →
        CoherentBound (fun i z => defect Q e (raw (rotatedData dual dist (x i) z))
          (raw (rotatedData dual dist (orbit dual y (x i) (σ^4)) z))) (2*Real.exp (-A*L)) := by
  subst t
  let t := (PaddedPhysical.schedule L dual y).length
  have hh : t ≤ cap L countPower := (schedule_budget hL dual y).1
  obtain ⟨J,e,Q,hq,hv⟩ := Printed.trace.{ι} hs hK hk hl hg hr hL ha hD hlg hC
    (quality_pos hA ha) he hu hT hh dual (traceLabels L dual y) (traceTimes L dual y σ)
    (fun i _ => traceTimes_bound hL hσ dual y i) f g U V s
  refine ⟨J,e,Q,hq,?_⟩
  intro I dist x hd hx hn hδ
  let w := fun i => orbit dual y (x i) (σ^4)
  have hw : HasSum (fun i => ‖w i‖^2) 1 := by simpa only [w,orbit_norm] using hn
  have hk' : k ≤ 2^p*1*1 := by omega
  have hl' : l ≤ 2^p*1*1 := by omega
  have hη := orbit_reference (k:=k) (l:=l) (A:=A) (2*u) false hg hr dual dist x hx hn
    hL ha hlg hD hC hd hk' hl' y σ hσ
  let δ := fun _ : ℕ => (2:ℝ)^p * Real.exp (-(quality A a countPower*L))
  have h₁ := hv dist x w δ (Real.exp (-A*L)) hd hn hw hδ hη
  exact ⟨h₁.1,h₁.2.trans (budget hg hr hL ha hD hA he hh (fun _ _ => le_rfl))⟩

end FourierSchur.PulseSparseSample.Printed

end
end

-- Pulse Sparse Sample Cost
section

/-! # Price of a stable row, including both copies of the read-only controls -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseGrid (quality quality_pos entryAllowance shiftAllowance)
open HaarFinalParam (degree)
open PaddedPhysical (countPower smallPower repetitions)
open PulseSlot (entry fullPrice Signals)
open PulseRoute (widthN)
open PulseSparsePlace (localCost wireRate packRate routeRate)
open scoped Real
variable {p k l t u K L T R b q n m : ℕ} {P a A : ℝ}
set_option maxHeartbeats 1800000

def rowPrice (K k t b u q : ℕ) (P : ℝ) :=
  fullPrice K (2^widthN (k+t*K)) 2 1 b (2*u) u + ⌈entry K 1 b q u P⌉₊ +
    2*width (Signals 1 (2*u) u)

def rowAllowance {X : Type} [CommSemiring X] (r : X) :=
  r*(100000*shiftAllowance r) + r*entryAllowance r + 2*(r+6+4*r)

theorem count_clog (hs : K < 2^p) (b : ℕ) :
    Nat.clog 2 (K+b^2+1) ≤ 1+p+b^2 := by
  apply Nat.clog_le_of_le_pow
  have ht : 1 ≤ 2^p := Nat.one_le_pow _ _ (by decide)
  have h : b^2+1 ≤ 2^(b^2) := Nat.lt_two_pow_self
  rw [pow_add,pow_add,pow_one]
  have h₁ := Nat.mul_le_mul_left (2*2^p) h
  have h₂ : b^2 ≤ 2*2^p*(b^2) := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_add, Nat.mul_one] at h₁
  omega

theorem row_bound (hs : K < 2^p) (hk : k ≤ K) (hb : 0 < b)
    (hR : 1+p+t+b^2 ≤ R) (hu : 2*u ≤ R) (q : ℕ) (P : ℝ) :
    rowPrice K k t b u q P ≤ rowAllowance R + (22*q)*⌈P⌉₊ := by
  have hK : Nat.clog 2 (K+b^2+1) ≤ R := (count_clog hs b).trans (by omega)
  have hw : Nat.clog 2 (2^widthN (k+t*K)) ≤ R :=
    (Nat.clog_le_of_le_pow (le_refl _)).trans ((PulseSparsePlace.count_bound hs hk t).trans (by omega))
  have h₂ : Nat.clog 2 2 ≤ R := (show Nat.clog 2 2 ≤ 1 from
    Nat.clog_le_of_le_pow (by decide)).trans (by omega)
  have hB : b^2 ≤ R := by omega
  have hp := (PulseGrid.row_bound hb (show 1 ≤ b from hb)
    (by positivity) (by decide) hK hw h₂ hu (by omega : u ≤ R) (by omega)).trans
    (Nat.mul_le_mul_right _ hB)
  have he := (PulseGrid.entry_free q hb (show 1 ≤ b from hb) hK (by omega : u ≤ R)
    (by omega)).trans (Nat.mul_le_mul_right _ hB)
  have hq := PulseSlot.entry_bound K 1 b q u P
  rw [rowPrice,PulseGrid.signal_width,rowAllowance,one_pow,one_mul]
  omega

def gaussianAllowance {X : Type} [CommSemiring X] (r : X) :=
  8*(3*1500^8*(r+3)^9) + 4*(r^2+3*r+2)

theorem gaussian_bound (hu : 2*u ≤ R) : localCost u ≤ gaussianAllowance R := by
  have hp : OriginalAlphabet.VacuumGrid.prepPrice u 1 1 ≤ 8*(3*1500^8*(u+3)^9) :=
    OriginalAlphabet.VacuumGrid.prep_dense (K:=1) (b:=0) (by decide) (by decide) (by decide) u
  unfold localCost gaussianAllowance
  refine Nat.add_le_add (hp.trans ?_) ?_ <;> gcongr <;> omega

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Gate Sample Trajectory
section

/-! Propagate the literal signed-register preparation through the sparse evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample.Printed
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

open PulseGrid (quality quality_pos traceTimes traceLabels traceTimes_bound orbit_reference
  repetition repetition_length repeat_reference)
open PaddedPhysical (countPower smallPower orbit orbit_norm SetZero schedule_budget orbit_end)
set_option maxHeartbeats 1900000

open PulseGrid (pairBits jointData)
open PaddedPhysical (blockHamiltonian repetitions)
open OriginalAlphabet (seededData)
open HaarTail (groupLoop_budget)

theorem finite_trajectory (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hlg : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (he : Real.exp (quality ((A+1)+1) a countPower + 4*(a+1)) ≤ L)
    (hu : u = clockDepth a (quality ((A+1)+1) a countPower) L countPower)
    (hT : T = L^(degree countPower)) (dual : Bool) (y : ℝ)
    (ht : t = (PaddedPhysical.schedule L dual y).length)
    (hD₁ : 1 ≤ D) (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D)
    (hsub : (2*(countPower+4+smallPower ((A+1)+1) (a+1)*4))^2 ≤ L)
    (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) (s : ℕ → BitVec (τ+2))
    (href : ∀ {I : Type ι} (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1),
      (letI : NeZero (2^p*1) := chosen_nonzero hg hr
       dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L)))) →
      HasSum (fun i => ‖x i‖^2) 1 →
      ∀ j < t, ReferenceError p K L countPower f g U V dual (traceLabels L dual y)
        (traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1) a))) s dist x j
          ((2:ℝ)^p * Real.exp (-(quality ((A+1)+1) a countPower*L)))) :
    finiteTrajectory.{ι} hg hr k l A C
      (repetitions L (A+1) a * (K*allPrice p K t T u τ U.length V.length)) dual y := by
  let n := repetitions L (A+1) a
  let σ := PaddedTime.scale y n
  have hgr : 2^p*1 = 2^bits L countPower D := by rw [hg,hr,Moments.group_partition]
  have hN := PaddedTime.fixed_subdivision hL hD₁ hgr (smallPower ((A+1)+1) (a+1))
  have hσ : |σ| ≤ ((L:ℝ)^(smallPower ((A+1)+1) (a+1)))⁻¹ := (hN.2 y hy).1
  obtain ⟨J,e,Q,hq,hv⟩ := Printed.once.{ι} hs hK hk hl hg hr hL ha hD hlg hC
    (show 0 < (A+1)+1 by linarith) he hu hT dual y ht σ hσ f g U V s
  refine ⟨J,e,repetition Q n,?_,?_⟩
  · rw [repetition_length]
    exact Nat.mul_le_mul_left _ hq
  intro I dist x hd hx hn Y
  have h₁ (w : I → States k l (2^p) 1) (hw : ∀ i, SetZero (w i))
      (hn' : HasSum (fun i => ‖w i‖^2) 1) :
      CoherentBound (fun i z => defect Q e (seedPair dual dist (w i) z)
        (seedPair dual dist (orbit dual y (w i) (σ^4)) z)) (2*Real.exp (-((A+1)+1)*L)) := by
    simp only [seedPair_eq]
    exact hv dist w hd hw hn' (href dist w hd hn')
  have h₂ := repeat_word (p:=p) (k:=k) (l:=l) dual dist Q e y n hN.1 x hx hn h₁
  exact ⟨h₂.1,h₂.2.trans (groupLoop_budget hL A a hsub)⟩

end FourierSchur.PulseSparseSample.Printed

end
end

-- Pulse Slot Sparse Price
section

/-! Explicit charge for the two protected sparse ports. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
set_option maxRecDepth 7100
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact PulseRoute
open PulseSparseSample (rowPrice allPrice)
open scoped Classical
variable {K k t u b N q : ℕ} {P : ℝ}

theorem sparse_price_mono (p K t T u τ : ℕ) {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d) :
    allPrice p K t T u τ a b ≤ allPrice p K t T u τ c d := by
  unfold allPrice PulseSparseSample.stepPrice PulseSparseRotate.perStep PulseSparseBridge.overhead
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.add_le_add_left
      (PulseSparsePlace.rate_mono _ _ _ _ _ _ (Nat.add_le_add_left (max_le_max ha hb) _)) _) _)) _

theorem sparse_port (k t : ℕ) (hr : 2*1 ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K 1 b (2*u) u ≤ N) (U : Circuit N)
    (hU : (U.length:ℝ) ≤ entry K 1 b q u P) :
    ∃ M, ∃ e : rowWidth k (t*K) b 0 (2*u) u ≤ M, ∃ V : Circuit M,
      V.length ≤ PulseSparseSample.rowPrice K k t b u q P ∧
      faithful (k:=k) (m:=t*K) (w:=0) hr hb hw U e V ∧ noCross e V := by
  obtain ⟨M,e,V,hv,hf,hn⟩ := stable_port k (t*K) hb hw U
  have hceil : U.length ≤ ⌈entry K 1 b q u P⌉₊ :=
    Nat.cast_le (α:=ℝ) |>.mp (hU.trans (Nat.le_ceil _))
  exact ⟨M,e,V,hv.trans (Nat.add_le_add_right (Nat.add_le_add_left hceil _) _),hf,hn⟩

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Rate
section

/-! # Factoring all layout and Gaussian costs from the controlled matrix calls -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseGrid (quality quality_pos entryAllowance shiftAllowance)
open HaarFinalParam (degree)
open PaddedPhysical (countPower smallPower repetitions)
open PulseSlot (entry fullPrice Signals)
open PulseRoute (widthN)
open PulseSparsePlace (localCost wireRate packRate routeRate)
open scoped Real
variable {p k l t u K L T R b q n m : ℕ} {P a A : ℝ}
set_option maxHeartbeats 1800000

def slotsAllowance {X : Type} [CommSemiring X] (r : X) := 1+4*(2+r)*r^2

def sortAllowance {X : Type} [CommSemiring X] (r : X) :=
  600000*(slotsAllowance r * (r+2+2*(1+r+slotsAllowance r)) * (1+r+slotsAllowance r)^2) +
    802000*(r+1)*((r+1+4*r+(1+r+r)) * (1+r+r)^2)

def wiresAllowance {X : Type} [CommSemiring X] (r : X) :=
  (r*(r+1) + (r+(1+r+r+1))) + r*(1+r+r+r)

def routeAllowance {X : Type} [CommSemiring X] (r : X) :=
  sortAllowance r + 3*(2*(r+8+(r+1)+wiresAllowance r) + r*(2*(r+2+4*r)+r+6))

def setupAllowance {X : Type} [CommSemiring X] (r : X) :=
  192*4 + 3*(r+7 + 2*(r*(r+1+4*r)+((r+1)+(r+1))))

def endAllowance {X : Type} [CommSemiring X] (r : X) :=
  192*2 + 3*(2*((r+1)+(r+1)) + r*(r+1+4*r))

def sparseGates {X : Type} [CommSemiring X] (r : X) :=
  2*endAllowance r + r*(2*(r+1) +
    (2*setupAllowance r +
      (2*routeAllowance r + r*(22*(2*gaussianAllowance r + rowAllowance r)))))

def sparseCalls {X : Type} [CommSemiring X] (r q : X) :=
  r*(r*(22*(22*q)))

theorem route_bound (hs : K < 2^p) (hR : 1+p+t+(2*T)^2 ≤ R)
    (hT : T ≤ R) (hu : 2*u ≤ R) :
    routeRate p (Nat.clog 2 K) t T (2*u) u ≤ routeAllowance R := by
  have hd : Nat.clog 2 K ≤ R := (Nat.clog_le_of_le_pow hs.le).trans (by omega)
  have hp : p ≤ R := by omega
  have ht : t ≤ R := by omega
  have hb : (2*T)^2 ≤ R := by omega
  have ho : PulseRoute.overhead t T ≤ slotsAllowance R := by
    unfold PulseRoute.overhead slotsAllowance
    gcongr
  have hv : wireRate p t ((2*T)^2) ≤ wiresAllowance R := by
    unfold wireRate wiresAllowance
    gcongr
  have ha : u ≤ R := by omega
  unfold routeRate PulseRoute.rate PulseRoute.poly PulseSparse.poly packRate
    routeAllowance sortAllowance
  gcongr

theorem ports_bound (hs : K < 2^p) (hk : k ≤ K) (hl : l ≤ K)
    (hR : 1+p+t+(2*T)^2 ≤ R) (hT : T ≤ R) (ht : 0 < T) (hu : 2*u ≤ R)
    (hm : m ≤ rowPrice K k t (2*T) u q P)
    (hn : n ≤ rowPrice K l t (2*T) u q P) :
    allPrice p K t T u u m n ≤ sparseGates R + sparseCalls R q * ⌈P⌉₊ := by
  have hp : p ≤ R := by omega
  have ht' : t ≤ R := by omega
  have hu' : u ≤ R := by omega
  have he : boundaryRate p t (2*u) ≤ endAllowance R := by
    unfold boundaryRate endAllowance
    gcongr
  have hst : setupRate p t (2*u) u ≤ setupAllowance R := by
    unfold setupRate setupAllowance
    gcongr
  have hr := route_bound hs hR hT hu
  have hc := gaussian_bound hu
  have hw := max_le (hm.trans (row_bound hs hk (by positivity) hR hu q P))
    (hn.trans (row_bound hs hl (by positivity) hR hu q P))
  have h : allPrice p K t T u u m n ≤ 2*endAllowance R + R*(2*(R+1) +
      (2*setupAllowance R +
       (2*routeAllowance R + R*(22*(2*gaussianAllowance R + (rowAllowance R + 22*q*⌈P⌉₊)))))) := by
    unfold allPrice stepPrice perStep overhead PulseSparsePlace.rate
    gcongr
  refine h.trans_eq ?_
  unfold sparseGates sparseCalls
  ring

end FourierSchur.PulseSparseSample

end
end

-- Pulse Sparse Sample Polynomial
section

/-! # Actual polynomials for sparse non-call gates, matrix-call weights and alphabet -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseGrid (quality quality_pos entryAllowance shiftAllowance)
open HaarFinalParam (degree)
open PaddedPhysical (countPower smallPower repetitions)
open PulseSlot (entry fullPrice Signals)
open PulseRoute (widthN)
open PulseSparsePlace (localCost wireRate packRate routeRate)
open scoped Real
variable {p k l t u K L T R b q n m : ℕ} {P a A : ℝ}
set_option maxHeartbeats 1800000

open Polynomial
open PulseGrid (wordAllowance loadAllowance evolutionReady size_parameters)
open HaarFinalParam (power bits)
open HaarDynamics (chosen_count)
open DigitalPulse (repeats)
variable {D c d : ℕ}

def envelope {X : Type} [CommSemiring X] (c d : ℕ) (x : X) :=
  1+x^2+x^c+x^d+(2*x^d)^2

def gateRule {X : Type} [CommSemiring X] (n c d : ℕ) (x : X) :=
  x^n * sparseGates (envelope c d x)

def callRule {X : Type} [CommSemiring X] (n c d : ℕ) (x : X) :=
  x^n * sparseCalls (envelope c d x) (2*x^d)

def weightRule {X : Type} [CommSemiring X] (n c d : ℕ) (x : X) :=
  callRule n c d x * (2*x^d)^2

def wordExponent (a A : ℝ) :=
  countPower+4+smallPower ((A+1)+1) (a+1)*4

def gatePolynomial (a A : ℝ) : Polynomial ℕ :=
  gateRule (wordExponent a A) countPower (HaarFinalParam.degree countPower) X

def callPolynomial (a A : ℝ) : Polynomial ℕ :=
  callRule (wordExponent a A) countPower (HaarFinalParam.degree countPower) X

def weightPolynomial (a A : ℝ) : Polynomial ℕ :=
  weightRule (wordExponent a A) countPower (HaarFinalParam.degree countPower) X

def alphabetRule {X : Type} [CommSemiring X] (d : ℕ) (x : X) := 2*x^d

def alphabetPolynomial : Polynomial ℕ := alphabetRule (HaarFinalParam.degree countPower) X

theorem eval_gate_rule (n c d L : ℕ) :
    (gateRule n c d (X : Polynomial ℕ)).eval L = gateRule n c d L := by
  simp only [gateRule,envelope,sparseGates,endAllowance,setupAllowance,
    routeAllowance,sortAllowance,slotsAllowance,wiresAllowance,gaussianAllowance,
    rowAllowance,entryAllowance,wordAllowance,loadAllowance,shiftAllowance,
    eval_add,eval_pow,eval_X,eval_mul,eval_one,eval_ofNat]

theorem eval_call_rule (n c d L : ℕ) :
    (callRule n c d (X : Polynomial ℕ)).eval L = callRule n c d L := by
  simp only [callRule,envelope,sparseCalls,
    eval_add,eval_pow,eval_X,eval_mul,eval_one,eval_ofNat]

theorem eval_weight_rule (n c d L : ℕ) :
    (weightRule n c d (X : Polynomial ℕ)).eval L =
      (callRule n c d (X : Polynomial ℕ)).eval L * (2*L^d)^2 := by
  simp only [weightRule,eval_pow,eval_mul,eval_ofNat,eval_X]

theorem eval_gate (a A : ℝ) (L : ℕ) :
    (gatePolynomial a A).eval L =
      gateRule (wordExponent a A) countPower (HaarFinalParam.degree countPower) L :=
  eval_gate_rule _ _ _ L

theorem eval_call (a A : ℝ) (L : ℕ) :
    (callPolynomial a A).eval L =
      callRule (wordExponent a A) countPower (HaarFinalParam.degree countPower) L :=
  eval_call_rule _ _ _ L

theorem eval_weight (a A : ℝ) (L : ℕ) :
    (weightPolynomial a A).eval L = (callPolynomial a A).eval L *
      (2*L^HaarFinalParam.degree countPower)^2 :=
  eval_weight_rule (wordExponent a A) countPower (HaarFinalParam.degree countPower) L

theorem eval_alphabet_rule (d L : ℕ) :
    (alphabetRule d (X : Polynomial ℕ)).eval L = alphabetRule d L := by
  simp only [alphabetRule,eval_pow,eval_mul,eval_ofNat,eval_X]

theorem eval_alphabet (L : ℕ) :
    alphabetPolynomial.eval L = alphabetRule (HaarFinalParam.degree countPower) L :=
  eval_alphabet_rule (HaarFinalParam.degree countPower) L

end FourierSchur.PulseSparseSample

end
end

-- Pulse Sparse Sample Ledger
section

/-! # Gate and weighted call ledger of the repeated sparse evolution -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseGrid (quality quality_pos entryAllowance shiftAllowance)
open HaarFinalParam (degree)
open PaddedPhysical (countPower smallPower repetitions)
open PulseSlot (entry fullPrice Signals)
open PulseRoute (widthN)
open PulseSparsePlace (localCost wireRate packRate routeRate)
open scoped Real
variable {p k l t u K L T R b q n m : ℕ} {P a A : ℝ}
set_option maxHeartbeats 1800000

open PulseGrid (evolutionReady size_parameters exact_repeats clockDepth)
open HaarFinalParam (power bits cap)
open DigitalPulse (repeats)
variable {D : ℕ}
set_option maxHeartbeats 2800000

theorem charge_mul {a b c d e f : ℕ} (h : a ≤ b+c*d) :
    e*(f*a) ≤ f*(e*b)+(f*(e*c))*d := by
  refine (Nat.mul_le_mul_left e (Nat.mul_le_mul_left f h)).trans_eq ?_
  ring

theorem charge
    (hs : K < 2^p) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (h : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK : (K:ℝ) ≤ Real.exp (a*L))
    (ht : t ≤ cap L countPower) (hT : T = L^degree countPower)
    (hu : u = clockDepth a (quality ((A+1)+1) a countPower) L countPower)
    (hq : q = repeats L (degree countPower))
    (hm : m ≤ rowPrice K k t (2*T) u q P)
    (hn : n ≤ rowPrice K l t (2*T) u q P) :
    let calls := K * (callPolynomial a A).eval L
    repetitions L (A+1) a * (K * allPrice p K t T u u m n) ≤
        K*(gatePolynomial a A).eval L + calls*⌈P⌉₊ ∧
      calls*(2*T)^2 ≤ K*(weightPolynomial a A).eval L ∧
      D*(2*T) ≤ max D K*alphabetPolynomial.eval L := by
  intro calls
  have hL := h.1
  have h₀ : 0 < L := by omega
  have hp : p = bits L countPower D := by
    apply Nat.pow_right_injective (by decide : (2:ℕ) ≤ 2)
    change 2^p = 2^bits L countPower D
    rw [← Nat.mul_one (2^p),hg,hr,Moments.group_partition]
  have hu' : 2*u ≤ L^2 := by
    rw [hu]
    exact (size_parameters ha hA h hD hK).2.2.2.2
  have hp' : p ≤ L^2 := hp.trans_le (size_parameters ha hA h hD hK).1
  rw [exact_repeats] at hq
  subst q T
  let R := envelope countPower (degree countPower) L
  have hR : 1+p+t+(2*L^degree countPower)^2 ≤ R := by
    unfold cap at ht
    unfold R envelope
    omega
  have hT' : L^degree countPower ≤ R := by unfold R envelope; omega
  have hU : 2*u ≤ R := by unfold R envelope; omega
  have h₁ := ports_bound hs hk hl hR hT' (pow_pos h₀ _) hU hm hn
  refine ⟨?_,?_,?_⟩
  · unfold calls
    rw [eval_gate,eval_call]
    exact charge_mul h₁
  · unfold calls
    rw [eval_weight,mul_assoc]
  · rw [eval_alphabet]
    exact Nat.mul_le_mul_right _ (le_max_left D K)

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Trajectory
section

/-! Sparse block evolution, with the actual protected row gates in both orientations.
The count includes the two changes of basis and the full physical gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 7200000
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

open PaddedPhysical (countPower smallPower repetitions schedule_budget)
open DigitalPulse SmallCycleControl
open PulseSparseSample (finiteTrajectory finite_trajectory gatePolynomial callPolynomial
  weightPolynomial alphabetPolynomial)
variable {a σ P : ℝ}

def sparsePrice (K L : ℕ) (a A P : ℝ) :=
  K*(gatePolynomial a A).eval L + (K*(callPolynomial a A).eval L)*⌈P⌉₊

theorem sparse_rows (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK' : (K:ℝ) ≤ Real.exp (a*L))
    (hC : 128*(a+1) ≤ C) (hD₁ : 1 ≤ D)
    (hu : u = clockDepth a (quality ((A+1)+1) a countPower) L countPower)
    (hw : totalWidth K 1 (capacity 1 L countPower) (2*u) u ≤ J) (W₀ : Circuit J)
    (hc : (W₀.length:ℝ) ≤ entry K 1 (capacity 1 L countPower) (repeats L (degree countPower)) u P)
    (ha₀ : achieved.{ι} hg hr (capacity_room 1 H.1 countPower) (capacity_two H.1 countPower) hw W₀
      (quality ((A+1)+1) a countPower) C) (dual : Bool) (y : ℝ)
    (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D) :
    PulseSparseSample.finiteTrajectory.{ι} hg hr k l A C (sparsePrice K L a A P) dual y := by
  let t := (PaddedPhysical.schedule L dual y).length
  let T := L^degree countPower
  let b := capacity 1 L countPower
  have hL := H.1
  have hh : t ≤ HaarFinalParam.cap L countPower := (schedule_budget hL dual y).1
  have hgr : 2^p*1 = 2^bits L countPower D := by rw [hg,hr,Moments.group_partition]
  let ρ := PaddedTime.scale y (repetitions L (A+1) a)
  have hρ : |ρ| ≤ ((L:ℝ)^(smallPower ((A+1)+1) (a+1)))⁻¹ :=
    ((PaddedTime.fixed_subdivision hL hD₁ hgr (smallPower ((A+1)+1) (a+1))).2 y hy).1
  let time := traceTimes L dual y ρ
  have ht : ∀ j, |time j| ≤ duration L countPower := traceTimes_bound hL hρ dual y
  have he : Real.exp (quality ((A+1)+1) a countPower + 4*(a+1)) ≤ L :=
    (Real.exp_le_exp.mpr (by linarith)).trans H.2.2.1
  have h₁ := capacity_room 1 hL countPower
  have h₂ := capacity_two (r:=1) hL countPower
  obtain ⟨M,f,U,hU,hf,hf'⟩ := sparse_port k t h₁ h₂ hw W₀ hc
  obtain ⟨N,g,V,hV,hg',hg''⟩ := sparse_port l t h₁ h₂ hw W₀ hc
  have hcost := (PulseSparseSample.charge (T:=T) (u:=u) (P:=P)
    hs hk hl hg hr ha hA H hD hK' hh rfl hu rfl hU hV).1
  refine PulseSparseSample.finite_mono (PulseSparseSample.finite_trajectory.{ι} (T:=T) (t:=t) (τ:=u)
    hs hK hk hl hg hr hL ha hD H.2.1 hC hA he hu rfl dual y rfl hD₁ hy H.2.2.2.2
    f g U V (fun j => clockWord u (time j)) ?_) hcost
  intro I dist x hd hx j hj
  exact sparse_reference (k:=k) (l:=l) (m:=t*K) (b:=b) (κ:=2*u) (τ:=u) (p:=p) (h:=j)
    (Nat.mul_pos (Nat.zero_lt_of_lt hj) hK) hk hl hg hr h₁ h₂ hw W₀ ha₀ f g U V hf hf' hg' hg''
    dual dist x (traceLabels L dual y) time hd (hj.le.trans hh) (by omega) (by omega)
    hx (fun i _ => ht i) ((ht j).trans (duration_range hL _).2)

end FourierSchur.PulseSlot

end
end

-- Pulse Sparse Sample Account
section

/-! # Weighted polynomial bill including the exact design walk, uncomputation and parity -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseGrid (quality quality_pos entryAllowance shiftAllowance)
open HaarFinalParam (degree)
open PaddedPhysical (countPower smallPower repetitions)
open PulseSlot (entry fullPrice Signals)
open PulseRoute (widthN)
open PulseSparsePlace (localCost wireRate packRate routeRate)
open scoped Real
variable {p k l t u K L T R b q n m : ℕ} {P a A : ℝ}
set_option maxHeartbeats 1800000

open PulseGrid (evolutionReady size_parameters exact_repeats clockDepth)
open HaarFinalParam (power bits cap)
open DigitalPulse (repeats)
variable {D : ℕ}
set_option maxHeartbeats 2800000
open OriginalAlphabet (seedPower bill bits_upper parity_bound)
open OriginalAlphabet.VacuumGrid (walkPrice)
open Polynomial hiding degree

def totalRule {X : Type} [CommSemiring X] (b s : ℕ) (g x : X) :=
  x^b * (2*((x^2+1)*(4*(x^2+1)^4)) + (2*(19*(x^s*x^3)) + g))

def totalGatePolynomial (a A : ℝ) : Polynomial ℕ :=
  totalRule (bill A a) (seedPower countPower) (gatePolynomial a (A+1+1+1)) X

def factorRule {X : Type} [CommSemiring X] (b : ℕ) (g x : X) := x^b*g

def totalCallPolynomial (a A : ℝ) : Polynomial ℕ :=
  factorRule (bill A a) (callPolynomial a (A+1+1+1)) X

def totalWeightPolynomial (a A : ℝ) : Polynomial ℕ :=
  factorRule (bill A a) (weightPolynomial a (A+1+1+1)) X

theorem eval_total_rule (b s L : ℕ) (g : Polynomial ℕ) :
    (totalRule b s g X).eval L = totalRule b s (g.eval L) L := by
  simp only [totalRule,eval_add,eval_mul,eval_pow,eval_one,eval_ofNat,eval_X]

theorem eval_factor_rule (b L : ℕ) (g : Polynomial ℕ) :
    (factorRule b g X).eval L = L^b*g.eval L := by rw [factorRule,eval_mul,eval_pow,eval_X]

theorem eval_total_gate (a A : ℝ) (L : ℕ) :
    (totalGatePolynomial a A).eval L =
      totalRule (bill A a) (seedPower countPower) ((gatePolynomial a (A+1+1+1)).eval L) L :=
  eval_total_rule _ _ _ _

theorem eval_total_call (a A : ℝ) (L : ℕ) :
    (totalCallPolynomial a A).eval L =
      L^bill A a * (callPolynomial a (A+1+1+1)).eval L :=
  eval_factor_rule (bill A a) L (callPolynomial a (A+1+1+1))

theorem eval_total_weight (a A : ℝ) (L : ℕ) :
    (totalWeightPolynomial a A).eval L =
      L^bill A a * (weightPolynomial a (A+1+1+1)).eval L :=
  eval_factor_rule (bill A a) L (weightPolynomial a (A+1+1+1))

theorem combine_prices {a b c d e f g y z : ℕ} (h₁ : a ≤ d*e) (h₂ : b ≤ d*f)
    (h₃ : c ≤ d*g+(d*y)*z) (m : ℕ) :
    m*(2*a + (2*b+c)) ≤ d*(m*(2*e+(2*f+g))) + (d*(m*y))*z := by
  refine (Nat.mul_le_mul_left m (Nat.add_le_add (Nat.mul_le_mul_left 2 h₁)
    (Nat.add_le_add (Nat.mul_le_mul_left 2 h₂) h₃))).trans_eq ?_
  ring

theorem specific_charge
    (hk : k ≤ K) (hl : l ≤ K) (hK : 1 ≤ K)
    (ha : (power countPower:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hL : 240 ≤ L) (hR : OriginalAlphabet.RationalPair.library.constant ≤ L)
    (ht : 80*(a+1)+1 ≤ L)
    (hm : m ≤ K*(gatePolynomial a (A+1+1+1)).eval L +
      (K*(callPolynomial a (A+1+1+1)).eval L)*⌈P⌉₊) :
    let calls := K*(totalCallPolynomial a A).eval L
    let b := 2*L^degree countPower
    specificPrice k l L D m a A ≤ K*(totalGatePolynomial a A).eval L + calls*⌈P⌉₊ ∧
      calls*b^2 ≤ K*(totalWeightPolynomial a A).eval L ∧
      D*b ≤ max D K*alphabetPolynomial.eval L := by
  intro calls b
  have hp := parity_bound hk (bits_upper hL ha ht hD)
  have hw := PulseGrid.walk_bound hk hl hK ha hD hL hR ht
  refine ⟨?_,?_,?_⟩
  · unfold calls
    rw [eval_total_gate,eval_total_call]
    exact combine_prices hp hw hm _
  · unfold calls b
    rw [eval_total_call,eval_total_weight,eval_weight,mul_assoc,mul_assoc]
  · rw [eval_alphabet]
    exact Nat.mul_le_mul_right _ (le_max_left D K)

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Play Sparse Trajectory
section

/-! Sparse evolution uses the emitted samples for every registered pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 7200000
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

open PulseSparseSample (comparison ReferenceError atStep)
open HaarFinalParam HaarQuadrature
universe ι
variable {L c D h J u : ℕ} {A C : ℝ}

open PaddedPhysical (countPower smallPower repetitions schedule_budget)
open DigitalPulse SmallCycleControl
open PulseSparseSample (finiteTrajectory finite_trajectory gatePolynomial callPolynomial
  weightPolynomial alphabetPolynomial)
variable {a σ P : ℝ}

theorem sparse_rows (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK' : (K:ℝ) ≤ Real.exp (a*L))
    (hC : 128*(a+1) ≤ C) (hD₁ : 1 ≤ D)
    (hu : u = clockDepth a (quality ((A+1)+1) a countPower) L countPower)
    (hw : totalWidth K 1 (capacity 1 L countPower) (2*u) u ≤ J) (W₀ : Circuit J)
    (hc : (W₀.length:ℝ) ≤ entry K 1 (capacity 1 L countPower) (repeats L (degree countPower)) u P)
    (ha₀ : PulseCompact.Program.achieved.{ι} hg hr (capacity_room 1 H.1 countPower) (capacity_two H.1 countPower) hw W₀
      (quality ((A+1)+1) a countPower) C) (dual : Bool) (y : ℝ)
    (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D)
    (sample : ℕ → ℝ) (hsample : ∀ j < (PaddedPhysical.schedule L dual y).length,
       PulseCompact.Program.Resolution u (sample j)
         (traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1) a)) j)) :
    PulseSparseSample.finiteTrajectory.{ι} hg hr k l A C (sparsePrice K L a A P) dual y := by
  let t := (PaddedPhysical.schedule L dual y).length
  let T := L^degree countPower
  let b := capacity 1 L countPower
  have hL := H.1
  have hh : t ≤ HaarFinalParam.cap L countPower := (schedule_budget hL dual y).1
  have hgr : 2^p*1 = 2^bits L countPower D := by rw [hg,hr,Moments.group_partition]
  let ρ := PaddedTime.scale y (repetitions L (A+1) a)
  have hρ : |ρ| ≤ ((L:ℝ)^(smallPower ((A+1)+1) (a+1)))⁻¹ :=
    ((PaddedTime.fixed_subdivision hL hD₁ hgr (smallPower ((A+1)+1) (a+1))).2 y hy).1
  let time := traceTimes L dual y ρ
  have ht : ∀ j, |time j| ≤ duration L countPower := traceTimes_bound hL hρ dual y
  have he : Real.exp (quality ((A+1)+1) a countPower + 4*(a+1)) ≤ L :=
    (Real.exp_le_exp.mpr (by linarith)).trans H.2.2.1
  have h₁ := capacity_room 1 hL countPower
  have h₂ := capacity_two (r:=1) hL countPower
  obtain ⟨M,f,U,hU,hf,hf'⟩ := sparse_port k t h₁ h₂ hw W₀ hc
  obtain ⟨N,g,V,hV,hg',hg''⟩ := sparse_port l t h₁ h₂ hw W₀ hc
  have hcost := (PulseSparseSample.charge (T:=T) (u:=u) (P:=P)
    hs hk hl hg hr ha hA H hD hK' hh rfl hu rfl hU hV).1
  refine PulseSparseSample.finite_mono (PulseSparseSample.Printed.finite_trajectory.{ι} (T:=T) (t:=t) (τ:=u)
    hs hK hk hl hg hr hL ha hD H.2.1 hC hA he hu rfl dual y rfl hD₁ hy H.2.2.2.2
    f g U V (fun j => clockWord u (sample j)) ?_) hcost
  intro I dist x hd hx j hj
  exact sparse_reference (k:=k) (l:=l) (m:=t*K) (b:=b) (κ:=2*u) (τ:=u) (p:=p) (h:=j)
    (Nat.mul_pos (Nat.zero_lt_of_lt hj) hK) hk hl hg hr h₁ h₂ hw W₀ ha₀ f g U V hf hf' hg' hg''
    dual dist x (traceLabels L dual y) time hd (hj.le.trans hh) (by omega) (by omega)
    hx (fun i _ => ht i) (sample j) (hsample j hj)

end FourierSchur.PulseSlot.Playback

end
end

-- Pulse Slot Sparse Schedule
section

/-! The constants work across the sparse range, both signs and all allowed times. -/
set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open HaarFinalParam HaarQuadrature
open DigitalPulse SmallCycleControl
open PaddedPhysical (countPower)
open OriginalAlphabet
universe ι
variable {K k l p L D j : ℕ} {a σ A C : ℝ}

def sparseUnit (L : ℕ) (a A σ F B : ℝ) (s E : ℕ) :=
  directCharge F B s E (capacity 1 L countPower) σ
    (quality ((A+1)+1) a countPower + 1) (a + (degree countPower:ℝ) + 2) L

theorem sparse_schedule (hσ : Rank.omega < σ) (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ L ≥ evolutionThreshold a A, ∀ (K D p : ℕ) (hs : K < 2^p) (hK : 0 < K)
        (hg : 2^p = Moments.groupCount K (bits L countPower D))
        (hr : 1 = Moments.groupSize K (bits L countPower D)),
        (D:ℝ) ≤ Real.exp (a*L) → (K:ℝ) ≤ Real.exp (a*L) → 1 ≤ D →
        ∀ (C : ℝ), 128*(a+1) ≤ C →
        ∀ (k l : ℕ), k ≤ K → l ≤ K →
        ∀ (dual : Bool) (y : ℝ), |y| ≤ ((2^p*1:ℕ):ℝ)/D →
        PulseSparseSample.finiteTrajectory.{ι} hg hr k l A C
          (sparsePrice K L a A (sparseUnit L a A σ F B s E)) dual y := by
  have hp : 0 < quality ((A+1)+1) a countPower := quality_pos (by linarith) ha
  obtain ⟨F,B,s,E,hF,hB,H⟩ := circuit_schedule.{ι} hσ hp ha
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro L ht K D p hs hK hg hr hD hK' hD₁ C hC k l hk hl dual y hy
  have he := (evolution_bounds _ _ _).mp ht
  obtain ⟨N,hw,U,hu,_,hU⟩ := H K D L (2^p) 1 he.1 hg hr he.2.1 hD he.2.2.1 he.2.2.2.1
  exact sparse_rows.{ι} (P:=sparseUnit L a A σ F B s E) hs hK hk hl hg hr ha hA he
    hD hK' hC hD₁ rfl hw U hu (hU C hC) dual y hy

def sparseThreshold (a A : ℝ) := max (evolutionThreshold a (A+1+1+1)) ((2*bill A a)^2)

def sparseOriginal (K k l L D : ℕ) (a A σ F B : ℝ) (s E : ℕ) :=
  PulseSparseSample.specificPrice k l L D
    (sparsePrice K L a (A+1+1+1) (sparseUnit L a (A+1+1+1) σ F B s E)) a A

theorem sparse_original (hσ : Rank.omega < σ) (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ L ≥ sparseThreshold a A, ∀ (K D : ℕ),
        K < 2^bits L countPower D → 0 < K →
        (D:ℝ) ≤ Real.exp (a*L) → (K:ℝ) ≤ Real.exp (a*L) →
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ (dual : Bool) (x : ℝ), |x| ≤ 1 →
        specific k l j D dual x (sparseOriginal K k l L D a A σ F B s E) (Real.exp (-A*L)) := by
  obtain ⟨F,B,s,E,hF,hB,H⟩ := sparse_schedule.{0} hσ (by linarith : 0 < A+1+1+1) ha
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro L ht K D hs hK hD hK' k l j hk hl hj hj' dual x hx
  obtain ⟨ht',he⟩ := max_le_iff.mp ht
  have hr := (Moments.sparse_group_size hs.le).symm
  have hg := Moments.group_partition K (bits L countPower D)
  rw [← hr,mul_one] at hg
  exact PulseSparseSample.specific (k:=k) (l:=l) (A:=A) hg.symm hr
    ((evolution_bounds _ _ _).mp ht').1 ha hD he hj hj' dual hx
    (H L ht' K D _ hs hK hg.symm hr hD hK' (hj.trans hj') _ (coefficient_lower a) k l hk hl dual)

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Polynomial
section

/-! # Parity, preparation, and time controls in a polynomial budget -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7500
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarTail
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower)
open Polynomial
open scoped Classical
variable {k l K L D g r n B t b P q G F : ℕ} {A a : ℝ}

def dressAllowance {X : Type} [CommSemiring X] (z : X) :=
  2*((z^2+1)*(4*(z^2+1)^4))

theorem parity_allowance (hk : k ≤ K) (hb : b ≤ L^2) :
    2*parityCost k b ≤ K*dressAllowance L := by
  rw [parityCost,dressAllowance,mul_left_comm 2 k]
  gcongr

def outer (A a : ℝ) (P : Polynomial ℕ) : Polynomial ℕ :=
  X^(bill A a)*(dressAllowance X + P)

def outerWeight (A a : ℝ) (P : Polynomial ℕ) : Polynomial ℕ :=
  X^(bill A a)*P

theorem eval_outer (A a : ℝ) (P : Polynomial ℕ) (L : ℕ) :
    (outer A a P).eval L = L^(bill A a)*(dressAllowance L + P.eval L) := by
  simp [outer,dressAllowance]

theorem eval_weight (A a : ℝ) (P : Polynomial ℕ) (L : ℕ) :
    (outerWeight A a P).eval L = L^(bill A a)*P.eval L := by
  simp [outerWeight]

theorem outer_price (A a : ℝ) (N W : Polynomial ℕ) (hk : k ≤ K)
    (hb : bits L countPower D ≤ L^2)
    (h : blockPrice k l g r L D n a (A+1+1) ≤ K*N.eval L + q*P)
    (hw : q*b^2 ≤ K*W.eval L) :
    let calls := L^(bill A a)*q
    restrictedPrice k l g r L D n a A ≤ K*(outer A a N).eval L + calls*P ∧
      calls*b^2 ≤ K*(outerWeight A a W).eval L := by
  intro calls
  rw [restrictedPrice,eval_outer,eval_weight]
  constructor
  · refine (Nat.mul_le_mul_left _ (Nat.add_le_add (parity_allowance hk hb) h)).trans_eq ?_
    unfold calls
    ring
  · unfold calls
    rw [mul_assoc,mul_left_comm K]
    exact Nat.mul_le_mul_left _ hw

def scalePoly (p : Polynomial ℕ) : Polynomial ℕ := (X^2+2)*22*p

theorem scale_coeff (hp : t ≤ L^2) (h : n ≤ K*G+q*P) (hw : q*b^2 ≤ K*F) :
    (t+2)*(22*n) ≤ K*((L^2+2)*22*G)+((t+2)*22*q)*P ∧
    ((t+2)*22*q)*b^2 ≤ K*((L^2+2)*22*F) := by
  have le (v : ℕ) : (t+2)*22*(K*v) ≤ K*((L^2+2)*22*v) := by
    rw [mul_left_comm ((t+2)*22)]
    gcongr
  constructor
  · calc
      _ ≤ (t+2)*(22*(K*G+q*P)) := by gcongr
      _ = (t+2)*22*(K*G)+((t+2)*22*q)*P := by ring
      _ ≤ _ := Nat.add_le_add_right (le G) _
  · rw [mul_assoc ((t+2)*22)]
    exact (Nat.mul_le_mul_left _ hw).trans (le F)

theorem scaled_price (N W : Polynomial ℕ) (hp : t ≤ L^2)
    (h : n ≤ K*N.eval L+q*P) (hw : q*b^2 ≤ K*W.eval L) :
    (t+2)*(22*n) ≤ K*(scalePoly N).eval L+((t+2)*22*q)*P ∧
    ((t+2)*22*q)*b^2 ≤ K*(scalePoly W).eval L := by
  simpa only [scalePoly,eval_mul,eval_add,eval_pow,eval_X,eval_ofNat] using scale_coeff hp h hw

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Ledger
section

/-! # Lifting the padded costs through the full parity sequence on the input words -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarTail
open OriginalAlphabet OriginalAlphabet.VacuumGrid DigitalPulse
open PaddedPhysical (countPower)
open scoped Classical Real
variable {K k l g r L D : ℕ} {A C : ℝ}

def parityBudget (A C : ℝ) :=
  outer A (growth C) (chargePolynomial (growth C) (A+1+1))

def parityWeight (A C : ℝ) :=
  outerWeight A (growth C) (weightPolynomial (growth C) (A+1+1))

def totalCalls (A C : ℝ) (g L : ℕ) :=
  L^(bill A (growth C)) * (L^blockDegree (growth C) (A+1+1) *
    controlled g (repeats L (degree countPower)))

def unitBound (b L : ℕ) (A C σ F B : ℝ) (s E : ℕ) :=
  let a := growth C
  let Q := quality (A+1+1+1+1+1) a countPower
  ⌈directCharge F B s E b σ (Q+1) (a+degree countPower+2) L⌉₊

theorem parity_costs (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hd : 2^bits L countPower D ≤ K) (hk : k ≤ K) (hl : l ≤ K) (hA : 0 < A)
    (ht : blockThreshold (growth C) (A+1+1) ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK : (K:ℝ) ≤ Real.exp (C*L))
    (σ F B : ℝ) (s E : ℕ) :
    let b := capacity r L countPower
    let calls := totalCalls A C g L
    let price := unitBound b L A C σ F B s E
    originalPrice K k l g r L D A C σ F B s E ≤ K*(parityBudget A C).eval L + calls*price ∧
    calls*b^2 ≤ K*(parityWeight A C).eval L ∧
    D*b ≤ max D K*alphabetPolynomial.eval L := by
  intro b calls price
  have ha : (power countPower:ℝ) ≤ growth C := le_max_right _ _
  have hp : 0 < A+1+1 := by linarith
  have he := (evolution_bounds _ _ _).mp (max_le_iff.mp ht).1
  have hb := bits_upper he.1 ha he.2.1 (growth_bound hD)
  have H := block_charge hg hr hd hk hl ha hp ht (growth_bound hD) (growth_bound hK) σ F B s E
  have G := outer_price A (growth C) (chargePolynomial (growth C) (A+1+1))
    (weightPolynomial (growth C) (A+1+1)) hk hb H.1 H.2.1
  exact ⟨G.1,G.2,H.2.2⟩

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Resources
section

/-! # Charges through every retained time bit and the rescaled contraction sequence -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 7600
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarTail
open OriginalAlphabet OriginalAlphabet.VacuumGrid DigitalPulse
open PaddedPhysical (countPower)
open scoped Classical Real
variable {K k l j g r L D : ℕ} {A C σ : ℝ}

def finalThreshold (A C : ℝ) :=
  max (Retained.threshold A C) (blockThreshold (growth C) (A+1+1+1+1))

def gatePoly (A C : ℝ) := scalePoly (parityBudget (A+1+1) C)
def weightPoly (A C : ℝ) := scalePoly (parityWeight (A+1+1) C)
def count (A C : ℝ) (g L : ℕ) :=
  (timePrecision L A C+2)*22*totalCalls (A+1+1) C g L

theorem retained_cost (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hd : 2^bits L countPower D ≤ K) (hk : k ≤ K) (hl : l ≤ K) (hA : 0 < A)
    (ht : finalThreshold A C ≤ L) (hD₀ : 1 ≤ D)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK : (K:ℝ) ≤ Real.exp (C*L))
    (σ F B : ℝ) (s E : ℕ) :
    let b := capacity r L countPower
    let calls := count A C g L
    let price := unitBound b L (A+1+1) C σ F B s E
    Retained.price K k l g r L D A C σ F B s E ≤ K*(gatePoly A C).eval L + calls*price ∧
    (∑ _ : Fin calls, b^2) ≤ K*(weightPoly A C).eval L ∧
    (b:ℝ) ≤ max 1 ((K:ℝ)/D)*alphabetPolynomial.eval L ∧
    calls*Real.exp (-callExponent A C (weightPoly A C)*L) ≤ Real.exp (-A*L) := by
  intro b calls price
  obtain ⟨ht',hs⟩ := max_le_iff.mp ht
  obtain ⟨hp,hl₀⟩ := max_le_iff.mp ht'
  have hL := threshold_start (alphabet_ready (max_le_iff.mp hl₀).1).1
  have H := parity_costs hg hr hd hk hl (by linarith : 0 < A+1+1) hs hD hK σ F B s E
  have hw : timePrecision L A C ≤ L^2 := by
    have h := (Retained.digits_linear (by omega : 1 ≤ L) A C).trans (Nat.mul_le_mul_right L hp)
    rw [sq]
    omega
  have ht₁ := scaled_price _ _ hw H.1 H.2.1
  have hb : 1 ≤ b := by
    have : 0 < r := by rw [hr,Moments.groupSize]; positivity
    have : 0 < L := by omega
    unfold b capacity
    exact Nat.succ_le_of_lt (by positivity)
  exact ⟨ht₁.1,range_weight ht₁.2,real_alphabet hD₀ H.2.2,
    call_accuracy A (weightPoly A C) (by omega) hK hb ht₁.2⟩

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Interaction
section

/-! # Original words and a retained time in the same circuit, with the dense cost estimate

The price uses the direct physical implementation. In the dense range we
split off the coefficient of its unit charge and bound its weighted sum.
The estimates do not assert a uniform printer for the resulting family.
-/
set_option autoImplicit false
set_option maxHeartbeats 2750000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 960
set_option maxRecDepth 7600
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarTail
open OriginalAlphabet OriginalAlphabet.VacuumGrid DigitalPulse
open PaddedPhysical (countPower)
open scoped Classical Real
variable {A C σ : ℝ}
universe u

theorem retained_interaction (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∃ P Q R : Polynomial ℕ, ∃ A' : ℝ, 0 < A' ∧
      ∀ L ≥ finalThreshold A C, ∀ (K D : ℕ),
        (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ dual : Bool,
        let g := Moments.groupCount K (bits L countPower D)
        let r := Moments.groupSize K (bits L countPower D)
        let p := timePrecision L A C
        let b := capacity r L countPower
        let price := unitBound b L (A+1+1) C σ F B s E
        ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M),
          Retained.correct.{u} k l j D L A C dual hw V ∧
          V.length ≤ Retained.price K k l g r L D A C σ F B s E ∧
          (2^bits L countPower D ≤ K →
            ∃ m : ℕ, V.length ≤ K*P.eval L + m*price ∧
              (∑ _ : Fin m, b^2) ≤ K*Q.eval L ∧
              (b:ℝ) ≤ max 1 ((K:ℝ)/D)*R.eval L ∧
              m*Real.exp (-A'*L) ≤ Real.exp (-A*L)) := by
  obtain ⟨F,B,s,E,hF,hB,H⟩ := Retained.circuit.{u} hσ hA C
  refine ⟨F,B,s,E,hF,hB,gatePoly A C,weightPoly A C,alphabetPolynomial,
    callExponent A C (weightPoly A C),callExponent_pos hA C _,?_⟩
  intro L ht K D hD hK k l j hk hl hj hj' dual g r p b price
  obtain ⟨M,hw,V,hV,hv,_⟩ :=
    H L (max_le_iff.mp ht).1 K D g r rfl rfl hD k l j hk hl hj hj' dual
  refine ⟨M,hw,V,hv,hV,?_⟩
  intro hd
  have Hc := retained_cost (g:=g) (r:=r) (L:=L) (D:=D) (K:=K) rfl rfl hd hk hl hA ht
    (hj.trans hj') hD hK σ F B s E
  exact ⟨count A C g L,hV.trans Hc.1,Hc.2⟩

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Substitute
section

/-! Propagate the substituted tensor implementation through the full grid. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarFinalParam HaarQuadrature
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical OriginalAlphabet OriginalAlphabet.VacuumGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}
variable {k l j : ℕ} {C x : ℝ}

theorem dense_from_tensor (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hD₁ : 1 ≤ D)
    (hs : rowTensor r L a A P) (hC : 128*(a+1) ≤ C)
    (hk : k ≤ K) (hl : l ≤ K) (dual grid : Bool) (y : ℝ) (hy : |y| ≤ ((g*r:ℕ):ℝ)/D) :
    finiteTrajectory.{ι} hg hr k l a A C
      (pulseLimit K k l g r L countPower D a ((A+1)+1) 0 0 P 0 0) dual grid y := by
  letI : NeZero r := ⟨by rw [hr,Moments.groupSize]; positivity⟩
  have hL := H.1
  let A' := quality ((A+1)+1) a countPower
  have hp : 0 < A' := quality_pos (by linarith) ha
  have hex : Real.exp (A'+4*(a+1)) ≤ L :=
    (Real.exp_le_exp.mpr (by linarith)).trans H.2.2.1
  obtain ⟨N,hw,U,hu,_,hU⟩ := pick_tensor.{ι} hg hr ha hA H hD hs
  refine finite_trajectory.{ι} hg hr hL ha H.2.1 hD hC hD₁ dual grid y hy H.2.2.2.2 ?_
  intro h hh p t ht
  obtain ⟨M,e,V,hV,hv⟩ := dense_track.{ι} hg hr hk hl hL ha H.2.1 hD hC hp hex hw U
    (hU C hC) dual grid p t hh ht
  refine ⟨M,e,V,hV.trans ?_,?_⟩
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg h)
    apply Nat.cast_le.mpr
    exact perPulse_mono (Nat.cast_le.mp (hu.trans (Nat.le_ceil _)))
  intro I dist z hd hk' hl' hx op v X
  have Hx := hv dist z hd hk' hl' hx
  exact ⟨Hx.1,Hx.2.trans (track_budget hg hr hL ha hD hh ((A+1)+1))⟩

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Substitute Time
section

/-! Propagate the substituted tensor implementation through parity correction and the retained time. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarFinalParam HaarQuadrature
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical OriginalAlphabet OriginalAlphabet.VacuumGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}
variable {k l j : ℕ} {C x : ℝ}

theorem original_from_tensor (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (ht : originalThreshold A C ≤ L) (hd : (D:ℝ) ≤ Real.exp (C*L))
    (hs : rowTensor r L (growth C) (A+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D)
    (dual : Bool) (hx : |x| ≤ 1) :
    specific k l j D dual x (originalPrice K k l g r L D A C 0 0 P 0 0) (Real.exp (-A*L)) := by
  obtain ⟨hT',he⟩ := max_le_iff.mp ht
  have hready := (alphabet_ready hT').2
  have hD := hj.trans hj'
  by_cases hv : ∃ v : HaarPair.Space k l j D, ‖v‖ = 1
  · obtain ⟨v,hv⟩ := hv
    have limits := lengths v (norm_ne_zero_iff.mp (by rw [hv]; norm_num))
    have hc := (chosen_regime hready.1 (le_max_right C _) (growth_bound hd) hg hr).2.2
    let W := pulseLimit K k l g r L countPower D (growth C) (A+1+1+1+1+1) 0 0 P 0 0
    obtain ⟨M,h,V,hV,herr⟩ := finite_original (price:=W) (k:=k) (l:=l)
      hg hr hready.1 (le_max_right C _) hA hD (growth_bound hd)
      (hc k j hj' hk limits.1) (hc l j hj' hl limits.2) he hj hj' dual hx
      (dense_from_tensor.{0} hg hr (le_max_right C _) (by linarith : 0 < A+1+1+1) hready
        (growth_bound hd) hD hs (coefficient_lower _) hk hl dual false)
    let e := size_eq hg hr
    let hi := hj'.trans (width_le hg hr)
    refine ⟨M,original_room e hi h,unpadCircuit e hi h V,?_,?_⟩
    · rw [unpad_length]
      exact hV
    intro w hw
    rw [unpad_norm]
    exact herr w hw
  · exact ⟨rawBits k l j,le_rfl,[],Nat.zero_le _,fun w hw => (hv ⟨w,hw⟩).elim⟩

theorem retained_from_tensor (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (ht : finalThreshold A C ≤ L)
    (hd : 2^bits L countPower D ≤ K) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (hK : (K:ℝ) ≤ Real.exp (C*L))
    (hs : rowTensor r L (growth C) (A+1+1+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool) :
    let p := timePrecision L A C
    let b := capacity r L countPower
    let m := count A C g L
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M),
      Retained.correct.{ι} k l j D L A C dual hw V ∧
      V.length ≤ K*(gatePoly A C).eval L + m*⌈P⌉₊ ∧
      (∑ _ : Fin m, b^2) ≤ K*(weightPoly A C).eval L ∧
      (b:ℝ) ≤ max 1 ((K:ℝ)/D)*alphabetPolynomial.eval L ∧
      m*Real.exp (-callExponent A C (weightPoly A C)*L) ≤ Real.exp (-A*L) := by
  intro p b m
  obtain ⟨hc,ho⟩ := max_le_iff.mp (max_le_iff.mp ht).1
  have hL := (alphabet_ready (max_le_iff.mp ho).1).2.1
  obtain ⟨M,hw,V,hV,hv,_⟩ := Retained.physical.{ι} hj' (hj.trans hj') hL dual hD hc
    (fun _ ht' => original_from_tensor hg hr (by linarith : 0 < A+1+1) ho hD hs hk hl hj hj' dual ht')
  have hcost := retained_cost hg hr hd hk hl hA ht (hj.trans hj') hD hK 0 0 P 0 0
  have hz : unitBound b L (A+1+1) C 0 0 P 0 0 = ⌈P⌉₊ := by
    unfold unitBound
    dsimp only
    rw [substitute_price]
  refine ⟨M,hw,V,hv,hV.trans ?_,hcost.2⟩
  rw [← hz]
  exact hcost.1

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Play Substitute
section

/-! Charge the emitted clock run to the same tensor service at its declared accuracy. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarFinalParam HaarQuadrature
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical OriginalAlphabet OriginalAlphabet.VacuumGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}
variable {k l j : ℕ} {C x : ℝ}

theorem dense_from_tensor (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hD₁ : 1 ≤ D)
    (hs : rowTensor r L a A P) (hC : 128*(a+1) ≤ C)
    (hk : k ≤ K) (hl : l ≤ K) (dual grid : Bool) (y : ℝ) (hy : |y| ≤ ((g*r:ℕ):ℝ)/D)
    (sample : ℕ → ℝ) (hsample : ∀ j < (PaddedPhysical.schedule L dual y).length,
       PulseCompact.Program.Resolution (clockDepth a (quality ((A+1)+1) a countPower) L countPower)
         (sample j) (traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1) a)) j)) :
    finiteTrajectory.{ι} hg hr k l a A C
      (pulseLimit K k l g r L countPower D a ((A+1)+1) 0 0 P 0 0) dual grid y := by
  let _ : NeZero r := ⟨by rw [hr,Moments.groupSize]; positivity⟩
  have hL := H.1
  let A' := quality ((A+1)+1) a countPower
  have hp : 0 < A' := quality_pos (by linarith) ha
  have hex : Real.exp (A'+4*(a+1)) ≤ L :=
    (Real.exp_le_exp.mpr (by linarith)).trans H.2.2.1
  obtain ⟨N,hw,U,hu,hwork,_⟩ := pick_tensor.{ι} hg hr ha hA H hD hs
  have hprog : PulseCompact.Program.achieved.{ι} hg hr (capacity_room r H.1 countPower)
      (capacity_two H.1 countPower) hw U (quality ((A+1)+1) a countPower) C := PulseCompact.Program.achieve.{ι} hg hr hL ha H.2.1 hD hC hp H.2.2.1 hw hwork
  refine PulseGrid.Scheduled.finite_trajectory.{ι} hg hr hL ha H.2.1 hD hC hD₁ dual grid y hy H.2.2.2.2 ?_
  intro h t hh ht
  let p := traceLabels L dual y
  obtain ⟨M,e,V,hV,hv⟩ := dense_track.{ι} hg hr hk hl hL ha H.2.1 hD hC hp hex hw U
    hprog dual grid p t hh ht sample hsample
  refine ⟨M,e,V,hV.trans ?_,?_⟩
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg h)
    apply Nat.cast_le.mpr
    exact perPulse_mono (Nat.cast_le.mp (hu.trans (Nat.le_ceil _)))
  intro I dist z hd hk' hl' hx op v X
  have Hx := hv dist z hd hk' hl' hx
  exact ⟨Hx.1,Hx.2.trans (track_budget hg hr hL ha hD hh ((A+1)+1))⟩

end FourierSchur.PulseSlot.Playback

end
end

-- Pulse Slot Padded Sector
section

/-! Padded words with a retained time register, including the set-zero restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Padded
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

def sector (k l s : ℕ) : Submodule ℂ (HaarPair.PairSpace k l s) where
  carrier := {x | SetZero x}
  zero_mem' := by intro _ _ h; exact (h rfl).elim
  add_mem' := by
    intro x y hx hy u v h
    by_cases hx' : x.val (u,v) = 0
    · exact hy u v (fun he => h (by simp [hx',he]))
    · exact hx u v hx'
  smul_mem' := fun c _ hx => SetZero.smul hx c

def signal (k l : ℕ) (e : s = 2^d) (x : sector k l s) :=
  pairEncode k l e x.val.val

def move (k l s D : ℕ) (dual : Bool) (z : ℝ) (x : sector k l s) : sector k l s :=
  ⟨QueryPrecision.evolution (blockHamiltonian k l s dual) s (z*s/D) x.val,
    SetZero.evolution x.property dual (z*s/D)⟩

theorem move_zero (dual : Bool) (x : sector k l s) : move k l s D dual 0 x = x := by
  apply Subtype.ext
  simp [move,QueryPrecision.evolution,ModeDecomposition.rotation]

theorem move_add (dual : Bool) (x y : ℝ) (v : sector k l s) :
    move k l s D dual (x+y) v = move k l s D dual x (move k l s D dual y v) := by
  have h := Retained.pulse_add (skew s (blockHamiltonian k l s dual)) (x*s/D) (y*s/D) v.val
  simp only [pulse_evolution] at h
  apply Subtype.ext
  simp only [move,add_mul,add_div]
  exact h

theorem move_norm (dual : Bool) (z : ℝ) (x : sector k l s) :
    ‖move k l s D dual z x‖ = ‖x‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary
    (QueryPrecision.evolution_unitary (show IsSelfAdjoint (blockHamiltonian k l s dual) from
      PaddedPhysical.block_self k l s dual) s (z*s/D)) x.val

theorem move_bound (e : s = 2^d) (dual : Bool) (z : ℝ) (V : Circuit M) (hw : dataSize k l d ≤ M)
    (h : ∀ v : HaarPair.PairSpace k l s, SetZero v → ‖v‖ = 1 →
      ‖defect V hw (pairEncode k l e v.val) (pairEncode k l e
        (QueryPrecision.evolution (blockHamiltonian k l s dual) s (z*s/D) v).val)‖ ≤ δ)
    (v : sector k l s) :
    ‖defect V hw (signal k l e v) (signal k l e (move k l s D dual z v))‖ ≤ ‖v‖ * δ := by
  by_cases hz : v.val = 0
  · change _ ≤ ‖v.val‖ * δ
    simp [signal,move,defect,hz]
  let c := (‖v.val‖:ℂ)⁻¹
  have hc : ‖c‖ = ‖v.val‖⁻¹ := by
    rw [show c = (‖v.val‖:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  have hu : ‖c • v.val‖ = 1 := by rw [norm_smul,hc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hb := h _ (SetZero.smul v.property c) hu
  simp only [defect,map_smul,Submodule.coe_smul_of_tower,← smul_sub,norm_smul,hc] at hb
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hz)).mp hb

end FourierSchur.PulseSlot.Padded

end
end

-- Pulse Slot Padded Norm
section

/-! Padded words with a retained time register, including the set-zero restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Padded
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

theorem entry_norm (k l s : ℕ) (a : Bool) (i j : Fin s) :
    ‖blockEntry k l s a i j‖ ≤ (s:ℝ)+(2*s:ℕ) :=
  (original_entry k l (2*s) s a (zeroLetter i) (zeroLetter j)).trans_eq (add_comm _ _)

theorem block_norm (k l : ℕ) (hL : 240 ≤ L) (dual : Bool)
    (hs : (s:ℝ) ≤ Real.exp ((a+1)*L)) :
    ‖blockHamiltonian k l s dual‖ ≤ Real.exp ((4*(a+1)+2)*L) := by
  have h := summed_bound (R:=HaarTrace.Op (HaarPair.PairSpace k l s)) (2*s)
    (blockEntry k l s false) (blockEntry k l s true) dual (entry_norm k l s false)
    (entry_norm k l s true)
  have h₃ : (3:ℝ) ≤ Real.exp L := by
    have ht : (240:ℝ) ≤ L := by exact_mod_cast hL
    linarith [Real.add_one_le_exp (L:ℝ)]
  have he : (s:ℝ)+(2*s:ℕ) ≤ Real.exp L * Real.exp ((a+1)*L) := by
    push_cast
    calc
      (s:ℝ) + 2*s = 3*s := by ring
      _ ≤ _ := mul_le_mul h₃ hs (by positivity) (Real.exp_pos _).le
  refine h.trans ?_
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul hs he (by positivity)
    (Real.exp_pos _).le) 2).trans_eq ?_
  rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem scaled_move (hs : 0 < s) (dual : Bool) (z : ℝ) (v : sector k l s) :
    (move k l s D dual z v).val =
      QueryPrecision.evolution (blockHamiltonian k l s dual) D z v.val := by
  simp only [move,QueryPrecision.evolution]
  have hs' : (s:ℝ) ≠ 0 := by positivity
  rw [show -(z*s/D)/(s:ℝ) = -z/D by
    rw [← neg_div,div_right_comm,← neg_mul,mul_div_cancel_right₀ _ hs']]

theorem move_precision (hd : 1 ≤ D) (hL : 240 ≤ L) (e : s = 2^d) (hs : (s:ℝ) ≤ Real.exp ((a+1)*L))
    (dual : Bool) (A : ℝ) {z : ℝ} (hz : |z| ≤ 1) (v : sector k l s) :
    ‖signal k l e (move k l s D dual (digitalTime L A (a+1) z) v) -
      signal k l e (move k l s D dual z v)‖ ≤ ‖v‖ * Real.exp (-(A+1)*L) := by
  have hs' : 0 < s := by rw [e]; positivity
  have hh : IsSelfAdjoint (blockHamiltonian k l s dual) := block_self k l s dual
  have he := QueryPrecision.exp_precision (A:=HaarTrace.Op (HaarPair.PairSpace k l s))
    (H:=blockHamiltonian k l s dual) hh (by exact_mod_cast hd : (1:ℝ) ≤ D)
    (A+1) (4*(a+1)+2) L (block_norm k l hL dual hs) hz
  rw [signal,signal,scaled_move hs',scaled_move hs',← map_sub,LinearIsometryEquiv.norm_map]
  have hu := (ContinuousLinearMap.le_opNorm _ v.val).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  rw [_root_.sub_apply,mul_comm _ ‖v.val‖] at hu
  exact hu

end FourierSchur.PulseSlot.Padded

end
end
