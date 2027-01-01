import FourierSchur.Recursion.RecursionNodeTreeCost
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.Interactions.SharePulse
import FourierSchur.Interactions.NextBandFinish
import FourierSchur.Recursion.RecursionNodeBatch
import FourierSchur.Interactions.AlphabetTransport
import FourierSchur.CircuitPrimitives.SmallQFTLog
import FourierSchur.Interactions.ShareNarrow
import FourierSchur.RowOperations.RowHalvingScaleLayer
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.Interactions.ApproximateDesigns
import FourierSchur.RowOperations.RowHalvingPaidAssembly

-- Small Uniform Boost
section

/-! # An actual list for amplification and exact interpretation on the full clean subspace -/
set_option autoImplicit false
set_option maxHeartbeats 130000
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

open SmallReflectionTM (reflect reflect_run reflect_length uniform_reflect)
open SmallReflection (phase)
open SmallAmplify (program run_program)
open SmallLayer (Vec before src dst first goal calls walkCost aux)
open SmallCycleControl (wires bits)

def boost (c : Circuit n) (S D : Circuit (n+(1+a))) (p : ℕ) :=
  program (widen (Nat.le_add_right _ (1+a)) c) (reflect true S) (reflect false D) p

theorem boost_run {g f : Bits n → Bool} {S D : Circuit (n+(1+a))}
    (hs : Sets g S) (hd : Sets f D) (c : Circuit n) (p : ℕ) (x : Space n) :
    run (boost c S D p) (clean n (1+a) x) =
      clean n (1+a) ((SmallAmplify.step (run c) (phase g true) (phase f false))^[p] (run c x)) := by
  let C := widen (Nat.le_add_right _ (1+a)) c
  have he (v : Space n) : run C (clean n (1+a) v) = clean n (1+a) (run c v) := by
    rw [← ReachPad_add,widen_run]
  have hi (v : Space n) : (run C).symm (clean n (1+a) v) = clean n (1+a) ((run c).symm v) := by
    rw [LinearIsometryEquiv.symm_apply_eq,he,LinearIsometryEquiv.apply_symm_apply]
  change run (program C _ _ p) _ = _
  rw [run_program]
  induction p with
  | zero => exact he x
  | succ p ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    simp only [SmallAmplify.step,LinearIsometryEquiv.trans_apply,reflect_run true hs,hi,
      reflect_run false hd,he]

theorem boost_cost {G s d : ℕ} {c : Circuit n} {S D : Circuit (n+(1+a))}
    (hc : c.length ≤ G) (hs : S.length ≤ s) (hd : D.length ≤ d) (p : ℕ) :
    (boost c S D p).length ≤ (2*p+1)*G + p*((2*s+1)+(2*d+1)) := by
  rw [boost,SmallAmplify.cost,widen_length,reflect_length,reflect_length]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hc) (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _)))

theorem uniform_boost {w t v : ℕ → ℕ} {C : ∀ q, Circuit (w q)}
    {S D : ∀ q, Circuit (w q+(1+t q))} (hw : Fast w) (ht : Fast t)
    (hc : Uniform parameters w C)
    (hs : Uniform parameters (fun q => w q+(1+t q)) S)
    (hd : Uniform parameters (fun q => w q+(1+t q)) D)
    (hv : Fast v) (hv' : ∀ q, 1 ≤ v q) :
    Uniform parameters (fun q => w q+(1+t q)) (fun q => boost (C q) (S q) (D q) (v q)) := by
  have ha := widen_uniform hc (nplus hw (nplus (fast_const 1) ht)) (fun _ => Nat.le_add_right _ _)
  exact SmallAmplifyTM.uniform_program ha (uniform_reflect true hw ht hs)
    (uniform_reflect false hw ht hd) hv hv'

theorem boost_accuracy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {X Y : E →ₗᵢ[ℂ] Space n} {g f : Bits n → Bool} {δ : ℝ} (hδ : 0 ≤ δ)
    {c : Circuit n} {S D : Circuit (n+(1+a))}
    (hs : Sets g S) (hd : Sets f D)
    (hx : SmallReflection.Range X f) (hy : SmallReflection.Range Y g)
    (hc : SmallAmplify.Accuracy (run c) X Y p δ) (hr : 1 ≤ p) (x : E) :
    ‖run (boost c S D p) (clean n (1+a) (X x)) - clean n (1+a) (Y x)‖ ≤ 8*p*δ*‖x‖ := by
  rw [boost_run hs hd,← map_sub,LinearIsometry.norm_map]
  exact hc.amplify hδ hy.negative hx.positive hr x

theorem lift_stage {δ : ℝ} {hx : before k ≤ N} {hy : wires k ≤ N} {c : Circuit (N+t)}
    (hc : ∀ x, ‖run c (clean N t (src hx x)) - clean N t (dst hy x)‖ ≤ δ * ‖x‖) :
    StageExec k c δ := by
  have hw := Nat.le_add_right N t
  have hi (x : Vec (k+1)) : clean N t (src hx x) = ReachPad (hx.trans hw) (first k x) :=
    SmallGrowth.pad_out (h:=hx) (first k x)
  have ho (x : Vec (k+1)) : clean N t (dst hy x) = ReachPad (hy.trans hw) (goal k x) :=
    SmallGrowth.pad_out (h:=hy) (goal k x)
  refine ⟨hx.trans hw,hy.trans hw,fun x => ?_⟩
  rw [← hi,← ho]
  exact hc x

theorem boost_exec {δ : ℝ} (hδ : 0 ≤ δ) (hx : before k < N) (hy : wires k < N)
    {Q : PathTest (k+1)} {P : PathTest k} (hq : PathValid (k+1) Q) (hp : PathValid k P)
    {c : Circuit N}
    (hc : SmallAmplify.Accuracy (run c) (src hx.le) (dst hy.le) (calls k) δ) :
    StageExec k (boost c (destCheck hy Q) (sourceCheck hx P) (calls k)) (8*calls k*δ) :=
  lift_stage (hx:=hx.le) (hy:=hy.le) (t:=1+testAux k N)
    (boost_accuracy hδ (dest_valid hy hq).2 (source_valid hx hp).2
      (SmallLayer.first_range hx.le) (SmallLayer.goal_range hy.le) hc (SmallErase.scale (bits k)).1)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Growth
section

/-! # Exact input/output boundaries and the two physical passes of Young diagram growth -/
set_option autoImplicit false
set_option maxHeartbeats 140000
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

open SmallCycleControl (registers wires budget)
open SmallGrowth (bankSize widthLayer room mapRoom mapCost loss loss_nonneg intermediate)
open SmallLayer (before src branched Vec)
open SmallFourier (branch)
open SmallYoung (input)
open SmallCornersBits (cap)
open Tableaux (FourierLabel)
open BitCircuit (width)

theorem label_mono (k : ℕ) : labelBits k ≤ labelBits (k+1) := by
  have hh : SmallValid.bits k ≤ SmallValid.bits (k+1) := Nat.clog_mono_right _ (Nat.le_succ _)
  have hp := Nat.add_le_add hh hh
  have h := Nat.mul_le_mul (Nat.le_succ k) hp
  exact Nat.add_le_add h h

theorem budget_pos (k p : ℕ) : 0 < budget k p := by
  unfold budget SmallCycleControl.charge SmallCycleControl.price
  positivity

theorem wiring_bound (k L p : ℕ) : cycleWidth k p ≤ widthLayer k L p :=
  SmallGrowth.plus_tail (d:=bankSize k L p) (a:=registers k) (b:=labelBits (k+1)) (c:=budget k p)
    (le_max_right (SmallGrowth.room k L) (labelBits (k+1) + budget k p))

theorem output_space (k L p : ℕ) : wires k < widthLayer k L p :=
  lt_of_lt_of_le (Nat.lt_add_of_pos_right (budget_pos k p)) (wiring_bound k L p)

theorem input_space (k L p : ℕ) : before k < widthLayer k L p :=
  lt_of_le_of_lt (Nat.add_le_add_left (label_mono k) (registers k)) (output_space k L p)

theorem growth_fits (k L p : ℕ) : SmallGrowth.room k L ≤ bankSize k L p :=
  le_max_left (SmallGrowth.room k L) (labelBits (k+1) + budget k p)

theorem old_fits (k L p : ℕ) : labelBits k ≤ bankSize k L p := (SmallGrowth.fits (n:=bankSize k L p) (growth_fits k L p)).1
theorem mid_fits (k L p : ℕ) : width (SmallGrowth.Input k) ≤ bankSize k L p :=
  (SmallGrowth.fits (n:=bankSize k L p) (growth_fits k L p)).2.1
theorem new_fits (k L p : ℕ) : labelBits (k+1) ≤ bankSize k L p :=
  (SmallGrowth.fits (n:=bankSize k L p) (growth_fits k L p)).2.2

def InitialPass (k L : ℕ) (hi : labelBits k ≤ n) (hm : width (SmallGrowth.Input k) ≤ n)
    (a : Circuit n) : Prop :=
  a.length ≤ SmallColumn.labelCost k L ∧ ∀ z : FourierLabel k → ℂ,
    ‖run a (ReachPad hi (input z)) - ReachPad hm (SmallGrowth.intermediate z)‖ ≤
      loss k L * ‖(WithLp.toLp 2 z : SmallGrowth.Vector k)‖

def MapPass (k : ℕ) (hm : width (SmallGrowth.Input k) ≤ n) (ho : labelBits (k+1) ≤ n)
    (c : Circuit n) : Prop :=
  c.length ≤ mapCost k ∧ ∀ z : FourierLabel k → ℂ,
    run c (ReachPad hm (SmallGrowth.intermediate z)) = ReachPad ho (input (branch z))

theorem initial_pass {L : ℕ} (hk : 0 < k) (h : cap k ≤ 2^L)
    (hn : SmallGrowth.room k L ≤ n) (hi : labelBits k ≤ n) (hm : width (SmallGrowth.Input k) ≤ n) :
    ∃ a, InitialPass k L hi hm a :=
  SmallGrowth.initial hk L h ((le_max_left _ _).trans hn) hi hm

theorem map_pass (hk : 0 < k) {L : ℕ} (hn : SmallGrowth.room k L ≤ n)
    (hm : width (SmallGrowth.Input k) ≤ n) (ho : labelBits (k+1) ≤ n) :
    ∃ c, MapPass k hm ho c :=
  SmallGrowth.grow_amplitudes hk ((le_max_right _ _).trans hn) hm ho

end FourierSchur.SmallUniform

end
end

-- Pulse Compact Units
section

/-! # Matrix units and strict flags on each physically routed subword -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseCompact
open HaarPulse HaarLoops HaarTrace HaarPair Collective Finset Tableaux WordCasimir
open HaarTail PulseCoordinate SiteWidth
open scoped Classical InnerProductSpace Matrix ComplexConjugate
attribute [local instance 9000] space_complete
variable {k l g r d : ℕ}

open DigitalPulse (unitMatrix)

theorem takeLeft_flag (p : Pulse g r) (hp : p.which = false) (a : Fin g)
    (s : Finset (Fin k)) (x : Outside s (2*(g*r))) (hx : OutsideOnly (letters r a) s x)
    (y : Word l (2*(g*r))) (b : ℕ) (v : States k l g r) :
    takeLeft p a s x y (routeFlag k l p b a v) =
      if b^2 < s.card then takeLeft p a s x y v else 0 := by
  funext z
  rw [takeLeft_apply,routeFlag_read,routeCount,hp]
  simp only [Bool.false_eq_true,if_false,if_true,length_insert a s x hx,ite_apply,
    Pi.zero_apply,takeLeft_apply]

theorem takeLeft_unit (p : Pulse g r) (hp : p.which = false) (a : Fin g)
    (s : Finset (Fin k)) (x : Outside s (2*(g*r))) (hx : OutsideOnly (letters r a) s x)
    (y : Word l (2*(g*r))) (i j : Fin (2*r)) (v : States k l g r) :
    takeLeft p a s x y (p.inBasis k l (slot r a i) (slot r a j) v) =
      Haar.oriented (p.which && p.dual) (unitMatrix s.card) i j *ᵥ takeLeft p a s x y v := by
  change view (letters r a) s x (first y (routeBasis k l p
      (p.inBasis k l (slot r a i) (slot r a j) v)).val) = _
  rw [← route_unit,collective,hp]
  simp only [Bool.false_and,Haar.oriented,Bool.false_eq_true,if_false,ops]
  change view (letters r a) s x (first y (left (letters r a i) (letters r a j)
    (routeBasis k l p v).val)) = _
  rw [first_left]
  exact view_unit _ _ _ hx i j _

theorem takeRight_flag (p : Pulse g r) (hp : p.which = true) (a : Fin g)
    (s : Finset (Fin l)) (x : Outside s (2*(g*r))) (hx : OutsideOnly (letters r a) s x)
    (y : Word k (2*(g*r))) (b : ℕ) (v : States k l g r) :
    takeRight p a s x y (routeFlag k l p b a v) =
      if b^2 < s.card then takeRight p a s x y v else 0 := by
  funext z
  rw [takeRight_apply,routeFlag_read,routeCount,hp]
  simp only [Bool.false_eq_true,if_false,if_true,length_insert a s x hx,ite_apply,
    Pi.zero_apply,takeRight_apply]

theorem takeRight_unit (p : Pulse g r) (hp : p.which = true) (a : Fin g)
    (s : Finset (Fin l)) (x : Outside s (2*(g*r))) (hx : OutsideOnly (letters r a) s x)
    (y : Word k (2*(g*r))) (i j : Fin (2*r)) (v : States k l g r) :
    takeRight p a s x y (p.inBasis k l (slot r a i) (slot r a j) v) =
      Haar.oriented (p.which && p.dual) (unitMatrix s.card) i j *ᵥ takeRight p a s x y v := by
  change view (letters r a) s x (second y (routeBasis k l p
      (p.inBasis k l (slot r a i) (slot r a j) v)).val) = _
  rw [← route_unit,collective,hp]
  cases hd : p.dual with
  | false =>
    simp only [Bool.true_and,Haar.oriented,Bool.false_eq_true,if_true,if_false,ops]
    change view (letters r a) s x (second y (right (letters r a i) (letters r a j)
      (routeBasis k l p v).val)) = _
    rw [second_right]
    exact view_unit _ _ _ hx i j _
  | true =>
    simp only [Bool.true_and,Haar.oriented,if_true,ops,Collective.dual,_root_.neg_apply,
      Submodule.coe_neg,map_neg,Matrix.neg_mulVec]
    change -(view (letters r a) s x (second y (right (letters r a j) (letters r a i)
      (routeBasis k l p v).val))) = _
    rw [second_right]
    exact congrArg Neg.neg (view_unit _ _ _ hx j i _)

end FourierSchur.PulseCompact

end
end

-- Pulse Route Letters
section

/-!
# Routing a letter into a group key and a local symbol

The bit order is the order of HaarExpand.alphabet, including the set bit.
Only static wire permutations are needed for dyadic groups.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
open FourierSchur.PulseCompact (letters)
namespace FourierSchur.PulseRoute

variable {d g r p w k : ℕ}

theorem prod_width (d w : ℕ) [NeZero d] :
    width (Fin (d*2^w)) = width (Fin d) + w := by
  change Nat.clog 2 (d*2^w) = Nat.clog 2 d+w
  apply le_antisymm
  · apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) d)
  · let N := Nat.clog 2 (d*2^w)
    have e : d*2^w ≤ 2^N := Nat.le_pow_clog (by decide) _
    have hw : w ≤ N := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_mul_of_pos_left _ (NeZero.pos d)).trans e)
    have h : d ≤ 2^(N-w) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos w)
      rwa [← pow_add,Nat.sub_add_cancel hw]
    exact (Nat.add_le_add_right (Nat.clog_le_of_le_pow h) w).trans_eq (Nat.sub_add_cancel hw)

variable [NeZero d]

theorem high_bit (v : Fin (d*2^w)) (i : Fin (width (Fin d))) :
    code (finProdFinEquiv.symm v).1 i =
      code v ⟨i.val+w,by change _ < width (Fin (d*2^w)); rw [prod_width]; omega⟩ := by
  rw [LabelRankBits.code_fin,LabelRankBits.code_fin]
  exact Nat.testBit_div_two_pow _ _

theorem low_bit (v : Fin (d*2^w)) (i : Fin (width (Word w))) :
    code (finProdFinEquiv.symm v).2 i =
      code v ⟨i.val,by change _ < width (Fin (d*2^w)); rw [prod_width]; have := i.isLt.trans_eq (SortedJoin.width_word w); omega⟩ := by
  rw [LabelRankBits.code_fin,LabelRankBits.code_fin]
  change (v.val % 2^w).testBit i.val = v.val.testBit i.val
  rw [Nat.testBit_mod_two_pow,decide_eq_true (i.isLt.trans_eq (SortedJoin.width_word w)),Bool.true_and]

theorem split_cost (d w : ℕ) [NeZero d] :
    HasCost (fun x : Fin (d*2^w) => finProdFinEquiv.symm x) 0 := by
  have a : HasCost (fun x : Fin (d*2^w) => (finProdFinEquiv.symm x).1) 0 :=
    HasCost.rewire (fun i => ⟨i.val+w,by rw [prod_width]; omega⟩)
      (fun x => funext (fun i => (high_bit x i).symm))
  have b : HasCost (fun x : Fin (d*2^w) => (finProdFinEquiv.symm x).2) 0 :=
    HasCost.rewire (fun i => ⟨i.val,by
      rw [prod_width]; have := i.isLt.trans_eq (SortedJoin.width_word w); omega⟩)
      (fun x => funext (fun i => (low_bit x i).symm))
  exact a.pair b

theorem join_cost (d w : ℕ) [NeZero d] :
    HasCost (fun x : Fin d × Word w => finProdFinEquiv x) 0 := by
  apply PrefixCircuit.assemble
  apply From.wires
  intro i
  let u := fun x : Fin d × Word w => x
  have a := From.self u
  have hi := i.isLt.trans_eq (prod_width d w)
  by_cases h : i.val < w
  · let j : Fin (width (Word w)) := ⟨i.val,h.trans_eq (SortedJoin.width_word w).symm⟩
    refine SparseLookup.from_eq (a.snd.bit j) ?_
    intro x
    have e := low_bit (finProdFinEquiv x) j
    rw [Equiv.symm_apply_apply] at e
    exact e
  · let j : Fin (width (Fin d)) := ⟨i.val-w,by omega⟩
    refine SparseLookup.from_eq (a.fst.bit j) ?_
    intro x
    have e := high_bit (finProdFinEquiv x) j
    rw [Equiv.symm_apply_apply] at e
    exact e.trans (congrArg (code (finProdFinEquiv x)) (Fin.ext (Nat.sub_add_cancel (by omega))))

abbrev Symbol (g r : ℕ) := Fin (2*(g*r))
abbrev Input (k g r : ℕ) := Fin k → Symbol g r

def outer (v : Symbol g r) : Fin g := ((HaarExpand.alphabet g r).symm v).2.1

def inner (v : Symbol g r) : Fin (2*r) :=
  let z := (HaarExpand.alphabet g r).symm v
  finProdFinEquiv (z.1,z.2.2)

theorem outer_letters (a : Fin g) (v : Fin (2*r)) : outer (letters r a v) = a :=
  (PulseCompact.range_letters a _).mp ⟨v,rfl⟩

theorem inner_letters (a : Fin g) (v : Fin (2*r)) : inner (letters r a v) = v := by
  change inner (HaarExpand.alphabet g r (PulseCoordinate.letter r a v)) = _
  simp only [inner,Equiv.symm_apply_apply]
  exact finProdFinEquiv.apply_symm_apply v

theorem letters_recover (v : Symbol g r) : letters r (outer v) (inner v) = v := by
  obtain ⟨j,hj⟩ := (PulseCompact.range_letters (outer v) v).mpr rfl
  have e : j = inner v := (inner_letters (outer v) j).symm.trans (congrArg inner hj)
  exact (congrArg (letters r (outer v)) e.symm).trans hj

theorem split_pow (d r : ℕ) [NeZero d] (hr : ∃ w : ℕ, r = 2^w) :
    HasCost (fun x : Fin (d*r) => finProdFinEquiv.symm x) 0 := by
  obtain ⟨w,rfl⟩ := hr
  exact split_cost d w

theorem join_pow (d r : ℕ) [NeZero d] (hr : ∃ w : ℕ, r = 2^w) :
    HasCost (fun x : Fin d × Fin r => finProdFinEquiv x) 0 := by
  obtain ⟨w,rfl⟩ := hr
  exact join_cost d w

theorem decode_cost (p w : ℕ) :
    HasCost (fun x : Symbol (2^p) (2^w) => (outer x,inner x)) 0 := by
  let g := 2^p
  let r := 2^w
  have h := split_pow 2 (g*r) ⟨p+w,(pow_add 2 p w).symm⟩
  have v := (HasCost.snd _ _).comp h
  have f := (split_cost g w).comp v
  have high := (HasCost.fst _ _).comp h
  have low := (HasCost.snd _ _).comp f
  exact ((HasCost.fst _ _).comp f).pair ((join_cost 2 w).comp (high.pair low))

theorem encode_cost (p w : ℕ) :
    HasCost (fun x : Word p × Fin (2*2^w) => letters (2^w) x.1 x.2) 0 := by
  let g := 2^p
  let r := 2^w
  have h := (split_cost 2 w).comp (HasCost.snd (Word p) _)
  have high := (HasCost.fst _ _).comp h
  have low := (HasCost.snd _ _).comp h
  have mid := (join_cost g w).comp ((HasCost.fst _ _).pair low)
  exact (join_pow 2 (g*r) ⟨p+w,(pow_add 2 p w).symm⟩).comp (high.pair mid)

theorem cast_cost {n m : ℕ} (h : n = m) : HasCost (Fin.cast h) 0 := by
  subst m
  exact HasCost.id _

def body (v : Symbol g (2^w)) : Word (w+1) := Fin.cast (pow_succ' 2 w).symm (inner v)

def bodyInv (v : Word (w+1)) : Fin (2*2^w) := Fin.cast (pow_succ' 2 w) v

theorem body_eq (a : Fin g) (z : Fin (2*2^w)) :
    body (letters (2^w) a z) = Fin.cast (pow_succ' 2 w).symm z := by rw [body,inner_letters]

theorem body_cost (p w : ℕ) :
    HasCost (fun x : Symbol (2^p) (2^w) => body x) 0 :=
  (cast_cost (pow_succ' 2 w).symm).comp ((HasCost.snd _ _).comp (decode_cost p w))

theorem outer_cost (p w : ℕ) :
    HasCost (fun x : Symbol (2^p) (2^w) => outer x) 0 :=
  by
    have h := (HasCost.fst _ _).comp (decode_cost p w)
    exact h

end FourierSchur.PulseRoute

end
end

-- Pulse Grid Restore Boxes
section

/-! # Identifying full reconstruction with the joint sampling adjoint -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
open HaarLoops Fock FockDomain FockCoordinate Finset MeasureTheory
variable {g r N : ℕ} [NeZero N] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
set_option synthInstance.maxSize 720
open HermiteState SchwartzMap GridOperators
variable [CompleteSpace V]

def cellValue (f : Point g r → V) (z : Axis g r → ZMod N) :=
  (Grid.spacing N)⁻¹ ^ Fintype.card (Axis g r) • ∫ u in cube z, f u

theorem on_box (N : ℕ) [NeZero N] (z : Axis g r → ZMod N)
    (u : Point g r) (hu : u ∈ cube z) (v : Domain V g r) :
    hybrid N univ u v = cellValue (fun t => read false t v) z := by
  induction v using core_induction with
  | hz => simp [cellValue]
  | ha a b ha hb =>
    simp only [map_add,ha,hb,cellValue,integral_add (on_cube (read_mem false a) z)
      (on_cube (read_mem false b) z),smul_add]
  | hb x n =>
    have ho (i : Axis g r) :
        profile N (i ∈ univ) (n i) (u i) =
          (((Grid.spacing N)⁻¹:ℝ):ℂ) *
            ∫ t in Grid.cell (Grid.spacing N) (Grid.signed (z i)), modeFun (n i) t := by
      simp only [profile,mem_univ,if_true,Grid.projected]
      rw [Grid.reconstruct_on (Grid.spacing_pos N) (mem_image_of_mem _ (mem_univ (z i)))
        (hu i (Set.mem_univ _)),Grid.average,Complex.real_smul]
    have he (t : Point g r) : read false t (atom x n) = (∏ i, modeFun (n i) (t i)) • x := by
      rw [← view_end false,view_atom]
      simp [twist,modeFun]
    rw [hybrid_atom,cellValue]
    simp only [ho,he,prod_mul_distrib,prod_const,card_univ]
    rw [integral_smul_const,cube,volume_pi,Measure.restrict_pi_pi,
      integral_fintype_prod_eq_prod (E:=fun _ : Axis g r => ℝ)
        (fun i => modeFun (n i)),← Complex.coe_smul,smul_smul,Complex.ofReal_pow]

omit [CompleteSpace V] in
theorem off_box (N : ℕ) [NeZero N] (u : Point g r)
    (hu : ∀ z : Axis g r → ZMod N, u ∉ cube z) (v : Domain V g r) :
    hybrid N univ u v = 0 := by
  have h : ∃ i, u i ∉ Grid.box (Grid.spacing N) (univ.image (Grid.signed (N:=N))) := by
    by_contra! he
    have hh (i) : ∃ j : ZMod N, u i ∈ Grid.cell (Grid.spacing N) (Grid.signed j) := by
      obtain ⟨k,hk,hi⟩ := Set.mem_iUnion₂.mp (he i)
      obtain ⟨j,_,rfl⟩ := mem_image.mp hk
      exact ⟨j,hi⟩
    choose z hz using hh
    exact hu z (fun i _ => hz i)
  obtain ⟨i,hi⟩ := h
  induction v using core_induction with
  | hz => exact map_zero _
  | ha a b ha hb => rw [map_add,ha,hb,add_zero]
  | hb x n =>
    have hz : profile N (i ∈ univ) (n i) (u i) = 0 := by
      rw [profile,if_pos (mem_univ _),Grid.projected,Grid.reconstruct_out hi]
    rw [hybrid_atom,prod_eq_zero (mem_univ i) hz,zero_smul]

theorem hybrid_sum (N : ℕ) [NeZero N] (u : Point g r) (v : Domain V g r) :
    hybrid N univ u v =
      ∑ z : Axis g r → ZMod N, (cube z).indicator
        (fun _ => cellValue (fun t => read false t v) z) u := by
  by_cases h : ∃ z : Axis g r → ZMod N, u ∈ cube z
  · obtain ⟨z,hz⟩ := h
    rw [sum_eq_single_of_mem z (mem_univ _),Set.indicator_of_mem hz,on_box N z u hz]
    exact fun w _ hw => Set.indicator_of_notMem
      (fun he => Set.disjoint_left.mp (cube_disjoint hw) he hz) _
  · push Not at h
    rw [off_box N u h,eq_comm]
    exact sum_eq_zero fun z _ => Set.indicator_of_notMem (h z) _

theorem box_pairing (N : ℕ) [NeZero N] (v : Domain V g r) (w : Waves V g r) :
    ⟪hybridField N univ v,w⟫_ℂ =
      ∑ z : Axis g r → ZMod N, ⟪cellValue (fun t => read false t v) z, ∫ x in cube z, w x⟫_ℂ := by
  let K := fun z : Axis g r → ZMod N => innerSL ℂ (cellValue (fun t => read false t v) z)
  let f := fun z : Axis g r → ZMod N => (cube z).indicator (fun x => K z (w x))
  have hi (z) (_ : z ∈ univ) : Integrable (f z) := by
    apply (integrable_indicator_iff (cube_measurable z)).mpr
    exact (K z).integrable_comp (on_cube (Lp.memLp w) z)
  rw [L2.inner_def]
  calc
    _ = ∫ x, ∑ z, f z x := by
      apply integral_congr_ae
      filter_upwards [hybrid_ae N univ v] with u hu
      rw [hu,hybrid_sum,sum_inner]
      refine sum_congr rfl fun z _ => ?_
      unfold f
      by_cases hz : u ∈ cube z
      · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz];rfl
      · rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem hz,inner_zero_left]
    _ = _ := by
      rw [integral_finsetSum univ hi]
      refine sum_congr rfl fun z _ => ?_
      unfold f
      rw [integral_indicator (cube_measurable z),(K z).integral_comp_comm
        (on_cube (Lp.memLp w) z)]
      rfl

theorem box_adjoint (N : ℕ) [NeZero N] (v : Domain V g r) :
    hybridField N univ v = ContinuousLinearMap.adjoint (boxE (Axis g r) N V)
      (boxE (Axis g r) N V (waves false v)) := by
  apply ext_inner_right ℂ
  intro w
  rw [box_pairing,ContinuousLinearMap.adjoint_inner_left,PiLp.inner_apply]
  refine sum_congr rfl fun z _ => ?_
  rw [boxE_apply N _ (waves_ae false v)]
  change ⟪cellValue (fun t => read false t v) z,∫ x in cube z, w x⟫_ℂ =
    ⟪average (fun t => read false t v) z, average w z⟫_ℂ
  rw [cellValue,average,average,inner_smul_left_eq_smul,inner_smul_left_eq_smul,
    inner_smul_right_eq_smul,smul_smul,← mul_pow,← sq,inv_pow (√(Grid.spacing N)) 2,Real.sq_sqrt (Grid.spacing_pos N).le]

end FourierSchur.PulseGrid

end
end

-- Pulse Grid Restore Energy
section

/-! # Fubini and the error of a single fresh coordinate -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
open HaarLoops Fock FockDomain FockCoordinate Finset MeasureTheory
variable {g r N : ℕ} [NeZero N] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
set_option synthInstance.maxSize 720
open HermiteState SchwartzMap GridOperators
variable [CompleteSpace V]

abbrev marginal (m : Axis g r) (f : Point g r → V) (y : Off m → ℝ) :=
  ∫ t, ‖f (join m t y)‖^2

omit [CompleteSpace V] in
theorem marginal_energy (m : Axis g r) (u : Waves V g r) {f : Point g r → V}
    (hf : MemLp f 2 volume) (he : ⇑u =ᵐ[volume] f) :
    Integrable (marginal m f) ∧ (∫ y, marginal m f y) = ‖u‖^2 := by
  let q := fun a : ℝ × (Off m → ℝ) => ‖f (join m a.1 a.2)‖^2
  have hp : Integrable q (volume.prod volume) :=
    ((join_preserving m).integrable_comp_emb (splitPoint m).symm.measurableEmbedding).mpr
      ((memLp_two_iff_integrable_sq_norm hf.1).mp hf)
  refine ⟨hp.integral_prod_right,?_⟩
  rw [← field_energy]
  calc
    _ = ∫ a, q a ∂volume.prod volume := (integral_prod_symm q hp).symm
    _ = ∫ a, ‖f a‖^2 := (join_preserving m).integral_comp' (fun u => ‖f u‖^2)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [he] with a ha
      rw [ha]

omit [CompleteSpace V] in
theorem hybrid_energy (N : ℕ) [NeZero N] (m : Axis g r)
    (s t : Finset (Axis g r)) (v : Domain V g r) :
    let z := marginal m (fun u => hybrid N s u v - hybrid N t u v)
    Integrable z ∧ (∫ y, z y) = ‖hybridField N s v - hybridField N t v‖^2 := by
  exact marginal_energy m _ ((hybrid_mem N s v).sub (hybrid_mem N t v))
    ((Lp.coeFn_sub _ _).trans ((hybrid_ae N s v).sub (hybrid_ae N t v)))

theorem simultaneous_step (N : ℕ) [NeZero N] (m : Axis g r)
    (s t : Finset (Axis g r)) (hs : m ∉ s) (ht : m ∉ t) (v : Domain V g r) :
    ‖hybridField N (insert m s) v - hybridField N (insert m t) v‖ ≤
      ‖hybridField N s v - hybridField N t v‖ := by
  have ha := hybrid_energy N m (insert m s) (insert m t) v
  have hb := hybrid_energy N m s t v
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← ha.2,← hb.2]
  refine integral_mono ha.1 hb.1 (fun y => ?_)
  simp only [marginal,along_insert N s m hs,along_insert N t m ht]
  exact line_contraction N (along_mem N s m y v) (along_mem N t m y v)

omit [CompleteSpace V] in
theorem read_slope (m : Axis g r) (y : Off m → ℝ) (v : Domain V g r) (t : ℝ) :
    HasDerivAt (fun x => read false (join m x y) v)
      (Complex.I • read false (join m t y) (fockMap V g r (Q true m) v)) t := by
  induction v using TensorProduct.induction_on with
  | zero => simp; exact hasDerivAt_const _ _
  | add a b ha hb => simpa only [map_add,smul_add] using! ha.add hb
  | tmul x b =>
    obtain ⟨u,rfl⟩ := (ontoDomain _).surjective b
    have hj (z : ℝ) : Function.update (join m t y) m z = join m z y := by
      ext i
      by_cases hi : i = m
      · subst i;rw [Function.update_self,join_self]
      · rw [Function.update_of_ne hi,show join m t y i = y ⟨i,hi⟩ from join_off m t y ⟨i,hi⟩,
          show join m z y i = y ⟨i,hi⟩ from join_off m z y ⟨i,hi⟩]
    have hd := partial_derivative () (join m t y) u m
    simp only [hj,join_self] at hd
    rw [fock_tmul]
    simp only [read_tmul,PulseCoordinate.eval,LinearMap.comp_apply,← spin_end false,
      Bool.false_eq_true,if_false,spin_empty,act_one,Q,if_true,smul_smul]
    exact hd.smul_const x

omit [CompleteSpace V] in
theorem read_line_continuous (m : Axis g r) (y : Off m → ℝ) (v : Domain V g r) :
    Continuous (fun t => read false (join m t y) v) :=
  continuous_iff_continuousAt.mpr fun t => (read_slope m y v t).continuousAt

omit [CompleteSpace V] in
theorem read_along (m : Axis g r) (y : Off m → ℝ) (v : Domain V g r) :
    Integrable (fun t => ‖read false (join m t y) v‖^2) := by
  have hh := along_mem 1 ∅ m y v
  simp only [hybrid_empty] at hh
  exact GridFourier.square_integrable hh

theorem scalar_gap (N : ℕ) [NeZero N] (hN : Even N) (m : Axis g r)
    (y : Off m → ℝ) (v : Domain V g r) :
    marginal m (fun u => hybrid N ∅ u v - hybrid N {m} u v) y ≤
      Grid.spacing N ^ 2 * (marginal m (fun u => read false u (fockMap V g r (Q true m) v)) y +
        marginal m (fun u => read false u (fockMap V g r (Q false m) v)) y) := by
  let f := fun t => read false (join m t y) v
  let g' := fun t => Complex.I • read false (join m t y) (fockMap V g r (Q true m) v)
  have hg : Continuous g' := continuous_const.smul (read_line_continuous m y _)
  have he (t : ℝ) : ‖g' t‖ = ‖read false (join m t y) (fockMap V g r (Q true m) v)‖ := by
    rw [show g' t = _ from rfl,norm_smul,Complex.norm_I,one_mul]
  have hx (t : ℝ) : t • f t = read false (join m t y) (fockMap V g r (Q false m) v) := by
    rw [read_axis,join_self,Complex.coe_smul]
  have hd : Integrable (fun t => ‖g' t‖^2) := by simp only [he];exact read_along m y _
  have hi : Integrable (fun t => ‖t • f t‖^2) := by simp only [hx];exact read_along m y _
  have h := Grid.reconstruction_error (Grid.spacing_pos N) (N/2) (Grid.spacing_radius hN)
    hg (read_slope m y v) (read_along m y v) hd hi
  have ht (t : ℝ) : hybrid N {m} (join m t y) v =
      Grid.projected N f t := by
    simpa only [f,hybrid_empty,insert_empty_eq] using along_insert N ∅ m (by simp) y v t
  simp only [marginal,ht,hybrid_empty,Grid.projected,Grid.signed_image hN]
  change (∫ t, ‖f t - _‖^2) ≤ _
  have hx' (t : ℝ) : t • read false (join m t y) v =
      read false (join m t y) (fockMap V g r (Q false m) v) := hx t
  simp only [he,hx'] at h
  refine h.trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  rw [div_pow,div_div_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < π^2)]
  have hp : 1 ≤ π^2 := by nlinarith [Real.two_le_pi]
  exact (mul_comm _ _).le.trans (le_mul_of_one_le_right
    (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)) hp)

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Control
section

/-! # Appendix H.1. The two-sector instance of the bracket estimate of F.6

On a pair of fixed width sectors every collective matrix unit preserves
the sector. We can therefore use the constant filtration, with the two
sector bounds for the defining and contragredient blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open TransportNorm TransportBracket Collective Finset
open scoped Matrix
variable {s k l : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def column (s : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Seminorm ℂ (Fin s → H) :=
  let e : (Fin s → H) →ₗ[ℂ] PiLp 2 (fun _ : Fin s => H) :=
    { toFun := WithLp.toLp 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (normSeminorm ℂ _).comp e

theorem column_sq (v : Fin s → H) : column s H v ^ 2 = HaarTrace.energy v :=
  PiLp.norm_sq_eq_of_L2 _ (WithLp.toLp 2 v : PiLp 2 (fun _ : Fin s => H))

theorem column_coordinates (s : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Coordinates (column s H) (normSeminorm ℂ H) := by
  constructor
  · intro i v
    apply (sq_eq_sq₀ (apply_nonneg _ _) (apply_nonneg _ _)).mp
    rw [column_sq,HaarTrace.energy,sum_eq_single_of_mem i (mem_univ _)]
    · rw [Pi.single_eq_same]; rfl
    · intro b _ hb
      simp [hb]
  · intro i v
    apply (sq_le_sq₀ (apply_nonneg _ _) (apply_nonneg _ _)).mp
    rw [column_sq]
    exact single_le_sum (fun b _ => sq_nonneg ‖v b‖) (mem_univ i)

theorem column_phase (a : Fin s → ℂ) (ha : Small a) (v : Fin s → H) :
    column s H (phase a v) ≤ column s H v := by
  apply (sq_le_sq₀ (apply_nonneg _ _) (apply_nonneg _ _)).mp
  rw [column_sq,column_sq]
  apply sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [phase,norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (ha i)

theorem run_column {M : Matrix (Fin s) (Fin s) (HaarTrace.Op H)} {b : ℝ} (hb : 0 ≤ b)
    (h : HaarTrace.BlockBound M b) (v : Fin s → H) :
    column s H (HaarTrace.run M v) ≤ b * column s H v := by
  apply (sq_le_sq₀ (apply_nonneg _ _) (mul_nonneg hb (apply_nonneg _ _))).mp
  rw [mul_pow,column_sq,column_sq]
  exact h v

def orientation (A B : Fin s → Fin s → HaarTrace.Op H) : Bool → Fin s → Fin s → Op H
  | false, i, b => (A i b).toLinearMap
  | true, i, b => -(B b i).toLinearMap

theorem factor_action (A B : Fin s → Fin s → HaarTrace.Op H)
    (a : Bool → ℂ) (δ : ℂ) (v : Fin s → H) :
    act (factor (orientation A B) δ a) v =
      δ • (a false • HaarTrace.run (Matrix.of A)ᵀ v - a true • HaarTrace.run (Matrix.of B) v) := by
  funext i
  rw [Pi.smul_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply]
  simp only [act,factor,mask,Fintype.sum_bool,orientation,Matrix.of_apply,LinearMap.smul_apply,
    LinearMap.add_apply,LinearMap.neg_apply,ContinuousLinearMap.coe_coe,smul_neg,HaarTrace.run,
    Matrix.transpose_apply,smul_sum,smul_add,
    sub_eq_add_neg,sum_add_distrib,sum_neg_distrib]
  apply add_comm

theorem signed_norm {a : Bool → ℂ} (ha : Signed a) (i : Bool) : ‖a i‖ ≤ 1 := by
  rcases ha i with h|h|h <;> simp [h]

theorem orientation_controls (A B : Fin s → Fin s → HaarTrace.Op H)
    (hs : 0 < s) (hA : HaarTrace.BlockBound (Matrix.of A)ᵀ (3*(s:ℝ)))
    (hB : HaarTrace.BlockBound (Matrix.of B) (3*(s:ℝ))) (K : ℕ) :
    Controls (orientation A B) (s:ℂ)⁻¹ (fun _ => ⊤) (column s H) 6 K := by
  refine ⟨by norm_num,column_phase,?_⟩
  intro a ha n _ v _
  refine ⟨fun _ => Submodule.mem_top,?_⟩
  rw [factor_action,map_smul_eq_mul,norm_inv,Complex.norm_natCast]
  have h (i : Bool) (z : Fin s → H) : column s H (a i • z) ≤ column s H z := by
    rw [map_smul_eq_mul]
    exact mul_le_of_le_one_left (apply_nonneg _ _) (signed_norm ha i)
  rw [inv_mul_le_iff₀ (by positivity : (0:ℝ) < s)]
  refine (map_sub_le_add _ _ _).trans ((add_le_add
    ((h false _).trans (run_column (by positivity) hA v))
    ((h true _).trans (run_column (by positivity) hB v))).trans_eq ?_)
  ring

end FourierSchur.OriginalAlphabet

end
end

-- Exterior Power Wire Embed
section

/-! The swap uses alphabet b, with both width promises b. Any alphabet
embedding, including the initial letters, gives exactly the same amplitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace FourierSchur.ExteriorPowerWire
open Tableaux WordCasimir Collective HaarPair HaarTrace PaddedPhysical Finset
open OriginalAlphabet QueryPrecision
open scoped Classical
variable {l n j w b : ℕ}

theorem embed_swap (e : Fin j ↪ Fin b) (hw : w ≤ b) (x : Space l n j w) :
    interaction l n b b false (pad l n e hw x) =
      pad l n e hw (interaction l n j w false x) := by
  simp only [OriginalAlphabet.interaction,Bool.false_eq_true,if_false,swapSum,
    _root_.sum_apply,mul_apply_eq_comp,map_sum]
  symm
  refine Fintype.sum_of_injective _ e.injective _ _ ?_ ?_
  · intro i hi
    apply sum_eq_zero
    intro a _
    have hc : Commute (ops l n b b false a i) (ops l n b b true i a) :=
      different false true (by decide) _ _ _ _
    have he := DFunLike.congr_fun hc.eq (pad l n e hw x)
    rw [mul_apply_eq_comp,mul_apply_eq_comp,pad_absent e hw _ _ _ hi,map_zero] at he
    exact he
  · intro i
    refine Fintype.sum_of_injective _ e.injective _ _ ?_ ?_
    · intro a ha
      rw [pad_absent e hw _ _ _ ha,map_zero]
    · intro a
      rw [pad_ops,pad_ops]

theorem embed_flow (e : Fin j ↪ Fin b) (hw : w ≤ b) {D : ℝ} (hD : 0 < D) (t : ℝ) (x : Space l n j w) :
    evolution (interaction l n b b false) D t (pad l n e hw x) =
      pad l n e hw (evolution (interaction l n j w false) D t x) := by
  have h := OriginalAlphabet.evolution_intertwine (OriginalAlphabet.pad l n e hw)
    (interaction l n j w false) (interaction l n b b false) (embed_swap e hw) D D t hD x
  rw [mul_div_cancel_right₀ _ hD.ne'] at h
  exact h

theorem unit_flow (neg : Bool) (D t : ℝ) (x : Space l n j w) :
    ‖evolution (interaction l n j w neg) D t x‖ = ‖x‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary
    (evolution_unitary (show IsSelfAdjoint (interaction l n j w neg) from
      interaction_self l n j w neg) D t) x

theorem caps (hj : j ≤ b) (x : Space l n j b) (hx : ‖x‖ = 1) :
    l ≤ b^2 ∧ n ≤ b^2 := by
  have hn : x ≠ 0 := by intro h; simp [h] at hx
  have h : j*b ≤ b^2 := by rw [sq]; exact Nat.mul_le_mul_right b hj
  exact ⟨(lengths x hn).1.trans h,(lengths x hn).2.trans h⟩

end FourierSchur.ExteriorPowerWire

end
end

-- Padded Coherence
section

/-! # Coherent retained times and arbitrary reference systems

All columns use the same repetition count. The time value can vary
between columns. The error is independent of the reference dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarPair HaarLoops FockUnitary HaarDynamics HaarFinalParam GridSymbol
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner

variable {k l g r L K d : ℕ} {C a A σ : ℝ}

theorem sum_control {I : Type*} (m n : I → ℝ) (hn : HasSum (fun i => n i ^ 2) 1)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i, 0 ≤ m i ∧ m i ≤ n i * ε) :
    (Summable fun i => m i ^ 2) ∧ Real.sqrt (∑' i, m i ^ 2) ≤ ε := by
  have hl (i : I) : m i^2 ≤ ε^2 * n i^2 := by
    rw [mul_comm,← mul_pow]
    exact pow_le_pow_left₀ (h i).1 (h i).2 _
  have hu := hn.summable.mul_left (ε^2)
  have hs := Summable.of_nonneg_of_le (fun i => sq_nonneg (m i)) hl hu
  have ht := Real.sqrt_le_sqrt (Summable.tsum_le_tsum hl hs hu)
  rw [tsum_mul_left,hn.tsum_eq,mul_one,Real.sqrt_sq hε] at ht
  exact ⟨hs,ht⟩

def discrepancy (k l g r L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b)
    (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ) :
    States k l g r →ₗ[ℂ] Space k l g r D.n :=
  let n := repetitions L A a
  let σ := PaddedTime.scale y n
  let T := Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n (chosen r hg dual))
    (schedule L dual y) σ
  let e := preparation k l g r dual D
  let U := QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y
  (T^n).comp e - e.comp U.toLinearMap

theorem discrepancy_apply (L : ℕ) (A a : ℝ) (hg : ∃ b : ℕ, g = 2^b)
    (dual : Bool) (D : Haar.Design (g*r)) (y : ℝ) (x : States k l g r) :
    let n := repetitions L A a
    let σ := PaddedTime.scale y n
    let T := Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n (chosen r hg dual))
      (schedule L dual y) σ
    discrepancy k l g r L A a hg dual D y x =
      (T^n) (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D x) -
        prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D
          (QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y x) := by
  intro n σ T
  exact LinearMap.sub_apply _ _ _

variable [NeZero g] [NeZero r]

theorem unit_discrepancy
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (dual : Bool) (y : ℝ) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (hψ : SetZero ψ) (hn : ‖ψ‖ = 1)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hy : |y| ≤ ((g*r:ℕ):ℝ)/d)
    (he : (2*(countPower+4+smallPower (A+1) (a+1)*4))^2 ≤ L) :
    ‖discrepancy k l g r L A a (chosen_count hg) dual D y ψ‖ ≤ Real.exp (-A*L) := by
  rw [discrepancy_apply]
  exact continuous_loop (k:=k) (l:=l) (g:=g) (r:=r) (a:=a) (A:=A)
    hg hr dual y D ψ hψ hL ha hl hd hs hC hD hk hk' hn hy he

theorem scaled_discrepancy
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (dual : Bool) (y : ℝ) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (hψ : SetZero ψ)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hy : |y| ≤ ((g*r:ℕ):ℝ)/d)
    (he : (2*(countPower+4+smallPower (A+1) (a+1)*4))^2 ≤ L) :
    ‖discrepancy k l g r L A a (chosen_count hg) dual D y ψ‖ ≤ ‖ψ‖ * Real.exp (-A*L) := by
  by_cases h0 : ψ = 0
  · rw [h0,map_zero,norm_zero,norm_zero,zero_mul]
  have hn : (‖ψ‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
  let c := (‖ψ‖:ℂ)⁻¹
  have hu : ‖c • ψ‖ = 1 := by
    unfold c
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have hx := unit_discrepancy (k:=k) (l:=l) (g:=g) (r:=r) (a:=a) (A:=A)
    (L:=L) (K:=K) (d:=d) (C:=C) hg hr dual y D (c • ψ) (hψ.smul c) hu
    hL ha hl hd hs hC hD hk hk' hy he
  rw [map_smul,norm_smul] at hx
  have hc : ‖c‖ = ‖ψ‖⁻¹ := by rw [show c = (‖ψ‖:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  rw [hc] at hx
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr h0)).mp hx

theorem continuous_coherent {I : Type*}
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (dual : Bool) (y : I → ℝ) (D : Haar.Design (g*r)) (ψ : I → States k l g r)
    (hψ : ∀ i, SetZero (ψ i)) (hn : HasSum (fun i => ‖ψ i‖^2) 1)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hy : ∀ i, |y i| ≤ ((g*r:ℕ):ℝ)/d)
    (he : (2*(countPower+4+smallPower (A+1) (a+1)*4))^2 ≤ L) :
    let v := fun i => discrepancy k l g r L A a (chosen_count hg) dual D (y i) (ψ i)
    (Summable fun i => ‖v i‖^2) ∧ Real.sqrt (∑' i, ‖v i‖^2) ≤ Real.exp (-A*L) := by
  intro v
  exact sum_control (fun i => ‖v i‖) (fun i => ‖ψ i‖) hn (Real.exp_pos (-A*L)).le
    (fun i => ⟨norm_nonneg (v i),
      scaled_discrepancy (k:=k) (l:=l) (g:=g) (r:=r) (a:=a) (A:=A)
        hg hr dual (y i) D (ψ i) (hψ i) hL ha hl hd hs hC hD hk hk' (hy i) he⟩)

end FourierSchur.PaddedPhysical

end
end

-- Recursion Node Batch Receipt
section

/-! Per-site compilation of all physical changes of basis. The circuit
that realizes the subspace operator supplies the ordinary and tensor
transcript used to compute its price. Repeated sites and calls are kept. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call Sector Bounded Shift)
open InteractionLayerPrice (peak)
open QueryPhysical (Library squares squares_append)
variable {L m W J b P : ℕ} {A δ : ℝ} {q : Site} {lib : Library} {w : ℕ → ℝ}

theorem batch_alphabet (hL : 100 ≤ L) (hq : q.Valid L m W)
    (a : Call) (ha : a ∈ batch L m J q) : 2 ≤ a.change.alphabet := by
  cases q with
  | small => contradiction
  | leaf => contradiction
  | extend u s v =>
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,hi⟩ := hq
    obtain ⟨hl,hu,_⟩ := RowRecursionPrice.scale hi
    obtain ⟨_,hd,_,_,_,_,_,hr,_⟩ := RowRecursionPrice.cut_ok hi
    have hs := hi.extend
    simp only [RowRecursionPrice.changes,List.mem_cons,List.not_mem_nil,or_false] at hc
    change 2 ≤ c.alphabet
    rcases hc with rfl|rfl|rfl|rfl <;> dsimp only <;> omega
  | perm r v inv =>
    obtain ⟨_,_,_,h₁,h₂,h₃⟩ := hq
    exact RowHalvingPaid.alphabet (J:=J) (M:=min m (r*v)) (L:=L) (r:=r) (v:=v)
      ⟨by omega,h₁,h₂,h₃,min_le_right _ _⟩ a ha

theorem batch_size (hL : 100 ≤ L) (hb : 16*(InitCapacity.factor A 2+1) ≤ (L:ℝ))
    (ht : timed L m A J b q) : (batch L m J q).length ≤ L^2 := by
  have hl : 4 ≤ L^2 := by nlinarith
  cases q with
  | small => exact Nat.zero_le _
  | leaf => exact Nat.zero_le _
  | extend u s v => simpa [batch,RowRecursionPrice.changes] using hl
  | perm r v inv =>
    obtain ⟨_,_,hj,hw,_,hn,_⟩ := ht
    have hv := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg L)
    have hh : 2*(J:ℝ)+4 ≤ (L:ℝ)^2 := by
      have hi : (J:ℝ) ≤ b := Nat.cast_le.mpr hj
      have hx : 100 ≤ (L:ℝ) := by exact_mod_cast hL
      linarith only [hv,hi,hw,hx,Nat.cast_nonneg (α:=ℝ) b]
    rw [batch,hn]
    exact_mod_cast hh

def Devices (lib : Library) (P : ℕ) (δ : ℝ) (a : Call) : Prop :=
  ∀ h : 1 ≤ a.change.alphabet, Sector lib a.change.cap a.change.alphabet
    a.change.limit h (Real.exp (-Real.pi*a.z)) (a.change.cap*P) (a.change.cap*P)
      (peak a.change.cap a.D P) δ

theorem bounded_flat {xs : List Call} {T : Call → List ℕ} {M : ℕ} {H : ℝ}
    (h : ∀ a ∈ xs, Bounded M H (T a)) :
    Bounded (xs.length*M) H (xs.flatMap T) := by
  induction xs with
  | nil => simp [Bounded,squares]
  | cons x xs ih =>
    rw [List.length_cons,List.flatMap_cons,Nat.succ_mul,Nat.add_comm (_*_)]
    exact (h x List.mem_cons_self).join (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem charge_flat (xs : List Call) (T : Call → List ℕ) (w : ℕ → ℝ) (M : ℕ) :
    (xs.map (fun a => (M:ℝ) + ((T a).map w).sum)).sum =
      ((xs.length*M:ℕ):ℝ) + ((xs.flatMap T).map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,List.flatMap_cons,
      List.map_append,List.sum_append]
    push_cast
    ring

theorem make_receipt (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hb : 16*(InitCapacity.factor A 2+1) ≤ (L:ℝ))
    (hq : q ∈ program L m W) (ht : timed L m A J b q)
    (hp : ∀ a ∈ batch L m J q, Devices lib P δ a) :
    ∃ T : Call → List ℕ,
      let z := batch L m J q
      let M := q.cap m * P
      Receipt m (L^2*P) q ⟨q.cap m,q.divisor m,z.flatMap T,z.length*M⟩ ∧
      ∀ a ∈ z, ∀ h : 1 ≤ a.change.alphabet, Shift lib a.change.cap a.change.alphabet
        a.change.limit h (Real.exp (-Real.pi*a.z)) M δ (T a) := by
  have hv := (schedule (by omega : 4 ≤ L) hw hw' hm).1 q hq
  have hd := (geometry q hv).1
  have hu (a : Call) (ha : a ∈ batch L m J q) :
      ∃ t, Bounded (q.cap m*P) (peak (q.cap m) (q.divisor m) P) t ∧
      ∀ h : 1 ≤ a.change.alphabet, Shift lib a.change.cap a.change.alphabet
        a.change.limit h (Real.exp (-Real.pi*a.z)) ((q.cap m*P:ℕ):ℝ) δ t := by
    have ha' := batch_alphabet hL hv a ha
    obtain ⟨t,hg,hc⟩ := RowHalvingScale.shift ha' (Real.exp_pos _)
      (hp a ha (by omega))
    obtain ⟨h₁,_,_,h₂,_⟩ := batch_valid hL hw hw' hm he hq ht a ha
    rw [h₁] at hg
    refine ⟨t,⟨hg.1,?_⟩,fun _ => by rw [← h₁]; exact hc⟩
    intro x hx
    exact (hg.2 x hx).trans (mul_le_mul_of_nonneg_right (max_le_max le_rfl
      (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hd)
        (Nat.cast_le.mpr h₂))) (by positivity))
  choose! T hu' using hu
  refine ⟨T,?_⟩
  intro z M
  have ht' := bounded_flat (xs:=z) (T:=T) (fun a ha => (hu' a ha).1)
  have hh : z.length*M ≤ q.cap m * (L^2*P) :=
    (Nat.mul_le_mul_right _ (batch_size hL hb ht)).trans_eq (by ring)
  refine ⟨⟨rfl,rfl,ht'.1.trans hh,hh,?_⟩,fun a ha => (hu' a ha).2⟩
  intro x hx
  have hl : P ≤ L^2*P := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  exact (ht'.2 x hx).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) (by positivity))

end FourierSchur.RecursionNode

end
end

-- Recursion Node Global Row
section

/-! The uncontrolled extension used by the recursion in Algorithm 5.1.
This accounting includes both capacity changes and the upper split.
The four basis changes remain visible, one charge per occurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FourierSchur.RecursionNode
open RowRecursionPrice (Input width delta rows changes Change linearCost)
open RowRecursionChild (cap)
open RowRecursionCosts (boundary_le length_le split_le fee_poly)
open AppendRoute (fee)
variable {L M u s w : ℕ}

def rowRate (L : ℕ) (C : ℝ) (c : ℕ) :=
  24 * 15000000 * (2*|(1:ℝ)|+3)^3 * (L:ℝ)^3 + |C| * (L:ℝ)^c

theorem row_local_le (hi : Input L M u s w) (he : (M:ℝ) ≤ Real.exp L)
    (G : Change → ℝ) (C : ℝ) (c : ℕ) :
    RecursionNodeRows.localCost L M u s w G 0 C c ≤
      M * rowRate L C c + ((changes L M u s w).map fun x => |G x|).sum := by
  let d := 2*delta L u
  let v := width M u w
  let h := s-u
  have hu := hi.site
  have hs := hi.upper
  have hm := (RowRecursionPrice.scale hi).2.2.2
  have hn : d*v ≤ M := (RowRecursionPrice.boundary_ok hi).2.2
  have hd : d ≤ u := by
    have := (RowRecursionPrice.cut_ok hi).2.2.1
    unfold d; omega
  have hh : d+h ≤ 2*M := by unfold h; omega
  have hf : (1:ℝ) ≤ fee M := by
    exact_mod_cast (show 0 < fee M by unfold fee; positivity)
  have hl : (RowRecursionLength.cost M:ℝ) ≤ fee M := by exact_mod_cast length_le M
  have hp : (RowRecursion.splitPrice M:ℝ) ≤ 3*(fee M:ℝ) := by exact_mod_cast split_le M
  have hj : (RowRecursionInsert.price M d h v:ℝ) ≤ 8*(fee M:ℝ) :=
    by exact_mod_cast RowRecursion.insert_le hm hn h
  have ht : (RowRecursionBoundary.price M (cap M u w) u:ℝ) ≤ fee M := by
    exact_mod_cast boundary_le hm (show cap M u w ≤ M from min_le_left _ _) (by omega : u ≤ 2*M)
  have ha : (RowRecursionBoundary.price M (d*v) d:ℝ) ≤ fee M :=
    by exact_mod_cast boundary_le hm hn (by omega : d ≤ 2*M)
  have hb : (RowRecursionBoundary.price M (cap M (d+h) v) (d+h):ℝ) ≤ fee M :=
    by exact_mod_cast boundary_le hm (show cap M (d+h) v ≤ M from min_le_left _ _) hh
  have hv : C*(d*v:ℕ)*(L:ℝ)^c ≤ |C| *M*(L:ℝ)^c :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (le_abs_self _) (Nat.cast_le.mpr hn) (by positivity) (abs_nonneg _))
      (by positivity)
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L from le_trans (by decide) hi.scale)
  have hw := fee_poly hL (B:=1) (by simpa only [one_mul] using he : (M:ℝ) ≤ Real.exp (1*L))
  simp only [RecursionNodeRows.localCost,RecursionNodeRows.charge,linearCost,RowRecursion.linearPrice,
    RowRecursion.suffixPrice,changes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,rowRate]
  rw [Nat.cast_mul 2 (fee M),Nat.cast_ofNat]
  linarith only [hf,hl,hp,hj,ht,ha,hb,hv,hw,le_abs_self (G ⟨M,u,w,false⟩),
    le_abs_self (G ⟨M,d,v,true⟩),le_abs_self (G ⟨M,rows L u s,v,false⟩),
    le_abs_self (G ⟨M,s,w,true⟩)]

end FourierSchur.RecursionNode

end
end

-- Recursion Node Print Address
section

/-! Random access to the emitted table. The input ordinal is binary, even
when it exceeds the table length. Equal child capacities and equal sites
are still accessible by different ordinals. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

open RowHalvingPrint (Token)

section
variable {α β : Type} [Data α]

def locate (z : β) (xs : Rows β) (i : ℕ) := xs.vals[min i xs.vals.length]?.getD z

theorem locate_fast [Data β] (z : β) {xs : α → Rows β} {i : α → ℕ}
    (hx : Fast xs) (hi : Fast i) : Fast (fun a => locate z (xs a) (i a)) := by
  have hn : Small (fun a => (xs a).vals.length) :=
    writes_length (e:=code) (xs:=fun a => (xs a).vals) hx
  have hj := SmallUniform.small_of_cap (least_fast hi hn.binary) hn (fun _ => min_le_right _ _)
  exact TMIndex.get z hx hj.digits

theorem locate_eq (z : β) (xs : Rows β) (i : ℕ) (hi : i < xs.vals.length) :
    locate z xs i = xs.vals[i] := by
  rw [locate,min_eq_left hi.le,List.getElem?_eq_getElem hi]
  rfl

end

def blank : Record := (0,0,0,⟨[]⟩,⟨[]⟩)
def noSite : Statement := (.small,⟨[]⟩)
def noCall : Token := ((0,0,0,false),0,0,0)

def childKey (r : Record) (i : ℕ) :=
  let z := locate (0,0) r.2.2.2.2 i
  (r.2.2.1+7,z.1,z.2)
def basisKey (r : Record) (i j : ℕ) :=
  let z := locate noSite r.2.2.2.1 i
  (r.2.2.1+4,z.1,locate noCall z.2 j)

theorem childKey_fast :
    Fast (fun x : Rows Record × ℕ × ℕ => childKey (locate blank x.1 x.2.1) x.2.2) := by
  have h := fast_id (α:=Rows Record × ℕ × ℕ)
  have r := locate_fast blank h.fst h.snd.fst
  have v := locate_fast (0,0) r.snd.snd.snd.snd h.snd.snd
  exact (nplus r.snd.snd.fst (fast_const 7)).pair (v.fst.pair v.snd)

theorem basisKey_fast :
    Fast (fun x : Rows Record × ℕ × ℕ × ℕ =>
      basisKey (locate blank x.1 x.2.1) x.2.2.1 x.2.2.2) := by
  have h := fast_id (α:=Rows Record × ℕ × ℕ × ℕ)
  have r := locate_fast blank h.fst h.snd.fst
  have s := locate_fast noSite r.snd.snd.snd.fst h.snd.snd.fst
  exact (nplus r.snd.snd.fst (fast_const 4)).pair
    (s.fst.pair (locate_fast noCall s.snd h.snd.snd.snd))

theorem childKey_eq {L m W : ℕ} (h : usable L m W) (a i : ℕ)
    (hi : i < (fourierChildren L m W).length) :
    childKey (record L m W a) i = (a+7,(fourierChildren L m W)[i]) := by
  change (a+7,locate (0,0) ⟨edges L m W⟩ i) = _
  rw [edges_eq h]
  exact congrArg (Prod.mk (a+7)) (locate_eq (0,0) ⟨fourierChildren L m W⟩ i hi)

theorem basisKey_eq {L m W : ℕ} (h : usable L m W) (a i j : ℕ)
    (hi : i < (program L m W).length)
    (hj : j < (tickets L m (a+4) (program L m W)[i]).length) :
    basisKey (record L m W a) i j =
      (a+4,(program L m W)[i],(tickets L m (a+4) (program L m W)[i])[j]) := by
  have ht : i < ((program L m W).map (statement L m a)).length := by simpa using hi
  simp only [basisKey,record,planList,if_pos h]
  rw [locate_eq _ _ i ht]
  simp only [List.getElem_map,statement]
  exact congrArg (fun z => (a+4,(program L m W)[i],z))
    (locate_eq noCall ⟨tickets L m (a+4) (program L m W)[i]⟩ j hj)

end FourierSchur.RecursionNodePrint

end
end

-- Recursion Node Print Report
section

/-! Alignment of the printed chronology with the ledger of circuit charges. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

variable {L m W d a : ℕ}

theorem site_order (h : usable L m W) (a : ℕ) :
    ((record L m W a).2.2.2.1.vals.map Prod.fst) = program L m W := by
  simp only [record,planList,if_pos h,List.map_map,Function.comp_def,statement]
  exact List.map_id _

theorem child_list (h : usable L m W) (a : ℕ) :
    (record L m W a).2.2.2.2.vals = fourierChildren L m W := edges_eq h

theorem all_records (h : usable L m W) (d a : ℕ) :
    ∀ z ∈ table L d m W a, usable L z.1 z.2.1 ∧
      z.2.2.2.1.vals.map Prod.fst = program L z.1 z.2.1 ∧
      z.2.2.2.2.vals = fourierChildren L z.1 z.2.1 := by
  induction d generalizing m W a with
  | zero =>
    intro z hz
    rw [table,line_valid h] at hz
    change z ∈ [record L m W a] at hz
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨h,site_order h a,child_list h a⟩
  | succ d ih =>
    intro z hz
    rw [table_next h] at hz
    rcases List.mem_append.mp hz with h₁|h₂
    · obtain rfl := List.mem_singleton.mp h₁
      exact ⟨h,site_order h a,child_list h a⟩
    · obtain ⟨i,hi,hz⟩ := List.mem_flatMap.mp h₂
      exact ih (child_usable h hi).1 (a+7) z hz

theorem ledger_order {A : ℝ} {p : Deck} (t : Tree L d m W A p)
    (h : usable L m W) (a : ℕ) (ha : A = (a:ℝ)) (G : RecursionNode.Request → ℝ) :
    (table L d m W a).map Prod.fst = (p.ledger G).map Prod.fst := by
  induction t generalizing a with
  | @grow d m W A k J b ps steps children hc ih =>
    subst A
    rw [table_next h]
    simp only [Deck.merge,List.map_cons,List.map_flatMap,
      List.cons_append,List.nil_append]
    refine congrArg (List.cons m) ?_
    apply List.flatMap_congr
    intro i hi
    exact ih i hi (child_usable h hi).1 (a+7) (by simp)

theorem ledger_agreement {A : ℝ} {p : Deck} (t : Tree L d m W A p)
    (h : usable L m W) (a : ℕ) (ha : A = (a:ℝ)) (G : RecursionNode.Request → ℝ) :
    (table L d m W a).length = (p.ledger G).length := by
  simpa only [List.length_map] using congrArg List.length (ledger_order t h a ha G)

end FourierSchur.RecursionNodePrint

end
end

-- Small Uniform Book Cost
section

/-! # Binary computation of the score and corner workspace -/
set_option autoImplicit false
set_option maxHeartbeats 180000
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

open SmallCornersBits (cap)
open BitCircuit (width)
variable {α : Type} [Data α] {x y : α → ℕ}

theorem score_price_fast (hx : Fast x) (hy : Fast y) :
    Fast (fun q => SmallProbability.scorePrice (x q) (y q)) := by
  have hw := nplus (bits_small.binary.comp hx) (fast_const 3)
  have hv := nplus hw (fast_const 1)
  have hm := nplus (nplus (fast_const 2) (nprod (fast_const 16) (npow hv 3)))
    (nprod (fast_const 8) (npow hv 2))
  have hg := nprod hw (fast_const 2)
  have hc := nplus (nplus hg hg) hm
  have hd := nplus (nplus hc hc) hm
  have hp := nplus hy (fast_const 1)
  have ht := nprod hp (fast_const 3)
  have hf := nplus (nplus (nplus hd hd) (division_cost_fast hw hy)) (nprod hp (fast_const 2))
  have he := nplus (nplus hf (fast_const 2)) ht
  have hu := nplus (nprod (fast_const 2) hy) (fast_const 2)
  have hj := nprod hu (fast_const 2)
  have hM := nplus (nplus hj hj) (nprod (fast_const 16) (npow (nplus hu (fast_const 1)) 3))
  exact nplus (nplus (nplus (fast_const 2) (nprod (cap_fast.comp hx) (nplus he hM))) (fast_const 2)) ht

theorem column_space_fast (hx : Fast x) (hy : Fast y) :
    Fast (fun q => SmallColumn.space (x q) (y q)) := by
  simp only [SmallColumn.space,SmallCost.scores_width]
  have hp := address_precision_fast.comp hy
  have hn := cap_fast.comp hx
  exact nplus (nprod hn (nplus hp (fast_const 1)))
    (max_fast (nprod (fast_const 16) (score_price_fast hx hp)) (prepare_price_fast hn hy))

theorem slot_width_fast : Fast (fun k => width (SmallGrowth.Slot k)) := index_fast.comp cap_fast

theorem cell_width_fast : Fast (fun k => width (SmallGrowth.CellPos k)) :=
  nplus bits_small.binary bits_small.binary

theorem item_width_fast : Fast (fun k => width (SmallCornersBits.Item k)) :=
  nplus (fast_const 1) cell_width_fast

theorem book_width_fast : Fast (fun k => width (SmallCornersBits.Data k)) := by
  simp only [SmallCornersBits.Data,SmallCornersBits.Line,BitCircuit.width_product,
    BitCircuit.width_function,Fintype.card_fin]
  have h := nprod cap_fast item_width_fast
  exact nplus h h

theorem path_width_fast : Fast (fun k => width (SmallValid.Path k)) :=
  nprod (fast_id (α:=ℕ)) (nplus index_fast index_fast)

theorem label_space_fast (hx : Fast x) (hy : Fast y) :
    Fast (fun q => SmallColumn.labelSpace (x q) (y q)) :=
  nplus (book_width_fast.comp hx) (max_fast
    (nplus (path_width_fast.comp hx) (nplus (fast_const (16*0:ℕ)) (diagram_room_fast.comp hx)))
    (column_space_fast hx hy))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Growth Run
section

/-! # Superposed growth at a fixed width and the corresponding binary gate printer -/
set_option autoImplicit false
set_option maxHeartbeats 240000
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

open SmallCycleControl (registers wires off off_injective)
open SmallGrowth (loss loss_nonneg)
open SmallLayer (before src branched Vec)
open SmallFourier (branch)
open SmallYoung (input)
open SmallCornersBits (cap)
open Tableaux (FourierLabel)
open BitCircuit (width)
open SchurControl (carry store)
variable {L : ℕ} {hi : labelBits k ≤ n} {hm : width (SmallGrowth.Input k) ≤ n}
  {ho : labelBits (k+1) ≤ n}

theorem growth_pair {a c : Circuit n} (ha : InitialPass k L hi hm a)
    (hc : MapPass k hm ho c) (z : FourierLabel k → ℂ) :
    ‖run (a++c) (ReachPad hi (input z)) -
      ReachPad ho (input (branch z))‖ ≤ loss k L * ‖input z‖ := by
  rw [run_append,← hc.2 z,← map_sub,LinearIsometryEquiv.norm_map,SmallYoung.input_norm]
  exact ha.2 z

def growth (k : ℕ) (a c : Circuit n) := carry (registers k) (a++c)

theorem growth_length {a c : Circuit n} (ha : InitialPass k L hi hm a) (hc : MapPass k hm ho c) :
    (growth k a c).length ≤ SmallGrowth.cost k L := by
  rw [growth,SchurControl.length,List.length_append]
  exact Nat.add_le_add ha.1 hc.1

theorem growth_run (hx : before k ≤ registers k+n) (hy : wires k ≤ registers k+n)
    {a c : Circuit n} (ha : InitialPass k L hi hm a) (hc : MapPass k hm ho c) (x : Vec (k+1)) :
    ‖run (growth k a c) (src hx x) - ReachPad hy (branched x)‖ ≤ loss k L * ‖x‖ := by
  have e := SmallGrowth.carry_bound off (off_injective k) hi ho
    (fun d => input (SmallFourier.source x d))
    (fun d => input (branch (SmallFourier.source x d)))
    (a++c) (loss_nonneg k L) (fun _ => growth_pair ha hc _)
  have hx' : ‖store off (fun d => input (SmallFourier.source x d))‖ = ‖x‖ :=
    (SmallLayer.first k).norm_map x
  rw [hx'] at e
  exact e

theorem uniform_growth {u w : ℕ → ℕ} (hu : Fast u) {A C : ∀ q, Circuit (w q)}
    (hA : Uniform parameters w A) (hC : Uniform parameters w C) :
    Uniform parameters (fun q => registers (u q) + w q) (fun q => growth (u q) (A q) (C q)) :=
  carry_uniform (TMAdjoint.uniform_append hA hC) (registers_fast.comp hu)

end FourierSchur.SmallUniform

end
end

-- Pulse Compact Power
section

/-! # The routed physical group exponential is the tensor-call target -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 140000
noncomputable section
namespace FourierSchur.PulseCompact
open HaarPulse HaarLoops HaarTrace Finset Tableaux PulseCoordinate HighestWeight
open DigitalPulse (unitMatrix ideal word_target)
open scoped Classical Matrix Matrix.Norms.L2Operator
attribute [local instance 9000] space_complete
variable {k l g r n : ℕ}

theorem exp_read {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E] [Fintype I] [DecidableEq I]
    (F : E →ₗ[ℂ] (I → ℂ)) (A : E →L[ℂ] E) (B : Matrix I I ℂ)
    (h : ∀ v, F (A v) = B *ᵥ F v) (v : E) :
    F (NormedSpace.exp A v) = NormedSpace.exp B *ᵥ F v := by
  let L : (E →L[ℂ] E) →ₗ[ℂ] (I → ℂ) :=
    F.comp (ContinuousLinearMap.apply ℂ E v).toLinearMap
  let R : Matrix I I ℂ →ₗ[ℂ] (I → ℂ) :=
    { toFun := fun X => X *ᵥ F v
      map_add' := fun X Y => Matrix.add_mulVec _ _ _
      map_smul' := fun c X => Matrix.smul_mulVec _ _ _ }
  have hp (m : ℕ) : L (A^m) = R (B^m) := by
    change F ((A^m) v) = (B^m) *ᵥ F v
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',mul_apply_eq_comp,h,ih,Matrix.mulVec_mulVec,pow_succ']
  have hl := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) A).map L L.continuous_of_finiteDimensional
  have hr := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) B).map R R.continuous_of_finiteDimensional
  simp only [Function.comp_def,map_smul,hp] at hl hr
  exact hl.unique hr

end FourierSchur.PulseCompact

end
end

-- Pulse Route Data
section

/-!
# The word-wide group bank

The mask is a vector of group numbers, one per input letter. A single sort
of these numbers and the slot requests produces all within-group ranks and
all group lengths. Two batched joins move the payload and detect which
positions need to stay in the spectator register on overflow.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open FourierSchur.RoutingRecord
open FourierSchur.PulseSparse (Requests codeQ key stop)
namespace FourierSchur.PulseRoute

variable {k m B p w : ℕ}

abbrev Source (p w k : ℕ) := Input k (2^p) (2^w)
abbrev Count (n : ℕ) := Word (widthN n)
abbrev Key (p n : ℕ) := Word (p+1+widthN n)
abbrev Layout (p w k m B : ℕ) :=
  ((Fin m → Word (p+1)) × (Fin k → Word p × Count (k+m) × Word (w+1))) ×
    (Fin m → Count (k+m) × (Fin B → Word (w+1)))

def mask (x : Source p w k) (i : Fin k) := outer (x i)

def tape (q : Requests p m) (x : Source p w k) : Fin (k+m) → Word (p+1) :=
  Fin.append (fun i => key (mask x i)) (codeQ q)

def position (q : Requests p m) (x : Source p w k) (i : Fin k) : Count (k+m) :=
  rank (tape q x) (Fin.castAdd m i)

def length (q : Requests p m) (x : Source p w k) (s : Fin m) : Count (k+m) :=
  if decide (codeQ q s < stop p) then rank (tape q x) (Fin.natAdd k s) else 0

def num (n j : ℕ) : Count n := ⟨min j n,(min_le_right _ _).trans_lt (room n)⟩

def index (q : Requests p m) (x : Source p w k) (i : Fin k) : Key p (k+m) :=
  zipKey (key (mask x i),position q x i)

def fit (B : ℕ) (q : Requests p m) (x : Source p w k) (s : Fin m) : Bool :=
  !(decide (num (k+m) B < length q x s))

def destination (q : Requests p m) (x : Source p w k) (s : Fin m) (j : Fin B) : Key p (k+m) :=
  zipKey ((if j.val ≤ k+m then if fit B q x s then codeQ q s else stop p else stop p),
    num (k+m) j.val)

def cells (B : ℕ) (q : Requests p m) (x : Source p w k) (i : Fin (m*B)) : Key p (k+m) :=
  destination q x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

def original (q : Requests p m) (x : Source p w k) (i : Fin k) :=
  (index q x i,body (x i))

def payload (B : ℕ) (q : Requests p m) (x : Source p w k) (i : Fin (m*B)) :=
  (lookup (original q x) (cells B q x) i).2

def placed (B : ℕ) (q : Requests p m) (x : Source p w k) (i : Fin (m*B)) :=
  (cells B q x i,payload B q x i)

def back (B : ℕ) (q : Requests p m) (x : Source p w k) :=
  lookup (placed B q x) (index q x)

def spill (B : ℕ) (q : Requests p m) (x : Source p w k) (i : Fin k) :=
  if (back B q x i).1 then (0 : Word (w+1)) else body (x i)

def bank (B : ℕ) (q : Requests p m) (x : Source p w k) : Layout p w k m B :=
  ((codeQ q,fun i => (mask x i,position q x i,spill B q x i)),
    fun s => (length q x s, fun j => payload B q x (finProdFinEquiv (s,j))))

def allGroups (p : ℕ) : Requests p (2^p) := fun a => some a

def dense (B : ℕ) (x : Source p w k) := bank B (allGroups p) x

def packed (a : Word p) (x : Source p w k) :=
  (PulseCompact.order k (PulseCompact.letters (2^w) a)).symm x

theorem packed_insert (a : Word p) (x : Source p w k) :
    PulseCompact.insert (PulseCompact.letters (2^w) a) (packed a x).1
      (packed a x).2.1.val (packed a x).2.2 = x :=
  (PulseCompact.order k (PulseCompact.letters (2^w) a)).apply_symm_apply x

theorem packed_mem (a : Word p) (x : Source p w k) (i : Fin k) :
    i ∈ (packed a x).1 ↔ mask x i = a := by
  have h := PulseCompact.mask_insert (PulseCompact.letters (2^w) a) (packed a x).1
    (packed a x).2.1.val (packed a x).2.1.property (packed a x).2.2
  rw [packed_insert] at h
  rw [← h]
  simp only [PulseCompact.mask,Finset.mem_filter,Finset.mem_univ,true_and]
  exact PulseCompact.range_letters a _

theorem packed_at (a : Word p) (x : Source p w k) (j : Fin (packed a x).1.card) :
    x ((packed a x).1.orderIsoOfFin rfl j).val =
      PulseCompact.letters (2^w) a ((packed a x).2.2 j) := by
  have h := PulseCompact.inside (PulseCompact.letters (2^w) a) (packed a x).1
    (packed a x).2.1.val (packed a x).2.2 j
  rwa [packed_insert] at h

end FourierSchur.PulseRoute

end
end

-- Pulse Grid Restore Core
section

/-! # Telescoping joint reconstruction without a factor for each grid point -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
open HaarLoops Fock FockDomain FockCoordinate Finset MeasureTheory
variable {g r N : ℕ} [NeZero N] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
set_option synthInstance.maxSize 720
open HermiteState SchwartzMap GridOperators
variable [CompleteSpace V]

omit [CompleteSpace V] in
theorem read_marginal (m : Axis g r) (v : Domain V g r) :
    let z := marginal m (fun u => read false u v)
    Integrable z ∧ (∫ y, z y) = ‖v‖^2 := by
  have h := marginal_energy m _ (read_mem false v) (waves_ae false v)
  have he : ‖waves false v‖ = ‖v‖ := (measureBasis false).norm_map v
  rw [he] at h
  exact h

theorem one_axis_restore (N : ℕ) [NeZero N] (hN : Even N) (m : Axis g r)
    (v : Domain V g r) :
    ‖hybridField N ∅ v - hybridField N {m} v‖ ≤
      Grid.spacing N * (‖fockMap V g r (Q false m) v‖ + ‖fockMap V g r (Q true m) v‖) := by
  have h := hybrid_energy N m ∅ {m} v
  have hp := read_marginal m (fockMap V g r (Q true m) v)
  have hx := read_marginal m (fockMap V g r (Q false m) v)
  have hi := integral_mono h.1 ((hp.1.add hx.1).const_mul (Grid.spacing N ^2))
    (fun y => scalar_gap N hN m y v)
  simp only [Pi.add_apply] at hi
  rw [h.2,integral_const_mul,integral_add hp.1 hx.1,hp.2,hx.2] at hi
  have hh := Grid.spacing_pos N
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  nlinarith [mul_nonneg (norm_nonneg (fockMap V g r (Q false m) v))
    (norm_nonneg (fockMap V g r (Q true m) v))]

theorem partial_restore (N : ℕ) [NeZero N] (hN : Even N) (s : Finset (Axis g r))
    (v : Domain V g r) :
    ‖hybridField N ∅ v - hybridField N s v‖ ≤
      ∑ m ∈ s, Grid.spacing N *
        (‖fockMap V g r (Q false m) v‖ + ‖fockMap V g r (Q true m) v‖) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert m s hm ih =>
    rw [sum_insert hm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (hybridField N {m} v) _).trans
      (add_le_add (one_axis_restore N hN m v) ?_)
    have hu := simultaneous_step N m ∅ s (by simp) hm v
    rw [insert_empty_eq] at hu
    exact hu.trans ih

end FourierSchur.PulseGrid

end
end

-- Original Alphabet Brackets
section

/-! # The bracket estimate on the actual set-zero letter matrices -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open TransportNorm TransportBracket Collective Finset HaarPair PaddedPhysical
open scoped Matrix
variable {s k l L : ℕ} {C : ℝ}

def matrices (k l s : ℕ) :=
  orientation (blockEntry k l s false) (blockEntry k l s true)

theorem block_law (k l s : ℕ) (u : Bool) :
    UnitsLaw (fun i b => (blockEntry k l s u i b).toLinearMap) := by
  intro i b m n
  have he := (sectors k l (2*s) s u).law (zeroLetter i) (zeroLetter b)
    (zeroLetter m) (zeroLetter n)
  have hinj : Function.Injective (zeroLetter (s:=s)) :=
    fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)
  simp only [hinj.eq_iff] at he
  split_ifs at he ⊢ <;> exact congrArg ContinuousLinearMap.toLinearMap he

theorem block_independent (k l s : ℕ) :
    Independent (fun i b => (blockEntry k l s false i b).toLinearMap)
      (fun i b => (blockEntry k l s true i b).toLinearMap) := by
  intro i b m n
  have he : Commute (blockEntry k l s false i b) (blockEntry k l s true m n) :=
    different false true (by decide) _ _ _ _
  exact congrArg ContinuousLinearMap.toLinearMap he.eq

theorem matrices_laws (k l s : ℕ) : Laws (matrices k l s) := by
  constructor
  · intro a
    cases a
    · exact block_law k l s false
    · exact dual_law (block_law k l s true)
  · intro a b h i t m n
    cases a <;> cases b
    · exact False.elim (h rfl)
    · exact (block_independent k l s i t n m).neg_right
    · exact (block_independent k l s m n t i).symm.neg_left
    · exact False.elim (h rfl)

theorem matrices_controls (k l K : ℕ) (hs : 0 < s) :
    Controls (matrices k l s) (s:ℂ)⁻¹ (fun _ => ⊤) (column s (PairSpace k l s)) 6 K := by
  let e : Fin s ↪ Fin (2*s) := ⟨zeroLetter,
    fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)⟩
  have he : (((2*s:ℕ):ℝ) + s) = 3*(s:ℝ) := by push_cast; ring
  apply orientation_controls _ _ hs
  · rw [← he]
    exact HaarTrace.compress_block (sectors k l (2*s) s false).transposed e e
  · rw [← he]
    exact HaarTrace.compress_block (sectors k l (2*s) s true).direct e e

theorem nest_is_nested {ι R : Type} [Ring R] (X : ι → R) (p : List ι) (i : ι) :
    Duhamel.nest X p i = nested (X i) (p.map X) := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [Duhamel.nest,ih]; rfl

theorem bracket_uniform {ι : Type} (hL : 4 ≤ L) (hs : 0 < s)
    (hs' : (s:ℝ) ≤ Real.exp (C*L)) (X : ι → Op (PairSpace k l s))
    (hX : ∀ i, Generator (matrices k l s) (s:ℂ)⁻¹ (X i)) :
    DuhamelComparison.Uniform X L (Real.exp ((5*C+1)*L)) ((L:ℝ)^9) := by
  intro v hv p i hp
  have hm (Y) (hY : Y ∈ p.map X) : Generator (matrices k l s) (s:ℂ)⁻¹ Y := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hY
    exact hX a
  have hb := nested_bound (matrices_laws k l s) (matrices_controls k l ((p.map X).length+2) hs)
    (column_coordinates s (PairSpace k l s)) (hX i) (p.map X) hm le_rfl (v:=v) (Submodule.mem_top)
  have h1 : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have h6 : (6:ℝ) ≤ 12*L := by linarith [show (4:ℝ) ≤ L by exact_mod_cast hL]
  rw [List.length_map,Fintype.card_fin,norm_inv,Complex.norm_natCast] at hb
  have ht := TransportEstimate.numerical hL hp h1 (by norm_num) h6 (apply_nonneg _ _) hb
  change ‖nested (X i) (p.map X) v‖ ≤ TransportEstimate.bound s s L p.length * ‖v‖ at ht
  rw [hv,mul_one] at ht
  rw [nest_is_nested,← pow_mul]
  exact ht.trans (TransportCount.reassociation hL h1 le_rfl hs' _)

end FourierSchur.OriginalAlphabet

end
end

-- Group Pulse Hybrid
section

/-! # Algorithm 7.2. Hybrid estimate on the whole physical pulse sequence

Each grouped pulse uses the full t/q repetition count. Its local error
is tested on exactly the ideal prefix with the same seed, labels and
signed times. No moment assumption is imposed on a computed state.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 3500
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarLoops HaarDynamics HaarFinalParam PaddedPhysical
open scoped Classical InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner
variable {k l g r K d L c h n : ℕ} {a A C : ℝ}

def groupRepeats (L c : ℕ) := 2 * L^(degree c)

theorem groupRepeats_pos (hL : 240 ≤ L) (c : ℕ) : 0 < groupRepeats L c := by
  have : 0 < L := by omega
  unfold groupRepeats
  positivity

def groupRun (k l n L c : ℕ) (p : ℕ → HaarPulse.Pulse g r) (t : ℕ → ℝ) :
    ℕ → Space k l g r n ≃ₗᵢ[ℂ] Space k l g r n
  | 0 => 1
  | m+1 => repeatU (Fin n) (repeatedGroups k l (p m) (capacity r L c)
      (groupRepeats L c) (t m)) * groupRun k l n L c p t m

theorem groupRun_succ (p : ℕ → HaarPulse.Pulse g r) (t : ℕ → ℝ) (x : Space k l g r n)
    (hL : 240 ≤ L) (c m : ℕ) :
    groupRun k l n L c p t (m+1) x = repeatU (Fin n)
      (groupedPulse k l (p m) (capacity r L c) (t m)) (groupRun k l n L c p t m x) := by
  rw [groupRun,repeatedGroups_eq k l _ _ (groupRepeats_pos hL c)]
  rfl

theorem pulseState_succ (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → HaarPulse.Pulse g r) (t : ℕ → ℝ) (h : ℕ) :
    pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t (h+1) =
      repeatU (Fin D.n) (((p h).groupH k l).U (t h))
        (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ p t h) := rfl

variable [NeZero g] [NeZero r]

theorem groupStep_unit
    (hg : g = Moments.groupCount K (bits L c d)) (hr : r = Moments.groupSize K (bits L c d))
    (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hn : ‖ψ‖ = 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (hA : Real.exp (A+4*(a+1)) ≤ L) :
    let op := chosen r (chosen_count hg) dual
    let v := pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ (op ∘ p) t h
    ‖repeatU (Fin D.n) (groupedPulse k l (op (p h)) (capacity r L c) (t h)) v -
      repeatU (Fin D.n) (((op (p h)).groupH k l).U (t h)) v‖ ≤ 2*Real.exp (-(A*L)) := by
  have hx : HasSum (fun _ : Unit => ‖ψ‖^2) 1 := by
    have ht : (∑ _ : Unit, ‖ψ‖^2) = 1 := by rw [Fintype.sum_unique,hn,one_pow]
    rw [← ht]
    exact hasSum_fintype _
  have hb := (schedule_grouped_error (k:=k) (l:=l) (g:=g) (r:=r) (I:=Unit)
    (K:=K) (D:=d) (L:=L) (c:=c) (A:=A) (a:=a) (C:=C) (h:=h)
    hg hr dual D (fun _ => ψ) p t hL ha hl hs hC hD hh hk hk' hx ht (p h) (t h) hA).2
  simpa only [tsum_fintype,Fintype.sum_unique,Real.sqrt_sq (norm_nonneg _)] using hb

theorem groupRun_unit
    (hg : g = Moments.groupCount K (bits L c d)) (hr : r = Moments.groupSize K (bits L c d))
    (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hn : ‖ψ‖ = 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (hA : Real.exp (A+4*(a+1)) ≤ L) :
    let op := chosen r (chosen_count hg) dual
    let v := prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ
    ‖groupRun k l D.n L c (op ∘ p) t h v -
      pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ (op ∘ p) t h‖ ≤
      (h:ℝ) * (2*Real.exp (-(A*L))) := by
  intro op v
  induction h with
  | zero =>
    have he : pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ (op ∘ p) t 0 = v := rfl
    rw [he,groupRun,LinearIsometryEquiv.coe_one,id_eq,sub_self,norm_zero,Nat.cast_zero,zero_mul]
  | succ h ih =>
    have hh' : h ≤ cap L c := Nat.le_of_succ_le hh
    have ht' : ∀ i < h, |t i| ≤ duration L c := fun i hi => ht i (Nat.lt_succ_of_lt hi)
    let R := repeatU (Fin D.n) (groupedPulse k l (op (p h)) (capacity r L c) (t h))
    let y := pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ (op ∘ p) t h
    have hs' := groupStep_unit (k:=k) (l:=l) (g:=g) (r:=r) (A:=A) (h:=h)
      hg hr dual D ψ p t hL ha hl hs hC hD hh' hk hk' hn ht' hA
    let z := groupRun k l D.n L c (op ∘ p) t h v
    let S := repeatU (Fin D.n) (((op (p h)).groupH k l).U (t h))
    have hprev : ‖R z - R y‖ ≤ (h:ℝ) * (2*Real.exp (-(A*L))) := by
      rw [← map_sub,LinearIsometryEquiv.norm_map]
      exact ih hh' ht'
    have he : groupRun k l D.n L c (op ∘ p) t (h+1) v = R z :=
      groupRun_succ (k:=k) (l:=l) (g:=g) (r:=r) (n:=D.n) (op ∘ p) t v hL c h
    have he' : pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ (op ∘ p) t (h+1) = S y := rfl
    have hsuc (u : ℝ) : ((h+1:ℕ):ℝ) * u = (h:ℝ) * u + u := by
      rw [Nat.cast_succ,add_mul,one_mul]
    rw [he,he',hsuc]
    exact (norm_sub_le_norm_sub_add_norm_sub (R z) (R y) (S y)).trans (add_le_add hprev hs')

end FourierSchur.HaarTail

end
end

-- Row Halving Paid Clock
section

/-! One clock L² suffices at all depths. This avoids evaluating a
pulse degree at a precision constant growing with the recursion. The
proof uses the size of the actual initialized alphabet in each batch. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open InitCapacity (factor)
open InitSchedule (size)
open RowRecursionPrice (changes)
variable {L M r v J b m W : ℕ} {A C : ℝ}

theorem fixed_clock (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hL : 4 ≤ L) (hc' : C+2 ≤ (L:ℝ)) (hb : 16*(factor A C + 1) ≤ (L:ℝ))
    (hw : (b:ℝ)+1 ≤ factor A C * L) (he : size (base L r) J + M ≤ 2^b)
    (c : Call) (hc : c ∈ calls L M r v J) :
    Valid M r (L^2) c := by
  have hn : L ≤ L^2 := by nlinarith
  have hk : (C+2)*(L:ℝ) ≤ ((L^2:ℕ):ℝ) := by
    rw [Nat.cast_pow,pow_two]
    exact mul_le_mul_of_nonneg_right hc' (by positivity)
  have hh : (2*factor A C)*L ≤ ((L^2:ℕ):ℝ) := by
    rw [Nat.cast_pow,pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) L]) (by positivity)
  rcases List.mem_append.mp hc with hu | hu
  · obtain ⟨i,hi,hi'⟩ := (occurrence ..).mp hu
    obtain ⟨h₁,h₂,_⟩ := halving h ha hL hn hk hh hw he i hi
    rcases hi' with rfl|rfl
    · exact h₁
    · exact h₂
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
    have hy' := List.mem_reverse.mp hy
    have hx : y.cap = M := by
      simp only [changes,List.mem_cons,List.not_mem_nil,or_false] at hy'
      rcases hy' with rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨_,hs,hb⟩ := terminal_scale h ha
    have he' := RowRecursionPrice.admissible (extension h) hs hn
      (by linarith : (C+1+1)*L ≤ (L^2:ℕ)) y hy'
    rw [hx] at he'
    exact ⟨hx,he'.1,he'.2.1,hb,he'.2.2⟩

open RecursionNode (Site batch program timed)
theorem batch_clock (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hb : 16*(factor A 2 + 1) ≤ (L:ℝ))
    {q : Site} (hq : q ∈ program L m W) (ht : timed L m A J b q)
    (a : Call) (ha : a ∈ batch L m J q) :
    Valid (q.cap m) (q.divisor m) (L^2) a := by
  have hl : 100 ≤ (L:ℝ) := by exact_mod_cast hL
  have hr := (RecursionNode.schedule (by omega : 4 ≤ L) hw hw' hm).1 q hq
  cases q with
  | small => contradiction
  | leaf => contradiction
  | extend u s v =>
    obtain ⟨hv,_,hi⟩ := hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    have hs : s ≤ 2*m :=
      hi.upper.trans (Nat.mul_le_mul_left 2 (hi.site.trans (min_le_left _ _)))
    have hsize : ((s*v:ℕ):ℝ) ≤ Real.exp (3*L) := by
      rw [Nat.cast_mul,show 3*(L:ℝ) = L+L+L by ring,Real.exp_add, Real.exp_add]
      have hl : 100 ≤ (L:ℝ) := by exact_mod_cast hL
      have h2 : (2:ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp (L:ℝ)]
      have hx : (s:ℝ) ≤ 2*m := by exact_mod_cast hs
      exact mul_le_mul (hx.trans (mul_le_mul h2 he (by positivity) (by positivity)))
        ((Nat.cast_le.mpr (hv.trans hw')).trans he) (by positivity) (by positivity)
    have e : c.cap = min m (s*v) := by
      simp only [changes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> rfl
    have hn : (3+1:ℝ)*L ≤ ((L^2:ℕ):ℝ) := by
      rw [Nat.cast_pow,pow_two]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have t := RowRecursionPrice.admissible hi hsize (by nlinarith : L ≤ L^2) hn c hc
    rw [e] at t
    exact ⟨e,t.1,t.2.1,le_rfl,t.2.2⟩
  | perm r v inv =>
    obtain ⟨_,hv,_,h₁,h₂,h₃⟩ := hr
    have hi : Input L (min m (r*v)) r v := ⟨by omega,h₁,h₂,h₃,min_le_right _ _⟩
    have hu := h₃.trans (min_le_left _ _)
    have hv' : ((r*v:ℕ):ℝ) ≤ Real.exp (2*L) := by
      rw [Nat.cast_mul,two_mul,Real.exp_add]
      exact mul_le_mul ((Nat.cast_le.mpr hu).trans he)
        ((Nat.cast_le.mpr (hv.trans hw')).trans he) (by positivity) (by positivity)
    obtain ⟨_,_,_,ht',hs,_⟩ := ht
    exact fixed_clock hi hv' (by omega) (by linarith) hb ht' hs a ha

end FourierSchur.RowHalvingPaid

end
end

-- Recursion Node Batch Transcript
section

/-! Read a single price function on the expanded request table.
The sum eliminates every absolute value using nonnegativity obtained
from the actual compiled gates. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call)
open QueryPhysical (Library)
variable {L m W P : ℕ} {A δ : ℝ} {lib : Library} {w : ℕ → ℝ}
  {J b : Site → ℕ}

def requestPrice (L m : ℕ) (J : Site → ℕ) (G : Site → Call → ℝ) (q : Site) :=
  ((batch L m (J q) q).map (fun a => |G q a|)).sum

theorem table_sum {xs : List Site} {G : Site → Call → ℝ} {t : Site → Chunk}
    (h : ∀ q ∈ xs, requestPrice L m J G q =
      ((t q).gates:ℝ) + ((t q).tensors.map w).sum) :
    (xs.map (requestPrice L m J G)).sum =
      (((xs.map t).map Chunk.gates).sum:ℝ) +
      (((xs.map t).flatMap Chunk.tensors).map w).sum := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    have hi := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    rw [List.map_cons,List.sum_cons,h q List.mem_cons_self,hi,List.map_cons,
      List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,Nat.cast_add]
    ring

theorem all_transcripts (hL : 100 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hb : 16*(InitCapacity.factor A 2+1) ≤ (L:ℝ))
    (ht : ∀ q ∈ program L m W, timed L m A (J q) (b q) q)
    (hp : ∀ q ∈ program L m W, ∀ a ∈ batch L m (J q) q, Devices lib P δ a) :
    ∃ xs : List Chunk, List.Forall₂ (Receipt m (L^2*P)) (program L m W) xs ∧
    ∀ w, Weighted lib w → ∃ G : Site → Call → ℝ,
      (∀ q ∈ program L m W, feed L m (J q) q (G q) δ) ∧
      ((program L m W).map (requestPrice L m J G)).sum =
        ((xs.map Chunk.gates).sum:ℝ) + ((xs.flatMap Chunk.tensors).map w).sum := by
  choose! T hu using fun q hq => make_receipt hL hw hw' hm he hb hq (ht q hq) (hp q hq)
  let z := fun q => batch L m (J q) q
  let M := fun (q : Site) => q.cap m * P
  let t := fun (q : Site) => Chunk.mk (q.cap m) (q.divisor m)
    ((z q).flatMap (T q)) ((z q).length*M q)
  have hh (ys : List Site) (hs : ∀ q ∈ ys, q ∈ program L m W) :
      List.Forall₂ (Receipt m (L^2*P)) ys (ys.map t) := by
    induction ys with
    | nil => exact .nil
    | cons q ys ih =>
      exact .cons (hu q (hs _ List.mem_cons_self)).1
        (ih fun i hi => hs _ (List.mem_cons_of_mem _ hi))
  refine ⟨_,hh _ (fun _ h => h),?_⟩
  intro w hprice
  let G := fun q a => (M q:ℝ) + ((T q a).map w).sum
  refine ⟨G,fun q hq a ha hd => hprice.move ((hu q hq).2 a ha hd),table_sum (t:=t) ?_⟩
  intro q hq
  refine Eq.trans ?_ (charge_flat (z q) (T q) w (M q))
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have hd := batch_alphabet hL ((schedule (by omega : 4 ≤ L)
    (W:=W) (m:=m) hw hw' hm).1 q hq) a ha
  exact abs_of_nonneg (hprice.charge ((hu q hq).2 a ha (by omega)))

end FourierSchur.RecursionNode
end

/-! The segmented implementation in physical registers. A segment may
share wires (in particular the Hamiltonian controls) with other segments.
The coordinates off these wires are arbitrary quantum spectators. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open Model Control
open TensorCall (Input exactInput exactOutput exact_norm InputWidth)
open ShearGatesWords (Block)
open scoped ShearGatesPhysical
variable {X : Type} {n a b d l t : ℕ} {δ B : ℝ} {x y : X → Space n}

abbrev segmentWires (l a b : ℕ) := BitCircuit.width (Block a b) + InputWidth l a

def Slice (l b d : ℕ) (ha : 2 ≤ a) (u v : Space (segmentWires l a b)) : Prop :=
  (u = 0 ∧ v = 0) ∨ ∃ r : ℂ, ∃ z : Input l a b d,
    u = r • exactInput ha z ∧ v = r • exactOutput ha z

theorem Slice.norm {ha : 2 ≤ a} {u v : Space (segmentWires l a b)}
    (h : Slice l b d ha u v) : ‖v‖ = ‖u‖ := by
  rcases h with ⟨rfl,rfl⟩|⟨r,z,rfl,rfl⟩
  · rfl
  · rw [norm_smul,norm_smul,(exact_norm ha z).1,(exact_norm ha z).2]

def Slices (l b d : ℕ) (ha : 2 ≤ a) (e : Layout n (segmentWires l a b) t)
    (x y : X → Space n) : Prop :=
  ∀ i s, Slice l b d ha (split e (x i) s) (split e (y i) s)

theorem Slices.norm {ha : 2 ≤ a} {e : Layout n (segmentWires l a b) t}
    (h : Slices l b d ha e x y) (i : X) : ‖y i‖ = ‖x i‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (split e).norm_map,← (split e).norm_map (x i),
    PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun s _ => congrArg (· ^ 2) (h i s).norm

open RowHalvingScale (Trace)
open QueryPhysical (Library Billed Extended)

def Atom (ha : 2 ≤ a) (b d : ℕ) (f : ℕ × ℕ → ℝ) (δ : ℝ) : Library :=
  fun N l c => (c.length:ℝ) ≤ f (a,l) ∧ ∃ h : segmentWires l a b ≤ N,
    ∀ z : Input l a b d,
      ‖run c (ReachPad h (exactInput ha z)) - ReachPad h (exactOutput ha z)‖ ≤ δ

theorem Slices.run {ha : 2 ≤ a} {e : Layout n (segmentWires l a b) t}
    (h : Slices l b d ha e x y) (hx : ∀ i, ‖x i‖ ≤ 1) (hδ : 0 ≤ δ) (f : ℕ × ℕ → ℝ)
    (hc : RoutedBoth (fun z : Input l a b d => exactInput ha z)
      (fun z => exactOutput ha z) (f (a,l)) δ) :
    Trace (Atom ha b d f δ) x y 0 δ [l] := by
  obtain ⟨N,hu,hv,c,hc,he⟩ := hc
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hu
  refine ⟨n+j,Nat.le_add_right ..,Nat.le_add_right ..,
    place (QueryPhysical.wires e j) c,0,by simp,
    Billed.place (.call (.seed ⟨hc,hu,fun z => (he z).1⟩)) (QueryPhysical.wires e j),?_⟩
  intro i
  simp only [ReachPad_add]
  refine (QueryPhysical.lift_bound e _ _ c hδ ?_).trans
    (mul_le_of_le_one_right hδ (hx i))
  intro s
  rcases h i s with ⟨hu',hv'⟩|⟨r,z,hu',hv'⟩
  · simp only [hu',hv',map_zero,sub_zero,norm_zero,mul_zero,le_refl]
  · have ht := (he z).1
    simp only [ReachPad_add] at ht
    rw [hu',hv',map_smul,map_smul,map_smul,← smul_sub,norm_smul,norm_smul,
      (exact_norm ha z).1,mul_one,mul_comm δ]
    exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

inductive Wiring (b d : ℕ) (ha : 2 ≤ a) :
    List ℕ → (X → Space n) → (X → Space n) → Prop
  | done (x : X → Space n) : Wiring b d ha [] x x
  | idle {ls : List ℕ} {x y : X → Space n}
      (h : Wiring b d ha ls x y) : Wiring b d ha (0::ls) x y
  | next {l t : ℕ} {ls : List ℕ} {x y z : X → Space n} (hl : 0 < l)
      {e : Layout n (segmentWires l a b) t} (hx : Slices l b d ha e x y)
      (h : Wiring b d ha ls y z) : Wiring b d ha (l::ls) x z

def positiveRows (a : ℕ) (ls : List ℕ) :=
  (ls.map fun l => (a,l)).filter (fun z => decide (0 < z.2))

theorem Wiring.route {ha : 2 ≤ a} {ls : List ℕ} (h : Wiring b d ha ls x y)
    (hδ : 0 ≤ δ) (hx : ∀ i, ‖x i‖ ≤ 1) (f : ℕ × ℕ → ℝ)
    (hc : ∀ z ∈ positiveRows a ls, RoutedBoth
      (fun r : Input z.2 a b d => exactInput ha r) (fun r => exactOutput ha r) (f z) δ) :
    Trace (Atom ha b d f δ) x y 0 ((positiveRows a ls).length * δ)
      ((positiveRows a ls).map Prod.snd) := by
  induction h with
  | done x =>
    simpa [positiveRows] using (RowHalvingScale.Trace.local_gates (Atom ha b d f δ)
      (Reach.refl x).close.routed)
  | @idle ls x y h ih =>
    rw [show positiveRows a (0 :: ls) = positiveRows a ls by simp [positiveRows]] at hc ⊢
    exact ih hx hc
  | @next l t ls x y z hl e hs h ih =>
    have eq : positiveRows a (l :: ls) = (a,l) :: positiveRows a ls := by
      simp [positiveRows,hl]
    rw [eq] at hc ⊢
    have hy (i : X) : ‖y i‖ ≤ 1 := (hs.norm i).trans_le (hx i)
    have hr := (hs.run hx hδ f (hc _ List.mem_cons_self)).trans
      (ih hy (fun q hq => hc q (List.mem_cons_of_mem _ hq)))
    rw [List.map_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul,
      add_comm (_ * δ)]
    simpa only [add_zero,List.cons_append,List.nil_append] using hr

theorem positive_rows (s a : ℕ) :
    positiveRows a (segmentList s (a^2)) = liveRows s [a] := by
  simp [positiveRows,liveRows,tensorRows,rowsFor]

theorem active_member {s : ℕ} {z : ℕ × ℕ} (h : z ∈ liveRows s [a]) :
    z.1 = a ∧ 0 < z.2 ∧ z.2 ∈ segmentList s (a^2) := by
  obtain ⟨h,hp⟩ := List.mem_filter.mp h
  obtain ⟨hx,hy⟩ := row_mem h
  rw [List.mem_singleton] at hx
  exact ⟨hx,of_decide_eq_true hp,by rw [← hx]; exact hy⟩

/-- Physical tensor devices consist entirely of the specified positive
segments. The Billed derivation retains every lifted gate and occurrence,
with no uncharged ordinary gates. -/
def DevicesAt (s : ℕ) (B p δ bits : ℝ) (g : ℕ → ℕ → ℝ) : Library :=
  fun _ a c => ∃ (ha : 2 ≤ a) (b d : ℕ), 1 ≤ b ∧ (b:ℝ) ≤ bits ∧ d ≤ b ∧
    Billed (Extended (Atom ha b d (reserve B p g) δ)) c 0 ((liveRows s [a]).map Prod.snd)

theorem devices_weighted (s : ℕ) (B p δ bits : ℝ) (g : ℕ → ℕ → ℝ) :
    Weighted (DevicesAt s B p δ bits g) (devicePrice s B p g) := by
  rintro N a c ⟨ha,b,d,_,_,_,hc⟩
  have h : Weighted (Atom ha b d (reserve B p g) δ)
      (fun l => reserve B p g (a,l)) := fun _ _ _ h => h.1
  have hi := h.extend.billed hc
  rw [Nat.cast_zero,zero_add,List.map_map] at hi
  refine hi.trans_eq (congrArg List.sum (List.map_congr_left ?_))
  intro z hz
  exact congrArg (reserve B p g) (Prod.ext (active_member hz).1.symm rfl)

end FourierSchur.RecursionNode
end

/-! Map the invoice of actual controlled devices to the two additive
terms of the recurrence of Section 3. The allowance for ordinary gates
is distinct from the charge for each nonempty tensor segment. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.RecursionNode
open Recursion
open RowHalvingScale (Call)
open QueryPhysical (Library)
open InteractionLayerLedger (Guard)
variable {L m W P : ℕ} {A B δ p X : ℝ} {lib : Library} {xs : List Chunk}
  {J b : Site → ℕ}

theorem copies_filter {α : Type} (n : ℕ) (t : List α) (f : α → Bool) :
    (copies n t).filter f = copies n (t.filter f) := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    simp only [copies,List.replicate_succ,List.flatten_cons,List.filter_append] at *
    rw [ih]

theorem repeated_invoice (n : ℕ) (l : List ℕ) (W : ℕ) (g : ℕ → ℕ → ℝ) :
    invoice g ((copies n l).map (fun i => (i,min W i))) =
      n * invoice g (l.map (fun i => (i,min W i))) := by
  rw [invoice,invoice,copies_map,copies_map,copies_sum,nsmul_eq_mul]

theorem repeated_device (n s : ℕ) (l : List ℕ) (B p : ℝ) (g : ℕ → ℕ → ℝ) :
    ((liveRows s (copies n l)).map (reserve B p g)).sum =
      n * ((liveRows s l).map (reserve B p g)).sum := by
  unfold liveRows tensorRows
  rw [copies_flat,copies_filter,copies_map,copies_sum,nsmul_eq_mul]

theorem controlled_bill (D : Node m W B) (g : ℕ → ℕ → ℝ)
    (hd : List.ofFn D.d = copies 22 (capacities L m W))
    (ha : List.ofFn D.a = copies 484 (xs.flatMap Chunk.tensors))
    (hb : 0 ≤ B) (R : ℝ)
    (hR : m*R + 22*((xs.map Chunk.gates).sum:ℝ) ≤ m*B) :
    let s := segmentSize (radius m W) X
    m*R + 22*(((xs.map Chunk.gates).sum:ℝ) +
      ((xs.flatMap Chunk.tensors).map (fun a => 22 * devicePrice s B p g a)).sum) +
      22*invoice g (fourierChildren L m W) ≤ D.work p X + D.children X g := by
  intro s
  have hh := live_bill D p X g hd ha hb hR
  rw [repeated_invoice,repeated_device,Nat.cast_ofNat,Nat.cast_ofNat] at hh
  rw [guarded_sum]
  unfold fourierChildren s
  exact le_trans (le_of_eq (by ring)) hh

theorem segment_cost (hL : 1000 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m)
    (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hb : 16*(InitCapacity.factor A 2+1) ≤ (L:ℝ))
    (ht : ∀ q ∈ program L m W, timed L m A (J q) (b q) q)
    (hp : ∀ q ∈ program L m W, ∀ a ∈ batch L m (J q) q, Devices (Guard lib) P δ a)
    (hB : controlledBudget L (L^2*P) ≤ B) :
    ∃ D : Node m W B,
      List.ofFn D.d = copies 22 (capacities L m W) ∧
    ∀ (X p : ℝ) (g : ℕ → ℕ → ℝ),
      Weighted lib (devicePrice (segmentSize (radius m W) X) B p g) →
      ∃ G : Site → Call → ℝ, (∀ q ∈ program L m W, feed L m (J q) q (G q) δ) ∧
        ∀ R : ℝ, R + 22*multiplier L (L^2*P) ≤ B →
          m*R + 22*((program L m W).map (requestPrice L m J G)).sum +
            22*invoice g (fourierChildren L m W) ≤ D.work p X + D.children X g := by
  obtain ⟨xs,hr,hu⟩ := all_transcripts (by omega : 100 ≤ L) hw hw' hm he hb ht hp
  obtain ⟨D,hd,ha,hg⟩ := controlled_node hL hw hw' hm hr hB
  refine ⟨D,hd,?_⟩
  intro X p g hwgt
  obtain ⟨G,hf,heq⟩ := hu _ hwgt.guard
  refine ⟨G,hf,?_⟩
  intro R hR
  rw [heq]
  have hb' : 0 ≤ B := le_trans (by unfold controlledBudget multiplier; positivity) hB
  refine controlled_bill D g hd ha hb' R ?_
  have hi := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg m)
  linarith only [hg,hi]

end FourierSchur.RecursionNode
end

/-! Uniform version of the tensor circuit needed during the weight
induction. The outer accuracy exponent may change at each depth.
For the internal shear and arithmetic use (A+10)L as the scale and
the fixed exponent 1. This keeps the increment for the Fourier children
at 12 and gives an ordinary gate allowance independent of the depth. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open Model GateBounds
open TensorCall (Input exactInput exactOutput)
open ShearEndEncoder (threshold)
open scoped Classical ShearGatesPhysical
variable {p c A L : ℝ}

theorem uniform_tensor (hp : Rank.omega < 2+p) (hc : 0 < c) :
    ∃ F : ℝ, ∃ E : ℕ, 0 < F ∧
    ∀ (l a b d : ℕ) (A L g : ℝ) (ha : 2 ≤ a), 1 ≤ l → l ≤ a^2 → 1 ≤ L →
      0 < A → A+10 ≤ L → (a:ℝ) ≤ Real.exp (c*L) → 1 ≤ b → (b:ℝ) ≤ L^c → d ≤ b →
      (full Main.data l).has g (Real.exp (-(A+12)*L)) →
      RoutedBoth (fun x : Input l a b d => exactInput ha x) (fun x => exactOutput ha x)
        (4*g+F*(a:ℝ)^(2+p)*L^E) (Real.exp (-A*L)) := by
  obtain ⟨s,hs⟩ := TensorCall.fourier_calls
  obtain ⟨K,_,hk⟩ := TensorCall.shear hp
  obtain ⟨E,F,hF,fee⟩ := TensorBudget.bound hp s 1 c K (threshold 1 c+1)
  refine ⟨F,2*E,hF,?_⟩
  intro l a b d A L g ha hl hl' hL hA hA' he hb hb' hd hf
  let : NeZero l := ⟨by omega⟩
  let : NeZero a := ⟨by omega⟩
  let N := (A+10)*L
  have hu : L ≤ N := le_mul_of_one_le_left (by linarith) (by linarith)
  have hu' : N ≤ L^2 := (mul_le_mul_of_nonneg_right hA' (by linarith : 0 ≤ L)).trans_eq
    (sq L).symm
  have hn := hL.trans hu
  have hn' := he.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hc.le))
  have hz := hb'.trans (Real.rpow_le_rpow (by linarith) hu hc.le)
  let δ := Real.exp (-(A+10)*L)
  have heq : Real.exp (-(1:ℝ)*N) = δ := by
    unfold δ N
    congr 1
    ring
  obtain ⟨hδ,hδ',hr,herr⟩ := TensorAccuracy.precision hA hL
  obtain ⟨κ,hκ,hκ'⟩ := TensorAccuracy.scale 1 c hn
  have hf' : (short Main.data l a).has g (δ/3) :=
    TensorAccuracy.restrict (GateBounds.mono hf le_rfl hr)
  have he₁ := TensorPayload.conversion ha hl' hδ hδ'
  have he₂ := hk l a b κ d 1 c N ha hb hl' hd zero_le_one hn hn' hκ
  rw [heq] at he₂
  have he₃ := TensorCall.middle d b ha (add_nonneg hδ.le hδ.le) he₁ he₂
  have h := TensorCall.hamiltonian ha (hs l a ha δ hδ hδ' g hf' BitCircuit.code
    BitCircuit.Encoding.inj he₃)
  obtain ⟨w,hx,hy,C,hC,hv⟩ := h
  have ht := fee l a b κ N hl hl' ha hn hn' hz hκ'
  rw [heq] at ht
  refine ⟨w,hx,hy,C,hC.trans ((TensorFinal.charge ha hl' s b κ K (2+p) g δ).trans
    (add_le_add le_rfl (ht.trans ?_))),fun x => ⟨(hv x).1.trans herr,(hv x).2.trans herr⟩⟩
  rw [pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hu' E) (by positivity)

end FourierSchur.RecursionNode
end

/-! A uniform implementation of a full device. Every requested matrix,
bit precision and spectator configuration uses the same per-segment
charge and receives the cumulative error for the positive rows only. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open Model GateBounds
open TensorCall (Input exactInput exactOutput)
open RowHalvingScale (Trace)
open QueryPhysical (Billed Extended)
variable {X : Type} {n a b d s : ℕ} {B p c A δ L : ℝ}
    {x y : X → Space n} {ha : 2 ≤ a}

theorem row_singleton (hs : 0 < s) (l : ℕ) (hl : l ∈ segmentList s (a^2))
    (g : ℕ → ℕ → ℝ) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ j, 2 ≤ j → j ≤ s → (narrow Main.data j j).has (g j j) ε) :
    (full Main.data l).has (activePrice g l) ε := by
  apply unrestrict
  by_cases hi : l ≤ 1
  · rw [activePrice,if_pos hi]
    obtain ⟨a,C,hc,hf⟩ := SmallCapacity.skip (w:=l) hi
    exact ⟨a,C,hc,fun x y hxy hx => ((hf x y hxy hx).1).trans he⟩
  · rw [activePrice,if_neg hi]
    exact h _ (by omega) (segment_fit hs hl).1

theorem Wiring.build (hp : Rank.omega < 2+p) (hc : 0 < c) :
    ∃ F : ℝ, ∃ E : ℕ, 0 < F ∧
    ∀ {a b d n s : ℕ} {L B A : ℝ} {ha : 2 ≤ a} {x y : X → Space n},
      0 < s → F*L^E ≤ B → 1 ≤ L → 0 < A → A+10 ≤ L → (a:ℝ) ≤ Real.exp (c*L) →
      1 ≤ b → (b:ℝ) ≤ L^c → d ≤ b →
      Wiring b d ha (segmentList s (a^2)) x y → (∀ i, ‖x i‖ ≤ 1) →
      ∀ g : ℕ → ℕ → ℝ,
      (∀ l, 2 ≤ l → l ≤ s → (narrow Main.data l l).has (g l l) (Real.exp (-(A+12)*L))) →
      ∃ N, ∃ hn : n ≤ N, ∃ C : Circuit N,
        let δ := Real.exp (-A*L)
        DevicesAt s B p δ (L^c) g N a C ∧ (C.length:ℝ) ≤ devicePrice s B p g a ∧
        ∀ i, ‖run C (ReachPad hn (x i)) - ReachPad hn (y i)‖ ≤ (liveRows s [a]).length * δ ∧
          ‖run (dagger C) (ReachPad hn (y i)) - ReachPad hn (x i)‖ ≤ (liveRows s [a]).length * δ := by
  obtain ⟨F,E,hF,h⟩ := uniform_tensor hp hc
  refine ⟨F,E,hF,?_⟩
  intro a b d n s L B A ha x y hs hf hl hA hA' he hb hb' hd hx hn g hrec
  let δ := Real.exp (-A*L)
  have hcall (z : ℕ × ℕ) (hz : z ∈ positiveRows a (segmentList s (a^2))) :
      RoutedBoth (fun r : Input z.2 a b d => exactInput ha r) (fun r => exactOutput ha r)
        (reserve B p g z) δ := by
    rw [positive_rows] at hz
    obtain ⟨hz₁,hz₂,hz₃⟩ := active_member hz
    have hr := row_singleton hs z.2 hz₃ g (Real.exp_pos _).le hrec
    obtain ⟨N,hu,hv,C,hw,huv⟩ := h z.2 a b d A L (activePrice g z.2)
      ha hz₂ (segment_fit hs hz₃).2 hl hA hA' he hb hb' hd hr
    refine ⟨N,hu,hv,C,hw.trans ?_,huv⟩
    rw [reserve,invoice_four,hz₁]
    unfold activePrice
    refine add_le_add le_rfl ?_
    rw [mul_right_comm F]
    exact mul_le_mul_of_nonneg_right hf (by positivity)
  have ht := hx.route (Real.exp_pos _).le hn _ hcall
  rw [positive_rows] at ht
  obtain ⟨N,hu,hv,C,k,hk,hbill,hforward⟩ := ht
  have hk' : k = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hk)
  subst k
  have dev : DevicesAt s B p δ (L^c) g N a C := ⟨ha,b,d,hb,hb',hd,hbill⟩
  refine ⟨N,hu,C,dev,devices_weighted s B p δ (L^c) g _ _ _ dev,fun i => ⟨hforward i,?_⟩⟩
  rw [run_dagger,← (run C).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact hforward i

theorem single_slice (l b d : ℕ) (ha : 2 ≤ a) :
    Slices l b d ha (Control.flat (segmentWires l a b) 0)
      (fun x : Input l a b d => exactInput ha x) (fun x => exactOutput ha x) := by
  have hs {u : ℕ} (z : Space u) (s : Bits 0) : split (Control.flat u 0) z s = z := by
    have he : clean u 0 z = z := by rw [← ReachPad_add]; exact ReachPad_self _
    have hs : s = NandCompiler.zeros 0 := Subsingleton.elim _ _
    exact (congrArg (fun v => split (Control.flat u 0) v s) he.symm).trans
      ((clean_block z s).trans (if_pos hs))
  intro x s
  exact Or.inr ⟨1,x,by rw [hs,one_smul],by rw [hs,one_smul]⟩

theorem single_wiring (ha : 2 ≤ a) (hs : a^2 ≤ s) (b d : ℕ) :
    Wiring b d ha (segmentList s (a^2))
      (fun x : Input (a^2) a b d => exactInput ha x) (fun x => exactOutput ha x) := by
  have ha' : 0 < a^2 := Nat.pow_pos (by omega)
  rcases hs.eq_or_lt with rfl|h
  · rw [segmentList,Nat.div_self ha',Nat.mod_self]
    exact .next ha' (single_slice _ _ _ _) (.idle (.done _))
  · rw [segmentList,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
    exact .next ha' (single_slice _ _ _ _) (.done _)

end FourierSchur.RecursionNode
end

/-! Direct construction of segment steps on unnormalised slices. The
normalisation takes place only in the proof and the chosen circuit is
shared by all spectator values and matrix controls. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open Model
open TensorCall (Raw Input exactInput exactOutput transform vector vector_smul)
open ShearGatesWords (Block)
open ShearGatesNumbers (decode)
open ShearGatesAccuracy (target)
open scoped Classical ShearGatesPhysical Matrix.Norms.L2Operator
variable {l a b d n t : ℕ} {X : Type}

abbrev Entries (l a b : ℕ) := Block a b → Raw l a

def Supports (d : ℕ) (v : Entries l a b) : Prop :=
  ∀ h, v h ≠ 0 → IsSelfAdjoint (decode d h) ∧ ‖decode d h‖ ≤ 1

theorem physical_smul (ha : 2 ≤ a) (r : ℂ) (v : Entries l a b) :
    TensorCall.physical ha BitCircuit.code (r • v) = r • TensorCall.physical ha BitCircuit.code v := by
  simp only [TensorCall.physical,Pi.smul_apply,vector_smul,map_smul,Finset.smul_sum]

theorem transform_smul (d : ℕ) (r : ℂ) (v : Entries l a b) :
    transform (target d) (r • v) = r • transform (target d) v := by
  funext h k
  simp only [transform,Pi.smul_apply,map_smul]

def amp (v : Entries l a b) : ℂ :=
  ‖(WithLp.toLp 2 (fun h => TensorCall.weight (v h)) : EuclideanSpace ℂ (Block a b))‖

theorem amp_sq (v : Entries l a b) :
    ‖amp v‖^2 = ∑ h, ∑ k, ∑ y, ‖v h k y‖^2 := by
  rw [amp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun h _ => TensorCall.weight_sq (v h)

theorem zero_amp {v : Entries l a b} (h : amp v = 0) : v = 0 := by
  rw [amp,Complex.ofReal_eq_zero,norm_eq_zero] at h
  exact funext fun j => (TensorCall.weight_zero _).mp (congrArg
    (fun z : EuclideanSpace ℂ (Block a b) => z j) h)

theorem unnormalized (ha : 2 ≤ a) (v : Entries l a b) (hv : Supports d v) :
    Slice l b d ha (TensorCall.physical ha BitCircuit.code v)
      (TensorCall.physical ha BitCircuit.code (transform (target d) v)) := by
  by_cases he : amp v = 0
  · rw [zero_amp he]
    left
    simp [TensorCall.physical,vector,transform]
  have ht : ∃ z : Input l a b d, amp v • z.val = v := by
    refine ⟨⟨(amp v)⁻¹ • v,?_,?_⟩,smul_inv_smul₀ he v⟩
    · simp only [Pi.smul_apply,norm_smul,mul_pow,← Finset.mul_sum,← amp_sq]
      rw [norm_inv,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr he))]
    · intro j hj
      exact hv j (fun hj' => hj (by rw [Pi.smul_apply,hj',smul_zero]))
  obtain ⟨z,hz⟩ := ht
  refine Or.inr ⟨amp v,z,?_,?_⟩
  · rw [exactInput,← physical_smul,hz]
  · rw [exactOutput,← physical_smul,← transform_smul,hz]

def frame (ha : 2 ≤ a) (e : Layout n (segmentWires l a b) t)
    (v : X → Bits t → Entries l a b) (i : X) : Space n :=
  (split e).symm (WithLp.toLp 2 (fun s => TensorCall.physical ha BitCircuit.code (v i s)))

theorem wired_frame (ha : 2 ≤ a) (e : Layout n (segmentWires l a b) t)
    (v : X → Bits t → Entries l a b) (h : ∀ i s, Supports d (v i s)) :
    Slices l b d ha e (frame ha e v)
      (frame ha e (fun i s => transform (target d) (v i s))) := by
  intro i s
  rw [frame,frame,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  exact unnormalized ha (v i s) (h i s)

end FourierSchur.RecursionNode
end

end

-- Recursion Node Global Site
section

/-! An ordinary gate allowance for every site in Algorithm 5.1. Prices
for doubling the alphabet, preparing and reversing V, sign corrections,
and the direct branches are charged at the clipped capacity. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call overhead)
open RowRecursionChild (cap)
variable {L m W J b : ℕ} {A : ℝ} {q : Site}

def permRate (L : ℕ) (A : ℝ) (k : Rates) :=
  overhead L 1 A 2 k.K k.C k.e k.c + (L:ℝ)^9

def rawPrice (L : ℕ) (A : ℝ) (k : Rates) :=
  (20*(L:ℝ))^k.node.smallPower + |k.node.leaf| * (L:ℝ)^k.node.leafPower +
    rowRate L k.node.row k.node.rowPower + permRate L A k

theorem raw_nonneg (L : ℕ) (A : ℝ) (k : Rates) : 0 ≤ rawPrice L A k := by
  unfold rawPrice rowRate permRate overhead
  positivity

theorem raw_bounds (L : ℕ) (A : ℝ) (k : Rates) :
    (20*(L:ℝ))^k.node.smallPower ≤ rawPrice L A k ∧
    k.node.leaf * (L:ℝ)^k.node.leafPower ≤ rawPrice L A k ∧
    rowRate L k.node.row k.node.rowPower ≤ rawPrice L A k ∧
    permRate L A k ≤ rawPrice L A k := by
  have hr : 0 ≤ rowRate L k.node.row k.node.rowPower := by unfold rowRate; positivity
  have hp : 0 ≤ permRate L A k := by unfold permRate overhead; positivity
  have hs : 0 ≤ (20*(L:ℝ))^k.node.smallPower := by positivity
  have hl : 0 ≤ |k.node.leaf| * (L:ℝ)^k.node.leafPower := by positivity
  have hh := mul_le_mul_of_nonneg_right (le_abs_self k.node.leaf)
    (show 0 ≤ (L:ℝ)^k.node.leafPower by positivity)
  unfold rawPrice
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem perm_local_le {r v : ℕ} {inv : Bool}
    (hL : 100 ≤ L) (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L) (hw : W ≤ m)
    (hq : Site.Valid L m W (.perm r v inv)) (ht : timed L m A J b (.perm r v inv))
    (k : Rates) (G : Call → ℝ) :
    bill L m W A k J b G 0 (.perm r v inv) ≤
      (cap m r v:ℝ) * permRate L A k +
        22*((batch L m J (.perm r v inv)).map fun a => |G a|).sum := by
  let M := cap m r v
  obtain ⟨_,hv,hr,h1,h2,h3⟩ := hq
  obtain ⟨_,_,hj,hb,hh,_⟩ := ht
  have hi : RowHalvingScale.Input L M r v := ⟨by omega,h1,h2,h3,min_le_right ..⟩
  have hs : ((r*v:ℕ):ℝ) ≤ Real.exp (2*L) := by
    rw [Nat.cast_mul,two_mul,Real.exp_add]
    exact mul_le_mul ((Nat.cast_le.mpr (h3.trans (min_le_left _ _))).trans he)
      ((Nat.cast_le.mpr (hv.trans hw)).trans he) (by positivity) (by positivity)
  have hc := RowHalvingScale.ordinary hi hs hj hb hh G 0 0 k.K k.C k.e k.c
  have hz : (if inv then signCost M else 0) ≤ (M:ℝ) * (L:ℝ)^9 := by
    split
    · exact signCost_le hL (hr.trans h3) ((min_le_left _ _).trans hm)
    · positivity
  have eq : overhead L M A 2 k.K k.C k.e k.c + (M:ℝ) * (L:ℝ)^9 =
      (M:ℝ) * permRate L A k := by
    unfold permRate overhead
    rw [Nat.cast_one]
    ring
  simp only [bill,batch,Pi.zero_apply]
  linarith only [hc,hz,eq]

theorem bill_zero_le (hL : 100 ≤ L) (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hw : W ≤ m) (hq : q.Valid L m W) (ht : timed L m A J b q)
    (k : Rates) (G : Call → ℝ) :
    bill L m W A k J b G 0 q ≤ (q.cap m:ℝ)*rawPrice L A k +
      22*((batch L m J q).map (fun a => |G a|)).sum := by
  obtain ⟨hs,hl,hr,hp⟩ := raw_bounds L A k
  cases q with
  | small =>
    simp only [bill,batch,Site.cap,List.map_nil,List.sum_nil,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  | leaf s v =>
    simp only [bill,batch,Site.cap,List.map_nil,List.sum_nil,mul_zero,add_zero]
    rw [mul_comm k.node.leaf,mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  | perm r v inv =>
    exact (perm_local_le hL hm he hw hq ht k G).trans
      (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity)) le_rfl)
  | extend u s v =>
    let M := cap m s v
    let g := fun a => G (row L u s v a)
    have ha := row_local_le hq.2.2 ((Nat.cast_le.mpr (min_le_left _ _)).trans he)
      g k.node.row k.node.rowPower
    have hn : 0 ≤ ((RowRecursionPrice.changes L M u s v).map fun a => |g a|).sum := by
      apply List.sum_nonneg
      intro y hy
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
      exact abs_nonneg _
    simp only [bill,batch,List.map_map,Pi.zero_apply]
    exact ha.trans (add_le_add (mul_le_mul_of_nonneg_left hr (by positivity))
      (le_mul_of_one_le_left hn (by norm_num : (1:ℝ) ≤ 22)))

theorem bill_global_le (hL : 100 ≤ L) (hm : m ≤ 4^L) (he : (m:ℝ) ≤ Real.exp L)
    (hw : W ≤ m) (hq : q.Valid L m W) (ht : timed L m A J b q)
    (k : Rates) (G : Call → ℝ) (F : ℕ → ℕ → ℝ)
    (hf : ∀ i ∈ q.requests L m, 0 ≤ clipped W F i) :
    bill L m W A k J b G F q ≤ (q.cap m:ℝ)*rawPrice L A k +
      22*((batch L m J q).map (fun a => |G a|)).sum +
      22*((q.requests L m).map (clipped W F)).sum :=
  (bill_site_le L m W A k J b G F q hf).trans
    (add_le_add (bill_zero_le hL hm he hw hq ht k G) le_rfl)

end FourierSchur.RecursionNode

end
end

-- Recursion Node Print Binary
section

/-! A binary reciprocal request. The reciprocal r contributes its input
bit length only: neither decoding nor printing uses r as a unary counter. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
noncomputable section
namespace FourierSchur.RecursionNodePrint
open RecursionNode A2TM EffectiveLibraryBits TMList
open EffectiveLibraryBinary (nat_eq nat_lt nat_le nat_sub nat_mul)
open SmallUniform (nplus nprod npow max_fast min_fast)

open SmallEraseTM (parameters)
open EffectiveLibraryTime (Writes charge query)
open Polynomial (X eval_X)

def request (k : ℕ) := Rows.mk (top (bits (argN k) (argT k)) (argN k) (argW k))
def requestTime (q : ℕ × ℕ) := argN q.1 + argW q.1 + q.2 + (parameters.encode q.1).length

theorem request_eq (n W r : ℕ) :
    (request (index r n W)).vals = top (bits n r) n W := by
  simp only [index,request,argN,argT,argW,Nat.unpair_pair]

theorem parseRequest :
    Writes requestTime (query parameters) (fun q => code (request q.1)) := by
  let C := fun _ : ℕ => ([] : Model.Circuit 0)
  have hx : Writes requestTime (query parameters) (fun q => code q.1) := by
    exact (SmallUniform.binary_k C).reindex id X (fun q => by
      simp only [id_eq,C,charge,List.length_nil,eval_X,requestTime]
      omega)
  have hd {f : ℕ → ℕ} (hf : Fast f) (hf' : ∀ k, f k ≤ argN k + argW k) :
      Writes requestTime (query parameters) (fun q => code (Ix.mk (f q.1))) := by
    have hn := (TMPlaceCore.fast_unsigned.comp hf).apply (u:=fun q : ℕ × ℕ => q.1) hx
    exact EffectiveLibraryArithmetic.decode (n:=fun q : ℕ × ℕ => f q.1) hn X
      (fun q => by rw [eval_X,requestTime]; have := hf' q.1; omega)
  have hn := hd argN_fast (fun _ => Nat.le_add_right _ _)
  have hw := hd argW_fast (fun _ => Nat.le_add_left _ _)
  have hr := argT_fast.apply (u:=fun q : ℕ × ℕ => q.1) hx
  have hk := EffectiveLibraryInteger.tuple (f:=fun q : ℕ × ℕ => argT q.1)
    (g:=fun q => (Ix.mk (argN q.1),Ix.mk (argW q.1))) hr
    (EffectiveLibraryInteger.tuple hn hw)
  have h := fast_id (α:=ℕ × Ix × Ix)
  have hm := Small.of_fast h.snd.fst
  have ht := (RowHalvingPrint.small_clog.comp
    (nprod (nprod (fast_const 2) hm.binary) h.fst)).add (Small.const 2)
  exact (top_fast ht hm (Small.of_fast h.snd.snd)).apply
    (u:=fun q : ℕ × ℕ => (argT q.1,Ix.mk (argN q.1),Ix.mk (argW q.1))) hk

theorem request_charged {w : ℕ → ℕ} (C : ∀ k, Model.Circuit (w k))
    (h : ∀ k, argN k + argW k ≤ (C k).length) :
    Writes (charge parameters C) (query parameters) (fun q => code (request q.1)) :=
  parseRequest.reindex id X (fun q => by
    rw [eval_X]
    exact Nat.add_le_add_right (Nat.add_le_add_right (h q.1) _) _)

end FourierSchur.RecursionNodePrint

end
end

-- Small Uniform Layer Width
section

/-! # Exact binary header arithmetic for every stage, independent of its subcircuits -/
set_option autoImplicit false
set_option maxHeartbeats 180000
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

open SmallGrowth
open BitCircuit (width Encoding)

theorem via_space_fast {B : ℕ → Type} [∀ k, Encoding (B k)] {H : ℕ → ℕ}
    (hb : Fast (fun k => width (B k))) (hh : Fast H) :
    Fast (fun k => viaSpace k (B k) (H k)) := by
  have ht := nplus path_width_fast diagram_room_fast
  exact nplus (nplus book_width_fast hb)
    (nplus (max_fast (nplus labelBits_fast ht) (fast_const 0)) (nprod (fast_const 16) hh))

theorem fetch_fast : Fast fetchPrice := by
  have hu := nplus (fast_const 2) (nplus (nprod slot_width_fast (fast_const 2)) (fast_const 2))
  exact nplus (nprod cap_fast (nplus (nplus hu (fast_const 0))
    (nprod cell_width_fast (fast_const 3)))) (fast_const 2)

theorem locate_fast : Fast locatePrice := by
  have hu := nplus (fast_const 2) (nplus (nprod item_width_fast (fast_const 2)) (fast_const 2))
  exact nplus (nprod cap_fast (nplus (nplus hu (fast_const 2))
    (nprod slot_width_fast (fast_const 3)))) (fast_const 2)

theorem forward_space_fast : Fast forwardSpace := by
  have h := nprod bits_small.binary (fast_const 2)
  have ha := nprod succ_fast (nplus h h)
  have hv := via_space_fast (B:=Slot) slot_width_fast fetch_fast
  exact nplus (nplus labelBits_fast cell_width_fast)
    (nplus (max_fast (fast_const 0) hv) (nprod (fast_const 16) (nplus ha ha)))

theorem inverse_space_fast : Fast inverseSpace := by
  have h := nplus (nprod (fast_const 7) index_fast) (fast_const 9)
  have ha := nprod (fast_id (α:=ℕ)) (nplus h h)
  have hv := via_space_fast (B:=CellPos) cell_width_fast locate_fast
  exact nplus (nplus labelBits_fast cell_width_fast)
    (nplus (nprod (fast_const 16) (nplus ha ha)) (max_fast (fast_const 0) hv))

theorem input_width_fast : Fast (fun k => width (SmallGrowth.Input k)) :=
  nplus labelBits_fast slot_width_fast

theorem map_room_fast : Fast mapRoom :=
  nplus (nplus input_width_fast after_fast) (max_fast forward_space_fast inverse_space_fast)

variable {α : Type} [Data α] {x y z : α → ℕ}

theorem growth_room_fast (hx : Fast x) (hy : Fast y) :
    Fast (fun q => SmallGrowth.room (x q) (y q)) :=
  max_fast (nplus (input_width_fast.comp hx) (label_space_fast hx hy)) (map_room_fast.comp hx)

theorem bank_fast (hx : Fast x) (hy : Fast y) (hz : Fast z) :
    Fast (fun q => bankSize (x q) (y q) (z q)) :=
  max_fast (growth_room_fast hx hy) (nplus (after_fast.comp hx) (budget_family hx hz))

theorem layer_width_fast (hx : Fast x) (hy : Fast y) (hz : Fast z) :
    Fast (fun q => widthLayer (x q) (y q) (z q)) :=
  nplus (registers_fast.comp hx) (bank_fast hx hy hz)

theorem layer_space_fast (hx : Fast x) (hy : Fast y) (hz : Fast z) :
    Fast (fun q => spaceLayer (x q) (y q) (z q)) := by
  have hw := layer_width_fast hx hy hz
  exact nplus hw (nplus (fast_const 1) (testAux_fast hx hw))

theorem stageSize_fast : Fast (fun z : ℕ => stageSize z.unpair.1 z.unpair.2) :=
  layer_space_fast level_fast (timeBits_fast.comp TMPair.unpair.fst)
    (timeBits_fast.comp TMPair.unpair.fst)

end FourierSchur.SmallUniform

end
end

-- Pulse Compact Intertwine
section

/-! # Tensor powers on a fixed length sector, in both orientations -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 130000
noncomputable section
namespace FourierSchur.PulseCompact
open HaarTrace Finset Tableaux PulseCoordinate HighestWeight
open DigitalPulse (unitMatrix ideal word_target)
open scoped Classical Matrix Matrix.Norms.L2Operator
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E] {n m : ℕ}

theorem tensor_intertwine (dual : Bool) (t : ℝ) (Z : Matrix (Fin m) (Fin m) ℂ)
    (U : Fin m → Fin m → Op E) (F : E →ₗ[ℂ] (Word n m → ℂ))
    (h : ∀ i j v, F (U i j v) = Haar.oriented dual (unitMatrix n) i j *ᵥ F v) (v : E) :
    F (orbit ((-Complex.I) • ∑ i, ∑ j, Z i j • U i j) t v) =
      powerMatrix n (ideal dual t Z) *ᵥ F v := by
  unfold orbit
  rw [word_target]
  refine exp_read F _ _ ?_ v
  intro w
  rw [← Complex.coe_smul]
  simp only [_root_.smul_apply,_root_.sum_apply,map_smul,map_sum,h,DigitalPulse.J,
    Collective.J,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mulVec,Matrix.sum_mulVec,
    smul_smul,mul_comm (t:ℂ) (-Complex.I)]

end FourierSchur.PulseCompact

end
end

-- Pulse Route Address
section

/-!
# Exact all-group lengths and local ordinal numbers

The ordered enumerations here are the very equivalences used in
PulseCompact.insert. No post-sorting permutation of a subword is hidden.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open FourierSchur.RoutingRecord
open FourierSchur.PulseSparse (Requests codeQ key stop key_inj key_lt)
namespace FourierSchur.PulseRoute

variable {k m p w : ℕ}

def Unique (q : Requests p m) :=
  ∀ s t a, q s = some a → q t = some a → s = t

theorem all_unique (p : ℕ) : Unique (allGroups p) :=
  fun _ _ _ h g => Option.some.inj (h.trans g.symm)

theorem key_of_some {q : Requests p m} {s : Fin m} {a : Word p} (h : q s = some a) :
    codeQ q s = key a := by rw [codeQ,h]; rfl

theorem some_of_key {q : Requests p m} {s : Fin m} {a : Word p} (h : codeQ q s = key a) :
    q s = some a := PulseSparse.addr_inj h

theorem tape_left (q : Requests p m) (x : Source p w k) (i : Fin k) :
    tape q x (Fin.castAdd m i) = key (mask x i) := Fin.append_left _ _ _

theorem tape_right (q : Requests p m) (x : Source p w k) (s : Fin m) :
    tape q x (Fin.natAdd k s) = codeQ q s := Fin.append_right _ _ _

theorem length_le (q : Requests p m) (x : Source p w k) (s : Fin m) :
    (length q x s).val ≤ k+m := by
  rw [length]
  split
  · exact earlier_le _ _
  · exact Nat.zero_le _

theorem length_zero (q : Requests p m) (x : Source p w k) (s : Fin m) (h : q s = none) :
    length q x s = 0 := by simp [length,codeQ,h,PulseSparse.addr]

theorem length_exact (q : Requests p m) (hu : Unique q) (x : Source p w k) (s : Fin m)
    (a : Word p) (h : q s = some a) : (length q x s).val = (packed a x).1.card := by
  have he : earlier (tape q x) (Fin.natAdd k s) = (packed a x).1.image (Fin.castAdd m) := by
    ext i
    simp only [earlier,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    cases i using Fin.addCases with
    | left j =>
      have hj : Fin.castAdd m j < Fin.natAdd k s := by
        simp only [Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd]; omega
      simp only [tape_left,tape_right,key_of_some h,key_inj.eq_iff,hj,true_and,packed_mem]
      constructor
      · exact fun e => ⟨j,e,rfl⟩
      · rintro ⟨i,hi,e⟩
        have hij : i = j := Fin.ext (congrArg (fun u : Fin (k+m) => u.val) e)
        exact hij ▸ hi
    | right j =>
      constructor
      · rintro ⟨hj,e⟩
        rw [tape_right,tape_right,key_of_some h] at e
        exact (hj.ne (congrArg (Fin.natAdd k) (hu j s a (some_of_key e) h))).elim
      · rintro ⟨i,_,hi⟩
        have hv := congrArg Fin.val hi
        simp only [Fin.val_castAdd,Fin.val_natAdd] at hv
        omega
  simp only [length,key_of_some h,decide_eq_true (key_lt a),if_true,rank,he]
  exact Finset.card_image_of_injective _ (fun i j e =>
    Fin.ext (congrArg (fun t : Fin (k+m) => t.val) e))

theorem position_at (q : Requests p m) (x : Source p w k) (a : Word p)
    (j : Fin (packed a x).1.card) :
    (position q x ((packed a x).1.orderIsoOfFin rfl j).val).val = j.val := by
  let S := (packed a x).1
  let e := S.orderIsoOfFin rfl
  let f := fun i : Fin S.card => Fin.castAdd m (e i).val
  have hf : StrictMono f := by
    intro i i' hi
    exact e.strictMono hi
  have he : earlier (tape q x) (f j) = (Finset.Iio j).image f := by
    ext t
    simp only [earlier,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,Finset.mem_Iio]
    constructor
    · rintro ⟨ht,h⟩
      cases t using Fin.addCases with
      | left i =>
        have h₀ := (packed_mem a x (e j).val).mp (e j).property
        change tape q x _ = tape q x (Fin.castAdd m (e j).val) at h
        rw [tape_left,tape_left,h₀] at h
        have hi := (packed_mem a x i).mpr (key_inj h)
        obtain ⟨v,hv⟩ := e.surjective ⟨i,hi⟩
        have ev : f v = Fin.castAdd m i := by simp only [f,hv]
        exact ⟨v,hf.lt_iff_lt.mp (ev.symm ▸ ht),ev⟩
      | right i =>
        simp only [f,Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd] at ht
        have := (e j).val.isLt
        omega
    · rintro ⟨i,hij,rfl⟩
      refine ⟨hf hij,?_⟩
      simp only [f,tape_left,(packed_mem a x (e i).val).mp (e i).property,
        (packed_mem a x (e j).val).mp (e j).property]
  change (earlier (tape q x) (f j)).card = j.val
  rw [he,Finset.card_image_of_injective _ hf.injective,Fin.card_Iio]

theorem within (q : Requests p m) (x : Source p w k) (i : Fin k) (a : Word p)
    (h : mask x i = a) :
    ∃ j : Fin (packed a x).1.card, ((packed a x).1.orderIsoOfFin rfl j).val = i ∧
      (position q x i).val = j.val := by
  obtain ⟨j,hj⟩ := ((packed a x).1.orderIsoOfFin rfl).surjective
    ⟨i,(packed_mem a x i).mpr h⟩
  have e : ((packed a x).1.orderIsoOfFin rfl j).val = i := congrArg Subtype.val hj
  exact ⟨j,e,by rw [← e,position_at]⟩

theorem index_inj (q : Requests p m) (x : Source p w k) :
    Function.Injective (index q x) := by
  intro i j h
  have e : (key (mask x i),position q x i) = (key (mask x j),position q x j) := zip_inj h
  obtain ⟨ek,er⟩ := Prod.mk.inj e
  obtain ⟨u,hu,eu⟩ := within q x i _ (key_inj ek)
  obtain ⟨v,hv,ev⟩ := within q x j _ rfl
  have huv : u = v := Fin.ext (eu.symm.trans ((congrArg Fin.val er).trans ev))
  exact hu.symm.trans (huv ▸ hv)

theorem dense_length (B : ℕ) (x : Source p w k) (a : Word p) :
    ((dense B x).2 a).1.val = (packed a x).1.card :=
  length_exact _ (all_unique p) x a a rfl

end FourierSchur.PulseRoute

end
end

-- Pulse Grid Restore Turn
section

/-! # Joint sampling followed by its adjoint, in either quadrature basis -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
open HaarLoops Fock FockDomain FockCoordinate Finset MeasureTheory
variable {g r N : ℕ} [NeZero N] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
set_option synthInstance.maxSize 720
open HermiteState SchwartzMap GridOperators
variable [CompleteSpace V]
open Oscillator FockFields

theorem turn_other {M : Type} [Fintype M] [DecidableEq M] (m : M) :
    turn true * Q (X:=Unit) false m = -(Q true m * turn true) := by
  apply op_ext
  rintro ⟨x,n⟩
  simp only [Q,if_true,Bool.false_eq_true,if_false,act_mul,FockFields.position,FockFields.momentum,
    act_smul,act_add,act_sub,act_neg,create_basis,annihilate_basis,turn_basis,map_smul,map_add]
  by_cases hn : n m = 0
  · simp only [rotor_up,hn,Nat.cast_zero,Real.sqrt_zero,Complex.ofReal_zero,zero_smul,
      zero_mul,sub_zero,add_zero,smul_smul,← neg_smul]
    apply congrArg (fun z : ℂ => z • basis (x,up m n))
    ring
  · simp only [rotor_up,rotor_down m n hn,smul_add,smul_smul,sub_eq_add_neg,
      neg_add,← neg_smul]
    apply congrArg₂ (· + ·)
    · apply congrArg (fun z : ℂ => z • basis (x,up m n))
      ring
    · apply congrArg (fun z : ℂ => z • basis (x,down m n))
      ring

theorem turn_norm (v : Domain V g r) :
    ‖fockMap V g r (turn true) v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [HaarPulse.square_norm,turn_cancel,map_one,Module.End.one_apply]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) v

theorem turn_components (m : Axis g r) (v : Domain V g r) :
    let w := fockMap V g r (turn true) v
    ‖fockMap V g r (Q false m) w‖ + ‖fockMap V g r (Q true m) w‖ =
      ‖fockMap V g r (Q false m) v‖ + ‖fockMap V g r (Q true m) v‖ := by
  have he : Q (X:=Unit) false m * turn true = turn true * Q true m := (turn_Q true m).symm
  have hf : Q (X:=Unit) true m * turn true = -(turn true * Q false m) := by
    rw [turn_other,neg_neg]
  have hneg (x : Domain V g r) : ‖-x‖ = ‖x‖ := norm_neg x
  dsimp only
  rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,he,hf,
    map_neg,LinearMap.neg_apply,hneg,map_mul,map_mul,Module.End.mul_apply,
    Module.End.mul_apply,turn_norm,turn_norm,add_comm]

omit [CompleteSpace V] in
theorem turn_waves (v : Domain V g r) :
    waves false (fockMap V g r (turn true) v) = waves true v := by
  apply Lp.ext
  filter_upwards [waves_ae false (fockMap V g r (turn true) v),waves_ae true v] with u hu hv
  rw [hu,hv,← view_end true]
  change _ = read false u (fockMap V g r (spin (if true then univ else ∅)) v)
  rw [spin_end true]

def recover (N : ℕ) [NeZero N] (M V : Type) [Fintype M] [DecidableEq M]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] :
    Field M V →L[ℂ] Field M V :=
  (ContinuousLinearMap.adjoint (boxE M N V)).comp (boxE M N V) -
    ContinuousLinearMap.id ℂ _

theorem restore_position (N : ℕ) [NeZero N] (hN : Even N) (v : Domain V g r) :
    ‖recover N (Axis g r) V (waves false v)‖ ≤
      ∑ m : Axis g r, Grid.spacing N *
        (‖fockMap V g r (Q false m) v‖ + ‖fockMap V g r (Q true m) v‖) := by
  have hh := partial_restore N hN univ v
  rw [hybrid_zero,box_adjoint,norm_sub_rev] at hh
  exact hh

theorem restore_core (N : ℕ) [NeZero N] (hN : Even N) (q : Bool) (v : Domain V g r) :
    ‖recover N (Axis g r) V (measureBasis (H:=V) (g:=g) (r:=r) q v)‖ ≤
      ∑ m : Axis g r, Grid.spacing N *
        (‖fockMap V g r (Q false m) v‖ + ‖fockMap V g r (Q true m) v‖) := by
  cases q
  · exact restore_position N hN v
  · have h := restore_position N hN (fockMap V g r (turn true) v)
    rw [turn_waves] at h
    refine h.trans_eq (sum_congr rfl fun m _ => ?_)
    exact congrArg (Grid.spacing N * ·) (turn_components m v)

end FourierSchur.PulseGrid

end
end
