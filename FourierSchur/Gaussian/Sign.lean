import FourierSchur.Interactions.ShareNarrow
import FourierSchur.MainResults.TransformDefinitions
import FourierSchur.QueryCircuits.QueryScanSort
import FourierSchur.RowOperations.RowRecursionSplitLength
import FourierSchur.CircuitPrimitives.FockUnitaryPulseFull
import FourierSchur.HarmonicAnalysis.HaarActionPin
import FourierSchur.HarmonicAnalysis.HaarPolyWeight
import FourierSchur.Discretization.GridGroverInput
import FourierSchur.Gaussian.StatePreparation
import FourierSchur.RowOperations.RowHalvingScaleLayer
import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.Interactions.PriceChecked
import FourierSchur.CircuitPrimitives.UniformDigitPhase
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.HarmonicAnalysis.FockExpansion
import FourierSchur.Synthesis.UniformSynthesis
import FourierSchur.QueryCircuits.QueryNarrowBoth

-- Discrete Gaussian Main Sign
section

/-! Generated sign extension, including the equal-width case.
An unused spare wire makes every indexed row a valid CNOT, even off the loop. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.DiscreteGaussianMain
open Model Model.Generation SmallUniform Toffoli
open SmallEraseTM (parameters)
open NandCompiler (ket join left right zeros bits_ext join_left join_right right_inj separate)
open EffectiveLibraryBits
variable {w l j : ℕ}

def source (w l : ℕ) := left (w+1) (l+1) (Fin.last w)
def target (w l j : ℕ) := right (w+1) (l+1) (item l j)

theorem distinct (w l j : ℕ) : source w l ≠ target w l j := separate _ _ _ _

def copyRow (w l j : ℕ) : Circuit (w+1+(l+1)) :=
  [controlNot (source w l) (target w l j) (distinct w l j)]

def copyPrefix (w l j : ℕ) := (List.range j).flatMap (copyRow w l)

def extendSign (w l : ℕ) := copyPrefix w l l

theorem copy_length (w l j : ℕ) : (copyPrefix w l j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [copyPrefix,List.range_succ,List.flatMap_append,List.flatMap_singleton,
      List.length_append,← copyPrefix,ih]
    rfl

def copying (x : Bits (w+1)) (l j : ℕ) :=
  join x (fun i : Fin (l+1) => if i.val < j then x (Fin.last w) else false)

theorem step_copy (x : Bits (w+1)) (hj : j < l) :
    run (copyRow w l j) (ket (copying x l j)) = ket (copying x l (j+1)) := by
  let i := source w l
  let k := target w l j
  let b := copying x l j
  have hc : run (copyRow w l j) (ket b) = ket (Function.update b k (b k ^^ b i)) := by
    change (controlNot i k _).act (basis b) = basis _
    rw [controlNot_action]
    cases e : b i <;> simp [flipAt]
  have h : (item l j).val = j := min_eq_left hj.le
  have hi : b i = x (Fin.last w) := join_left _ _ _
  have hz : b k = false := by
    unfold b k copying target
    rw [join_right,h,if_neg (lt_irrefl _)]
  rw [hc,hz,hi,Bool.false_xor]
  apply congrArg ket
  apply bits_ext
  · intro a
    rw [Function.update_of_ne (show left _ _ a ≠ k from separate _ _ _ _)]
    exact (join_left _ _ a).trans (join_left _ _ a).symm
  · intro a
    by_cases e : a = item l j
    · subst a
      unfold k target
      rw [Function.update_self,copying,join_right,h,if_pos (Nat.lt_succ_self _)]
    · have ha : a.val ≠ j := fun g => e (Fin.ext (g.trans h.symm))
      unfold k target
      rw [Function.update_of_ne ((right_inj (w+1) (l+1)).ne e)]
      unfold b copying
      rw [join_right,join_right]
      split_ifs <;> first | rfl | omega

theorem prefix_run (x : Bits (w+1)) (h : j ≤ l) :
    run (copyPrefix w l j) (clean (w+1) (l+1) (ket x)) = ket (copying x l j) := by
  induction j with
  | zero =>
    rw [NandCompiler.clean_ket]
    simp [copyPrefix,copying,run]
    rfl
  | succ j ih =>
    rw [copyPrefix,List.range_succ,List.flatMap_append,List.flatMap_singleton,
      run_append,← copyPrefix,ih (by omega),step_copy x (by omega)]

theorem extension (x : Bits (w+1)) (l : ℕ) :
    run (extendSign w l) (clean (w+1) (l+1) (ket x)) =
      clean (w+1+l) 1 (ket (join x (fun _ : Fin l => x (Fin.last w)))) := by
  rw [extendSign,prefix_run x le_rfl,NandCompiler.clean_ket]
  apply congrArg ket
  funext i
  unfold copying
  simp only [FlagFourier.join_at,zeros]
  split_ifs <;> first | rfl | omega

theorem extension_uniform {u v : ℕ → ℕ} (hu : Fast u) (hv : Fast v) :
    Uniform parameters (fun q => u q+1+(v q+1)) (fun q => extendSign (u q) (v q)) := by
  have hw := EffectiveLibraryBinary.nat_add.comp ((succ_fast.comp hu).pair (succ_fast.comp hv))
  have hf := hu.comp TMPair.unpair.fst
  have hg := hv.comp TMPair.unpair.fst
  have ht := EffectiveLibraryBinary.nat_add.comp ((succ_fast.comp hf).pair
    (min_fast.comp (TMPair.unpair.snd.pair hg)))
  refine uniform_range (fun q => copyRow (u q) (v q)) hw hv (fun q =>
    (copy_length _ _ _).symm.le) ?_
  exact uniform_two (i:=fun z => source (u z.unpair.1) (v z.unpair.1))
    (j:=fun z => target (u z.unpair.1) (v z.unpair.1) z.unpair.2) (perm cx) (print_perm cx)
    (hw.comp TMPair.unpair.fst) hf ht (fun _ => distinct _ _ _)

end FourierSchur.DiscreteGaussianMain

end
end

-- Small Uniform Guard
section

/-! # Binary bit selection and guarded generation of two bounded subcircuits -/
set_option autoImplicit false
set_option maxHeartbeats 650000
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

open Polynomial (X eval_X eval_add eval_C)
open SmallCycleControl (bits)
variable {w : ℕ → ℕ} {C D : ∀ i, Circuit (w i)}

theorem small_of_cap {α : Type} [Data α] {f g : α → ℕ} (hf : Fast f) (hg : Small g)
    (h : ∀ a, f a ≤ g a) : Small f := by
  obtain ⟨P,hP⟩ := hg.bound
  exact EffectiveLibraryArithmetic.decode (n:=f)
    (EffectiveLibraryInteger.unsigned_iff.mpr hf) P (fun a => (h a).trans (hP a))

theorem bit_clamp (x j : ℕ) :
    x.testBit j = x.testBit (min j (bits x)) := by
  rcases le_total j (bits x) with h | h
  · rw [min_eq_left h]
  · have ht : x < 2^bits x := Nat.le_pow_clog (by decide) (x+1)
    have hu := ht.trans_le (Nat.pow_le_pow_right (by decide) h)
    rw [min_eq_right h,Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_eq_of_lt ht,Nat.div_eq_of_lt hu]

theorem bit_fast : Fast (fun x : ℕ × ℕ => x.1.testBit x.2) := by
  have hh := fast_id (α:=ℕ × ℕ)
  have hc := small_of_cap (min_fast.comp (hh.snd.pair (bits_small.binary.comp hh.fst)))
    (bits_small.comp hh.fst) (fun x => min_le_right _ _)
  have hp := A2TMSqrt.power hc
  have h := TMDiv.nat_mod.comp ((TMDiv.nat_div.comp (hh.fst.pair hp)).pair (fast_const 2))
  have hv := EffectiveLibraryBinary.nat_eq.comp (h.pair (fast_const 1))
  have he : (fun x : ℕ × ℕ => x.1.testBit x.2) =
      (fun x => decide (x.1 / 2^(min x.2 (bits x.1)) % 2 = 1)) := by
    funext x
    rw [bit_clamp,Nat.testBit_eq_decide_div_mod_eq]
  rw [he]
  exact hv

theorem uniform_branch (hC : Uniform parameters w C) (hD : Uniform parameters w D)
    {f : ℕ → Bool} (hf : Fast f) (B : ℕ)
    (hc : ∀ i, (C i).length ≤ B) (hd : ∀ i, (D i).length ≤ B) :
    Uniform parameters w (fun i => if f i then C i else D i) := by
  let E := fun i => if f i then C i else D i
  obtain ⟨y,hy,h₁⟩ := (uniform_iff parameters C).mp hC
  obtain ⟨z,hz,h₂⟩ := (uniform_iff parameters D).mp hD
  have hY : Writes (charge parameters E) (query parameters) y := by
    refine hy.reindex id (X+Polynomial.C B) ?_
    intro t
    rw [eval_add,eval_X,eval_C]
    simp only [charge,id]
    have := hc t.1
    omega
  have hZ : Writes (charge parameters E) (query parameters) z := by
    refine hz.reindex id (X+Polynomial.C B) ?_
    intro t
    rw [eval_add,eval_X,eval_C]
    simp only [charge,id]
    have := hd t.1
    omega
  have hu := EffectiveLibraryInteger.tuple (f:=y) (g:=z) hY hZ
  have ha := hf.apply (u:=Prod.fst) (binary_k E)
  have hs := EffectiveLibraryInteger.tuple (f:=fun t : ℕ × ℕ => f t.1)
    (g:=fun t => (y t,z t)) ha hu
  have h := fast_id (α:=Bool × Tape × Tape)
  have ho := (h.fst.branch h.snd.fst h.snd.snd).apply
    (u:=fun t : ℕ × ℕ => (f t.1,y t,z t)) hs
  apply (uniform_iff parameters E).mpr
  refine ⟨fun t => if f t.1 then y t else z t,ho,?_⟩
  intro t
  unfold describes E
  dsimp only
  split
  · exact h₁ t
  · exact h₂ t

end FourierSchur.SmallUniform

end
end

-- Small Uniform Assemble
section

/-! # Physical, adjoint, and time bounds for the ordered machine output -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open SmallCycleControl (registers)
open SmallValid (bits)
open EffectiveLibraryBinary (nat_sub)
open SmallDigits (precision)

open SmallCycleControl (wires)
open SmallGrowth (costLayer errorLayer spaceLayer)
open SmallDigits (space cost loss)
variable {W : ℕ}

theorem sound_at {C : Circuit (spaceLayer k p p)}
    (h : prewidth n (k+1) + spaceLayer k p p ≤ W)
    (g : prewidth n (k+1) + wires k ≤ W)
    (hc : C.length ≤ costLayer k p p) (ec : StageExec k C (errorLayer k p p)) :
    RowSound n p k (block _ h C ++ block _ g (drop k)) := by
  have hw : wires k ≤ spaceLayer k p p := by obtain ⟨_,b,_⟩ := ec; exact b
  let d := widen hw (drop k)
  have he : run (block _ h d) = run (block _ g (drop k)) := by
    have h₀ : 0 + wires k ≤ spaceLayer k p p := by rw [zero_add]; exact hw
    have hi := block_nested h₀ h g (add_zero _).symm (drop k)
    rw [block_run,block_top] at hi
    rw [block_run]
    exact hi
  refine ⟨h,C ++ d,?_,?_,?_,execute_drop ec hw⟩
  · apply LinearIsometryEquiv.ext
    intro x
    rw [block_append,run_append,run_append,he]
  · rw [List.length_append,List.length_append,block_length,block_length]
    exact congrArg (C.length + ·) (widen_length hw _)
  · rw [List.length_append]
    apply Nat.add_le_add hc
    rw [show d = widen hw (drop k) from rfl,widen_length,drop_length]
    exact Nat.le_add_left _ _

def stageSize (q j : ℕ) := spaceLayer (level q j) (timeBits q) (timeBits q)
def stageCost (q j : ℕ) := costLayer (level q j) (timeBits q) (timeBits q)
def stageError (q j : ℕ) := errorLayer (level q j) (timeBits q) (timeBits q)
abbrev Stages := ∀ q j : ℕ, Circuit (stageSize q j)

def Correct (C : Stages) : Prop :=
  ∀ q j, (C q j).length ≤ stageCost q j ∧
    StageExec (level q j) (C q j) (stageError q j)

theorem stage_core {G : ℕ} {δ : ℝ} (h : SmallGrowth.Implements k N G δ) :
    ∃ c : Circuit N, c.length ≤ G ∧ StageExec k c δ := by
  obtain ⟨hi,ho,c,hc,ec,_⟩ := h
  exact ⟨c,hc,hi,ho,ec⟩

theorem exists_stages : ∃ C : Stages, Correct C := by
  have h (q j : ℕ) : ∃ c : Circuit (stageSize q j),
      c.length ≤ stageCost q j ∧ StageExec (level q j) c (stageError q j) := by
    exact stage_core (SmallGrowth.stage (level_pos q j) (timeBits q) (timeBits q)
      (SmallDigits.addresses (level_lt q j) q.unpair.2))
  exact ⟨fun q j => (h q j).choose,fun q j => (h q j).choose_spec⟩

theorem stage_fit (q j : ℕ) : offset q j + stageSize q j ≤ work q :=
  fits_level q.unpair.2 (level_pos q j) (level_lt q j)

def cell (C : Stages) (q j : ℕ) : Circuit (work q) :=
  block (offset q j) (stage_fit q j) (C q j) ++ onRow drop q j

def assemble (C : Stages) := rows (cell C) count

theorem cell_sound {C : Stages} (h : Correct C) (q j : ℕ) (hj : j < count q) :
    RowSound (degree q) (timeBits q) (j+1) (cell C q j) := by
  rw [← level_eq hj]
  exact sound_at (n:=degree q) (p:=timeBits q) (k:=level q j)
    (stage_fit q j) (fits_offset q j) (h q j).1 (h q j).2

theorem assembled {C : Stages} (h : Correct C) (q : ℕ) :
    ((assemble C q).length:ℝ) ≤ SmallCost.gates (degree q) (timeBits q) ∧
    SmallQFT.Action (degree q) (work q) (assemble C q) (((2:ℝ)^q.unpair.2)⁻¹) := by
  have hr := room (degree q) q.unpair.2 (le_trans (by decide : 1 ≤ 2) (degree_ge q))
  have hx : count q+1 = degree q := rfl
  have hp := prefix_rows (R:=cell C q) (n:=degree q) (p:=timeBits q) (k:=count q) hx.le
    hr.1 (cell_sound h q)
  have he := prefix_end (k:=count q) hp
  exact ⟨(Nat.cast_le.mpr he.1).trans hr.2,
    execute_fwd_rev he.2 (SmallDigits.accuracy (count q) q.unpair.2)⟩

end FourierSchur.SmallUniform

end
end

-- Row Halving Scale Phase
section

/-! Execute the common program at an arbitrary change site. Use the
physical control/word embedding to obtain a single size table across
all controls, including every occurrence in the phase program. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowHalvingScale
open PrefixCoordinates TwoGroupsCoherent QuerySegmentsLayer
open QuerySegmentsFlags QuerySegmentsBank QuerySegmentsSession
open QuerySegmentsTargets (Coeff energy data_norm)
open QueryPhysical (TwoWay Proposition71)
open QueryPulseThreshold (callExponent pulseDegree)
open QueryPulse PhaseLogCalls
open RowRecursionPrice (Table TableOK RowOK Covers layerDegree)
open InitCapacity (factor)
open InitSchedule (size)
variable {M r v L J k b n u G R t : ℕ} {A C δ : ℝ} {lib : QueryPhysical.Library}
  {I X : Type} [Fintype I] [Nonempty I]

abbrev alpha (A : ℝ) := A+1+1
abbrev degree (A : ℝ) := 3+(6+layerDegree (alpha A+4) 10)

theorem phase (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hA : 0 ≤ A) (hL : 4 ≤ L) (hw : (b:ℝ)+1 ≤ factor A C * L)
    (he : size (base L r) J + M ≤ 2^b) (c : Call) (hc : c ∈ calls L M r v J)
    [Nonempty (Fin c.change.alphabet)] (hk : 0 < k) (hkm : k ≤ M)
    (e : Fin n ≃ Sites k) {τ : I → Model.Bits u} (hτ : Function.Injective τ)
    (l : List Query) (hl : Common (scale A C L) (alpha A+1) l)
    (hp : Proposition71 lib (digits A C L) M c.change.alphabet c.D G δ)
    (hr : QueryPhysical.Priced lib R) (hδ : 0 ≤ δ)
    (hd : δ ≤ Real.exp (-callExponent (power A) 1 10 * scale A C L))
    (ht : 2 ≤ t) (hG : G ≤ (scale A C L)^t) (hR : R ≤ (scale A C L)^t) :
    let P := QueryCapacityPack.embed c.change.alphabet e hτ
    let N := scale A C L
    let z : I → ℝ := fun _ => c.z
    ∃ (ys : Query → Layers I k c.change.alphabet c.change.limit N 10 (alpha A+4))
      (rows : Query → Table),
      (∀ q ∈ l, WellFormed P X c.D N 10 (alpha A+4) (ys q)) ∧
      (∀ q ∈ l, List.Forall₂ (fun y a => Covers c.D y.s a ∧ RowOK c.change a)
        (ys q) (rows q)) ∧
      (∀ j : I, TableOK (N^degree A) c.change
        (l.flatMap fun q => ((ys q).zipWith
          (fun y a => List.replicate (y.z j).length a) (rows q)).flatten)) ∧
      ((∀ q ∈ l, Priced P X M c.D N 10 t (alpha A+4) (ys q)) →
        ∀ x : X → Coeff I k c.change.alphabet, (∀ i, energy (x i) ≤ 1) →
        (∀ i j a, c.change.limit < Tableaux.width a.1.val → x i j a = 0) →
        TwoWay (fun i => pack P (QuerySegmentsTargets.data (fun _ => 0) (x i)))
          (fun i => pack P (QuerySegmentsTargets.data z (x i)))
          (M * N^(pulseDegree (power A) 1 10 + 4*t + 21)) (Real.exp (-(alpha A)*N))) := by
  intro P N z
  obtain ⟨_,_,hm,_,hb,_,hv,hp',ha',hD,h₀,hneg,hz⟩ := stage h ha hL hw he c hc
  obtain ⟨hN,hn,_⟩ := enlarged (A+1) C (by omega : 1 ≤ L)
  have hN' : QueryPulseThreshold.threshold (alpha A+4+6) 1 10 ≤ scale A C L := hN
  have h4 : 4 ≤ N := hL.trans hn
  have hB := bank h ha hL hw he c hc hp hr hδ
  obtain ⟨ys,hy,hs⟩ := QuerySegmentsSession.narrow_run (X:=X) P
    (by unfold alpha; linarith : 0 ≤ alpha A+4) hN' hk hkm hm hb hv hD z
    (fun _ => ⟨h₀,hneg,hz⟩) hB hd ht hG hR (QueryCapacityPack.real_encoding _ e hτ) l hl.2.1
  obtain ⟨rows,ho,hq⟩ := RowRecursionPrice.script_table (c:=c.change) P hp' l hl.1 ys hy
  refine ⟨ys,rows,hy,ho,hq,?_⟩
  intro hcost x hx had
  have hx' : normalized P (fun i => QuerySegmentsTargets.data (fun _ => 0) (x i)) := by
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [data_norm,one_pow]
    exact hx i
  have hready : Ready z (family k c.change.alphabet) (QueryNarrow.domain c.change.limit) l
      (fun i => QuerySegmentsTargets.data (fun _ => 0) (x i)) := by
    obtain ⟨u,p,rfl⟩ := hl.2.2.1
    exact QueryNarrow.all_queries z (fun _ => ⟨h₀,hneg⟩) u p x had
  have h₁ := QuerySegmentsBank.two_way (hs hcost _ hx' hready)
  have h₂ := hl.2.2.2 ((Nat.cast_le.mpr hkm).trans hm) ((Nat.cast_le.mpr ha').trans hD)
    z (fun _ => ⟨h₀,hneg⟩) P x hx
  refine QueryPhysical.both ((h₁.trans h₂).mono ?_ ?_)
  · rw [add_zero]
    refine (Nat.mul_le_mul_right _ hl.1).trans ?_
    rw [show pulseDegree (power A) 1 10 + 4*t + 21 =
      (pulseDegree (power A) 1 10 + 4*t + 18)+3 by omega,pow_add]
    dsimp only [N,alpha,power]
    exact le_of_eq (by ring)
  · have hu := QueryPulse.call_tolerance hl.1 (alpha A+1)
    rw [show alpha A+1+((3:ℕ):ℝ) = alpha A+4 by norm_num; ring] at hu
    have hfour : 4 ≤ scale A C L := h4
    dsimp only [N]
    linarith only [hu,QueryPulse.three_errors hfour (alpha A), Real.exp_pos (-(alpha A+1)*(scale A C L:ℝ))]

end FourierSchur.RowHalvingScale

end
end

-- Row Halving Scale Roll
section

/-! Assembly of a single gate sequence, retaining charges through
initialization, serial halving and inverse extension. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingScale
open InitLaunch (Domain)
open InitSchedule (size precision fits)
open InitCapacity (factor)
open HalfPhysical (state)
open RowHalving (permutation charge prefixPrice loss)
open QueryPhysical (Library)
variable {M v u r d B h : ℕ} {A C L g δ : ℝ} {lib : Library} {l : List ℕ}

theorem terminal_trace (hu : 2 ≤ u) (e : u = r+d)
    (ext : Extend lib M r d h v (by omega) (by omega) g δ l) :
    Trace lib (fun x : Domain M u v => state (by omega : 2 ≤ u+h) (by omega) 1 x)
      (permutation hu) (g + prefixPrice M u) δ l.reverse := by
  subst u
  exact cast_alphabet (hd':=(by omega : 2 ≤ r+(d+h)))
    (hr':=(by omega : r+d ≤ r+(d+h))) (Nat.add_assoc r d h)
    (readout hu (by omega) ext)

theorem traced_assembly (lib : Library) (hu : 2 ≤ u) (hm : u ≤ M) (hb : 16 ≤ B) (hbu : B ≤ u)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 16*(factor A C+1) ≤ L)
    (hM : (M:ℝ) ≤ Real.exp (C*L)) (v : ℕ) :
    let Δ := Encoding.up u B
    let a := u + Δ
    let q := precision A L
    ∃ J b : ℕ, (∀ j < J, ¬ fits M q (size a j)) ∧ fits M q (size a J) ∧
      J ≤ b ∧ (b:ℝ)+1 ≤ factor A C * L ∧ size a J + M ≤ 2^b ∧
      ∃ hcut : u = (u-2*Δ) + 2*Δ,
      ∀ (G H : ℕ → ℝ) (U V : ℕ → List ℕ) (g : ℝ) (l : List ℕ),
      Receipts lib U V M v B a (A+1) L G H J (by unfold a; omega) →
      Extend lib M (u-2*Δ) (2*Δ) Δ v (by omega) (by omega)
        g (loss (A+1) L) l →
      Trace lib (fun x : Domain M u v => InitWires.src x.val) (permutation hu)
        (charge M b J u A C L G H g) (Real.exp (-A*L)) (history U V J ++ l.reverse) := by
  intro Δ a q
  have hL : 1 ≤ L := by unfold factor at hl; linarith
  have h' : A+1+C+2 ≤ L := by unfold factor at hl; linarith
  have hΔ : 8*Δ ≤ u := (Encoding.boundary (v:=v) hb hbu hm).1
  have hcut : u = (u-2*Δ) + 2*Δ := by omega
  obtain ⟨J,b,hj,hf,hb',hw,hm',hd,start⟩ :=
    HalfPhysical.launch (hu.trans hm) (by omega : 0 < u) hm (by omega : 0 < B)
      hL ha hc hM v
  refine ⟨J,b,hj,hf,hb',hw,hm',hcut,?_⟩
  intro G H U V g l calls ext
  have hloop := halving_loop (hu.trans hm) (by unfold a; omega : 2 ≤ a) (by omega)
    (le_refl a : u + Encoding.up u B ≤ a) hm' (by linarith : 0 ≤ A+1) hc h' hM G H U V calls
  have endStep := terminal_trace hu hcut ext
  have hj' : (J:ℝ) ≤ factor A C * L :=
    le_trans (by exact_mod_cast hb' : (J:ℝ) ≤ b) (by linarith)
  have whole := (((Trace.local_gates lib start).trans hloop).trans endStep).mono
    le_rfl (HalfParams.total ha hc hl hj')
  rw [List.nil_append] at whole
  exact whole

end FourierSchur.RowHalvingScale

end
end

-- Padded Physical Flow
section

/-! Algorithm 7.1 on the padded alphabet. The strongly differentiable
flow used by G.4 is the pulse group on the common graph domain. All
products in the smoothness condition are lifts of occupation polynomials.
The pulse index and its duration are shared by all the design seeds. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 275000
noncomputable section
namespace FourierSchur.PaddedPhysical
open FockUnitary HaarLoops HaarDynamics HaarPulse
open Filter
open scoped Topology
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] Pulse.realNormed

variable {g r : ℕ} {ι : Type} (k l n : ℕ) (p : ι → HaarPulse.Pulse g r)
abbrev Space (k l g r n : ℕ) := Multi (Fin n) (Pulse.W k l g r)

def gen (i : ι) : Module.End ℂ (Space k l g r n) :=
  replicateOp (Fin n) (Pulse.W k l g r) ((p i).physicalH k l)

def unitary (i : ι) (s : ℝ) : Space k l g r n ≃ₗᵢ[ℂ] Space k l g r n :=
  repeatU (Fin n) (((p i).groupH k l).U s)

theorem unitary_apply (i : ι) (s : ℝ) (x : Space k l g r n) (z : Fin n) :
    unitary k l n p i s x z = ((p i).groupH k l).U s (x z) := rfl

/-! On any common graph domain, polynomials can be transported before
or after amplifying the domain with the finite seed. -/
section Generic
variable {E A : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Ring A] [Algebra ℂ A]
  (φ : A →ₐ[ℂ] Module.End ℂ E) (X : ι → A)

def ampGen (i : ι) : Module.End ℂ (Multi (Fin n) E) := replicateOp (Fin n) E (φ (X i))

theorem amp_mon (w : List ι) :
    Duhamel.mon (E:=Multi (Fin n) E) (ampGen n φ X) w =
      replicateOp (Fin n) E (φ (w.map X).prod) := by
  induction w with
  | nil => simp only [Duhamel.mon,List.map_nil,List.prod_nil,map_one]
  | cons i w ih =>
    change ampGen n φ X i * Duhamel.mon (E:=Multi (Fin n) E) (ampGen n φ X) w = _
    rw [ih,List.map_cons,List.prod_cons,map_mul,map_mul]
    rfl

theorem deriv_of_complex_slope {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : ℝ → V} {v : V} {s : ℝ}
    (h : Tendsto (fun t : ℝ => ((t⁻¹:ℝ):ℂ) • (f (s+t) - f s)) (𝓝[≠] 0) (𝓝 v)) :
    HasDerivAt f v s := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [Complex.coe_smul] using h

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  (P : ∀ i, FockUnitary.Flow (E:=E) (φ (X i)))
  (hP : ∀ i Q x s, HasDerivAt (fun t => φ Q ((P i).U t x)) (φ Q (φ (X i) ((P i).U s x))) s)

include hP in
theorem amp_slope (Q : A) (i : ι) (x : Multi (Fin n) E) (s : ℝ) :
    Tendsto (fun t : ℝ => ((t⁻¹:ℝ):ℂ) •
      (diag (Fin n) (φ Q) (repeatU (Fin n) ((P i).U (s+t)) x) -
       diag (Fin n) (φ Q) (repeatU (Fin n) ((P i).U s) x))) (𝓝[≠] 0)
      (𝓝 (diag (Fin n) (φ Q) (ampGen n φ X i (repeatU (Fin n) ((P i).U s) x)))) := by
  have hd := multi_deriv (I:=Fin n) (E:=E)
    (fun z t => φ Q ((P i).U t (x z))) (fun z => φ Q (φ (X i) ((P i).U s (x z)))) s
    (fun z => hP i Q (x z) s)
  have he (a : ℝ) (v : Multi (Fin n) E) : (a:ℂ) • v = a • v :=
    IsScalarTower.algebraMap_smul ℂ a v
  simp only [he]
  exact hd.tendsto_slope_zero

def ampFlow : Duhamel.Flow (E:=Multi (Fin n) E) (ampGen n φ X) where
  P i s := (repeatU (Fin n) ((P i).U s)).toLinearEquiv.toLinearMap
  norm i s x := (repeatU (Fin n) ((P i).U s)).norm_map x
  zero i := by
    apply LinearMap.ext
    intro x
    apply PiLp.ext
    intro z
    exact (P i).zero (x z)
  inv i s := by
    apply LinearMap.ext
    intro x
    apply PiLp.ext
    intro z
    change (P i).U s ((P i).U (-s) (x z)) = x z
    rw [← FockUnitary.Flow.add,add_neg_cancel,FockUnitary.Flow.zero]
  smooth w i x s := by
    rw [amp_mon n φ X w]
    exact deriv_of_complex_slope (amp_slope n φ X P hP (w.map X).prod i x s)
  intertwine i t x := by
    apply PiLp.ext
    intro z
    exact (P i).commute t (x z)

end Generic

theorem mon_packet (w : List ι) :
    ∃ Q : (Pulse.family k l g r).poly,
      Duhamel.mon (E:=Space k l g r n) (gen k l n p) w =
      replicateOp (Fin n) (Pulse.W k l g r) ((Pulse.family k l g r).lift Q) :=
  ⟨_,amp_mon n (Pulse.family k l g r).lift (fun i => (p i).hOp k l) w⟩

theorem smooth_packet (Q : (Pulse.family k l g r).poly) (i : ι)
    (x : Space k l g r n) (s : ℝ) :
    Tendsto (fun t : ℝ => ((t⁻¹:ℝ):ℂ) •
      (diag (Fin n) ((Pulse.family k l g r).lift Q) (unitary k l n p i (s+t) x) -
       diag (Fin n) ((Pulse.family k l g r).lift Q) (unitary k l n p i s x)))
      (𝓝[≠] 0)
      (𝓝 (diag (Fin n) ((Pulse.family k l g r).lift Q)
        (gen k l n p i (unitary k l n p i s x)))) :=
  amp_slope (E:=Pulse.W k l g r) n (Pulse.family k l g r).lift (fun j => (p j).hOp k l)
    (fun j => (p j).groupH k l) (fun j => (p j).groupH_post k l) Q i x s

def flow : Duhamel.Flow (E:=Space k l g r n) (gen k l n p) :=
  ampFlow (E:=Pulse.W k l g r) n (Pulse.family k l g r).lift (fun i => (p i).hOp k l)
    (fun i => (p i).groupH k l) (fun i => (p i).groupH_post k l)

theorem flow_apply (i : ι) (s : ℝ) (x : Space k l g r n) (z : Fin n) :
    (flow k l n p).P i s x z = ((p i).groupH k l).U s (x z) := rfl

theorem gen_eq (i : ι) : gen k l n p i = (-Complex.I) •
    replicateOp (Fin n) (Pulse.W k l g r) (HaarExpand.hamiltonian k l (p i)) := by
  rw [gen,Pulse.physicalH_eq,map_smul]
  rfl

theorem bracket_scale {R : Type} [Ring R] [Algebra ℂ R] (a b : ℂ) (X Y : R) :
    FourierSchur.Pulse.bracket (a • X) (b • Y) = (a*b) • Collective.bracket X Y := by
  simp only [FourierSchur.Pulse.bracket,Collective.bracket,smul_mul_assoc,
    mul_smul_comm,smul_smul,smul_sub]
  rw [mul_comm b a]

theorem map_nest {R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (X : ι → R) (Y : ι → S)
    (h : ∀ i, Y i = (-Complex.I) • φ (X i)) (w : List ι) (j : ι) :
    Duhamel.nest Y w j = (-Complex.I)^(w.length+1) • φ (Duhamel.nest X w j) := by
  induction w with
  | nil => simpa only [Duhamel.nest,List.length_nil,Nat.zero_add,pow_one] using h j
  | cons i w ih =>
    rw [Duhamel.nest,ih,h i,bracket_scale,List.length_cons,pow_succ' (-Complex.I) (w.length+1)]
    simp only [Duhamel.nest,FourierSchur.Pulse.bracket,Collective.bracket,map_sub,map_mul]

theorem nest_hamiltonian (w : List ι) (j : ι) :
    Duhamel.nest (fun i => HaarExpand.hamiltonian k l (p i)) w j =
      HaarExpand.bracketList k l (w.map p) (p j) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [Duhamel.nest,ih]; rfl

theorem nest_eq (w : List ι) (j : ι) :
    Duhamel.nest (gen k l n p) w j = (-Complex.I)^(w.length+1) •
      replicateOp (Fin n) (Pulse.W k l g r)
        (HaarExpand.bracketList k l (w.map p) (p j)) := by
  rw [← nest_hamiltonian k l p w j]
  exact map_nest (replicateOp (Fin n) (Pulse.W k l g r))
    (fun i => HaarExpand.hamiltonian k l (p i)) (gen k l n p) (gen_eq k l n p) w j

theorem nest_norm (w : List ι) (j : ι) (x : Space k l g r n) :
    ‖Duhamel.nest (gen k l n p) w j x‖ =
      ‖diag (Fin n) (HaarExpand.bracketList k l (w.map p) (p j)) x‖ := by
  rw [nest_eq,LinearMap.smul_apply,norm_smul_inner (H:=Space k l g r n),
    norm_pow,norm_neg,Complex.norm_I,one_pow,one_mul]
  rfl

end FourierSchur.PaddedPhysical

end
end

-- Interaction Layer Next Band Align
section

/-! The exact row witnesses remain attached through time discretization,
padding, and alignment across lengths. No stage is reclassified from
the weaker ancestry-only predicate. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.BandTree
open InteractionLayerLedger.Comb (tree rotations turnAt rotateArm)
open QueryNarrow
open QueryCapacity QuerySegmentsFlow PrefixCoordinates QueryFlow
open Finset MixedConnection WordCasimir TwistSites TransportLevel
open QuerySegmentsRotation (source)
open QuerySegmentsLayer QuerySegmentsRows

variable {k d w L p r : ℕ} {D C A h : ℝ}

def Chosen (D : ℝ) (s : Stage k d) : Prop :=
  (∃ z ∈ rotations k, ∃ hl : z.n ≤ 2^Nat.clog 2 k,
    z.Valid (zone k z.b) ∧ s = turnAt D d z hl ∧
    ∀ j, QueryRotation.Routed (source k) (Nat.clog 2 k)
      (zone k z.b) Prod.fst (D:ℂ)⁻¹ ((turnAt D d z hl).H j)) ∨
  ∃ xs, s = cut D xs ∧ QueryCutLevelRows.Cuts xs ∧
    ∃ i < (Nat.clog 2 k+2)*Nat.clog 2 d, Complete (tree k) (Nat.clog 2 d) i xs

theorem rotate (hk : 0 < k) (hd : 0 < d) (hD : 0 < D)
    (rs : List (QueryCapacity.Row (Sites k)))
    (hZ : ∀ z ∈ rs, z ∈ rotations k)
    (hr : ∀ z ∈ rs, z.n ≤ 2^Nat.clog 2 k ∧ z.Valid (zone k z.b)) :
    ∃ ss : List (Stage k d), ss.length = rs.length ∧
      (∀ s ∈ ss, Chosen D s ∧ IsTurn s) ∧
      ∀ {h : ℝ} {w L p r : ℕ} {A C : ℝ} {ls : List (List (O k d))},
        Data (2*k) d w L p r C D A h → Capacity k L p →
        List.Forall₂ (QueryCapacity.Row.matches Prod.fst univ h) rs ls →
        ∃ Ws, List.Forall₂ (fun s W => Works w L p r A C s W ∧ Keeps w W) ss Ws ∧
          Ws.reverse.prod = ls.flatten.reverse.prod := by
  induction rs with
  | nil =>
    refine ⟨[],rfl,by simp,?_⟩
    intro h w L p r A C ls _ _ hl
    cases hl
    exact ⟨[],.nil,rfl⟩
  | cons z rs ih =>
    obtain ⟨hn,h₁,h₂,h₃⟩ := hr z (by simp)
    obtain ⟨H,hEq,_,hR,hH⟩ := rotateArm hk hd hD z.b hn h₁ h₂ h₃
    obtain ⟨ss,he,ha,hb⟩ := ih (fun y hy => hZ y (List.mem_cons_of_mem _ hy))
      (fun y hy => hr y (List.mem_cons_of_mem _ hy))
    refine ⟨turn (k := k) (d := d) z.b H :: ss,by simp [he],?_,?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with he|he
      · subst H
        exact ⟨.inl ⟨z,hZ _ (by simp),hn,⟨h₁,h₂,h₃⟩,he,hR⟩,⟨_,_,he⟩⟩
      · exact ha s he
    intro h w L p r A C ls hx hc hl
    cases hl with
    | @cons _ fs _ ls hf hl =>
      obtain ⟨Ws,hw,he⟩ := hb hx hc hl
      refine ⟨fs.reverse.prod :: Ws,.cons ⟨⟨hf.2.2.2.2.1,hH hx hc.1 hf.2.2⟩,
        rotation_keeps hD hn h₁ h₂ h₃ hf.2.2⟩ hw,?_⟩
      simp [he]

end FourierSchur.InteractionLayerNext.BandTree

namespace FourierSchur.InteractionLayerNext.BandTree
open QuerySegmentsLayer QuerySegmentsRows QuerySegmentsRotation PrefixCoordinates
open QueryFlow ElementaryFixed QueryPulse QuerySegments Duhamel
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global

variable {X E I : Type} {m n k d w L p r : ℕ} {D A C ε : ℝ}

def Tick (D : ℝ) (w m : ℕ) (x y : X → Full k d) : Prop :=
  x = y ∨ ∃ (s : Stage k d) (_ : Chosen D s)
      (hi : ∀ i, Preserves (s.T w) (s.H i)) (ha : ∀ i, TransportAdjoint.Adj (s.H i) (s.H i))
      (i : Fin s.q) (t : W m) (_ : |val t| ≤ 1) (u : X → Sector (s.T w)),
    x = (fun a => embed (source k) (s.T w) (u a)) ∧
    y = (fun a => embed (source k) (s.T w) ((pulses s.H hi ha).P i (val t) (u a)))

theorem tick_norm {x y : X → Full k d} (h : Tick D w m x y) (a : X) : ‖y a‖ = ‖x a‖ := by
  rcases h with rfl|⟨s,_,hi,ha,i,t,_,u,rfl,rfl⟩
  · rfl
  · rw [LinearIsometry.norm_map,LinearIsometry.norm_map]
    exact (pulses s.H hi ha).norm i _ _

def Row (D : ℝ) (w m n : ℕ) (ε : ℝ) (x y : X → Full k d) : Prop :=
  ∃ z, InteractionLayerLedger.Path (Tick D w m) n x z ∧
    (∀ a, ‖z a - y a‖ ≤ ε * ‖x a‖) ∧ ∀ a, ‖y a‖ = ‖x a‖

theorem row_idle (D : ℝ) (w m n : ℕ) (hε : 0 ≤ ε) (x : X → Full k d) :
    Row D w m n ε x x := by
  refine ⟨x,InteractionLayerLedger.Path.stationary (R:=Tick (k:=k) (d:=d) (X:=X) D w m) (fun _ => Or.inl rfl) n x,?_,fun _ => rfl⟩
  intro a
  rw [sub_self,norm_zero]
  positivity

theorem tick_script (s : Stage k d) (hs : Chosen D s)
    (hi : ∀ i, Preserves (s.T w) (s.H i)) (ha : ∀ i, TransportAdjoint.Adj (s.H i) (s.H i))
    (z : RegisterWord s.q m) (hz : ∀ a ∈ decode z, |a.2| ≤ 1) (u : X → Sector (s.T w)) :
    InteractionLayerLedger.Path (Tick D w m) z.length (fun a => embed (source k) (s.T w) (u a))
      (fun a => embed (source k) (s.T w) (evolve (pulses s.H hi ha) (decode z) 1 (u a))) := by
  induction z generalizing u with
  | nil => rfl
  | cons b z ih =>
    obtain ⟨i,t⟩ := b
    simp only [decode,List.map_cons] at hz
    have ht : |val t| ≤ 1 := hz _ List.mem_cons_self
    have h := ih (fun _ h => hz _ (List.mem_cons_of_mem _ h))
      (fun a => (pulses s.H hi ha).P i (val t) (u a))
    simp only [decode,List.map_cons,evolve,mul_one,Module.End.mul_apply,List.length_cons]
    exact ⟨_,.inr ⟨s,hs,hi,ha,i,t,ht,u,rfl,rfl⟩,h⟩

theorem actual_row (s : Stage k d) (hs : Chosen D s) {T : O k d}
    (hw : Works w L p r (A+1) C s T) (v : X → Full k d)
    (hv : ∀ a, ∃ u, embed (source k) (s.T w) u = v a) :
    Row D w (QuerySegmentsLayer.bits L p r A C) (L^exponent p r A C)
      (2*Real.exp (-(A+1)*L)) v (fun a => T (v a)) := by
  obtain ⟨hu,hi,ha,z,_,hl,_,ht,_,he⟩ := hw
  let j := QuerySegmentsLayer.bits L p r A C
  have hq : decode (encode false j z) = quantize j z := decode_encode false j z ht
  have hh : (encode false j z).length ≤ L^exponent p r A C := by
    simpa only [encode,Bool.false_eq_true,if_false,List.length_map,exponent] using hl
  choose u e using hv
  have ev : v = fun a => embed (source k) (s.T w) (u a) := (funext e).symm
  rw [ev]
  have h := tick_script s hs hi ha (encode false j z) (by rw [hq];exact ht) u
  rw [hq] at h
  refine ⟨_,InteractionLayerLedger.Path.pad (R:=Tick (k:=k) (d:=d) (X:=X) D w j) (fun _ => Or.inl rfl) h hh,?_,?_⟩
  · intro a
    rw [LinearIsometry.norm_map]
    exact (he (u a)).1
  · exact fun _ => ContinuousLinearMap.norm_map_of_mem_unitary hu _

end FourierSchur.InteractionLayerNext.BandTree

namespace FourierSchur.InteractionLayerNext.BandTree
open QueryNarrow
open Finset PrefixCoordinates QuerySegmentsFlow QuerySegmentsRows QuerySegmentsLayer
open QuerySegmentsAncestry QueryCutLevelRows
open QueryCutTemplate (Matches)
open QuerySegmentsRotation (source)
open QueryCapacity (Wire)
open TwoGroupsCoherent (family)

variable {J X : Type} [Fintype J] [Nonempty J] {n k d w L p r : ℕ} {A C D h : ℝ}

omit [Fintype J] [Nonempty J] in
theorem chosen_rows {I : Type} {m : ℕ} (stage : I → Stage k d) (extra : I → O k d → Prop)
    {xs : List I} {ys : List (Layer J k d w m)}
    (hy : List.Forall₂ (BuiltOn stage extra) xs ys)
    (ha : ∀ i ∈ xs, Chosen D (stage i)) :
    ∀ y ∈ ys, Chosen D y.s := by
  induction hy with
  | nil => simp
  | cons h _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · rw [h.1];exact ha _ (by simp)
    · exact ih (fun i hi => ha i (List.mem_cons_of_mem _ hi)) y hy

omit [Fintype J] in
theorem narrow_prepare [Nonempty (Fin d)] (hk : 0 < k) (hd : 0 < d) (hD : 0 < D)
    (h : J → ℝ) (hh : ∀ j, Data (2*k) d w L p r C D (A+1) (h j))
    (hc : Capacity k L p) :
    ∃ ys : List (Layer J k d w (bits L p r A C)),
      ys.length ≤ rounds k d ∧ (∀ y ∈ ys, Chosen D y.s) ∧
      (∀ y ∈ ys, ∀ j, Works w L p r (A+1) C y.s (y.T j)) ∧
      (∀ j, total ys j = op k d (family k d (h j))) ∧
      ∀ v : X → J → Full k d, (∀ x j, Supported w (v x j)) → Width ys v := by
  obtain ⟨rs,rows,heqr,hn,hr,hz,hlev,hl,htime,hf⟩ := factor_complete k d
  obtain ⟨ss,he,ha,hb⟩ := rotate hk hd hD rs (fun _ h => heqr ▸ h) hr
  have hcut : ∀ xs ∈ rows, Cuts xs := by
    obtain ⟨_,_,_,hm,hc,_⟩ := hf 0
    exact QueryCutLevelRows.cut_rows hm hc
      (QueryCapacity.plan_width (TwoGroupsCoherent.tree d).2.1 _) hlev
  choose ls zs hrot hm hy hg using (fun j => hf (h j))
  obtain ⟨ts,ht,hvt,het⟩ := InteractionLayerLedger.controlled_rows (w:=w) (p:=p) (r:=r) (A:=A) (C:=C) id (fun _ => Keeps w) ss
    (fun j => (ls j).flatten.reverse.prod) (fun j => hb (hh j) hc (hrot j))
  obtain ⟨cs,hcs,hvc,hec⟩ := InteractionLayerLedger.controlled_rows (w:=w) (p:=p) (r:=r) (A:=A) (C:=C) (cut D) (Protects (source k) Prod.fst w)
    rows (fun j => ((zs j).map fun z => (z.map Prod.snd).prod).reverse.prod)
    (fun j => ⟨_,cut_schedule (hm j) (hy j) (hh j) hc,rfl⟩)
  refine ⟨ts++cs,?_,?_,?_,?_,fun _ hv => QueryNarrow.chain ht (fun s h => (ha s h).2) hcs hcut hl hv⟩
  · rw [List.length_append,← ht.length_eq,← hcs.length_eq,he,hz,rounds]
    exact Nat.add_le_add_right hn _
  · intro y hy
    rcases List.mem_append.mp hy with h|h
    · exact chosen_rows _ _ ht (fun s h => (ha s h).1) _ h
    · exact chosen_rows _ _ hcs (fun xs h => .inr ⟨_,rfl,hcut xs h,htime xs h⟩) _ h
  · intro y hy
    exact (List.mem_append.mp hy).elim (hvt y) (hvc y)
  · intro j
    rw [total,List.map_append,List.reverse_append,List.prod_append]
    exact (congrArg₂ (· * ·) (hec j) (het j)).trans (hg j)

theorem actual_rows {ys : List (Layer Unit k d w (bits L p r A C))}
    (ha : ∀ y ∈ ys, Chosen D y.s) (hy : ∀ y ∈ ys, ∀ j, Works w L p r (A+1) C y.s (y.T j))
    (v : X → Unit → Full k d) (hw : Width ys v) :
    InteractionLayerLedger.Path (Row D w (bits L p r A C) (L^exponent p r A C) (2*Real.exp (-(A+1)*L)))
      ys.length (fun x => v x ()) (fun x => total ys () (v x ())) := by
  induction ys generalizing v with
  | nil => simp [InteractionLayerLedger.Path,total]
  | cons y ys ih =>
    rw [Width] at hw
    have h₁ := actual_row y.s (ha y List.mem_cons_self) (hy y List.mem_cons_self ())
      (fun x => v x ()) (fun x => hw.1 x ())
    have h₂ := ih (fun z hz => ha z (List.mem_cons_of_mem _ hz))
      (fun z hz => hy z (List.mem_cons_of_mem _ hz)) (step y v) hw.2
    have he : total (y :: ys) () = total ys () * y.T () := by simp [total]
    simp only [he,mul_apply_eq_comp,List.length_cons]
    exact ⟨_,h₁,h₂⟩

open QueryPulseThreshold (pulseDegree threshold)

def Grid (D w L r : ℕ) (A : ℝ) (x y : X → Full k d) :=
  InteractionLayerLedger.Path (Row D w (bits L 2 r (A+6) (1+1)) (L^pulseDegree (A+6) 1 r)
    (2*Real.exp (-(A+6+1)*L))) (L^6) x y

theorem grid [Nonempty (Fin d)] {N : ℕ}
    (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hk : 0 < k) (hd : 0 < d) (hdN : d ≤ N) (hkN : k ≤ N^2) (hw : w ≤ N)
    (hk' : (k:ℝ) ≤ Real.exp L) (hN : (N:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ N * |h| ≤ (L:ℝ)^r)
    (v : X → Full k d) (hv : ∀ x, Supported w (v x)) :
    Grid N w L r A v (fun x => op k d (family k d h) (v x)) := by
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hd.trans_le hdN
  have hc := QueryPulseThreshold.data (k:=k) (d:=d) (w:=w)
    (by linarith : 1 ≤ A+6) le_rfl hL h₁ (by exact_mod_cast hkN)
    (Nat.cast_le.mpr hdN) (Nat.cast_le.mpr hw)
    (by simpa using hN) (by simpa using hk') hh.1 hh.2.1 hh.2.2
  obtain ⟨ys,hn,ha,hy,he,hr⟩ := narrow_prepare (X:=X) hk hd
    (by exact_mod_cast hd.trans_le hdN : 0 < (N:ℝ)) (fun _ : Unit => h)
    (fun _ => hc.1) hc.2
  have t := actual_rows ha hy (fun x _ => v x) (hr _ (fun x _ => hv x))
  rw [he] at t
  have hn' : ys.length ≤ L^6 := hn.trans (QuerySegmentsBudget.rounds_bound hL (by simpa using hk')
    (by rw [one_mul]; exact (Nat.cast_le.mpr hdN).trans hN))
  exact InteractionLayerLedger.Path.pad (row_idle _ _ _ _ (by positivity)) t hn'

end FourierSchur.InteractionLayerNext.BandTree

namespace FourierSchur.InteractionLayerNext.BandTree
open InteractionLayerLedger (digits cycles err evolveAll)
open InteractionLayerShare (Positive FullFamily)
open QuerySegmentsLayer (Full)
open QueryPulseThreshold (pulseDegree threshold)
open PrefixCoordinates (op)
open TwoGroupsCoherent (family)

variable {X : Type} {M D d w L r : ℕ} {A h : ℝ}

def Aligned (D w L r : ℕ) (A : ℝ) (x y : FullFamily M d X) :=
  InteractionLayerLedger.Path (fun u v : FullFamily M d X =>
    ∀ k, Row D w (digits L r A) (cycles L r A) (err L A) (u k) (v k)) (L^6) x y

theorem align [Nonempty (Fin d)] (hA : 0 ≤ A) (hL : threshold (A+6) 1 r ≤ L)
    (hd : 0 < d) (hdD : d ≤ D) (hMD : M ≤ D^2) (hw : w ≤ D)
    (hM : (M:ℝ) ≤ Real.exp L) (hD : (D:ℝ) ≤ Real.exp L)
    (hh : -1 ≤ h ∧ h ≤ 0 ∧ D * |h| ≤ (L:ℝ)^r)
    (v : FullFamily M d X) (hv : ∀ k i, QueryNarrow.Supported w (v k i)) :
    Aligned D w L r A v (evolveAll h v) := by
  apply InteractionLayerLedger.Path.together (V:=fun k : Positive M => X → Full k.val.val d)
    (R:=fun k => Row D w (digits L r A) (cycles L r A) (err L A))
  intro k
  have hk : k.val.val ≤ M := Nat.le_of_lt_succ k.val.isLt
  exact grid hA hL k.property hd hdD (hk.trans hMD) hw ((Nat.cast_le.mpr hk).trans hM)
    hD hh (v k) (hv k)

end FourierSchur.InteractionLayerNext.BandTree

end
end

-- Interaction Layer Panel View
section

/-! Observations of two cells at different lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerPanel
open Finset TwistTree
open InteractionLayerShare (Clock grow addSites ordering)
open PrefixCoordinates (Sites)
open InteractionLayerRoute (Instruction)
open InteractionLayerNext.BandTree (Sibling)
open QuerySegmentsAncestry (support)
variable {M e i : ℕ} {b : Bool} {k l : Clock M} {a : Sites M}
  {s t : Site (Sites k.val)} {u w : Site (Sites l.val)}

def View (k : Clock M) (a : Sites M) (s : Site (Sites k.val))
    (n : ℕ) (v : Instruction (2*M)) :=
  ∃ A B, Sibling s n A B ∧ A.Nonempty ∧ B.Nonempty ∧
    a ∈ addSites k (A ∪ B) ∧ v = value k a A B

def Match (k l : Clock M) (a : Sites M) (s : Site (Sites k.val)) (u : Site (Sites l.val)) :=
  ∀ n v, View k a s n v ↔ View l a u n v

theorem View.supported {n : ℕ} {v : Instruction (2*M)} (h : View k a s n v) :
    a ∈ addSites k s.support := by
  obtain ⟨A,B,hp,_,_,hx,_⟩ := h
  obtain ⟨x,hu,rfl⟩ := mem_map.mp hx
  exact mem_map.mpr ⟨x,(union_subset (support hp.ancestry.1) (support hp.ancestry.2)) hu,rfl⟩

theorem absent (hs : a ∉ addSites k s.support) (hu : a ∉ addSites l u.support) :
    Match k l a s u :=
  fun _ _ => ⟨fun h => (hs h.supported).elim,fun h => (hu h.supported).elim⟩

theorem view_zero (k : Clock M) (a : Sites M) (s t : Site (Sites k.val))
    (v : Instruction (2*M)) :
    View k a (.node s t) 0 v ↔ s.support.Nonempty ∧ t.support.Nonempty ∧
      (a ∈ addSites k s.support ∨ a ∈ addSites k t.support) ∧
        v = value k a s.support t.support := by
  simp [View,InteractionLayerNext.BandTree.Sibling,and_assoc,addSites,map_union]

theorem view_next (k : Clock M) (a : Sites M) (s t : Site (Sites k.val))
    (n : ℕ) (v : Instruction (2*M)) :
    View k a (.node s t) (n+1) v ↔ View k a s n v ∨ View k a t n v := by
  simp only [View,InteractionLayerNext.BandTree.Sibling,or_and_right,exists_or]

theorem Match.node (hs : Match k l a s u) (ht : Match k l a t w)
    (es : s.support.Nonempty ↔ u.support.Nonempty)
    (et : t.support.Nonempty ↔ w.support.Nonempty)
    (ms : a ∈ addSites k s.support ↔ a ∈ addSites l u.support)
    (mt : a ∈ addSites k t.support ↔ a ∈ addSites l w.support)
    (hev : s.support.Nonempty → t.support.Nonempty →
      value k a s.support t.support = value l a u.support w.support) :
    Match k l a (.node s t) (.node u w) := by
  intro n v
  cases n with
  | zero =>
    rw [view_zero,view_zero]
    by_cases h : s.support.Nonempty
    · by_cases h' : t.support.Nonempty
      · rw [hev h h',es,et,ms,mt]
      · simp [← et,h']
    · simp [← es,h]
  | succ n => rw [view_next,view_next,hs n v,ht n v]

theorem cell_ne (hs : Cell b e i s) (hk : i*2^e < k.val) :
    s.support.Nonempty :=
  ⟨(b,⟨i*2^e,hk⟩),(hs _).mpr ⟨rfl,Nat.mul_div_cancel i (by positivity)⟩⟩

theorem Match.glue (hs : Match k l a s u) (ht : Match k l a t w)
    (cs : Cell b e (2*i) s) (ct : Cell b e (2*i+1) t)
    (cu : Cell b e (2*i) u) (cw : Cell b e (2*i+1) w)
    (hk : (2*i+1)*2^e < k.val) (hl : (2*i+1)*2^e < l.val)
    (ha : a.2.val < k.val ↔ a.2.val < l.val) :
    Match k l a (joinSide b s t) (joinSide b u w) := by
  have hl₀ := Nat.mul_le_mul_right (2^e) (Nat.le_succ (2*i))
  have hs₀ := hl₀.trans_lt hk
  have hu₀ := hl₀.trans_lt hl
  have es := iff_of_true (cell_ne cs hs₀) (cell_ne cu hu₀)
  have et := iff_of_true (cell_ne ct hk) (cell_ne cw hl)
  have ms : a ∈ addSites k s.support ↔ a ∈ addSites l u.support := by
    rw [widen_cell cs,widen_cell cu,ha]
  have mt : a ∈ addSites k t.support ↔ a ∈ addSites l w.support := by
    rw [widen_cell ct,widen_cell cw,ha]
  have hid := Fin.ext ((pair_min cs ct hk).trans (pair_min cu cw hl).symm)
  have ss : shade s.support = b := has_tone cs hs₀
  have st : shade t.support = b := has_tone ct hk
  have su : shade u.support = b := has_tone cu hu₀
  have sw : shade w.support = b := has_tone cw hl
  unfold joinSide
  split
  · apply ht.node hs et es mt ms
    intro _ _
    simp only [value,union_comm t.support,union_comm w.support,hid,ss,st,su,sw,ms]
  · apply hs.node ht es et ms mt
    intro _ _
    simp only [value,hid,ss,st,su,sw,mt]

end FourierSchur.InteractionLayerPanel

end
end

-- Interaction Layer Dock Registers
section

/-! Canonical control word, its padded scan keys, and the two retractions
through the actual tag bits of the full-capacity record. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.InteractionLayerDock
open Model RoutingCircuit BitCircuit PrefixCoordinates
open NandCompiler (join ket)
open InteractionLayerEvolve (Copies)
open InteractionLayerEvolve.Copies (Reg)
open InteractionLayerRoute (rows fullBits fullFrame table span)
open InteractionLayerShare (Clock ordering)
open InteractionLayerAddress (readKeys read_cost size keyFee)
open ElementaryFixed (quant W)
open QueryScan (Input)
variable {M d n p : ℕ} {X : Type}
  (t : ℕ) (b : Bool) (i : Fin (n+1)) (en : Clock M → Bool)
  (f : Clock M → ℝ) (k : X → Clock M) (u : X → Sites M → Fin d)

abbrev Panel (M p : ℕ) := Clock M × W p × Bool

def dial (en : Clock M → Bool) (f : Clock M → ℝ) (p : ℕ) (a : Clock M) :=
  (quant p (f a), en a)

def input (p : ℕ) (x : X) :=
  ((k x,dial en f p (k x)),u x ∘ ordering M)

def keys (x : X) := readKeys (ordering M) t b i (en (k x)) (k x)

def stamp (p : ℕ) (x : X) :=
  join (code (k x,dial en f p (k x))) (code (keys t b i en k x))

def data (p : ℕ) (hd : 1 ≤ d) (x : X) :=
  fullBits p (fun _ => f (k x)) (keys t b i en k x) (ordering M) ⟨0,hd⟩ (fun _ => false) (u x)

def output (p : ℕ) (hd : 1 ≤ d) (x : X) :=
  Reg.mk (rows p (data t b i en f k u p hd x) (stamp t b i en f k p x) (table M {d}))

def R (M n : ℕ) := keyFee M (2*M) (size M n)

theorem keys_from (p : ℕ) : From (input en f k u p) (keys t b i en k) (R M n) := by
  have h := From.self (input en f k u p)
  exact read_cost (ordering M) h.fst.fst h.fst.snd.snd t b i

theorem tag_from (p : ℕ) :
    From (input en f k u p) (fun x => Reg.mk (stamp t b i en f k p x)) (0 + R M n) := by
  have h := From.self (input en f k u p)
  refine SparseLookup.from_eq (encode (h.fst.pair (keys_from t b i en f k u p))) ?_
  intro x
  exact congrArg Reg.mk (GridFlagAux.code_pair _ _)

theorem untag (p : ℕ) (hd : 1 ≤ d) :
    From (output t b i en f k u p hd) (keys t b i en k) (2 + 0) := by
  have h := Copies.rows_tag (data t b i en f k u p hd) (stamp t b i en f k p) (table M {d})
  exact h.assemble.trans
    (strip_keys (fun x => code (k x,dial en f p (k x))) (keys t b i en k))

theorem restore (p : ℕ) (hd : 1 ≤ d) {c : ℕ}
    (h : From (output t b i en f k u p hd) (fun x => u x ∘ ordering M) c) :
    From (output t b i en f k u p hd) (fun x => Reg.mk (code (input en f k u p x))) (2+c+0) := by
  let a := fun x => code (k x,dial en f p (k x))
  let z := fun x => code (keys t b i en k x)
  have htag := Copies.rows_tag (data t b i en f k u p hd) (stamp t b i en f k p) (table M {d})
  have hp := (htag.trans (Copies.fst a z)).assemble
  have fwd := hp.pair (encode h)
  have cat : HasCost (fun r : Reg (width (Panel M p)) × Reg (width (Tableaux.Word (2*M) d)) =>
      Reg.mk (join r.1.bits r.2.bits)) 0 := by
    refine HasCost.rewire (fun j => j) (fun r => ?_)
    exact GridFlagAux.code_pair r.1 r.2
  refine SparseLookup.from_eq (fwd.map cat) ?_
  intro x
  exact congrArg Reg.mk (GridFlagAux.code_pair _ _).symm

end FourierSchur.InteractionLayerDock

end
end

-- Interaction Layer Link Tag
section

/-! Load one pair of signed clocks per length. The input word and
length label suffice to erase all workspace after the query sweep. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLink
open Model RoutingCircuit RoutingRecord BitCircuit
open InteractionLayerShare (Clock Positive)
open InteractionLayerRoute (digit_cost digit_eq digitFee code_bijective)
open InteractionLayerEvolve (clocks Copies)
open InteractionLayerEvolve.Copies (Reg)
open ElementaryFixed (W quant)
variable {X B : Type} [Encoding B] {M p : ℕ}

theorem fst_clock (k : X → Clock M) (b : X → B) :
    From (fun x => Reg.mk (code (k x,b x))) k (digitFee (M+1)) := by
  let A := Word (Nat.clog 2 (M+1))
  let h := SortedJoin.width_word (Nat.clog 2 (M+1))
  let a : Fin (width A) → Fin (width (Clock M × B)) :=
    fun i => Fin.castAdd (width B) (Fin.cast h i)
  have ha : Function.Surjective (code (A:=A)) :=
    code_bijective A (by unfold A; rw [SortedJoin.width_word]; exact Fintype.card_fin _)
  choose f hf using fun x : Reg (width (Clock M × B)) => ha (x.bits ∘ a)
  have hc : From (fun x => Reg.mk (code (k x,b x))) (fun x => LabelRankBits.widen (k x)) 0 := by
    refine ⟨f,HasCost.rewire a (fun z => (hf z).symm),?_⟩
    intro x
    apply Encoding.inj
    refine (hf _).trans ?_
    change (code (k x,b x) ∘ a) = code (LabelRankBits.widen (k x))
    funext i
    refine (Fin.append_left (code (k x)) (code (b x)) (Fin.cast h i)).trans ?_
    rw [LabelRankBits.code_fin,SortedJoin.code_word]
    rfl
  obtain ⟨f,hf,he⟩ := hc
  refine ⟨_,((digit_cost (Nat.zero_lt_succ M) _).comp hf).mono (by simp),?_⟩
  intro x
  exact digit_eq _ _ _ (congrArg Fin.val (he x))

abbrev Dial (p : ℕ) := Bool → W p

def dial (p : ℕ) (t : Positive M → ℝ) (k : Clock M) : Dial p :=
  if h : 0 < k.val then fun c => quant p (clocks (t ⟨k,h⟩) c) else fun _ => 0

def stamp (p : ℕ) (t : Positive M → ℝ) (k : Positive M) :=
  code (k.val,dial p t k.val)

theorem stamp_clock (p : ℕ) (t : Positive M → ℝ) (k : X → Positive M) :
    From (fun a => Reg.mk (stamp p t (k a))) (fun a => (k a).val) (digitFee (M+1)) :=
  fst_clock (fun a => (k a).val) (fun a => dial p t (k a).val)

theorem stamp_read (p : ℕ) (t : Positive M → ℝ) (k : X → Positive M) (c : Bool) :
    Copies (fun a => stamp p t (k a)) (fun a => code (quant p (clocks (t (k a)) c))) := by
  have h := (Copies.back (fun a => (k a).val) (fun a => dial p t (k a).val)).trans
    (Copies.get (fun a => dial p t (k a).val) c)
  have he (a) : dial p t (k a).val c = quant p (clocks (t (k a)) c) := by
    rw [dial,dif_pos (k a).property]
  simp only [he] at h
  exact h

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Branch
section

/-! Extract a common conjugated middle evolution from the signed
sector pulse. The phase needed on the output is exactly the same as
the phase on the input, including inactive lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLink
open QueryKey (Layer)
open QueryCutLevelRows (Cuts)
open QuerySegmentsRotation (source)
open QuerySegmentsRows (cut)
open QuerySegmentsTemplate (sector)
open QuerySegmentsLayer (Full)
open PrefixCoordinates (Sites)
open InteractionLayerWire (field hamiltonian)
open InteractionLayerLedger.Comb (Run)
open ModeDecomposition (rotation)
open QueryPrecision (evolution)
open ElementaryFixed (val)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
variable {X : Type} {k d D w m : ℕ} {j : Fin 3} {rs : Layer (Sites k) d}
  {x y : X → Full k d}

def applyPhase (rs : Layer (Sites k) d) (j : Fin 3) (x : Full k d) :=
  rotation (field rs) (-QuerySegments.sample j) x

structure Branch (D w : ℕ) (j : Fin 3) (rs : Layer (Sites k) d) (t : ℝ)
    (x y : X → Full k d) : Prop where
  valid : Cuts rs
  clock : |t| ≤ 1
  initial : ∀ a, ∃ u : QueryFlow.Sector (sector (source k) rs w),
    QueryFlow.embed (source k) _ u = applyPhase rs j (x a)
  result : ∀ a, evolution (hamiltonian rs) D t (applyPhase rs j (x a)) = applyPhase rs j (y a)

theorem quiet (D w : ℕ) (j : Fin 3) (x : X → Full k d) :
    Branch D w j [] 0 x x := by
  refine ⟨idle _ _,by simp,fun a => idle_sector w _,?_⟩
  intro a
  simp [evolution,ModeDecomposition.rotation,NormedSpace.exp_zero]

theorem active (D : ℕ) (hr : Cuts rs) (h : Run w m (cut D rs) j x y) :
    ∃ t, Branch D w j rs t x y := by
  obtain ⟨hi,ha,t,ht,u,rfl,rfl⟩ := h
  refine ⟨-val t,hr,by simpa using ht,?_,?_⟩
  · intro a
    obtain ⟨v,hv⟩ := InteractionLayerEvolve.phase_stable (e:=source k) (w:=w) hr
      (-QuerySegments.sample j) (u a)
    exact ⟨v,hv.symm⟩
  intro a
  let L : QuerySegmentsLayer.Layer Unit k d w m :=
    ⟨cut D rs,fun _ => 1,fun _ => one_mem _,hi,ha,fun _ => []⟩
  have hb := InteractionLayerWire.ambient L j (val t) (u a)
  simp only [InteractionLayerWire.operator,L,cut] at hb
  rw [InteractionLayerWire.cut_pulse hr] at hb
  dsimp only [applyPhase,cut]
  rw [hb]
  conv_rhs =>
    rw [← mul_apply_eq_comp,← mul_assoc,← mul_assoc,TwistSites.rot_cancel,one_mul,
      mul_apply_eq_comp]

end FourierSchur.InteractionLayerLink

end
end

-- Interaction Layer Link Original
section

/-! A script-independent encoding for any family of controlled layers,
with a single overall price. Only the current pair of rounded clocks is
materialized, even during a long digital script. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerLink
open Model
open QuerySegmentsLayer (Wired Layer)
open QuerySegmentsRotation (source)
open QuerySegmentsRows (Allowed)
open QueryCapacityPack (embed)
open QueryPulseThreshold (threshold base callBits)
open QuerySegmentsSession (Layers Priced)
variable {J X : Type} [Fintype J] {M d w D n p k b L t r a : ℕ}
  {A : ℝ} {τ : J → Bits n}

def standard (p M d a n b : ℕ) :=
  currentFee M d a n p + bill p M d (tagBits n p 1) b

theorem wired (p b : ℕ) (hτ : Function.Injective τ)
    (hd : 0 < d) (hD : 0 < D) (hw : w ≤ D)
    (y : Layer J M d w k) (hy : Allowed D y.s) :
    Wired (embed d (source M) hτ) X p M D b (standard p M d (Fintype.card J) n b) y := by
  unfold standard
  refine use_current hτ y ?_
  intro z hz
  exact wired_allowed b (injective hτ p 1 z) hd hD hw {y with z := z} hy (reads τ p z hz)

theorem total_price (hL : threshold A 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : p ≤ L^t) (hn : n ≤ L^t) (ha : a ≤ M*L^t) :
    standard p M d a n 0 ≤ M * L^(4*t+52) := by
  have hl := (base hL).1
  have hp' := hp.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right t 2))
  have h₁ : currentFee M d a n p ≤ M * L^(4*t+51) :=
    (current_price hL ht hM hd hp hn ha).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have h₂ : bill p M d (tagBits n p 1) 0 ≤ M * L^(4*t+51) := by
    rw [show 4*t+51 = 4*(t+2)+43 by omega]
    exact bill_power hL (by omega) hM hm hd hp' (tagged_width hl ht hp hn hM)
  unfold standard
  refine (Nat.add_le_add h₁ h₂).trans ?_
  rw [← mul_two,show 4*t+52 = 4*t+51+1 by omega,pow_succ L (4*t+51),← mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem priced (hτ : Function.Injective τ) (hd₀ : 0 < d) (hD : 0 < D) (hw : w ≤ D)
    (hL : threshold (A+6) 1 r ≤ L) (ht : 2 ≤ t)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp L) (hd : (d:ℝ) ≤ Real.exp L)
    (hp : callBits L (A+6) 1 r ≤ L^t) (hn : n ≤ L^t) (ha : Fintype.card J ≤ M*L^t)
    (ys : Layers J M d w L r A) (hy : ∀ y ∈ ys, Allowed D y.s) :
    Priced (embed d (source M) hτ) X M D L r (4*t+52) A ys := by
  refine ⟨0,_,Nat.zero_le _,total_price hL ht hM hm hd hp hn ha,?_⟩
  exact fun y h => wired _ 0 hτ hd₀ hD hw y (hy y h)

end FourierSchur.InteractionLayerLink

end
end

-- Small Capacity Block
section

/-! Connect every length sector of the common data register to
the corresponding fixed-size transform, on arbitrary input arrays. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace FourierSchur.SmallCapacity
open Model NandCompiler BitCircuit
open Tableaux hiding width
open GateBounds hiding bits
open RectWire (Packet)
open SmallCycleControl (Digit)
open SchurSlice (W)
open scoped Classical
variable {n : ℕ}

def changeFee (n : ℕ) := 192*(route n+route n)+3*(width (Packet n)+width (Packet n))

theorem route_le {k : ℕ} (h : k ≤ n) : route k ≤ route n := by
  have e : LabelConversion.digits k ≤ LabelConversion.digits n :=
    Nat.clog_mono_right _ (Nat.succ_le_succ h)
  unfold route cost
  gcongr

theorem packet_le {k : ℕ} (h : k ≤ n) : width (Packet k) ≤ width (Packet n) := by
  change (k*4+1)*Nat.clog 2 (k+1) ≤ (n*4+1)*Nat.clog 2 (n+1)
  exact Nat.mul_le_mul (by omega) (Nat.clog_mono_right _ (by omega))

theorem convert (a : Digit n) :
    Reach (fun r => ket (symbol a r))
      (fun r => ket (symbol (Fin.last a.val) r)) (changeFee n) := by
  have h := Reach.of_from (restrict a) (widen a)
  simp only [frame_bits] at h
  refine h.mono ?_
  have h₁ := route_le (Nat.le_of_lt_succ a.isLt)
  have h₂ := packet_le (Nat.le_of_lt_succ a.isLt)
  unfold changeFee
  omega

def slice (a : Digit n) (x : Images n → ℂ) (g : Perm a.val) := x ⟨a,g⟩

theorem before (a : Digit n) :
    Reach (fun x => src x a) (fun x => Krovi.source (slice a x)) (changeFee n) := by
  have e := (convert a).reindex (fun b : Σ _ : Images n → ℂ, Perm a.val =>
    (FourierCode.images (n:=n) ⟨a,b.2⟩).2)
  have h := e.sum (fun x g => slice a x g)
  simp_rw [Krovi.image_list]
  exact h

theorem after (a : Digit n) :
    Reach (fun x => Krovi.target (slice a x)) (fun x => dst x a) (changeFee n) := by
  have e := (convert a).reindex (fun b : Σ _ : Images n → ℂ, FourierLabel a.val =>
    FourierCode.coords b.2)
  have h := @Reach.sum (Images n → ℂ) _ _ _ (fun _ => FourierLabel a.val)
    (fun _ => inferInstance) _ _ e (fun x L => qft YoungForm.young x ⟨a,L⟩)
  simp_rw [Krovi.tableau_pairs]
  exact h.symm

abbrev Inputs (n : ℕ) := {x : Images n → ℂ // ‖load (FourierCode.code n).input x‖ = 1}

theorem bound (a : Digit n) (x : Inputs n) : ‖Krovi.source (slice a x.val)‖ ≤ 1 := by
  have h := x.property
  have ht : ‖Krovi.source (slice a x.val)‖^2 = ∑ g, ‖slice a x.val g‖^2 := by
    rw [Krovi.image_list,ShuffleLift.norm_basis _ (fun u v e => ?_) _,EuclideanSpace.norm_sq_eq]
    exact eq_of_heq (Sigma.mk.inj ((FourierCode.code a.val).input.injective e)).2
  have he : ‖load (FourierCode.code n).input x.val‖^2 = 1 := by rw [h,one_pow]
  rw [SchurCode.load_norm_sq,Fintype.sum_sigma] at he
  have hl := (Finset.single_le_sum (f:=fun i : Digit n => ∑ g : Perm i.val, ‖x.val ⟨i,g⟩‖^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans_eq he
  have hz : ‖Krovi.source (slice a x.val)‖^2 ≤ 1 := ht.trans_le hl
  nlinarith only [hz]

theorem block (a : Digit n) {δ G : ℝ} (hd : 0 ≤ δ)
    (h : ∃ z, ∃ c : Circuit (W a.val+z), Krovi.Fourier a.val z c δ ∧ (c.length:ℝ) ≤ G) :
    Approx (fun x : Inputs n => src x.val a) (fun x => dst x.val a)
      (changeFee n+G+changeFee n) δ := by
  refine Approx.surround ((before a).reindex (fun x : Inputs n => x.val))
    ((after a).reindex (fun x : Inputs n => x.val)) ?_
  obtain ⟨z,c,ec,hc⟩ := h
  refine ⟨z,c,hc,?_⟩
  intro x
  exact (Krovi.relative ec _).trans (mul_le_of_le_one_right hd (bound a x))

end FourierSchur.SmallCapacity

end
end

-- Discrete Gaussian Main Assembly
section

/-! End-to-end amplification of a binary threshold family on the signed grid.
The input program and its reversible predicate, not projected maps, are
physical lists. Every operation here, including the inverse and all scratch
tests, is generated from those lists. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4100
noncomputable section
namespace FourierSchur.DiscreteGaussianMain
open Model Model.Generation SmallUniform SmallReflectionTM
open SmallEraseTM (parameters)
open NandCompiler (ket zeros)
open EffectiveLibraryBits
open DiscreteGaussianError (signedState)
open Grid (spacing)
open GridGaussian (tolerance)
variable {n t a p c : ℕ}

def scratch (n t a : ℕ) := t+a+1 + (1+(n+(t+a+1)))

theorem space (n t a : ℕ) : testWidth (n+(t+a)) ≤ n+scratch n t a := by
  unfold scratch testWidth
  omega

def prepareSigned (C : Circuit n) (D : Circuit (n+t+(1+a))) (p : ℕ) :=
  widen (space n t a) (amplify (n:=n) (t:=t+a) (prepare C D) p)

theorem cost (C : Circuit n) (D : Circuit (n+t+(1+a))) (p : ℕ) :
    (prepareSigned C D p).length ≤ (2*p+1)*(C.length+2*(t^2+t)+(2*D.length+1)) +
      p*(28*(n+(t+a+1))+6) := by
  rw [prepareSigned,widen_length]
  exact (amplify_cost (n:=n) (t:=t+a) (prepare C D) p).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (prepare_cost C D)) _)

theorem prepareSigned_error (C : Circuit n) {f : Bits (n+t) → Bool}
    {D : Circuit (n+t+(1+a))} (hd : Sets f D)
    {z v : Space n} {δ : ℝ} (hp : 1 ≤ p)
    (hm : ∀ x, run C (ket (zeros n)) x * average f x =
      (Real.sin (GridAmplification.angle p) : ℂ) * v x)
    (hv : ‖v-z‖ ≤ δ) :
    ‖run (prepareSigned C D p) (ket (zeros (n+scratch n t a))) -
      clean n (scratch n t a) z‖ ≤ (4*Real.pi+1)*(δ+|1-‖z‖|)+δ := by
  have hs : signal (prepare C D) = (Real.sin (GridAmplification.angle p) : ℂ) • v := by
    apply PiLp.ext
    intro i
    rw [physical_mean C hd,PiLp.smul_apply,smul_eq_mul,hm]
  have he : ReachPad (space n t a) (ket (zeros (testWidth (n+(t+a))))) =
      ket (zeros (n+scratch n t a)) := by
    rw [ReachPad_ket]
    apply congrArg ket
    funext i
    split <;> rfl
  have ho : ReachPad (space n t a) (clean (n+(t+a+1)) (1+(n+(t+a+1)))
        (clean n (t+a+1) z)) = clean n (scratch n t a) z := by
    rw [← ReachPad_add,← ReachPad_add,← ReachPad_add,ReachPad_comp,ReachPad_comp]
  rw [← he,← ho,prepareSigned,widen_run,← map_sub,LinearIsometry.norm_map]
  exact amplify_error (n:=n) (t:=t+a) hp hs hv

theorem signed_error (hc : 3 ≤ c) (C : Circuit (2*c))
    {f : Bits (2*c+t) → Bool} {D : Circuit (2*c+t+(1+a))} (hd : Sets f D)
    {v : Space (2*c)} (hp : 1 ≤ p)
    (hm : ∀ x, run C (ket (zeros (2*c))) x * average f x =
      (Real.sin (GridAmplification.angle p) : ℂ) * v x)
    (hv : ‖v-signedState (2*c)‖ ≤ tolerance (c+3)) :
    ‖run (prepareSigned C D p) (ket (zeros (2*c+scratch (2*c) t a))) -
      clean (2*c) (scratch (2*c) t a) (signedState (2*c))‖ ≤
        5 * spacing (2^(2*c)) := (prepareSigned_error C hd hp hm hv).trans (error_budget hc)

variable {u v w r : ℕ → ℕ}

theorem scratch_fast (hu : Fast u) (hv : Fast v) (hw : Fast w) :
    Fast (fun q => scratch (u q) (v q) (w q)) := by
  have ha := plus_fast (plus_fast hv hw) (fast_const 1)
  exact plus_fast ha (plus_fast (fast_const 1) (plus_fast hu ha))

theorem generated {C : ∀ q, Circuit (u q)} {D : ∀ q, Circuit (u q+v q+(1+w q))}
    (hu : Fast u) (hv : Fast v) (hw : Fast w) (hr : Fast r) (hp : ∀ q, 1 ≤ r q)
    (hc : Uniform parameters u C) (hd : Uniform parameters (fun q => u q+v q+(1+w q)) D) :
    Uniform parameters (fun q => u q + scratch (u q) (v q) (w q))
      (fun q => prepareSigned (C q) (D q) (r q)) ∧
    Uniform parameters (fun q => u q + scratch (u q) (v q) (w q))
      (fun q => dagger (prepareSigned (C q) (D q) (r q))) := by
  have h := uniform_prepare hu hv hw hc hd
  have g := amplify_uniform hu (plus_fast hv hw) hr hp h
  have hf := widen_uniform g (plus_fast hu (scratch_fast hu hv hw)) (fun q => space _ _ _)
  exact ⟨hf,TMAdjoint.uniform_dagger hf⟩

end FourierSchur.DiscreteGaussianMain

end
end

-- Discrete Gaussian Window
section

/-! The signed Fourier window without an extra wire. On a short window this
extends the sign into every high wire. In the full-width case the copy loop
is empty. The off-loop addresses remain legitimate for the binary printer. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4600
noncomputable section
namespace FourierSchur.DiscreteGaussianWindow
open Model Model.Generation SmallUniform Toffoli
open SmallEraseTM (parameters)
open NandCompiler (ket join left right zeros bits_ext join_left join_right right_inj separate)
open EffectiveLibraryBits
open DiscreteGaussianError (signExtend)
open DiscreteGaussianMain (plus_fast flat_run)
variable {w l j : ℕ}

def src (w l : ℕ) := left (w+2) l (Fin.last (w+1))

def dst (w l j : ℕ) : Fin (w+2+l) :=
  ⟨if j < l then w+2+j else 0, by split <;> omega⟩

theorem apart (w l j : ℕ) : src w l ≠ dst w l j := by
  intro h
  have he : w+1 = if j < l then w+2+j else 0 := congrArg Fin.val h
  split at he <;> omega

def row (w l j : ℕ) : Circuit (w+2+l) := [controlNot (src w l) (dst w l j) (apart w l j)]

def block (w l j : ℕ) := (List.range j).flatMap (row w l)

theorem count (w l j : ℕ) : (block w l j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [block,List.range_succ,List.flatMap_append,List.flatMap_singleton,
      List.length_append,← block,ih]
    rfl

def copying (x : Bits (w+2)) (l j : ℕ) :=
  join x (fun i : Fin l => if i.val < j then x (Fin.last (w+1)) else false)

theorem step (x : Bits (w+2)) (hj : j < l) :
    run (row w l j) (ket (copying x l j)) = ket (copying x l (j+1)) := by
  let i := src w l
  let k := dst w l j
  let b := copying x l j
  let d : Fin l := ⟨j,hj⟩
  have hc : run (row w l j) (ket b) = ket (Function.update b k (b k ^^ b i)) := by
    change (controlNot i k _).act (basis b) = basis _
    rw [controlNot_action]
    cases e : b i <;> simp [flipAt]
  have h : k = right (w+2) l d := Fin.ext (if_pos hj)
  have hi : b i = x (Fin.last (w+1)) := join_left _ _ _
  have hz : b k = false := by
    rw [h]
    unfold b copying
    rw [join_right,if_neg (lt_irrefl _)]
  rw [hc,hz,hi,Bool.false_xor,h]
  apply congrArg ket
  apply bits_ext
  · intro a
    rw [Function.update_of_ne (separate _ _ _ _)]
    exact (join_left _ _ a).trans (join_left _ _ a).symm
  · intro a
    by_cases e : a = d
    · subst a
      rw [Function.update_self,copying,join_right,if_pos (Nat.lt_succ_self _)]
    · have ha : a.val ≠ j := fun g => e (Fin.ext g)
      rw [Function.update_of_ne ((right_inj _ _).ne e)]
      unfold b copying
      rw [join_right,join_right]
      split_ifs <;> first | rfl | omega

theorem block_run (x : Bits (w+2)) (h : j ≤ l) :
    run (block w l j) (clean (w+2) l (ket x)) = ket (copying x l j) := by
  induction j with
  | zero =>
    rw [NandCompiler.clean_ket]
    simp [block,copying,run]
    rfl
  | succ j ih =>
    rw [block,List.range_succ,List.flatMap_append,List.flatMap_singleton,
      run_append,← block,ih (by omega),step x (by omega)]

theorem copy_sign (x : Bits (w+2)) (l : ℕ) :
    run (block w l l) (clean (w+2) l (ket x)) = ket (signExtend x l) := by
  rw [block_run x le_rfl,copying,signExtend]
  simp only [Fin.isLt,if_true]

def window (w l : ℕ) :=
  Control.place (Control.flat (w+2) l) (BinaryQFT.transform (w+2)) ++ block w l l

theorem cost (w l : ℕ) : (window w l).length ≤ (w+2)^2+(w+2)+l := by
  rw [window,List.length_append,Control.place_length,count]
  exact Nat.add_le_add_right (BinaryQFT.transform_cost _) _

theorem block_uniform {u v : ℕ → ℕ} (hu : Fast u) (hv : Fast v) :
    Uniform parameters (fun q => u q+2+v q) (fun q => block (u q) (v q) (v q)) := by
  have hw := plus_fast (plus_fast hu (fast_const 2)) hv
  have hf := hu.comp TMPair.unpair.fst
  have hg := hv.comp TMPair.unpair.fst
  have ht := A2TM.choose (EffectiveLibraryBinary.nat_lt.comp (TMPair.unpair.snd.pair hg))
    (plus_fast (plus_fast hf (fast_const 2)) TMPair.unpair.snd) (fast_const 0)
  refine uniform_range (fun q => row (u q) (v q)) hw hv (fun q =>
    (count _ _ _).symm.le) ?_
  exact uniform_two (i:=fun z => src (u z.unpair.1) (v z.unpair.1))
    (j:=fun z => dst (u z.unpair.1) (v z.unpair.1) z.unpair.2) (perm cx) (print_perm cx)
    (hw.comp TMPair.unpair.fst) (plus_fast hf (fast_const 1)) ht (fun _ => apart _ _ _)

theorem uniform {u v : ℕ → ℕ} (hu : Fast u) (hv : Fast v) :
    Uniform parameters (fun q => u q+2+v q) (fun q => window (u q) (v q)) := by
  have hw := plus_fast hu (fast_const 2)
  exact TMAdjoint.uniform_append
    (SmallEraseTM.uniform_flat (uniform_reindex SmallEraseTM.uniform_binary hw) v
      (plus_fast hw hv)) (block_uniform hu hv)

theorem superposition (w l : ℕ) :
    run (window w l) (ket (zeros (w+2+l))) =
      ∑ x : Bits (w+2), FlagFourier.coeff (w+2) • ket (signExtend x l) := by
  have he : ket (zeros (w+2+l)) = clean (w+2) l (ket (zeros (w+2))) :=
    (GridGroverInput.padded_zero _ _).symm
  have hx (x : Bits (w+2)) :
      run (BinaryQFT.transform (w+2)) (ket (zeros (w+2))) x = FlagFourier.coeff (w+2) :=
    FlagFourier.transform_zero x
  rw [he,window,run_append,flat_run,← NandCompiler.expand
    (run (BinaryQFT.transform (w+2)) (ket (zeros (w+2))))]
  simp only [map_sum,map_smul,hx,copy_sign]

theorem injective (w l : ℕ) :
    Function.Injective (fun x : Bits (w+2) => signExtend x l) := by
  intro x y h
  exact (UniformDigitCoin.join_eq _ _ _ _).mp h |>.1

open scoped Classical in
theorem amplitude (w l : ℕ) (y : Bits (w+2+l)) :
    run (window w l) (ket (zeros (w+2+l))) y =
      if ∃ x : Bits (w+2), signExtend x l = y then FlagFourier.coeff (w+2) else 0 := by
  rw [superposition,BinaryQFT.sum_at]
  split
  · next h =>
      obtain ⟨x,rfl⟩ := h
      rw [Finset.sum_eq_single x]
      · simp [ket]
      · intro z _ hz
        simp [ket,(injective w l).ne hz.symm]
      · simp
  · next h =>
      refine Finset.sum_eq_zero (fun x _ => ?_)
      have hn : y ≠ signExtend x l := fun e => h ⟨x,e.symm⟩
      simp [ket,hn]

open DiscreteGaussianError (extra width width_le)
open EffectiveLibraryBinary (nat_sub nat_mul)

/-- The caller uses parameter q for precision q+2. -/
def low (q : ℕ) := width (q+2) - 2

def high (q : ℕ) := 2*(q+2) - width (q+2)

theorem width_fast : Fast width := by
  have h := fast_id (α:=ℕ)
  have hd := TMDiv.nat_div.comp (h.pair (fast_const 2))
  have hk := nat_mul.comp ((fast_const 4).pair (succ_fast.comp h))
  have hl := SmallEraseTM.bits_small.binary.comp (nat_sub.comp (hk.pair (fast_const 1)))
  have he : (fun q => SmallCycleControl.bits (4*(q+1)-1)) =
      (fun q : ℕ => Nat.clog 2 (4*(q+1))) := by
    funext q
    change Nat.clog 2 (4*(q+1)-1+1) = _
    rw [Nat.sub_add_cancel (by omega)]
  rw [he] at hl
  exact plus_fast h (nat_mul.comp ((fast_const 2).pair (min_fast.comp (hd.pair hl))))

theorem shift_fast (f : ℕ → ℕ) (hf : Fast f) :
    Fast (fun q : ℕ => f (q+2) - 2) ∧ Fast (fun q : ℕ => 2*(q+2) - f (q+2)) := by
  have h := plus_fast (fast_id (α:=ℕ)) (fast_const 2)
  exact ⟨nat_sub.comp ((hf.comp h).pair (fast_const 2)),
    nat_sub.comp ((nat_mul.comp ((fast_const 2).pair h)).pair (hf.comp h))⟩

theorem low_fast : Fast low := (shift_fast width width_fast).1

theorem high_fast : Fast high := (shift_fast width width_fast).2

theorem low_width (q : ℕ) : width (q+2) = low q+2 := by
  unfold low width
  omega

theorem size (q : ℕ) : low q + 2 + high q = 2*(q+2) := by
  rw [← low_width,high,Nat.add_sub_of_le (width_le _)]

def actual (q : ℕ) : Circuit (2*(q+2)) :=
  FlagFourier.castCircuit (size q) (window (low q) (high q))

theorem transfer {u v : ℕ → ℕ} {C : ∀ q, Circuit (u q)}
    (hu : Uniform parameters u C) (e : ∀ q, u q = v q) :
    Uniform parameters v (fun q => FlagFourier.castCircuit (e q) (C q)) := by
  obtain rfl := funext e
  exact hu

theorem actual_uniform : Uniform parameters (fun q => 2*(q+2)) actual :=
  transfer (uniform low_fast high_fast) size

theorem actual_cost (q : ℕ) : (actual q).length ≤ (2*(q+2))^2+2*(q+2) := by
  rw [actual,FlagFourier.cast_length]
  apply (cost _ _).trans
  rw [Nat.add_assoc ( _ ^ 2),size]
  exact Nat.add_le_add_right (Nat.pow_le_pow_left (by have := size q; omega) 2) _

theorem character_transport (c w l N : ℕ) (hw : width c = w+2) (h : w+2+l = N)
    (x : Bits N) :
    run (FlagFourier.castCircuit h (window w l)) (ket (zeros N)) x =
      DiscreteGaussianMatch.character c N x := by
  subst N
  exact (amplitude w l x).trans (DiscreteGaussianMatch.character_eq c w l hw x).symm

theorem actual_amplitude (q : ℕ) (x : Bits (2*(q+2))) :
    run (actual q) (ket (zeros (2*(q+2)))) x =
      DiscreteGaussianMatch.character (q+2) (2*(q+2)) x :=
  character_transport _ _ _ _ (low_width q) (size q) x

end FourierSchur.DiscreteGaussianWindow

end
end

-- Interaction Layer Flag Sample
section

/-! The three interpolation phases, on one specified wire. The same gate
is used in the action and in the TM description. The phase for sample
two is evaluated by reflection about 2π, keeping the trigonometric
printer inside its certified interval. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.InteractionLayerFlag
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM SmallUniform
open NandCompiler (ket)
open BinaryQFT (localGate oneWire diag diag_apply layout_active)
open QuerySegments (sample)
open Transport (cis angle)
open scoped Classical

variable {n : ℕ}

def sampleAngle (p : Fin 3) (neg : Bool) (x : Bits 1) : ℝ :=
  if x 0 then (if neg then -sample p else sample p) else 0

def sampleGate (i : Fin n) (p : Fin 3) (neg : Bool) : Gate n :=
  localGate (oneWire i) (.inl rfl) (diag (sampleAngle p neg))

theorem sample_value (p : Fin 3) (neg : Bool) (x : Bits 1) :
    Complex.exp (sampleAngle p neg x * Complex.I) =
      if x 0 then cis (if neg then -sample p else sample p) else 1 := by
  unfold sampleAngle
  split <;> simp [cis]

theorem sample_on (i : Fin n) (p : Fin 3) (neg : Bool) (x : Bits n) :
    (sampleGate i p neg).act (ket x) =
      (if x i then cis (if neg then -sample p else sample p) else 1) • ket x := by
  apply PiLp.ext
  intro y
  rw [sampleGate,diag_apply,sample_value,PiLp.smul_apply,smul_eq_mul]
  by_cases he : y=x
  · subst y; rfl
  · simp [ket,he]

theorem sample_trig (p : Fin 3) :
    Printable (fun _ : Ix => Real.cos (sample p)) ∧
      Printable (fun _ : Ix => Real.sin (sample p)) := by
  have ha : Printable (fun _ : Ix => angle) := by
    rw [show angle = Real.pi - Real.pi/3 by unfold angle; ring]
    have h₃ : Exact (fun _ : Ix => (3:ℝ)) := by
      simpa only [show (2:ℝ) + 1 = 3 by norm_num] using (@Exact.two Ix _).add Exact.one
    exact @Printable.sub Ix _ _ _ (@printable_pi Ix _) (@Printable.divide Ix _ _ _ (@printable_pi Ix _) h₃ (fun _ => by norm_num))
  have hb : |angle| ≤ 4 := by
    unfold angle
    rw [abs_of_pos (by positivity)]
    linarith [Real.pi_le_four]
  have hc := @Printable.cosine Ix _ _ ha (fun _ => hb)
  have hs := @Printable.sine Ix _ _ ha (fun _ => hb)
  fin_cases p
  · change Printable (fun _ : Ix => Real.cos ((0:ℕ) * angle)) ∧
      Printable (fun _ : Ix => Real.sin ((0:ℕ) * angle))
    simp only [Nat.cast_zero,zero_mul,Real.cos_zero,Real.sin_zero]
    exact ⟨printable_exact Exact.one,printable_exact Exact.zero⟩
  · change Printable (fun _ : Ix => Real.cos ((1:ℕ) * angle)) ∧
      Printable (fun _ : Ix => Real.sin ((1:ℕ) * angle))
    simp only [Nat.cast_one,one_mul]
    exact ⟨hc,hs⟩
  · change Printable (fun _ : Ix => Real.cos ((2:ℕ) * angle)) ∧
      Printable (fun _ : Ix => Real.sin ((2:ℕ) * angle))
    simp only [Nat.cast_ofNat,show 2*angle = 2*Real.pi - angle by unfold angle; ring,
      Real.cos_two_pi_sub,Real.sin_two_pi_sub]
    exact ⟨hc,hs.neg⟩

theorem sample_printed (p : Fin 3) (neg : Bool) : Printed (diag (sampleAngle p neg)) := by
  apply matrix_printer (fun _ => diag (sampleAngle p neg)) (Small.of_fast (fast_id (α:=Ix)))
  intro x y
  have h : entry 1 (diag (sampleAngle p neg)) x y =
      Complex.exp (sampleAngle p neg x * Complex.I) * (ket y) x := rfl
  rw [h,sample_value,ket,PiLp.single_apply]
  by_cases he : x=y
  · rw [if_pos he,mul_one]
    split
    · rw [cis,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
      obtain ⟨hc,hs⟩ := sample_trig p
      split
      · rw [Real.cos_neg,Real.sin_neg]
        exact ⟨hc,hs.neg⟩
      · exact ⟨hc,hs⟩
    · exact ⟨printable_exact Exact.one,printable_exact Exact.zero⟩
  · rw [if_neg he,mul_zero]
    exact ⟨printable_exact Exact.zero,printable_exact Exact.zero⟩

theorem sample_describe (i : Fin n) (p : Fin 3) (neg : Bool) (A : Numerators 1)
    {m : ℕ} (h : Accurate (diag (sampleAngle p neg)) A m) :
    Describes m (sampleGate i p neg) (recordOne i.val A) := by
  refine ⟨A,h,?_⟩
  have hw : TMParse.wire (sampleGate i p neg) 0 = i.val := by
    change (BinaryQFT.localLayout (oneWire i) (.inl 0)).val = i.val
    rw [layout_active]
    rfl
  rw [TMMatrix.record_eq (sampleGate i p neg) A,
    (TMParse.one_heading (sampleGate i p neg) rfl).1,hw]
  rfl

variable {N : ℕ → ℕ} {i : ∀ q, Fin (N q)} {neg : ℕ → Bool}

theorem sample_fixed (hN : Fast N) (hi : Fast (fun q => (i q).val))
    (p : Fin 3) (s : Bool) :
    Uniform parameters N (fun q => [sampleGate (i q) p s]) := by
  obtain ⟨A,hA,he⟩ := sample_printed p s
  have h := fast_id (α:=ℕ × Ix)
  exact uniform_single _ hN (fun x => recordOne (i x.1).val (A x.2))
    (fast_recordOne (hi.comp h.fst) (hA.comp h.snd))
    (fun q m => sample_describe _ p s (A ⟨m⟩) (he ⟨m⟩))

theorem sample_uniform (hN : Fast N) (hi : Fast (fun q => (i q).val))
    (p : Fin 3) (hneg : Fast neg) :
    Uniform parameters N (fun q => [sampleGate (i q) p (neg q)]) := by
  have he : (fun q => [sampleGate (i q) p (neg q)]) =
      (fun q => if neg q then [sampleGate (i q) p true] else [sampleGate (i q) p false]) := by
    funext q; cases neg q <;> rfl
  rw [he]
  exact uniform_branch (sample_fixed hN hi p true) (sample_fixed hN hi p false)
    hneg 1 (fun _ => le_rfl) (fun _ => le_rfl)

theorem sample_uniform_var (hN : Fast N) (hi : Fast (fun q => (i q).val))
    {p : ℕ → Fin 3} (hp : Fast (fun q => (p q).val)) (hneg : Fast neg) :
    Uniform parameters N (fun q => [sampleGate (i q) (p q) (neg q)]) := by
  let G := fun a : Fin 3 => fun q => [sampleGate (i q) a (neg q)]
  let B := fun q => if decide ((p q).val = 1) then G 1 q else G 2 q
  have hu (a : Fin 3) : Uniform parameters N (G a) := sample_uniform hN hi a hneg
  have hb : Uniform parameters N B := uniform_branch (hu 1) (hu 2)
    (EffectiveLibraryBinary.nat_eq.comp (hp.pair (fast_const 1))) 1
    (fun _ => le_rfl) (fun _ => le_rfl)
  have he : (fun q => [sampleGate (i q) (p q) (neg q)]) =
      (fun q => if decide ((p q).val = 0) then G 0 q else B q) := by
    funext q
    unfold B G
    generalize p q = j
    fin_cases j <;> rfl
  rw [he]
  exact uniform_branch (hu 0) hb (EffectiveLibraryBinary.nat_eq.comp (hp.pair (fast_const 0))) 1
    (fun _ => le_rfl) (fun q => by unfold B; split <;> exact le_rfl)

end FourierSchur.InteractionLayerFlag

end
end

-- Small Uniform Borrow
section

/-! # A reversible comparison with a binary constant

Every row reads one bit, the previous borrow and a new scratch bit.  The
most significant row targets the existing digit flag, so its prefix can
then be inverted without copying the answer to another bank.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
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

open NandCompiler (separate right_inj)
open SmallReflectionTM (wire)
open SmallCycleControl (bits registers)
variable {j : ℕ}

def borrow (x y : BitVec n) (j : ℕ) := !BitVec.carry j x (~~~y) true
def nextBorrow (x y v : Bool) : Bool :=
  if y then !((!v) && x) else (!x && v)

theorem borrow_succ (x y : BitVec n) (hj : j < n) :
    borrow x y (j+1) = nextBorrow (x.getLsbD j) (y.getLsbD j) (borrow x y j) := by
  rw [borrow,BitVec.carry_succ,BitVec.getLsbD_not,decide_eq_true hj,Bool.true_and]
  unfold nextBorrow borrow
  cases x.getLsbD j <;> cases y.getLsbD j <;> cases BitVec.carry j x (~~~y) true <;> rfl

theorem borrow_ult (x y : BitVec n) : borrow x y n = x.ult y :=
  (BitVec.ult_eq_not_carry x y).symm

theorem acc_ne_read (n j : ℕ) : accAt n j ≠ readAt n j :=
  (NandCompiler.separate _ _ _ _).symm

theorem read_ne_dest (n j : ℕ) : readAt n j ≠ destAt n j :=
  NandCompiler.separate _ _ _ _

def oneBorrow (n j : ℕ) : Circuit (testWidth n) :=
  negativeAnd (accAt n j) (readAt n j) (destAt n j)
    (acc_ne_read n j) (acc_ne_dest n j) (read_ne_dest n j) ++ [bitNot (destAt n j)]

def borrowRow (n d j : ℕ) : Circuit (testWidth n) :=
  if d.testBit j then oneBorrow n j else testRow n j

theorem borrowRow_bounds (n d j : ℕ) :
    7 ≤ (borrowRow n d j).length ∧ (borrowRow n d j).length ≤ 8 := by
  unfold borrowRow
  split
  · exact ⟨Nat.le_succ 7,le_rfl⟩
  · exact ⟨le_rfl,Nat.le_succ 7⟩

theorem borrowRow_run (n d j : ℕ) (y : Bits (testWidth n)) :
    run (borrowRow n d j) (ket y) = ket (Function.update y (destAt n j)
      (y (destAt n j) ^^ nextBorrow (y (readAt n j)) (d.testBit j) (y (accAt n j)))) := by
  unfold borrowRow nextBorrow
  split
  · rw [oneBorrow,run_append,negativeAnd_run,not_run]
    unfold flipAt
    rw [Function.update_self,Function.update_idem]
    congr 2
    cases y (destAt n j) <;> cases y (accAt n j) <;> cases y (readAt n j) <;> rfl
  · exact negativeAnd_run _ _ _ _ _ _ _

def cmpPrefix (n d j : ℕ) := (List.range j).flatMap (borrowRow n d)
def cmpWire (n : ℕ) := wire (n+1) (n+1)

theorem cmpWire_eq (n : ℕ) : cmpWire n = right (n+1) (1+(n+1)) (current n (n+1)) := by
  apply congrArg (right _ _)
  apply Fin.ext
  change 0 = n+1-(n+1)
  omega

theorem borrowRow_untouched (hj : j < n) (d : ℕ) (y : Bits (testWidth n)) (b : Bool) :
    ∃ z, run (borrowRow n d j) (ket y) = ket z ∧
      run (borrowRow n d j) (ket (Function.update y (cmpWire n) b)) =
        ket (Function.update z (cmpWire n) b) := by
  have hd : destAt n j ≠ cmpWire n := by
    rw [cmpWire_eq]
    apply (right_inj _ _).ne
    intro e
    have := congrArg Fin.val e
    simp only [current] at this
    omega
  have ha : accAt n j ≠ cmpWire n := by
    rw [cmpWire_eq]
    apply (right_inj _ _).ne
    intro e
    have := congrArg Fin.val e
    simp only [current] at this
    omega
  have hi : readAt n j ≠ cmpWire n := separate _ _ _ _
  refine ⟨_,borrowRow_run _ _ _ _,?_⟩
  rw [borrowRow_run,Function.update_of_ne hd,Function.update_of_ne hi,
    Function.update_of_ne ha,Function.update_comm hd]

theorem cmpPrefix_untouched (hj : j ≤ n) (d : ℕ) (v : Bits (testWidth n)) (b : Bool) :
    ∃ y, run (cmpPrefix n d j) (ket v) = ket y ∧
      run (cmpPrefix n d j) (ket (Function.update v (cmpWire n) b)) =
        ket (Function.update y (cmpWire n) b) := by
  induction j with
  | zero => exact ⟨v,rfl,rfl⟩
  | succ j ih =>
    obtain ⟨y,hy,hb⟩ := ih (by omega)
    obtain ⟨z,hz,he⟩ := borrowRow_untouched hj d y b
    refine ⟨z,?_,?_⟩ <;>
      rw [cmpPrefix,List.range_succ,List.flatMap_append,List.flatMap_singleton,
        run_append,← cmpPrefix]
    · rw [hy,hz]
    · rw [hb,he]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Family
section

/-! # One address and loop machine, for both directions and all sizes

This is the composition theorem for an arbitrary stage family. Only the
generation statement depends on the local stage generator. The physical
error and resources below are proved independently for the circuit assembled
from the actual growth theorem.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.SmallUniform
open Model SmallLayer SmallEraseTM
open NandCompiler (ket join zeros left right join_left join_right bits_ext expand)
open Control GridFlagAux ShuffleLift
open scoped Classical
variable {k t n m N j p : ℕ}

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul)
open Polynomial (X eval_X)

open SmallCycleControl (registers)
open SmallValid (bits)
open EffectiveLibraryBinary (nat_sub)
open SmallDigits (precision)

def GeneratedStages (C : Stages) : Prop :=
  Uniform parameters (fun z : ℕ => stageSize z.unpair.1 z.unpair.2)
    (fun z => C z.unpair.1 z.unpair.2)

theorem uniform_cell {C : Stages} (hu : GeneratedStages C) :
    Uniform parameters (fun z => work z.unpair.1) (indexed (cell C)) := by
  have hb := uniform_block hu offset_fast (work_fast.comp TMPair.unpair.fst)
    (fun z => stage_fit z.unpair.1 z.unpair.2)
  exact TMAdjoint.uniform_append hb uniform_drop_row

theorem cell_pos (C : Stages) (q j : ℕ) : 0 < (cell C q j).length := by
  rw [cell,List.length_append,onRow_length,drop_length]
  exact (after_pos (level_pos q j)).trans_le (Nat.le_add_left _ _)

theorem uniform_assemble {C : Stages} (hu : GeneratedStages C) :
    Uniform parameters work (assemble C) :=
  uniform_rows (uniform_cell hu) (fun q j _ => cell_pos C q j)

theorem uniform_inverse {C : Stages} (hu : GeneratedStages C) :
    Uniform parameters work (fun q => dagger (assemble C q)) :=
  TMAdjoint.uniform_dagger (uniform_assemble hu)

def request (n D : ℕ) := Nat.pair (n-2) D

theorem decode (hn : 2 ≤ n) (D : ℕ) :
    degree (request n D) = n ∧ (request n D).unpair.2 = D := by
  simp only [degree,request,Nat.unpair_pair]
  exact ⟨by omega,trivial⟩

theorem request_fast : Fast (fun a : ℕ × ℕ => request a.1 a.2) := by
  have h := fast_id (α:=ℕ × ℕ)
  exact TMPair.pair.comp ((nat_sub.comp (h.fst.pair (fast_const 2))).pair h.snd)

theorem dyadic {C : Stages} (h : Correct C) (hn : 2 ≤ n) (D : ℕ) :
    let q := request n D
    work q = allot n D ∧
    ((assemble C q).length:ℝ) ≤ SmallCost.gates n (precision n D) ∧
    SmallQFT.Action n (work q) (assemble C q) (((2:ℝ)^D)⁻¹) := by
  obtain ⟨hn',hd⟩ := decode hn D
  have he : timeBits (request n D) = precision n D := by rw [timeBits,hn',hd]
  have hz : work (request n D) = allot n D := by rw [work,hn',hd]
  have ha := assembled h (request n D)
  rw [hn',he,hd] at ha
  exact ⟨hz,ha⟩

end FourierSchur.SmallUniform

end
end

-- Row Halving Scale Logs
section

/-! Chronological slot claims for physically generated timing tables at
an arbitrary positive word length k ≤ M. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowHalvingScale
open PrefixCoordinates TwoGroupsCoherent QuerySegmentsLayer
open QuerySegmentsFlags QuerySegmentsBank QuerySegmentsSession
open QuerySegmentsTargets (Coeff energy data_norm)
open QueryPhysical (TwoWay Proposition71)
open QueryPulseThreshold (callExponent pulseDegree)
open QueryPulse PhaseLogCalls
open RowRecursionPrice (Table TableOK RowOK Covers layerDegree)
open InitCapacity (factor)
open InitSchedule (size)
variable {M r v L J k b n u G R t : ℕ} {A C δ : ℝ} {lib : QueryPhysical.Library}
  {I X : Type} [Fintype I] [Nonempty I]

def Logged (X : Type) (e : Fin n ≃ Sites k) {τ : I → Model.Bits u} (hτ : Function.Injective τ)
    (A C : ℝ) (L M t : ℕ) (l : List Query) (c : Call) (zt : Table) : Prop :=
    let P := QueryCapacityPack.embed c.change.alphabet e hτ
    let N := scale A C L
    let z : I → ℝ := fun _ => c.z
    ∃ (ys : Query → Layers I k c.change.alphabet c.change.limit N 10 (alpha A+4))
      (rows : Query → Table),
      (∀ q ∈ l, WellFormed P X c.D N 10 (alpha A+4) (ys q)) ∧
      (∀ q ∈ l, List.Forall₂ (fun y a => Covers c.D y.s a ∧ RowOK c.change a)
        (ys q) (rows q)) ∧
      (∃ j : I, zt =
        (l.flatMap fun q => ((ys q).zipWith
          (fun y a => List.replicate (y.z j).length a) (rows q)).flatten)) ∧
      ((∀ q ∈ l, Priced P X M c.D N 10 t (alpha A+4) (ys q)) →
        ∀ x : X → Coeff I k c.change.alphabet, (∀ i, energy (x i) ≤ 1) →
        (∀ i j a, c.change.limit < Tableaux.width a.1.val → x i j a = 0) →
        TwoWay (fun i => pack P (QuerySegmentsTargets.data (fun _ => 0) (x i)))
          (fun i => pack P (QuerySegmentsTargets.data z (x i)))
          (M * N^(pulseDegree (power A) 1 10 + 4*t + 21)) (Real.exp (-(alpha A)*N)))

theorem ticket_run (h : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (C*L))
    (hA : 0 ≤ A) (hL : 4 ≤ L) (hw : (b:ℝ)+1 ≤ factor A C * L)
    (he : size (base L r) J + M ≤ 2^b)
    (hk : 0 < k) (hkm : k ≤ M)
    (X : Type) (e : Fin n ≃ Sites k) {τ : I → Model.Bits u} (hτ : Function.Injective τ)
    (l : List Query) (hl : Common (scale A C L) (alpha A+1) l)
    (hp : ∀ c ∈ calls L M r v J, Proposition71 lib (digits A C L) M c.change.alphabet c.D G δ)
    (hr : QueryPhysical.Priced lib R) (hδ : 0 ≤ δ)
    (hd : δ ≤ Real.exp (-callExponent (power A) 1 10 * scale A C L))
    (ht : 2 ≤ t) (hG : G ≤ (scale A C L)^t) (hR : R ≤ (scale A C L)^t) :
    ∃ ts : List Table,
      List.Forall₂ (Logged X e hτ A C L M t l) (calls L M r v J) ts ∧
      List.Forall₂ (fun c z => TableOK ((scale A C L)^degree A) c.change z) (calls L M r v J) ts ∧
      ∃ tickets : List (Item lib (digits A C L) G δ),
        tickets.map key = keys (calls L M r v J) ts := by
  have one (c : Call) (hc : c ∈ calls L M r v J) :
      ∃ z, Logged X e hτ A C L M t l c z ∧ TableOK ((scale A C L)^degree A) c.change z := by
    have hd' := (stage h ha hL hw he c hc).2.2.2.2.2.2.2.1
    let _ : Nonempty (Fin c.change.alphabet) := Fin.pos_iff_nonempty.mp hd'
    obtain ⟨ys,rows,hy,ho,hq,hs⟩ := phase (X:=X) h ha hA hL hw he c hc hk hkm e hτ l hl
      (hp c hc) hr hδ hd ht hG hR
    obtain ⟨j⟩ := ‹Nonempty I›
    exact ⟨_,⟨ys,rows,hy,ho,⟨j,rfl⟩,hs⟩,hq j⟩
  have build (cs : List Call) (hc : ∀ c ∈ cs, c ∈ calls L M r v J) :
      ∃ ts, List.Forall₂ (Logged X e hτ A C L M t l) cs ts ∧
        List.Forall₂ (fun c z => TableOK ((scale A C L)^degree A) c.change z) cs ts := by
    induction cs with
    | nil => exact ⟨[],.nil,.nil⟩
    | cons c cs ih =>
      obtain ⟨z,hz,hz'⟩ := one c (hc _ List.mem_cons_self)
      obtain ⟨ts,ht,ht'⟩ := ih (fun a hi => hc _ (List.mem_cons_of_mem _ hi))
      exact ⟨z::ts,.cons hz ht,.cons hz' ht'⟩
  obtain ⟨ts,hq,hq'⟩ := build (calls L M r v J) (fun _ hh => hh)
  exact ⟨ts,hq,hq',compile h ha hL hw he hq' hp⟩

end FourierSchur.RowHalvingScale

end
end

-- Row Halving Scale Audit
section

/-! Square sums, maximum dimension and actual gate counts for both
directions, audited against the physical circuit of the loop. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.RowHalvingScale
open Model QueryPhysical
open InitCapacity (factor)
variable {M b J r L Q T : ℕ} {A C H : ℝ} {U V : ℕ → List ℕ} {l : List ℕ}

def Bounded (Q : ℕ) (H : ℝ) (s : List ℕ) : Prop :=
  squares s ≤ Q ∧ ∀ x ∈ s, (x:ℝ) ≤ H

theorem Bounded.flip (h : Bounded Q H l) : Bounded Q H l.reverse := by
  simpa only [Bounded,squares,List.map_reverse,List.sum_reverse,List.mem_reverse] using h

theorem Bounded.join {s : List ℕ} (h : Bounded Q H l) (a : Bounded T H s) :
    Bounded (Q+T) H (l++s) := by
  rw [Bounded,squares_append]
  exact ⟨Nat.add_le_add h.1 a.1,fun x hx => (List.mem_append.mp hx).elim (h.2 x) (a.2 x)⟩

theorem history_charge (hu : ∀ i < J, Bounded Q H (U i) ∧ Bounded Q H (V i)) :
    Bounded (J*(Q+Q)) H (history U V J) := by
  induction J with
  | zero => simp [history,Bounded,squares]
  | succ j ih =>
    obtain ⟨a,b⟩ := hu j (by omega)
    rw [history,Nat.succ_mul,Nat.add_comm (_*_)]
    exact (a.join b.flip).join (ih (fun i hi => hu i (by omega)))

theorem audit {X : Type} {n m : ℕ} {lib : Library} {x : X → Space n} {y : X → Space m}
    {δ B : ℝ} (h : Trace lib x y B δ (history U V J ++ l.reverse))
    (hu : ∀ i < J, Bounded Q H (U i) ∧ Bounded Q H (V i)) (ht : Bounded T H l) :
    let w := history U V J ++ l.reverse
    let q := J*(Q+Q)+T
    ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, ∃ g : ℕ, (g:ℝ) ≤ B ∧
      Billed (Extended lib) c g w ∧ Billed (Extended lib) (dagger c) g w.reverse ∧
      Bounded q H w ∧ Bounded q H w.reverse ∧
      (∀ R, Priced lib R → c.length ≤ g+q*R ∧ (dagger c).length ≤ g+q*R) ∧
      ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ ∧
        ‖run (dagger c) (ReachPad hm (y i)) - ReachPad hn (x i)‖ ≤ δ := by
  obtain ⟨N,hn,hm,c,g,hg,hc,hd,hp,he⟩ := h.both
  have hw := (history_charge hu).join ht.flip
  refine ⟨N,hn,hm,c,g,hg,hc,hd,hw,hw.flip,?_,he⟩
  intro R hR
  exact ⟨(hp R hR).1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right R hw.1) g),
    (hp R hR).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right R hw.flip.1) g)⟩

theorem amortized {e f : ℕ} (hL : 4 ≤ L)
    (hj : J ≤ b) (hw : (b:ℝ)+1 ≤ factor A C * L)
    (hQ : Q ≤ M*(scale A C L)^e) (hT : T ≤ M*(scale A C L)^e)
    (hH : H ≤ ((M:ℝ)/r)*(scale A C L:ℝ)^f)
    (hu : ∀ i < J, Bounded Q H (U i) ∧ Bounded Q H (V i)) (ht : Bounded T H l) :
    let N := scale A C L
    Bounded (M*N^(e+2)) (((M:ℝ)/r)*(N:ℝ)^f) (history U V J ++ l.reverse) := by
  intro N
  have hbound := (history_charge hu).join ht.flip
  have hJ : (J:ℝ) ≤ (b:ℝ) := by exact_mod_cast hj
  have hw' : (b:ℝ)+1 ≤ factor (A+1) C * L :=
    hw.trans (mul_le_mul_of_nonneg_right (by unfold factor; linarith) (by positivity))
  obtain ⟨_,hn,_,ha⟩ := enlarged (A+1) C (by omega : 1 ≤ L)
  have hj' : J ≤ N := by
    have hb : (J:ℝ) ≤ (N:ℝ) := by unfold N scale; linarith [Nat.cast_nonneg (α:=ℝ) b]
    exact_mod_cast hb
  have hn' : 4 ≤ N := hL.trans hn
  have hq : 2*J+1 ≤ N^2 := by nlinarith
  refine ⟨hbound.1.trans ?_, fun x hx => (hbound.2 x hx).trans hH⟩
  calc
    J*(Q+Q)+T ≤ J*(M*N^e+M*N^e)+M*N^e :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add hQ hQ)) hT
    _ = M*N^e*(2*J+1) := by ring
    _ ≤ M*N^e*N^2 := Nat.mul_le_mul_left _ hq
    _ = _ := by rw [pow_add,mul_assoc]

end FourierSchur.RowHalvingScale

/-! A charged physical basis change on the unit sphere of coefficients is enough
for each halving, even though it contains arbitrary superpositions of
word lengths. The maximum call dimension retains the actual denominator. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace FourierSchur.RowHalvingScale
open Model QueryPhysical InteractionLayerPrice
open CutWidthProjection (Inputs)
open AppendPort (column)
open InitSchedule (size)
open InitDecay (parameter)
open RowHalving (base_le loss)
variable {M v d B J Q F : ℕ} {H t δ A L : ℝ} {lib : Library}

def Sector (lib : Library) (M d v : ℕ) (hd : 1 ≤ d) (t : ℝ)
    (Q F : ℕ) (H δ : ℝ) : Prop :=
  Paid lib (fun a : RectShift.UnitVec (Inputs M d v) => vec (column hd 1) a.val)
    (fun a => vec (column hd t) a.val) Q F H δ

theorem shift (hd : 2 ≤ d) (ht : 0 < t) (hc : Sector lib M d v (by omega) t Q F H δ) :
    ∃ l, Bounded F H l ∧ Shift lib M d v (by omega) t Q δ l := by
  have hi (s : ℝ) (hs : 0 < s) : Iso (column (M:=M) (v:=v) (by omega : 1 ≤ d) s) :=
    fun a => InteractionLayerLength.column_norm hd hs a
  obtain ⟨l,hq,hh,hm⟩ := paid_move (hi 1 zero_lt_one) (hi t ht) hc
  exact ⟨l,⟨hq,hh⟩,hm⟩

def Series (lib : Library) (M v B d : ℕ) (A L : ℝ) (G K : ℕ → ℕ)
    (F : ℕ) (H : ℝ) (J : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ i < J,
    Sector lib M (2 * size d i) v (by have := base_le d i; omega)
      (parameter B (size d i) L) (G i) F H (loss A L) ∧
    Sector lib M (size d i) v (by have := base_le d i; omega)
      (parameter B (size d i) L) (K i) F H (loss A L)

theorem choose_series (hd : 2 ≤ d) {G K : ℕ → ℕ}
    (h : Series lib M v B d A L G K F H J hd) :
    ∃ U V, Receipts lib U V M v B d A L (fun i => G i) (fun i => K i) J hd ∧
      ∀ i < J, Bounded F H (U i) ∧ Bounded F H (V i) := by
  have hp (i : ℕ) : 0 < parameter B (size d i) L := Real.exp_pos _
  have hx (i : ℕ) : 2 ≤ size d i := hd.trans (base_le d i)
  have hy (i : ℕ) : 2 ≤ 2 * size d i := by have := hx i; omega
  choose! U hu using fun i hi => shift (hy i) (hp i) (h i hi).1
  choose! V hv using fun i hi => shift (hx i) (hp i) (h i hi).2
  exact ⟨U,V,fun i hi => ⟨(hu i hi).2,(hv i hi).2⟩,
    fun i hi => ⟨(hu i hi).1,(hv i hi).1⟩⟩

end FourierSchur.RowHalvingScale

end
end

-- Padded Physical Word
section

/-! Signed chronological schedules for the inverse words in G.4. Pulling
back a word acts first by its last pulse, with the negative duration.
All seed components use the same indices, also at zero time. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PaddedPhysical
open FockUnitary HaarLoops HaarDynamics
open HaarPulse.Pulse
open FourierSchur.Pulse
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner

variable {ι : Type} {k l g r n : ℕ} {dual : Bool}

def backwards (j : ι) : Word ι → ℕ → ι × ℝ
  | [], _ => (j,0)
  | a::w, i => if i < w.length then backwards j w i else a

theorem backwards_bound (j : ι) (w : Word ι) (i : ℕ) :
    |(backwards j w i).2| ≤ charge id w := by
  induction w with
  | nil => simp [backwards,charge]
  | cons a w ih =>
    rw [backwards]
    change |(if i < w.length then backwards j w i else a).2| ≤ |a.2| + charge id w
    split
    · exact ih.trans (le_add_of_nonneg_left (abs_nonneg _))
    · exact le_add_of_nonneg_right (DuhamelRemainder.cost_nonneg _)

def labels (p : ι → HaarPulse.Pulse g r) (j : ι) (w : Word ι) (i : ℕ) :=
  p (backwards j w i).1

def times (j : ι) (w : Word ι) (u : ℝ) (i : ℕ) := -((backwards j w i).2 * u)

theorem times_bound (j : ι) (w : Word ι) (u : ℝ) (i : ℕ) :
    |times j w u i| ≤ |u| * charge id w := by
  rw [times,abs_neg,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (backwards_bound j w i) (abs_nonneg _)

theorem run_congr (p q : ℕ → HaarPulse.Pulse g r) (t s : ℕ → ℝ)
    (x : W k l g r) (h : ℕ) (hp : ∀ i < h, p i = q i) (ht : ∀ i < h, t i = s i) :
    HaarPulse.Pulse.run p t x h = HaarPulse.Pulse.run q s x h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [run_succ,run_succ,hp h (by omega),ht h (by omega),
      ih (fun i hi => hp i (by omega)) (fun i hi => ht i (by omega))]

theorem pull_entry (p : ι → HaarPulse.Pulse g r) (j : ι) (w : Word ι) (u : ℝ)
    (x : Space k l g r n) (z : Fin n) :
    Duhamel.pull (E:=Space k l g r n) (flow k l n p) w u x z =
      HaarPulse.Pulse.run (labels p j w) (times j w u) (x z) w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    have he := run_congr (k:=k) (l:=l)
      (labels p j ((i,b)::w)) (labels p j w) (times j ((i,b)::w) u) (times j w u)
      (x z) w.length
      (fun m hm => by rw [labels,backwards,if_pos hm];rfl)
      (fun m hm => by rw [times,backwards,if_pos hm];rfl)
    rw [Duhamel.pull,Module.End.mul_apply,flow_apply,ih,List.length_cons,run_succ,he]
    have hlabel : labels p j ((i,b)::w) w.length = p i := by simp [labels,backwards]
    have htime : times j ((i,b)::w) u w.length = -(b*u) := by simp [times,backwards]
    rw [hlabel,htime]

theorem reverse_evolution (p : ι → HaarPulse.Pulse g r) (w : Word ι) (u : ℝ) :
    Duhamel.evolve (E:=Space k l g r n) (flow k l n p) (reverseWord w) u = Duhamel.pull (E:=Space k l g r n) (flow k l n p) w u := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    have he : reverseWord ((i,b)::w) = reverseWord w ++ [(i,-b)] := by
      simp [reverseWord]
    rw [he,DuhamelTangent.evolve_append,ih,Duhamel.evolve,Duhamel.evolve,
      one_mul,neg_mul,Duhamel.pull]

theorem evolve_entry (p : ι → HaarPulse.Pulse g r) (j : ι) (w : Word ι) (u : ℝ)
    (x : Space k l g r n) (z : Fin n) :
    Duhamel.evolve (E:=Space k l g r n) (flow k l n p) w u x z =
      HaarPulse.Pulse.run (labels p j (reverseWord w)) (times j (reverseWord w) u)
        (x z) w.length := by
  have he : reverseWord (reverseWord w) = w := by
    simp [reverseWord,List.map_reverse,Function.comp_def]
  have hs := pull_entry (k:=k) (l:=l) p j (reverseWord w) u x z
  rw [← reverse_evolution,he,show (reverseWord w).length = w.length by simp [reverseWord]] at hs
  exact hs

end FourierSchur.PaddedPhysical

end
end
