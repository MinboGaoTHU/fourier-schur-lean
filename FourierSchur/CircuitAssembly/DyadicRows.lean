import FourierSchur.CircuitPrimitives.DyadicFlag
import FourierSchur.Gaussian.CutoffCircuit
import FourierSchur.Uniformity.Program
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.CircuitPrimitives.CountPhase
import FourierSchur.PulseGeneration.MatrixOutside
import FourierSchur.CircuitPrimitives.FockUnitaryPulseFull
import FourierSchur.RowOperations.RowRecursionPathRead
import FourierSchur.AlphabetCircuits.ClockStamped
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.Interactions.LedgerChosen

-- Main Dyadic Rows
section

/-! # Uniform exact dyadic amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits A2TM
open NandCompiler (ket zeros join left right join_left join_right)
open SmallEraseTM (parameters)
open ElementaryFixed (C W cv val)
open BitCircuit (code width)
open DyadicFlag (ndata ndigit total encode digit marks marked)
open FlagFourier (state)
open DiscreteGaussianPrint (cutRows cutCount cutFlag cut_before cut_safe cut_run cutRows_fast cutFlag_fast cutCount_fast cutWidth_fast)

namespace Dyad

def bits (d : ℕ) := 2*d+4
def inp (d : ℕ) := ndata d + ndigit d
def sel (d : ℕ) := ndata d + (d+1)
def base (d : ℕ) := inp d + 2
def offset (d : ℕ) := base d + 4*bits d
def count (d : ℕ) := 2+(4*bits d + cutCount d)
def result (d : ℕ) := cutFlag (offset d) d

def rows (d : ℕ) :=
  concatAt 2 firstPair
    (concatAt (4*bits d) (moveRows (base d) (sel d) (fun j => bits d+j) id)
      (cutRows (offset d) (inp d) d d (fun j => ndata d+j) (moved (base d))))

theorem ready (d : ℕ) : result d < inp d + count d := by
  simpa only [result,offset,base,count,Nat.add_assoc] using cut_before (offset d) d

theorem safe (d : ℕ) : Live (inp d) (count d) (rows d) := by
  have hx : Accepts (base d) (bits d) (fun j => bits d+j) := by
    intro j hj
    change bits d+j < base d
    unfold base inp ndata ndigit bits at *
    omega
  have hy : Accepts (base d) (bits d) id := by
    intro j hj
    simp only [id]
    unfold base inp ndata ndigit bits at *
    omega
  have hs : sel d < base d := by unfold sel base inp ndigit; omega
  have hz : Accepts (offset d) (d+1) (fun j => ndata d+j) := by
    intro j hj
    change ndata d+j < offset d
    unfold offset base inp ndigit
    omega
  exact concat_safe (firstPair_safe _)
    (concat_safe (move_safe hx hy hs)
      (cut_safe (n:=offset d) (Nat.le_add_right (base d) _) le_rfl hz (moved_before _ _)))

theorem cut_eq {d : ℕ} (x : W d) (hx : |val x| ≤ 1) (y : BitVec (d+1)) :
    decide (y.toNat < DiscreteGaussianArithmetic.cut d (val x)) = DyadicSign.pass x y := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,DyadicSign.test x hx,
    DiscreteGaussianArithmetic.compare_iff le_rfl, DiscreteGaussianArithmetic.offset_value le_rfl,
    Nat.sub_self, BitVec.toInt_sshiftRight]
  simp only [Int.shiftRight_zero]
  omega

theorem select_bound {d : ℕ} (z : C d) (hz : ‖cv z‖ ≤ 1) (b : Bool) :
    |val (DyadicSign.choose z b)| ≤ 1 := by
  cases b
  · exact (Complex.abs_re_le_norm (cv z)).trans hz
  · exact (Complex.abs_im_le_norm (cv z)).trans hz

theorem read (d : ℕ) (z : C d) (hz : ‖cv z‖ ≤ 1) (r : DyadicSign.R d)
    (v : ℕ → Bool)
    (hv : ∀ i : Fin (inp d), v i.val = join (encode z) (digit r) i)
    (hr : Runs (inp d) (count d) (rows d) v) :
    v (result d) = DyadicSign.predicate (z,r) := by
  have he : encode z = join (code z.1) (code z.2) := DyadicFlag.code_pair _ _
  have hd : digit r = join (code r.1) (code r.2) := DyadicFlag.code_pair _ _
  have hx : Stores v id z.1 := by
    rw [stores_code]
    intro i
    exact (hv (left _ _ (left _ _ i))).trans (by rw [join_left,he]; exact join_left (code z.1) (code z.2) i)
  have hy : Stores v (fun j => bits d+j) z.2 := by
    rw [stores_code]
    intro i
    exact (hv (left _ _ (right (bits d) (bits d) i))).trans (by rw [he]; exact (join_left (join (code z.1) (code z.2)) (digit r) (right _ _ i)).trans (join_right (code z.1) (code z.2) i))
  have hs : v (sel d) = r.2 := by
    have h := hv (right (ndata d) (ndigit d) (right (d+1) 1 0))
    rw [join_right,hd] at h
    exact h.trans (join_right (code r.1) (code r.2) 0)
  have hj : Stores v (fun j => ndata d+j) r.1 := by
    rw [stores_code]
    intro i
    exact (hv (right (ndata d) (ndigit d) (left (d+1) 1 i))).trans (by rw [join_right,hd]; exact join_left (code r.1) (code r.2) i)
  obtain ⟨ha,hb⟩ := concat_run hr
  obtain ⟨hm,hc⟩ := concat_run hb
  have chosen : Stores v (moved (base d)) (DyadicSign.choose z r.2) := by
    have h := move_stores hm hy hx
    rw [hs] at h
    exact h
  exact (cut_run (firstPair_run ha) le_rfl hj chosen hc).trans
    (cut_eq _ (select_bound z hz r.2) r.1)

end Dyad
end FourierSchur.SmallUniform

end
end

-- Main Dyadic Program
section

/-! # Uniform exact dyadic amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits A2TM
open NandCompiler (ket zeros join left right join_left join_right)
open SmallEraseTM (parameters)
open ElementaryFixed (C W cv val)
open BitCircuit (code width)
open DyadicFlag (ndata ndigit total encode digit marks marked)
open FlagFourier (state)
open DiscreteGaussianPrint (cutRows cutCount cutFlag cut_before cut_safe cut_run cutRows_fast cutFlag_fast cutCount_fast cutWidth_fast)

namespace Dyad

def mem (d : ℕ) := count d + 1

theorem windows (d : ℕ) :
    Windows (total d (mem d)) 0 (inp d) (inp d) 1 (inp d+1) (count d) := by
  unfold total FlagFourier.width inp mem ndigit
  exact ⟨by omega,Or.inl (by omega),by omega,le_rfl,by omega,by omega⟩

theorem output (d : ℕ) : Accepts (inp d+count d) 1 (fun _ => result d) :=
  fun _ _ => ready d

def prog (d : ℕ) : Circuit (total d (mem d)) :=
  windowEmit (windows d) (safe d) (output d)

theorem prog_bound (d : ℕ) : (prog d).length ≤ 12*count d+1 :=
  (window_cost (windows d) (safe d) (output d)).2

theorem prog_run (d : ℕ) (z : C d) (hz : ‖cv z‖ ≤ 1) (r : DyadicSign.R d) :
    run (prog d) (ket (state (encode z) (digit r) (zeros 1) (zeros (mem d)))) =
      ket (marked z r (mem d)) := by
  let x := join (encode z) (digit r)
  let input := join (join x (zeros 1)) (zeros (mem d))
  have hin (i : Fin (inp d)) : observe input i.val = x i := by
    exact (observe_at input (left (inp d+1) (mem d) (left (inp d) 1 i))).trans
      ((join_left (join x (zeros 1)) _ _).trans (join_left x (zeros 1) i))
  have hf : observe input (inp d) = false := by
    exact (observe_at input (left (inp d+1) (mem d) (right (inp d) 1 0))).trans
      ((join_left (join x (zeros 1)) _ _).trans (join_right x (zeros 1) 0))
  have hz₀ (i : Fin (mem d)) : observe input (inp d+1+i.val) = false :=
    (observe_at input (right (inp d+1) (mem d) i)).trans
      (join_right (join x (zeros 1)) (zeros (mem d)) i)
  have blank : Blank (observe input) (inp d+1) (count d) :=
    fun i hi => hz₀ ⟨i,hi.trans_le (Nat.le_succ _)⟩
  obtain ⟨v,y,hv,hr,he,flag,keep⟩ :=
    window_run (windows d) (safe d) (output d) input blank
  have hinput (i : Fin (inp d)) : v i.val = x i := by
    rw [hv _ i.isLt,Nat.zero_add,hin]
  have hm := read d z hz r v hinput hr
  have hres : observe y (inp d) = DyadicSign.predicate (z,r) := by
    simpa only [Nat.add_zero,hf,hm,Bool.false_xor] using flag 0 (by decide)
  refine he.trans (congrArg ket ?_)
  change y = join (join x (fun _ : Fin 1 => DyadicSign.predicate (z,r))) (zeros (mem d))
  apply NandCompiler.bits_ext
  · intro i
    rw [join_left]
    obtain ⟨j,rfl⟩ := (Control.flat (inp d) 1).surjective i
    cases j with
    | inl j =>
      change Fin (ndata d + ndigit d) at j
      change y (left _ _ (left _ _ j)) = join x _ (left _ _ j)
      rw [join_left]
      exact (observe_at y (left _ _ (left _ _ j))).symm.trans
        ((keep j.val (Or.inl j.isLt)).trans (hin j))
    | inr j =>
      change y (left _ _ (right _ _ j)) = join x _ (right _ _ j)
      rw [join_right,Subsingleton.elim j 0]
      exact (observe_at y (left (inp d+1) (mem d) (right (inp d) 1 0))).symm.trans hres
  · intro i
    rw [join_right]
    exact (observe_at y (right (inp d+1) (mem d) i)).symm.trans
      ((keep _ (Or.inr (Nat.le_add_right _ _))).trans (hz₀ i))

variable {f : ℕ → ℕ}

theorem data_fast (h : Small f) : Fast (fun q => ndata (f q)) :=
  nplus (cutWidth_fast h) (cutWidth_fast h)

theorem digit_fast (h : Small f) : Fast (fun q => ndigit (f q)) :=
  nplus (nplus h.binary (fast_const 1)) (fast_const 1)

theorem inp_fast (h : Small f) : Fast (fun q => inp (f q)) :=
  nplus (data_fast h) (digit_fast h)

theorem sel_fast (h : Small f) : Fast (fun q => sel (f q)) :=
  nplus (data_fast h) (nplus h.binary (fast_const 1))

theorem base_fast (h : Small f) : Fast (fun q => base (f q)) :=
  nplus (inp_fast h) (fast_const 2)

theorem offset_fast (h : Small f) : Fast (fun q => offset (f q)) :=
  nplus (base_fast h) (nprod (fast_const 4) (cutWidth_fast h))

theorem count_fast (h : Small f) : Fast (fun q => count (f q)) :=
  nplus (fast_const 2) (nplus (nprod (fast_const 4) (cutWidth_fast h)) (cutCount_fast h))

theorem mem_fast (h : Small f) : Fast (fun q => mem (f q)) :=
  nplus (count_fast h) (fast_const 1)

theorem rows_fast (h : Small f) : TableRows (fun q => rows (f q)) := by
  have hw := cutWidth_fast h
  have hb := base_fast h
  have hm : TableRows (fun q => moveRows (base (f q)) (sel (f q))
      (fun j => bits (f q)+j) id) :=
    fun {_} hi => move_fast hb (sel_fast h) (fun {_} hj => nplus hw hj) (fun {_} hj => hj) hi
  have hc : TableRows (fun q => cutRows (offset (f q)) (inp (f q)) (f q) (f q)
      (fun j => ndata (f q)+j) (moved (base (f q)))) :=
    cutRows_fast (offset_fast h) (inp_fast h) h h
      (Y:=fun q j => ndata (f q)+j) (H:=fun q => moved (base (f q)))
      (fun {_} hj => nplus (data_fast h) hj) (fun {_} hj => moved_fast hb hj)
  exact fun {_} hi => concat_fast (fast_const 2) firstPair_fast
    (fun {_} hj => concat_fast (nprod (fast_const 4) hw) hm hc hj) hi

theorem total_fast (h : Small f) : Fast (fun q => total (f q) (mem (f q))) :=
  nplus (nplus (inp_fast h) (fast_const 1)) (mem_fast h)

theorem prog_print (h : Small f) :
    Uniform parameters (fun q => total (f q) (mem (f q))) (fun q => prog (f q)) := by
  have hn := inp_fast h
  exact window_print (R:=fun q => rows (f q)) (O:=fun q _ => result (f q))
    (total_fast h) (fast_const 0) hn hn (fast_const 1)
    (nplus hn (fast_const 1)) (count_fast h)
    (rows_fast (h.comp TMPair.unpair.fst) TMPair.unpair.snd)
    ((cutFlag_fast (offset_fast h) h).comp TMPair.unpair.fst)
    (fun q => windows (f q)) (fun q => safe (f q)) (fun q => output (f q))

end Dyad
end FourierSchur.SmallUniform

end
end

-- Main Dag Flip
section

/-! Uniform shared sign conversion for both sampled grid coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Control
open SmallEraseTM (parameters)
open MPSCoordinates MPSControl
open Grid GridWindow GridGaussian OccupationPreparation OccupationSigned
open GridFlagAux (turn pack_turn pack_surj)
open Toffoli (flipAt)
open ExactThree (ket ket_inner)

def mgLast {p : ℕ} (hp : 0 < p) : Fin p := ⟨p-1,by omega⟩

def mgFlip (p : ℕ) : Circuit (p+p) :=
  if hp : 0<p then
    place (turn (flat p p)) [bitNot (mgLast hp)] ++ place (flat p p) [bitNot (mgLast hp)]
  else []

theorem mgFlip_length (p : ℕ) : (mgFlip p).length ≤ 2 := by
  unfold mgFlip
  split
  · rw [List.length_append,place_length,place_length]
    exact le_rfl
  exact Nat.zero_le _

theorem mgNot_apply {p : ℕ} (i : Fin p) (ψ : Space p) (x : Bits p) :
    run [bitNot i] ψ x = ψ (flipAt i x) := by
  have h := (run [bitNot i]).inner_map_map (ket (flipAt i x)) ψ
  have hw : run [bitNot i] (ket (flipAt i x)) = ket x := by
    change run [bitNot i] (NandCompiler.ket _) = NandCompiler.ket _
    rw [not_run,Toffoli.flip_twice]
  rw [hw,ket_inner,ket_inner] at h
  exact h

theorem mgFlip_run (p : ℕ) (hp : 0<p) (u : ℕ) :
    run (mgFlip p) (plane p (planeSample u (2^p/2) (spacing (2^p)))) = signedState p u := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let e := flat (p+1) (p+1)
  let i := Fin.last p
  rw [mgFlip,dif_pos hp,show mgLast hp = i from rfl]
  apply PiLp.ext
  intro v
  obtain ⟨y,x,rfl⟩ := pack_surj e v
  rw [run_append,← split_pack e,place_run,mgNot_apply,split_pack e,← pack_turn e (flipAt i x) y]
  rw [← split_pack (turn e),place_run,mgNot_apply,split_pack (turn e),pack_turn]
  unfold e i
  rw [plane_at,tensor_eq _ _ _ _ (spacing_pos _),signed_index,signed_index,signed_at]

theorem mgFlip_print {P : ℕ → ℕ} (hp : Fast P) (h : ∀ i, 0 < P i) :
    Uniform parameters (fun i => P i+P i) (fun i => mgFlip (P i)) := by
  have hf := uniform_not (i:=fun q => mgLast (h q)) hp
    (EffectiveLibraryBinary.nat_sub.comp (hp.pair (fast_const 1)))
  simp only [mgFlip,dif_pos (h _)]
  exact TMAdjoint.uniform_append (OriginalAlphabet.RowMove.beside_uniform hp hp hf)
    (SmallEraseTM.uniform_flat hf P (OriginalAlphabet.GridPrinter.fadd hp hp))

end FourierSchur.SmallUniform

end
end

-- Main Dyadic Oracle
section

/-! # Uniform exact dyadic amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits A2TM
open NandCompiler (ket zeros join left right join_left join_right)
open SmallEraseTM (parameters)
open ElementaryFixed (C W cv val)
open BitCircuit (code width)
open DyadicFlag (ndata ndigit total encode digit marks marked)
open FlagFourier (state)
open DiscreteGaussianPrint (cutRows cutCount cutFlag cut_before cut_safe cut_run cutRows_fast cutFlag_fast cutCount_fast cutWidth_fast)

namespace Dyad
open SmallEraseTM
open SmallReflectionTM (localSign marker_numerators)
open DyadicFlag (signGate flagWire selector)
open DigitalPulse.Edge.Series.Tests (uniformI)
variable {n p : ℕ} {f : ℕ → ℕ}

def flipGate (i : Fin n) := signGate i false (-1) (by simp)

theorem flip_record (i : Fin n) (A : Numerators 1) (h : Accurate (localSign false) A p) :
    Describes p (flipGate i) (recordOne i.val A) := by
  have hw : TMParse.wire (flipGate i) 0 = i.val := by
    change (BinaryQFT.localLayout (BinaryQFT.oneWire i) (.inl 0)).val = _
    rw [BinaryQFT.layout_active]
    rfl
  refine ⟨A,h,?_⟩
  rw [TMMatrix.record_eq (flipGate i) A,(TMParse.one_heading (flipGate i) rfl).1,hw]
  rfl

theorem flip_uniform {N : ℕ → ℕ} {i : ∀ q, Fin (N q)} (hn : Fast N)
    (hi : Fast (fun q => (i q).val)) :
    Uniform parameters N (fun q => [flipGate (i q)]) := by
  obtain ⟨A,hA,he⟩ := marker_numerators false
  have hp := fast_id (α:=ℕ × Ix)
  exact uniform_single _ hn (fun x => recordOne (i x.1).val (A x.2))
    (fast_recordOne (hi.comp hp.fst) (hA.comp hp.snd))
    (fun t p => flip_record _ (A ⟨p⟩) (he ⟨p⟩))

theorem marks_print (h : Small f) :
    Uniform parameters (fun q => total (f q) (mem (f q))) (fun q => marks (f q) (mem (f q))) := by
  have hw := total_fast h
  have ha : Fast (fun q => (flagWire (f q) (mem (f q))).val) := inp_fast h
  have hb : Fast (fun q => (selector (f q) (mem (f q))).val) := sel_fast h
  exact TMAdjoint.uniform_append
    (flip_uniform (i:=fun q => flagWire (f q) (mem (f q))) hw ha)
    (uniformI (i:=fun q => selector (f q) (mem (f q))) hw hb)

def oracle (d : ℕ) := prog d ++ marks d (mem d) ++ dagger (prog d)

theorem oracle_print (h : Small f) :
    Uniform parameters (fun q => total (f q) (mem (f q))) (fun q => oracle (f q)) :=
  TMAdjoint.uniform_append (TMAdjoint.uniform_append (prog_print h) (marks_print h))
    (TMAdjoint.uniform_dagger (prog_print h))

theorem oracle_bound (d : ℕ) : (oracle d).length ≤ 24*count d+4 := by
  rw [oracle,List.length_append,List.length_append,dagger_cost,
    show (marks d (mem d)).length = 2 from rfl]
  have h := prog_bound d
  omega

theorem oracle_run (d : ℕ) (z : C d) (hz : ‖cv z‖ ≤ 1) (j : Bits (ndigit d)) :
    let s := state (encode z) j (zeros 1) (zeros (mem d))
    run (oracle d) (ket s) = DyadicFlag.scalePhase z j • ket s := by
  obtain ⟨r,rfl⟩ := (DyadicFlag.digitEquiv d).surjective j
  rw [DyadicFlag.scalePhase,Equiv.symm_apply_apply]
  intro s
  have he : run (prog d) (ket s) = ket (marked z r (mem d)) := prog_run d z hz r
  rw [oracle,run_append,run_append,he,DyadicFlag.mark_action,map_smul,← he,run_dagger,
    LinearIsometryEquiv.symm_apply_apply]

theorem lift_print {B : ∀ q, Circuit (ndigit (f q))} (h : Small f)
    (hb : Uniform parameters (fun q => ndigit (f q)) B) :
    Uniform parameters (fun q => total (f q) (mem (f q)))
      (fun q => FlagFourier.lift (ndata (f q)) (mem (f q)) (B q)) :=
  uniform_flat (uniform_flat (carry_uniform hb (data_fast h)) (fun _ => 1)
    (nplus (inp_fast h) (fast_const 1))) (fun q => mem (f q)) (total_fast h)

def machine (d : ℕ) :=
  FlagFourier.sandwich (n:=ndata d) (k:=ndigit d) (u:=mem d) (oracle d)

theorem machine_print (h : Small f) :
    Uniform parameters (fun q => total (f q) (mem (f q))) (fun q => machine (f q)) := by
  have ht := uniform_reindex uniform_binary (digit_fast h)
  exact TMAdjoint.uniform_append
    (TMAdjoint.uniform_append (lift_print h ht) (oracle_print h))
    (lift_print h (TMAdjoint.uniform_dagger ht))

end Dyad
end FourierSchur.SmallUniform

end
end
