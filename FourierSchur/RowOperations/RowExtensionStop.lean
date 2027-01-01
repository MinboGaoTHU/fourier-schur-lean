import FourierSchur.RowOperations.RowRecursionPrintJoin
import FourierSchur.RowOperations.RowHalvingPaidAssembly
import FourierSchur.Uniformity.Program
import FourierSchur.RowOperations.RowRecursionSplitLength
import FourierSchur.Recursion.RecursionNodeBatch
import FourierSchur.PulseGeneration.Flag
import FourierSchur.Interactions.WindowMarks
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.Interactions.LinkPlan
import FourierSchur.Recursion.RecursionNodeTreeCost

-- Row Extension Stop
section

/-! A physical cut in the extension circuit just after testing overflow.
The suffix preserves every overflow vector at this cut, including
coherent, unnormalised vectors. The adjoint restores the same vector. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowExtension
open Model NandCompiler Control ShuffleLift QueryPhysical RowRecursionLedger
open RowRecursion (flagged region ideal liftWords Upper branchBits rawBits)
open RowCut (Words)
open AppendInsert (Source)
variable {M r d h w v n m : ℕ} {t G P δ ε : ℝ} {lib : Library}
  {l l₁ l₂ : List ℕ} {hd : 1 ≤ d}

def Cut (lib : Library) (M r d : ℕ) (hd : 1 ≤ d) (l₁ l : List ℕ)
    {N : ℕ} (c : Circuit N) (j : ℕ) : Prop :=
  ∃ p u : Circuit N, ∃ i k : ℕ, ∃ l₂,
    c = p++u ∧ j = i+k ∧ l = l₁++l₂ ∧
    Billed (Extended lib) p i l₁ ∧ Billed (Extended (Under lib)) u k l₂ ∧
    Billed (Extended (Under lib)) (dagger u) k l₂.reverse ∧
    ∃ K : ℕ, ∃ hx : region M d ≤ K, ∃ hK : K+1 ≤ N, ∃ hp : flagged M d ≤ N,
      ∀ z : Words (Upper M r d),
        let a := ReachPad hp (liftWords (fun i => branchBits hd i true) z)
        let b := ReachPad hK (slot (flat K 1) (fun _ => true) (ReachPad hx (liftWords (rawBits hd) z)))
        run u a = b ∧ run (dagger u) b = a

def WithCut (lib : Library) (hd : 1 ≤ d)
    (x : Words (Source M r d h w) → Space n) (y : Words (Source M r d h w) → Space m)
    (G δ : ℝ) (l₁ l : List ℕ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, ∃ j : ℕ,
    (j:ℝ) ≤ G ∧ Billed (Extended (Under lib)) c j l ∧ Cut lib M r d hd l₁ l c j ∧
    ∀ ψ, ‖run c (ReachPad hn (x ψ)) - ReachPad hm (y ψ)‖ ≤ δ * ‖ψ‖

theorem splice {x : Words (Source M r d h w) → Space n}
    {y : Words (Source M r d h w) → Space m}
    (s : Step lib (fun ψ => ‖ψ‖) x (ideal hd t v) G δ l₁)
    (q : Guarded (Under lib) hd t v y P ε l₂) :
    WithCut lib hd x y (G+P) (δ+ε) l₁ (l₁++l₂) := by
  obtain ⟨N,hx,hy,c,g,hc,hb,he⟩ := s
  obtain ⟨K,hq,hz,a,f,ha,hd',hf,stop⟩ := q
  have hp : flagged M d ≤ K+1 := by unfold flagged; unfold region at hq; omega
  have hz' : m ≤ K+1 := hz.trans (Nat.le_add_right K 1)
  have hN : N ≤ max N (K+1) := le_max_left _ _
  have hK : K+1 ≤ max N (K+1) := le_max_right _ _
  obtain ⟨p,_,hb₁,ep⟩ := hb.pad hN
  obtain ⟨u,_,hb₂,eu⟩ := hd'.pad hK
  refine ⟨max N (K+1),hx.trans hN,hz'.trans hK,p++u,g+f,
    by rw [Nat.cast_add]; exact add_le_add hc ha,.seq (plain_bill hb₁) hb₂,
    ⟨p,u,g,f,l₂,rfl,rfl,rfl,hb₁,hb₂,hb₂.dagger,K,hq,hK,hp.trans hK,?_⟩,?_⟩
  · intro z
    dsimp only
    have hstop := congrArg (ReachPad hK) (stop z)
    rw [← eu,ReachPad_comp hp hK] at hstop
    exact ⟨hstop,by rw [run_dagger,← hstop,LinearIsometryEquiv.symm_apply_apply]⟩
  · intro ψ
    rw [run_append,add_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (run u (ReachPad (hy.trans hN) (ideal hd t v ψ))) _).trans
      (add_le_add ?_ ?_)
    · rw [← map_sub,(run u).norm_map,← ReachPad_comp hx hN,ep,← ReachPad_comp hy hN,
        ← map_sub,LinearIsometry.norm_map]
      exact he ψ
    · rw [← ReachPad_comp hp hK,eu,← ReachPad_comp hz' hK,← map_sub,LinearIsometry.norm_map]
      exact hf ψ

open RowRecursion (entry entry_norm exit_norm grouped)
open RowHalvingScale (Extend)
open RectShift (front)

def Stopped (lib : Library) (M r d h w : ℕ)
    (hu : 1 ≤ r+d) (hs : 1 ≤ r+(d+h)) (hd : 1 ≤ d) (G δ : ℝ) (l₁ l : List ℕ) : Prop :=
  let x := fun q : Source M r d h w => front (AppendPort.lower r d h q)
    (RectEncoder.output hu (AppendPort.label (AppendInsert.restrict r d h q)))
  let y := fun q : Source M r d h w => RectEncoder.output hs (AppendPort.label q)
  ∃ N, ∃ hn : _ ≤ N, ∃ hm : _ ≤ N, ∃ c : Circuit N, ∃ j : ℕ, (j:ℝ) ≤ G ∧
    Billed (Extended (Under lib)) c j l ∧ Billed (Extended (Under lib)) (dagger c) j l.reverse ∧
    Cut lib M r d hd l₁ l c j ∧
    ∀ {I : Type} [Fintype I] (f : I → Source M r d h w) (a : I → ℂ),
      let p := ∑ i, a i • x (f i)
      let q := ∑ i, a i • y (f i)
      ‖p‖ = ‖q‖ ∧
      ‖run c (ReachPad hn p) - ReachPad hm q‖ ≤ δ*‖p‖ ∧
      ‖run (dagger c) (ReachPad hm q) - ReachPad hn p‖ ≤ δ*‖q‖

theorem stop {hu : 1 ≤ r+d} {hs : 1 ≤ r+(d+h)}
    (hd : 2 ≤ d) (hsize : r+(d+h) ≤ 2*M)
    (he : WithCut lib (by omega : 1 ≤ d) (entry hu)
      (fun ψ : Words (Source M r d h w) => ∑ x, ψ x • RectEncoder.output hs (AppendPort.label x))
      G δ l₁ l) (hδ : δ ≤ ε) :
    Stopped lib M r d h w hu hs (by omega) G ε l₁ l := by
  let src := fun x : Source M r d h w => front (AppendPort.lower r d h x)
    (RectEncoder.output hu (AppendPort.label (AppendInsert.restrict r d h x)))
  let dst := fun x : Source M r d h w => RectEncoder.output hs (AppendPort.label x)
  have hi (ψ : Words (Source M r d h w)) : ‖∑ x, ψ x • src x‖ = ‖ψ‖ :=
    entry_norm hd (by omega) ψ
  have ho (ψ : Words (Source M r d h w)) : ‖∑ x, ψ x • dst x‖ = ‖ψ‖ :=
    exit_norm hd hsize ψ
  obtain ⟨N,hx,hy,c,j,hj,hb,hcut,hc⟩ := he
  refine ⟨N,hx,hy,c,j,hj,hb,hb.dagger,hcut,?_⟩
  intro I _ f a
  dsimp only
  rw [← grouped f a src,← grouped f a dst,hi,ho]
  refine ⟨rfl,?_,?_⟩
  · exact (hc _).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))
  · rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
    exact (hc _).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))

theorem Stopped.extend {hu : 1 ≤ r+d} {hs : 1 ≤ r+(d+h)}
    (a : Stopped lib M r d h w hu hs hd G ε l₁ l) :
    Extend (Under lib) M r d h w hu hs G ε l := by
  obtain ⟨N,hx,hy,c,j,hj,hb,_,_,e⟩ := a
  exact ⟨fun f a => (e f a).1,N,hx,hy,c,j,hj,hb,fun f a => (e f a).2.1⟩

end FourierSchur.RowExtension

end
end

-- Permutation Network Guard
section

/-! Algorithm 5.3, final inverse extension. The two supplied Fourier
subcircuits retain their own transcripts. This uses the controlled
suffix, and the two Fourier error budgets are exp(-(A+2)L)/80. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationNetwork
open RowHalvingPaid (Compiled allot nested last weaken)
open RowHalvingScale
open RowRecursionPrice (delta retained boundary width)
open RowRecursionLedger (Fourier triple Encoder)
open RowHalving (loss)
open QueryPhysical (Library)

theorem guarded_end (B : ℝ) (hB : 0 ≤ B) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {A : ℝ}, 0 ≤ A → ∀ {lib : Library} {L M r v J Q F : ℕ}
      {g g' H : ℝ} {l l' : List ℕ} {T : Call → List ℕ},
      ∀ h : Input L M r v, ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
      7 ≤ (L:ℝ) → 840+5*B+(A+1+1) ≤ (L:ℝ) →
      Compiled lib L M r v J Q F H (allot A L) T →
      Fourier lib (rect L M r v) v g (tolerance A L / 80) l →
      Fourier lib (boundary L M r v) v g' (tolerance A L / 80) l' →
      Extend (RowRecursionLedger.Under lib) M (retained L r) (2*delta L r) (delta L r) v
        (by have := (data h).2.2.2.2.2.1; omega)
        (by have := (data h).2.2.2.2.2.1; omega)
        (RowHalvingScale.endPrice L M r v (fun _ => Q) g g' K C e c) (loss (A+1) L) (nested L M r v T l l') := by
  obtain ⟨K,e,hE⟩ := RowRecursionLedger.rectangle_uniform B hB
  obtain ⟨C,c,hT⟩ := RowRecursionLedger.Stage.assemble B hB
  refine ⟨K,C,e,c,?_⟩
  intro A hA lib L M r v J Q F g g' H l l' T h ha hl hL hs hf hf'
  obtain ⟨_,_,_,_,_,hd,hq,_,hb⟩ := data h
  obtain ⟨hr,hb',_,hv,hv'⟩ := cut h
  have hm := h.site
  have hu : 8*delta L r ≤ retained L r + 2*delta L r := by omega
  have hp : retained L r + (2*delta L r + delta L r) ≤ 2*M := by omega
  obtain ⟨hd',harea,hcap⟩ := child_fit h
  have he : Encoder lib M (height L r) (width M r v) (le_trans (by decide) hd')
      (3*g+K*(rect L M r v)*(L:ℝ)^e) (tolerance A L) (triple l) := by
    rw [Encoder,hcap]
    exact hE (by linarith : 1 ≤ A+1+1) harea.symm hd' hv (by linarith : 1 ≤ (L:ℝ)) (by linarith)
      ((Nat.cast_le.mpr (areas h).2.2.2.2.2.1).trans (terminal_scale h ha).1) (hf.restrict hv')
  obtain ⟨a,b,d,f⟩ := RowHalvingPaid.terminal h hs
  have hc : CutWidth.cutoff M (retained L r + 2*delta L r) v = width M r v := by rw [hr]; rfl
  let p := last L M r v T
  let w' := width M r v
  have hη : 0 ≤ tolerance A L := (Real.exp_pos _).le
  have use := hT (by linarith : 1 ≤ A+1) (lib:=lib) (r:=retained L r) (h:=delta L r) (w:=v) (g:=g')
    (G₁:=Q) (G₂:=Q) (G₃:=Q) (G₄:=Q) (η:=tolerance A L)
    (l₁:=p r v false) (l₂:=p (2*delta L r) w' true)
    (l₃:=p (height L r) w' false) (l₄:=p (base L r) v true) (lE:=triple l) (lF:=l')
    (E:=3*g+K*(rect L M r v)*(L:ℝ)^e) hl
    (terminal_scale h ha).1 hL hd hu hp
  dsimp only at use
  rw [hc] at use
  have hδ : allot A L ≤ tolerance A L := by
    unfold allot tolerance
    exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) L])
  have hx := use hv hv' (areas h).2.2.2.2.1
    (weaken (a _) hδ) (weaken (b _) hδ) (weaken (d _) hδ) (weaken (f _) hδ) hη
    he hf'
  exact hx.2 le_rfl

end FourierSchur.PermutationNetwork

end
end

-- Row Recursion Ledger Stage Trace
section

/-! The printed clock/split and comparator gate lists appear at
identified locations in the physical prefix. The same lists, in
reverse order, act on every output superposition. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5700
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionLedger.Stage
open Model NandCompiler BitCircuit
open RowRecursionPrint
open AppendInsert (Source)
open RowCut (Words)
open RowRecursion (rawBits input tested splitPrice region)
open RowRecursionLength (unclocked)
open SmallUniform (widen widen_run widen_length)
variable {M r d h w N : ℕ} {t : ℝ}

theorem transmit (hd : 2 ≤ d) (ht : 0 < t) {x : incoming M r d ≤ N}
    {y : region M d ≤ N} {c : Circuit N}
    (hc : ∀ i : Basis M r d h w, run c (ReachPad x (ket (code (old hd (index i))))) =
      ReachPad y (ket (rawBits (d:=d) (by omega) (index i)))) (ψ : Words (Source M r d h w)) :
    run c (ReachPad x (unclocked (by omega) t ψ)) = ReachPad y (input (by omega) t ψ) := by
  rw [input_eq]
  simp only [unclocked,map_sum,map_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← show (∑ z : Pairs p, weight t p z • ket (code (old hd (index ⟨p,z⟩)))) =
    RowRecursionLength.before (by omega) t p from column hd ht (AppendInsert.key (r+d) p)
      (AppendInsert.restrict r d h p)]
  simp only [map_sum,map_smul,hc]

theorem locations (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M)
    (ht : 0 < t) (h w v : ℕ) :
    ∃ N, ∃ hx : incoming M r d ≤ N, ∃ hp : RowRecursionPrint.Stage.room M ≤ N,
    ∃ ho : room M d ≤ N, ∃ a b : Circuit N,
      let y := (flag_le M d).trans ho
      let c := a ++ widen hp (RowRecursionPrint.Stage.gates hm d) ++ b ++
        widen ho (circuit M d (d*v))
      c.length ≤ splitPrice M ∧ (dagger c).length ≤ splitPrice M ∧
      ∀ ψ : Words (Source M r d h w),
        let x := ReachPad hx (unclocked (by omega) t ψ)
        let z := ReachPad y (tested (by omega) t v ψ)
        run c x = z ∧ run (dagger c) z = x := by
  obtain ⟨P,hx,hp,_,_,a,ha,ea⟩ :=
    (pre hd hn (scan_in M) (split_in M)).reindex (index (h:=h) (w:=w))
  obtain ⟨Q,hq,hy,_,_,b,hb,eb⟩ :=
    (post hd hn (scan_out M) (split_out M)).reindex (index (h:=h) (w:=w))
  simp only [front_code] at ea
  simp only [back_code] at eb
  let N := max (max P Q) (room M d)
  have hP : P ≤ N := le_max_of_le_left (le_max_left _ _)
  have hQ : Q ≤ N := le_max_of_le_left (le_max_right _ _)
  have ho : room M d ≤ N := le_max_right _ _
  have hw : RowRecursionPrint.Stage.room M ≤ N := hp.trans hP
  let u := widen hP a ++ widen hw (RowRecursionPrint.Stage.gates hm d) ++ widen hQ b
  let c := u ++ widen ho (circuit M d (d*v))
  have hg : c.length ≤ splitPrice M := by
    unfold c u
    simp only [List.length_append,widen_length]
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha
      (RowRecursionPrint.Stage.length_le hm d)) hb) (gate_bound M d (d*v)).2).trans (within hm hn)
  have er (i : Basis M r d h w) :
      run u (ReachPad (hx.trans hP) (ket (code (old hd (index i))))) =
        ReachPad (hy.trans hQ) (ket (rawBits (d:=d) (by omega) (index i))) := by
    have e₁ : run (widen hP a) (ReachPad (hx.trans hP) (ket (code (old hd (index i))))) =
        ReachPad hw (ket (RowRecursionPrint.Stage.initial (route i))) := by
      rw [← ReachPad_comp hx hP,widen_run,ea i]
      exact ReachPad_comp hp hP _
    have e₂ : run (widen hQ b) (ReachPad hw (ket (RowRecursionPrint.Stage.final (route i)))) =
        ReachPad (hy.trans hQ) (ket (rawBits (d:=d) (by omega) (index i))) := by
      change run (widen hQ b) (ReachPad (hq.trans hQ) (ket (RowRecursionPrint.Stage.final (route i)))) = _
      rw [← ReachPad_comp hq hQ,widen_run,eb i,ReachPad_comp]
    unfold u
    rw [run_append,run_append,e₁,widen_run,RowRecursionPrint.Stage.action hm hn,e₂]
  refine ⟨N,hx.trans hP,hw,ho,widen hP a,widen hQ b,hg,?_,?_⟩
  · rw [dagger_cost]
    exact hg
  · intro ψ x z
    have e : run c x = z := by
      unfold c x z
      rw [run_append,transmit hd ht er ψ,← ReachPad_comp (raw_le M d) ho,widen_run,run_test,ReachPad_comp]
    refine ⟨e,?_⟩
    change run (dagger c) z = x
    rw [run_dagger,← e,LinearIsometryEquiv.symm_apply_apply]

end FourierSchur.RowRecursionLedger.Stage

end
end

-- Small Uniform Chronology Skip Action
section

/-! # Exact identity on unused lengths and unchanged norm error on the selected length -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (Inputs src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

variable {ha : w≤V} {hn : n≤V} {x y : Space n} {U : Circuit V}

theorem routedTag_skip {j : ℕ} (hu : quiet U) (hj : j≠k)
    (hx : taggedAt ha hn j k x) :
    run (routedTag ha k U) (ReachPad (room_data hn w) x) = ReachPad (room_data hn w) x := by
  rw [routedTag,run_append]
  apply undo_action
  rw [run_append,hx,armed,widen_run,parkCircuit_run hu,decide_eq_false hj]
  rfl

theorem routedTag_apply (hu : quiet U) (hx : taggedAt ha hn k k x) (hy : taggedAt ha hn k k y) :
    ‖run (routedTag ha k U) (ReachPad (room_data hn w) x) - ReachPad (room_data hn w) y‖ =
      ‖run U (ReachPad hn x) - ReachPad hn y‖ := by
  rw [routedTag,run_append,run_dagger,← (run (skipTag ha k)).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,run_append,hx,hy,armed,armed,widen_run,parkCircuit_run hu,
    decide_eq_true rfl]
  change ‖ReachPad (skipRoom V w) (skipSlot V false (run U (ReachPad hn x))) -
    ReachPad (skipRoom V w) (skipSlot V false (ReachPad hn y))‖ = _
  rw [← map_sub,← map_sub,LinearIsometry.norm_map,LinearIsometry.norm_map]

theorem widen_error {c : Circuit m} (h : m≤V) (hx : n≤m) (hn' : n≤V) (x y : Space n) :
    ‖run (widen h c) (ReachPad hn' x) - ReachPad hn' y‖ =
      ‖run c (ReachPad hx x)-ReachPad hx y‖ := by
  rw [← ReachPad_comp hx h,widen_run,← ReachPad_comp hx h,← map_sub,LinearIsometry.norm_map]

theorem poly_nondec {x y : ℕ} (h : x≤y) : SmallCost.poly x ≤ SmallCost.poly y := by
  obtain ⟨P,hP⟩ := SmallCost.polynomial
  rw [← hP,← hP]
  exact SmallCost.eval_mono _ h

theorem allot_nondec (h : k≤n) (D : ℕ) : allot k D ≤ allot n D := by
  have hm : SmallValid.bits k ≤ SmallValid.bits n := Nat.clog_mono_right _ h
  have ht : SmallDigits.precision k D ≤ SmallDigits.precision n D := by
    unfold SmallDigits.precision
    unfold SmallValid.bits at hm
    omega
  exact Nat.mul_le_mul_left _
    (Nat.add_le_add (Nat.mul_le_mul h (Nat.succ_le_succ hm)) (poly_nondec ht))

theorem splitRoom_nondec (h : k≤n) : splitRoom k ≤ splitRoom n := by
  have hm := split_mono h
  have he : registers k ≤ registers n := Nat.succ_le_succ hm
  unfold splitRoom cosetBatch cosetFee sumFee
  gcongr

theorem frameWidth_mono (hk : 2≤k) (h : k≤n) (D : ℕ) :
    frameWidth n (request k D) ≤ frameWidth n (request n D) := by
  have hn := hk.trans h
  have h₁ := (generatedQFT_dyadic hk D).1
  have h₂ := (generatedQFT_dyadic hn D).1
  have hb : peelRoom (request k D) ≤ peelRoom (request n D) := by
    rw [peelRoom,peelRoom,(decode hk D).1,(decode hn D).1]
    exact Nat.add_le_add (coset_size_mono (by omega) h) (splitRoom_nondec h)
  unfold frameWidth frameExtra
  rw [h₁,h₂]
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hb _) (allot_nondec h D)) _

end FourierSchur.SmallUniform

end
end

-- Row Extension Printer Convert
section

/-! Forward and inverse tap lists for both the upper and residual words.
The two maps are inverse on all valid padded words, including the empty word. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursionPrint (bits bits_fast)
open RowRecursionPrint.Split (digitWidth)
open RowRecursionSplit (Coded Rotate source target original small residualLength)
open AppendRoute (Reg)
open NandCompiler (ket)
open scoped Classical
variable {M n r d : ℕ}

def upRule (M n r d : ℕ) :=
  rule M n (2*M+1) le_rfl false r (shift (digitWidth M) (d+1) 0)
    (shift (digitWidth M) 1 r)
def downRule (hn : n ≤ 2*M+1) (r d : ℕ) :=
  rule M (2*M+1) n hn true d (shift (digitWidth M) 0 (d+1))
    (shift (digitWidth M) r 1)

theorem up_run {k : Fin (M+1)} {x : Fin M → Fin n} {y : Reg M}
    (hn : n ≤ 2*M+1) (hu : r+d ≤ 2*M) (h : Coded r d k x y) :
    (upRule M n r d).Maps (packet k x) (packet k y) := by
  have hw : 2*M < 2^digitWidth M := Nat.le_pow_clog (by decide) _
  apply rule_run hn le_rfl (by omega : r ≤ 2*M)
  · intro i hi
    have e := h.live i hi
    simp only [branch,Bool.false_eq_true,if_false,Rotate] at e ⊢
    split
    · rename_i hc
      rw [if_pos hc] at e
      exact shifted (by omega) (by omega)
    · rename_i hc
      rw [if_neg hc] at e
      exact shifted (by omega) (by omega)
  · exact fun i hi => (h.tail i hi).2

theorem down_run {k : Fin (M+1)} {x : Fin M → Fin n} {y : Reg M}
    (hn : n ≤ 2*M+1) (hu : r+d ≤ 2*M) (hl : n ≤ r+d) (h : Coded r d k x y) :
    (downRule hn r d).Maps (packet k y) (packet k x) := by
  have hw : 2*M < 2^digitWidth M := Nat.le_pow_clog (by decide) _
  apply rule_run le_rfl hn (by omega : d ≤ 2*M)
  · intro i hi
    have e := h.live i hi
    simp only [branch,if_true,Rotate] at e ⊢
    have hi' := (x i).isLt
    split
    · exact shifted (by omega) (by split at e <;> omega)
    · exact shifted (by omega) (by split at e <;> omega)
  · exact fun i hi => (h.tail i hi).1

def space (M n : ℕ) := span M n+span M (2*M+1)+amount M+1
def cost (M n : ℕ) := 24*amount M+span M n+2*span M (2*M+1)
theorem first (M n : ℕ) : span M n ≤ space M n := by unfold space; omega
theorem second (M n : ℕ) : span M (2*M+1) ≤ space M n := by unfold space; omega
theorem positive (hm : 1 ≤ M) (n : ℕ) : 0 < span M n :=
  (show 0 < bits M from Nat.clog_pos (by decide) (by omega)).trans_le (Nat.le_add_right _ _)

def converter (hm : 1 ≤ M) (hn : n ≤ 2*M+1) (r d : ℕ) : Circuit (space M n) :=
  wireBridge (upRule M n r d) (downRule hn r d) (positive hm _) (positive hm _)
    (Nat.lt_succ_self _)

theorem silent (hm : 1 ≤ M) (hn : n ≤ 2*M+1) (r d : ℕ) : quiet (converter hm hn r d) :=
  quiet_wireBridge (upRule M n r d) (downRule hn r d) (positive hm _) (positive hm _)
    (Nat.lt_succ_self _)

theorem length (hm : 1 ≤ M) (hn : n ≤ 2*M+1) (r d : ℕ) :
    1 ≤ (converter hm hn r d).length ∧ (converter hm hn r d).length ≤ cost M n :=
  wireBridge_fee (upRule M n r d) (downRule hn r d) (positive hm _) (positive hm _)
    (Nat.lt_succ_self _)

theorem convert (hm : 1 ≤ M) (hn : n ≤ 2*M+1) (hu : r+d ≤ 2*M) (hl : n ≤ r+d)
    {k : Fin (M+1)} {x : Fin M → Fin n} {y : Reg M} (h : Coded r d k x y) :
    let a := ReachPad (first M n) (ket (packet k x))
    let b := ReachPad (second M n) (ket (packet k y))
    let c := converter hm hn r d
    run c a = b ∧ run (dagger c) b = a := by
  intro a b c
  have e : run c a = b := wireBridge_run (positive hm _) (positive hm _)
    (Nat.lt_succ_self _) (first M n) (second M n) (up_run hn hu h) (down_run hn hu hl h)
  exact ⟨e,by rw [run_dagger,← e,LinearIsometryEquiv.symm_apply_apply]⟩

theorem restore (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M)
    (z : RowRecursionSplit.Input M r d) :
    let a := ReachPad (first M (r+d)) (ket (packet z.1 (source hd z).2))
    let b := ReachPad (second M (r+d)) (ket (packet z.1 (original z)))
    let c := converter hm (hn.trans (Nat.le_succ _)) r d
    run c a = b ∧ run (dagger c) b = a :=
  convert hm (hn.trans (Nat.le_succ _)) hn le_rfl (RowRecursionSplit.original_code hd hn z)

theorem residual (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M)
    (z : RowRecursionSplit.Input M r d) :
    let a := ReachPad (first M d) (ket (packet (residualLength z) (target hd z).2.2))
    let b := ReachPad (second M d) (ket (packet (residualLength z) (small z)))
    let c := converter hm (show d ≤ 2*M+1 by omega) 0 d
    run (dagger c) b = a ∧ run c a = b :=
  (convert hm (by omega : d ≤ 2*M+1) (by omega : 0+d ≤ 2*M) (by omega)
    (RowRecursionSplit.small_code hd hn z)).symm

section
variable {L N R D : ℕ → ℕ}

theorem wide_fast (hl : Fast L) : Fast (fun q => 2*L q+1) :=
  nplus (nprod (fast_const 2) hl) (fast_const 1)
theorem space_fast (hl : Fast L) (hn : Fast N) : Fast (fun q => space (L q) (N q)) :=
  nplus (nplus (nplus (span_fast hl hn) (span_fast hl (wide_fast hl)))
    (amount_fast hl)) (fast_const 1)
theorem converter_print (hl : Fast L) (hn : Fast N) (hr : Fast R) (hd : Fast D)
    (h : ∀ q, 1 ≤ L q) (h' : ∀ q, N q ≤ 2*L q+1) :
    Uniform parameters (fun q => space (L q) (N q))
      (fun q => converter (h q) (h' q) (R q) (D q)) := by
  have hz := fast_const (α:=ℕ) (0:ℕ)
  have ho := fast_const (α:=ℕ) (1:ℕ)
  have hs := nplus hd ho
  exact wireBridge_print (span_fast hl hn) (span_fast hl (wide_fast hl))
    (amount_fast hl) (space_fast hl hn)
    (rule_print hl hn (wide_fast hl) false hr (shift_fast hl hs hz)
      (shift_fast hl ho hr) (fun _ => le_rfl))
    (rule_print hl (wide_fast hl) hn true hd (shift_fast hl hz hs)
      (shift_fast hl hr ho) h')
    (fun q => positive (h q) _) (fun q => positive (h q) _) (fun _ => Nat.lt_succ_self _)
end

end FourierSchur.RowExtensionPrinter

end
end

-- Row Encoding Slack
section

/-! Assembly of a single gate sequence, retaining charges through
initialization, serial halving and inverse extension. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowEncoding
open RowHalvingScale
open InitLaunch (Domain)
open InitSchedule (size precision fits)
open InitCapacity (factor)
open HalfPhysical (state)
open RowHalving (permutation charge prefixPrice loss)
open QueryPhysical (Library)
variable {M v u r d B h : ℕ} {A C L g δ : ℝ} {lib : Library} {l : List ℕ}

theorem with_slack (lib : Library) (hu : 2 ≤ u) (hm : u ≤ M) (hb : 16 ≤ B) (hbu : B ≤ u)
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
        g (Real.exp (-((A+1+1)*L)) + loss (A+1) L) l →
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
  have hj' : ((J+1:ℕ):ℝ) ≤ factor A C * L := by
    rw [Nat.cast_succ]
    exact (add_le_add (by exact_mod_cast hb' : (J:ℝ) ≤ b) le_rfl).trans hw
  have extra := HalfParams.total ha hc hl hj'
  rw [Nat.cast_succ] at extra
  have hs : Real.exp (-((A+1+1)*L)) ≤ Real.exp (-(A+1)*L) :=
    Real.exp_le_exp.mpr (by linarith)
  have whole := ((Trace.local_gates lib start).trans hloop).trans endStep
  rw [List.nil_append] at whole
  apply whole.mono le_rfl
  unfold loss
  linarith only [extra,hs,Real.exp_pos (-(A+1)*L)]

end FourierSchur.RowEncoding

namespace FourierSchur.RowEncoding
open RowHalvingPaid (Compiled allot nested last)
open RowHalvingScale
open RowRecursionPrice (delta retained boundary width)
open RowRecursionLedger (Fourier triple Encoder)
open RowHalving (loss)
open QueryPhysical (Library)

theorem linear_end (B : ℝ) (hB : 0 ≤ B) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {A : ℝ}, 0 ≤ A → ∀ {lib : Library} {L M r v J Q F : ℕ}
      {g g' H : ℝ} {l l' : List ℕ} {T : Call → List ℕ},
      ∀ h : Input L M r v, ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
      7 ≤ (L:ℝ) → 840+5*B+(A+1+1) ≤ (L:ℝ) →
      Compiled lib L M r v J Q F H (tolerance A L) T →
      Fourier lib (rect L M r v) v g (tolerance A L / 80) l →
      Fourier lib (boundary L M r v) v g' (tolerance A L / 80) l' →
      Extend lib M (retained L r) (2*delta L r) (delta L r) v
        (by have := (data h).2.2.2.2.2.1; omega)
        (by have := (data h).2.2.2.2.2.1; omega)
        (RowHalvingPaid.endCost L M r v Q g g' K C e c) (tolerance A L + loss (A+1) L) (nested L M r v T l l') ∧
      Extend (RowRecursionLedger.Under lib) M (retained L r) (2*delta L r) (delta L r) v
        (by have := (data h).2.2.2.2.2.1; omega)
        (by have := (data h).2.2.2.2.2.1; omega)
        (endPrice L M r v (fun _ => Q) g g' K C e c) (loss (A+1) L) (nested L M r v T l l') := by
  obtain ⟨K,e,hE⟩ := RowRecursionLedger.rectangle_uniform B hB
  obtain ⟨C,c,hT⟩ := RowRecursionLedger.Stage.assemble B hB
  refine ⟨K,C,e,c,?_⟩
  intro A hA lib L M r v J Q F g g' H l l' T h ha hl hL hs hf hf'
  obtain ⟨_,_,_,_,_,hd,hq,_,hb⟩ := data h
  obtain ⟨hr,hb',_,hv,hv'⟩ := cut h
  have hm := h.site
  have hu : 8*delta L r ≤ retained L r + 2*delta L r := by omega
  have hp : retained L r + (2*delta L r + delta L r) ≤ 2*M := by omega
  obtain ⟨hd',harea,hcap⟩ := child_fit h
  have he : Encoder lib M (height L r) (width M r v) (le_trans (by decide) hd')
      (3*g+K*(rect L M r v)*(L:ℝ)^e) (tolerance A L) (triple l) := by
    rw [Encoder,hcap]
    exact hE (by linarith : 1 ≤ A+1+1) harea.symm hd' hv (by linarith : 1 ≤ (L:ℝ)) (by nlinarith)
      ((Nat.cast_le.mpr (areas h).2.2.2.2.2.1).trans (terminal_scale h ha).1) (hf.restrict hv')
  obtain ⟨a,b,d,f⟩ := RowHalvingPaid.terminal h hs
  have hc : CutWidth.cutoff M (retained L r + 2*delta L r) v = width M r v := by rw [hr]; rfl
  let p := last L M r v T
  let w' := width M r v
  have hη : 0 ≤ tolerance A L := (Real.exp_pos _).le
  have use := hT (by linarith : 1 ≤ A+1) (lib:=lib) (r:=retained L r) (h:=delta L r) (w:=v) (g:=g')
    (G₁:=Q) (G₂:=Q) (G₃:=Q) (G₄:=Q) (η:=tolerance A L)
    (l₁:=p r v false) (l₂:=p (2*delta L r) w' true)
    (l₃:=p (height L r) w' false) (l₄:=p (base L r) v true) (lE:=triple l) (lF:=l')
    (E:=3*g+K*(rect L M r v)*(L:ℝ)^e) hl
    (terminal_scale h ha).1 hL hd hu hp
  dsimp only at use
  rw [hc] at use
  have hx := use hv hv' (areas h).2.2.2.2.1 (a _) (b _) (d _) (f _) hη he hf'
  exact ⟨hx.1,hx.2 le_rfl⟩

end FourierSchur.RowEncoding

namespace FourierSchur.RowEncoding
open RowHalvingScale
open RowHalvingPaid (Compiled upper lower time)
open InitSchedule (size)
open RowHalving (loss)
open QueryPhysical (Library)
open RowRecursionPrice (delta)
variable {L M r v J Q F : ℕ} {A H : ℝ} {lib : Library} {T : Call → List ℕ}

theorem paired (h : Input L M r v)
    (hs : Compiled lib L M r v J Q F H (tolerance A L) T) :
    Receipts lib (RowHalvingPaid.upper L M r v T) (lower L M r v T) M v (L^5)
      (base L r) (A+1) L (fun _ => Q) (fun _ => Q) J
      (le_trans (data h).2.2.1 (Nat.le_add_right ..)) := by
  have he : tolerance A L ≤ loss (A+1) L := by
    unfold tolerance loss
    exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) L])
  intro i hi
  let j := size (base L r) i
  have hj : 2 ≤ j := (data h).2.2.1.trans ((Nat.le_add_right r (delta L r)).trans
    (RowHalving.base_le ..))
  have hh : high M v L j ∈ calls L M r v J :=
    List.mem_append.mpr (Or.inl ((occurrence ..).mpr ⟨i,hi,Or.inl rfl⟩))
  have hl : low M v L j ∈ calls L M r v J :=
    List.mem_append.mpr (Or.inl ((occurrence ..).mpr ⟨i,hi,Or.inr rfl⟩))
  have hp : Real.exp (-Real.pi * HalfParams.shift (L^5) j L) =
      InitDecay.parameter (L^5) j L := by
    rw [HalfParams.shift,InitDecay.parameter]
    congr 1
    ring
  have a := (hs _ hh).2 (by change 1 ≤ 2*j; omega)
  have b := (hs _ hl).2 (by change 1 ≤ j; omega)
  simp only [time,high,low,hp] at a b
  exact ⟨RowHalvingPaid.weaken a he,RowHalvingPaid.weaken b he⟩

end FourierSchur.RowEncoding

/-! Two choices of terminal, including the full overflow control.
The charged controlled bound in the public `bill` remains valid. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.RowEncoding
open QueryPhysical
open RowHalvingScale
open RowHalvingPaid (allot Compiled nested upper lower fullbook)
open RowHalvingPrint (explicitJ explicitJ_eq)
open RowRecursionPrice (boundary)
open RowRecursionLedger (Fourier)
open InitCapacity (factor)
open InitSchedule (size fits precision)

theorem paid_cost_le (L M r v J b Q : ℕ) (A B g g' K C : ℝ) (e c : ℕ)
    (hg : 0 ≤ g) (hg' : 0 ≤ g') :
    RowHalvingPaid.cost L M r v J b Q A B g g' K C e c ≤
      cost L M r v J b A B (fun _ => Q) g g' |K| |C| e c := by
  unfold cost RowHalvingPaid.cost RowHalving.charge
  apply add_le_add le_rfl
  apply add_le_add _ le_rfl
  unfold RowHalvingPaid.endCost endPrice endCost
  dsimp only
  unfold RowRecursion.linearPrice RowRecursion.totalPrice
  apply add_le_add le_rfl
  apply add_le_add le_rfl
  refine le_trans ?_ (le_mul_of_one_le_left ?_ (by norm_num : (1:ℝ) ≤ 22))
  · unfold RowRecursion.suffixPrice
    gcongr
    all_goals exact le_abs_self _
  · unfold RowRecursion.suffixPrice
    positivity

theorem nonneg {lib : Library} {n v : ℕ} {g η : ℝ} {l : List ℕ}
    (hf : Fourier lib n v g η l) : 0 ≤ g := by
  obtain ⟨_,_,_,h,_,_⟩ := hf
  exact le_trans (by positivity) h

def raise (stop : Bool) (lib : Library) : Library :=
  if stop then RowRecursionLedger.Under lib else lib

theorem liftF (stop : Bool) {lib : Library} {m W : ℕ} {g δ : ℝ} {l : List ℕ}
    (h : Fourier lib m W g δ l) : Fourier (raise stop lib) m W g δ l := by
  cases stop
  · exact h
  · obtain ⟨a,c,k,hg,hb,ha⟩ := h
    exact ⟨a,c,k,hg,RowRecursionLedger.plain_bill hb,ha⟩

theorem liftS (stop : Bool) {lib : Library} {M d v : ℕ} {hd : 1 ≤ d} {t g δ : ℝ} {l : List ℕ}
    (h : Shift lib M d v hd t g δ l) : Shift (raise stop lib) M d v hd t g δ l := by
  cases stop
  · exact h
  · obtain ⟨a,b,c,d,k,hk,hb,ha⟩ := h.circuit
    exact ⟨h.iso,a,b,c,d,k,hk,RowRecursionLedger.plain_bill hb,ha⟩

theorem perm_uniform (stop : Bool) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {A : ℕ} {lib : Library} {L M r v : ℕ},
    ∀ h : Input L M r v, ((r*v:ℕ):ℝ) ≤ Real.exp (2*L) →
    16*(factor A 2 + 1) ≤ (L:ℝ) → 850+((A:ℝ)+1+1+1) ≤ (L:ℝ) →
    let J := explicitJ L M r A
    let q := precision A L
    ∃ b : ℕ, (∀ j < J, ¬ fits M q (size (base L r) j)) ∧ fits M q (size (base L r) J) ∧
      J ≤ b ∧ (b:ℝ)+1 ≤ factor A 2 * L ∧ size (base L r) J + M ≤ 2^b ∧
      (calls L M r v J).length = 2*J+4 ∧
      (∀ a ∈ calls L M r v J, Valid M r (scale A 2 L) a) ∧
      ∀ {Q F : ℕ} {H g g' : ℝ} {l l' : List ℕ} {T : Call → List ℕ},
      Compiled lib L M r v J Q F H (tolerance A L) T →
      Fourier lib (rect L M r v) v g (tolerance A L / 80) l →
      Fourier lib (boundary L M r v) v g' (tolerance A L / 80) l' →
      V (raise stop lib) M r v (data h).2.2.1 (cost L M r v J b A 2 (fun _ => Q) g g' K C e c)
        (Real.exp (-(A:ℝ)*L)) (fullbook L M r v J T l l') := by
  obtain ⟨K,C,e,c,hend⟩ := linear_end 2 (by norm_num)
  refine ⟨|K|,|C|,e,c,?_⟩
  intro A lib L M r v h ha hl hL J q
  have hA : 0 ≤ (A:ℝ) := by positivity
  obtain ⟨hpow,hbig,hr,_⟩ := data h
  have hm := (terminal_scale h ha).1
  have hl' : 7 ≤ (L:ℝ) := by linarith
  have h4 : 4 ≤ L := by exact_mod_cast (by linarith : 4 ≤ (L:ℝ))
  obtain ⟨j,b,hmin,hfit,hb,hw,he,_,hphys⟩ := with_slack (raise stop lib) hr h.site
    (by omega : 16 ≤ L^5) hbig hA (by norm_num : (0:ℝ) ≤ 2) hl hm v
  have hj : j = J := explicitJ_eq (by omega) hmin hfit
  subst j
  refine ⟨b,hmin,hfit,hb,hw,he,call_count ..,stage h ha h4 hw he,?_⟩
  intro Q F H g g' l l' T hs hf hf'
  obtain ⟨last,guarded⟩ := hend hA h ha hl' (by linarith) hs hf hf'
  cases stop with
  | false =>
    have hx := hphys (fun _ => Q) (fun _ => Q)
      (RowHalvingPaid.upper L M r v T) (lower L M r v T)
      (RowHalvingPaid.endCost L M r v Q g g' K C e c) (nested L M r v T l l')
      (paired h hs) last
    exact hx.mono (paid_cost_le L M r v J b Q A 2 g g' K C e c (nonneg hf) (nonneg hf')) le_rfl
  | true =>
    have use := RowHalvingPaid.weaken guarded
      (le_add_of_nonneg_left (show 0 ≤ tolerance A L from (Real.exp_pos _).le))
    have hx := hphys (fun _ => Q) (fun _ => Q)
      (RowHalvingPaid.upper L M r v T) (lower L M r v T)
      (endPrice L M r v (fun _ => Q) g g' K C e c) (nested L M r v T l l')
      (paired h (RowHalvingPaid.promote hs)) use
    refine hx.mono ?_ le_rfl
    change cost L M r v J b A 2 (fun _ => Q) g g' K C e c ≤
      cost L M r v J b A 2 (fun _ => Q) g g' |K| |C| e c
    unfold cost RowHalving.charge endPrice endCost
    dsimp only
    unfold RowRecursion.totalPrice RowRecursion.suffixPrice
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self K)
      (show 0 ≤ (rect L M r v:ℝ)*(L:ℝ)^e by positivity),
      mul_le_mul_of_nonneg_right (le_abs_self C)
        (show 0 ≤ (boundary L M r v:ℝ)*(L:ℝ)^c by positivity)]

end FourierSchur.RowEncoding

end
end
end

-- Row Extension Rates
section

/-! Per-occurrence prices for whole subroutines. A key denotes an
actual circuit rather than a tensor dimension. Prefix calls retain
their original price when the suffix is controlled. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.RowExtension
open Model QueryPhysical RowRecursionLedger
variable {lib : Library} {g : ℕ → ℝ} {n j M r d : ℕ} {c : Circuit n}
  {hd : 1 ≤ d} {l s t : List ℕ}

def Fits (lib : Library) (g : ℕ → ℝ) : Prop :=
  ∀ n i c, lib n i c → (c.length:ℝ) ≤ g i

theorem Fits.extended (p : Fits lib g) : Fits (Extended lib) g := by
  intro n i c hc
  induction hc with
  | seed h => exact p _ _ _ h
  | inverse h ih => rw [dagger_cost]; exact ih
  | conjugate h ih => rw [List.length_map]; exact ih
  | layout e h ih => rw [Control.place_length]; exact ih

theorem Fits.under (p : Fits lib g) : Fits (Under lib) (fun i => 22*g i) := by
  intro n i c hc
  cases hc with
  | plain h =>
    have b := p.extended _ _ _ h
    exact b.trans (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans b) (by norm_num))
  | guarded h hD _ =>
    refine le_trans (b:=22*(_ : ℝ)) ?_ (mul_le_mul_of_nonneg_left
      (p.extended _ _ _ h) (by norm_num))
    exact_mod_cast hD

theorem Fits.billed (p : Fits lib g) (b : Billed lib c j l) :
    (c.length:ℝ) ≤ j + (l.map g).sum := by
  induction b with
  | gates c => simp
  | call h => simpa using p _ _ _ h
  | seq h k ih ik =>
    rw [List.length_append,List.map_append,List.sum_append,Nat.cast_add,Nat.cast_add]
    linarith only [ih,ik]

theorem scaled_sum (g : ℕ → ℝ) (t : List ℕ) :
    (t.map (fun i => 22*g i)).sum = 22*(t.map g).sum := by
  induction t with
  | nil => simp
  | cons i l ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,mul_add]

theorem Cut.payment (p : Fits lib g) (h : Cut lib M r d hd s (s++t) c j) :
    (c.length:ℝ) ≤ j + (s.map g).sum + 22*(t.map g).sum := by
  obtain ⟨a,b,i,k,u,rfl,rfl,eq,pa,pb,_⟩ := h
  have eu : t = u := List.append_cancel_left eq
  subst u
  have ha := p.extended.billed pa
  have hb := p.under.extended.billed pb
  rw [scaled_sum] at hb
  rw [List.length_append,Nat.cast_add,Nat.cast_add]
  linarith only [ha,hb]

end FourierSchur.RowExtension

end
end

-- Row Extension Safety
section

/-! Price the clean and controlled extensions at the same rounded
dimensions. The guarded result retains a physical cut after the flag. -/
set_option autoImplicit false
set_option maxHeartbeats 2650000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowExtension
open Model NandCompiler QueryPhysical RowRecursionLedger
open AppendInsert (parameter parameter_gt Source)
open RowHalvingScale (Shift Extend TracedMove)
open RowCut (Words)
open CutWidth (cutoff)
open RowRecursionBoundary (packed decoded)
open RowRecursion (linearPrice totalPrice clean_flag eight_errors packed_norm)

def Decoder (A B C : ℝ) (c : ℕ) : Prop :=
    ∀ {lib : Library} {l lF : List ℕ} {M d v w : ℕ} {L g t G δ : ℝ},
    ∀ hd : 2 ≤ d, 1 ≤ v → v ≤ w →
    1 ≤ L → 840+5*B+(A+1) ≤ L → ((d*v:ℕ):ℝ) ≤ Real.exp (B*L) → 0 ≤ δ →
    Shift lib M d v (by omega) t G δ l →
    Fourier lib (d*v) w g (Real.exp (-((A+1)*L))/80) lF →
    ∀ {r h W : ℕ},
      TracedMove lib (packed (M:=M) (r:=r) (h:=h) (w:=W) (by omega : 1 ≤ d) t v)
        (decoded t v) (G + (RowRecursionBoundary.price M (d*v) d + (3*g+C*(d*v:ℕ)*L^c)))
        (δ + Real.exp (-((A+1)*L))) (l.reverse ++ (triple lF).reverse)

theorem compose {A B C : ℝ} {c : ℕ} (decode : Decoder A B C c) :
    Plan Stopped A B C c := by
  unfold Decoder at decode
  intro lib l₁ l₂ l₃ l₄ lE lF M r Δ h w L g G₁ G₂ G₃ G₄ E η hL hb hA hΔ hu hs t v δ hv hvw hn c₁ c₂ c₃ c₄ hη child hf
  have hl : 1 ≤ L := by linarith
  have hd : 2 ≤ 2*Δ := by omega
  have hr : r+2*Δ ≤ 2*M := by omega
  have ht : 1 < t := parameter_gt hl hΔ
  have ht' := zero_lt_one.trans ht
  have hδ : 0 ≤ δ := (Real.exp_pos _).le
  have he : ((2*Δ*v:ℕ):ℝ) ≤ Real.exp (B*L) := (Nat.cast_le.mpr hn).trans hb
  let wt := fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖
  have f := RowRecursionLedger.Stage.ready hl hb hA hΔ hu hs hδ c₁
  have dm := decode hd hv hvw hl hA he hδ c₂ hf (r:=r) (h:=h) (W:=w)
  have ds : Step lib wt (packed (M:=M) (h:=h) (w:=w) (r:=r) (by omega : 1 ≤ 2*Δ) t v) (decoded t v)
      (G₂ + (RowRecursionBoundary.price M (2*Δ*v) (2*Δ) + (3*g+C*(2*Δ*v:ℕ)*L^c))) (δ+δ) (l₂.reverse ++ (triple lF).reverse) := by
    obtain ⟨N,hx,hy,u,k,hc,hb',e⟩ := dm.circuit
    refine ⟨N,hx,hy,u,k,hc,hb',fun ψ => ?_⟩
    have eq := e (fun _ : Unit => ψ) (fun _ => 1)
    simp only [Fintype.sum_unique,one_smul] at eq
    exact eq.trans (mul_le_mul_of_nonneg_left (packed_norm hd hr ht' v ψ) (add_nonneg hδ hδ))
  have ins := Step.local_gates lib (RowRecursion.Step.of_reach (weight:=wt)
    (RowRecursionInsert.insert hd hs hn ht w))
  have enc := child_step hl hb hA hΔ hu hs w (add_nonneg hη hδ) child c₃
  have last := tail_step (by omega) hs ht' c₄
  have tail := ((ds.trans ins).trans enc).trans last
  constructor
  · have q := f.trans ((Step.local_gates lib (clean_flag (by omega) t v)).trans tail)
    simp only [chain,List.nil_append,List.append_nil,List.append_assoc] at q ⊢
    apply extension_of_step hd hs
    obtain ⟨N,hx,hy,u,k,hc,hb',e⟩ := q
    refine ⟨N,hx,hy,u,k,hc,hb',fun ψ => (e ψ).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    have hy := eight_errors (A:=A) hL
    dsimp only [δ] at *
    linarith only [hy,hδ]
  · intro hε
    have q := splice f (guard_suffix (by omega) tail)
    simp only [chain,List.append_nil,List.append_assoc] at q ⊢
    refine stop hd hs q ?_
    have hy := eight_errors (A:=A) hL
    dsimp only [δ] at *
    linarith only [hy,hε]

abbrev Safe := BothUsing Stopped

theorem physical (A B : ℝ) (ha : 0 < A) : ∃ C : ℝ, ∃ c : ℕ, Safe A B C c := by
  obtain ⟨C,c,decode⟩ := projected_fourier (A+1) B (by linarith)
  refine ⟨C,c,dispatch (compose ?_)⟩
  intro lib l lF M d v w L g t G δ hd hv hvw hl _ he hδ c₂ hf r h W
  exact decode hd hv hvw hl he hδ c₂ hf

theorem safe_uniform (B : ℝ) (hb : 0 ≤ B) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {A : ℝ}, 1 ≤ A → Safe A B C c := by
  obtain ⟨C,c,decode⟩ := projected_uniform B hb
  refine ⟨C,c,?_⟩
  intro A ha
  refine dispatch (compose ?_)
  intro lib l lF M d v w L g t G δ hd hv hvw hl hA he hδ c₂ hf r h W
  exact decode (A:=A+1) (by linarith) hd hv hvw hl (by linarith) he hδ c₂ hf

end FourierSchur.RowExtension

end
end

-- Permutation Network Guarded
section

/-! Controlled terminal assembly including the complete transcripts of both
recursive narrow inputs. Constants are chosen before the accuracy
index and before the program node. The budget retains the factor 22. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationNetwork
open RowHalvingScale
open RowHalvingPaid (printed Compiled Certificate certify guarded_budget allot fullbook
  fullbook_bound nested upper lower promote)
open RowRecursionPrice (boundary)
open RowRecursionLedger (Fourier Under)
open InitCapacity (factor)
open InitSchedule (size)
open InitLaunch (Domain)
open RowHalving (permutation)
open RowHalvingPrint (explicitJ explicitJ_eq callCode_eq decode)
open QueryPhysical (Library)

theorem guarded (B : ℝ) (hB : 0 ≤ B) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {A : ℕ} {lib : Library} {L M r v : ℕ}, ∀ h : Input L M r v,
    ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    16*(factor A B + 1) ≤ (L:ℝ) → 840+5*B+((A:ℝ)+1+1) ≤ (L:ℝ) →
    let J := explicitJ L M r A
    let codes := printed L M r v A
    let b := RowHalvingPrint.initialWidth L M r A
    J ≤ b ∧ (b:ℝ)+1 ≤ factor A B * L ∧ size (base L r) J + M ≤ 2^b ∧
      codes.length = 2*J+4 ∧ codes.map decode = calls L M r v J ∧
      ∀ {Q F Y Z : ℕ} {H U g g' : ℝ} {T : Call → List ℕ} {l l' : List ℕ},
      Compiled lib L M r v J Q F H (allot A L) T →
      Fourier lib (rect L M r v) v g (tolerance A L / 80) l →
      Fourier lib (boundary L M r v) v g' (tolerance A L / 80) l' →
      Bounded Y U l → Bounded Z U l' →
      Certificate (Under lib) (fun x : Domain M r v => InitWires.src x.val) (permutation (data h).2.2.1)
        (guarded_budget M L J Q A B g g' K C e c) (Real.exp (-(A:ℝ)*L))
        ((2*J+4)*F+(3*Y+3*Z)) (max H U) (fullbook L M r v J T l l') := by
  obtain ⟨K,C,e,c,hend⟩ := guarded_end B hB
  refine ⟨K,C,e,c,?_⟩
  intro A lib L M r v h ha hl hL J codes b
  have hA : 0 ≤ (A:ℝ) := by positivity
  obtain ⟨hpow,_,hr,hM,_⟩ := data h
  have hm := (terminal_scale h ha).1
  have hl' : 7 ≤ (L:ℝ) := by linarith
  obtain ⟨_,hfit,hcap,hd,he⟩ := RowHalvingPrint.schedule L M r A (by omega)
  obtain ⟨hw,_⟩ := RowHalvingPrint.bound (A:=A) h ha hB
  have hb : J ≤ b := by
    rw [RowHalvingPrint.initBits_eq] at hcap
    unfold b RowHalvingPrint.initialWidth InitSchedule.bits
    exact hcap.trans (by omega)
  have hcodes : codes.map decode = calls L M r v J := callCode_eq ..
  have hlen : codes.length = 2*J+4 := by rw [← List.length_map (f:=decode),hcodes,call_count]
  refine ⟨hb,hw,he,hlen,hcodes,?_⟩
  intro Q F Y Z H U g g' T l l' hs hf hf' hy hz
  have last := hend hA h ha hl' hL hs hf hf'
  have start := (HalfPhysical.start (v:=v) hM h.site hd he (by linarith : 1 ≤ (L:ℝ))
    hfit).routed.mono (HalfPhysical.price_bound hM hw) le_rfl
  have hloop := packed_loop hM (by unfold base; omega : 2 ≤ base L r)
    (by omega : 1 ≤ L^5) (le_refl (base L r)) he (by linarith : 0 ≤ (A:ℝ)+1) hB
    (by linarith) hm (fun _ => Q) (fun _ => Q)
    (upper L M r v T) (lower L M r v T) (fun _ => [])
    (fun _ _ => regular _ _ _) (RowHalvingPaid.pairs h (promote hs))
  simp only [List.append_nil] at hloop
  have hend' := terminal_trace hr (cut h).1.symm last
  have hj : (J:ℝ) ≤ factor A B * L := (Nat.cast_le.mpr hb).trans (by linarith)
  have hx := (((Trace.local_gates (Under lib) start).trans hloop).trans hend').mono
    le_rfl (HalfParams.total hA hB hl hj)
  rw [List.nil_append] at hx
  have hp := RowHalvingScale.ordinary h ha hb hw he (fun _ => Q) g g' K C e c
  have eq (l : List Call) : (l.map (fun _ => |(Q:ℝ)|)).sum = l.length*(Q:ℝ) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.cast_succ,
        abs_of_nonneg (by positivity : 0 ≤ (Q:ℝ))]
      ring
  rw [eq,call_count] at hp
  exact certify (hx.mono (hp.trans_eq (by unfold guarded_budget; push_cast; ring)) le_rfl)
    (fullbook_bound h hs hy hz)

end FourierSchur.PermutationNetwork

end
end

-- Small Uniform Chronology Skip Block
section

/-! # A real uniform block controlled by the original length field of the packet -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (Inputs src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

abbrev capacityBank (n D : ℕ) := frameWidth n (request n D)
abbrev capacityWidth (n D : ℕ) := skipWidth (capacityBank n D) (bits n)
theorem capPayload (n D : ℕ) : W n ≤ capacityBank n D := roomInput n (request n D)
theorem capLength (n D : ℕ) : bits n ≤ capacityBank n D :=
  (tagSpan n).trans (capPayload n D)
theorem capData (n D : ℕ) : W n ≤ capacityWidth n D :=
  room_data (capPayload n D) (bits n)

def sectorGate (hk : 2≤k) (h : k≤n) (D : ℕ) : Circuit (capacityWidth n D) :=
  routedTag (capLength n D) k (widen (frameWidth_mono hk h D) (packetQFT hk h (request k D)))

theorem capacityBank_fast (hl : Fast l) (hf : Fast f) :
    Fast (fun q => capacityBank (l q) (f q)) :=
  by
    unfold capacityBank
    have hr : Fast (fun q => request (l q) (f q)) := fast_two (f:=request) request_fast hl hf
    exact frameWidth_fast hl hr
theorem capacityWidth_fast (hl : Fast l) (hf : Fast f) :
    Fast (fun q => capacityWidth (l q) (f q)) :=
  skipWidth_fast (capacityBank_fast hl hf) (bits_small.binary.comp hl)

theorem sectorGate_print (hl : Fast l) (he : Fast e) (hf : Fast f)
    (hk : ∀ q, 2≤e q) (h : ∀ q, e q≤l q) :
    Uniform parameters (fun q => capacityWidth (l q) (f q))
      (fun q => sectorGate (hk q) (h q) (f q)) := by
  have hb := capacityBank_fast hl hf
  have hp := packetQFT_print (f:=fun q => request (e q) (f q)) hl he (fast_two (f:=request) request_fast he hf) hk h
  have hu := widen_uniform hp hb (fun q => frameWidth_mono (hk q) (h q) (f q))
  exact routedTag_print hb (bits_small.binary.comp hl) he (fun q => capLength (l q) (f q)) hu

theorem sectorGate_fee (hk : 2≤k) (h : k≤n) (D : ℕ) :
    1 ≤ (sectorGate hk h D).length ∧
    (sectorGate hk h D).length ≤ 2*(12*skipFee (bits n)+1)+
      29*((generatedQFT (request k D)).length+(n+2)*rowCost n) := by
  have := routedTag_fee (capLength n D) k
    (widen (frameWidth_mono hk h D) (packetQFT hk h (request k D)))
  rw [widen_length] at this
  exact ⟨this.1,this.2.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (packetQFT_fee hk h (decode hk D).1)) _)⟩

end FourierSchur.SmallUniform

end
end

-- Row Extension Printer Path
section

/-! One branch of Algorithm 5.2 on the printed row-major registers:
translate, split stably, recover the residual length, decode the letters.
Only the retained mask and the two length fields survive with the data. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowExtensionPrinter.Path
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursionPrint (bits bits_fast)
open RowRecursionSplit (Input source target original small retained residualLength)
open NandCompiler (ket join)
open BitCircuit (code)
open SchurControl (carry)
open RowRecursionPrint
variable {M d r n m N k : ℕ}

def head (M : ℕ) := bits M + Split.span M
def work (M r d : ℕ) := space M (r+d) + (bits M + Split.room M) +
  (head M + Scan.space M 0) + (head M + space M d)
theorem a (M r d : ℕ) : space M (r+d) ≤ work M r d := by unfold work; omega
theorem b (M r d : ℕ) : bits M + Split.room M ≤ work M r d := by unfold work; omega
theorem c (M r d : ℕ) : head M + Scan.space M 0 ≤ work M r d := by unfold work; omega
theorem e (M r d : ℕ) : head M + space M d ≤ work M r d := by unfold work; omega
theorem upper (h : r+d ≤ 2*M) : r+d ≤ 2*M+1 := by omega
theorem lower (h : r+d ≤ 2*M) : d ≤ 2*M+1 := by omega

def gates (hm : 1 ≤ M) (h : r+d ≤ 2*M) : Circuit (work M r d) :=
  widen (a M r d) (converter hm (upper h) r d) ++
    widen (b M r d) (carry (bits M) (Split.gates hm d)) ++
    widen (c M r d) (carry (head M) (Scan.gates hm 0)) ++
    widen (e M r d) (carry (head M) (dagger (converter hm (lower h) 0 d)))

theorem quiet_path (hm : 1 ≤ M) (h : r+d ≤ 2*M) : quiet (gates hm h) :=
  quiet_cat (quiet_cat (quiet_cat (quiet_widen _ (silent hm (upper h) r d))
    (quiet_widen _ (quiet_carry _ (Split.silent hm d))))
    (quiet_widen _ (quiet_carry _ (Scan.silent hm 0))))
    (quiet_widen _ (quiet_carry _ (quiet_dagger (silent hm (lower h) 0 d))))

def gateBound (M r d : ℕ) := cost M (r+d) +
  (24*Split.fee M+Split.span M+2*Split.length M) +
  (24*Scan.size M+Scan.span M 0+2*Scan.full M 0) + cost M d

theorem price (hm : 1 ≤ M) (h : r+d ≤ 2*M) : (gates hm h).length ≤ gateBound M r d := by
  simp only [gates,List.length_append,widen_length,SchurControl.length,dagger_cost]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (length hm (upper h) r d).2
    (Split.cost hm d).2) (Scan.cost hm 0).2) (length hm (lower h) 0 d).2

def input (hd : 2 ≤ d) (z : Input M r d) := packet z.1 (source hd z).2
def label (z : Input M r d) : Bits (head M) := join (code z.1) (Split.word (retained z))
def output (hd : 2 ≤ d) (z : Input M r d) :=
  join (label z) (packet (residualLength z) (target hd z).2.2)

theorem start_run (h : k ≤ N) (f : Circuit k) (hx : n ≤ k) (hy : m ≤ k)
    {x : Bits n} {y : Bits m} (hg : run f (ReachPad hx (ket x)) = ReachPad hy (ket y)) :
    run (widen h f) (basisPad N x) = basisPad N y := by
  rw [basisPad_eq (hx.trans h),basisPad_eq (hy.trans h),← ReachPad_comp hx h,
    ← ReachPad_comp hy h,widen_run,hg]

theorem split_run (hm : 1 ≤ M) (h : r+d ≤ 2*M) (z : Input M r d) :
    run (widen (b M r d) (carry (bits M) (Split.gates hm d)))
      (basisPad (work M r d) (packet z.1 (original z))) =
      basisPad (work M r d) (join (label z) (Split.word (small z))) := by
  have he := (Split.split_word hm (Nat.le_of_lt_succ z.1.isLt) h z.2.2.1 z.2.2.2).1
  exact (carryWiden_run (Split.gates hm d) (b M r d) (Split.word (original z))
    (join (Split.word (retained z)) (Split.word (small z))) (code z.1)
    (Split.left M) (Split.right M) he).trans
    (basisPad_assoc (code z.1) (Split.word (retained z)) (Split.word (small z)) _).symm

theorem clock_run (hm : 1 ≤ M) (h : r+d ≤ 2*M) (z : Input M r d) :
    run (widen (c M r d) (carry (head M) (Scan.gates hm 0)))
      (basisPad (work M r d) (join (label z) (Split.word (small z)))) =
      basisPad (work M r d) (join (label z) (packet (residualLength z) (small z))) := by
  have ha : Split.span M ≤ Scan.space M 0 :=
    (Nat.le_add_right _ _).trans (Scan.left M 0)
  have hb := Nat.add_le_add_left (show Split.span M ≤ Scan.span M 0 from Nat.le_add_right _ _)
    (bits M)
  have hu : bits M+Split.span M ≤ Scan.space M 0 := hb.trans (Scan.right M 0)
  have he := recounted hm (show d ≤ 2*M by omega) z
  rw [basisPad_eq ha,basisPad_eq hu] at he
  exact carryWiden_run (Scan.gates hm 0) (c M r d) _ _ (label z) ha hu he

theorem action (hm : 1 ≤ M) (hd : 2 ≤ d) (h : r+d ≤ 2*M) (z : Input M r d) :
    let x := basisPad (work M r d) (input hd z)
    let y := basisPad (work M r d) (output hd z)
    run (gates hm h) x = y ∧ run (dagger (gates hm h)) y = x := by
  intro x y
  have ha := start_run (a M r d) (converter hm (upper h) r d)
    (first M (r+d)) (second M (r+d)) (restore hm hd h z).1
  have hf : run (gates hm h) x = y := by
    unfold x input gates
    rw [run_append,run_append,run_append,ha,split_run hm h z,clock_run hm h z]
    exact carryWiden_run (dagger (converter hm (lower h) 0 d)) (e M r d) _ _
      (label z) (second M d) (first M d) (residual hm hd h z).1
  exact ⟨hf,by rw [run_dagger,← hf,LinearIsometryEquiv.symm_apply_apply]⟩

section
variable {L R D : ℕ → ℕ}

theorem head_fast (hl : Fast L) : Fast (fun q => head (L q)) :=
  nplus (bits_fast hl) (Split.span_fast hl)
theorem work_fast (hl : Fast L) (hr : Fast R) (hd : Fast D) :
    Fast (fun q => work (L q) (R q) (D q)) :=
  nplus (nplus (nplus (space_fast hl (nplus hr hd)) (nplus (bits_fast hl) (Split.room_fast hl)))
    (nplus (head_fast hl) (Scan.space_fast hl (fast_const 0)))) (nplus (head_fast hl) (space_fast hl hd))

theorem gates_print (hl : Fast L) (hr : Fast R) (hd : Fast D)
    (hm : ∀ q, 1 ≤ L q) (h : ∀ q, R q+D q ≤ 2*L q) :
    Uniform parameters (fun q => work (L q) (R q) (D q)) (fun q => gates (hm q) (h q)) := by
  have hw := work_fast hl hr hd
  have ht := head_fast hl
  have ha := converter_print hl (nplus hr hd) hr hd hm (fun q => upper (h q))
  have he := converter_print hl hd (fast_const 0) hd hm (fun q => lower (h q))
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append (TMAdjoint.uniform_append
    (widen_uniform ha hw (fun _ => a _ _ _))
    (widen_uniform (carry_uniform (Split.gates_print hl hd hm) (bits_fast hl)) hw (fun _ => b _ _ _)))
    (widen_uniform (carry_uniform (Scan.gates_print hl (fast_const 0) hm) ht) hw (fun _ => c _ _ _)))
    (widen_uniform (carry_uniform (TMAdjoint.uniform_dagger he) ht) hw (fun _ => e _ _ _))
end

end FourierSchur.RowExtensionPrinter.Path

end
end

-- Row Extension Calls
section

/-! Record whole calls by address. Addresses 0 and 1 select the child
and the narrow Fourier transform. All larger addresses select a gate
list of the one printed layer family, with its full seven-field key. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowExtension
open Model QueryPhysical InteractionLayerNext RowRecursionPrice RowRecursionLedger
open RowHalvingScale (Shift)
variable {V T : ℕ → Σ n, Circuit n} {lib : Library} {N L M u s w B R n : ℕ}
  {a b : Σ n, Circuit n} {H ε E g : ℝ} {bills : Change → List ℕ}

def select (T : ℕ → Σ n, Circuit n) (a b : Σ n, Circuit n) : ℕ → Σ n, Circuit n
  | 0 => a
  | 1 => b
  | j+2 => T j

def address (T : ℕ → Σ n, Circuit n) (a b : Σ n, Circuit n) : Library :=
  fun n i c => (⟨n,c⟩ : Σ m, Circuit m) = select T a b i

def rate (T : ℕ → Σ n, Circuit n) (E g : ℝ) : ℕ → ℝ
  | 0 => E
  | 1 => g
  | j+2 => (T j).2.length

theorem fits_address (T : ℕ → Σ n, Circuit n) (ha : (a.2.length:ℝ) ≤ E)
    (hb : (b.2.length:ℝ) ≤ g) : Fits (address T a b) (rate T E g) := by
  intro n i c h
  change (⟨n,c⟩ : Σ m, Circuit m) = select T a b i at h
  change (((⟨n,c⟩ : Σ m, Circuit m).2.length):ℝ) ≤ _
  rw [h]
  match i with
  | 0 => exact ha
  | 1 => exact hb
  | _+2 => exact le_rfl

def token (N L M u s w : ℕ) (z : Change) := [Rows.key N L M u s w z + 2]

def start (z : ℕ) := [Rows.index 0 z + 2]

def rest (z : ℕ) := [Rows.index 1 z + 2,1,1,1,0,Rows.index 2 z + 2,Rows.index 3 z + 2]

def itinerary (z : ℕ) := start z ++ rest z

open EffectiveLibraryBits
open SmallUniform (nplus)

abbrev Keys := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

def keys (z : ℕ) : Keys :=
  ((Rows.index 0 z+2,Rows.index 1 z+2),(1,1),(1,0),(Rows.index 2 z+2,Rows.index 3 z+2))

def expandKeys (p : Keys) :=
  [p.1.1,p.1.2,p.2.1.1,p.2.1.2,p.2.2.1.1,p.2.2.1.2,p.2.2.2.1,p.2.2.2.2]

def backwards (z : ℕ) : Keys :=
  ((Rows.index 3 z+2,Rows.index 2 z+2),(0,1),(1,1),(Rows.index 1 z+2,Rows.index 0 z+2))

theorem keys_fast : Fast keys ∧ Fast backwards := by
  have f (i : ℕ) := nplus (Rows.index_fast i) (fast_const 2)
  exact ⟨((f 0).pair (f 1)).pair ((fast_const (1,1)).pair
      ((fast_const (1,0)).pair ((f 2).pair (f 3)))),
    ((f 3).pair (f 2)).pair ((fast_const (0,1)).pair
      ((fast_const (1,1)).pair ((f 1).pair (f 0))))⟩

theorem keys_exact (z : ℕ) :
    expandKeys (keys z) = itinerary z ∧ expandKeys (backwards z) = (itinerary z).reverse :=
  ⟨rfl,rfl⟩

theorem route (N L M u s w : ℕ) :
    fullScript L M u s w (token N L M u s w) [0] [1] =
      itinerary (Rows.pack N L M u s w) := by
  simp only [itinerary,start,rest,Rows.index_eq]
  rfl

theorem Book.tagged (b0 : Book V T lib N L M u s w B R H ε bills) (a b : Σ n, Circuit n) :
    BilledSupply (address T a b) L M u s w (fun _ => 0) ε (token N L M u s w) := by
  intro z hz hd
  have ha := (b0.1 z hz).2 hd
  obtain ⟨hp,ea⟩ := ha
  rw [Rows.cap hz]
  refine ⟨?_,(T (Rows.key N L M u s w z)).1,hp,hp,(T (Rows.key N L M u s w z)).2,0,by simp,?_,?_⟩
  · intro I inst f v
    exact (ea I f v).1
  · exact .call (.seed rfl)
  · intro I inst f v
    exact (ea I f v).2.1

theorem parts {d v : ℕ} (T : ℕ → Σ n, Circuit n) (hd : 1 ≤ d)
    (h : RowRecursionChild.Encoder M d v hd E ε) {η : ℝ}
    (hf : (GateBounds.narrow Main.data n w).has g η) :
    ∃ a b : Σ n, Circuit n, (a.2.length:ℝ) ≤ E ∧ (b.2.length:ℝ) ≤ g ∧
      Encoder (address T a b) M d v hd 0 ε [0] ∧
      Fourier (address T a b) n w 0 η [1] := by
  obtain ⟨K,hx,hy,c,hc,he⟩ := h.circuit
  obtain ⟨p,v,hv,ev⟩ := hf
  exact ⟨⟨K,c⟩,⟨_,v⟩,hc,hv,
    ⟨h.iso,K,hx,hy,c,0,by simp,.call (.seed rfl),he⟩,
    ⟨p,v,0,by simp,.call (.seed rfl),ev⟩⟩

def gatePrice (T : ℕ → Σ n, Circuit n) (N L M u s w : ℕ) :=
  fun z => (Rows.cost T N L M u s w z:ℝ)

theorem plain_total (T : ℕ → Σ n, Circuit n) (N L M u s w : ℕ) (E g C : ℝ) (c : ℕ) :
    linearCost L M u s w (fun _ => 0) 0 0 C c +
      ((itinerary (Rows.pack N L M u s w)).map (rate T E g)).sum =
    linearCost L M u s w (gatePrice T N L M u s w) E g C c := by
  simp only [itinerary,start,rest,Rows.index_eq,Rows.row,List.cons_append,List.nil_append,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,rate,linearCost,RowRecursion.linearPrice,
    RowRecursion.suffixPrice,gatePrice,Rows.cost_eq]
  ring

theorem controlled_total (T : ℕ → Σ n, Circuit n) (N L M u s w : ℕ) (E g C : ℝ) (c : ℕ) :
    cost L M u s w (fun _ => 0) 0 0 C c +
      ((start (Rows.pack N L M u s w)).map (rate T E g)).sum +
      22 * ((rest (Rows.pack N L M u s w)).map (rate T E g)).sum =
    cost L M u s w (gatePrice T N L M u s w) E g C c := by
  simp only [start,rest,Rows.index_eq,Rows.row,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,rate,cost,RowRecursion.totalPrice,RowRecursion.suffixPrice,gatePrice,Rows.cost_eq]
  ring

end FourierSchur.RowExtension

end
end

-- Permutation Network Actual
section

/-! Algorithm 5.3, with the actual T and two specified narrow gate lists
installed as devices. The receipt for each T is indexed by the same call
as the actual instruction, and gives a second, inner bill down to the
matrix library. No requirement of a common bound R over the entire job. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.PermutationNetwork
open Model QueryPhysical InteractionLayerNext
open RowHalvingScale (Input Call Valid Bounded Shift calls rect tolerance overhead)
open RowHalvingPaid (Compiled allot time fullbook guarded_budget)
open RowHalvingPrint (explicitJ)
open RowRecursionPrice (boundary)
open InitCapacity (factor)
open InitLaunch (Domain)
open RowHalving (permutation)
variable {V T : Driver} {lib : Library} {t N₀ N L M r v e A J : ℕ} {B : ℝ}

def address (N L r v : ℕ) (a : Call) := key N (recover L r v a)

/-- Addresses themselves are labels, independent of the physical dimension
estimates. This finite bound is used only to instantiate the bill compiler. -/
theorem slot_bound (f : Call → ℕ) (as : List Call) :
    ∃ F : ℕ, ∃ H : ℝ, ∀ a ∈ as, Bounded F H (slots f a) := by
  induction as with
  | nil => exact ⟨0,0,by simp⟩
  | cons a as ih =>
    obtain ⟨F,H,h⟩ := ih
    refine ⟨max ((f a+2)^2) F,max ((f a+2:ℕ):ℝ) H,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨by simp [slots,squares],by simp [slots]⟩
    · exact ⟨(h b hb).1.trans (le_max_right ..),
        fun k hk => ((h b hb).2 k hk).trans (le_max_right ..)⟩

theorem slot_compiled (x y : Device) {bills : Call → List ℕ}
    (hv : ∀ a ∈ calls L M r v J, Valid M r N a)
    (hd : Real.exp (-(N:ℝ)) ≤ allot A L)
    (hp : ∀ a ∈ calls L M r v J, Paid V T lib t N L M r v e a (bills a)) :
    ∃ F : ℕ, ∃ H : ℝ,
    Compiled (raw (devices T x y)) L M r v J 0 F H (allot A L)
      (slots (address N L r v)) := by
  obtain ⟨F,H,hf⟩ := slot_bound (address N L r v) (calls L M r v J)
  refine ⟨F,H,fun a ha => ⟨hf a ha,?_⟩⟩
  intro hα
  rw [(hv a ha).1]
  obtain ⟨_,hact,_⟩ := hp a ha
  obtain ⟨hfit,he⟩ := (hact hα).mono hd
  let u := actual T N L r v a
  have hdev : raw (devices T x y) u.1 (address N L r v a+2) u.2 := rfl
  refine ⟨?_,u.1,hfit,hfit,u.2,0,by simp,.call (.seed hdev),?_⟩
  · intro I inst f b
    exact (he I f b).1
  · intro I inst f b
    exact (he I f b).2.1

def tape (N L M r v J : ℕ) :=
  fullbook L M r v J (slots (address N L r v)) [0] [1]

/-- The ordinary fee omits T and both children. All are charged at their
actual lengths on the same gate list, with the control factor retained. -/
theorem assemble (hT : Layer61 V T t N₀ e) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K C : ℝ, ∃ i j : ℕ, ∀ {A : ℕ} {lib : Library} {L M r v : ℕ},
    ∀ h : Input L M r v, N₀ ≤ L^2 → ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    16*(factor A B + 1) ≤ (L:ℝ) → 840+5*B+((A:ℝ)+1+1) ≤ (L:ℝ) →
    let N := L^2
    let J := explicitJ L M r A
    (∀ a ∈ calls L M r v J, Ready V lib t N M a) →
    ∃ bills : Call → List ℕ,
      (∀ a ∈ calls L M r v J, Paid V T lib t N L M r v e a (bills a)) ∧
      Compiled lib L M r v J (M*N^e) (M*N^e) (((M:ℝ)/r)*(N:ℝ)^e) (allot A L) bills ∧
      ∀ x y : Device, Child x (rect L M r v) v (tolerance A L / 80) →
        Child y (boundary L M r v) v (tolerance A L / 80) →
        Executed (devices T x y)
          (fun z : Domain M r v => InitWires.src z.val)
          (permutation (RowHalvingScale.data h).2.2.1)
          (overhead L M A B K C i j) (Real.exp (-(A:ℝ)*L))
          (tape N L M r v J) (actualCost T x y (address N L r v) (calls L M r v J)) := by
  obtain ⟨K,C,i,j,hu⟩ := guarded B hB
  refine ⟨K,C,i,j,?_⟩
  intro A lib L M r v h hn ha hb hl N J hi
  obtain ⟨bills,hp,hc⟩ := compile hT hn h ha hB hb hi
  refine ⟨bills,hp,hc,?_⟩
  intro x y hx hy
  obtain ⟨hv,hd⟩ := accuracy h ha hB hb
  obtain ⟨_,_,hs⟩ := slot_compiled x y hv hd hp
  obtain ⟨_,_,_,_,_,run⟩ := hu (lib:=raw (devices T x y)) h ha hb hl
  have hr := run hs (Child.bill (k:=0) (P:=devices T x y) hx)
    (Child.bill (k:=1) (P:=devices T x y) hy)
    (by simp [Bounded,squares] : Bounded 0 1 [0])
    (by simp [Bounded,squares] : Bounded 1 1 [1])
  simp only [guarded_budget,Nat.cast_zero,mul_zero,zero_add] at hr
  exact executed hr (price_exact h J T x y (address N L r v))

end FourierSchur.PermutationNetwork

end
end

-- Small Uniform Chronology Skip Bridge
section

/-! # Padding the selected circuit does not disturb inactive sectors -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (Inputs src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

theorem routedPacket_run (hk : 2≤k) (h : k≤n) (hq : degree q=k)
    (ha : SmallQFT.Action k (work q) (generatedQFT q) δ)
    (hw : frameWidth n q ≤ V) (hv : W n≤V) (hb : bits n≤V) (hp : W n≤skipWidth V (bits n))
    (x : Perm k → ℂ) :
    ‖run (routedTag hb k (widen hw (packetQFT hk h q))) (ReachPad hp (inSum h x)) -
      ReachPad hp (outSum h x)‖ ≤ δ * ‖coef x‖ := by
  have ht := tagged_inSum hv h h x
  have hu := tagged_outSum hv h h x
  have hc := quiet_widen hw (quiet_packetQFT hk h q)
  have he := routedTag_apply hc ht hu
  have hd := widen_error (c:=packetQFT hk h q) hw (roomInput n q) hv (inSum h x) (outSum h x)
  exact (he.trans hd).trans_le (packetQFT_run hk h hq ha x)

theorem routedPacket_skips (hk : 2≤k) (h : k≤n) (hm : m≤n) (hne : m≠k)
    (hw : frameWidth n q ≤ V) (hv : W n≤V) (hb : bits n≤V) (hp : W n≤skipWidth V (bits n))
    (x : Perm m → ℂ) :
    run (routedTag hb k (widen hw (packetQFT hk h q))) (ReachPad hp (inSum hm x)) =
      ReachPad hp (inSum hm x) ∧
    run (routedTag hb k (widen hw (packetQFT hk h q))) (ReachPad hp (outSum hm x)) =
      ReachPad hp (outSum hm x) := by
  have hc := quiet_widen hw (quiet_packetQFT hk h q)
  exact ⟨routedTag_skip hc hne (tagged_inSum hv h hm x),
    routedTag_skip hc hne (tagged_outSum hv h hm x)⟩

end FourierSchur.SmallUniform

end
end

-- Row Extension Printer Stage
section

/-! The three actual disjoint banks. Decode the two compact lengths from
their nonzero digits and restore the original length from the lower path. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowExtensionPrinter.Stage
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursionPrint
open RowRecursionLedger.Stage (Basis index)
open RowRecursionSplit (leftInput rightInput retained source target)
open AppendInsert (Source key record restrict)
open BitCircuit (code)
open NandCompiler (join ket zeros)
open LabelConversion (Packed)
variable {M d r h w : ℕ}
def size (M : ℕ) := bits M + Split.span M + Split.span M
def header (M : ℕ) := size M+bits M+(Split.span M+Split.span M)
def body (M d : ℕ) := M*dim d
def width (M r d : ℕ) := Layout.work (Scan.space M 0) (Path.work M r d)
def gates (hm : 1 ≤ M) (hn : r+d ≤ 2*M) : Circuit (width M r d) :=
  together (Scan.gates hm 0) (together (Path.gates hm hn) (Path.gates hm hn))
theorem silent (hm : 1 ≤ M) (hn : r+d ≤ 2*M) : quiet (gates hm hn) :=
  together_quiet (Scan.silent hm 0) (together_quiet (Path.quiet_path hm hn) (Path.quiet_path hm hn))

theorem fitsIn (M r d : ℕ) : span M (r+d) ≤ Path.work M r d :=
  (first M (r+d)).trans (Path.a M r d)
theorem fitsLow (M : ℕ) : size M+bits M ≤ Scan.space M 0 := by
  apply le_trans _ (Scan.right M 0)
  unfold size Split.span Scan.full Scan.span Scan.width Split.digitWidth
  omega
theorem fitsOut (M r d : ℕ) : bits M+Split.span M+span M d ≤ Path.work M r d :=
  (Nat.add_le_add_left (first M d) (Path.head M)).trans (Path.e M r d)

def lower (x : Source M r d h w) : Bits (size M) :=
  join (join (code x.1) (Split.word (record (key (r+d) x) false)))
    (Split.word (record (key (r+d) x) true))

theorem lower_run (hm : 1 ≤ M) (x : Source M r d h w) :
    run (Scan.gates hm 0) (ket (padBits (Scan.left M 0) (Scan.lower x (zeros 0)))) =
      ket (padBits (fitsLow M) (join (lower x) (code (restrict r d h x).1))) := by
  have he := (Scan.restore hm x (zeros 0)).1.trans
    (basisPad_eq (Scan.right M 0) (join (code x.1) (Scan.lower x (zeros 0)))).symm
  have ht (a : Bits (bits M)) (b c : Bits (Split.span M)) (j : Bits (bits M)) :
      basisPad (Scan.space M 0) (join a (join b (join c (join j (zeros 0))))) =
        basisPad (Scan.space M 0) (join (join (join a b) c) j) := by
    rw [← basisPad_assoc,← basisPad_assoc,← basisPad_assoc,basisPad_trailing]
  exact (congrArg (run (Scan.gates hm 0)) (pad_eq (Scan.left M 0)
      (Scan.lower x (zeros 0)))).trans (he.trans (ht (code x.1) (Split.word (record (key (r+d) x) false))
    (Split.word (record (key (r+d) x) true)) (code (restrict r d h x).1)))

def payload (hd : 2 ≤ d) (z : RowRecursionSplit.Input M r d) : Bits (body M d) :=
  code (⟨(target hd z).2.2⟩ : Packed M (Fin d))
def labels (i : Basis M r d h w) : Bits (header M) :=
  join (join (lower i.1) (code (index i).2.1))
    (join (Split.word (retained (leftInput (index i)))) (Split.word (retained (rightInput (index i)))))
def initial (hd : 2 ≤ d) (i : Basis M r d h w) : Bits (width M r d) :=
  join (padBits (Scan.left M 0) (Scan.lower i.1 (zeros 0)))
    (join (padBits (fitsIn M r d) (Path.input hd (leftInput (index i))))
      (padBits (fitsIn M r d) (Path.input hd (rightInput (index i)))))
def final (hd : 2 ≤ d) (i : Basis M r d h w) : Bits (width M r d) :=
  let a := leftInput (index i)
  let b := rightInput (index i)
  Layout.banks (fitsLow M) (fitsOut M r d) (lower i.1) (code (index i).2.1)
    (Split.word (retained a)) (Split.word (retained b))
    (packet (RowRecursionSplit.residualLength a) (target hd a).2.2)
    (packet (RowRecursionSplit.residualLength b) (target hd b).2.2)

theorem path (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (z : RowRecursionSplit.Input M r d) :
    run (Path.gates hm hn) (ket (padBits (fitsIn M r d) (Path.input hd z))) =
      ket (padBits (fitsOut M r d) (Path.output hd z)) :=
  (Path.action hm hd hn z).1

theorem action (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (i : Basis M r d h w) :
    run (gates hm hn) (ket (initial hd i)) = ket (final hd i) :=
  together_run (lower_run hm i.1) (together_run (path hm hd hn (leftInput (index i)))
    (path hm hd hn (rightInput (index i))))

def cost (M r d : ℕ) := 24*Scan.size M+Scan.span M 0+2*Scan.full M 0+
  (Path.gateBound M r d+Path.gateBound M r d)
theorem bound (hm : 1 ≤ M) (hn : r+d ≤ 2*M) : (gates hm hn).length ≤ cost M r d :=
  (together_length (Scan.gates hm 0) (together (Path.gates hm hn) (Path.gates hm hn))).le.trans
    (Nat.add_le_add (Scan.cost hm 0).2
      ((together_length (Path.gates hm hn) (Path.gates hm hn)).le.trans
        (Nat.add_le_add (Path.price hm hn) (Path.price hm hn))))

section
variable {L R D : ℕ → ℕ}
theorem size_fast (hl : Fast L) : Fast (fun q => size (L q)) :=
  nplus (nplus (bits_fast hl) (Split.span_fast hl)) (Split.span_fast hl)
theorem header_fast (hl : Fast L) : Fast (fun q => header (L q)) :=
  nplus (nplus (size_fast hl) (bits_fast hl)) (nplus (Split.span_fast hl) (Split.span_fast hl))
theorem body_fast (hl : Fast L) (hd : Fast D) : Fast (fun q => body (L q) (D q)) :=
  nprod hl (digit_fast hd)
theorem width_fast (hl : Fast L) (hr : Fast R) (hd : Fast D) :
    Fast (fun q => width (L q) (R q) (D q)) :=
  Layout.work_fast (Scan.space_fast hl (fast_const 0)) (Path.work_fast hl hr hd)
theorem gates_print (hl : Fast L) (hr : Fast R) (hd : Fast D)
    (hm : ∀ q, 1 ≤ L q) (h : ∀ q, R q+D q ≤ 2*L q) :
    Uniform parameters (fun q => width (L q) (R q) (D q)) (fun q => gates (hm q) (h q)) := by
  have hp := Path.gates_print hl hr hd hm h
  have ha := Path.work_fast hl hr hd
  exact together_print (Scan.space_fast hl (fast_const 0)) (nplus ha ha)
    (Scan.gates_print hl (fast_const 0) hm) (together_print ha ha hp hp)
end

end FourierSchur.RowExtensionPrinter.Stage

end
end

-- Row Extension Algorithm
section

/-! The four row calls, three narrow Fourier calls and one recursive
encoder occur in order on the charged circuit. The first row call is
outside the control. The physical cut records the exact stopped action. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowExtension
open Model QueryPhysical InteractionLayerNext RowRecursionPrice RowRecursionLedger
open RowHalvingScale (TracedMove Extend)
open AppendInsert (Source restrict)
open AppendPort (lower label)
variable {M r d k w : ℕ} {hu : 1 ≤ r+d} {hs : 1 ≤ r+(d+k)} {hd : 1 ≤ d}
  {G P ε : ℝ} {lib : Library} {l l₁ l₂ : List ℕ} {f : ℕ → ℝ}
  {check : ∀ n, Circuit n → ℕ → Prop}

def Booked (lib : Library) (M r d k w : ℕ) (hu : 1 ≤ r+d) (hs : 1 ≤ r+(d+k))
    (G P ε : ℝ) (l : List ℕ) (check : ∀ n, Circuit n → ℕ → Prop) : Prop :=
  let x := fun q : Source M r d k w => RectShift.front (lower r d k q)
    (RectEncoder.output hu (label (restrict r d k q)))
  let y := fun q : Source M r d k w => RectEncoder.output hs (label q)
  ∃ N, ∃ hx : _ ≤ N, ∃ hy : _ ≤ N, ∃ c : Circuit N, ∃ j : ℕ, (j:ℝ) ≤ G ∧
    Billed (Extended lib) c j l ∧ Billed (Extended lib) (dagger c) j l.reverse ∧
    check N c j ∧ (c.length:ℝ) ≤ P ∧ ((dagger c).length:ℝ) ≤ P ∧
    ∀ {I : Type} [Fintype I] (i : I → Source M r d k w) (a : I → ℂ),
      let u := ∑ t, a t • x (i t)
      let v := ∑ t, a t • y (i t)
      ‖u‖ = ‖v‖ ∧
      ‖run c (ReachPad hx u) - ReachPad hy v‖ ≤ ε*‖u‖ ∧
      ‖run (dagger c) (ReachPad hy v) - ReachPad hx u‖ ≤ ε*‖v‖

theorem Booked.export_both (h : Booked lib M r d k w hu hs G P ε l check) :
    AppendPort.Extension M r d k w hu hs P ε ∧ Extend lib M r d k w hu hs G ε l := by
  obtain ⟨N,hx,hy,c,j,hj,hb,_,_,hc,_,e⟩ := h
  exact ⟨⟨fun f a => (e f a).1,N,hx,hy,c,hc,fun f a => (e f a).2.1⟩,
    ⟨fun f a => (e f a).1,N,hx,hy,c,j,hj,hb,fun f a => (e f a).2.1⟩⟩

theorem book_plain (p : Fits lib f) (h : Extend lib M r d k w hu hs G ε l)
    (eq : G + (l.map f).sum = P) :
    Booked lib M r d k w hu hs G P ε l (fun _ _ _ => True) := by
  obtain ⟨N,hx,hy,c,j,hj,hb,e⟩ := h.circuit
  have hc : (c.length:ℝ) ≤ P := (p.extended.billed hb).trans
    ((add_le_add hj le_rfl).trans_eq eq)
  refine ⟨N,hx,hy,c,j,hj,hb,hb.dagger,trivial,hc,by rw [dagger_cost]; exact hc,?_⟩
  intro I inst i a
  dsimp only
  refine ⟨h.iso i a,e i a,?_⟩
  rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,
    norm_sub_rev,← h.iso]
  exact e i a

theorem book_stop (p : Fits lib f)
    (h : Stopped lib M r d k w hu hs hd G ε l₁ (l₁++l₂))
    (eq : G + (l₁.map f).sum + 22*(l₂.map f).sum = P) :
    Booked (Under lib) M r d k w hu hs G P ε (l₁++l₂)
      (fun _ c j => Cut lib M r d hd l₁ (l₁++l₂) c j) := by
  obtain ⟨N,hx,hy,c,j,hj,hb,hb',cut,e⟩ := h
  have hc : (c.length:ℝ) ≤ P := (cut.payment p).trans
    ((add_le_add (add_le_add hj le_rfl) le_rfl).trans_eq eq)
  exact ⟨N,hx,hy,c,j,hj,hb,hb',cut,hc,by rw [dagger_cost]; exact hc,e⟩

variable {V T : ℕ → Σ n, Circuit n} {N L u s B R c : ℕ}
  {A D C E g H η : ℝ} {bills : Change → List ℕ}

def Run (T : ℕ → Σ n, Circuit n) (N : ℕ) (h : Input L M u s w)
    (A E g η C : ℝ) (c : ℕ) : Prop :=
  let z := Rows.pack N L M u s w
  let P := gatePrice T N L M u s w
  let hu := (dimensions h).2.2.2.1
  let hs := (dimensions h).2.2.2.2
  ∃ a b : Σ n, Circuit n, (a.2.length:ℝ) ≤ E ∧ (b.2.length:ℝ) ≤ g ∧
    Booked (address T a b) M (retained L u) (2*delta L u) (s-u) w hu hs
      (linearCost L M u s w (fun _ => 0) 0 0 C c)
      (linearCost L M u s w P E g C c) (η+Real.exp (-A*L)) (itinerary z)
      (fun _ _ _ => True) ∧
    (η ≤ tolerance A L →
      Booked (Under (address T a b)) M (retained L u) (2*delta L u) (s-u) w hu hs
        (cost L M u s w (fun _ => 0) 0 0 C c)
        (cost L M u s w P E g C c) (Real.exp (-A*L)) (itinerary z)
        (fun _ v j => Cut (address T a b) M (retained L u) (2*delta L u)
          ((cut_ok h).2.1.trans (Nat.le_mul_of_pos_left _ (by decide))) (start z) (itinerary z) v j))

theorem Book.run (b₀ : Book V T lib N L M u s w B R H (tolerance A L) bills)
    (q : Safe A D C c) (h : Input L M u s w)
    (hb : ((s*w:ℕ):ℝ) ≤ Real.exp (D*L)) (hl : 7 ≤ (L:ℝ))
    (hL : 840+5*D+(A+1) ≤ (L:ℝ)) (hη : 0 ≤ η)
    (ch : ∀ hp : 1 ≤ rows L u s,
      RowRecursionChild.Encoder M (rows L u s) (width M u w) hp E η)
    (hf : (GateBounds.narrow Main.data (boundary L M u w) w).has g (tolerance A L/80)) :
    Run T N h A E g η C c := by
  obtain ⟨a,b,ha,hb',enc,nar⟩ := parts T (child_ok h).1 (ch _) hf
  have p := fits_address T ha hb'
  obtain ⟨forward,guarded⟩ := q h hb hl hL (b₀.tagged a b) hη (fun _ => enc) nar
  rw [route] at forward guarded
  refine ⟨a,b,ha,hb',book_plain p forward (plain_total T N L M u s w E g C c),?_⟩
  intro hε
  have hs := guarded hε
  have es : token N L M u s w ⟨M,u,w,false⟩ = start (Rows.pack N L M u s w) := by
    rw [start,Rows.index_eq]
    rfl
  rw [es] at hs
  exact book_stop (l₂:=rest (Rows.pack N L M u s w)) p hs
    (controlled_total T N L M u s w E g C c)

theorem Run.physical {h : Input L M u s w} (p : Run T N h A E g η C c) :
    let P := gatePrice T N L M u s w
    let hu := (dimensions h).2.2.2.1
    let hs := (dimensions h).2.2.2.2
    AppendPort.Extension M (retained L u) (2*delta L u) (s-u) w hu hs
      (linearCost L M u s w P E g C c) (η + Real.exp (-A*L)) ∧
    (η ≤ tolerance A L → AppendPort.Extension M (retained L u) (2*delta L u) (s-u) w hu hs
      (cost L M u s w P E g C c) (Real.exp (-A*L))) := by
  obtain ⟨_,_,_,_,hf,hg⟩ := p
  exact ⟨hf.export_both.1,fun hη => (hg hη).export_both.1⟩

end FourierSchur.RowExtension

end
end

-- Row Extension Directed
section

/-! Direction-sensitive audit at the four printed positions of Algorithm 5.2.
Adjunction reverses the slot ledger and the physical ledger together. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowExtension
open Model QueryPhysical InteractionLayerNext RowRecursionPrice
open RowHalvingScale (Bounded)
variable {V T : ℕ → Σ n, Circuit n} {lib : Library}
  {N L M u s w B R : ℕ} {H ε : ℝ} {bills : Change → List ℕ}

theorem position (L M u s w i : ℕ) (hi : i < 4) :
    Rows.row L M u s w i ∈ changes L M u s w ∧
    Rows.inverse i = (Rows.row L M u s w i).inverse := by
  interval_cases i <;> simp [Rows.row,Rows.inverse,changes]

theorem Book.execute (b : Book V T lib N L M u s w B R H ε bills)
    (i : ℕ) (hi : i < 4) :
    let a := Rows.row L M u s w i
    let c := Rows.execute T i (Rows.pack N L M u s w)
    Trace V lib N M a.alphabet (s+w) B H c (emit bills a) ∧
    ∀ hd : 1 ≤ a.alphabet, Rows.Flow c M a.alphabet a.limit hd
      (Real.exp (-Real.pi * deformation L u)) ε (Rows.inverse i) := by
  obtain ⟨ha,eq⟩ := position L M u s w i hi
  obtain ⟨ht,hx⟩ := b.1 _ ha
  dsimp only [Rows.execute]
  rw [Rows.index_eq,eq]
  exact ⟨Rows.directed_trace ht _, fun h => Rows.directed_flow (hx h) _⟩

def Four (V T : ℕ → Σ n, Circuit n) (lib : Library) (N L M u s w B R : ℕ)
    (H ε : ℝ) (bills : Change → List ℕ) : Prop :=
  let z := Rows.pack N L M u s w
  (∀ i < 4, Printed (Rows.execute T i) ∧
    let a := Rows.row L M u s w i
    let c := Rows.execute T i z
    Trace V lib N M a.alphabet (s+w) B H c (emit bills a) ∧
    ∀ hd : 1 ≤ a.alphabet, Rows.Flow c M a.alphabet a.limit hd
      (Real.exp (-Real.pi * deformation L u)) ε (Rows.inverse i)) ∧
  ([0,1,2,3].map (fun i => (Rows.execute T i z).2.length)).sum ≤ 4*B*(1+R) ∧
  Bounded (4*B) H ([0,1,2,3].flatMap (fun i => emit bills (Rows.row L M u s w i)))

theorem Book.four (b : Book V T lib N L M u s w B R H ε bills) (hp : Printed T) :
    Four V T lib N L M u s w B R H ε bills := by
  refine ⟨fun i hi => ⟨Rows.execute_printed hp i,b.execute i hi⟩,?_,b.2.1⟩
  rw [Rows.execute_cost]
  exact b.2.2

end FourierSchur.RowExtension

end
end

-- Permutation Network Tape
section

/-! The exact interleaving of the six narrow Fourier occurrences with
the T instructions. Both child codes are reserved; every T key is shifted
by two. The statement covers J = 0, including both terminal pairs. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.PermutationNetwork
open EffectiveLibraryBits A2TM
open RowHalvingScale (Call Input calls)
open RowHalvingPrint (Token requestAt callCode explicitJ explicitJ_small requestAt_fast)
open RowHalvingPaid (emit split_history)
open RecursionNodePrint (single_fast append_fast)
open SmallUniform (nplus)

def named (N : ℕ) (a : Token) := (key N a+2,a.1.2.2.2)
def children : List (ℕ × Bool) :=
  [(0,false),(0,true),(0,false),(1,true),(1,false),(1,true)]

def program (N L M r v J : ℕ) :=
  let f := fun i => named N (requestAt L M r v J i)
  (List.range (2*J+2)).map f ++ children ++ [f (2*J+2)] ++ [f (2*J+3)]

theorem program_length (N L M r v J : ℕ) :
    (program N L M r v J).length = 2*J+10 := by
  simp [program,children]

theorem named_fast {α : Type} [Data α] {n : α → ℕ} {x : α → Token}
    (hn : Fast n) (hx : Fast x) : Fast (fun i => named (n i) (x i)) :=
  (nplus (key_fast hn hx) (fast_const 2)).pair hx.fst.snd.snd.snd

theorem program_fast {α : Type} [Data α] {n l m u w a : α → ℕ}
    (hn : Fast n) (hl : Small l) (hm : Fast m) (hu : Fast u) (hw : Fast w) (ha : Small a) :
    Fast (fun i => TMList.Rows.mk (program (n i) (l i) (m i) (u i) (w i)
      (explicitJ (l i) (m i) (u i) (a i)))) := by
  let j := fun i => explicitJ (l i) (m i) (u i) (a i)
  let f := fun i k => named (n i) (requestAt (l i) (m i) (u i) (w i) (j i) k)
  have hj : Small j := explicitJ_small hl hm hu ha
  have h₂ := (Small.const 2).mul hj
  have h := fast_id (α:=α × Ix)
  have hx := ((h₂.add (Small.const 2)).tabulate (f:=f)
    (named_fast (hn.comp h.fst) (requestAt_fast (hl.binary.comp h.fst)
      (hm.comp h.fst) (hu.comp h.fst) (hw.comp h.fst) (hj.comp h.fst)
      (Small.of_fast h.snd).binary)))
  have last (k : ℕ) : Fast (fun i => f i (2*j i+k)) :=
    named_fast hn (requestAt_fast hl.binary hm hu hw hj (h₂.add (Small.const k)).binary)
  exact append_fast (append_fast (append_fast hx (fast_const (TMList.Rows.mk children)))
    (single_fast (last 2))) (single_fast (last 3))

theorem flatten (N L r v : ℕ) (as : List Call) :
    as.flatMap (emit (slots (address N L r v))) =
      ((as.map (recover L r v)).map (named N)).map Prod.fst := by
  induction as with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons,ih]
    simp [emit,slots,address,named]

theorem program_eq {L M r v : ℕ} (h : Input L M r v) (N J : ℕ) :
    (program N L M r v J).map Prod.fst = tape N L M r v J := by
  obtain ⟨pre,post,hc,hpre,_,he⟩ :=
    split_history h J (slots (address N L r v)) [0] [1]
  have hx := recover_list h J
  rw [hc,List.map_append,callCode,
    show 2*J+4 = Nat.succ (Nat.succ (2*J+2)) from rfl,
    List.range_succ,List.range_succ,List.append_assoc,List.map_append] at hx
  have h₁ := List.append_inj_left hx (by simp [hpre])
  have h₂ := List.append_inj_right hx (by simp [hpre])
  rw [tape,he,flatten,flatten,h₁,h₂]
  simp [program,children,RowRecursionLedger.triple,List.append_assoc,Function.comp_def]

end FourierSchur.PermutationNetwork

end
end

-- Small Uniform Chronology Skip Sound
section

/-! # Sector action and relative error of the generated capacity block -/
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

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (Inputs src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

def packetSelected (h : k≤n) (hn : W n ≤ N) (U : Circuit N) (δ : ℝ) :=
  ∀ x : Perm k → ℂ, ‖run U (ReachPad hn (inSum h x)) -
    ReachPad hn (outSum h x)‖ ≤ δ * ‖coef x‖
def packetIdle (h : k≤n) (hn : W n ≤ N) (U : Circuit N) :=
  ∀ x : Perm k → ℂ, run U (ReachPad hn (inSum h x)) = ReachPad hn (inSum h x) ∧
    run U (ReachPad hn (outSum h x)) = ReachPad hn (outSum h x)

theorem selected_raw (hk : 2≤k) (h : k≤n) (hq : degree q=k)
    (ha : SmallQFT.Action k (work q) (generatedQFT q) δ)
    (hw : frameWidth n q ≤ V) (hv : W n≤V) (hb : bits n≤V) (hp : W n≤skipWidth V (bits n)) :
    packetSelected h hp (routedTag hb k (widen hw (packetQFT hk h q))) δ :=
  routedPacket_run hk h hq ha hw hv hb hp

theorem idle_raw (hk : 2≤k) (h : k≤n) (hm : m≤n) (hne : m≠k)
    (hw : frameWidth n q ≤ V) (hv : W n≤V) (hb : bits n≤V) (hp : W n≤skipWidth V (bits n)) :
    packetIdle hm hp (routedTag hb k (widen hw (packetQFT hk h q))) :=
  routedPacket_skips hk h hm hne hw hv hb hp

theorem sectorGate_run (hk : 2≤k) (h : k≤n) (D : ℕ) :
    packetSelected h (capData n D) (sectorGate hk h D) (((2:ℝ)^D)⁻¹) :=
  selected_raw (q:=request k D) (V:=capacityBank n D) hk h (decode hk D).1
    (generatedQFT_dyadic hk D).2.2 (frameWidth_mono hk h D) (capPayload n D) (capLength n D)
    (capData n D)

theorem sectorGate_skips (hk : 2≤k) (h : k≤n) (D : ℕ) (hm : m≤n) (hne : m≠k) :
    packetIdle hm (capData n D) (sectorGate hk h D) :=
  idle_raw (q:=request k D) (V:=capacityBank n D) hk h hm hne (frameWidth_mono hk h D)
    (capPayload n D) (capLength n D) (capData n D)

end FourierSchur.SmallUniform

end
end
