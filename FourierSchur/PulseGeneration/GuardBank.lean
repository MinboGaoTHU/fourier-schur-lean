import FourierSchur.PulseCircuits.PaddedClock
import FourierSchur.SparsePulses.SampleFull
import FourierSchur.AlphabetCircuits.ScheduleCutoff

-- Digital Pulse Edge TM Guard Bank
section

/-! A length test with a power of the same controlled tensor list, then the exact inverse comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

abbrev room (k N : ℕ) := flagWidth k + N
theorem fits (k N : ℕ) : registers k + N ≤ room k N :=
  Nat.add_le_add_right (flag_room k) _

def test (k i N : ℕ) : Circuit (room k N) :=
  place (Reach.gapLayout (flag_room k) N) (compareDigit k i)

def bank (k i q : ℕ) (F : Circuit (N+1)) : Circuit (room k N) :=
  around (test k i N) (widen (fits k N) (attach k (copies F q)))

theorem test_run (hk : 0 < k) (i d : Digit k) (v : Space N) :
    run (test k i.val N) (ReachPad (fits k N) (tagged (off d) v)) =
      ReachPad (fits k N) (tagged (mark i d) v) :=
  gap_run (flag_room k) _ _ (SmallUniform.compareDigit_run hk i d) v

theorem bank_run (hk : 0 < k) (i d : Digit k) (q : ℕ) (hF : Controls C F) (v : Space N) :
    run (bank k i.val q F) (ReachPad (fits k N) (tagged (off d) v)) =
      ReachPad (fits k N) (tagged (off d) (if d < i then run (copies C q) v else v)) := by
  rw [bank,around,run_append,run_append,test_run hk,widen_run,attach_run i d (powers hF q),
    run_dagger,LinearIsometryEquiv.symm_apply_eq,test_run hk]

theorem test_length (k i N : ℕ) : (test k i N).length = (compareDigit k i).length :=
  place_length (Reach.gapLayout (flag_room k) N) (compareDigit k i)

theorem bank_length (k i q : ℕ) (F : Circuit (N+1)) :
    (bank k i q F).length = (compareDigit k i).length + q*F.length + (compareDigit k i).length := by
  rw [bank,around,append_cost,append_cost,dagger_cost,widen_length,attach_length,copies_length,
    test_length]

theorem bank_cost (k i q : ℕ) (h : F.length ≤ 22*C.length) :
    (bank k i q F).length ≤ price k + 22*(q*C.length) + price k := by
  have hc := (SmallUniform.compareDigit_bounds k i).2.1
  rw [bank_length,Nat.mul_left_comm 22]
  exact Nat.add_le_add (Nat.add_le_add hc (Nat.mul_le_mul_left _ h)) hc

variable {w a t r : ℕ → ℕ} {D : ∀ z, Circuit (w z+1)}

theorem bank_uniform (ha : Fast a) (ht : Fast t) (hw : Fast w) (hr : Fast r)
    (hr₁ : ∀ z, 1 ≤ r z) (hD : Uniform parameters (fun z => w z+1) D) :
    Uniform parameters (fun z => room (a z) (w z))
      (fun z => bank (a z) (t z) (r z) (D z)) := by
  have hh := SmallUniform.flagWidth_fast.comp ha
  have hl := uniform_gap (SmallUniform.uniform_compareDigit ha ht) hh
    (SmallUniform.registers_fast.comp ha) hw (fun z => flag_room (a z))
  have hp := attach_uniform ha hw (SmallAmplifyTM.uniform_copies hD hr hr₁)
  have hm := SmallUniform.widen_uniform hp (nat_add.comp (hh.pair hw)) (fun z => fits (a z) (w z))
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hl hm) (TMAdjoint.uniform_dagger hl)

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Length
section

/-! The overflow subspace permits every payload. The accepted subspace uses exactly q copies. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

def before (K b : ℕ) (hK : 0 < K) : Digit (K+b^2) := ⟨b^2+1,by omega⟩

def applyPower (K b q : ℕ) (D : Circuit (N+1)) := bank (K+b^2) (b^2+1) q D

theorem port (K b : ℕ) (h : n ≤ N) : registers (K+b^2)+n ≤ room (K+b^2) N :=
  (Nat.add_le_add_left h _).trans (fits _ _)

theorem port_pad (K b : ℕ) (h : n ≤ N) (d : Digit (K+b^2)) (v : Space n) :
    ReachPad (port K b h) (tagged (off d) v) =
      ReachPad (fits (K+b^2) N) (tagged (off d) (ReachPad h v)) := by
  rw [← ReachPad_comp (Nat.add_le_add_left h (registers (K+b^2))) (fits _ _)]
  exact congrArg (ReachPad (fits (K+b^2) N)) (Reach.pad_front h (off d) v)

theorem power_action (hK : 0 < K) (b q : ℕ) (h : n ≤ N) (hF : Controls C F)
    (d : Digit (K+b^2)) (v : Space n) :
    run (applyPower K b q F) (ReachPad (port K b h) (tagged (off d) v)) =
      ReachPad (fits (K+b^2) N) (tagged (off d)
        (if d.val ≤ b^2 then run (copies C q) (ReachPad h v) else ReachPad h v)) := by
  have he : d < before K b hK ↔ d.val ≤ b^2 := Nat.lt_succ_iff
  rw [applyPower,port_pad]
  have hh : 0 < K+b^2 := by omega
  exact (bank_run hh (before K b hK) d q hF (ReachPad h v)).trans
    (by rw [if_congr he rfl rfl])

theorem power_error (hK : 0 < K) (b q : ℕ) (h : n ≤ N) (hF : Controls C F)
    (d : Digit (K+b^2)) (v w : Space n) :
    ‖run (applyPower K b q F) (ReachPad (port K b h) (tagged (off d) v)) -
      ReachPad (port K b h) (tagged (off d) w)‖ =
      if d.val ≤ b^2 then ‖run (copies C q) (ReachPad h v) - ReachPad h w‖ else ‖v-w‖ := by
  rw [power_action hK b q h hF,port_pad K b h d w,← map_sub,LinearIsometry.norm_map]
  unfold tagged
  rw [← map_sub,LinearIsometry.norm_map]
  split
  · rfl
  · rw [← map_sub,LinearIsometry.norm_map]

variable {X : Type} {δ : ℝ}

theorem overflow (hK : 0 < K) (q : ℕ) (h : n ≤ N) (hF : Controls C F)
    (d : X → Digit (b^2)) (v : X → Space n)
    (j : {j : Digit (K+b^2) // b^2 < j.val}) (ψ : Space n) :
    run (applyPower K b q F) (ReachPad (port K b h) (guarded K d v (.inr (j,ψ)))) =
      ReachPad (port K b h) (guarded K d v (.inr (j,ψ))) := by
  change run _ (ReachPad _ (tagged (off j.val) ψ)) = ReachPad _ (tagged (off j.val) ψ)
  rw [power_action hK b q h hF,if_neg (not_le_of_gt j.property),port_pad K b h j.val ψ]

theorem guarded_error (hK : 0 < K) (q : ℕ) (h : n ≤ N) (hF : Controls C F)
    (d : X → Digit (b^2)) (v w : X → Space n) (hδ : 0 ≤ δ)
    (hc : ∀ x, ‖run (copies C q) (ReachPad h (v x)) - ReachPad h (w x)‖ ≤ δ) :
    ∀ x, ‖run (applyPower K b q F) (ReachPad (port K b h) (guarded K d v x)) -
      ReachPad (port K b h) (guarded K d w x)‖ ≤ δ := by
  rintro (x|⟨j,ψ⟩)
  · let t : Digit (K+b^2) := ⟨(d x).val,by have := (d x).isLt; omega⟩
    have ht : t.val ≤ b^2 := Nat.le_of_lt_succ (d x).isLt
    change ‖run _ (ReachPad _ (tagged (off t) (v x))) - ReachPad _ (tagged (off t) (w x))‖ ≤ δ
    rw [power_error hK b q h hF,if_pos ht]
    exact hc x
  · rw [overflow hK q h hF d v]
    change ‖ReachPad _ (tagged (off j.val) ψ) - ReachPad _ (tagged (off j.val) ψ)‖ ≤ δ
    rwa [sub_self,norm_zero]

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Tensor
section

/-! Use the same tensor list at each power. The accumulated error includes the entire matrix word. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

open TensorCall (Input InputWidth exactInput exactOutput)
open ShearGatesWords (Block)
open BitCircuit (width)
open scoped ShearGatesPhysical
variable {j u : ℕ} {δ ε P : ℝ}

abbrev widthAt (b j : ℕ) := width (Block b (j+3)) + InputWidth (b^2) b

def Solves (hb : 2 ≤ b) (h : widthAt b j ≤ N) (C : Circuit N) (δ : ℝ) : Prop :=
  ∀ x : Input (b^2) b (j+3) j, ‖run C (ReachPad h (exactInput hb x)) -
    ReachPad h (exactOutput hb x)‖ ≤ δ

theorem solve_power {hb : 2 ≤ b} {h : widthAt b j ≤ N} (hc : Solves hb h C δ)
    (x : Input (b^2) b (j+3) j) (q : ℕ) :
    ‖run (copies C q) (ReachPad h (exactInput hb x)) -
      ReachPad h (exactInput hb (progress x q))‖ ≤ q*δ := by
  induction q with
  | zero =>
    rw [progress_start]
    change ‖run [] _ - _‖ ≤ _
    simp [run]
  | succ t ih =>
    rw [copies_succ,run_append,progress_step,Nat.cast_succ,add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (run C (ReachPad h (exactInput hb (progress x t)))) _).trans ?_
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact add_le_add ih (hc (progress x t))

theorem solve_word [NeZero u] {hb : 2 ≤ b} {h : widthAt b j ≤ N}
    (hc : Solves hb h C δ) (hq : 0 < q) (G : Group u b q j)
    {H : Block b (j+3)} (hH : G.Usable H ε) (hε : 0 ≤ ε) :
    ‖run (copies C q) (ReachPad h (G.src hb H)) - ReachPad h (G.dst hb H)‖ ≤
      q*δ + (b:ℝ)^2*(q*ε) := by
  rw [← G.input_eq hb hH]
  have hk : (G.k.val:ℝ) ≤ (b:ℝ)^2 := by exact_mod_cast Nat.le_of_lt_succ G.k.isLt
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (ReachPad h (exactInput hb (progress (G.input hH) q))) _).trans ?_
  refine add_le_add (solve_power hc _ _) ?_
  rw [← map_sub,LinearIsometry.norm_map]
  exact (G.output_error hb hq hH).trans (mul_le_mul_of_nonneg_right hk (by positivity))

theorem solve_both {x y : Space n} (h : n ≤ N)
    (hc : ‖run C (ReachPad h x) - ReachPad h y‖ ≤ δ) :
    ‖run C (ReachPad h x) - ReachPad h y‖ ≤ δ ∧
      ‖run (dagger C) (ReachPad h y) - ReachPad h x‖ ≤ δ := by
  refine ⟨hc,?_⟩
  rw [run_dagger,← LinearIsometryEquiv.norm_map (run C),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact hc

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Program
section

/-! Output-sensitive generation of the entire length-test, controlled repetition and inverse test. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

variable {w a g r : ℕ → ℕ} {D : ∀ z, Circuit (w z+1)}

theorem uniform_program (ha : Fast a) (hg : Fast g) (hw : Fast w) (hr : Fast r)
    (hr₁ : ∀ z, 1 ≤ r z) (hD : Uniform parameters (fun z => w z+1) D) :
    let m := fun z => room (a z + g z ^ 2) (w z)
    let U := fun z => applyPower (a z) (g z) (r z) (D z)
    Fast m ∧ Uniform parameters m U ∧ Uniform parameters m (fun z => dagger (U z)) := by
  have hs : Fast (fun z => g z ^ 2) := by simp only [sq]; exact nat_mul.comp (hg.pair hg)
  have hk := nat_add.comp (ha.pair hs)
  have hi := nat_add.comp (hs.pair (fast_const 1))
  have hu := bank_uniform hk hi hw hr hr₁ hD
  exact ⟨nat_add.comp ((SmallUniform.flagWidth_fast.comp hk).pair hw),hu,TMAdjoint.uniform_dagger hu⟩

theorem applyPower_cost {P : ℝ} (K b q : ℕ) (hc : (C.length:ℝ) ≤ P)
    (hf : F.length ≤ 22*C.length) :
    ((applyPower K b q F).length:ℝ) ≤ guardedCost (K+b^2) (q*P) := by
  have hx := Nat.cast_le (α:=ℝ) |>.mpr (bank_cost (K+b^2) (b^2+1) q hf)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at hx
  refine hx.trans ?_
  unfold guardedCost
  gcongr

theorem program_size (K b q : ℕ) (F : Circuit (N+1)) :
    room (K+b^2) N ≤ registers (K+b^2)+N+price (K+b^2) ∧
      (applyPower K b q F).length =
        2*(compareDigit (K+b^2) (b^2+1)).length + q*F.length ∧
      (dagger (applyPower K b q F)).length = (applyPower K b q F).length := by
  obtain ⟨ht,_,_⟩ := SmallUniform.compareDigit_bounds (K+b^2) (b^2+1)
  refine ⟨?_,?_,dagger_cost _⟩
  · unfold room
    omega
  rw [applyPower,bank_length]
  omega

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Rows
section

/-! Each allocated group gets one guarded list on its own consecutive payload and scratch bank. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

open OriginalAlphabet.PulseAddress
open GridTensorCore (state)
open OriginalAlphabet.Hot (rows)
variable {w a g v r : ℕ → ℕ} {D : ∀ z, Circuit (w z+1)}

def grouped (t K b q : ℕ) (F : Circuit (N+1)) : Circuit (t*room (K+b^2) N) :=
  Bank.bank (fun _ : Fin t => applyPower K b q F)

theorem grouped_run (t K b q : ℕ) (F : Circuit (N+1)) (x : Fin t → Space (room (K+b^2) N)) :
    run (grouped t K b q F) (state (OriginalAlphabet.Hot.rows t _) x) =
      state (OriginalAlphabet.Hot.rows t _) (fun i => run (applyPower K b q F) (x i)) := Bank.run_bank _ _

theorem grouped_length (t K b q : ℕ) (F : Circuit (N+1)) :
    (grouped t K b q F).length = t*(applyPower K b q F).length := by
  have h := Bank.length_bank (fun _ : Fin t => applyPower K b q F)
    (l:=(applyPower K b q F).length) (u:=(applyPower K b q F).length) (fun _ => ⟨le_rfl,le_rfl⟩)
  exact Nat.le_antisymm h.2 h.1

theorem grouped_count (t K b q : ℕ) (F : Circuit (N+1)) :
    (grouped t K b q F).length =
      t*(2*(compareDigit (K+b^2) (b^2+1)).length) + (t*q)*F.length := by
  rw [grouped_length,(program_size K b q F).2.1,Nat.mul_add,Nat.mul_assoc]

theorem uniform_groups (hv : Fast v) (hv₁ : ∀ z, 0 < v z)
    (ha : Fast a) (hg : Fast g) (hw : Fast w) (hr : Fast r)
    (hr₁ : ∀ z, 1 ≤ r z) (hD : Uniform parameters (fun z => w z+1) D) :
    let m := fun z => v z * room (a z + g z ^ 2) (w z)
    let U := fun z => grouped (v z) (a z) (g z) (r z) (D z)
    Uniform parameters m U ∧ Uniform parameters m (fun z => dagger (U z)) := by
  obtain ⟨hm,hu,_⟩ := uniform_program ha hg hw hr hr₁ hD
  have hi := SmallUniform.uniform_reindex hu TMPair.unpair.fst
  have h := Bank.uniform (D:=fun z _ => applyPower (a z) (g z) (r z) (D z)) hv₁ hv hm hi
    (by
      intro z i
      have hc := (SmallUniform.compareDigit_bounds (a z + g z ^ 2) (g z ^ 2+1)).2.2
      rw [(program_size _ _ _ _).2.1]
      omega)
  exact ⟨h,TMAdjoint.uniform_dagger h⟩

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Embed
section

/-! A retained selector controls a placed subroutine while all remaining wires pass through. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

variable {a M : ℕ}

def flagAt (L : Layout M N a) : Layout (M+1) (N+1) a :=
  promote (nest (flat M 1) L) (Control.last a)

def embedded (L : Layout M N a) (F : Circuit (N+1)) := place (flagAt L) F

theorem embed_controls (L : Layout M N a) (hf : Controls C F) :
    Controls (place L C) (embedded L F) := by
  intro ψ v
  apply (Model.split L).injective
  apply PiLp.ext
  intro u
  rw [embedded,flagAt,← split_nest,promote_control _ _ (run C) true F hf]
  change (if pack (flat a 1) v u (flat a 1 (.inr 0)) = true then _ else _) = _
  rw [pack_right,split_nest]
  split
  · rw [place_run]
  · rfl

theorem embed_length (L : Layout M N a) (F : Circuit (N+1)) :
    (embedded L F).length = F.length := place_length _ _

def field (a : ℕ) (h : a+N ≤ M) : Layout M N (a+(M-(a+N))) :=
  nest (SmallUniform.widenLayout h) (turn (flat a N))

theorem on_field (h : a+N ≤ M) (C : Circuit N) (t : Bits a) (v : Space N) :
    run (place (field a h) C) (ReachPad h (tagged t v)) =
      ReachPad h (tagged t (run C v)) := by
  have e (ψ : Space M) : run (place (field a h) C) ψ =
      run (widen h (place (turn (flat a N)) C)) ψ := by
    apply (Model.split (SmallUniform.widenLayout h)).injective
    apply PiLp.ext
    intro u
    rw [widen,place_run,field,run_place,nested_action,run_place]
  rw [e,widen_run,tagged,slot_run]
  rfl

def offset (a N M i : ℕ) := if i < N then a+i else M

theorem flag_wire (h : a+N ≤ M) (i : Fin (N+1)) :
    (flagAt (field a h) (.inl i)).val = offset a N M i.val := by
  obtain ⟨u,rfl⟩ := (flat N 1).surjective i
  cases u with
  | inl j =>
    have he : flagAt (field a h) (.inl (flat N 1 (.inl j))) =
        flat M 1 (.inl (field a h (.inl j))) := by simp [flagAt,promote,nest,flat]
    rw [he,offset,if_pos (show (flat N 1 (.inl j)).val < N from j.isLt)]
    rfl
  | inr j =>
    have he : flagAt (field a h) (.inl (flat N 1 (.inr j))) =
        flat M 1 (.inr j) := by simp [flagAt,promote,nest,flat,Control.last]
    rw [he,Fin.eq_zero j,offset,if_neg (show ¬ (flat N 1 (.inr 0)).val < N from Nat.lt_irrefl _)]
    rfl

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Frame
section

/-! Use the actual matrix packet, including the boundary of the promise on the scaled matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

open Arithmetic (work gain)
open scoped ShearGatesPhysical
variable {g r d τ j : ℕ} {δ ε P : ℝ} {z : ℤ}

abbrev Request (K g r b q d τ : ℕ) :=
  FlagInput (Frame g r b q d τ) K b (widthAt b (work d+τ))

def live (X : Frame g r b q d τ) := X.k

def source (hb : 2 ≤ b) (z : ℤ) (x : Request K g r b q d τ) :=
  guarded K live (fun y => y.group.src hb (y.control z)) x

def target (hb : 2 ≤ b) (z : ℤ) (x : Request K g r b q d τ) :=
  guarded K live (fun y => y.group.dst hb (y.control z)) x

def Executes (K g r q d τ : ℕ) (hb : 2 ≤ b) (z : ℤ)
    (h : widthAt b (work d+τ) ≤ N) (F : Circuit (N+1)) (δ : ℝ) : Prop :=
  ∀ x : Request K g r b q d τ,
    let u := ReachPad (port K b h) (source hb z x)
    let v := ReachPad (port K b h) (target hb z x)
    let D := applyPower K b q F
    ‖run D u - v‖ ≤ margin r b q d δ ∧ ‖run (dagger D) v - u‖ ≤ margin r b q d δ

theorem executes (g : ℕ) (hK : 0 < K) (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d)
    (hb : 2 ≤ b) (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1)
    (ha : |gain r q (2*d) (work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹)
    (h : widthAt b (work d+τ) ≤ N) (hc : Solves hb h C δ) (hδ : 0 ≤ δ)
    (hf : Controls C F) : Executes K g r q d τ hb z h F δ := by
  let _ : NeZero r := ⟨hr.ne'⟩
  have he : 0 ≤ margin r b q d δ := by unfold margin slack; positivity
  intro x
  apply solve_both (port K b h)
  exact guarded_error hK q h hf (live (g:=g) (r:=r) (d:=d) (τ:=τ) (q:=q))
    (fun y => y.group.src hb (y.control z)) (fun y => y.group.dst hb (y.control z)) he
    (fun y => solve_word hc hq y.group (y.safe hr hq hd hbd hm ha)
      (by unfold slack; positivity)) x

theorem one_list {hb : 2 ≤ b} (h : Accepts hb j P δ) :
    ∃ N, ∃ hw : widthAt b j ≤ N, ∃ C : Circuit N, ∃ F : Circuit (N+1),
      (C.length:ℝ) ≤ P ∧ F.length ≤ 22*C.length ∧ Controls C F ∧ Solves hb hw C δ := by
  obtain ⟨N,hw,_,C,hc,hv⟩ := h
  obtain ⟨F,hf,he⟩ := PulseSparsePlace.control C
  exact ⟨N,hw,C,F,hc,hf,he,fun x => (hv x).1⟩

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Product
section

/-! A product estimate for the printed gate list itself, with no choice of a replacement circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

open GridTensorCore (state update_bound)
open OriginalAlphabet.Hot (rows)
variable {t : ℕ} {δ : ℝ}

theorem telescope (x y : Fin t → Space N)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (he : ∀ i, ‖x i - y i‖ ≤ δ) :
    ‖state (OriginalAlphabet.Hot.rows t N) x - state (OriginalAlphabet.Hot.rows t N) y‖ ≤ t*δ := by
  let inst : DecidableEq (Fin t) := fun a b => Classical.propDecidable (a = b)
  let L := OriginalAlphabet.Hot.rows t N
  let f := fun s : Finset (Fin t) => fun i : Fin t => if i ∈ s then y i else x i
  have hh (s : Finset (Fin t)) : ‖state L x - state L (f s)‖ ≤ s.card*δ := by
    induction s using Finset.induction_on with
    | empty =>
      have h : f ∅ = x := by funext i; simp [f]
      simp [h]
    | @insert i s hi ih =>
      have h₁ : Function.update (f s) i (x i) = f s := by
        rw [show x i = f s i from (if_neg hi).symm,Function.update_eq_self]
      have h₂ : Function.update (f s) i (y i) = f (insert i s) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [f]
        simp [f,hj]
      have hf (j : Fin t) : ‖f s j‖ ≤ 1 := by
        dsimp only [f]
        split
        · exact hy j
        · exact hx j
      have h := update_bound L (f s) hf i (x i) (y i)
      have hstep : ‖state L (f s) - state L (f (insert i s))‖ ≤ ‖x i - y i‖ := by
        rw [← h₂]
        conv_lhs => arg 1; lhs; rw [← h₁]
        exact h
      rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (state L (f s)) _).trans
        (add_le_add ih (hstep.trans (he i)))
  have h := hh Finset.univ
  rw [show f Finset.univ = y by funext i; simp [f],Finset.card_univ,Fintype.card_fin] at h
  exact h

theorem groups_error (t K b q : ℕ) (F : Circuit (N+1)) (x y : Fin t → Space (room (K+b^2) N))
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (he : ∀ i, ‖run (applyPower K b q F) (x i) - y i‖ ≤ δ) :
    let u := state (OriginalAlphabet.Hot.rows t _) x
    let v := state (OriginalAlphabet.Hot.rows t _) y
    let D := grouped t K b q F
    ‖run D u - v‖ ≤ t*δ ∧ ‖run (dagger D) v - u‖ ≤ t*δ := by
  intro u v D
  have h : ‖run D u - v‖ ≤ t*δ := by
    dsimp only [D,u,v]
    rw [grouped_run]
    exact telescope _ _ (fun i => (LinearIsometryEquiv.norm_map _ _).le.trans (hx i)) hy he
  refine ⟨h,?_⟩
  rw [run_dagger,← LinearIsometryEquiv.norm_map (run D),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact h

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Machine
section

/-! Assemble a reversible matrix computation around a contiguous run of q copies. The comparison is made only once. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

variable {H a M : ℕ}

abbrev span (a H N : ℕ) := max H (a+N)
def machine (a q : ℕ) (P : Circuit H) (C : Circuit N) : Circuit (span a H N) :=
  around (widen (Nat.le_max_left H (a+N)) P)
    (place (field a (Nat.le_max_right H (a+N))) (copies C q))

def selected (a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) : Circuit (span a H N+1) :=
  controlledAround (widen (Nat.le_max_left H (a+N)) P)
    (embedded (field a (Nat.le_max_right H (a+N))) (copies F q))

def device (K b a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :=
  applyPower K b 1 (selected a q P F)

theorem selected_controls (a q : ℕ) (P : Circuit H) (hf : Controls C F) :
    Controls (machine a q P C) (selected a q P F) :=
  around_controls _ (embed_controls _ (powers hf q))

theorem device_length (K b a q : ℕ) (P : Circuit H) (F : Circuit (N+1)) :
    (device K b a q P F).length =
      2*(compareDigit (K+b^2) (b^2+1)).length + 2*P.length + q*F.length := by
  rw [device,(program_size _ _ _ _).2.1,one_mul,selected,around_length,widen_length,
    embed_length,copies_length,Nat.add_assoc]

theorem device_cost (K b a q : ℕ) {P : Circuit H} {s : ℕ} {A : ℝ}
    (hp : P.length ≤ s) (hc : (C.length:ℝ) ≤ A) (hf : F.length ≤ 22*C.length) :
    ((device K b a q P F).length:ℝ) ≤ guardedCost (K+b^2) (s + q*A + s) := by
  have ht := (SmallUniform.compareDigit_bounds (K+b^2) (b^2+1)).2.1
  have hu : ((compareDigit (K+b^2) (b^2+1)).length:ℝ) ≤ price (K+b^2) := by exact_mod_cast ht
  have hv : (P.length:ℝ) ≤ s := by exact_mod_cast hp
  have hr : (F.length:ℝ) ≤ 22*A :=
    (show (F.length:ℝ) ≤ 22*C.length by exact_mod_cast hf).trans
      (mul_le_mul_of_nonneg_left hc (by norm_num))
  rw [device_length,guardedCost]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg q),Nat.cast_nonneg (α:=ℝ) s]

theorem device_error (hK : 0 < K) (b a q : ℕ) (P : Circuit H)
    (h : n ≤ span a H N) (hF : Controls C F) (d : Digit (K+b^2)) (v w : Space n) :
    ‖run (device K b a q P F) (ReachPad (port K b h) (tagged (off d) v)) -
      ReachPad (port K b h) (tagged (off d) w)‖ =
      if d.val ≤ b^2 then ‖run (machine a q P C) (ReachPad h v) - ReachPad h w‖ else ‖v-w‖ := by
  rw [device,power_error hK b 1 h (selected_controls a q P hF)]
  have he : copies (machine a q P C) 1 = machine a q P C := by
    rw [copies_succ]
    rfl
  rw [he]

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Unit
section

/-! Length flags, matrix packets and the physical target word all preserve unit norm. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

open Matrix ShearGatesWords HighestWeight
open Tableaux (Word)
open Arithmetic (work)
open scoped ShearGatesPhysical
variable {g r d τ j u l : ℕ}

theorem packet_size (hb : 2 ≤ b) (k : Fin (l+1)) (H : Block b (j+3)) (x : Word k.val b → ℂ) :
    ‖packet hb k H x‖ = ‖(WithLp.toLp 2 x : V k.val b)‖ := by
  have he : packet hb k H 0 = 0 := by simp [packet,TensorCall.fixedSrc]
  simpa only [he,sub_zero] using packet_norm hb k H x 0

theorem mass {T : HighestWeight.Mat b} (h : T ∈ unitary (HighestWeight.Mat b)) (v : V k b) :
    ‖(WithLp.toLp 2 (powerMatrix k T *ᵥ v.ofLp) : V k b)‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  exact TensorCall.tensor_mass h v.ofLp

theorem source_unit [NeZero u] (hb : 2 ≤ b) (G : Group u b q j) (H : Block b (j+3)) :
    ‖G.src hb H‖ = 1 := by
  rw [Group.src,packet_size]
  exact (encodeWord_norm G.e G.x).trans G.hx

theorem target_unit [NeZero u] (hb : 2 ≤ b) (G : Group u b q j) (H : Block b (j+3)) :
    ‖G.dst hb H‖ = 1 := by
  rw [Group.dst,packet_size,← word_target,mulVec_mulVec,← word_lifted_act,← mulVec_mulVec]
  exact (mass (lifted_unitary G.e G.dual G.t G.hs) (encodeWord G.e G.x)).trans
    ((encodeWord_norm G.e G.x).trans G.hx)

theorem packet_unit (hr : 0 < r) (hb : 2 ≤ b) (z : ℤ) (Y : Frame g r b q d τ) :
    let x : Request K g r b q d τ := .inl Y
    ‖source hb z x‖ = 1 ∧ ‖target hb z x‖ = 1 := by
  let _ : NeZero r := ⟨hr.ne'⟩
  dsimp only [source,target,guarded,payload,tagged]
  rw [LinearIsometry.norm_map,LinearIsometry.norm_map]
  exact ⟨source_unit hb Y.group (Y.control z),target_unit hb Y.group (Y.control z)⟩

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Print
section

/-! One binary machine prints the same matrix load, the physical copies, inverse load and reset at each slot. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

open TMPlaceCore (fast_unsigned)
open SmallUniform (uniform_place binary_k widen_uniform)
variable {w a n' K' b' q' g' M : ℕ → ℕ}
variable {P : ∀ z, Circuit (w z)} {D : ∀ z, Circuit (n' z+1)}

def shift (p : ℕ × ℕ × ℕ) := offset p.1 p.2.1 p.2.2

theorem shift_fast : Fast (fun z : (ℕ × ℕ × ℕ) × ℕ => shift z.1 z.2) := by
  have h := fast_id (α:=(ℕ × ℕ × ℕ) × ℕ)
  exact A2TM.choose (EffectiveLibraryBinary.nat_lt.comp (h.snd.pair h.fst.snd.fst))
    (nat_add.comp (h.fst.fst.pair h.snd)) h.fst.snd.snd

theorem embed_uniform (ha : Fast a) (hn : Fast n') (hm : Fast M) (h : ∀ z, a z+n' z ≤ M z)
    (hd : Uniform parameters (fun z => n' z+1) D) :
    Uniform parameters (fun z => M z+1) (fun z => embedded (field (a z) (h z)) (D z)) := by
  have hk := binary_k D
  have hT := nat_add.comp (hm.pair (fast_const 1))
  have hs := ha.pair (hn.pair hm)
  exact uniform_place (a:=fun z => a z+(M z-(a z+n' z))) (u:=fun z => M z+1) hd
    (fun z => flagAt (field (a z) (h z))) (fun z => (a z,n' z,M z)) shift shift_fast
    (fun z => flag_wire (h z)) ((fast_unsigned.comp hT).apply (u:=Prod.fst) hk)
    (hs.apply (u:=Prod.fst) hk)

theorem span_fast (ha : Fast a) (hw : Fast w) (hn : Fast n') :
    Fast (fun z => span (a z) (w z) (n' z)) := by
  have h := nat_add.comp (ha.pair hn)
  have he : (fun z => span (a z) (w z) (n' z)) =
      (fun z => if w z < a z+n' z then a z+n' z else w z) := by
    funext z
    unfold span
    split
    · exact max_eq_right (by omega)
    · exact max_eq_left (by omega)
  rw [he]
  exact A2TM.choose (EffectiveLibraryBinary.nat_lt.comp (hw.pair h)) h hw

theorem selected_uniform (ha : Fast a) (hw : Fast w) (hn : Fast n')
    (hq : Fast q') (hq₁ : ∀ z, 1 ≤ q' z)
    (hp : Uniform parameters w P) (hd : Uniform parameters (fun z => n' z+1) D) :
    Uniform parameters (fun z => span (a z) (w z) (n' z)+1)
      (fun z => selected (a z) (q' z) (P z) (D z)) := by
  have hm := span_fast ha hw hn
  exact around_uniform hm (widen_uniform hp hm (fun z => Nat.le_max_left _ _))
    (embed_uniform ha hn hm (fun z => Nat.le_max_right _ _) (SmallAmplifyTM.uniform_copies hd hq hq₁))

theorem device_uniform (hk : Fast K') (hb : Fast b') (ha : Fast a) (hw : Fast w) (hn : Fast n')
    (hq : Fast q') (hq₁ : ∀ z, 1 ≤ q' z)
    (hp : Uniform parameters w P) (hd : Uniform parameters (fun z => n' z+1) D) :
    let m := fun z => room (K' z + b' z ^ 2) (span (a z) (w z) (n' z))
    let U := fun z => device (K' z) (b' z) (a z) (q' z) (P z) (D z)
    Fast m ∧ Uniform parameters m U ∧ Uniform parameters m (fun z => dagger (U z)) :=
  uniform_program hk hb (span_fast ha hw hn) (fast_const 1) (fun _ => le_rfl)
    (selected_uniform ha hw hn hq hq₁ hp hd)

theorem full_groups_uniform (hg : Fast g') (hg₁ : ∀ z, 1 ≤ g' z)
    (hk : Fast K') (hb : Fast b') (ha : Fast a) (hw : Fast w) (hn : Fast n')
    (hq : Fast q') (hq₁ : ∀ z, 1 ≤ q' z)
    (hp : Uniform parameters w P) (hd : Uniform parameters (fun z => n' z+1) D) :
    let m := fun z => g' z * room (K' z + b' z ^ 2) (span (a z) (w z) (n' z))
    let U := fun z => grouped (g' z) (K' z) (b' z) 1 (selected (a z) (q' z) (P z) (D z))
    Uniform parameters m U ∧ Uniform parameters m (fun z => dagger (U z)) :=
  uniform_groups hg hg₁ hk hb (span_fast ha hw hn) (fast_const 1) (fun _ => le_rfl)
    (selected_uniform ha hw hn hq hq₁ hp hd)

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Load
section

/-! Conjugate by one common reversible matrix loader on both ends. The same gate list acts on arbitrary payloads. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

open BitCircuit (width code HasCost Encoding)
open Arithmetic (loadCost)
variable {H a M s : ℕ} {A B : Type} [Encoding A] [Encoding B] {P : Circuit H}

def Loads (f : A → B) (n : ℕ) (P : Circuit H) (hi : width A + n ≤ H)
    (ho : width A + (width B+n) ≤ H) : Prop :=
  ∀ (x : A) (v : Space n), run P (ReachPad hi (tagged (code x) v)) =
    ReachPad ho (tagged (code x) (tagged (code (f x)) v))

theorem loader (f : A → B) (n : ℕ) (hf : HasCost f s) :
    ∃ H, ∃ hi : width A+n ≤ H, ∃ ho : width A+(width B+n) ≤ H, ∃ P : Circuit H,
      H ≤ width A+n+loadCost A B n s ∧ P.length ≤ loadCost A B n s ∧ Loads f n P hi ho := by
  obtain ⟨H,hi,ho,hH,_,P,hp,h⟩ := Arithmetic.load (X:=A × Space n) f hf Prod.fst Prod.snd
  exact ⟨H,hi,ho,P,hH,hp,fun x v => h (x,v)⟩

theorem loaded_state {u : Space k} {x : Space n} {t : Bits a}
    (hi : k ≤ H) (ho : a+n ≤ H) (hw : n ≤ N)
    (h : run P (ReachPad hi u) = ReachPad ho (tagged t x)) :
    run (widen (Nat.le_max_left H (a+N)) P) (ReachPad (hi.trans (Nat.le_max_left H (a+N))) u) =
      ReachPad (Nat.le_max_right H (a+N)) (tagged t (ReachPad hw x)) := by
  rw [← ReachPad_comp hi (Nat.le_max_left H (a+N)),widen_run,h,ReachPad_comp]
  rw [← ReachPad_comp (Nat.add_le_add_left hw a) (Nat.le_max_right H (a+N))]
  exact congrArg (ReachPad (Nat.le_max_right H (a+N))) (Reach.pad_front hw t x)

theorem active_error (q : ℕ) (C : Circuit N) (u v : Space k) (x y : Space n) (t : Bits a)
    (hi : k ≤ H) (ho : a+n ≤ H) (hw : n ≤ N)
    (hu : run P (ReachPad hi u) = ReachPad ho (tagged t x))
    (hv : run P (ReachPad hi v) = ReachPad ho (tagged t y)) :
    let h := hi.trans (Nat.le_max_left H (a+N))
    ‖run (machine a q P C) (ReachPad h u) - ReachPad h v‖ =
      ‖run (copies C q) (ReachPad hw x) - ReachPad hw y‖ := by
  intro h
  rw [machine,around_defect,loaded_state hi ho hw hu,loaded_state hi ho hw hv,on_field,
    ← map_sub,LinearIsometry.norm_map]
  unfold tagged
  rw [← map_sub,LinearIsometry.norm_map]

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Timed
section

/-! The concrete length and loaded-matrix gate list satisfies the physical real-time cell specification. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

open Arithmetic (work gain output)
open BitCircuit (width code)
open PulseCompact (payloadWidth totalWidth)
open scoped ShearGatesPhysical
variable {H g r d : ℕ} {P : Circuit H} {δ ε : ℝ} {z : ℤ}

abbrev inletBits (r d : ℕ) := width (Arithmetic.Input r (2*d) (ticks d))
abbrev payload (r b d : ℕ) := payloadWidth r b (2*d) (ticks d)
abbrev packetBits (b d : ℕ) := widthAt b (work d+ticks d)
abbrev table (r b d : ℕ) (z : ℤ) := output (r:=r) (κ:=2*d) (τ:=ticks d) b (work d) z
abbrev spanAt (r d H N : ℕ) := span (inletBits r d) H N

theorem child_pad (hi : payload r b d ≤ H) (N : ℕ) :
    payload r b d ≤ spanAt r d H N := hi.trans (Nat.le_max_left _ _)

theorem real_step (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d) (hb : 2 ≤ b)
    (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1)
    (ha : |gain r q (2*d) (work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹)
    {hi : payload r b d ≤ H} {ho : inletBits r d + packetBits b d ≤ H}
    {hw : packetBits b d ≤ N}
    (hp : Loads (table r b d z) (TensorCall.InputWidth (b^2) b) P hi ho)
    (hc : Solves hb hw C δ) (x : Timed g r b q d) :
    ‖run (machine (inletBits r d) q P C) (ReachPad (child_pad hi N) (timedSrc hb x)) -
      ReachPad (child_pad hi N) (timedDst hb x)‖ ≤ margin r b q d δ := by
  let _ : NeZero r := ⟨hr.ne'⟩
  refine (active_error q C (timedSrc hb x) (timedDst hb x)
    (x.group.src hb (x.control z)) (x.group.dst hb (x.control z)) (code x.reg)
    hi ho hw (hp x.reg (x.group.initial hb)) (hp x.reg (x.group.final hb))).trans_le ?_
  exact solve_word hc hq x.group (x.safe hr hq hd hbd hm ha) (by unfold slack; positivity)

theorem cell (g : ℕ) (hK : 0 < K) (hr : 0 < r) (hq : 0 < q) (hd : 1 ≤ d)
    (hrb : 2*r ≤ b) (hb : 2 ≤ b) (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1)
    (ha : |gain r q (2*d) (work d) z - (denom r d)⁻¹| ≤ ((2:ℝ)^d)⁻¹)
    {hi : payload r b d ≤ H} {ho : inletBits r d + packetBits b d ≤ H}
    {hw : packetBits b d ≤ N}
    (hp : Loads (table r b d z) (TensorCall.InputWidth (b^2) b) P hi ho)
    (hc : Solves hb hw C δ) (hf : Controls C F) (hε : 0 ≤ ε) (he : margin r b q d δ ≤ ε) :
    CellWorks hrb hb (port K b (child_pad hi N)) (device K b (inletBits r d) q P F) g q ε := by
  apply cell_gate
  refine guarded_error hK 1 (child_pad hi N) (selected_controls (inletBits r d) q P hf)
    Timed.k (timedSrc hb) (timedDst hb) hε ?_
  intro x
  rw [copies_succ]
  exact (real_step hr hq hd hb hbd hm ha hp hc x).trans he

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Digital Pulse Edge TM Guard Actual
section

/-! Physical instances of the same lists used by the binary compiler. Count each controlled call before multiplying its length. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

open Arithmetic (work digits Price stageLoad output_cost bankWord prepare extent key)
open PulseCompact (totalWidth)
open scoped ShearGatesPhysical
variable {g r d : ℕ}

def actual (K g q d : ℕ) (hrb : 2*r ≤ b) (hb : 2 ≤ b)
    (z : ℤ) (cost δ ε : ℝ) : Prop :=
  ∃ H N, ∃ P : Circuit H, ∃ C : Circuit N, ∃ F : Circuit (N+1),
    ∃ hi : payload r b d ≤ H, ∃ ho : inletBits r d + packetBits b d ≤ H,
    ∃ hw : packetBits b d ≤ N,
    let U := device K b (inletBits r d) q P F
    Loads (table r b d z) (TensorCall.InputWidth (b^2) b) P hi ho ∧
    H ≤ payload r b d + stageLoad r b (2*d) (ticks d) (work d) ∧
    P.length ≤ stageLoad r b (2*d) (ticks d) (work d) ∧
    (C.length:ℝ) ≤ cost ∧ Solves hb hw C δ ∧ Controls C F ∧ F.length ≤ 22*C.length ∧
    U.length = 2*(compareDigit (K+b^2) (b^2+1)).length + 2*P.length + q*F.length ∧
    (U.length:ℝ) ≤ guardedCost (K+b^2) (Price r b q d (ticks d) cost) ∧
    CellWorks hrb hb (port K b (child_pad hi N)) U g q ε

theorem actual_cells {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ Z : Arithmetic.Request → ℤ, Fast Z ∧ Uniform parameters extent (prepare Z) ∧
      Uniform parameters extent (fun k => dagger (prepare Z k)) ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (K g r b q : ℕ) (L : ℝ) (hrb : 2*r ≤ b) (hb : 2 ≤ b),
      0 < K → 0 < r → 0 < q → 1 ≤ L → 7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      let d := digits A c L
      actual K g q d hrb hb (bankWord Z (key r q d)).toInt
        (directCharge F B s E b σ A c L) (Real.exp (-(A+c+2)*L)) (Real.exp (-A*L)) := by
  obtain ⟨Z,hZ,hp,hi,hg⟩ := coefficient_plan
  obtain ⟨F,B,s,E,hF,hB,h⟩ := direct_accepts hσ hA (by linarith : 0 < c)
  refine ⟨Z,hZ,hp,hi,F,B,s,E,hF,hB,?_⟩
  intro K g r b q L hrb hb hK hr hq hL hL' he hq' d
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hu : 0 < (A+2+4*c+2)/Real.log 2 := by positivity
  obtain ⟨hd,hrd,hbd,hqd,hm,hδ⟩ := fractional hA hc hL (by linarith) hrb hb hq he hq'
  have hz := hg r q d hr hq hrd hqd
  let z := (bankWord Z (key r q d)).toInt
  obtain ⟨N,hw,C,T,hc',ht,hctl,hsol⟩ := one_list (h b (work d+ticks d) L hb hL he
    (clock_bound_width hA hc hL hL'))
  obtain ⟨H,h₁,h₂,P,hH,hp',hload⟩ := loader (table r b d z) (TensorCall.InputWidth (b^2) b)
    (output_cost r b (ticks d) (work d) z (by omega : 1 ≤ 2*d))
  exact ⟨H,N,P,C,T,h₁,h₂,hw,hload,hH,hp',hc',hsol,hctl,ht,device_length _ _ _ _ _ _,
    device_cost K b (inletBits r d) q hp' hc' ht,
    cell g hK hr hq hd hrb hb hbd hm hz hload hsol hctl (Real.exp_pos _).le hδ⟩

end FourierSchur.DigitalPulse.Edge.Guard

end
end
