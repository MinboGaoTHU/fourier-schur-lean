import FourierSchur.ExteriorPowers.ExteriorJoinJoint
import FourierSchur.AlphabetCircuits.ActiveKeysPulse
import FourierSchur.AlphabetCircuits.ScheduleTM
import FourierSchur.Uniformity.BranchBchRate
import FourierSchur.Interactions.ShareNarrow
import FourierSchur.ExteriorPowers.ExteriorDualWoven
import FourierSchur.PulseCircuits.VacuaStability
import FourierSchur.AlphabetCircuits.SourceMachine
import FourierSchur.PulseGeneration.PathAccept
import FourierSchur.PulseCircuits.PortIntro

-- Main Swap One
section

/-! A positive pulse on a one-letter alphabet, with the returned masks,
the same signed clock, the same relative error and exactly six extra gates. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.MainSwap.One
open Model Model.Generation
open scoped Classical
open QueryPhysical (Controls Sections Words Supported fits pulse)
open PulseSlot.Variable.Physical.Query.Wire (nativeState nativeWidth nativeCode native_norm)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open ExteriorJoin (SwapAction)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n m K j p N k l : ℕ} {t δ : ℝ}
open QueryPhysical (left right)
open QueryPrecision (interaction evolution)
variable {c : Controls p 1}
open TMAdjoint (uniform_append uniform_dagger)
variable {h : nativeWidth p 4 2 ≤ N} {W P : ℕ → ℕ}
variable {U : Circuit N} {D : ∀ z, Circuit (W z)}

def device (h : nativeWidth p 4 2 ≤ N) (U : Circuit N) : Circuit N :=
  frame h ++ U ++ dagger (frame h)

theorem cost (h : nativeWidth p 4 2 ≤ N) (U : Circuit N) :
    (device h U).length = U.length + 6 := by
  rw [device,List.length_append,List.length_append,dagger_cost]
  change 3 + U.length + 3 = _
  omega

theorem action (h : nativeWidth p 4 2 ≤ N) (hU : SwapAction U p 4 2 δ) :
    SwapAction (device h U) p 1 1 δ := by
  obtain ⟨_,hu⟩ := hU
  refine ⟨room h,?_⟩
  intro v t hv hc ht
  have hp := hu (lift v) t (legal hv) (by
    intro d hd
    obtain ⟨c,rfl,hc'⟩ := inherited v hd
    exact hc c hc') ht
  rw [commute t (fun c h => (hc c h).1)] at hp
  have he : ‖nativeState (lift v)‖ = ‖nativeState v‖ := by
    rw [← LinearIsometry.norm_map (ReachPad h),← frame_state,LinearIsometryEquiv.norm_map,
      LinearIsometry.norm_map]
  rw [he,defect] at hp
  rw [defect,device,run_append,run_append,frame_state,run_dagger]
  rw [← LinearIsometryEquiv.norm_map (run (frame h)),map_sub,
    LinearIsometryEquiv.apply_symm_apply,frame_state]
  exact hp

theorem uniform (hw : Fast W) (hp : Fast P)
    (h : ∀ z, nativeWidth (P z) 4 2 ≤ W z)
    (hu : Generation.Uniform parameters W D) :
    Generation.Uniform parameters W (fun z => device (h z) (D z)) :=
  uniform_append (uniform_append (frame_uniform hw hp h) hu)
    (uniform_dagger (frame_uniform hw hp h))

end FourierSchur.MainSwap.One

end
end

-- Exterior Dual Row Budget
section

/-! A hybrid estimate on the physical tensor bank. Only slices of the
ideal intermediate states are tested, never perturbed states. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Sparse
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open Hot (bankLayout batch)
open Control (run_place)

abbrev RowSpace (m w : ℕ) := Space (m*(w+1))
def part (i : Fin m) (w : ℕ) := bankLayout (Hot.rows m (w+1)) i

def SliceBound (V : Circuit (w+1)) (δ : ℝ) (i : Fin m) (x y : RowSpace m w) :=
  ∀ t, ‖run V (split (part i w) x t) - split (part i w) y t‖ ≤
    δ * ‖split (part i w) x t‖

theorem row_bound {V : Circuit (w+1)} {δ : ℝ} (hd : 0 ≤ δ) (i : Fin m)
    (x y : RowSpace m w) (he : SliceBound V δ i x y) :
    ‖run (place (part i w) V) x - y‖ ≤ δ * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))).mp
  rw [run_place,← (split (part i w)).norm_map (_-_),
    ← (split (part i w)).norm_map x,map_sub,PiLp.norm_sq_eq_of_L2,
    mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [PiLp.sub_apply,extend_block,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (he j) _

theorem sweep_bound (V : Circuit (w+1)) {δ : ℝ} (hd : 0 ≤ δ) (l : List (Fin m))
    (X : ℕ → RowSpace m w) (s : ℝ) (hs : ∀ j, ‖X j‖ ≤ s)
    (h : ∀ j (hj : j < l.length), SliceBound V δ l[j] (X j) (X (j+1))) :
    ‖run (batch (Hot.rows m (w+1)) (fun _ => V) l) (X 0) - X l.length‖ ≤
      (l.length:ℝ) * (δ*s) := by
  induction l generalizing X with
  | nil => simp [batch,run]
  | cons i l ih =>
    change ‖run (place (part i w) V ++ batch (Hot.rows m (w+1)) (fun _ => V) l)
      (X 0) - X (l.length+1)‖ ≤ _
    have hu := row_bound hd i (X 0) (X 1) (h 0 (by simp))
    have hv := ih (fun j => X (j+1)) (fun j => hs _) (fun j hj =>
      h (j+1) (by simpa [List.length_cons]))
    rw [run_append,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ (δ*s)]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (run (batch (Hot.rows m (w+1)) (fun _ => V) l) (X 1)) _).trans ?_
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact add_le_add (hu.trans (mul_le_mul_of_nonneg_left (hs _) hd)) hv

theorem process_error (a : Frame p 1 m K) (V : Circuit (w+1))
    (X : ℕ → RowSpace m w) {δ : ℝ} (hd : 0 ≤ δ) (s : ℝ) (hs : ∀ j, ‖X j‖ ≤ s)
    (h : ∀ i : Fin m, SliceBound V δ i (X i.val) (X (i.val+1))) :
    let U := process m K p V
    let x := encodeFrame a w (X 0)
    let y := encodeFrame a w (X m)
    ‖run U x - y‖ ≤ m * (δ*s) ∧ ‖run (dagger U) y - x‖ ≤ m * (δ*s) := by
  intro U x y
  rw [reverse_distance,and_self]
  unfold U x y
  rw [process_run,← map_sub,LinearIsometry.norm_map]
  have he := sweep_bound V hd (List.finRange m) X s hs (fun i hi => by
    have him : i < m := by simpa using hi
    simpa using h ⟨i,him⟩)
  rw [List.length_finRange] at he
  exact he

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Exterior Join Printer
section

/-! Binary printers, exact call count and the local resource budget of the physical circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState nativeWidth native_norm)
open ElementaryFixed (W quant)
open BitCircuit (code)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n r p k l j b K N M : ℕ}

open OriginalAlphabet (padJoint pairWords padJoint_read padJoint_out)
open ExteriorMask (ctrl mask double)
open ExteriorDual (attach supported dataWidth pulse unstar woven)
open PulseSlot.Variable.Physical.Query.Wire (dictionary dictionary_read)
open SmallCycleControl (tagged)
open OriginalAlphabet.RowMove (tagged_ket)
open ExteriorCompress (longSlice longWidth long_le)
open SmallUniform (digitInput widen widen_length widen_run widen_uniform carry_uniform)
open SmallValid (bits)
variable {D m : ℕ} {ε : ℝ}
open ExteriorDual (chain stepCircuit unscaled step_error chain_error occupiedCount)
open OriginalAlphabet.Retained (evolution)
open PulseSlot.Signed (decode)
open SchurControl (carry)
variable {U : Circuit N} {t : ℝ}
open ExteriorCompress (total hodge physical_open loaded)
open ExteriorDual (pulse_degree)
open OriginalAlphabet.ClockLift.Stripe (pad)
open DigitalPulse.Edge.Guard (Trace primitive inverted both_sides)
open OriginalAlphabet.GridPrinter (fadd fmul)
open TMAdjoint (uniform_append uniform_dagger)
open ExteriorCompress (level total_fast hodge_print hodge_limit total_limit)
open SmallUniform (nplus nprod index_fast)
variable {P S H R B C A : ℕ → ℕ}

theorem front_fast (hp : Fast P) (hs : Fast S) (hr : Fast R) :
    Fast (fun z => front (P z) (S z) (R z)) :=
  nplus (time_fast hp) (nprod hs (index_fast.comp (nplus hr hr)))

theorem base_fast (hp : Fast P) (hs : Fast S) (hr : Fast R) :
    Fast (fun z => baseWidth (P z) (S z) (R z)) :=
  nplus (front_fast hp hs hr) (total_fast hr)

theorem area_fast (hp : Fast P) (hs : Fast S) (hh : Fast H)
    (hr : Fast R) (hb : Fast B) (ha : Fast A) :
    Fast (fun z => area (P z) (S z) (H z) (R z) (B z) (A z)) :=
  nplus (nplus (base_fast hp hs hr)
    (nplus (nplus (nplus (nplus (short_fast hp hs (nprod hr hr) (nplus hr hr))
      (wide_fast hp hh hb)) (fast_const 2)) (fast_const 2)) (fast_const 3)))
    (nplus (head_fast hp hh) ha)

theorem phase_print (hp : Fast P) (hs : Fast S) (hr : Fast R)
    (hrp : ∀ z, 0<R z) (dual : Bool) :
    Uniform parameters (fun z => baseWidth (P z) (S z) (R z))
      (fun z => phaseGate (P z) (S z) (hrp z) dual) := by
  cases dual
  · exact OriginalAlphabet.ActiveKeys.idle (base_fast hp hs hr)
  exact carry_uniform (hodge_print hr hrp).1 (front_fast hp hs hr)

theorem full_print {V : ∀ z, Circuit (A z)} (hp : Fast P) (hs : Fast S) (hh : Fast H)
    (hr : Fast R) (hb : Fast B) (ha : Fast A) (hm : Fast C)
    (hrp : ∀ z, 0<R z) (hk : ∀ z, S z ≤ H z) (hl : ∀ z, R z*R z ≤ H z)
    (he : ∀ z, R z+R z ≤ B z) (hu : Uniform parameters A V) (dual : Bool) :
    let W := fun z => area (P z) (S z) (H z) (R z) (B z) (A z)
    let F := fun z => full (P z) (C z) (hrp z) (hk z) (hl z) (he z) dual (V z)
    Fast W ∧ Uniform parameters W F ∧ Uniform parameters W (fun z => dagger (F z)) := by
  intro W F
  have hw := area_fast hp hs hh hr hb ha
  have hv := phase_print hp hs hr hrp dual
  have ht : Uniform parameters
      (fun z => transferWidth (P z) (S z) (R z*R z) (H z) (R z+R z) (B z))
      (fun z => transfer (P z) (hk z) (hl z) (he z)) :=
    (transfer_print hp hs (nprod hr hr) hh (nplus hr hr) hb hk hl he).2
  have hj := repeat_print hp hh hm ha (fun z => (Nat.mul_pos (hrp z) (hrp z)).trans_le (hl z)) hu dual
  have hg : Uniform parameters W
      (fun z => entrance (P z) (A z) (hrp z) (hk z) (hl z) (he z) dual) := by
    exact uniform_append (widen_uniform hv hw (fun z => by unfold area;omega))
      (widen_uniform ht hw (fun z => by unfold area;omega))
  have hf : Uniform parameters W F := uniform_append
    (uniform_append hg (widen_uniform hj hw (fun z => fit_called _ _ _ _ _ _)))
    (uniform_dagger hg)
  exact ⟨hw,hf,uniform_dagger hf⟩

def fee (p k K r b m : ℕ) :=
  2*(50000*r^2*level r^3 + (48 + inputWidth p k r + 2*wide p K b)) +
    m*2 + K*(p+3)

theorem full_fee (p m : ℕ) (hr : 0<r) (hk : k ≤ K) (hl : r*r ≤ K)
    (h : r+r ≤ b) (dual : Bool) (U : Circuit N) :
    (full p m hr hk hl h dual U).length ≤ fee p k K r b m + m*U.length := by
  have hp : (phaseGate p k hr dual).length ≤ 50000*r^2*level r^3 := by
    cases dual
    · exact Nat.zero_le _
    exact (SchurControl.length _ _).trans_le (hodge_limit hr)
  have ht : (transfer p hk hl h).length ≤ 48 + inputWidth p k r + 2*wide p K b :=
    transfer_bound _ _ _ _
  have hc := repeat_fee p K m dual U
  rw [Nat.mul_add] at hc
  rw [full,List.length_append,dagger_cost,List.length_append,entrance,
    List.length_append,widen_length,widen_length,widen_length,fee]
  omega

end FourierSchur.ExteriorJoin

end
end

-- Main Swap Whole
section

/-! One printer covers all positive alphabets, including the scalar case.
The threshold test changes only the three-gate preparation and its inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open ExteriorJoin (SwapAction)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open EffectiveLibraryBits SmallUniform
open SmallEraseTM (parameters)
variable {t d L A : ℕ} {p C c : ℝ}
variable {w J F : ℕ → ℕ} {D : ∀ x, Circuit (w x)}
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
open QueryPhysical (Library Billed squares squares_append)
open Recursion (radius weight radius_nonneg radius_one)
variable {T r e g : ℕ} {B S R : ℝ} {cs : List ℕ}
open OriginalAlphabet.PulseAddress (guard guard_uniform)
open TMAdjoint (uniform_append uniform_dagger)

def Whole (p C : ℝ) (d : ℕ) (D : ∀ z, Circuit (w z)) :=
  ∀ a t : ℕ, 1 ≤ a → 1 ≤ t → (a:ℝ) ≤ Real.exp t →
    ((D (Nat.pair a t)).length:ℝ) ≤ price p C d a t ∧
    SwapAction (D (Nat.pair a t)) (32*t) (a^2) a (Real.exp (-(t:ℝ)))

theorem Whole.legal (h : Whole p C d D) : Legal p C d D := by
  intro a t ha ht
  have hg : 1 ≤ t := by
    by_contra! hz
    rw [show t = 0 by omega,Nat.cast_zero,Real.exp_zero] at ht
    have h : (2:ℝ) ≤ a := by exact_mod_cast ha
    linarith
  exact h a t (by omega) hg ht

theorem two_le_width (ha : 2 ≤ a) (b : ℕ) :
    nativeWidth b 4 2 ≤ nativeWidth b (a^2) a := by
  have h : 4 ≤ a^2 := Nat.pow_le_pow_left ha 2
  unfold nativeWidth
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (Nat.clog_mono_right _ ha))

theorem price_change (hp : 2 ≤ p) (hC : 0 < C) (ha : 1 ≤ a) (ht : 1 ≤ t) :
    price p C d (max 2 a) t + 6 ≤ price p ((2:ℝ)^p*C + 6) d a t := by
  have ht₁ : (1:ℝ) ≤ t := by exact_mod_cast ht
  have ha₁ : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h₀ : 0 ≤ p := by linarith
  have h : ((max 2 a:ℕ):ℝ)^p ≤ 2^p * (a:ℝ)^p := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : max 2 a ≤ 2*a)) h₀
  have h₁ : 1 ≤ (a:ℝ)^p * (t:ℝ)^d :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow ha₁ h₀) (one_le_pow₀ ht₁)
  unfold price
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ C * (t:ℝ)^d),h₁]

theorem apply_frame (h : nativeWidth (32*t) 4 2 ≤ n)
    (ha : 1 ≤ a) (hs : SwapAction U (32*t) ((max 2 a)^2) (max 2 a) (Real.exp (-(t:ℝ)))) :
    let V := if decide (a = 1) then One.frame h else []
    (V ++ U ++ dagger V).length ≤ U.length + 6 ∧
    SwapAction (V ++ U ++ dagger V) (32*t) (a^2) a (Real.exp (-(t:ℝ))) := by
  by_cases hh : a = 1
  · subst a
    exact ⟨(One.cost h U).le,One.action h hs⟩
  simp only [max_eq_right (by omega : 2 ≤ a)] at hs
  simp only [hh,decide_false,Bool.false_eq_true,if_false,dagger,List.nil_append,List.reverse_nil,List.map_nil,
    List.append_nil]
  exact ⟨Nat.le_add_right _ _,hs⟩

theorem whole_book (hp : 2 ≤ p) (hyp : Hypothesis p) :
    ∃ (C : ℝ) (d : ℕ) (w : ℕ → ℕ) (D : ∀ z, Circuit (w z)),
      0 < C ∧ Fast w ∧ Generation.Uniform parameters w D ∧
      Generation.Uniform parameters w (fun z => dagger (D z)) ∧ Whole p C d D := by
  obtain ⟨C,d,hC,h⟩ := primitive hp hyp
  obtain ⟨D,hw,hf,_,ha⟩ := h alphabet steps alphabet_fast steps_fast
    (fun _ => le_max_left _ _) steps_pos steps_fit
  let W := fun z => frame (alphabet z) (steps z) + reserve p C d (alphabet z) (steps z)
  have h₁ (z : ℕ) : nativeWidth (32*steps z) 4 2 ≤ W z :=
    (two_le_width (show 2 ≤ alphabet z from le_max_left _ _) _).trans (Nat.le_add_right _ _)
  let test := fun z : ℕ => decide (z.unpair.1 = 1)
  let V := guard test (fun z => One.frame (h₁ z))
  have ht : Fast test := EffectiveLibraryBinary.nat_eq.comp (TMPair.unpair.fst.pair (fast_const 1))
  have hv : Generation.Uniform parameters W V := guard_uniform ht hw
    (One.frame_uniform hw (nprod (fast_const 32) steps_fast) h₁)
  have hu := uniform_append (uniform_append hv hf) (uniform_dagger hv)
  refine ⟨(2:ℝ)^p*C + 6,d,W,_,by positivity,hw,hu,uniform_dagger hu,?_⟩
  intro a t ha₁ ht₁ hfit
  let z := Nat.pair a t
  have h₂ : alphabet z = max 2 a := by simp [alphabet,z]
  have h₃ : steps z = t := by
    have h₄ : max 2 a ≤ 2^(2*t) := by
      apply max_le
      · exact Nat.le_self_pow (by omega) _
      exact_mod_cast hfit.trans (clock_bound t)
    unfold steps
    rw [h₂,show z.unpair.2 = t by simp [z],if_pos (Nat.clog_le_of_le_pow h₄)]
  have hd : ((D z).length:ℝ) ≤ price p C d (max 2 a) t ∧
      SwapAction (D z) (32*t) ((max 2 a)^2) (max 2 a) (Real.exp (-(t:ℝ))) := by
    exact (show ∀ b s : ℕ, alphabet z = b → steps z = s →
      ((D z).length:ℝ) ≤ price p C d b s ∧
      SwapAction (D z) (32*s) (b^2) b (Real.exp (-(s:ℝ))) from
      fun _ _ e f => by rw [← e,← f]; exact ha z) _ _ h₂ h₃
  have hV : V z = if decide (a = 1) then One.frame (p:=32*t) (N:=W z)
      (by rw [← h₃]; exact h₁ z) else [] := by
    change (if test z then One.frame (h₁ z) else []) = _
    have he : test z = decide (a = 1) := by simp [test,z]
    rw [he]
    congr 1
    exact (show ∀ s : ℕ, ∀ h' : nativeWidth (32*s) 4 2 ≤ W z, steps z = s →
      One.frame (h₁ z) = One.frame h' from fun s h' e => by subst s; rfl) _ _ h₃
  change ((V z ++ D z ++ dagger (V z)).length:ℝ) ≤ _ ∧ SwapAction (V z ++ D z ++ dagger (V z)) _ _ _ _
  rw [hV]
  obtain ⟨hg,hs⟩ := apply_frame (show nativeWidth (32*t) 4 2 ≤ W z by
    rw [← h₃]; exact h₁ z) ha₁ hd.2
  refine ⟨?_,hs⟩
  refine (Nat.cast_le.mpr hg).trans ?_
  rw [Nat.cast_add,Nat.cast_ofNat]
  exact (add_le_add hd.1 le_rfl).trans (price_change hp hC ha₁ ht₁)

end FourierSchur.MainSwap

end
end

-- Exterior Dual Plug
section

/-! In an exterior row the set-1 letter is the vacuum. Thus one stored
bit, inverted on entry and exit, suffices for the whole auxiliary word. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Sparse
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

def shift (a j : ℕ) := if j < a then j+1 else if j = a then 0 else j

theorem shift_lt (a j : Fin (w+1)) : shift a.val j.val < w+1 := by
  unfold shift
  split_ifs <;> omega

def plug (a : Fin (w+1)) : Equiv.Perm (Fin (w+1)) := by
  let g : Fin (w+1) → Fin (w+1) := fun j => ⟨shift a.val j.val,shift_lt _ _⟩
  have he : Function.Injective g := by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    change shift a.val i.val = shift a.val j.val at hv
    unfold shift at hv
    split_ifs at hv <;> omega
  exact Equiv.ofBijective g ⟨he,Finite.surjective_of_injective he⟩

theorem plug_index (a j : Fin (w+1)) : (plug a j).val = shift a.val j.val := rfl

theorem plug_bit (a : Fin (w+1)) : plug a a = 0 := by
  apply Fin.ext
  simp [plug_index,shift]

def anchored (a : Fin (w+1)) (V : Circuit (w+1)) :=
  [bitNot 0] ++ relabel (plug a) V ++ dagger [bitNot 0]

def pin (a : Fin (w+1)) :=
  (transport (plug a)).trans (run (dagger [bitNot (0 : Fin (w+1))]))

theorem anchor_run (a : Fin (w+1)) (V : Circuit (w+1)) (v : Space (w+1)) :
    run (anchored a V) (pin a v) = pin a (run V v) := by
  rw [anchored,run_append,run_append,pin,LinearIsometryEquiv.trans_apply,run_dagger,
    LinearIsometryEquiv.apply_symm_apply,run_relabel]
  rfl

theorem anchor_cost (a : Fin (w+1)) (V : Circuit (w+1)) :
    (anchored a V).length = V.length+2 := by
  rw [anchored,List.length_append,List.length_append,dagger_cost,relabel_length]
  simp
  omega

theorem anchor_trace (a : Fin (w+1)) {V : Circuit (w+1)} {T : Circuit n}
    {q : ℕ} (h : Trace T V q) : Trace T (anchored a V) q := by
  have he := Trace.join (Trace.join (primitive T [bitNot (0:Fin (w+1))])
    (Trace.permute (plug a) h)) (primitive T (dagger [bitNot 0]))
  rw [Nat.zero_add q] at he
  exact he

theorem anchor_print (hw : Fast W) {A : ∀ z, Fin (W z+1)} (ha : Fast (fun z => (A z).val))
    {V : ∀ z, Circuit (W z+1)} (hv : Uniform parameters _ V) :
    Uniform parameters _ (fun z => anchored (A z) (V z)) := by
  have hi := fast_id (α:=ℕ × ℕ)
  have h := ha.comp hi.fst
  have hf : Fast (fun z : ℕ × ℕ => shift (A z.1).val z.2) :=
    A2TM.choose (nat_lt.comp (hi.snd.pair h)) (fadd hi.snd (fast_const 1))
      (A2TM.choose (nat_eq.comp (hi.snd.pair h)) (fast_const 0) hi.snd)
  have hs := fadd hw (fast_const 1)
  have hx := uniform_not (i:=fun z => (0:Fin (W z+1))) hs (fast_const 0)
  have hu := ClockLift.Stripe.uniform (fun z => plug (A z)) (fun z => shift (A z).val)
    hf (fun _ _ => rfl) hs hv
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hx hu) (TMAdjoint.uniform_dagger hx)

def privateBits (a : Fin (w+1)) (b : Bits (w+1)) : Bits w :=
  fun j => b ((plug a).symm j.succ)

theorem pin_ket (a : Fin (w+1)) (b : Bits (w+1)) :
    pin a (ket b) = ket (Fin.cons (!b a) (privateBits a b)) := by
  rw [pin,LinearIsometryEquiv.trans_apply,transport_ket,run_dagger,
    LinearIsometryEquiv.symm_apply_eq,not_run]
  congr 1
  funext j
  cases j using Fin.cases with
  | zero =>
    have h : (plug a).symm 0 = a := (plug a).symm_apply_eq.mpr (plug_bit a).symm
    simp [Toffoli.flipAt,h]
  | succ j => simp [Toffoli.flipAt,privateBits]

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Exterior Join Vac Sign
section

/-! The sign of a Fisher-Yates choice is the product of the phases of its nonzero distances. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 1000
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
open NandCompiler (ket join zeros)
open SchurControl (carry)
open SmallCycleControl (tagged)
open BitCircuit (code)
open ExteriorDual (rowScale rowSign)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {w r q n m k t N : ℕ} {F G H : ℕ → ℕ}

open SmallLayer (isWord)
open SmallReflection (phase phase_ket weight)
open SmallReflectionTM (reflect_length reflect_run)

def bitSign (x : RoutingRecord.Word w) : ℂ := if x=0 then 1 else -1

theorem isBlank (x : RoutingRecord.Word w) :
    weight (isWord (fun _ : Unit => zeros (w+1)) (join (cosetBit x) (zeros 1))) false =
      bitSign x := by
  have he : (∃ _ : Unit, zeros (w+1) = join (cosetBit x) (zeros 1)) ↔ x = 0 := by
    constructor
    · rintro ⟨_,e⟩
      have hx : cosetBit x = cosetBit (0 : RoutingRecord.Word w) := by
        rw [cosetBit_zero]
        funext i
        rw [← NandCompiler.join_left (cosetBit x) (zeros 1) i,← e]
        rfl
      exact congrArg BitVec.toFin (BitCircuit.Encoding.inj hx)
    rintro rfl
    rw [cosetBit_zero]
    refine ⟨(),NandCompiler.bits_ext ?_ ?_⟩
    · intro i
      rw [NandCompiler.join_left]
      rfl
    intro i
    rw [NandCompiler.join_right]
    rfl
  simp only [weight,isWord,he,bitSign]
  split <;> simp_all

theorem blank_action (x : RoutingRecord.Word w) :
    run (blankPhase false w) (basisPad (testWidth w) (cosetBit x)) =
      bitSign x • basisPad (testWidth w) (cosetBit x) := by
  rw [← basisPad_trailing _ 1, basisPad_eq (Nat.le_add_right (w+1) (1+(w+1))),
    ReachPad_add,blankPhase,reflect_run _ (blank_flag _),phase_ket,isBlank,map_smul]

abbrev choiceWidth (w : ℕ) := w + testWidth w
def choiceSign (w : ℕ) := carry w (blankPhase false w)
theorem choiceFit (w : ℕ) : w+w ≤ choiceWidth w := by unfold choiceWidth testWidth;omega

theorem choice_run (x y : RoutingRecord.Word w) :
    let b := basisPad (choiceWidth w) (join (cosetBit x) (cosetBit y))
    run (choiceSign w) b = bitSign y • b := by
  intro b
  have h : w ≤ testWidth w := by unfold testWidth;omega
  have e : b = tagged (cosetBit x) (basisPad (testWidth w) (cosetBit y)) := by
    unfold b
    rw [basisPad_eq (choiceFit w),basisPad_eq h,← OriginalAlphabet.RowMove.tagged_ket]
    exact OriginalAlphabet.ClockLift.Stripe.pad h _ _
  rw [e,choiceSign,tagged,carry,ShuffleLift.slot_run,blank_action,map_smul]

abbrev signWidth (w : ℕ) := cosetParallelWidth w (choiceWidth w)
def signGate (w : ℕ) := cosetParallel (choiceFit w) (choiceSign w) (2^w)

theorem sign_cell (i : RoutingRecord.Word w) (x y : Fisher.Vec w) :
    let b := basisPad (signWidth w) (cosetDistanceWord x y)
    run (Control.place (cosetPairLayout i (choiceFit w)) (choiceSign w)) b =
      bitSign (y i) • b := by
  intro b
  have e : b = ShuffleLift.slot (cosetPairLayout i (choiceFit w))
      (cosetPairRest i (fun j => cosetBit (x j)) (fun j => cosetBit (y j)))
      (basisPad (choiceWidth w) (join (cosetBit (x i)) (cosetBit (y i)))) :=
    (cosetPair_slot i (choiceFit w) (fun j => cosetBit (x j)) (fun j => cosetBit (y j))).symm
  rw [e,ShuffleLift.slot_run,choice_run,map_smul]

theorem bitSign_eq (i : RoutingRecord.Word w) (y : Fisher.Vec w) (hy : Fisher.Valid y) :
    rowSign (Equiv.swap i (Fisher.reflect y i)) = bitSign (y i) := by
  by_cases h : y i = 0
  · have he : Fisher.reflect y i = i := by
      apply Fin.ext
      rw [Fisher.reflect,Fisher.gap_val,h]
      simp
    simp [he,rowSign,bitSign,h]
  have hs : i ≠ Fisher.reflect y i := by
    intro e
    apply h
    apply Fin.ext
    have hx := congrArg Fin.val e
    rw [Fisher.reflect,Fisher.gap_val] at hx
    have hl : (y i).val ≤ i.val := hy i
    exact Nat.eq_zero_of_le_zero (by omega)
  simp [rowSign,Equiv.Perm.sign_swap hs,bitSign,h]

theorem sign_run_aux (x y : Fisher.Vec w) (hy : Fisher.Valid y) (hk : k ≤ 2^w) :
    let b := basisPad (signWidth w) (cosetDistanceWord x y)
    run (cosetParallel (choiceFit w) (choiceSign w) k) b =
      rowSign (Fisher.block (Fisher.reflect y) 0 k) • b := by
  intro b
  induction k with
  | zero =>
    change b = rowSign (1 : Equiv.Perm (Fin (2^w))) • b
    simp [rowSign]
  | succ k ih =>
    let i : RoutingRecord.Word w := ⟨k,hk⟩
    have he : Fisher.addr w k = i := Fin.ext (Fisher.addr_val hk)

    rw [cosetParallel_next _ _ i,run_append,ih (by omega),map_smul,sign_cell,
      smul_smul,Fisher.block,Nat.zero_add,he]
    rw [← bitSign_eq i y hy,mul_comm]
    simp only [rowSign,map_mul,Units.val_mul,Int.cast_mul]
    rfl

theorem sign_run (x y : Fisher.Vec w) (hy : Fisher.Valid y) :
    let b := basisPad (signWidth w) (cosetDistanceWord x y)
    run (signGate w) b = rowSign (Fisher.block (Fisher.reflect y) 0 (2^w)) • b :=
  sign_run_aux x y hy le_rfl

theorem choice_length (w : ℕ) : (choiceSign w).length = 2*(1+(w+1)*7)+1 := by
  rw [choiceSign,SchurControl.length,blankPhase,reflect_length,test_length]

theorem sign_length (w : ℕ) :
    (signGate w).length = 2^w * (2*(1+(w+1)*7)+1) := by
  rw [signGate,cosetParallel_length,choice_length]

theorem sign_print (hw : A2TM.Small F) :
    Fast (fun z => signWidth (F z)) ∧
      Uniform parameters (fun z => signWidth (F z)) (fun z => signGate (F z)) := by
  have he := A2TMSqrt.power hw
  have hh : Fast (fun z => choiceWidth (F z)) :=
    nplus hw.binary (testWidth_fast.comp hw.binary)
  have hc : Uniform parameters (fun z => choiceWidth (F z)) (fun z => choiceSign (F z)) :=
    carry_uniform (uniform_reindex (uniform_blankPhase false) hw.binary) hw.binary
  exact ⟨cosetParallelWidth_fast hw.binary he hh,
    cosetParallel_print hw.binary he hh (fun _ => choiceFit _)
      (fun _ => by rw [choice_length];omega) (uniform_reindex hc TMPair.unpair.fst)⟩

end FourierSchur.ExteriorJoin

end
end

-- Main Swap Library
section

/-! Actual gate lists for the swap branch. Each occurrence specifies its
clock precision, dimension, physical embedding and control depth. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open ExteriorJoin (SwapAction)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open EffectiveLibraryBits SmallUniform
open SmallEraseTM (parameters)
variable {t d L A : ℕ} {p C c : ℝ}
variable {w J F : ℕ → ℕ} {D : ∀ x, Circuit (w x)}
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
open QueryPhysical (Library Billed squares squares_append)
open Recursion (radius weight radius_nonneg radius_one)
variable {T r e g : ℕ} {B S R : ℝ} {cs : List ℕ}

def library (D : ∀ z, Circuit (w z)) (T r : ℕ) : Library :=
  fun _ a U => ∃ t ≤ T, 1 ≤ t ∧ 1 ≤ a ∧ (a:ℝ) ≤ Real.exp t ∧
    ∃ j ≤ r, parts (D (Nat.pair a t)) a j _ a U

def surcharge (C : ℝ) (d T r : ℕ) : ℝ := 22^r * C * (T:ℝ)^d

theorem surcharge_nonneg (hC : 0 < C) (d T r : ℕ) : 0 ≤ surcharge C d T r := by
  unfold surcharge
  positivity

theorem cell {V : Circuit m} {U : Circuit n} (h : parts V a e n a U) :
    U.length ≤ 22^e * V.length := by
  rcases h.2 with h|h
  · exact block_price h
  · exact (block_price h).trans_eq (by rw [dagger_cost])

theorem occurrence (hC : 0 < C) (hD : Whole p C d D) (h : library D T r n a U) :
    1 ≤ a ∧ (U.length:ℝ) ≤ (a:ℝ)^p * surcharge C d T r ∧
    ∃ t ≤ T, SwapAction (D (Nat.pair a t)) (32*t) (a^2) a (Real.exp (-(t:ℝ))) := by
  obtain ⟨t,ht,ht',ha,he,j,hj,hV⟩ := h
  obtain ⟨hg,hs⟩ := hD _ _ ha ht' he
  refine ⟨ha,?_,t,ht,hs⟩
  have hl : (U.length:ℝ) ≤ 22^j * ((D (Nat.pair a t)).length:ℝ) := by
    exact_mod_cast cell hV
  have hv := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 22) hj
  refine hl.trans ((mul_le_mul hv hg (by positivity) (by positivity)).trans ?_)
  have h₁ : (t:ℝ)^d ≤ (T:ℝ)^d := pow_le_pow_left₀ (by positivity) (by exact_mod_cast ht) _
  unfold price surcharge
  calc
    _ ≤ 22^r * ((a:ℝ)^p * (C*(T:ℝ)^d)) := by gcongr
    _ = _ := by ring

theorem billed_pos (h : Billed (library D T r) U g cs) :
    ∀ a ∈ cs, 1 ≤ a := by
  induction h with
  | gates => simp
  | call h =>
    obtain ⟨_,_,_,ha,_⟩ := h
    simpa using ha
  | seq _ _ ih ig =>
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact ih _ h
    · exact ig _ h

theorem paid_cost (hp : 2 ≤ p) (hC : 0 < C) (hD : Whole p C d D)
    (h : Billed (library D T r) U g cs) (hb : ∀ a ∈ cs, (a:ℝ) ≤ R) :
    (U.length:ℝ) ≤ g + (squares cs:ℝ) * (R^(p-2) * surcharge C d T r) := by
  induction h with
  | gates => simp [squares]
  | @call a U h =>
    obtain ⟨ha,hg,_⟩ := occurrence hC hD h
    have h₀ : 0 < (a:ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hw := Real.rpow_le_rpow h₀.le (hb _ List.mem_cons_self) (sub_nonneg.mpr hp)
    have hs := surcharge_nonneg hC d T r
    simp only [squares,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.cast_zero,zero_add,Nat.cast_pow]
    refine hg.trans ?_
    rw [← mul_assoc,← Real.rpow_two]
    apply mul_le_mul_of_nonneg_right _ hs
    have he : (a:ℝ)^p = (a:ℝ)^(2:ℝ) * (a:ℝ)^(p-2) := by
      rw [← Real.rpow_add h₀, show 2+(p-2)=p by ring]
    rw [he]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  | seq _ _ ih ig =>
    rw [List.length_append,squares_append,Nat.cast_add,Nat.cast_add,Nat.cast_add,add_mul]
    have h₁ := ih fun a h => hb _ (List.mem_append_left _ h)
    have h₂ := ig fun a h => hb _ (List.mem_append_right _ h)
    linarith only [h₁,h₂]

end FourierSchur.MainSwap

end
end

-- Exterior Dual Ledger
section

/-! Count every routine call in every allocated row, including inactive
rows. In the sparse regime r=1 the shared retained time is unchanged
and one group uses b positive swap calls. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Sparse
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

variable {b q t L : ℕ}

def stage (m K p : ℕ) (a : Fin (w+1)) (V : Circuit (w+1)) :=
  process m K p (anchored a V)

theorem stage_trace {T : Circuit n} {V : Circuit (w+1)} (m K p : ℕ) (a : Fin (w+1))
    (h : Trace T V b) : Trace T (stage m K p a V) (m*b) :=
  process_trace m K p (anchor_trace a h)

theorem stage_length (m K p : ℕ) (a : Fin (w+1)) (V : Circuit (w+1)) :
    (stage m K p a V).length = 2*(Directory.circuit m K p 1).length + m*(V.length+2) := by
  rw [stage,process_length,anchor_cost]

theorem stage_paid (a : Fin (w+1)) (V : Circuit (w+1)) (h : 0 < m+K)
    (hw : PulseRoute.widthN (m+K) ≤ R) (hp : p+1 ≤ R) :
    (stage m K p a V).length ≤ 2*(m+K)*Directory.toll R + m*(V.length+2) := by
  simpa only [stage,anchor_cost] using process_price (anchored a V) h hw hp

theorem stage_print {M D P : ℕ → ℕ} (hm : Fast M) (hk : Fast D) (hp : Fast P)
    (hw : Fast W) (hm₁ : ∀ z, 0 < M z) {A : ∀ z, Fin (W z+1)} (ha : Fast (fun z => (A z).val))
    {V : ∀ z, Circuit (W z+1)} (hv : Uniform parameters _ V) :
    let D₀ := fun z => span (M z) (D z) (P z) (W z)
    let F := fun z => stage (M z) (D z) (P z) (A z) (V z)
    Fast D₀ ∧ Uniform parameters D₀ F ∧ Uniform parameters D₀ (fun z => dagger (F z)) :=
  process_print hm hk hp hw hm₁ (anchor_print hw ha hv)
    (fun z => by rw [anchor_cost]; omega)

def fee (t R q : ℕ) := 2*(t+1)*Directory.toll R + t*(q+2)

theorem stage_invoice (a : Fin (w+1)) (V : Circuit (w+1)) (h : 0 < K)
    (hw : PulseRoute.widthN (t*K+K) ≤ R) (hp : p+1 ≤ R)
    (T : Circuit n) (hv : V.length ≤ q+b*T.length) :
    (stage (t*K) K p a V).length ≤ K*fee t R q + (t*K*b)*T.length := by
  refine (stage_paid a V (by omega) hw hp).trans ?_
  refine (Nat.add_le_add le_rfl (Nat.mul_le_mul_left (t*K) (Nat.add_le_add hv le_rfl))).trans_eq ?_
  unfold fee
  ring

theorem square_charge (t K b : ℕ) :
    (t*(t*K*b))*b^2 = K*(t^2*b^3) := by ring

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Exterior Join Vac Order
section

/-! Preparation of the normalized alternating sum of all permutations of a full row. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 1000
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
open NandCompiler (ket join zeros)
open SchurControl (carry)
open SmallCycleControl (tagged)
open BitCircuit (code)
open ExteriorDual (rowScale rowSign)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {w r q n m k t N : ℕ} {F G H : ℕ → ℕ}
open Fisher (permute)
open Coset (amp)
open TMAdjoint (uniform_append uniform_dagger)
open SmallValid (bits)

abbrev signedWidth (w q : ℕ) := cosetFisherWidth w q + signWidth w
theorem signedFirst (w q : ℕ) : cosetReflectWidth w ≤ signedWidth w q :=
  (cosetFisherEntry w q).trans (Nat.le_add_right ..)
theorem signedTape (w q : ℕ) : cosetTapeWidth w q ≤ signedWidth w q :=
  (cosetFisherTape w q).trans (Nat.le_add_right ..)
theorem signedLast (w q : ℕ) : fisherSparseWidth w ≤ signedWidth w q :=
  (cosetFisherExit w q).trans (Nat.le_add_right ..)
theorem signedStep (w q : ℕ) : signWidth w ≤ signedWidth w q :=
  Nat.le_add_left ..
theorem signedFit (w q : ℕ) : 2^w*w+2^w*w ≤ signedWidth w q :=
  (cosetFisherFit w q).trans (Nat.le_add_right ..)

def signedChoices (hw : 0<w) (q : ℕ) : Circuit (signedWidth w q) :=
  widen (signedFirst w q) (cosetReflect hw) ++
  widen (signedTape w q) (cosetTape w q) ++
  widen (signedStep w q) (signGate w) ++
  widen (signedLast w q) (fisherSparse w)

def signedTarget (n : ℕ) (s : Fisher.Labels w) : Space n :=
  amp (Fisher.Orders s.val) • ∑ σ : Fisher.Orders s.val, rowSign σ.val •
    basisPad n (join (cosetVector s.val) (cosetVector (fun i => σ.val i)))

theorem signed_exact (hw : 0<w) (q : ℕ) (s : Fisher.Labels w) :
    run (widen (signedLast w q) (fisherSparse w))
      (run (widen (signedStep w q) (signGate w))
        (ReachPad (signedTape w q) (cosetPartial (cosetCellWidth w q) (Fisher.reflect s.val) (2^w)))) =
      signedTarget (signedWidth w q) s := by
  let E := (cosetAllChoices s).trans (permute s.val s.property)
  have ht : 2^w*w+2^w*w ≤ cosetTapeWidth w q := Nat.le_add_right ..
  have hs : 2^w*w+2^w*w ≤ signWidth w := Nat.le_add_right ..
  rw [cosetPartial,signedTarget,cosetAmp_eq E,← Equiv.sum_comp E]
  simp only [map_smul,map_sum]
  apply congrArg (_ • ·)
  refine Finset.sum_congr rfl fun y _ => ?_
  have hy : Fisher.Valid y.val := fun i => (y.property i).1.trans (Fisher.gap_le _ _)
  rw [basisPad_eq ht,ReachPad_comp,← ReachPad_comp hs (signedStep w q),← basisPad_eq,
    widen_run,sign_run _ _ hy,map_smul,basisPad_eq hs,ReachPad_comp,← basisPad_eq,map_smul]
  exact congrArg (_ • ·) (widen_padded _ (fisherSparse_fit w) (fisherSparse_fit w)
    (fisherSparse_run hw s (cosetAllChoices s y)))

theorem signed_run (hw : 0<w) (hq : 0<q) (s : Fisher.Labels w) :
    ‖run (signedChoices hw q) (basisPad (signedWidth w q) (cosetVector s.val)) -
      signedTarget (signedWidth w q) s‖ ≤ 1/(q:ℝ) := by
  have he := widen_padded (signedFirst w q) (cosetReflectFit w) (cosetReflectFit w)
    (cosetReflect_run hw s)
  have ht : 2^w*w ≤ cosetTapeWidth w q := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  rw [signedChoices,run_append,run_append,run_append,he,← signed_exact hw q s,
    ← map_sub,LinearIsometryEquiv.norm_map,← map_sub,LinearIsometryEquiv.norm_map,
    basisPad_eq (ht.trans (signedTape w q)),← ReachPad_comp ht (signedTape w q),
    ← basisPad_eq,widen_run,← map_sub,LinearIsometry.norm_map]
  exact cosetTape_run hw hq _

theorem signed_print (hw : A2TM.Small F) (hq : Fast G) (hp : ∀ i, 0<F i) :
    Fast (fun i => signedWidth (F i) (G i)) ∧
      Uniform parameters (fun i => signedWidth (F i) (G i))
        (fun i => signedChoices (hp i) (G i)) := by
  have hm := nplus (cosetFisherWidth_fast hw hq) (sign_print hw).1
  have ha := widen_uniform (cosetReflect_print hw.binary (A2TMSqrt.power hw) hp) hm
    (fun _ => signedFirst _ _)
  have hb := widen_uniform (cosetTape_print hw hq hp) hm (fun _ => signedTape _ _)
  have hc := widen_uniform (sign_print hw).2 hm (fun _ => signedStep _ _)
  have hd := widen_uniform (fisherSparse_print hw hp) hm (fun _ => signedLast _ _)
  exact ⟨hm,uniform_append (uniform_append (uniform_append ha hb) hc) hd⟩

def profile (w q : ℕ) := (w+1)^5 + (w+SmallCycleControl.bits q+1)^2
theorem signed_bound (hw : 0<w) (q : ℕ) :
    signedWidth w q + (signedChoices hw q).length ≤ 40500030*2^w*profile w q := by
  have he := cosetFisher_bound hw q
  have hh : 2^w*(w+1) ≤ 2^w*profile w q :=
    Nat.mul_le_mul_left _ ((Nat.le_self_pow (by decide : 5≠0) _).trans (Nat.le_add_right ..))
  have hi : w+1 ≤ 2^w*(w+1) := Nat.le_mul_of_pos_left _ (by positivity)
  simp only [cosetFisher,List.length_append,widen_length] at he
  change cosetFisherWidth w q + _ ≤ 40500000*2^w*profile w q at he
  simp only [signedWidth,signedChoices,List.length_append,widen_length,sign_length,
    signWidth,cosetParallelWidth,choiceWidth,testWidth]
  nlinarith

end FourierSchur.ExteriorJoin

end
end

-- Exterior Dual Probe
section

/-! Exact little-endian position of the single exterior letter. Both
polarities have the same input and output encoding. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Sparse
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeWidth field_read fields)
open ExteriorJoin (timeBits headBits title wide board embed SwapAction repeatGate tariff)
open ExteriorMask (ctrl mask double)
open ElementaryFixed (quant)
open Toffoli (flipAt)
variable {b q t : ℕ}

def sampleAt (hK : 0 < K) (hb : 1+1 ≤ b) : Fin ((K+K)*Nat.clog 2 b) :=
  finProdFinEquiv (Fin.natAdd K ⟨0,hK⟩,⟨0,Nat.clog_pos (by decide) hb⟩)

def probe (p : ℕ) (hK : 0 < K) (hb : 1+1 ≤ b) : Fin (wide p K b) :=
  right _ _ (right (title p K) _ (sampleAt hK hb))

def wire (hN : nativeWidth p K b ≤ w+1) (hK : 0<K) (hb : 1+1 ≤ b) :
    Fin (headBits p K + w + 1) :=
  Fin.castLE (Nat.add_le_add_left hN _) (probe p hK hb)

theorem wire_pos (hN : nativeWidth p K b ≤ w+1) (hK : 0<K) (hb : 1+1 ≤ b) :
    (wire hN hK hb).val = headBits p K + (title p K + Nat.clog 2 b * K) := by
  change headBits p K + (title p K + (0 + Nat.clog 2 b * (K+0))) = _
  simp

def solitary (x : Modes 1) : Long 1 := fun _ => x

def letters (K : ℕ) (hb : 1+1 ≤ b) (u : Letters k 1) (x : Modes 1) :=
  double K (show 0<b by omega) (ExteriorJoin.castWord hb u)
    (ExteriorJoin.castWord hb (solitary x))

theorem letters_own (hK : 0<K) (hb : 1+1 ≤ b) (u : Letters k 1) (x : Modes 1) :
    letters K hb u x (Fin.natAdd K ⟨0,hK⟩) = Fin.castLE hb x := by
  rw [letters,double,Fin.append_right]
  simp [ExteriorMask.extend,ExteriorJoin.castWord,solitary]

theorem letters_other (hK : 0<K) (hb : 1+1 ≤ b) (u : Letters k 1) (x y : Modes 1)
    (i : Fin (K+K)) (hi : i ≠ Fin.natAdd K ⟨0,hK⟩) :
    letters K hb u x i = letters K hb u y i := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin K ⊕ Fin K ≃ _).surjective i
  cases i with
  | inl i =>
    change letters _ _ _ _ (i.castAdd K) = letters _ _ _ _ (i.castAdd K)
    rw [letters,letters,double,double,Fin.append_left,Fin.append_left]
  | inr i =>
    have h : ¬i.val < 1*1 := by
      intro he
      exact hi (congrArg (Fin.natAdd K) (Fin.ext (by change i.val = 0; omega)))
    change letters _ _ _ _ (Fin.natAdd K i) = letters _ _ _ _ (Fin.natAdd K i)
    rw [letters,letters,double,double,Fin.append_right,Fin.append_right]
    simp [ExteriorMask.extend,h]

theorem fields_at (hK : 0<K) (hb : 1+1 ≤ b) (u : Letters k 1) (x : Modes 1) :
    fields (K:=K) (letters K hb u x) (sampleAt hK hb) = x.val.testBit 0 := by
  have h := congrFun (field_read (letters K hb u x) (Fin.natAdd K ⟨0,hK⟩))
    ⟨0,Nat.clog_pos (by decide) hb⟩
  rw [letters_own,LabelRankBits.code_fin] at h
  exact h

def changeMode : Equiv.Perm (Modes 1) := Equiv.swap 0 1

theorem fields_change (hK : 0<K) (hb : 1+1 ≤ b) (u : Letters k 1) (x : Modes 1) :
    flipAt (sampleAt hK hb) (fields (K:=K) (letters K hb u x)) =
      fields (K:=K) (letters K hb u (changeMode x)) := by
  funext i
  by_cases hi : i = sampleAt hK hb
  · subst i
    rw [flipAt,Function.update_self,fields_at,fields_at]
    fin_cases x <;> decide
  rw [flipAt,Function.update_of_ne hi]
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin (K+K) × Fin (Nat.clog 2 b) ≃ _).surjective i
  have read (y : Modes 1) : fields (K:=K) (letters K hb u y) (finProdFinEquiv (i,j)) =
      code (letters K hb u y i) j := congrFun (field_read _ i) j
  rw [read,read]
  by_cases he : i = Fin.natAdd K ⟨0,hK⟩
  · subst i
    have hj : 0 < j.val := by
      by_contra hn
      exact hi (congrArg finProdFinEquiv (Prod.ext rfl (Fin.ext (by change j.val = 0;omega))))
    rw [letters_own,letters_own,LabelRankBits.code_fin,LabelRankBits.code_fin]
    change x.val.testBit j.val = (changeMode x).val.testBit j.val
    have he : ∀ a : Modes 1, a.val.testBit j.val = false := fun a =>
      Nat.testBit_eq_false_of_lt (a.isLt.trans_le (by
        simpa using Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤j.val from hj)))
    rw [he,he]
  rw [letters_other hK hb u x (changeMode x) i he]

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Exterior Join Vac Cast
section

/-! Add the occupied-set bit to each letter and erase both Fisher registers. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 1000
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
open NandCompiler (ket join zeros)
open SchurControl (carry)
open SmallCycleControl (tagged)
open BitCircuit (code)
open ExteriorDual (rowScale rowSign)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {w r q n m k t N : ℕ} {F G H : ℕ → ℕ}
open Fisher (permute)
open Coset (amp)
open TMAdjoint (uniform_append uniform_dagger)
open SmallValid (bits)
open ExteriorDual (filled filled_middle filledRows)
open EffectiveLibraryBinary (nat_lt nat_eq nat_add nat_sub nat_mul)
abbrev PermRow (r : ℕ) := Equiv.Perm (Fin r)
abbrev nrow (r : ℕ) := r*bits (r+r)
abbrev pairW (w : ℕ) := 2^w*w+2^w*w

def rowPacked (σ : PermRow r) : Bits (nrow r) :=
  code (digitInput (fun i => Fin.natAdd r (σ i)))
def rowPair (σ : PermRow (2^w)) : Bits (pairW w) :=
  join (zeros (2^w*w)) (cosetVector (fun i => σ i))

theorem rowDigits (w : ℕ) : bits (2^w+2^w) = w+1 := by
  unfold bits
  rw [← two_mul,← pow_succ',Nat.clog_pow _ _ (by decide : 1 < 2)]

theorem highBit (i : RoutingRecord.Word w) (k : ℕ) (hk : k < bits (2^w+2^w)) :
    (2^w+i.val).testBit k = if k<w then i.val.testBit k else true := by
  rw [rowDigits] at hk
  rw [show 2^w+i.val = 2^w*1+i.val by omega,Nat.testBit_two_pow_mul_add _ i.isLt]
  split
  · rfl
  obtain rfl : k=w := by omega
  simp

def addSet (w : ℕ) : DataBank := fun i t =>
  if t<w then wordAt (2^w*w) w i t else pairW w+1

def toSet (w : ℕ) : BinaryMap (pairW w) (nrow (2^w)) where
  count := 2
  rows := firstPair
  out := interleave (bits (2^w+2^w)) (addSet w)
  pos := by rw [nrow,rowDigits];positivity
  safe := firstPair_safe _
  ready := by
    apply interleave_safe
    intro i hi t ht
    unfold addSet
    split
    · rename_i h
      exact (wordAt_before (2^w*w) (2^w) w i hi t h).trans_le (Nat.le_add_right ..)
    omega

def fromSet (hw : 0<w) : BinaryMap (nrow (2^w)) (pairW w) where
  count := 2
  rows := firstPair
  out := joinAt (2^w*w) (fun _ => nrow (2^w))
    (interleave w (wordAt 0 (bits (2^w+2^w))))
  pos := by unfold pairW;positivity
  safe := firstPair_safe _
  ready := by
    refine join_safe (fun _ _ => by omega) (interleave_safe ?_)
    intro i hi t ht
    exact (bareWords_ready (2^w) (2^w+2^w) i hi t (by rw [rowDigits];omega)).trans_le
      (Nat.le_add_right ..)

theorem toSet_run (σ : PermRow (2^w)) : ComputesBits (toSet w) (rowPair σ) (rowPacked σ) := by
  intro v hv hu
  have h := cosetVector_read (at_join.mp hv).2
  rw [Nat.zero_add] at h
  apply digitLetters_write (X:=addSet w) (y:=fun i => Fin.natAdd (2^w) (σ i))
  intro i t ht
  change v (addSet w i.val t) = (2^w+(σ i).val).testBit t
  rw [highBit _ _ ht,addSet]
  split
  · exact h i t (by assumption)
  exact (firstPair_run hu).2

theorem fromSet_run (hw : 0<w) (σ : PermRow (2^w)) :
    ComputesBits (fromSet hw) (rowPacked σ) (rowPair σ) := by
  intro v hv hu
  have h := digitLetters_read hv
  have hz : Reads v (fun _ => nrow (2^w)) (zeros (2^w*w)) :=
    fun _ => (firstPair_run hu).1
  apply hz.joined
  apply cosetVector_write
  intro i t ht
  have he : t<bits (2^w+2^w) := by rw [rowDigits];omega
  have hl := h i t he
  change _ = (2^w+(σ i).val).testBit t at hl
  rw [highBit _ _ he,if_pos ht] at hl
  exact hl

abbrev setWidth (w : ℕ) := pairW w + nrow (2^w) + 2 + 2 + 3
def setGate (hw : 0<w) : Circuit (setWidth w) := codec (toSet w) (fromSet hw)

theorem set_run (hw : 0<w) (σ : PermRow (2^w)) :
    run (setGate hw) (ReachPad (by unfold setWidth;omega) (ket (rowPair σ))) =
      ReachPad (by unfold setWidth;omega) (ket (rowPacked σ)) :=
  codec_run (toSet_run σ) (fromSet_run hw σ)

theorem set_fee (hw : 0<w) :
    (setGate hw).length ≤ 48 + pairW w + 2*nrow (2^w) := codec_fee _ _

theorem row_fast (hf : Fast F) : Fast (fun z => nrow (F z)) :=
  nprod hf (index_fast.comp (nplus hf hf))

theorem addSet_fast (hf : Fast F) (hp : Fast (fun z => 2^F z)) :
    BinaryBank (fun z => addSet (F z)) := by
  intro i hi t ht
  have h := nprod hp hf
  exact A2TM.choose (nat_lt.comp (ht.pair hf)) (wordAt_fast h hf hi ht)
    (nplus (nplus h h) (fast_const 1))

set_option maxHeartbeats 28000
theorem removeSet_fast {A B C D : ℕ → ℕ} (ha : Fast A) (hb : Fast B) (hc : Fast C) (hd : Fast D) :
    TableBits (fun z => joinAt (A z) (fun _ => B z)
      (interleave (C z) (wordAt 0 (D z)))) := by
  intro i hi
  have hk := nat_sub.comp (hi.pair ha)
  have hl := TMDiv.nat_div.comp (hk.pair hc)
  have hm := TMDiv.nat_mod.comp (hk.pair hc)
  exact A2TM.choose (p:=fun z => i z < A z) (nat_lt.comp (hi.pair ha)) hb
    (nplus (nplus (fast_const 0) (nprod hd hl)) hm)

theorem from_fast_set (h : Fast F) (g : Fast (fun z => 2^F z)) :
    TableBits (fun z => joinAt (2^F z * F z) (fun _ => nrow (2^F z))
      (interleave (F z) (wordAt 0 (bits (2^F z+2^F z))))) :=
  removeSet_fast (nprod g h) (row_fast g) h (index_fast.comp (nplus g g))

theorem to_print_set (h : Fast F) (g : Fast (fun z => 2^F z)) :
    BinaryPrinted (fun z => toSet (F z)) := by
  have hf := h.comp TMPair.unpair.fst
  have hg := g.comp TMPair.unpair.fst
  exact ⟨fast_const 2,firstPair_fast,
    interleave_fast (index_fast.comp (nplus hg hg)) (addSet_fast hf hg)⟩

theorem from_print_set (h : Fast F) (g : Fast (fun z => 2^F z)) (hp : ∀ i, 0<F i) :
    BinaryPrinted (fun z => fromSet (hp z)) :=
  ⟨fast_const 2,firstPair_fast,from_fast_set (h.comp TMPair.unpair.fst) (g.comp TMPair.unpair.fst)⟩

theorem set_print (hf : A2TM.Small F) (hw : ∀ z, 0<F z) :
    Fast (fun z => setWidth (F z)) ∧
      Uniform parameters (fun z => setWidth (F z)) (fun z => setGate (hw z)) := by
  have hp := A2TMSqrt.power hf
  have hl : Fast (fun i => pairW (F i)) := nplus (nprod hp hf.binary) (nprod hp hf.binary)
  have hy : Fast (fun i => nrow (2^F i)) := row_fast hp
  constructor
  · exact nplus (nplus (nplus (nplus hl hy) (fast_const 2)) (fast_const 2)) (fast_const 3)
  exact codec_print (F:=fun z => toSet (F z)) (G:=fun z => fromSet (hw z)) hl hy
    (to_print_set hf.binary hp) (from_print_set hf.binary hp hw)

end FourierSchur.ExteriorJoin

end
end

-- Exterior Dual Dispatch
section

/-! The actual reversible sparse sweep. Every row has one copy of the
short word. The opposite polarity uses a one-qubit Hodge operation. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Sparse
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeWidth field_read fields)
open ExteriorJoin (timeBits headBits title wide board embed SwapAction repeatGate tariff)
open ExteriorMask (ctrl mask double)
open ElementaryFixed (quant)
open Toffoli (flipAt)
variable {b q t : ℕ}

def panel (i : Fin n) : Circuit n := [mark i] ++ [bitNot i]

def opening (dual : Bool) (i : Fin n) : Circuit n := if dual then panel i else []

def routine (p K b : ℕ) (dual : Bool) (U : Circuit (w+1))
    (i : Fin (headBits p K+w+1)) :=
  opening dual i ++ repeatGate p K b dual U ++ dagger (opening dual i)

theorem routine_trace (p K b : ℕ) (dual : Bool) (U : Circuit (w+1))
    (i : Fin (headBits p K+w+1)) : Trace U (routine p K b dual U i) b := by
  have he := Trace.join (Trace.join (primitive U (opening dual i))
    (ExteriorJoin.repeat_trace p K b dual U)) (primitive U (dagger (opening dual i)))
  rw [Nat.zero_add b] at he
  exact he

theorem routine_charge (p K b : ℕ) (dual : Bool) (U : Circuit (w+1))
    (i : Fin (headBits p K+w+1)) :
    (routine p K b dual U i).length ≤ (2*b+K*(p+3)+4) + b*U.length := by
  have h := ExteriorJoin.repeat_fee p K b dual U
  have ho : (opening dual i).length ≤ 2 := by cases dual <;> simp [opening,panel]
  rw [routine,List.length_append,List.length_append,dagger_cost]
  rw [Nat.mul_add,Nat.mul_comm b 2] at h
  omega

theorem square_pos (hb : 1+1 ≤ b) : 0 < b*b := by
  have : 0<b := by omega
  exact Nat.mul_pos this this

def dispatch (t K q p b : ℕ) (dual : Bool) (U : Circuit (w+1))
    (hN : nativeWidth p (b*b) b ≤ w+1) (hb : 1+1 ≤ b) : Circuit (span (t*K) K q (headBits p (b*b)+w)) :=
  let i := wire hN (square_pos hb) hb
  stage (t*K) K q i (routine p (b*b) b dual U i)

theorem dispatch_trace (t K q p b : ℕ) (dual : Bool) (U : Circuit (w+1))
    (hN : nativeWidth p (b*b) b ≤ w+1) (hb : 1+1 ≤ b) :
    Trace U (dispatch t K q p b dual U hN hb) (t*K*b) :=
  stage_trace _ _ _ _ (routine_trace _ _ _ _ _ _)

theorem dispatch_invoice (dual : Bool) (U : Circuit (w+1))
    (hN : nativeWidth p (b*b) b ≤ w+1) (hb : 1+1 ≤ b)
    (h : 0<K) (hw : PulseRoute.widthN (t*K+K) ≤ R) (hp : q+1 ≤ R) :
    (dispatch t K q p b dual U hN hb).length ≤
      K*fee t R (2*b + b*b*(p+3) + 4) + (t*K*b)*U.length :=
  stage_invoice _ _ h hw hp U (routine_charge _ _ _ _ _ _)

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Exterior Join Vac Row
section

/-! Physical preparation of one occupied row of width 2^w. -/
set_option autoImplicit false
set_option maxHeartbeats 115000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 1000
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
open NandCompiler (ket join zeros)
open SchurControl (carry)
open SmallCycleControl (tagged)
open BitCircuit (code)
open ExteriorDual (rowScale rowSign)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {w r q n m k t N : ℕ} {F G H : ℕ → ℕ}
open Fisher (permute)
open Coset (amp)
open TMAdjoint (uniform_append uniform_dagger)
open SmallValid (bits)
open ExteriorDual (filled filled_middle filledRows)
open EffectiveLibraryBinary (nat_lt nat_eq nat_add nat_sub nat_mul)
open ExteriorDual (rowSign_norm orderAmplitude Orders)

def singleList (w : ℕ) : Fisher.Labels w :=
  ⟨fun _ => 0,fun _ => Fin.zero_le _,fun _ _ _ _ => rfl⟩

def permList (w : ℕ) : PermRow (2^w) ≃ Fisher.Orders (singleList w).val where
  toFun σ := ⟨σ,fun _ => rfl⟩
  invFun σ := σ.val
  left_inv _ := rfl
  right_inv _ := rfl

def rowVac (r : ℕ) : Space (nrow r) :=
  ∑ σ : PermRow r, (rowScale r * rowSign σ) • ket (rowPacked σ)

theorem rowPair_target (w n : ℕ) :
    signedTarget n (singleList w) = ∑ σ : PermRow (2^w),
      (rowScale (2^w)*rowSign σ) • basisPad n (rowPair σ) := by
  rw [signedTarget,← cosetAmp_eq (permList w),← Equiv.sum_comp (permList w)]
  simp only [singleList,permList,cosetVector_zero,Finset.smul_sum,smul_smul]
  simp only [amp,PermRow,Fintype.card_perm,Fintype.card_fin,rowScale,rowPair]
  rfl

abbrev rowWork (w q : ℕ) := signedWidth w q + setWidth w
abbrev rowRoom (w q : ℕ) := nrow (2^w) + rowWork w q
theorem rowFit (w q : ℕ) : nrow (2^w) ≤ rowRoom w q := Nat.le_add_right ..
theorem rowA (w q : ℕ) : signedWidth w q ≤ rowRoom w q := by unfold rowRoom rowWork;omega
theorem rowB (w q : ℕ) : setWidth w ≤ rowRoom w q := by unfold rowRoom rowWork;omega

def makeRow (hw : 0<w) (q : ℕ) : Circuit (rowRoom w q) :=
  widen (rowA w q) (signedChoices hw q) ++ widen (rowB w q) (setGate hw)

theorem makeRow_ideal (hw : 0<w) (q : ℕ) :
    run (widen (rowB w q) (setGate hw))
      (ReachPad (rowA w q) (signedTarget (signedWidth w q) (singleList w))) =
      ReachPad (rowFit w q) (rowVac (2^w)) := by
  rw [rowPair_target,rowVac]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun σ _ => congrArg (_ • ·) ?_
  rw [basisPad_eq (signedFit w q),ReachPad_comp]
  exact widen_exact _ _ _ _ _ (set_run hw σ)

theorem basis_zero (i n : ℕ) : basisPad n (zeros i) = ket (zeros n) := by
  apply congrArg ket
  funext j
  rw [Reach.zeroFill]
  split <;> rfl

theorem makeRow_error (hw : 0<w) (hq : 0<q) :
    ‖run (makeRow hw q) (ket (zeros (rowRoom w q))) -
      clean _ (rowWork w q) (rowVac (2^w))‖ ≤ 1/(q:ℝ) := by
  have hi := signed_run hw hq (singleList w)
  have hz₀ : cosetVector (singleList w).val = zeros (2^w*w) := cosetVector_zero w
  rw [hz₀,basis_zero] at hi
  have hz : ReachPad (rowA w q) (ket (zeros (signedWidth w q))) =
      ket (zeros (rowRoom w q)) := by rw [← basisPad_eq,basis_zero]
  rw [← ReachPad_add (n:=nrow (2^w)) (rowWork w q),← makeRow_ideal hw q,makeRow,run_append,← map_sub,
    LinearIsometryEquiv.norm_map,← hz,widen_run,← map_sub,LinearIsometry.norm_map]
  exact hi

theorem rowPacked_inj (r : ℕ) : Function.Injective (rowPacked (r:=r)) := by
  intro σ τ he
  have hh := BitCircuit.Encoding.inj (show
    code (digitInput (fun i => Fin.natAdd r (σ i))) =
      code (digitInput (fun i => Fin.natAdd r (τ i))) from he)
  apply Equiv.ext
  intro i
  have he := congrArg (fun x => (x.data i).val) hh
  change r+(σ i).val = r+(τ i).val at he
  exact Fin.ext (Nat.add_left_cancel he)

theorem rowVac_norm (r : ℕ) : ‖rowVac r‖ = 1 := by
  rw [rowVac,ShuffleLift.norm_basis _ (rowPacked_inj r)]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [PiLp.norm_sq_eq_of_L2]
  have h : 0 < (Nat.factorial r:ℝ) := by exact_mod_cast Nat.factorial_pos r
  simp only [norm_mul,rowSign_norm,mul_one,rowScale,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,
    Real.sq_sqrt h.le,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,PermRow,
    Fintype.card_perm,Fintype.card_fin,mul_inv_cancel₀ h.ne',one_pow]

theorem row_print (hf : A2TM.Small F) (hg : Fast G) (hp : ∀ i, 0<F i) :
    Fast (fun z => rowWork (F z) (G z)) ∧
      Uniform parameters (fun z => rowRoom (F z) (G z)) (fun z => makeRow (hp z) (G z)) := by
  obtain ⟨ha,hu⟩ := signed_print hf hg hp
  obtain ⟨hb,hv⟩ := set_print hf hp
  have hw : Fast (fun z => rowWork (F z) (G z)) := nplus ha hb
  have hr : Fast (fun z => rowRoom (F z) (G z)) :=
    nplus (row_fast (A2TMSqrt.power hf)) hw
  exact ⟨hw,uniform_append (widen_uniform hu hr (fun z => rowA _ _))
    (widen_uniform hv hr (fun z => rowB _ _))⟩

theorem row_bound (hw : 0<w) (q : ℕ) :
    rowRoom w q + ((makeRow hw q).length + 2) ≤ 40500100*2^w*profile w q := by
  have he := signed_bound hw q
  have hf := set_fee hw
  have hh : 2^w*(w+1) ≤ 2^w*profile w q :=
    Nat.mul_le_mul_left _ ((Nat.le_self_pow (by decide : 5≠0) _).trans (Nat.le_add_right ..))
  have hℓ : (makeRow hw q).length = (signedChoices hw q).length + (setGate hw).length := by
    rw [makeRow,List.length_append,widen_length,widen_length]
  rw [hℓ]
  have hdim : nrow (2^w) = 2^w*(w+1) := by rw [nrow,rowDigits]
  have room : rowRoom w q = 2^w*(w+1)+(signedWidth w q+
      (2^w*w+2^w*w+2^w*(w+1)+2+2+3)) := by
    unfold rowRoom rowWork setWidth pairW
    rw [hdim]
  rw [room]
  rw [pairW,hdim] at hf
  have ht : 0 < 2^w := by positivity
  nlinarith

end FourierSchur.ExteriorJoin

end
end

-- Exterior Dual Dispatch TM
section

/-! One uniform binary program for all rows, with its exact adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Sparse
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeWidth field_read fields)
open ExteriorJoin (timeBits headBits title wide board embed SwapAction repeatGate tariff)
open ExteriorMask (ctrl mask double)
open ElementaryFixed (quant)
open Toffoli (flipAt)
variable {b q t : ℕ}

variable {P H B T D Q : ℕ → ℕ}

theorem opening_print (dual : Bool) (hw : Fast W) {A : ∀ z, Fin (W z)}
    (ha : Fast (fun z => (A z).val)) :
    Uniform parameters _ (fun z => opening dual (A z)) := by
  cases dual
  · exact ActiveKeys.idle hw
  exact TMAdjoint.uniform_append (mark_uniform (j:=A) hw ha)
    (uniform_not (i:=A) hw ha)

theorem routine_print {V : ∀ z, Circuit (W z+1)}
    (hp : Fast P) (hk : Fast H) (hb : Fast B) (hw : Fast W) (hk₁ : ∀ z, 0<H z)
    (hu : Uniform parameters _ V) (dual : Bool)
    {A : ∀ z, Fin (headBits (P z) (H z)+W z+1)} (ha : Fast (fun z => (A z).val)) :
    Uniform parameters _ (fun z => routine (P z) (H z) (B z) dual (V z) (A z)) := by
  have h := opening_print dual (fadd (fadd (ExteriorJoin.head_fast hp hk) hw) (fast_const 1)) (A:=A) ha
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append h
    (ExteriorJoin.repeat_print hp hk hb (fadd hw (fast_const 1)) hk₁ hu dual))
    (TMAdjoint.uniform_dagger h)

theorem wire_fast (hp : Fast P) (hk : Fast H) (hb : Fast B)
    (hN : ∀ z, nativeWidth (P z) (H z) (B z) ≤ W z+1)
    (hK : ∀ z, 0 < H z) (hB : ∀ z, 1+1 ≤ B z) :
    Fast (fun z => (wire (hN z) (hK z) (hB z)).val) := by
  simp_rw [wire_pos]
  exact fadd (ExteriorJoin.head_fast hp hk) (fadd (ExteriorJoin.title_fast hp hk)
    (fmul (SmallUniform.index_fast.comp hb) hk))

theorem dispatch_print {V : ∀ z, Circuit (W z+1)}
    (ht : Fast T) (hk : Fast D) (hq : Fast Q) (hp : Fast P) (hb : Fast B) (hw : Fast W)
    (ht₁ : ∀ z, 0<T z) (hk₁ : ∀ z, 0<D z)
    (hu : Uniform parameters _ V) (dual : Bool)
    (hN : ∀ z, nativeWidth (P z) (B z*B z) (B z) ≤ W z+1)
    (hB : ∀ z, 1+1 ≤ B z) :
    let S := fun z => span (T z*D z) (D z) (Q z) (headBits (P z) (B z*B z)+W z)
    let F := fun z => dispatch (T z) (D z) (Q z) (P z) (B z) dual (V z) (hN z) (hB z)
    Fast S ∧ Uniform parameters S F ∧ Uniform parameters S (fun z => dagger (F z)) := by
  let hK := fun z => square_pos (hB z)
  let A := fun z => wire (hN z) (hK z) (hB z)
  have hA := wire_fast hp (fmul hb hb) hb hN hK hB
  have hr := routine_print hp (fmul hb hb) hb hw hK hu dual (A:=A) hA
  exact stage_print (fmul ht hk) hk hq (fadd (ExteriorJoin.head_fast hp (fmul hb hb)) hw)
    (fun z => Nat.mul_pos (ht₁ z) (hk₁ z)) (A:=A) hA hr

end Sparse
end FourierSchur.ExteriorDual

end
end

-- Exterior Join Vac Batch
section

/-! Parallel preparation returns a packed product and a clean work register. -/
set_option autoImplicit false
set_option maxHeartbeats 92000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 1000
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
open NandCompiler (ket join zeros)
open SchurControl (carry)
open SmallCycleControl (tagged)
open BitCircuit (code)
open ExteriorDual (rowScale rowSign)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {w r q n m k t N : ℕ} {F G H : ℕ → ℕ}
open Fisher (permute)
open Coset (amp)
open TMAdjoint (uniform_append uniform_dagger)
open SmallValid (bits)
open ExteriorDual (filled filled_middle filledRows)
open EffectiveLibraryBinary (nat_lt nat_eq nat_add nat_sub nat_mul)
open ExteriorDual (rowSign_norm orderAmplitude Orders)
open PulseSlot.Variable.Physical.Vacua (merged repeat_bound bank_input)
open PulseSlot.Variable.Physical.Vacua.Print (assemble action generated count)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.ClockLift.Stripe (merge)
open PulseRoutePlace (transport)
open GridTensorCore (state state_at)

theorem assemble_error {δ : ℝ} (n : ℕ) (C : Circuit (k+m)) (x : Space k) (hx : ‖x‖ = 1)
    (he : ‖run C (ket (zeros (k+m))) - clean k m x‖ ≤ δ) :
    ‖run (assemble n k m C) (ket (zeros (n*k+n*m))) -
      clean (n*k) (n*m) (state (rows n k) (fun _ => x))‖ ≤ n*δ := by
  have hu : ‖run C (ket (zeros (k+m)))‖ ≤ 1 := by simp [ket]
  have hv : ‖clean k m x‖ ≤ 1 := (LinearIsometry.norm_map _ _).trans_le hx.le
  rw [action,bank_input,← merged,← map_sub,LinearIsometryEquiv.norm_map]
  exact repeat_bound n _ _ hu hv he

abbrev rowBatch (s r : ℕ) := state (rows s (nrow r)) (fun _ => rowVac r)
def batchRows (s : ℕ) (hw : 0<w) (q : ℕ) :=
  assemble s (nrow (2^w)) (rowWork w q) (makeRow hw q)

theorem rowPos (w : ℕ) : 0<nrow (2^w) := by rw [nrow,rowDigits];positivity

theorem batch_bound (s : ℕ) (hw : 0<w) (q : ℕ) :
    s*nrow (2^w)+s*rowWork w q+(batchRows s hw q).length ≤
      s*(40500100*2^w*profile w q) := by
  rw [batchRows,count _ _ _ _ (rowPos _),← Nat.mul_add,← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (row_bound hw q)

theorem batch_print (hf : A2TM.Small F) (hg : Fast G) (hh : Fast H)
    (hp : ∀ i, 0<F i) (hs : ∀ i, 0<H i) :
    let W := fun i => H i * nrow (2^F i) + H i * rowWork (F i) (G i)
    let C := fun i => batchRows (H i) (hp i) (G i)
    Fast W ∧ Uniform parameters W C ∧ Uniform parameters W (fun i => dagger (C i)) := by
  intro W C
  obtain ⟨ha,hc⟩ := row_print hf hg hp
  have hr := row_fast (A2TMSqrt.power hf)
  exact ⟨nplus (nprod hh hr) (nprod hh ha),generated hh hr ha hs (fun _ => rowPos _) hc⟩

def rowCells (σ : Orders r) :=
  (GridTensorCore.read (rows r (nrow r))).symm (fun i => rowPacked (σ i))

theorem cells_words (σ : Orders r) :
    rowCells σ = ExteriorCompress.words (filledRows σ) := by
  funext t
  obtain ⟨⟨i,u⟩,rfl⟩ := (finProdFinEquiv : Fin r × Fin (nrow r) ≃ _).surjective t
  obtain ⟨⟨j,k⟩,rfl⟩ := (finProdFinEquiv : Fin r × Fin (bits (r+r)) ≃ _).surjective u
  have he : GridTensorCore.read (rows r (nrow r)) (rowCells σ) i (finProdFinEquiv (j,k)) =
      code (filledRows σ i j) k := by
    rw [rowCells,Equiv.apply_symm_apply]
    exact SchurCode.pack_bit (fun a => code (Fin.natAdd r (σ i a))) j k
  exact he.trans (ExteriorCompress.words_bit (filledRows σ) i j k).symm

theorem batch_expansion (r : ℕ) :
    rowBatch r r = ∑ σ : Orders r, orderAmplitude σ •
      ket (rowCells σ) := by
  have he (σ : Orders r) :
      ket (rowCells σ) =
        state (rows r (nrow r)) (fun i => ket (rowPacked (σ i))) := by
    have e := ExteriorCompress.row_ket
      ((GridTensorCore.read (rows r (nrow r))).symm (fun i => rowPacked (σ i)))
    simp only [Equiv.apply_symm_apply] at e
    exact e.symm
  simp only [he]
  apply PiLp.ext
  intro b
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  simp only [rowBatch,state_at,rowVac,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,
    smul_eq_mul,Fintype.prod_sum,Finset.prod_mul_distrib,orderAmplitude]

def vacuumLong (r : ℕ) : Space (ExteriorCompress.longWidth r) :=
  ∑ σ : Orders r, orderAmplitude σ •
    ket (ExteriorCompress.longCode (ExteriorDual.flatten (filledRows σ)))

theorem vacuum_overlay (h : ExteriorCompress.longWidth r ≤ N) (u : r*nrow r ≤ N) :
    ReachPad h (vacuumLong r) = ReachPad u (rowBatch r r) := by
  rw [batch_expansion,vacuumLong]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun σ _ => congrArg (fun x : Space N => orderAmplitude σ • x) ?_
  rw [cells_words]
  exact ExteriorCompress.pad_same (ExteriorCompress.length_eq r) _ _ _ _
    (ExteriorCompress.long_at (filledRows σ))

theorem vacuum_alternating (r : ℕ) :
    ReachPad (ExteriorCompress.long_le r) (vacuumLong r) =
      ExteriorCompress.alternating (filled r) (filled_middle r) := by
  let E : Orders r ≃ Orders r :=
    ⟨fun σ i => (σ i).symm,fun σ i => (σ i).symm,fun _ => rfl,fun _ => rfl⟩
  rw [vacuumLong,ExteriorCompress.alternating,← Equiv.sum_comp E]
  simp only [map_sum,map_smul,ExteriorCompress.exact_word,ExteriorDual.filled_rows]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hh : orderAmplitude (E σ) = orderAmplitude σ := by
    change (∏ i, rowScale r*rowSign (σ i).symm) = _
    simp only [ExteriorDual.rowSign_reverse,orderAmplitude]
  rw [hh]
  rfl

end FourierSchur.ExteriorJoin

end
end

-- Exterior Dual Dense Pins
section

/-! An exact placement of the common time register, one auxiliary group
and the corresponding addressed word. The high half of the enlarged
group alphabet contains the occupied data. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Dense
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorJoin (timeBits headBits title wide board embed SwapAction repeatGate tariff)
open GroupRows (field)
open SignalCopy (loc loc_fast)
open EffectiveLibraryBinary (nat_sub)
variable {s g e q b : ℕ} {G E N S M : ℕ → ℕ}

abbrev active (s g e n : ℕ) := s+g*e+(g+g)*n

def address (s g e n i j : ℕ) :=
  if j < s then j else if j < s+e then s+i*e+(j-s)
  else s+g*e+(g+i)*n+(j-(s+e))

theorem fits_row (s e n : ℕ) (i : Fin g) (j : Fin (s+(e+n))) :
    address s g e n i.val j.val < active s g e n := by
  have hi := Nat.mul_le_mul_right e (show i.val+1 ≤ g from i.isLt)
  have hj := Nat.mul_le_mul_right n (show g+i.val+1 ≤ g+g by omega)
  rw [Nat.succ_mul] at hi hj
  unfold address active
  split_ifs <;> omega

def pins (s e n : ℕ) (i : Fin g) : Fin (s+(e+n)) ↪ Fin (active s g e n) where
  toFun j := ⟨_,fits_row s e n i j⟩
  inj' := by
    intro j k h
    have hi := Nat.mul_le_mul_right e (show i.val+1 ≤ g from i.isLt)
    rw [Nat.succ_mul] at hi
    have he := congrArg Fin.val h
    change address s g e n i.val j.val = address s g e n i.val k.val at he
    apply Fin.ext
    unfold address at he
    split_ifs at he <;> omega

theorem time_at (s e n : ℕ) (i : Fin g) (j : Fin s) :
    pins s e n i (left _ _ j) = left _ _ (left _ _ j) := by
  apply Fin.ext
  change address s g e n i.val j.val = j.val
  rw [address,if_pos j.isLt]

theorem aux_at (s e n : ℕ) (i : Fin g) (j : Fin e) :
    pins s e n i (right _ _ (left _ _ j)) = left _ _ (right _ _ (finProdFinEquiv (i,j))) := by
  apply Fin.ext
  change address s g e n i.val (s+j.val) = s+(j.val + e*i.val)
  rw [address,if_neg (by omega),if_pos (by omega),Nat.mul_comm i.val]
  omega

theorem row_at (s e n : ℕ) (i : Fin g) (j : Fin n) :
    pins s e n i (right _ _ (right _ _ j)) =
      right _ _ (finProdFinEquiv (Fin.natAdd g i,j)) := by
  apply Fin.ext
  change address s g e n i.val (s+(e+j.val)) = s+g*e+(j.val + n*(g+i.val))
  rw [address,if_neg (by omega),if_neg (by omega),Nat.mul_comm (g+i.val)]
  omega

def line (s e n : ℕ) (i : Fin g) := localLayout (pins s e n i)

def action (s e n : ℕ) (i : Fin g) (V : Circuit (s+(e+n))) :=
  place (line s e n i) V

def bankRun (s g e n : ℕ) (V : Circuit (s+(e+n))) :=
  (List.finRange g).flatMap (fun i => action s e n i V)

theorem bank_length (s g e n : ℕ) (V : Circuit (s+(e+n))) :
    (bankRun s g e n V).length = g*V.length := by
  simp [bankRun,List.length_flatMap,action,place_length]

theorem bank_trace {T : Circuit m} {V : Circuit (s+(e+n))}
    (g : ℕ) (h : Trace T V b) :
    Trace T (bankRun s g e n V) (g*b) := by
  suffices ∀ l : List (Fin g), Trace T (l.flatMap fun i => action s e n i V) (l.length*b) by
    simpa only [bankRun,List.length_finRange] using this (List.finRange g)
  intro l
  induction l with
  | nil => rw [List.length_nil,Nat.zero_mul];exact .empty
  | cons i l ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact .join (.atWires _ h) ih

end Dense
end FourierSchur.ExteriorDual

end
end

-- Exterior Join Vac Any
section

/-! A single uniform printer including the one-slot boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 98000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 1000
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform SmallEraseTM
open NandCompiler (ket join zeros)
open SchurControl (carry)
open SmallCycleControl (tagged)
open BitCircuit (code)
open ExteriorDual (rowScale rowSign)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {w r q n m k t N : ℕ} {F G H : ℕ → ℕ}
open Fisher (permute)
open Coset (amp)
open TMAdjoint (uniform_append uniform_dagger)
open SmallValid (bits)
open ExteriorDual (filled filled_middle filledRows)
open EffectiveLibraryBinary (nat_lt nat_eq nat_add nat_sub nat_mul)
open ExteriorDual (rowSign_norm orderAmplitude Orders)
open PulseSlot.Variable.Physical.Vacua (merged repeat_bound bank_input)
open PulseSlot.Variable.Physical.Vacua.Print (assemble action generated count)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.ClockLift.Stripe (merge)
open PulseRoutePlace (transport)
open GridTensorCore (state state_at)
open PulseSlot.Variable.Physical.Digit.Unified (select select_uniform select_fast)

abbrev tiny := nrow (2^0)
def tinyIndex : Fin tiny := ⟨0,rowPos 0⟩
def tinyRow : Circuit tiny := [bitNot tinyIndex]

theorem tiny_run : run tinyRow (ket (zeros tiny)) = rowVac (2^0) := by
  have h : rowVac (2^0) = ket (rowPacked (1 : PermRow (2^0))) := by
    let : Unique (PermRow (2^0)) :=
      ⟨⟨1⟩,fun σ => Equiv.ext (fun i => (Subsingleton.elim (α:=Fin 1) _ _))⟩
    rw [rowVac,Fintype.sum_unique]
    have hi : (default : PermRow (2^0)) = 1 := Subsingleton.elim _ _
    rw [hi,rowScale,rowSign]
    simp
  rw [h,tinyRow,not_run]
  apply congrArg ket
  funext i
  have hm : tiny=1 := by unfold tiny nrow;rw [rowDigits];rfl
  have he : i=tinyIndex := by apply Fin.ext;change i.val=0;omega
  rw [he,Toffoli.flipAt,Function.update_self]
  rfl

def spare : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w+1, q => rowWork (w+1) q

def rowAny : ∀ w q : ℕ, Circuit (nrow (2^w)+spare w q)
  | 0, _ => tinyRow
  | w+1,q => makeRow (Nat.succ_pos w) q

def MakesRow (r q a : ℕ) (V : Circuit (nrow r+a)) :=
  ‖run V (ket (zeros (nrow r+a))) - clean (nrow r) a (rowVac r)‖ ≤ 1/(q:ℝ)

theorem makes_row (hw : 0<w) (hq : 0<q) :
    MakesRow (2^w) q (rowWork w q) (makeRow hw q) := by
  have hh := makeRow_error hw hq
  unfold rowRoom at hh
  exact hh

theorem any_error (w : ℕ) (hq : 0<q) :
    MakesRow (2^w) q (spare w q) (rowAny w q) := by
  cases w with
  | succ w => exact makes_row (Nat.succ_pos w) hq
  | zero =>
    have he : clean tiny 0 (rowVac (2^0)) = rowVac (2^0) := by
      rw [← ReachPad_add]
      exact ReachPad_self _
    change ‖run tinyRow (ket (zeros tiny)) - clean tiny 0 (rowVac (2^0))‖ ≤ _
    rw [tiny_run,he,sub_self,norm_zero]
    positivity

theorem any_fee (w q : ℕ) :
    nrow (2^w)+spare w q+((rowAny w q).length + 2) ≤ 40500100*2^w*profile w q := by
  cases w with
  | succ w => exact row_bound (Nat.succ_pos w) q
  | zero =>
    have hm : nrow (2^0) = 1 := by rw [nrow,rowDigits];rfl
    have hp : 1 ≤ profile 0 q := Nat.le_add_right (1^5) _
    change nrow (2^0)+0+(1+2) ≤ 40500100*1*profile 0 q
    omega

theorem some_width (hw : A2TM.Small F) : A2TM.Small (fun z => max (F z) 1) :=
  small_of_cap (max_fast hw.binary (fast_const 1)) (hw.add (A2TM.Small.const 1))
    (fun z => by omega)

theorem spare_fast (hw : A2TM.Small F) (hq : Fast G) :
    Fast (fun z => spare (F z) (G z)) := by
  have he : (fun z => spare (F z) (G z)) =
      (fun z => if 0<F z then rowWork (max (F z) 1) (G z) else 0) := by
    funext z
    cases F z with
    | zero => rfl
    | succ w => rw [if_pos (Nat.succ_pos _),max_eq_left (Nat.succ_pos w)];rfl
  rw [he]
  exact A2TM.choose (nat_lt.comp ((fast_const 0).pair hw.binary))
    (row_print (some_width hw) hq (fun z => (Nat.zero_lt_one.trans_le (le_max_right (F z) 1)))).1 (fast_const 0)

theorem any_print (hw : A2TM.Small F) (hq : Fast G) :
    Uniform parameters (fun z => nrow (2^F z)+spare (F z) (G z))
      (fun z => rowAny (F z) (G z)) := by
  have hp : ∀ z, 0 < max (F z) 1 := fun z => (Nat.zero_lt_one.trans_le (le_max_right (F z) 1))
  have hf := some_width hw
  obtain ⟨ha,hc⟩ := row_print hf hq hp
  have hu := nplus (row_fast (A2TMSqrt.power hf)) ha
  have h0 : Uniform parameters (fun _ => tiny) (fun _ => tinyRow) :=
    uniform_not (i:=fun _ => tinyIndex) (fast_const _) (fast_const _)
  let ok := fun d : ℕ → Σ n, Circuit n =>
    Uniform parameters (fun z => (d z).1) (fun z => (d z).2)
  let offered := fun z => select (decide (0<F z)) (makeRow (hp z) (G z)) tinyRow
  have h1 : ok offered := select_uniform (nat_lt.comp ((fast_const 0).pair hw.binary))
    hu (fast_const tiny) hc h0
  have he0 (w q : ℕ) (hw : 0<max w 1) :
      select (decide (0<w)) (makeRow hw q) tinyRow = ⟨_,rowAny w q⟩ := by
    cases w with
    | zero => rfl
    | succ w =>
      have e : max (w+1) 1 = w+1 := max_eq_left (Nat.succ_pos _)
      unfold select
      rw [if_pos (decide_eq_true (Nat.succ_pos _))]
      generalize max (w+1) 1 = t at hw e ⊢
      subst t
      rfl
  have he : offered = (fun z => ⟨_,rowAny (F z) (G z)⟩) := funext fun z => he0 _ _ (hp z)
  rw [he] at h1
  exact h1

end FourierSchur.ExteriorJoin

end
end

-- Exterior Dual Dense TM
section

/-! Binary addressing of every occupied group. The same row circuit is
placed at a different pair of data and auxiliary offsets in each call. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Dense
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorJoin (timeBits headBits title wide board embed SwapAction repeatGate tariff)
open GroupRows (field)
open SignalCopy (loc loc_fast)
open EffectiveLibraryBinary (nat_sub)
variable {s g e q b : ℕ} {G E N S M : ℕ → ℕ}

theorem address_fast {I : ℕ → ℕ} (hs : Fast S) (hg : Fast G) (he : Fast E) (hn : Fast N)
    (hi : Fast I) :
    Fast (fun x : ℕ × ℕ => address (S x.1) (G x.1) (E x.1) (N x.1) (I x.1) x.2) := by
  have a := fast_id (α:=ℕ × ℕ)
  have u := hs.comp a.fst
  have v := he.comp a.fst
  have z := hg.comp a.fst
  have l := hi.comp a.fst
  have d := fadd u v
  exact A2TM.choose (nat_lt.comp (a.snd.pair u)) a.snd
    (A2TM.choose (nat_lt.comp (a.snd.pair d))
      (fadd (fadd u (fmul l v)) (nat_sub.comp (a.snd.pair u)))
      (fadd (fadd (fadd u (fmul z v)) (fmul (fadd z l) (hn.comp a.fst)))
        (nat_sub.comp (a.snd.pair d))))

theorem active_fast (hs : Fast S) (hg : Fast G) (he : Fast E) (hn : Fast N) :
    Fast (fun z => active (S z) (G z) (E z) (N z)) :=
  fadd (fadd hs (fmul hg he)) (fmul (fadd hg hg) hn)

theorem line_val (s e n : ℕ) (i : Fin g) (j : Fin (s+(e+n))) :
    address s g e n i.val j.val = (line s e n i (.inl j)).val := by
  rw [line,layout_active]
  rfl

theorem action_print (hs : Fast S) (hg : Fast G) (he : Fast E) (hn : Fast N)
    {I : ∀ z, Fin (G z)} (hi : Fast (fun z => (I z).val))
    {V : ∀ z, Circuit (S z+(E z+N z))}
    (hv : Uniform parameters _ V) :
    Uniform parameters _ (fun z => action (S z) (E z) (N z) (I z) (V z)) := by
  unfold action
  exact Rewire.uniform (M:=fun z => active (S z) (G z) (E z) (N z)) hv (fun z => line (S z) (E z) (N z) (I z)) id
    (SmallUniform.binary_k _) _ (active_fast hs hg he hn) (fun _ => rfl)
    (fun z => address (S z) (G z) (E z) (N z) (I z).val)
    (address_fast (I:=fun z => (I z).val) hs hg he hn hi) (fun z => line_val _ _ _ _)

theorem bank_steps (s g e n : ℕ) (hg : 1 ≤ g) (V : Circuit (s+(e+n))) :
    (List.range g).flatMap (fun i => action s e n (loc hg i) V) = bankRun s g e n V := by
  have hr : (List.finRange g).map Fin.val = List.range g := by apply List.ext_getElem <;> simp
  rw [← hr,List.flatMap_map,bankRun]
  refine List.flatMap_congr ?_
  intro i _
  have hi : loc hg i.val = i := Fin.ext (min_eq_left (by omega))
  rw [hi]

theorem bank_print (hs : Fast S) (hg : Fast G) (he : Fast E) (hn : Fast N)
    (h₁ : ∀ z, 1 ≤ G z) {V : ∀ z, Circuit (S z+(E z+N z))}
    (hv : Uniform parameters _ V) (hl : ∀ z, 0 < (V z).length) :
    Uniform parameters _ (fun z => bankRun (S z) (G z) (E z) (N z) (V z)) := by
  have h := TMPair.unpair.fst
  let D := fun z i => action (S z) (E z) (N z) (loc (h₁ z) i) (V z)
  have hr : SmallUniform.rows D G = fun z => bankRun (S z) (G z) (E z) (N z) (V z) :=
    funext fun z => bank_steps _ _ _ _ (h₁ z) _
  rw [← hr]
  refine uniform_range D (active_fast hs hg he hn) hg ?_ ?_
  · intro z
    rw [hr,bank_length]
    exact Nat.le_mul_of_pos_right _ (hl z)
  exact action_print (hs.comp h) (hg.comp h) (he.comp h) (hn.comp h)
    (I:=fun z : ℕ => loc (h₁ z.unpair.1) z.unpair.2)
    (loc_fast h₁ hg) (SmallUniform.uniform_reindex hv h)

end Dense
end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Dense Dispatch
section

/-! Generate the requests, gather by stable sorting, apply a single
bank of row operations and invert both routing passes. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Dense
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorJoin (timeBits headBits title wide board embed SwapAction repeatGate tariff)
open GroupRows (field)
open SignalCopy (loc loc_fast)
open EffectiveLibraryBinary (nat_sub)
variable {s g e q b : ℕ} {G E N S M : ℕ → ℕ}

abbrev space (K g q w b p e n : ℕ) :=
  timeBits p + g*e + Unpack.bank K (g+g) (q+1) w (b^2) ((g+g)*n)

def dispatch (K g q w b p e n : ℕ) (h : field K (g+g) w b ≤ n)
    (V : Circuit (timeBits p+(e+n))) : Circuit (space K g q w b p e n) :=
  Unpack.shell (timeBits p+g*e) K (g+g) (q+1) w (b^2) ((g+g)*n)
    (Window.execute K (g+g) (q+1) w b (timeBits p+g*e) n h (bankRun (timeBits p) g e n V))

theorem dispatch_trace {F : Circuit m} {V : Circuit (timeBits p+(e+n))}
    (q : ℕ) (h : field K (g+g) w b ≤ n) (ht : Trace F V r) :
    Trace F (dispatch K g q w b p e n h V) (g*r) :=
  Unpack.shell_trace (Window.trace _ h (bank_trace g ht))

def overhead (K g q w b : ℕ) :=
  4*Unpack.used K (g+g) (q+1) w +
  4*(12*GroupFlat.scratch K (g+g) (q+1) w (b^2)+(GroupFlat.half K (g+g) w (b^2)+1))

theorem dispatch_length (p q e : ℕ) (h : field K (g+g) w b ≤ n)
    (V : Circuit (timeBits p+(e+n))) :
    (dispatch K g q w b p e n h V).length ≤ overhead K g q w b + g*V.length := by
  refine (Unpack.shell_price _).trans ?_
  rw [Window.count_gates,bank_length,overhead]
  have he := GroupFlat.gates K (g+g) (q+1) w (b^2)
  omega

theorem dispatch_invoice (p q e : ℕ) (h : field K (g+g) w b ≤ n)
    (V : Circuit (timeBits p+(e+n))) (F : Circuit m) (hv : V.length ≤ o+r*F.length) :
    (dispatch K g q w b p e n h V).length ≤ overhead K g q w b + g*o + (g*r)*F.length := by
  refine (dispatch_length p q e h V).trans ?_
  rw [Nat.add_assoc (overhead K g q w b) (g*o) _,Nat.mul_assoc g r _,← Nat.mul_add]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ hv)

variable {P B D Q : ℕ → ℕ}

theorem dispatch_print (hk : Fast D) (hg : Fast G) (hq : Fast Q) (hw : Fast W) (hb : Fast B)
    (hp : Fast P) (he : Fast E) (hn : Fast N) (h₁ : ∀ z, 1 ≤ G z)
    (h : ∀ z, field (D z) (G z+G z) (W z) (B z) ≤ N z)
    {V : ∀ z, Circuit (timeBits (P z)+(E z+N z))}
    (hv : Uniform parameters _ V) (hl : ∀ z, 0 < (V z).length) :
    let L := fun z => space (D z) (G z) (Q z) (W z) (B z) (P z) (E z) (N z)
    let A := fun z => dispatch (D z) (G z) (Q z) (W z) (B z) (P z) (E z) (N z) (h z) (V z)
    Fast L ∧ Uniform parameters L A ∧ Uniform parameters L (fun z => dagger (A z)) := by
  have hs := ExteriorJoin.time_fast hp
  have ha := bank_print hs hg he hn h₁ hv hl
  have hpre := fadd hs (fmul hg he)
  have hm := fadd hg hg
  have hi := fadd hq (fast_const 1)
  have hr := Window.compiler hk hm hi hw hb hpre hn h ha
  have hh : Fast (fun z => B z ^ 2) := by simp_rw [sq]; exact fmul hb hb
  exact Unpack.shell_uniform hpre hk hm hi hw hh (fmul hm hn)
    (fun z => (h₁ z).trans (Nat.le_add_right _ _)) hr.2.1

end Dense
end FourierSchur.ExteriorDual

end
end

-- Exterior Dual Dense Mask
section

/-! Convert the runtime count of a sorted group to the two copies of
the active prefix mask. An overfull group has a zero active prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Dense
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

open PulseRoutePlace (relabel relabel_length run_relabel transport transport_ket)
open Guard (Trace primitive)
open EffectiveLibraryBinary (nat_lt nat_eq)
variable {W : ℕ → ℕ}

open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ExteriorJoin (timeBits headBits title wide board embed SwapAction repeatGate tariff)
open GroupRows (field)
open SignalCopy (loc loc_fast)
open EffectiveLibraryBinary (nat_sub)
variable {s g e q b : ℕ} {G E N S M : ℕ → ℕ}

open SmallUniform
variable {u v j i a d : ℕ} {x : ℕ → Bool}

def digits (d K : ℕ) := d + SmallValid.bits (K+1)
def stride (d K : ℕ) := 1 + 7*digits d K
def checks (d K : ℕ) := stride d K * (K+1)
def rate (d K : ℕ) := 2 + (checks d K + 4*K)
def narrowed (K k : ℕ) := if k ≤ K then k else 0

def bus (z a d : ℕ) := joinAt d (fun i => a+i) (fixedWord z 0)

def compareAt (z a d K i : ℕ) :=
  compareRows (z+2+stride d K*i) (fixedWord z i) (bus z a d)

def flagAt (z d K i : ℕ) := z+2+stride d K*i + 7*digits d K

def selectAt (z d K i : ℕ) :=
  selectBody (z+2+checks d K+4*i) z (flagAt z d K i) (flagAt z d K K)

def maskTable (z a d K : ℕ) :=
  concatAt 2 firstPair
    (concatAt (checks d K) (tile (stride d K) (compareAt z a d K))
      (tile 4 (selectAt z d K)))

def value (z d K i : ℕ) := z+2+checks d K+4*i + 3

theorem flag_before (z d : ℕ) (hi : i ≤ K) : flagAt z d K i < z+2+checks d K := by
  have h := Nat.mul_le_mul_left (stride d K) hi
  rw [checks,Nat.mul_succ,flagAt]
  unfold stride at *
  omega

theorem prefix_safe (h : a+d ≤ n) :
    Live n (rate d K) (maskTable n a d K) := by
  apply concat_safe (firstPair_safe _)
  apply concat_safe
  · apply tile_safe
    intro i _
    apply compare_safe
    · intro j hj
      exact (fixedWord_safe n i _ j hj).trans_le (Nat.le_add_right _ _)
    intro j hj
    simp only [bus,joinAt,fixedWord,bitAddr]
    split_ifs <;> omega
  apply tile_safe
  intro i hi
  exact select_safe (by omega)
    ((flag_before n d hi.le).trans_le (Nat.le_add_right _ _))
    ((flag_before n d (le_refl K)).trans_le (Nat.le_add_right _ _))

theorem prefix_before (z d K : ℕ) : Accepts (z+rate d K) K (value z d K) := by
  intro i hi
  unfold value rate
  omega

theorem count_digit (h : k < 2^d) : k < 2^digits d K :=
  h.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

theorem lane_digit (d : ℕ) (hi : i ≤ K) : i < 2^digits d K :=
  (show i < K+1 by omega).trans_le ((Nat.le_pow_clog (by decide : 1<2) (K+1)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))

theorem bus_read (hk : k<2^d) (hz : FixedPair x n)
    (h : Encodes x d (fun i => a+i) k) (K : ℕ) : Encodes x (digits d K) (bus n a d) k := by
  have e := join_value hk h (fixedWord_run hz 0 (SmallValid.bits (K+1)))
  rw [SmallUniform.field,mul_zero,add_zero] at e
  exact e

theorem prefix_run (hk : k<2^d) (h : Encodes x d (fun i => a+i) k)
    (he : Runs n (rate d K) (maskTable n a d K) x) :
    FixedPair x n ∧ Reads x (value n d K) (ExteriorMask.mask K (narrowed K k)) := by
  obtain ⟨ha,hb⟩ := concat_run he
  obtain ⟨hc,hs⟩ := concat_run hb
  have hz := firstPair_run ha
  have hf (j : ℕ) (hj : j ≤ K) : x (flagAt n d K j) = decide (j < k) :=
    compare_result (tile_run hc j (by omega)) (fixedWord_run hz j _)
      (bus_read hk hz h K) (lane_digit d hj) (count_digit hk)
  refine ⟨hz,?_⟩
  intro i
  have hu := select_result (tile_run hs i.val i.isLt)
  rw [hf K le_rfl,hf i.val i.isLt.le,hz.1] at hu
  change x (value n d K i.val) = decide (i.val < narrowed K k)
  rw [value,hu,narrowed]
  by_cases hq : k ≤ K
  · simp [hq,Nat.not_lt.mpr hq]
  simp [hq,Nat.lt_of_not_ge hq]

end Dense
end FourierSchur.ExteriorDual

end
end
