import FourierSchur.ExteriorPowers.ExteriorDualDenseBundle
import FourierSchur.AlphabetCircuits.InterlockApplication
import FourierSchur.ExteriorPowers.ExteriorTintPlace
import FourierSchur.Fourier.InverseCompilation
import FourierSchur.Hecke.BasisChange

-- Exterior Tint Operation Print
section

/-! Output-sensitive binary generation of the entire physical pulse.
All four selectors can vary with the request, so a common family of
binary printers suffices for a nonconstant list of pulses. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorTint.Masked
open Model Model.Generation OriginalAlphabet
open ExteriorDual
open ExteriorJoin (timeBits)
open PulseSlot.Variable.Physical.Masked
open ExteriorFlow (Choice)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical
variable {K J W B P R N : ℕ → ℕ} {D : ℕ → Bool} {V : ℕ → Choice}

theorem uniform_bit {A : ℕ → ℕ} (ha : Fast A)
    (F : Bool → ∀ z, Circuit (A z)) (hf : ∀ i, Uniform parameters _ (F i))
    {f : ℕ → Bool} (h : Fast f) :
    Uniform parameters A (fun z => F (f z) z) := by
  have he : (fun z => F (f z) z) = fun z => if f z then F true z else F false z := by
    funext z
    cases f z <;> rfl
  rw [he]
  exact Dynamic.either ha (hf true) (hf false) h

theorem operation_print (hk : Fast K) (hk₁ : ∀ z, 0 < K z)
    (hj : Small J) (hw : Small W) (hb : Fast B) (hp : Fast P)
    (hn : Fast N) (hr : Fast R) (hr₁ : ∀ z, 0 < R z)
    (h : ∀ z, 2^(W z)+2^(W z) ≤ B z) (hd : Fast D)
    (hc : Fast (fun z => (V z).1)) (ha : Fast (fun z => (V z).2.1))
    (hu : Fast (fun z => (V z).2.2.val))
    {U : ∀ z, Circuit (N z)} (hU : Uniform parameters N U) :
    let size := fun z => operationSize (K z) (J z) (W z) (B z) (P z) (N z)
    let F := fun z => operation (K z) (J z) (W z) (B z) (P z) (R z) (h z) (D z) (V z) (U z)
    Fast size ∧ Uniform parameters size F ∧ Uniform parameters size (fun z => dagger (F z)) := by
  intro size F
  have gj := A2TMSqrt.power hj
  have gw := A2TMSqrt.power hw
  have ht : Fast (fun z => timeBits (P z)) :=
    fadd (fmul (fast_const 2) hp) (fast_const 4)
  have he : Fast (fun z => traySize (J z) (W z)) :=
    fmul gj (fmul (fmul gw gw) (SmallUniform.index_fast.comp (fadd gw gw)))
  have hd' : Fast (fun z => wordSize (K z) (J z) (W z)) :=
    ExteriorTint.raw_fast hk (fadd hj.binary (fast_const 1)) hw.binary
  have hs : Fast (fun z => Link.scratch (K z)) := fmul (fadd hk hk) (fast_const 1)
  have hh := fun d => Dense.program_print hk gj hj.binary hw.binary gw hb hp hn hr
    (fun z => Nat.two_pow_pos (J z)) hr₁ h hU d
  have hwk : Fast (fun z => workSize (K z) (J z) (W z) (B z) (P z) (N z)) :=
    (hh false).1
  have hsize : Fast size := span_fast ht hk hj hw hwk
  let C := fun (d q a : Bool) (z : ℕ) =>
    inside (K z) (J z) (W z) (B z) (P z) (R z) (h z) d (q,a,0) (U z)
  have hC (d q a : Bool) : Uniform parameters size (C d q a) := by
    have h₀ := ExteriorDual.Select.route_print
      (U:=fun z => dataBank (K z) (J z) (W z) (B z) (P z) (N z)) ht hd' hs he hwk a q
      (fun z => wordFits (K z) (J z) (W z) (B z) (P z) (N z))
      (fun z => workFits (K z) (J z) (W z) (B z) (P z) (N z))
      (hh (q && d)).2.1
    exact ClockLift.Stripe.uniform
      (fun z => finCongr (total_size (K z) (J z) (W z) (B z) (P z) (N z)))
      (fun _ i => i) (fast_id (α:=ℕ × ℕ)).snd (fun _ _ => rfl) hsize h₀
  have hi : Uniform parameters size (fun z =>
      inside (K z) (J z) (W z) (B z) (P z) (R z) (h z) (D z) (V z) (U z)) :=
    uniform_bit hsize (fun d z => C d (V z).1 (V z).2.1 z)
      (fun d => uniform_bit hsize (fun q z => C d q (V z).2.1 z)
        (fun q => uniform_bit hsize (C d q) (hC d q) ha) hc) hd
  exact ⟨hsize,wrap_uniform (V:=V) ht hk₁ hk hj hw hwk hd hc ha hu hi⟩

end FourierSchur.ExteriorTint.Masked

end
end

-- Exterior Tint Prefix Relay
section

/-! Every active row in the group schedule is implemented by the same
printed variable-length physical circuit. Width and alternating support
are consequences of the initial spectral restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.ExteriorTint.Local
open HaarLoops HaarTrace Collective
open Tableaux (Word)
open ExteriorPulse (Row Slot)
open ExteriorHaar (W Register localData localField standardData standardHamilton)
open ExteriorTint.Masked (groupWord group_at)
open OriginalAlphabet (fullEntries fullHamiltonian)
open Finset (sum_congr sum_comm)
open WordCasimir (vec E)
open scoped Matrix Matrix.Norms.L2Operator Classical
attribute [local instance 9000] space_complete
variable {k l r g n m : ℕ}
open ExteriorPulse (Order fill sgn weight)
open ExteriorHaar (initial)
open scoped BigOperators
variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]
open ExteriorFlow (install install_data Choice)
open ExteriorHaar (route routing rawGroups)
open ExteriorDual (woven supported dataWidth)
open scoped ExteriorHaar
variable {hg : ∃ n : ℕ, g = 2^n} {L b : ℕ} {M : ℝ} {d : Bool} {v : Choice}
open Model Model.Generation
open ElementaryFixed (quant)
open ExteriorDual.Dense (order full_room extra_room fit_leg localWords envelope
  relay narrowed relay_error relayState encodedCount)
open PulseRoutePlace (transport)
open SmallCycleControl (tagged)
open ExteriorJoin (SwapAction tariff)
variable {u p R : ℕ}

theorem row_prefix [NeZero r] (hL : 0 < L) (hM : 0 ≤ M)
    (hb : (r:ℝ) * M ≤ b) (hr : r+r ≤ b) {a : Fin g} {T : Data k l g r m}
    (ht : Clause a v.1 T) (z : Register g r) {x : W k l g r}
    (ha : Alternating x) (hx : (install k l r hg d v).bad (install_data v d) L b M x = 0)
    (G : List (Fin g)) {U : Circuit n} {ε t : ℝ} (hs : SwapAction U p (b^2) b ε)
    (e : Bits u) (hc : m < 2^u) (he : encodedCount e m) (hR : b = R*r) (hy : |t| ≤ 1) :
    let F := relay p u R (NeZero.pos r) (show r*r ≤ b^2 by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)) hr (v.1 && d) U
    let y := rawGroups k l r d v G t (route k l (routing r hg d v) x)
    let y' := ExteriorFlow.phase (standardHamilton k l r d v.1 v.2.1 a) (-t) y
    let s := slice v.2.1 a z T
    let B := rowBlock (m:=m) b n (NeZero.pos r) e (quant p t)
    let δ := tariff p m R ε * ‖s y‖
    ‖run F (B (s y)) - B (s y')‖ ≤ δ ∧
      ‖run (dagger F) (B (s y')) - B (s y)‖ ≤ δ := by
  intro F y y' s B δ
  have hzero : y' = ExteriorFlow.phase (standardHamilton k l r d v.1 v.2.1 a) (-t) y := rfl
  by_cases hi : s y = 0
  · have hi' : s y' = 0 := by
      rewrite [hzero]
      unfold s
      rewrite [slice_phase ht]
      exact (congrArg _ hi).trans (map_zero _)
    simp only [δ,hi,hi',B,rowBlock_zero,map_zero,sub_zero,norm_zero,mul_zero,le_refl,and_self]
  obtain ⟨hf,hd,hm,hf₁,hn,hf₂⟩ := recovered_prefix hL hM hb hr ht z ha hx G t
  have hl : r*r ≤ b^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hk : narrowed (b^2) m = m := if_pos (hm hi)
  have h := relay_error hs (NeZero.pos r) hl hr (v.1 && d) e hc he hk
    (by omega : r ≤ b) (le_refl b) hR hf hd hy
  have hi₁ : s y = woven m r (recover (s y)) := hf₁
  have hi₂ : s y' = woven m r (ExteriorDual.pulse m r (v.1 && d) t (recover (s y))) := hf₂
  have hδ : δ = tariff p m R ε * ‖recover (s y)‖ :=
    congrArg (fun r : ℝ => tariff p m R ε * r) hn.symm
  rewrite [hi₂,hδ]
  have eh : B (s y) = relayState (b^2) b n (NeZero.pos r) e (quant p t) (recover (s y)) :=
    (congrArg B hi₁).trans (rowBlock_woven _ _ _ _ _ _)
  rewrite [eh]
  exact h

end FourierSchur.ExteriorTint.Local

end
end

-- Exterior Flow Dense Polynomial
section

/-! The single polynomial used for the dense alphabet. It covers the
clock, every auxiliary comparator and the weighted recursive calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.ExteriorFlow.Program.DenseCost
open DigitalPulse.Edge.Dispatch.Coordinate.Inline.Rates
open HaarFinalParam (degree bits)
open HaarTail (capacity)
open PulseRoute (widthN)
open PaddedPhysical (countPower)
variable {L K j w b c d : ℕ}

def repeatCount (L c : ℕ) := 2*L^(degree c)
def volume (c : ℕ) : Polynomial ℕ := 1+2*weight c
def digits (c : ℕ) : Polynomial ℕ :=
  Polynomial.X^2+volume c+2+32*Polynomial.X^3+2*Polynomial.X^(degree c)
def bill (c : ℕ) : Polynomial ℕ := volume c * factor (digits c) + weight c

theorem volume_eval (c L : ℕ) : (volume c).eval L = 1 + 2*(weight c).eval L := by
  simp [volume]

theorem digits_eval (c L : ℕ) :
    (digits c).eval L = L^2+(volume c).eval L+2+32*L^3+repeatCount L c := by
  simp [digits,repeatCount]

theorem bill_eval (c L : ℕ) :
    (bill c).eval L = (volume c).eval L * factor ((digits c).eval L) + (weight c).eval L := by
  unfold bill factor rowFactor routeFactor scratchRate indexRate lookup scan sorter
  simp

theorem direct_bounds
    (hg : 2^j = Moments.groupCount K (bits L c d))
    (hr : 2^w = Moments.groupSize K (bits L c d))
    (hs : 2^bits L c d ≤ K) (hL : 1 ≤ L) :
    let b := capacity (2^w) L c
    let m := repeatCount L c
    2^w+2^w ≤ b ∧ 1 ≤ m ∧ (2^j*m)*b^2 ≤ K*(weight c).eval L ∧
      K+(2^j+2^j)*b^2 ≤ K*(volume c).eval L := by
  intro b m
  have h₁ := Nat.one_le_pow (degree c) L hL
  have h₂ : 1 ≤ m := Nat.mul_pos (by decide) h₁
  have h₃ : 2^w+2^w ≤ b := by
    rw [← two_mul]
    exact Nat.le_mul_of_pos_right _ h₁
  have ha : 2^j*m*b^2 ≤ K*(weight c).eval L := by
    have he := dense_weight hg hr hs
    dsimp only at he
    rw [PulseCompact.repeats_exact] at he
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (show 0 < 30 by decide))).trans he
  have hh := (Nat.mul_le_mul_right (b^2) (Nat.le_mul_of_pos_right (2^j) h₂)).trans ha
  refine ⟨h₃,h₂,ha,?_⟩
  rw [volume_eval]
  linarith only [hh]

theorem digit_limit (hk : Nat.clog 2 K ≤ L^2)
    (hv : K+(2^j+2^j)*b^2 ≤ K*(volume c).eval L) (hb : 2^w+2^w ≤ b) :
    let N := (digits c).eval L
    widthN (K+(2^j+2^j)*b^2) ≤ N ∧ j+1+1 ≤ N ∧ w+1 ≤ N ∧
      32*L^3 ≤ N ∧ repeatCount L c ≤ N := by
  intro N
  let S := K+(2^j+2^j)*b^2
  have hp : K ≤ 2^(L^2) := (Nat.le_pow_clog (by decide : 1<2) K).trans
    (Nat.pow_le_pow_right (by decide) hk)
  have hpow : S+1 ≤ 2^(L^2+(volume c).eval L) := by
    rw [pow_add]
    exact lt_of_le_of_lt (hv.trans (Nat.mul_le_mul_right _ hp))
      (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (Nat.two_pow_pos _))
  have hc : widthN S ≤ L^2+(volume c).eval L := Nat.clog_le_of_le_pow hpow
  have h₀ : 1 ≤ 2^w := Nat.two_pow_pos _
  have h₁ : 1 ≤ b := by omega
  have h₂ : 2^j*b^2 ≤ S := (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans
    (Nat.le_add_left _ _)
  have h₃ : 2^j ≤ S := (Nat.le_mul_of_pos_right _ (pow_pos h₁ 2)).trans h₂
  have h₄ : b^2 ≤ S := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j)).trans h₂
  have h₅ : b ≤ b^2 := by simpa only [pow_one] using Nat.pow_le_pow_right h₁ (by decide : 1 ≤ 2)
  have hdeg (u : ℕ) (hu : 2^u ≤ S) : u ≤ L^2+(volume c).eval L := by
    have h := Nat.clog_mono_right 2 (hu.trans (Nat.le_succ S))
    rw [Nat.clog_pow _ _ (by decide)] at h
    exact h.trans hc
  have hj := hdeg j h₃
  have hw := hdeg w (by omega)
  unfold N
  rw [digits_eval]
  change widthN S ≤ _ ∧ _
  omega

theorem dense_limits (c : ℕ) :
    ∃ e : ℕ, ∀ {L K d j w : ℕ}, 240 ≤ L → Nat.clog 2 K ≤ L^2 →
      2^j = Moments.groupCount K (bits L c d) →
      2^w = Moments.groupSize K (bits L c d) → 2^bits L c d ≤ K →
      let b := capacity (2^w) L c
      ∀ p ≤ 32*L^3,
      let m := repeatCount L c
      ExteriorTint.Masked.allowance K j w b p m + 2*(2*p+4) ≤ K*L^e ∧
      2^j*m*b^2 ≤ K*L^e := by
  obtain ⟨a,f,ht⟩ := SmallQFT.eval_power (bill c)
  refine ⟨a+f,?_⟩
  intro L K d j w hL hk hg hr hs b p hprec m
  have h₀ : 1 ≤ L := by omega
  have hk' : 1 ≤ K := (show 1 ≤ 2^bits L c d from Nat.two_pow_pos _).trans hs
  obtain ⟨hb,_,harea,hv⟩ := direct_bounds hg hr hs h₀
  obtain ⟨hz,hj,hw,hp,hm⟩ := digit_limit hk hv hb
  have hm' := allowance_bound hk' hb hz hj hw (hprec.trans hp) hm
  have hh := (ht L h₀).trans (Nat.mul_le_mul_right _
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (show 2 ≤ L by omega) a)))
  rw [← pow_add,bill_eval] at hh
  have hf := Nat.mul_le_mul_left K hh
  rw [mul_add,← mul_assoc] at hf
  exact ⟨hm'.trans ((Nat.mul_le_mul_right _ hv).trans ((Nat.le_add_right _ _).trans hf)),
    harea.trans ((Nat.le_add_left _ _).trans hf)⟩

end FourierSchur.ExteriorFlow.Program.DenseCost

end
end

-- Recursive Compiler Market Bank
section

/-! The slot library for the recursive rows is the actual tensor library. Keep one common precision witness across all capacities and cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Reduction
open Model QueryPhysical
open TransformReduction (Machine)
open InteractionLayerNext (Printed)
open MainPhysical (access joinBank)
open MainPhysical.Digital (row_printer row_program)
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open PermutationNetwork (job)
open RecursionNodePrint (usable usable_iff)
variable {V T : Machine} {K s t e N L m d n M D : ℕ} {a : ℝ}

def tensor := pool 1 10 growthRate

def genuine (s K : ℕ) (a : ℝ) :=
  ∀ N ≥ K, ∃ u : ℕ, Deploy.fractionAt u + 3 ≤ s*N ∧
    ∀ n b (F : Circuit n), joinBank tensor N n b F →
      TensorOccurrence b u F (Real.exp (-a*N))

theorem bank :
    ∃ (V T : Machine) (s K t e : ℕ) (a : ℝ), 0<a ∧ Printed V ∧
      access V tensor t K ∧ row_program V T t K e ∧ genuine s K a := by
  obtain ⟨V,G,R,a,s,H,t,hv,ha,_,_,_,hp⟩ := MainLayer.provision.{0}
  obtain ⟨T,J,e,ht,ho,hd,hl,hr,hsize⟩ :=
    row_printer hv (show 40 ≤ max t 40 from le_max_right ..)
  let K := max (max H 1) J
  refine ⟨V,T,s,K,max t 40,e,a,ha,hv,?_,⟨ht,?_,hd,?_,?_,hsize⟩,?_⟩
  · intro N hN M D hM hD hm hd
    obtain ⟨hk,_⟩ := max_le_iff.mp hN
    obtain ⟨hk,hpos⟩ := max_le_iff.mp hk
    obtain ⟨hg,hr,_,_,_,_,_,hw⟩ := hp N hk
    have he : N^t ≤ N^(max t 40) := Nat.pow_le_pow_right hpos (le_max_left _ _)
    exact ⟨G.eval N,R.eval N,_,hg.trans he,hr.trans he,(hw M D hM hD hm hd).1⟩
  · exact fun N hn => ho N ((le_max_right ..).trans hn)
  · exact fun N hn => hl N ((le_max_right ..).trans hn)
  · exact fun N hn => hr N ((le_max_right ..).trans hn)
  intro N hN
  have hk : H≤N := (le_max_left H 1).trans ((le_max_left _ J).trans hN)
  obtain ⟨_,_,u,_,hu,_,_,hw⟩ := hp N hk
  refine ⟨u,hu,?_⟩
  rintro n b F ⟨M,D,hM,hD,hm,hd,hF⟩
  exact (hw M D hM hD hm hd).2.2.1 n b F hF

end FourierSchur.RecursiveCompiler.Reduction

end
end

-- Recursive Compiler Market Price
section

/-! A gate by gate transcript in terms of valid physical tensor calls, including all placements and adjoints. The logarithmic exponent is shared by both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Reduction
open Model QueryPhysical
open TransformReduction (Machine)
open InteractionLayerNext (Printed)
open MainPhysical (access joinBank)
open MainPhysical.Digital (row_printer row_program)
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open PermutationNetwork (job)
open RecursionNodePrint (usable usable_iff)
variable {V T : Machine} {K s t e N L m d n M D : ℕ} {a : ℝ}

open RowExtension (Paid)
open RowHalvingScale (Bounded)
variable {u g P J F b c : ℕ} {δ : ℝ} {lib lib' : Library} {l : List ℕ} {z : Circuit n}

def calls (u : ℕ) (δ : ℝ) : Library := fun _ b U => TensorOccurrence b u U δ

theorem transport (h : ∀ n b U, lib n b U → lib' n b U)
    (hb : Extended lib n b z) : Extended lib' n b z := by
  induction hb with
  | seed hx => exact .seed (h _ _ _ hx)
  | inverse hx ih => exact .inverse ih
  | conjugate hx ih => exact .conjugate ih
  | layout e hx ih => exact .layout e ih

theorem transcript (h : ∀ n b U, lib n b U → lib' n b U)
    (hb : Billed (Extended lib) z g l) : Billed (Extended lib') z g l := by
  induction hb with
  | gates U => exact .gates U
  | call hx => exact .call (transport h hx)
  | seq _ _ ih ik => exact .seq ih ik

def envelope (e g : ℕ) := max (g+1) (2*e+1)
def radius (L m d c : ℕ) := min (d:ℝ) (Real.sqrt m)*(L:ℝ)^c

theorem volume (hl : 3≤L) (hp : P≤L) (m g e : ℕ) :
    P*m*L^g ≤ m*L^(envelope e g) := by
  calc
    _ ≤ L*m*L^g := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)
    _ = m*L^(g+1) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left ..))

theorem height (hl : 3≤L) (m d g e : ℕ) :
    Splice.peak L m d e ≤ radius L m d (envelope e g) := by
  have h : (3:ℝ) ≤ L := by exact_mod_cast hl
  have hk : 0 ≤ min (d:ℝ) (Real.sqrt m) := le_min (by positivity) (by positivity)
  unfold Splice.peak radius
  calc
    _ ≤ ((L:ℝ)*min (d:ℝ) (Real.sqrt m))*(L:ℝ)^(2*e) := by gcongr
    _ = min (d:ℝ) (Real.sqrt m)*(L:ℝ)^(2*e+1) := by rw [pow_succ];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (le_max_right ..)) hk

theorem retag (h : ∀ n b U, lib n b U → lib' n b U) (hl : 3≤L) (hp : P≤L)
    (hb : Paid lib z (P*m*L^g+F) (P*m*L^g) (Splice.peak L m d e)) :
    Paid lib' z (m*L^(envelope e g)+F) (m*L^(envelope e g)) (radius L m d (envelope e g)) := by
  obtain ⟨j,hj,l,⟨hl₁,hl₂⟩,hf⟩ := hb
  have v := volume hl hp m g e
  exact ⟨j,hj.trans (Nat.add_le_add_right v _),l,
    ⟨hl₁.trans v,fun i hi => (hl₂ i hi).trans (height hl m d g e)⟩,transcript h hf⟩

end FourierSchur.RecursiveCompiler.Reduction

end
end

-- Recursive Compiler Market Socket
section

/-! A direct Fourier child is supplied as a physical circuit, with its own work register. The three uses below share the actual supplied list. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
open Model SmallUniform A2TM
open EffectiveLibraryBits hiding pack
open InteractionLayerNext (Printed PortAction chain chain_action chain_printed)
open InteractionLayerNext.Rows (directed pack)
open RowRecursionPrice (Input width delta tolerance)
open TransformReduction (Machine)
open QueryPhysical (Library)
open RowExtension (Paid)
open RecursiveTransform.Front (ordinary ordinary_print ordinary_actual ordinary_fee)
open Direct (Enc)
open Direct.Explicit
open Direct.Explicit.Lane
open RectRegisters (Item)
open NandCompiler (ket)
variable {L M N m n w v r d s u K J : ℕ} {A H : ℝ} {lib : Library}
variable {E F : Box} {T V : Machine} {f g l y : ℕ → ℕ}

abbrev Family := ℕ → ℕ → Box

def accepts (F : Box) (n v : ℕ) (ε : ℝ) :=
  ∃ h : RectRegisters.W n ≤ F.1, Restricted.Action (F:=F) v h ε

def complete (X : Family) (ε : ℝ) := ∀ n w, accepts (X n w) n w ε

theorem weaken {ε η : ℝ} (h : accepts F n v ε) (hu : ε≤η) : accepts F n v η := by
  obtain ⟨h,g⟩ := h
  exact ⟨h,fun x y hv hn => (g x y hv hn).trans hu⟩

def entry (hn : 2≤n) (hd : 2≤d) (N : ℕ) (F : Box) :=
  Lane.applyFourier n d (ordinary hn hd (Lane.denominator N)) F

def cell (hn : 2≤n) (hd : 2≤d) (v N : ℕ) (F : Box) :=
  Lane.bundle n d (Lane.pieces hn d v N) (entry hn hd N F)

theorem lane (hn : 2≤n) (hd : 2≤d) (h : (A+1)*L≤N)
    (hf : accepts F n v (tolerance A L/8)) :
    PortAction (entry hn hd N F).2 (basis (n:=n) (v:=v) hd) image
      (1/(Lane.denominator N:ℝ) + tolerance A L/8) := by
  obtain ⟨hw,ha⟩ := hf
  exact apply_action (C:=ordinary hn hd (Lane.denominator N)) (F:=F) hd
    (ordinary_actual hn hd (Lane.denom_pos _)) (by unfold tolerance; positivity) hw ha

theorem linked (hn : 2≤d*v) (hd : 2≤d) (hv : 1≤v) (h : (A+1)*L≤N)
    (hf : accepts F (d*v) v (tolerance A L/8)) (p : Pieces)
    (a : PortAction p.init.2 (fun i : Item (d*v) d v => ket i.input) start 0)
    (b : PortAction p.middle.2 (upper (n:=d*v) (v:=v) hd) (lower hd) (tolerance A L/8))
    (c : Transfer p.swap (d*v) d v hd) :
    Enc (Lane.bundle (d*v) d p (entry hn hd N F)) (d*v) d v (by omega) (tolerance A L) := by
  let S := entry hn hd N F
  have e : 0 < tolerance A L := Real.exp_pos _
  have he : 0 ≤ 1/(Lane.denominator N:ℝ) + tolerance A L/8 := by positivity
  have g := lane hn hd h hf
  have t := chain_action (c:=p.init) (c':=unpack (d*v) S) a (unpack_run (S:=S) hd he g)
  have q := chain_action (c:=chain p.init (unpack (d*v) S)) (c':=p.middle) t b
  have z := chain_action (c:=chain (chain p.init (unpack (d*v) S)) p.middle)
    (c':=finish (d*v) d S p.swap) q (finish_run (S:=S) hd he g c)
  obtain ⟨i,j,a'⟩ := final (S:=Lane.bundle (d*v) d p S) hd hv z
  refine ⟨i,j,?_⟩
  intro I inst f x
  exact ⟨(a' I f x).1,(a' I f x).2.trans
    (mul_le_mul_of_nonneg_right (by linarith [Lane.defect h]) (norm_nonneg _))⟩

theorem rectangular (hn : 2≤d*v) (hd : 2≤d) (hv : 1≤v) (h : (A+1)*L≤N)
    (hf : accepts F (d*v) v (tolerance A L/8)) (Z : Box)
    (b : PortAction Z.2 (upper (n:=d*v) (v:=v) hd) (lower hd) (tolerance A L/8)) :
    Enc (Lane.bundle (d*v) d (Lane.fill (n:=d*v) (by omega) d v Z)
      (entry hn hd N F)) (d*v) d v (by omega) (tolerance A L) := by
  have hs := Nat.le_mul_of_pos_right d hv
  have ht := Nat.le_mul_of_pos_left v (show 0<d by omega)
  exact linked (F:=F) hn hd hv h hf _ (Top.create_run (by omega) rfl hs ht)
    b (Exchange.transfer (by omega) rfl hd hs ht)

theorem cell_run (hn : 2≤d*v) (hd : 2≤d) (hv : 1≤v) (h : (A+1)*L≤N)
    (hf : accepts F (d*v) v (tolerance A L/8)) :
    Enc (cell hn hd v N F) (d*v) d v (by omega) (tolerance A L) := by
  have hs := Nat.le_mul_of_pos_right d hv
  have ht := Nat.le_mul_of_pos_left v (show 0<d by omega)
  apply rectangular (F:=F) hn hd hv h hf (CutWords.middle hn d v (Lane.denominator (N+1)))
  obtain ⟨i,j,t⟩ := CutWords.middle_run hn (Nat.mul_comm d v) hd hs ht (Lane.denom_pos (N+1))
  refine ⟨i,j,?_⟩
  intro I inst r a
  exact ⟨(t I r a).1,(t I r a).2.trans (mul_le_mul_of_nonneg_right (Lane.middle_error h)
    (norm_nonneg _))⟩

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Inputs
section

/-! One precision for all placements. The circuit used for a direct Fourier child is correct on its prescribed width promise. -/
set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Reduction
open Model QueryPhysical
open TransformReduction (Machine)
open InteractionLayerNext (Printed)
open MainPhysical (access joinBank)
open MainPhysical.Digital (row_printer row_program)
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open PermutationNetwork (job)
open RecursionNodePrint (usable usable_iff)
variable {V T : Machine} {K s t e N L m d n M D : ℕ} {a : ℝ}

open Direct.Explicit
open RowRecursionPrice (tolerance)
variable {α : ℝ} {b u : ℕ} {z : Circuit n}

theorem enlarge {δ ε : ℝ} (h : δ≤ε) (hz : calls u δ n b z) : calls u ε n b z := by
  obtain ⟨hb,w,U,W,⟨hw,go⟩,hr⟩ := hz
  exact ⟨hb,w,U,W,⟨hw,fun x => (go x).trans h⟩,hr⟩

def clock (a α : ℝ) := ⌈(((⌈α+4⌉₊ : ℕ):ℝ)+1)/a⌉₊

theorem accuracy (ha : 0<a) (h : clock a α ≤ L) :
    Real.exp (-a*((L^2:ℕ):ℝ)) ≤ tolerance ⌈α+4⌉₊ L := by
  have hi : (((⌈α+4⌉₊ : ℕ):ℝ)+1) / a ≤ (L:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr h)
  have hj := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hi) (Nat.cast_nonneg (α:=ℝ) L)
  unfold tolerance
  apply Real.exp_le_exp.mpr
  rw [Nat.cast_pow]
  linarith

theorem at_scale (hb : genuine s K a) (ha : 0<a) (h : clock a α ≤ L) (hn : K≤L^2) :
    ∃ u, Deploy.fractionAt u + 3 ≤ s*L^2 ∧
      ∀ n b z, joinBank tensor (L^2) n b z → calls u (tolerance ⌈α+4⌉₊ L) n b z := by
  obtain ⟨u,hw,hf⟩ := hb (L^2) hn
  exact ⟨u,hw,fun n b z hz => enlarge (accuracy ha h) (hf n b z hz)⟩

def direct (L n w : ℕ) (α : ℝ) : Prop :=
  let F := Binary.callAt (L^2) n
  ∃ h : RectRegisters.W n ≤ F.1, Restricted.Action (F:=F) w h (tolerance ⌈α+4⌉₊ L/8)

theorem children (h : Tree.threshold K α ≤ L) (n w : ℕ) : direct L n w α := by
  obtain ⟨_,g,_⟩ := Permutation.stages (max_le_iff.mp h).2
  exact Binary.action (Permutation.clock (by norm_num : (0:ℝ)≤2) g) n w

end FourierSchur.RecursiveCompiler.Reduction

end
end

-- Recursive Compiler Market Triple
section

/-! A full charge for the three occurrences of a substituted circuit, without paying its total length as ordinary gates. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
open Model SmallUniform A2TM
open EffectiveLibraryBits hiding pack
open InteractionLayerNext (Printed PortAction chain chain_action chain_printed)
open InteractionLayerNext.Rows (directed pack)
open RowRecursionPrice (Input width delta tolerance)
open TransformReduction (Machine)
open QueryPhysical (Library)
open RowExtension (Paid)
open RecursiveTransform.Front (ordinary ordinary_print ordinary_actual ordinary_fee)
open Direct (Enc)
open Direct.Explicit
open Direct.Explicit.Lane
open RectRegisters (Item)
open NandCompiler (ket)
variable {L M N m n w v r d s u K J : ℕ} {A H : ℝ} {lib : Library}
variable {E F : Box} {T V : Machine} {f g l y : ℕ → ℕ}

open Ledger (serial spectator)
open Strict.UniformStop (bundle_paid)

theorem entry_paid (hn : 2≤n) (hd : 2≤d) (h : (n:ℝ) ≤ Real.exp N) (hs : d≤n)
    (p : Paid lib F.2 J K H) :
    Paid lib (entry hn hd N F).2 (163000000*(4*6^4*n*(N+1)^5)+J) K H := by
  let a := ordinary hn hd (Lane.denominator N)
  have b := spectator (x:=F) p (Lane.keySize n d)
  have t := spectator (x:=leave (Lane.keySize n d) F) b (SchurVariable.u n)
  have q := serial (x:=a) (y:=Lane.useKey n d F) (Paid.gates lib _ H) t
  rw [Nat.zero_add] at q
  have e := (ordinary_fee hn hd (Lane.denominator N)).trans (Nat.mul_le_mul_left _ (Lane.scale h hs))
  exact q.relax (Nat.add_le_add_right ((Nat.le_add_left _ _).trans e) _)

theorem cell_paid (hn : 2≤n) (hd : 2≤d) (hs : d≤n) (hv : v≤n)
    (h : (n:ℝ)≤Real.exp N) (p : Paid lib F.2 J K H) :
    Paid lib (cell hn hd v N F).2 (Lane.coefficient*n*(N+2)^5+3*J) (3*K) H := by
  apply (bundle_paid n d (Lane.pieces hn d v N) (entry hn hd N F)
    (entry_paid (F:=F) hn hd h hs p)).relax
  have a := Lane.part_cost hn h hs hv
  have e : 4*6^4*n*(N+1)^5 ≤ 4*6^4*n*(N+1+1)^5 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
  unfold Lane.coefficient
  rw [Nat.add_mul,Nat.add_mul]
  have t : 3*163000000*(4*6^4)*n*(N+2)^5 = 3*163000000*(4*6^4*n*(N+1+1)^5) := by ring
  rw [t]
  omega

theorem cell_length (hn : 2≤n) (hd : 2≤d) (hs : d≤n) (hv : v≤n)
    (h : (n:ℝ)≤Real.exp N) (F : Box) :
    (cell hn hd v N F).2.length ≤ Lane.coefficient*n*(N+2)^5+3*F.2.length := by
  have g : (entry hn hd N F).2.length ≤ 163000000*(4*6^4*n*(N+1)^5)+F.2.length := by
    have e := (ordinary_fee hn hd (Lane.denominator N)).trans (Nat.mul_le_mul_left _ (Lane.scale h hs))
    unfold entry Lane.applyFourier Lane.useKey
    rw [InteractionLayerNext.chain_length,leave_length,leave_length]
    exact Nat.add_le_add_right ((Nat.le_add_left _ _).trans e) _
  unfold cell
  rw [Lane.exact_bill]
  have a := Lane.part_cost hn h hs hv
  have e : 4*6^4*n*(N+1)^5 ≤ 4*6^4*n*(N+1+1)^5 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
  unfold Lane.coefficient
  rw [Nat.add_mul,Nat.add_mul]
  have t : 3*163000000*(4*6^4)*n*(N+2)^5 = 3*163000000*(4*6^4*n*(N+1+1)^5) := by ring
  rw [t]
  omega

theorem cell_print (hf : Fast f) (hg : Fast g) (hu : Fast y) (hl : Small l)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) {U : Machine} (hU : Printed U) :
    Printed (fun q => cell (hn q) (hd q) (y q) (l q) (U q)) := by
  have ht : ∀ q, 1≤f q := fun q => (by have := hn q;omega)
  exact Lane.bundle_print (p:=fun q => Lane.pieces (hn q) (g q) (y q) (l q)) hf hg
    (Top.create_print hf hg hu ht)
    (CutWords.middle_print hf hg hu (Lane.denom_fast (hl.add (Small.const 1))) hn)
    (Exchange.printed hf hg ht)
    (Lane.apply_print hf hg (ordinary_print hf hg (Lane.denom_fast hl) hn hd) hU)

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Concrete
section

/-! The unconditional tensor realization of the row sweep. The actual gate volume of direct Fourier children is still displayed separately. -/
set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Reduction
open Model QueryPhysical
open TransformReduction (Machine)
open InteractionLayerNext (Printed)
open MainPhysical (access joinBank)
open MainPhysical.Digital (row_printer row_program)
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open PermutationNetwork (job)
open RecursionNodePrint (usable usable_iff)
variable {V T : Machine} {K s t e N L m d n M D : ℕ} {a : ℝ}

open RecursionNode (fourierChildren)
open RowRecursionPrice (tolerance)
open Strict.UniformStop (bothWays)
variable {P g c : ℕ} {α : ℝ}

def invoice (T : Machine) (s c L m d : ℕ) (α : ℝ) : Prop :=
  let z := Roll.publicCircuit T (job L m m d ⌈α+4⌉₊ 0)
  let req := fourierChildren L m d
  let δ := tolerance ⌈α+4⌉₊ L
  z = Tree.circuit T L m d ⌈α+4⌉₊ ∧
    Tree.Inverse z m d (Real.exp (-α*L)) ∧
    (∀ x ∈ req, 2≤x.1 ∧ x.1<m ∧ 1≤x.2 ∧ x.2=min d x.1 ∧ direct L x.1 x.2 α) ∧
    2*(req.map Prod.fst).sum≤m ∧
    ∃ u, Deploy.fractionAt u + 3 ≤ s*L^2 ∧
      bothWays (calls u δ) z (m*L^c+Tree.volume L m d) (m*L^c) (radius L m d c)

theorem charge (h : Tree.threshold K α ≤ L) (hd : 1≤d) (hw : d≤m)
    (hm : (m:ℝ)≤Real.exp L) (ha : 0<a) (hb : genuine s K a)
    (hL : clock a α ≤ L) (hp : P≤L) (hr : Tree.outcome T tensor e P g L m d α) :
    invoice T s (envelope e g) L m d α := by
  have hl := (max_le_iff.mp h).1
  have hy : usable L m d := (usable_iff ..).mpr ⟨hl,hd,hw,Tree.bounded hm⟩
  have hn : K≤L^2 := (Permutation.stages (max_le_iff.mp h).2).1
  obtain ⟨u,hu,hf⟩ := at_scale hb ha hL hn
  obtain ⟨hz,⟨hg,hg'⟩,hs,_,ht⟩ := hr
  unfold invoice
  dsimp only
  rw [Roll.public_at T _ hy]
  refine ⟨rfl,hz,?_,ht,u,hu,retag hf (by omega) hp hg,retag hf (by omega) hp hg'⟩
  intro x hx
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hs x hx
  exact ⟨h₁,h₂,h₃,h₄,children h _ _⟩

theorem concrete :
    ∃ (T : Machine) (s c : ℕ), 0<c ∧ Roll.Generated (Roll.publicCircuit T) ∧
      ∀ α : ℝ, 0<α → ∃ H : ℕ, ∀ {L m d : ℕ}, H≤L → 1≤d → d≤m →
        (m:ℝ)≤Real.exp L → invoice T s c L m d α := by
  obtain ⟨V,T,s,K,t,e,a,ha,_,hi,hr,hb⟩ := bank
  obtain ⟨C,c,_,hc,hf⟩ := Splice.small_fee
  let P := 5185*Tree.multiplier C
  let g := Tree.degree e c+2
  refine ⟨T,s,envelope e g,by unfold envelope;omega,Roll.public_generated hr.1,?_⟩
  intro α hα
  refine ⟨max (Tree.threshold K α) (max (clock a α) P),?_⟩
  intro L m d hL hd hw hm
  obtain ⟨h,h₀⟩ := max_le_iff.mp hL
  obtain ⟨hu,hp⟩ := max_le_iff.mp h₀
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  have env : Branch.Setup V T tensor t K e L m d (α+4) :=
    ⟨hr.1,hr.2.1,hi,h₁,hd,hw,Tree.bounded hm,hm,by linarith,h₂⟩
  exact charge h hd hw hm ha hb hu hp (Tree.invoke env hf hc)

end FourierSchur.RecursiveCompiler.Reduction

end
end

-- Recursive Compiler Market Route
section

/-! Decode the real capacity and the width of a rectangular child from the node key. One instantiated device handles both row cuts and permutation blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
open Model SmallUniform A2TM
open EffectiveLibraryBits hiding pack
open InteractionLayerNext (Printed PortAction chain chain_action chain_printed)
open InteractionLayerNext.Rows (directed pack)
open RowRecursionPrice (Input width delta tolerance)
open TransformReduction (Machine)
open QueryPhysical (Library)
open RowExtension (Paid)
open RecursiveTransform.Front (ordinary ordinary_print ordinary_actual ordinary_fee)
open Direct (Enc)
open Direct.Explicit
open Direct.Explicit.Lane
open RectRegisters (Item)
open NandCompiler (ket)
variable {L M N m n w v r d s u K J : ℕ} {A H : ℝ} {lib : Library}
variable {E F : Box} {T V : Machine} {f g l y : ℕ → ℕ}

open Direct (requested)
open RowExtension.Integrated (fields fields_fast)
variable {X : Family}

def printed (X : Family) := ∀ {f g : ℕ → ℕ}, Fast f → Fast g → Printed (fun i => X (f i) (g i))

def rectangle (X : Family) (N d v : ℕ) :=
  cell (le_max_left 2 (d*v)) (le_max_left 2 d) v N (X (d*v) v)

theorem full (X : Family) (hd : 2≤d) (hv : 1≤v) (N : ℕ) :
    rectangle X N d v = cell (hd.trans (Nat.le_mul_of_pos_right d hv)) hd v N (X (d*v) v) := by
  unfold rectangle
  have hn := hd.trans (Nat.le_mul_of_pos_right d hv)
  simp only [max_eq_right hd,max_eq_right hn]

theorem full_print (hp : printed X) (hN : Small l) (hd : Fast f) (hv : Fast g) :
    Printed (fun i => rectangle X (l i) (f i) (g i)) :=
  cell_print (max_fast (fast_const 2) (nprod hd hv)) (max_fast (fast_const 2) hd)
    hv hN (fun _ => le_max_left _ _) (fun _ => le_max_left _ _) (hp (nprod hd hv) hv)

theorem full_action (hd : 2≤d) (hv : 1≤v) (ha : (A+1)*L≤N)
    (hf : accepts (X (d*v) v) (d*v) v (tolerance A L/8)) :
    Enc (rectangle X N d v) (d*v) d v (by omega) (tolerance A L) := by
  rw [full X hd hv]
  exact cell_run _ hd hv ha hf

theorem full_bill (hd : 2≤d) (hv : 1≤v) (hx : d*v ≤ M) (hm : (M:ℝ)≤Real.exp N)
    (p : Paid lib (X (d*v) v).2 J K H) :
    Paid lib (rectangle X N d v).2 (Lane.coefficient*M*(N+2)^5+3*J) (3*K) H := by
  rw [full X hd hv]
  have a := Nat.le_mul_of_pos_right d hv
  have b := Nat.le_mul_of_pos_left v (by omega : 0<d)
  exact (cell_paid (F:=X (d*v) v) (hd.trans a) hd a b ((Nat.cast_le.mpr hx).trans hm) p).relax
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx)) _)

def request (X : Family) (z : ℕ) :=
  rectangle X z.unpair.1.unpair.1 (fields z).2.2 (requested z)

theorem at_pack (X : Family) (N L M r s w : ℕ) :
    request X (pack N L M r s w) = rectangle X N (2*delta L r) (width M r w) := by
  simp only [request,pack,fields,requested,Nat.unpair_pair]

theorem req_print (hp : printed X) (hz : Fast f)
    (hn : Small (fun i => (f i).unpair.1.unpair.1)) :
    Printed (fun i => request X (f i)) :=
  full_print hp hn (fields_fast.snd.snd.comp hz) (Binary.requested_fast.comp hz)

theorem request_run (x : Input L M r s w) (ha : (A+1)*L ≤ N)
    (hf : complete X (tolerance A L/8)) :
    let d := 2*delta L r
    let v := width M r w
    let hd : 2≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d;omega)
    Enc (request X (pack N L M r s w)) (d*v) d v (by omega) (tolerance A L) := by
  intro d v hd
  rw [at_pack]
  exact full_action hd (RowRecursionPrice.width_ok x).1 ha (hf _ _)

theorem request_bill (x : Input L M r s w) (hm : (M:ℝ)≤Real.exp N)
    (p : Paid lib (X (2*delta L r*width M r w) (width M r w)).2 J K H) :
    Paid lib (request X (pack N L M r s w)).2 (Lane.coefficient*M*(N+2)^5+3*J) (3*K) H := by
  rw [at_pack]
  exact full_bill (by have := (RowRecursionPrice.cut_ok x).2.1;omega)
    (RowRecursionPrice.width_ok x).1 (RowRecursionPrice.boundary_ok x).2.2 hm p

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Fork
section

/-! Replace the actual boundary circuit inside the recursive encoder. Carry the work register of the recursive Fourier child through both branches. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)

open RowRecursionPrint.Stage (allowance)
open RowExtension (Paid)
open Ledger (serial spectator)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}
open InteractionLayerNext (Installed)
open RowExtension.Integrated (fields_fast)
open RowRecursionChild (cap)
open Direct (guard_pos)
open Branch (branch branch_print Valid encode up_pos prepare prepare_charge ordinaryCost)
open Splice (gap peak)
open MainPhysical (joinBank)
variable {table : ℕ → ℕ → ℕ → Library}

def lower (X : Family) (T : Machine) (z : ℕ) (F : Cell) := Insertion.program T (fun _ => F) (request X) z

theorem lower_run (ht : Printed T) (ho : MainPhysical.Ordered V T t K e) (hk : K≤N)
    (x : Input L M u s w) (hX : complete X (tolerance α L/8)) (ha : 0<α) (hA : (α+1)*L≤N)
    (hm : (M:ℝ)≤Real.exp N) (hs : ((s+w:ℕ):ℝ)≤Real.exp N)
    (hg : G≤N^t) (hi : Installed V lib N M (s+w) G R θ)
    (hb : (M:ℝ)≤Real.exp (B*L)) (hL : 840+5*B+(α+1)≤(L:ℝ))
    (hη : 0≤η) :
    let r := retained L u
    let d := 2*delta L u
    let v := width M u w
    let hd : 2≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d;omega)
    Enc F (RowRecursionChild.cap M (d+(s-u)) v) (d+(s-u)) v (by omega) η →
    Valid r d (s-u) w M hd (lower X T (pack N L M u s w) F)
      (6*tolerance α L+tolerance α L+η) := by
  intro r d v hd hF ψ
  let z := pack N L M u s w
  have hD := request_run x hA hX
  have g := Insertion.full_action (E:=F) (F:=request X z)
    ht ho hk x ha hA hm hs hg hi hb hL hη (Real.exp_pos _).le ψ hF hD
  unfold lower Insertion.program
  rw [Insertion.work_eq x]
  exact g.1

theorem lower_print (hX : printed X) (hz : Fast a) (hn : Small (fun q => (a q).unpair.1.unpair.1))
    (ht : Printed T) (hu : Printed U) : Printed (fun q => lower X T (a q) (U q)) := by
  have p := TMPair.unpair.comp TMPair.unpair.snd
  have i := (TMPair.unpair.comp p.fst).snd
  have sw := TMPair.unpair.comp p.snd
  have h := EffectiveLibraryBinary.nat_sub.comp (sw.fst.pair i)
  have hu' := Insertion.choose_print (fields_fast.fst.comp hz) (fields_fast.snd.fst.comp hz)
    (fields_fast.snd.snd.comp hz) (h.comp hz) (Direct.Explicit.Binary.requested_fast.comp hz)
    hu (req_print hX hz hn)
  exact chain_printed ((binaryPass_printed ht).reindex hz)
    (chain_printed hu' ((Tail.printed ht).reindex hz))

def fork (X : Family) (T : Machine) (M u w z : ℕ) (E F : Cell) :=
  branch (guard_pos M) (guard_pos (RowRecursionChild.cap M u w)) u E (lower X T z F)

theorem fork_print (hX : printed X) (m : Fast f) (u : Fast g) (w : Fast b)
    (hz : Fast a) (hn : Small (fun q => (a q).unpair.1.unpair.1))
    (ht : Printed T) (hu : Printed U) (hv : Printed V) :
    Printed (fun q => fork X T (f q) (g q) (b q) (a q) (U q) (V q)) := by
  have k := fast_const (α:=ℕ) (1:ℕ)
  exact branch_print (max_fast k m) (max_fast k (min_fast.comp (m.pair (nprod u w)))) u
    (fun _ => guard_pos _) (fun _ => guard_pos _) hu (lower_print hX hz hn ht hv)

theorem fork_eq (X : Family) (hm : 1≤M) (hn : 1≤RowRecursionChild.cap M u w)
    (T : Machine) (z : ℕ) (E F : Cell) :
    fork X T M u w z E F = branch hm hn u E (lower X T z F) := by
  have g (i j : ℕ) (a : 1 ≤ i) (b : 1 ≤ j) (e : i=M) (f : j=RowRecursionChild.cap M u w) :
      branch a b u E (lower X T z F) = branch hm hn u E (lower X T z F) := by
    subst i j
    rfl
  exact g _ _ (Direct.guard_pos _) (Direct.guard_pos _) (max_eq_right hm) (max_eq_right hn)

theorem fork_run (hm : 1≤M) (hn : 1≤RowRecursionChild.cap M u w)
    (hd : 2≤d) (hs : s≤2*M) (hg : 0≤δ)
    (eu : r+d=u) (es : r+(d+h)=s)
    (he : Enc E (RowRecursionChild.cap M u w) u w (by omega) δ)
    {z : ℕ} (hf : Valid r d h w M hd (lower X T z F) ε) :
    Enc (fork X T M u w z E F) M s w (by omega) (δ+ε) := by
  subst u s
  rw [fork_eq X hm hn]
  exact encode hm hn hd hs hg he hf

theorem node (ht : Printed T) (ho : MainPhysical.Ordered V T t K e) (hk : K≤N)
    (x : Input L M u s w) (hX : complete X (tolerance α L/8)) (ha : 0<α) (hA : (α+1)*L≤N)
    (hm : (M:ℝ)≤Real.exp N) (hs : ((s+w:ℕ):ℝ)≤Real.exp N)
    (hg : G≤N^t) (hi : InteractionLayerNext.Installed V lib N M (s+w) G R θ)
    (hb : (M:ℝ)≤Real.exp (B*L)) (hL : 840+5*B+(α+1)≤(L:ℝ))
    (hδ : 0≤δ) (hη : 0≤η) :
    let v := width M u w
    let p := RowRecursionPrice.rows L u s
    let hu : 1≤u := (by obtain ⟨a,b,_⟩ := RowRecursionPrice.scale x;omega)
    let hp : 1≤p := (by have g := (RowRecursionPrice.dimensions x).2.1; have := x.extend; unfold p;omega)
    Enc E (RowRecursionChild.cap M u w) u w hu δ →
    Enc F (RowRecursionChild.cap M p v) p v hp η →
    Enc (fork X T M u w (pack N L M u s w) E F) M s w (by have := x.extend;omega)
      (δ+(6*tolerance α L+tolerance α L+η)) := by
  intro v p hu hp he hf
  obtain ⟨a,b,c,_⟩ := RowRecursionPrice.dimensions x
  have hd : 2≤2*delta L u := by have := (RowRecursionPrice.cut_ok x).2.1;omega
  have hM := (RowRecursionPrice.scale x).2.2.2
  have z := x.upper.trans (Nat.mul_le_mul_left 2 x.site)
  refine fork_run hM (up_pos x) hd z hδ a c he ?_
  apply lower_run ht ho hk x hX ha hA hm hs hg hi hb hL hη
  have transport (i j : ℕ) (e : i=j) (a : 1 ≤ i) (b : 1 ≤ j)
      (g : Enc F (RowRecursionChild.cap M j v) j v b η) :
      Enc F (RowRecursionChild.cap M i v) i v a η := by
    subst j
    exact g
  exact transport _ _ b _ hp hf

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Rotor
section

/-! In the two terminal permutation blocks the requested Fourier width is the original one. The narrower promise produced by the cut suffices for the same circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed)
open RowHalvingScale (Input rect fourier)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance width boundary)
open Direct.Explicit (Box)
variable {L M r v t K e A i N n d j w : ℕ} {V T : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library} {X : Family}

theorem restrict {F : Box} {ε : ℝ} (hv : w≤v) (h : accepts F n v ε) :
    accepts F n w ε := by
  obtain ⟨hw,ha⟩ := h
  refine ⟨hw,?_⟩
  rintro x y ⟨a,cut,hin,hout⟩ hn
  exact ha x y ⟨a,fun p hp => cut p (fun hh => hp (hh.trans hv)),hin,hout⟩ hn

def endcap (X : Family) (N d w v : ℕ) := rectangle (fun n _ => X n v) N d w

def block (X : Family) (b z : ℕ) :=
  let L := Nat.clog 2 z.unpair.1.unpair.1
  let M := z.unpair.2.unpair.1
  let r := z.unpair.2.unpair.2.unpair.1
  let v := z.unpair.2.unpair.2.unpair.2.unpair.1
  endcap X (L^2) (b*delta L r) (width M r v) v

theorem block_at (X : Family) (b L M r v A i : ℕ) :
    block X b (job L M r v A i) = endcap X (L^2) (b*delta L r) (width M r v) v := by
  simp only [block,job,Nat.unpair_pair,Nat.clog_pow 2 _ (by decide)]

theorem block_print (hf : printed X) (b : ℕ) : Printed (block X b) := by
  have q := TMPair.unpair.comp TMPair.unpair.fst
  have w := TMPair.unpair.comp TMPair.unpair.snd
  have u := TMPair.unpair.comp w.snd
  have y := TMPair.unpair.comp u.snd
  have l := RowHalvingPrint.small_clog.comp q.fst
  have hd := nprod (fast_const b) (RowHalvingPrint.delta_fast l.binary u.fst)
  have hv := RowHalvingPrint.width_fast w.fst u.fst y.fst
  exact cell_print (max_fast (fast_const 2) (nprod hd hv)) (max_fast (fast_const 2) hd)
    hv (l.pow 2) (fun _ => le_max_left _ _) (fun _ => le_max_left _ _) (hf (nprod hd hv) y.fst)

theorem both (x : Input L M r v) (h : ((A:ℝ)+1)*L ≤ N)
    (hf : complete X (tolerance A L/8)) :
    let w := width M r v
    PermutationCalls.Children (endcap X N (3*delta L r) w v) (endcap X N (2*delta L r) w v)
      x (tolerance A L) (tolerance A L) := by
  intro w
  have hs := (RowHalvingScale.data x).2.2.2.2.2.1
  obtain ⟨hw,hv⟩ := (RowHalvingScale.cut x).2.2.2
  obtain ⟨a,b⟩ := Permutation.full_cap x
  have u := full_action (X:=fun n _ => X n v) (d:=3*delta L r) (by omega) hw h
    (restrict hv (hf _ _))
  have g := full_action (X:=fun n _ => X n v) (d:=2*delta L r) (by omega) hw h
    (restrict hv (hf _ _))
  unfold PermutationCalls.Children
  dsimp only
  simp only [a,b]
  exact ⟨u,g⟩

theorem children (x : Input L M r v) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (i : ℕ) (hf : complete X (tolerance A L/8)) :
    let z := job L M r v A i
    PermutationCalls.Children (block X 3 z) (block X 2 z) x (tolerance A L) (tolerance A L) := by
  dsimp only
  rw [block_at,block_at]
  exact both x (Permutation.clock hB hb) hf

def device (X : Family) (T : Machine) :=
  PermutationCalls.machine PermutationPreparation.machine T (block X 3) (block X 2)

theorem device_print (hf : printed X) (ht : Printed T) : Printed (device X T) :=
  PermutationCalls.printed PermutationPreparation.machine_printed ht (block_print hf 3) (block_print hf 2)

theorem device_maps (ht : Printed T) (ho : Ordered V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (h : access V table t K)
    (hp : 0 < (A:ℝ)) (hL : 840+5*B+((A:ℝ)+1) ≤ (L:ℝ)) (i : ℕ)
    (hf : complete X (tolerance A L/8)) :
    let u := device X T (job L M r v A i)
    ∀ y : InitLaunch.Domain M r v,
      let a := InitWires.src y.val
      let b := permuted (RowHalvingScale.data x).2.2.1 y
      let err := Real.exp (-(A:ℝ)*L)
      Maps u a b err ∧ Maps (Insertion.undo u) b a err := by
  intro u y
  have he : 0 ≤ tolerance A L := (Real.exp_pos _).le
  have q := PermutationCalls.action ht ho hn x ha hB hb (Permutation.equipped h hn x ha hB hb)
    hp hL he he le_rfl (by rw [two_mul]) i PermutationPreparation.machine (block X 3) (block X 2)
    (PermutationPreparation.prepared x A i) (children x hB hb i hf) y
  exact ⟨q,q.reverse⟩

end FourierSchur.RecursiveCompiler.Substitution

end
end
