import FourierSchur.RowOperations.RowHalvingPaidAssembly
import FourierSchur.ExteriorPowers.Duality
import FourierSchur.Gaussian.RowCircuit
import FourierSchur.Interactions.NextBandFinish
import FourierSchur.Interactions.ShareNarrow
import FourierSchur.Uniformity.AssemblyTM
import FourierSchur.PulseGeneration.Flag

-- Exterior Power Wire Round
section

/-! Endpoints of a negative group pulse at the actual padded swap port.
The two clean circuit estimates hold for all normalized joint inputs
and all times with the very same circuit and its reverse. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace FourierSchur.ExteriorPowerWire
open Tableaux HaarPair QueryPrecision ElementaryFixed
open OriginalAlphabet (interaction fullHamiltonian padJoint)
variable {l r b m p : ℕ} {δ : ℝ}

def preCost (l r b : ℕ) (δ : ℝ) :=
  HodgeCircuit.cost (capacity r) (r+r) r δ + Route.charge l r b

def signed (l r : ℕ) := change l (copies r) (copies r) (low r) (high r)

def atPort (hr : 0 < r) (hb : r+r ≤ b) (v : Joint l (r*r) (r+r)) :=
  Route.raw (padJoint l (r*r) (letters hr hb) (signed l r v))

theorem enter (l : ℕ) (hr : 0 < r) (hb : r+r ≤ b) (hδ : 0 < δ) (ht : δ ≤ 1/10) :
    Close (fun v : Group l r => Route.physical v.val)
      (fun v => atPort hr hb v.val) (preCost l r (rounded b r) δ) δ := by
  let e := fun x : Word l (r+r) => BitCircuit.code x
  have hc := complement_on_data hr hδ ht e BitCircuit.Encoding.inj
  have hh := (Route.route l hr (envelope hr hb)).reindex (fun v : Group l r => signed l r v.val)
  exact (hc.trans hh.close).mono le_rfl (le_of_eq (add_zero _))

theorem exit_port (l : ℕ) (hr : 0 < r) (hb : r+r ≤ b) (hδ : 0 < δ) (ht : δ ≤ 1/10) :
    Close (fun v : Group l r => atPort hr hb v.val)
      (fun v => Route.physical v.val) (preCost l r (rounded b r) δ) δ :=
  (enter l hr hb hδ ht).symm

abbrev Input (l r b : ℕ) := {v : Space l (r*r) (r+r) b //
  v.val ∈ sector l (r+r) (copies r) ∧ ‖v‖ = 1}

def source (x : Input l r b) : Group l r := ⟨x.val.val,x.property.1,x.property.2⟩

def target (t : ℝ) (x : Input l r b) : Input l r b :=
  ⟨evolution (interaction l (r*r) (r+r) b true) r (-t) x.val,by
    constructor
    · rw [← OriginalAlphabet.full_evolution,← full_eq]
      exact sector_exp x.property.1 _ _ _
    · rw [unit_flow,x.property.2]⟩

theorem target_eq (t : ℝ) (x : Input l r b) :
    (target t x).val.val =
      evolution (-(fullHamiltonian l (r*r) (r+r) true)) r t x.val.val := by
  change (evolution (interaction l (r*r) (r+r) b true) r (-t) x.val).val = _
  rw [← OriginalAlphabet.full_evolution]
  simp only [evolution,ModeDecomposition.rotation,neg_neg,neg_div,Complex.ofReal_neg,neg_mul,
    neg_smul,smul_neg,neg_neg]

theorem port_transition (hr : 0 < r) (hb : r+r ≤ b) (w : W p) (hw : |val w| ≤ 1)
    (y : Model.Bits (m+1)) (hy : Clock.active y = l) (x : Input l r b) :
    let B := rounded b r
    let U := evolution (interaction l (r*r) B B false) B (val w)
    let q := NandCompiler.join (BitCircuit.code w) y
    b ≤ B ∧ B ≤ 2*b ∧ l ≤ B^2 ∧ r*r ≤ B^2 ∧
    ∃ z : Space l (r*r) B B, ‖z‖ = 1 ∧
      atPort hr hb (source x).val = Route.raw z.val ∧
      atPort hr hb (source (target (val w) x)).val =
        Route.raw ((Model.run (Clock.gates p m) (NandCompiler.ket q) q) •
          ((fun u => U u)^[calls b r] z).val) := by
  intro B U q
  obtain ⟨ha,hb',hc,hd,z,hz,hn,he⟩ := same_clock hr hb w hw y hy x.val x.property.1 x.property.2
  refine ⟨ha,hb',hc,hd,z,hn,congrArg Route.raw hz.symm,?_⟩
  apply congrArg Route.raw
  change padJoint _ _ _ (signed l r (target (val w) x).val.val) = _
  rw [target_eq]
  exact he

end FourierSchur.ExteriorPowerWire

namespace FourierSchur.ExteriorPowerWire
open Tableaux HaarPair QueryPrecision ElementaryFixed Control GridFlagAux ShuffleLift
open OriginalAlphabet (interaction)
open Model (Bits run Circuit split)
open NandCompiler (ket join)
variable {l r b m p n k : ℕ}

def tag (q : Bits n) := slot (turn (flat n k)) q

theorem split_tag (q : Bits n) (u : Model.Space k) (i : Bits k) :
    split (flat n k) (tag q u) i = u i • ket q := by
  apply PiLp.ext
  intro j
  unfold tag
  rw [split_pack,← pack_turn,← split_pack,slot_block]
  by_cases h : j = q <;> simp [ket,h]

theorem run_tag (w : W p) (hw : |val w| ≤ 1) (y : Bits (m+1)) (u : Model.Space k) :
    let q := join (BitCircuit.code w) y
    let C := Clock.gates p m
    run (place (flat (Clock.size p m) k) C) (tag q u) =
      tag q (run C (ket q) q • u) := by
  intro q C
  have h : run C (ket q) = run C (ket q) q • ket q := by
    unfold C q
    rw [Clock.ket_action w hw y]
    simp [ket]
  apply (split (flat (Clock.size p m) k)).injective
  apply PiLp.ext
  intro i
  rw [place_run,split_tag,split_tag,map_smul]
  conv_lhs => rw [h]
  rw [PiLp.smul_apply,smul_eq_mul,smul_smul,mul_comm]

theorem raw_smul (u : Joint l k b) (z : ℂ) :
    Route.raw (z • u) = z • Route.raw u := by
  simp only [Route.raw,PiLp.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

theorem branches {I : Type} [Fintype I] (hr : 0 < r) (hb : r+r ≤ b)
    (w : I → W p) (hw : ∀ i, |val (w i)| ≤ 1)
    (y : I → Bits (m+1)) (hy : ∀ i, Clock.active (y i) = l)
    (a : I → ℂ) (x : I → Input l r b) :
    let B := rounded b r
    let k := BitCircuit.width (Route.Pair l (r*r) B)
    let U := fun i => evolution (interaction l (r*r) B B false) B (val (w i))
    let q := fun i => join (BitCircuit.code (w i)) (y i)
    let C := place (flat (Clock.size p m) k) (Clock.gates p m)
    C.length = (m+1)*(p+2) ∧
    ∃ z : I → Space l (r*r) B B, (∀ i, ‖z i‖ = 1) ∧
      (∀ i, atPort hr hb (source (x i)).val = Route.raw (z i).val) ∧
      run C (∑ i, a i • tag (q i) (Route.raw ((fun u => U i u)^[calls b r] (z i)).val)) =
        ∑ i, a i • tag (q i) (atPort hr hb (source (target (val (w i)) (x i))).val) := by
  intro B k U q C
  choose z hz h₁ h₂ using fun i =>
    (port_transition hr hb (w i) (hw i) (y i) (hy i) (x i)).2.2.2.2
  refine ⟨by unfold C; rw [place_length,Clock.length],z,hz,h₁,?_⟩
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,h₂ i,raw_smul]
  exact congrArg (a i • ·) (run_tag (w i) (hw i) (y i) _)

end FourierSchur.ExteriorPowerWire

namespace FourierSchur.ExteriorPowerWire
variable {l r b n : ℕ} {δ : ℝ} {I : Type} [Fintype I]

/-- Branch labels can remain in coherent superposition while the complement
is applied. The error is independent of the number of occupied branches. -/
theorem enter_controlled (l : ℕ) (hr : 0 < r) (hb : r+r ≤ b) (hδ : 0 < δ) (ht : δ ≤ 1/10)
    (q : I → Model.Bits n) (hq : Function.Injective q) (a : I → ℂ) (ha : ∑ i, ‖a i‖^2 = 1) :
    Close (fun f : I → Input l r b => ∑ i, a i • tag (q i) (Route.physical (source (f i)).val))
      (fun f => ∑ i, a i • tag (q i) (atPort hr hb (source (f i)).val))
      (preCost l r (rounded b r) δ) δ := by
  have h := slices (enter l hr hb hδ ht) hδ.le q hq (fun _ => a) (fun _ => ha)
    (fun (f : I → Input l r b) i => source (f i))
  simpa only [joinState,map_smul,tag] using h

theorem exit_controlled (l : ℕ) (hr : 0 < r) (hb : r+r ≤ b) (hδ : 0 < δ) (ht : δ ≤ 1/10)
    (q : I → Model.Bits n) (hq : Function.Injective q) (a : I → ℂ) (ha : ∑ i, ‖a i‖^2 = 1)
    (t : I → ℝ) :
    Close (fun f : I → Input l r b =>
        ∑ i, a i • tag (q i) (atPort hr hb (source (target (t i) (f i))).val))
      (fun f => ∑ i, a i • tag (q i) (Route.physical (source (target (t i) (f i))).val))
      (preCost l r (rounded b r) δ) δ := by
  have h := slices (exit_port l hr hb hδ ht) hδ.le q hq (fun _ => a) (fun _ => ha)
    (fun (f : I → Input l r b) i => source (target (t i) (f i)))
  simpa only [joinState,map_smul,tag] using h

end FourierSchur.ExteriorPowerWire

end
end

-- Small Uniform Chronology Mask TM
section

/-! # Binary addresses and workspace for the flagged probability computation -/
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

open COneRotation (frac angleFee bitsOut amplitude line plain)
open YoungRotation (probability wordCost)
open ElementaryFixed (val)
variable {L : ℕ} {L₀ : ℕ → ℕ} {x : BitVec w}

theorem axial_width_fast (hL : Fast L₀) : Fast (fun q => YoungRotation.work (L₀ q)) :=
  nplus (nplus (nprod (fast_const 4) hL) (nprod (fast_const 2) (frac_binary hL))) (fast_const 3)

theorem axialFee_fast (hL : Fast L₀) : Fast (fun q => axialFee (L₀ q)) := by
  have hw := axial_width_fast hL
  have hm := mulFee_fast hw
  exact nplus hm (nplus hm (rootFee_fast hw (nplus (frac_binary hL) (fast_const 1))))

theorem axialPort_fast (hl : Fast l) (he : Fast e) (hL : Fast L₀) :
    TableBits (fun q => axialPort (l q) (e q) (L₀ q)) := by
  intro j hj
  have hw := axial_width_fast hL
  have hm := mulFee_fast hw
  exact rootWord_fast (nplus (nplus hl hm) hm) he hw (nplus (frac_binary hL) (fast_const 1)) hj

theorem axialRows_fast (hl : Fast l) (he : Fast e) (hf : Fast f) (hL : Fast L₀) (hs : TableBits S) :
    TableRows (fun q => axialRows (l q) (e q) (f q) (L₀ q) (S q)) := by
  intro j hj
  have hw := axial_width_fast hL
  have hm := mulFee_fast hw
  have hr := nplus hl hm
  have hp := frac_binary hL
  apply concat_fast hm (mulRows_fast hl he hw (zeroHigh_fast he hf hs) (zeroHigh_fast he hf hs)) _ hj
  intro i hi
  exact concat_fast hm (mulRows_fast hr he hw (mulWord_fast hl hw) (mulWord_fast hl hw))
    (rootRows_fast (nplus hr hm) he hw (nplus hp (fast_const 1))
      (powerWord_fast he (nprod (fast_const 2) hp)) (mulWord_fast hr hw)) hi

theorem maskedFee_fast (hL : Fast L₀) : Fast (fun q => maskedFee (L₀ q)) :=
  nplus (axialFee_fast hL) (nprod (fast_const 4) (nplus (frac_binary hL) (fast_const 1)))
theorem maskedPort_fast (hl : Fast l) (hL : Fast L₀) :
    TableBits (fun q => maskedPort (l q) (L₀ q)) :=
  fun {_} hj => moved_fast (nplus hl (axialFee_fast hL)) hj

theorem maskedRows_fast (hl : Fast l) (he : Fast e) (hf : Fast f) (hg : Fast g)
    (hL : Fast L₀) (hs : TableBits S) :
    TableRows (fun q => maskedRows (l q) (e q) (f q) (g q) (L₀ q) (S q)) := by
  intro j hj
  have ht := axialFee_fast hL
  exact concat_fast ht (axialRows_fast hl he hf hL hs)
    (move_fast (nplus hl ht) hg (axialPort_fast hl he hL) (powerWord_fast he (frac_binary hL))) hj

theorem axial_cost_fast : Fast YoungRotation.cost := by
  have he : YoungRotation.cost = fun L => if L=0 then YoungRotation.cost 0
      else YoungRotation.B.eval (L-1) := by
    funext L
    cases L with
    | zero => rw [if_pos rfl]
    | succ L => rw [if_neg (Nat.succ_ne_zero L),Nat.succ_sub_one,YoungRotation.budget]
  rw [he]
  exact fast_if_eq (z:=0) fast_id (fast_const _) ((polynomial_fast YoungRotation.B).comp
    (nat_sub.comp (fast_id.pair (fast_const 1))))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Masked Turn
section

/-! # A single pair reflection including the identity branch -/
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

open COneRotation (frac angleFee bitsOut amplitude line plain)
open YoungRotation (probability wordCost)
open ElementaryFixed (val)
variable {L : ℕ} {L₀ : ℕ → ℕ} {x : BitVec w}

open NandCompiler (ket join left right zeros join_left join_right)
open GridFlagAux (bitvec code_bitvec)
variable {q : Fin n}

def maskWire (q : Fin n) (u : ℕ) := left (n+1) u (left n 1 q)
theorem mask_ne (q : Fin n) (u : ℕ) : maskWire q u ≠ spinTarget n u := by
  intro he
  exact q.isLt.ne (congrArg Fin.val he)
theorem mask_at (q : Fin n) (u : ℕ) (x : BitVec n) (b : Bool) :
    plain u x b (maskWire q u) = code x q := by rw [plain,maskWire,join_left,join_left]

theorem mask_safe (h : a+w ≤ n) (q : Fin n) (L : ℕ) :
    Live (n+2) (maskedFee L) (maskedRows (n+2) n w q.val L (fun j => a+j)) :=
  masked_safe le_rfl (fun j hj => by omega) (by omega) L

def maskedTurn (h : a+w ≤ n) (q : Fin n) (L : ℕ) :=
  [pairedSign _ _ (mask_ne q (YoungRotation.cost L))] ++
    polar (masked_space L) (mask_safe h q L) (masked_before (n+2) L)

theorem maskedTurn_length (h : a+w ≤ n) (q : Fin n) (L : ℕ) :
    L ≤ (maskedTurn h q L).length ∧ (maskedTurn h q L).length ≤ YoungRotation.cost L := by
  obtain ⟨hl,hu⟩ := polar_length (masked_space L) (mask_safe h q L) (masked_before (n+2) L)
  rw [maskedTurn,List.length_append,List.length_singleton]
  exact ⟨(Nat.le_succ _).trans (hl.trans (Nat.le_add_left _ _)),
    (Nat.add_le_add_left hu _).trans (masked_length L)⟩

def axialCos (L : ℕ) (x : BitVec w) := Real.cos (2*val (angleEval (probability L x)))
def axialSin (L : ℕ) (x : BitVec w) := Real.sin (2*val (angleEval (probability L x)))

theorem axial_accuracy {p : ℕ} (hw : w ≤ L) (hp : p+1 ≤ L) (x : BitVec w) :
    |axialCos L x - YoungRotation.cosine x| ≤ ((2:ℝ)^p)⁻¹ ∧
    |axialSin L x - YoungRotation.sine x| ≤ ((2:ℝ)^p)⁻¹ :=
  YoungRotation.accuracy hw hp x _ (angleEval_error _).1

theorem mask_input (h : a+w ≤ n) (q : Fin n) (L : ℕ) (r : BitVec n) (x : BitVec w)
    (hx : AtBits (observe (code r)) a (code x))
    (hr : AtBits v 0 (code r)) (hz : FixedPair v n)
    (ht : Runs (n+2) (maskedFee L) (maskedRows (n+2) n w q.val L (fun j => a+j)) v) :
    Stores v (maskedPort (n+2) L) (maskedWord L (code r q) x) := by
  have he : Stores v (fun j => a+j) x := by
    intro j hj
    let i : Fin n := ⟨a+j,by omega⟩
    exact (reads_seq hr i).trans ((observe_at (code r) i).symm.trans (hx (⟨j,hj⟩ : Fin w)))
  rw [← reads_seq hr q]
  exact masked_run hz he ht

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Young Action
section

/-! # The signed second diagonal entry and the exact identity on an unset flag -/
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

open COneRotation (frac angleFee bitsOut amplitude line plain)
open YoungRotation (probability wordCost)
open ElementaryFixed (val)
variable {L : ℕ} {L₀ : ℕ → ℕ} {x : BitVec w}

open NandCompiler (ket join left right zeros join_left join_right)
open GridFlagAux (bitvec code_bitvec)
variable {q : Fin n}

def axialResult {M : ℕ} (p : Bool → Bits M) (L : ℕ) (x : BitVec w) (b : Bool) :=
  ((if b then -axialCos L x else axialCos L x : ℝ) : ℂ) • ket (p b) +
    (axialSin L x : ℂ) • ket (p (!b))

theorem youngAction_run (h : a+w ≤ n) (q : Fin n) (L : ℕ) (r : BitVec n) (x : BitVec w)
    (hx : AtBits (observe (code r)) a (code x)) (b : Bool) :
    run (maskedTurn h q L) (ket (plain (YoungRotation.cost L) r b)) =
      if code r q then axialResult (plain (YoungRotation.cost L) r) L x b
      else ket (plain (YoungRotation.cost L) r b) := by
  let p := plain (YoungRotation.cost L) r
  let U := polar (masked_space L) (mask_safe h q L) (masked_before (n+2) L)
  have he (θ : ℝ) : run U (line p θ) =
      line p (θ + 2*val (angleEval (maskedWord L (code r q) x))) :=
    polar_run (masked_space L) (mask_safe h q L) (masked_before (n+2) L)
      (fun _ => mask_input h q L r x hx) θ
  have h₀ : ket (p false) = line p 0 := by simp [line]
  have h₁ : ket (p true) = line p (Real.pi/2) := by simp [line]
  rw [maskedTurn,run_append,pairedSign_run,mask_at,spinTarget,COneRotation.plain_at,map_smul]
  change (if code r q && b then (-1:ℂ) else 1) • run U (ket (p b)) =
    if code r q then axialResult p L x b else ket (p b)
  cases hc : code r q
  · simp only [Bool.false_and,Bool.false_eq_true,if_false,one_smul]
    simp only [hc,masked_idle,mul_zero,add_zero] at he
    cases b
    · rw [h₀,he]
    · rw [h₁,he]
  · simp only [Bool.true_and,if_true]
    simp only [hc,maskedWord,if_true] at he
    cases b
    · rw [if_neg Bool.false_ne_true,one_smul,h₀,he,zero_add]
      rfl
    · rw [if_pos rfl,h₁,he]
      simp only [axialResult,if_true,axialCos,axialSin,line,Bool.not_true,Real.cos_add,
        Real.sin_add,Real.cos_pi_div_two,Real.sin_pi_div_two,zero_mul,one_mul,add_zero,
        zero_sub,Complex.ofReal_neg,neg_smul,one_smul]
      abel

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Young Print
section

/-! # A uniform binary printer for the flagged Young rotation -/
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

open COneRotation (frac angleFee bitsOut amplitude line plain)
open YoungRotation (probability wordCost)
open ElementaryFixed (val)
variable {L : ℕ} {L₀ : ℕ → ℕ} {x : BitVec w}

open NandCompiler (ket join left right zeros join_left join_right)
open GridFlagAux (bitvec code_bitvec)
variable {q : Fin n}

variable {A W D : ℕ → ℕ} {J : ∀ q, Fin (D q)}

theorem maskedTurn_small (hA : Fast A) (hW : Fast W) (hD : Fast D) (hJ : Fast (fun q => (J q).val))
    (hL : Small L₀) (h : ∀ q, A q+W q ≤ D q) :
    Uniform parameters (fun q => D q+1+YoungRotation.cost (L₀ q))
      (fun q => maskedTurn (h q) (J q) (L₀ q)) := by
  have hu := axial_cost_fast.comp hL.binary
  have hw := nplus (nplus hD (fast_const 1)) hu
  have hf := hD.comp TMPair.unpair.fst
  have hp := hL.binary.comp TMPair.unpair.fst
  have ha := hA.comp TMPair.unpair.fst
  have hh := nplus hf (fast_const 2)
  have hs := pairedSign_print (fun q => mask_ne (J q) (YoungRotation.cost (L₀ q))) hw hJ hD
  refine TMAdjoint.uniform_append hs ?_
  exact polar_print (R₀:=fun q => maskedRows (D q+2) (D q) (W q) (J q).val (L₀ q)
      (fun j => A q+j)) (O₀:=fun q => maskedPort (D q+2) (L₀ q))
    hD hL (maskedFee_fast hL.binary) hu
    (maskedRows_fast hh hf (hW.comp TMPair.unpair.fst) (hJ.comp TMPair.unpair.fst) hp
      (fun {_} hj => nplus ha hj))
    (maskedPort_fast hh hp) (fun _ => masked_space _)
    (fun q => mask_safe (h q) (J q) _) (fun _ => masked_before _ _)

theorem maskedTurn_print (hA : Fast A) (hW : Fast W) (hD : Fast D) (hJ : Fast (fun q => (J q).val))
    (hL : Fast L₀) (h : ∀ q, A q+W q ≤ D q) :
    Uniform parameters (fun q => D q+1+YoungRotation.cost (L₀ q))
      (fun q => maskedTurn (h q) (J q) (L₀ q)) :=
  uniform_unary (w:=fun q L => D q+1+YoungRotation.cost L)
    (B:=fun q L => maskedTurn (h q) (J q) L) hL (fun q => (maskedTurn_length _ _ _).1)
    (maskedTurn_small (J:=fun z => J z.unpair.1) (hA.comp TMPair.unpair.fst)
      (hW.comp TMPair.unpair.fst) (hD.comp TMPair.unpair.fst) (hJ.comp TMPair.unpair.fst)
      unaryValue_small (fun z => h z.unpair.1))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Plus
section

/-! # Exchanging the cells and computing the two axial sums -/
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
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

abbrev coordSpan (k : ℕ) := bits k+bits k
abbrev distanceSpan (k : ℕ) := bits k+2
def cellFlip (k : ℕ) (X : ℕ → ℕ) := joinAt (coordSpan k) (beyond (coordSpan k) X) X

theorem cellFlip_safe (hx : Accepts n (pairBits k) X) :
    Accepts n (pairBits k) (cellFlip k X) :=
  join_safe (split_safe hx).2 (split_safe hx).1

theorem cellFlip_read {q : Pair (k+1)} (hx : Reads v X (code q)) :
    Reads v (cellFlip k X) (code q.swap) := hx.parts.2.paired hx.parts.1

theorem reads_distance {j : Fin (k+1)} (hz : FixedPair v z) (hx : Reads v X (code j)) :
    Stores v (zeroHigh z (bits k) X) (SmallYoung.wide j) := by
  have hx' : Stores v X (RoutingCircuit.toBits j) := by
    apply stores_nat.mpr
    rw [RoutingCircuit.toBits_val]
    exact (reads_word (fin_numbered _)).mp hx
  exact zeroHigh_stores hz hx' _

def cellAddRows (n z k : ℕ) (X : ℕ → ℕ) :=
  sumRows n (zeroHigh z (bits k) (beyond (bits k) (beyond (coordSpan k) X)))
    (zeroHigh z (bits k) X)

theorem cellAdd_safe (hz : z < n) (hx : Accepts n (pairBits k) X) :
    Live n (sumFee (distanceSpan k)) (cellAddRows n z k X) :=
  sum_safe (zeroHigh_safe hz (split_safe (split_safe hx).2).2 _)
    (zeroHigh_safe hz (split_safe (split_safe hx).1).1 _)

theorem cellAdd_run {q : Pair (k+1)} (hz : FixedPair v z) (hx : Reads v X (code q))
    (h : Runs n (sumFee (distanceSpan k)) (cellAddRows n z k X) v) :
    Stores v (sumWord n) (SmallYoung.plus q) :=
  sum_run (reads_distance hz hx.parts.2.parts.2) (reads_distance hz hx.parts.1.parts.1) h

theorem coordSpan_fast : Fast coordSpan := nplus bits_small.binary bits_small.binary
theorem distanceSpan_fast : Fast distanceSpan := nplus bits_small.binary (fast_const 2)
theorem cellFlip_fast (hK : Fast K) (hs : TableBits S) :
    TableBits (fun q => cellFlip (K q) (S q)) :=
  fun {_} hi => joinAt_fast (coordSpan_fast.comp hK) (beyond_fast (coordSpan_fast.comp hK) hs) hs hi

theorem cellAddRows_fast (hl : Fast l) (he : Fast e) (hK : Fast K) (hs : TableBits S) :
    TableRows (fun q => cellAddRows (l q) (e q) (K q) (S q)) := by
  intro j hj
  have hb := bits_small.binary.comp hK
  exact sumRows_fast hl (zeroHigh_fast he hb (beyond_fast hb (beyond_fast (coordSpan_fast.comp hK) hs)))
    (zeroHigh_fast he hb hs) hj

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Gap
section

/-! # Absolute difference and orientation, with the same comparison bit for both choices -/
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
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {w : ℕ}
def gapPrice (w : ℕ) := 1+7*w+(diffFee w+(diffFee w+4*w))
def gapSign (n w : ℕ) := n+7*w
def gapStart (n w : ℕ) := n+(1+7*w)
def gapPort (n w : ℕ) := moved (gapStart n w+diffFee w+diffFee w)
def gapRows (n z w : ℕ) (X Y : ℕ → ℕ) :=
  let a := gapStart n w
  let b := a+diffFee w
  concatAt (1+7*w) (compareRows n X Y)
    (concatAt (diffFee w) (diffRows a z w Y X)
      (concatAt (diffFee w) (diffRows b z w X Y)
        (moveRows (b+diffFee w) (gapSign n w) (diffWord a w) (diffWord b w))))

theorem gapSign_before (n w : ℕ) : gapSign n w < n+gapPrice w := by
  unfold gapSign gapPrice;omega

theorem gapPort_before (n w : ℕ) : Accepts (n+gapPrice w) w (gapPort n w) := by
  rw [gapPrice,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
  exact moved_before _ _

theorem gapRows_safe (hz : z+2 ≤ n) (hx : Accepts n w X) (hy : Accepts n w Y) :
    Live n (gapPrice w) (gapRows n z w X Y) := by
  have hi := Nat.le_add_right n (1+7*w)
  have hj := hi.trans (Nat.le_add_right _ (diffFee w))
  apply concat_safe (compare_safe hx hy)
  apply concat_safe (diff_safe (hz.trans hi) (hy.weaken hi) (hx.weaken hi))
  apply concat_safe (diff_safe (hz.trans hj) (hx.weaken hj) (hy.weaken hj))
  exact move_safe ((diff_before _ _).weaken (Nat.le_add_right _ _)) (diff_before _ _)
    (by unfold gapSign; omega)

theorem gapRows_run {x y : BitVec w} (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (gapPrice w) (gapRows n z w X Y) v) :
    v (gapSign n w) = x.ult y ∧ Stores v (gapPort n w) (if x.ult y then y-x else x-y) := by
  obtain ⟨hf,hg⟩ := concat_run h
  obtain ⟨hu,ht⟩ := concat_run hg
  obtain ⟨hd,he⟩ := concat_run ht
  have hs : v (gapSign n w) = x.ult y := by
    rw [BitVec.ult_eq_decide]
    exact compare_result hf (stores_nat.mp hx) (stores_nat.mp hy) x.isLt y.isLt
  have hm := move_stores he (diff_run hz hy hx hu) (diff_run hz hx hy hd)
  rw [hs] at hm
  exact ⟨hs,hm⟩

theorem gapPrice_fast (he : Fast e) : Fast (fun q => gapPrice (e q)) :=
  nplus (nplus (fast_const 1) (nprod (fast_const 7) he))
    (nplus (diffFee_fast he) (nplus (diffFee_fast he) (nprod (fast_const 4) he)))

theorem gapSign_fast (hl : Fast l) (he : Fast e) : Fast (fun q => gapSign (l q) (e q)) :=
  nplus hl (nprod (fast_const 7) he)

theorem gapStart_fast (hl : Fast l) (he : Fast e) : Fast (fun q => gapStart (l q) (e q)) :=
  nplus hl (nplus (fast_const 1) (nprod (fast_const 7) he))

theorem gapPort_fast (hl : Fast l) (he : Fast e) : TableBits (fun q => gapPort (l q) (e q)) :=
  fun {_} hi => moved_fast (nplus (nplus (gapStart_fast hl he) (diffFee_fast he)) (diffFee_fast he)) hi

theorem gapRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => gapRows (l q) (f q) (e q) (S q) (T q)) := by
  intro i hi
  have ha := gapStart_fast hl he
  have hd := diffFee_fast he
  have hb := nplus ha hd
  apply concat_fast (nplus (fast_const 1) (nprod (fast_const 7) he))
    (fun {_} hj => compare_fast hl hs ht hj) _ hi
  intro j hj
  apply concat_fast hd (diffRows_fast ha hf he ht hs) _ hj
  intro r hr
  exact concat_fast hd (diffRows_fast hb hf he hs ht)
    (move_fast (nplus hb hd) (gapSign_fast hl he) (diffWord_fast ha he) (diffWord_fast hb he)) hr

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Sort
section

/-! # Canonical order and axial gap of a pair, with explicit output addresses -/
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
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

theorem move_reads {x y : Bits m} (hx : Reads v X x) (hy : Reads v Y y)
    (h : Runs n (4*m) (moveRows n c X Y) v) :
    Reads v (moved n) (if v c then x else y) := by
  intro i
  rw [move_action h _ i.isLt,hx i,hy i]
  split <;> rfl

def cellSortFee (k : ℕ) := sumFee (distanceSpan k)+(sumFee (distanceSpan k)+
  (gapPrice (distanceSpan k)+4*pairBits k))
def gapBase (n k : ℕ) := n+sumFee (distanceSpan k)+sumFee (distanceSpan k)
def cellSide (n k : ℕ) := gapSign (gapBase n k) (distanceSpan k)
def cellMag (n k : ℕ) := gapPort (gapBase n k) (distanceSpan k)
def cellOrder (n k : ℕ) := moved (gapBase n k + gapPrice (distanceSpan k))

def cellSortRows (n z k : ℕ) (X : ℕ → ℕ) :=
  let w := distanceSpan k
  let a := n+sumFee w
  let b := gapBase n k
  concatAt (sumFee w) (cellAddRows n z k X)
    (concatAt (sumFee w) (cellAddRows a z k (cellFlip k X))
      (concatAt (gapPrice w) (gapRows b z w (sumWord n) (sumWord a))
        (moveRows (b+gapPrice w) (cellSide n k) (cellFlip k X) X)))

theorem cellSort_before (n k : ℕ) :
    cellSide n k < n+cellSortFee k ∧ Accepts (n+cellSortFee k) (distanceSpan k) (cellMag n k) ∧
      Accepts (n+cellSortFee k) (pairBits k) (cellOrder n k) := by
  rw [cellSortFee,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
  exact ⟨(gapSign_before _ _).trans_le (Nat.le_add_right _ _),
    (gapPort_before _ _).weaken (Nat.le_add_right _ _),moved_before _ _⟩

theorem cellSort_safe (hz : z+2 ≤ n) (hx : Accepts n (pairBits k) X) :
    Live n (cellSortFee k) (cellSortRows n z k X) := by
  have hi := Nat.le_add_right n (sumFee (distanceSpan k))
  have hj := hi.trans (Nat.le_add_right _ (sumFee (distanceSpan k)))
  have ht := hj.trans (Nat.le_add_right _ (gapPrice (distanceSpan k)))
  apply concat_safe (cellAdd_safe (by omega) hx)
  apply concat_safe (cellAdd_safe (by omega) ((cellFlip_safe hx).weaken hi))
  apply concat_safe (gapRows_safe (hz.trans hj)
    ((sum_before _ _).weaken (Nat.le_add_right _ _)) (sum_before _ _))
  exact move_safe ((cellFlip_safe hx).weaken ht) (hx.weaken ht) (gapSign_before _ _)

theorem cellSort_run {q : Pair (k+1)} (hz : FixedPair v z) (hx : Reads v X (code q))
    (h : Runs n (cellSortFee k) (cellSortRows n z k X) v) :
    v (cellSide n k) = side q ∧ Stores v (cellMag n k) (mag q) ∧
      Reads v (cellOrder n k) (code (order q)) := by
  obtain ⟨hf,hg⟩ := concat_run h
  obtain ⟨hu,ht⟩ := concat_run hg
  obtain ⟨hd,he⟩ := concat_run ht
  have hs : v (cellSide n k) = side q ∧ Stores v (cellMag n k) (mag q) :=
    gapRows_run hz (cellAdd_run hz hx hf) (cellAdd_run hz (cellFlip_read hx) hu) hd
  have hm := move_reads (cellFlip_read hx) hx he
  rw [hs.1] at hm
  refine ⟨hs.1,hs.2,?_⟩
  unfold order
  split <;> rename_i hq <;> simp only [hq,if_true,if_false] at hm <;> exact hm

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Sort TM
section

/-! # Printing both axial sums, the comparison, differences and ordered pair -/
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
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

theorem cellSortFee_fast : Fast cellSortFee := by
  have hh := sumFee_fast distanceSpan_fast
  exact nplus hh (nplus hh (nplus (gapPrice_fast distanceSpan_fast)
    (nprod (fast_const 4) pairBits_fast)))

theorem gapBase_fast (hl : Fast l) (hK : Fast K) :
    Fast (fun q => gapBase (l q) (K q)) := by
  have hh := sumFee_fast (distanceSpan_fast.comp hK)
  exact nplus (nplus hl hh) hh

theorem cellSide_fast (hl : Fast l) (hK : Fast K) :
    Fast (fun q => cellSide (l q) (K q)) :=
  gapSign_fast (gapBase_fast hl hK) (distanceSpan_fast.comp hK)

theorem cellMag_fast (hl : Fast l) (hK : Fast K) :
    TableBits (fun q => cellMag (l q) (K q)) :=
  fun {_} hi => gapPort_fast (gapBase_fast hl hK) (distanceSpan_fast.comp hK) hi

theorem cellOrder_fast (hl : Fast l) (hK : Fast K) :
    TableBits (fun q => cellOrder (l q) (K q)) :=
  fun {_} hi => moved_fast (nplus (gapBase_fast hl hK) (gapPrice_fast (distanceSpan_fast.comp hK))) hi

theorem cellSortRows_fast (hl : Fast l) (he : Fast e) (hK : Fast K) (hs : TableBits S) :
    TableRows (fun q => cellSortRows (l q) (e q) (K q) (S q)) := by
  intro j hj
  have hw := distanceSpan_fast.comp hK
  have hh := sumFee_fast hw
  have ha := nplus hl hh
  have hb := nplus ha hh
  have hg := gapPrice_fast hw
  apply concat_fast hh (cellAddRows_fast hl he hK hs) _ hj
  intro i hi
  apply concat_fast hh (cellAddRows_fast ha he hK (cellFlip_fast hK hs)) _ hi
  intro r hr
  exact concat_fast hg (gapRows_fast hb he hw (sumWord_fast hl) (sumWord_fast ha))
    (move_fast (nplus hb hg) (cellSide_fast hl hK) (cellFlip_fast hK hs) hs) hr

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Frame
section

/-! # Ordered two-cell encoding with the original comparison register copied intact -/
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
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {r : Bits (registers k)} {q : Pair (k+1)}

def headSize (k : ℕ) := registers k+pairBits k
def axialSize (k : ℕ) := headSize k+distanceSpan k
def frameSize (k : ℕ) := axialSize k+1
def pairHead (r : Bits (registers k)) (q : Pair (k+1)) : Bits (headSize k) :=
  join r (code q)
def frameHead (r : Bits (registers k)) (q : Pair (k+1)) : Bits (axialSize k) :=
  join (pairHead r (order q)) (code (mag q))
def frameBits (r : Bits (registers k)) (q : Pair (k+1)) : Bits (frameSize k) :=
  join (frameHead r q) (fun _ : Fin 1 => side q)

def headTap (k j : ℕ) := registers k + j
def frameBase (k : ℕ) := headSize k+2
def frameFee (k : ℕ) := 2+cellSortFee k
def frameRows (k : ℕ) :=
  concatAt 2 firstPair (cellSortRows (frameBase k) (headSize k) k (headTap k))
def framePort (k : ℕ) :=
  joinAt (axialSize k) (joinAt (headSize k)
    (joinAt (registers k) id (cellOrder (frameBase k) k)) (cellMag (frameBase k) k))
      (fun _ => cellSide (frameBase k) k)

theorem headTap_safe (k : ℕ) : Accepts (headSize k) (pairBits k) (headTap k) :=
  fun _ hj => Nat.add_lt_add_left hj _

theorem headTap_read (h : AtBits v 0 (pairHead r q)) :
    Reads v id r ∧ Reads v (headTap k) (code q) := by
  obtain ⟨hr,hq⟩ := at_join.mp h
  rw [Nat.zero_add] at hq
  exact ⟨reads_seq hr,hq⟩

theorem frameRows_safe (k : ℕ) : Live (headSize k) (frameFee k) (frameRows k) :=
  concat_safe (firstPair_safe _) (cellSort_safe le_rfl ((headTap_safe k).weaken (Nat.le_add_right _ _)))

theorem framePort_before (k : ℕ) :
    Accepts (headSize k+frameFee k) (frameSize k) (framePort k) := by
  rw [frameFee,← Nat.add_assoc]
  obtain ⟨hc,hm,ho⟩ := cellSort_before (frameBase k) k
  have hr : Accepts (frameBase k+cellSortFee k) (registers k) id :=
    fun _ hi => hi.trans_le (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _))
  exact join_safe (join_safe (join_safe hr ho) hm) (fun _ _ => hc)

theorem frameRows_run (hx : AtBits v 0 (pairHead r q))
    (h : Runs (headSize k) (frameFee k) (frameRows k) v) :
    Reads v (framePort k) (frameBits r q) := by
  obtain ⟨hr,hq⟩ := headTap_read hx
  obtain ⟨hf,hg⟩ := concat_run h
  obtain ⟨hc,hm,ho⟩ := cellSort_run (firstPair_run hf) hq hg
  exact ((hr.joined ho).joined (stores_code.mp hm)).joined (fun _ => hc)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Unframe
section

/-! # Uncomputing the original orientation from the ordered pair and flag -/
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
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {r : Bits (registers k)} {q : Pair (k+1)}

def unframeFee (k : ℕ) := 4*pairBits k
def unframeRows (k : ℕ) :=
  moveRows (frameSize k) (axialSize k) (cellFlip k (headTap k)) (headTap k)
def unframePort (k : ℕ) := joinAt (registers k) id (moved (frameSize k))

theorem head_le_frame (k : ℕ) : headSize k ≤ frameSize k :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

theorem unframeRows_safe (k : ℕ) : Live (frameSize k) (unframeFee k) (unframeRows k) :=
  move_safe ((cellFlip_safe (headTap_safe k)).weaken (head_le_frame k))
    ((headTap_safe k).weaken (head_le_frame k)) (Nat.lt_succ_self _)

theorem unframePort_before (k : ℕ) :
    Accepts (frameSize k+unframeFee k) (headSize k) (unframePort k) :=
  join_safe (fun _ hi => hi.trans_le (((Nat.le_add_right _ _).trans (head_le_frame k)).trans
    (Nat.le_add_right _ _))) (moved_before _ _)

theorem unframeRows_run (hx : AtBits v 0 (frameBits r q))
    (h : Runs (frameSize k) (unframeFee k) (unframeRows k) v) :
    Reads v (unframePort k) (pairHead r q) := by
  obtain ⟨ha,hb⟩ := at_join.mp hx
  obtain ⟨hr,ho⟩ := headTap_read (at_join.mp ha).1
  rw [Nat.zero_add] at hb
  have hc : v (axialSize k) = side q := hb 0
  have hm := move_reads (cellFlip_read ho) ho h
  rw [hc] at hm
  have he : (if side q then code (order q).swap else code (order q)) = code q := by
    unfold order
    cases side q <;> rfl
  rw [he] at hm
  exact hr.joined hm

theorem frameBits_swap (r : Bits (registers k)) (q : Distinct (k+1)) :
    frameBits r q.val.swap = join (frameHead r q.val) (fun _ : Fin 1 => !side q.val) := by
  have ht := SmallYoung.frame_swap q.val q.property
  simp only [SmallYoung.frame,Prod.mk.injEq] at ht
  rw [frameBits,frameHead,ht.1,ht.2.1,ht.2.2]
  rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Frame TM
section

/-! # Printing the forward and reverse two-cell frame tables -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxHeartbeats 2500000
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
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {r : Bits (registers k)} {q : Pair (k+1)}

theorem headSize_fast : Fast headSize := nplus registers_fast pairBits_fast
theorem axialSize_fast : Fast axialSize := nplus headSize_fast distanceSpan_fast
theorem frameSize_fast : Fast frameSize := nplus axialSize_fast (fast_const 1)
theorem frameBase_fast : Fast frameBase := nplus headSize_fast (fast_const 2)
theorem frameFee_fast : Fast frameFee := nplus (fast_const 2) cellSortFee_fast
theorem unframeFee_fast : Fast unframeFee := nprod (fast_const 4) pairBits_fast

theorem headTap_fast (hK : Fast K) : TableBits (fun q => headTap (K q)) :=
  fun {_} hj => nplus (registers_fast.comp hK) hj

theorem frameRows_fast (hK : Fast K) : TableRows (fun q => frameRows (K q)) := by
  intro i hi
  exact concat_fast (fast_const 2) firstPair_fast (cellSortRows_fast (frameBase_fast.comp hK)
    (headSize_fast.comp hK) hK (headTap_fast hK)) hi

theorem literalTable : TableBits (fun _ : ℕ => id) := fun {_} hi => hi

theorem framePort_fast (hK : Fast K) : TableBits (fun q => framePort (K q)) := by
  intro i hi
  have hn := frameBase_fast.comp hK
  exact joinAt_fast (axialSize_fast.comp hK)
    (joinAt_fast (headSize_fast.comp hK)
      (joinAt_fast (registers_fast.comp hK) literalTable (cellOrder_fast hn hK))
      (cellMag_fast hn hK)) (fixedTap_fast (cellSide_fast hn hK)) hi

theorem unframeRows_fast (hK : Fast K) : TableRows (fun q => unframeRows (K q)) :=
  fun {_} hi => move_fast (frameSize_fast.comp hK) (axialSize_fast.comp hK)
    (cellFlip_fast hK (headTap_fast hK)) (headTap_fast hK) hi
theorem unframePort_fast (hK : Fast K) : TableBits (fun q => unframePort (K q)) :=
  fun {_} hi => joinAt_fast (registers_fast.comp hK) literalTable
    (moved_fast (frameSize_fast.comp hK)) hi

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Space
section

/-! # Fitting both orientation changes and the signed rotation into the cell bank -/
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
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {r : Bits (registers k)} {q : Pair (k+1)}

open SmallYoung (fee preprocessing)

def cellPrecision (k p : ℕ) := distanceSpan k + (p+1) + 1

theorem cell_fee_eq (k p : ℕ) :
    fee (k+1) p = preprocessing (k+1) + YoungRotation.cost (cellPrecision k p) + preprocessing (k+1) := by
  rw [fee,YoungRotation.budget]
  rfl

theorem cellFrame_charge (k : ℕ) :
    12*frameFee k+frameSize k + (12*unframeFee k+headSize k) + frameSize k <
      preprocessing (k+1) := by
  have hh := Nat.pow_le_pow_right (show 0 < bits k+3 by omega) (by decide : 1≤3)
  rw [pow_one] at hh
  have he : preprocessing (k+1) = 1000000*(bits k+3)^3 := rfl
  have ha : pairBits k = bits k+bits k+(bits k+bits k) := rfl
  simp only [he,frameFee,frameSize,axialSize,headSize,unframeFee,cellSortFee,gapPrice,diffFee,
    sumFee,distanceSpan,ha,registers]
  omega

theorem cell_budget (k p : ℕ) : 22*fee (k+1) p ≤ budget k p := by
  unfold budget SmallCycleControl.charge
  exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)

theorem cell_house (k p : ℕ) : preprocessing (k+1)+YoungRotation.cost (cellPrecision k p) ≤ cellBank k p := by
  refine Nat.le_trans (m:=22*fee (k+1) p) ?_ ((cell_budget k p).trans (Nat.le_add_left _ _))
  rw [cell_fee_eq]
  omega

theorem cell_span (k p : ℕ) : headSize k + frameSize k ≤ cellBank k p := by
  have := cellFrame_charge k
  have := cell_house k p
  omega

theorem frame_window (k p : ℕ) :
    Windows (cellBank k p) 0 (headSize k) (headSize k) (frameSize k)
      (headSize k+frameSize k) (frameFee k) := by
  have := cellFrame_charge k
  have := cell_house k p
  have hh : 3 ≤ frameSize k := by unfold frameSize axialSize distanceSpan;omega
  exact ⟨by omega,Or.inl (Nat.zero_add _).le,by omega,le_rfl,by omega,by omega⟩

theorem unframe_window (k p : ℕ) :
    Windows (cellBank k p) 0 (frameSize k) (frameSize k) (headSize k)
      (frameSize k+headSize k) (unframeFee k) := by
  have := cellFrame_charge k
  have := cell_house k p
  have hh : 3 ≤ frameSize k := by unfold frameSize axialSize distanceSpan;omega
  have hi : 0 < headSize k := by unfold headSize registers;omega
  exact ⟨hi,Or.inl (Nat.zero_add _).le,by omega,le_rfl,by omega,by omega⟩

theorem rotation_fits (k p : ℕ) :
    axialSize k+1+YoungRotation.cost (cellPrecision k p) ≤ cellBank k p := by
  have := cellFrame_charge k
  have := cell_house k p
  unfold frameSize at *
  omega

theorem cellPrecision_fast (hK : Fast K) (hP : Fast P) :
    Fast (fun q => cellPrecision (K q) (P q)) :=
  nplus (nplus (distanceSpan_fast.comp hK) (nplus hP (fast_const 1))) (fast_const 1)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Bridge
section

/-! # An explicit reversible change of basis for a two-cell reflection -/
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

open BitCircuit (code)
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {r : Bits (registers k)} {q : Pair (k+1)}

def frameGate (k p : ℕ) :=
  windowEmit (frame_window k p) (frameRows_safe k) (framePort_before k)
def unframeGate (k p : ℕ) :=
  windowEmit (unframe_window k p) (unframeRows_safe k) (unframePort_before k)
def cellBridge (k p : ℕ) :=
  frontBridge (cell_span k p) (frameGate k p) (unframeGate k p)

theorem head_pos (k : ℕ) : 0 < headSize k := by unfold headSize registers;omega

theorem cellBridge_length (k p : ℕ) : (cellBridge k p).length ≤ SmallYoung.preprocessing (k+1) := by
  rw [cellBridge,bridge_length _ (head_pos k)]
  have h₁ := (window_cost (frame_window k p) (frameRows_safe k) (framePort_before k)).2
  have h₂ := (window_cost (unframe_window k p) (unframeRows_safe k) (unframePort_before k)).2
  exact (Nat.add_le_add_right (Nat.add_le_add h₁ h₂) _).trans (cellFrame_charge k).le

theorem cell_head_fits (k p : ℕ) : headSize k ≤ cellBank k p := Nat.le_add_right _ _
theorem cell_frame_fits (k p : ℕ) : frameSize k ≤ cellBank k p :=
  (Nat.le_add_left _ _).trans (cell_span k p)

theorem clean_bridge {F G : Circuit N} {x : Bits n} {y : Bits m} (h : n+m ≤ N)
    (ha : 0<n) (hb : n ≤ N) (hc : m ≤ N) (hd : n+m+t ≤ N) (he : m+n+u ≤ N)
    (hf : Transfer F 0 n (n+m) t x y) (hg : Transfer G 0 m (m+n) u y x) :
    run (frontBridge h F G) (ReachPad hb (ket x)) = ReachPad hc (ket y) :=
  bridge_run h ha (transfer_clean hf hd hb h)
    (transfer_clean hg he hc ((Nat.le_add_right _ _).trans he))

theorem undo_action {D : Circuit N} {x y : Space N} (h : run D x = y) :
    run (dagger D) y = x := by
  rw [run_dagger,LinearIsometryEquiv.symm_apply_eq]
  exact h.symm

theorem cellBridge_run (r : Bits (registers k)) (q : Pair (k+1)) (p : ℕ) :
    run (cellBridge k p) (ReachPad (cell_head_fits k p) (ket (pairHead r q))) =
      ReachPad (cell_frame_fits k p) (ket (frameBits r q)) := by
  have hf : Transfer (frameGate k p) 0 (headSize k) (headSize k+frameSize k) (frameFee k)
      (pairHead r q) (frameBits r q) :=
    window_transfer (x:=pairHead r q) (y:=frameBits r q) (frame_window k p) (frameRows_safe k) (framePort_before k)
      (fun _ hr hh => frameRows_run (k:=k) (r:=r) (q:=q) hr hh)
  have hg : Transfer (unframeGate k p) 0 (frameSize k) (frameSize k+headSize k) (unframeFee k)
      (frameBits r q) (pairHead r q) :=
    window_transfer (x:=frameBits r q) (y:=pairHead r q) (unframe_window k p) (unframeRows_safe k) (unframePort_before k)
      (fun _ hr hh => unframeRows_run (k:=k) (r:=r) (q:=q) hr hh)
  exact clean_bridge (F:=frameGate k p) (G:=unframeGate k p) (x:=pairHead r q) (y:=frameBits r q)
    (t:=frameFee k) (u:=unframeFee k) (cell_span k p) (head_pos k) (cell_head_fits k p)
    (cell_frame_fits k p) (frame_window k p).2.2.2.2.1.le (unframe_window k p).2.2.2.2.1.le hf hg

theorem cellBridge_inverse (r : Bits (registers k)) (q : Pair (k+1)) (p : ℕ) :
    run (dagger (cellBridge k p)) (ReachPad (cell_frame_fits k p) (ket (frameBits r q))) =
      ReachPad (cell_head_fits k p) (ket (pairHead r q)) := by
  exact undo_action (cellBridge_run r q p)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Bridge TM
section

/-! # Binary printing of the reversible frame change and its inverse -/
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
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {r : Bits (registers k)} {q : Pair (k+1)}

theorem frameGate_print (hK : Fast K) (hP : Fast P) :
    Uniform parameters (fun q => cellBank (K q) (P q)) (fun q => frameGate (K q) (P q)) := by
  have hw := cellBank_fast hK hP
  have hn := headSize_fast.comp hK
  have hm := frameSize_fast.comp hK
  have hj := hK.comp TMPair.unpair.fst
  have hi := min_binary TMPair.unpair.snd
    (nat_sub.comp ((frameSize_fast.comp hj).pair (fast_const 1)))
  exact window_print (R:=fun q => frameRows (K q)) (O:=fun q => framePort (K q))
    hw (fast_const 0) hn hn hm (nplus hn hm) (frameFee_fast.comp hK)
    (frameRows_fast hj TMPair.unpair.snd) (framePort_fast hj hi)
    (fun q => frame_window (K q) (P q)) (fun q => frameRows_safe (K q))
    (fun q => framePort_before (K q))

theorem unframeGate_print (hK : Fast K) (hP : Fast P) :
    Uniform parameters (fun q => cellBank (K q) (P q)) (fun q => unframeGate (K q) (P q)) := by
  have hw := cellBank_fast hK hP
  have hn := frameSize_fast.comp hK
  have hm := headSize_fast.comp hK
  have hj := hK.comp TMPair.unpair.fst
  have hi := min_binary TMPair.unpair.snd
    (nat_sub.comp ((headSize_fast.comp hj).pair (fast_const 1)))
  exact window_print (R:=fun q => unframeRows (K q)) (O:=fun q => unframePort (K q))
    hw (fast_const 0) hn hn hm (nplus hn hm) (unframeFee_fast.comp hK)
    (unframeRows_fast hj TMPair.unpair.snd) (unframePort_fast hj hi)
    (fun q => unframe_window (K q) (P q)) (fun q => unframeRows_safe (K q))
    (fun q => unframePort_before (K q))

theorem cellBridge_print (hK : Fast K) (hP : Fast P) :
    Uniform parameters (fun q => cellBank (K q) (P q)) (fun q => cellBridge (K q) (P q)) :=
  uniform_frontBridge (cellBank_fast hK hP) (headSize_fast.comp hK) (frameSize_fast.comp hK)
    (fun q => cell_span (K q) (P q)) (fun q => head_pos (K q))
    (frameGate_print hK hP) (unframeGate_print hK hP)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Rotation
section

/-! # Embedding the flagged rotation immediately after the ordered pair -/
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

open BitCircuit (code)
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {r : Bits (registers k)} {q : Pair (k+1)}

open GridFlagAux (bitvec code_bitvec)
open COneRotation (plain)

def cellControl (k : ℕ) : Fin (axialSize k) :=
  ⟨bits k,by unfold axialSize headSize registers;omega⟩

theorem axis_window (k : ℕ) : headSize k + distanceSpan k ≤ axialSize k := le_rfl

def cellSpin (k p : ℕ) := widen (rotation_fits k p)
  (maskedTurn (axis_window k) (cellControl k) (cellPrecision k p))

theorem cellSpin_length (k p : ℕ) : (cellSpin k p).length ≤ YoungRotation.cost (cellPrecision k p) := by
  rw [cellSpin,widen_length]
  exact (maskedTurn_length (axis_window k) (cellControl k) (cellPrecision k p)).2

theorem cellSpin_print (hK : Fast K) (hP : Fast P) :
    Uniform parameters (fun q => cellBank (K q) (P q)) (fun q => cellSpin (K q) (P q)) :=
  widen_uniform (maskedTurn_print (J:=fun q => cellControl (K q))
    (headSize_fast.comp hK) (distanceSpan_fast.comp hK) (axialSize_fast.comp hK)
    (bits_small.binary.comp hK) (cellPrecision_fast hK hP) (fun q => axis_window (K q)))
      (cellBank_fast hK hP) (fun q => rotation_fits (K q) (P q))

theorem frameHead_mark (r : Bits (registers k)) (q : Pair (k+1)) :
    frameHead r q (cellControl k) = readMark k r := by
  unfold frameHead
  have he : cellControl k = NandCompiler.left (headSize k) (distanceSpan k)
      (NandCompiler.left (registers k) (pairBits k) (flagLayout k (.inl 0))) := by
    apply Fin.ext
    change bits k = bits k+0
    rfl
  erw [he,NandCompiler.join_left,pairHead,NandCompiler.join_left]
  rfl

theorem frameHead_mag (r : Bits (registers k)) (q : Pair (k+1)) :
    AtBits (observe (frameHead r q)) (headSize k) (code (mag q)) := by
  have ht := (at_join (n:=headSize k) (m:=distanceSpan k) (x:=pairHead r (order q))
    (y:=code (mag q))).mp (read_all (frameHead r q)) |>.2
  rwa [Nat.zero_add] at ht

theorem plain_fits (x : Bits n) (b : Bool) (h : n+1+u ≤ N) (hn : n+1 ≤ N) :
    ReachPad h (ket (plain u (bitvec _ x) b)) =
    ReachPad hn (ket (join x (fun _ : Fin 1 => b))) := by
  rw [plain,code_bitvec,← NandCompiler.clean_ket,← ReachPad_add,ReachPad_comp]

theorem frame_fit_alt (k p : ℕ) : axialSize k+1 ≤ cellBank k p := cell_frame_fits k p

theorem plain_frame (r : Bits (registers k)) (q : Pair (k+1)) (p : ℕ) (b : Bool) :
    ReachPad (rotation_fits k p) (ket (plain (YoungRotation.cost (cellPrecision k p))
      (bitvec (axialSize k) (frameHead r q)) b)) =
    ReachPad (frame_fit_alt k p) (ket (join (frameHead r q) (fun _ : Fin 1 => b))) := by
  exact plain_fits (n:=axialSize k) (u:=YoungRotation.cost (cellPrecision k p)) (N:=cellBank k p) (frameHead r q) b (rotation_fits k p) (frame_fit_alt k p)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Young Widen
section

/-! # The padded controlled reflection on an arbitrary bit string -/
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
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {r : Bits (registers k)} {q : Pair (k+1)}

open GridFlagAux (bitvec code_bitvec)
open COneRotation (plain)

def preket (h : n ≤ N) (x : Bits n) := ReachPad h (ket x)

theorem widened_action {w L : ℕ} (h : a+w ≤ n) (j : Fin n) (r : Bits n) (x : BitVec w)
    (hx : AtBits (observe r) a (code x)) (b : Bool) (hh : n+1+YoungRotation.cost L ≤ N)
    (hn : n+1 ≤ N) :
    run (widen hh (maskedTurn h j L)) (preket hn (join r (fun _ : Fin 1 => b))) =
      if r j then ((if b then -axialCos L x else axialCos L x : ℝ) : ℂ) •
        preket hn (join r (fun _ : Fin 1 => b)) +
        (axialSin L x : ℂ) • preket hn (join r (fun _ : Fin 1 => !b))
      else preket hn (join r (fun _ : Fin 1 => b)) := by
  have hm : AtBits (observe (code (bitvec _ r))) a (code x) := by rw [code_bitvec];exact hx
  unfold preket
  rw [← plain_fits r b hh hn,widen_run,youngAction_run h j L _ x hm,code_bitvec]
  split
  · rw [axialResult,map_add,map_smul,map_smul,plain_fits r (!b) hh hn]
  · rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Spin Run
section

/-! # Mark and order are spectators while orientation is reflected -/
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
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {r : Bits (registers k)} {q : Pair (k+1)}

def reflectedState {M : ℕ} (p : ℕ) (q : Distinct (k+1))
    (f : Pair (k+1) → Space M) :=
  (SmallYoung.diag (axialCos (cellPrecision k p)) q.val : ℂ) • f q.val +
      (axialSin (cellPrecision k p) (mag q.val) : ℂ) • f q.val.swap

def frameState (r : Bits (registers k)) (p : ℕ) (q : Pair (k+1)) :=
  preket (frame_fit_alt k p) (frameBits r q)
def headState (r : Bits (registers k)) (p : ℕ) (q : Pair (k+1)) :=
  preket (cell_head_fits k p) (pairHead r q)

theorem spin_raw (k p : ℕ) (x : Bits (axialSize k)) (b : Bool) (d : BitVec (distanceSpan k))
    (hd : AtBits (observe x) (headSize k) (code d)) :
    run (cellSpin k p) (preket (frame_fit_alt k p) (join x (fun _ : Fin 1 => b))) =
      if x (cellControl k) then ((if b then -axialCos (cellPrecision k p) d
          else axialCos (cellPrecision k p) d : ℝ) : ℂ) •
        preket (frame_fit_alt k p) (join x (fun _ : Fin 1 => b)) +
        (axialSin (cellPrecision k p) d : ℂ) • preket (frame_fit_alt k p) (join x (fun _ : Fin 1 => !b))
      else preket (frame_fit_alt k p) (join x (fun _ : Fin 1 => b)) :=
  widened_action (L:=cellPrecision k p) (axis_window k) (cellControl k) x d hd b
    (rotation_fits k p) (frame_fit_alt k p)
theorem spin_marked (k p : ℕ) (r : Bits (registers k)) (q : Distinct (k+1)) :
    run (cellSpin k p) (preket (frame_fit_alt k p) (join (frameHead r q.val) (fun _ : Fin 1 => side q.val))) =
      if frameHead r q.val (cellControl k) then
        ((if side q.val then -axialCos (cellPrecision k p) (mag q.val) else axialCos (cellPrecision k p) (mag q.val) : ℝ) : ℂ) • preket (frame_fit_alt k p) (join (frameHead r q.val) (fun _ : Fin 1 => side q.val)) +
        (axialSin (cellPrecision k p) (mag q.val) : ℂ) • preket (frame_fit_alt k p)
          (join (frameHead r q.val) (fun _ : Fin 1 => !side q.val))
      else preket (frame_fit_alt k p) (join (frameHead r q.val) (fun _ : Fin 1 => side q.val)) :=
  spin_raw k p (frameHead r q.val) (side q.val) (mag q.val) (frameHead_mag r q.val)
theorem frameState_eq (r : Bits (registers k)) (q : Pair (k+1)) (p : ℕ) :
    frameState r p q = preket (frame_fit_alt k p)
      (join (frameHead r q) (fun _ : Fin 1 => side q)) := rfl

theorem frameState_swapped (r : Bits (registers k)) (q : Distinct (k+1)) (p : ℕ) :
    frameState r p q.val.swap = preket (frame_fit_alt k p)
      (join (frameHead r q.val) (fun _ : Fin 1 => !side q.val)) :=
  congrArg (preket (frame_fit_alt k p)) (frameBits_swap r q)

theorem cellSpin_run (r : Bits (registers k)) (q : Distinct (k+1)) (p : ℕ) :
    run (cellSpin k p) (frameState r p q.val) =
      if readMark k r then reflectedState p q (frameState r p) else frameState r p q.val := by
  rw [reflectedState,frameState_swapped,frameState_eq r q.val p,SmallYoung.diag,← frameHead_mark r q.val]
  exact spin_marked k p r q

def actualCell (k p : ℕ) :=
  cellBridge k p ++ cellSpin k p ++ dagger (cellBridge k p)

theorem actualCell_length (k p : ℕ) : (actualCell k p).length ≤ SmallYoung.fee (k+1) p := by
  rw [actualCell,List.length_append,List.length_append,dagger_cost,cell_fee_eq]
  exact Nat.add_le_add (Nat.add_le_add (cellBridge_length _ _) (cellSpin_length _ _))
    (cellBridge_length _ _)

theorem actualCell_print (hK : Fast K) (hP : Fast P) :
    Uniform parameters (fun q => cellBank (K q) (P q)) (fun q => actualCell (K q) (P q)) :=
  TMAdjoint.uniform_append (TMAdjoint.uniform_append (cellBridge_print hK hP) (cellSpin_print hK hP))
    (TMAdjoint.uniform_dagger (cellBridge_print hK hP))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Run
section

/-! # Conjugating the signed reflection by the orientation change -/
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
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {r : Bits (registers k)} {q : Pair (k+1)}

theorem preket_eq {x : Bits n} {y : Bits m} (hn : n ≤ N) (hm : m ≤ N)
    (he : n=m) (hx : HEq x y) : preket hn x = ReachPad hm (ket y) := by
  subst m
  cases eq_of_heq hx
  rfl

theorem bridge_states (r : Bits (registers k)) (q : Pair (k+1)) (p : ℕ) :
    run (cellBridge k p) (headState r p q) = frameState r p q := by
  have hx : headState r p q = ReachPad (cell_head_fits k p) (ket (pairHead r q)) :=
    preket_eq (n:=headSize k) (m:=headSize k) (N:=cellBank k p) (x:=pairHead r q) (y:=pairHead r q)
      (cell_head_fits k p) (cell_head_fits k p) rfl HEq.rfl
  have hy : frameState r p q = ReachPad (cell_frame_fits k p) (ket (frameBits r q)) :=
    preket_eq (n:=axialSize k+1) (m:=frameSize k) (N:=cellBank k p) (x:=frameBits r q) (y:=frameBits r q) (frame_fit_alt k p) (cell_frame_fits k p) rfl HEq.rfl
  exact (congrArg (run (cellBridge k p)) hx).trans ((cellBridge_run r q p).trans hy.symm)

theorem bridge_states_back (r : Bits (registers k)) (q : Pair (k+1)) (p : ℕ) :
    run (dagger (cellBridge k p)) (frameState r p q) = headState r p q :=
  undo_action (bridge_states r q p)

theorem actualCell_run (r : Bits (registers k)) (q : Distinct (k+1)) (p : ℕ) :
    run (actualCell k p) (headState r p q.val) =
      if readMark k r then reflectedState p q (headState r p) else headState r p q.val := by
  rw [actualCell,run_append,run_append,bridge_states,cellSpin_run]
  split
  · rw [reflectedState,reflectedState,map_add,map_smul,map_smul,bridge_states_back,bridge_states_back]
  · exact bridge_states_back r q.val p

theorem clean_tagged (r : Bits n) (x : Bits m) (t : ℕ) :
    clean _ t (tagged r (ket x)) = preket (Nat.le_add_right (n+m) t) (join r x) := by
  rw [preket,ReachPad_add,tagged,ShuffleLift.slot_ket,GridFlagAux.pack_turn]
  rfl

theorem headState_tagged (r : Bits (registers k)) (q : Pair (k+1)) (p : ℕ) :
    clean (headSize k) (budget k p) (tagged r (ket (code q))) = headState r p q :=
  clean_tagged (n:=registers k) (m:=pairBits k) r (code q) (budget k p)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Cell Ready
section

/-! # Discharging the full controlled cell condition at the original precision and price -/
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
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

variable {r : Bits (registers k)} {q : Pair (k+1)}

theorem actualCell_action (k p : ℕ) :
    CellAction k p (actualCell k p) (axialCos (cellPrecision k p)) (axialSin (cellPrecision k p)) := by
  intro r q
  have hi := headState_tagged r q.val p
  have hj := headState_tagged r q.val.swap p
  have hs := actualCell_run r q p
  split
  · rename_i he
    erw [if_pos he,reflectedState,← hi,← hj] at hs
    simp only [cellOutput,tagged,map_add,map_smul] at hs ⊢
    exact hs
  · rename_i he
    erw [if_neg he,← hi] at hs
    exact hs

theorem actualCell_ready (k p : ℕ) : CellReady k p (actualCell k p) := by
  have ha (x : BitVec (SmallYoung.w (k+1))) :=
    axial_accuracy (L:=cellPrecision k p) (p:=p+1)
      (show SmallYoung.w (k+1) ≤ cellPrecision k p from
        (Nat.le_add_right (distanceSpan k) _).trans (Nat.le_add_right _ _))
      (by unfold cellPrecision;omega) x
  exact ⟨(actualCell_length k p).trans (Nat.le_mul_of_pos_left _ (by decide)),_,_,
    fun x => (ha x).1,fun x => (ha x).2,actualCell_action k p⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Components
section

/-! # All stage components of A.7, generated by one binary machine -/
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
open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers budget tagged)
open SmallYoung (Distinct Coord Pair mag side order)
variable {a c z : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}
variable {K P W : ℕ → ℕ} {p : ℕ}

open SmallCornersBits (cap)

def directParts (hk : 0 < k) (hn : SmallGrowth.room k m ≤ n) (p : ℕ) : StageParts k n p :=
  ⟨actualAddress hk hn,
    actualMap hk (replacement_fits hn),
    allCores hk p (actualCell k p),
    rawChecker k,rawChecker (k+1)⟩

theorem directParts_valid (hk : 0 < k) (hc : cap k ≤ 2^m) (hn : SmallGrowth.room k m ≤ n)
    (p : ℕ) : PartsValid hn (directParts hk hn p) :=
  ⟨actualAddress_pass hk hc hn,
    actualMap_pass hk (replacement_fits hn) (SmallGrowth.fits hn).2.1 (SmallGrowth.fits hn).2.2,
    allCores_valid hk (actualCell_ready k p),checker_valid hk,checker_valid (Nat.succ_pos _)⟩

theorem directParts_print {M : ℕ → ℕ} (hK : Fast K) (hM : Fast M)
    (hW : Fast W) (hP : Fast P) (h : ∀ q, 0 < K q)
    (hn : ∀ q, SmallGrowth.room (K q) (M q) ≤ W q) :
    PrintedParts K W P (fun q => directParts (h q) (hn q) (P q)) :=
  ⟨actualAddress_print hK hM hW h hn,actualMap_print hW hK h (fun q => replacement_fits (hn q)),
    uniform_allCores hK hP h (actualCell_print hK hP),
    pathFrom_reindex raw_family.2 hK,pathFrom_reindex raw_family.2 (succ_fast.comp hK)⟩

def directComponents : Components := fun q j =>
  directParts (level_pos q j) (growth_fits (level q j) (timeBits q) (timeBits q)) (timeBits q)

theorem directComponents_valid : ComponentsValid directComponents :=
  fun q j => directParts_valid (level_pos q j) (SmallDigits.addresses (level_lt q j) q.unpair.2)
    (growth_fits (level q j) (timeBits q) (timeBits q)) (timeBits q)

theorem directComponents_print : ComponentsPrinted directComponents := by
  have hp := timeBits_fast.comp TMPair.unpair.fst
  exact directParts_print level_fast hp (bank_fast level_fast hp hp) hp
    (fun z => level_pos z.unpair.1 z.unpair.2)
    (fun z => growth_fits (level z.unpair.1 z.unpair.2)
      (timeBits z.unpair.1) (timeBits z.unpair.1))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology A7
section

/-! # Lemma A.7. Uniform symmetric-group Fourier circuits in both directions -/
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

open SmallQFT (accuracy)
open SmallDigits (precision)

def generatedQFT := assemble (built directComponents)

theorem generatedQFT_dyadic (hn : 2 ≤ n) (D : ℕ) :
    let q := request n D
    work q = allot n D ∧
    ((generatedQFT q).length : ℝ) ≤ SmallCost.gates n (precision n D) ∧
    SmallQFT.Action n (work q) (generatedQFT q) (((2:ℝ)^D)⁻¹) :=
  dyadic (built_correct directComponents_valid) hn D

theorem generatedQFT_forward : Uniform parameters work generatedQFT :=
  (complete_printer directComponents_valid directComponents_print).1
theorem generatedQFT_inverse : Uniform parameters work (fun q => dagger (generatedQFT q)) :=
  (complete_printer directComponents_valid directComponents_print).2.1

/-- The degree and accuracy exponent are encoded by the binary request
    map.  The machine takes a second, independent argument for the
    precision of the individual matrix entries.  The accuracy, gate
    count and space bounds refer to the very same generated lists. -/
theorem lemma_A_7 :
    Fast (fun a : ℕ × ℕ => request a.1 a.2) ∧ Fast work ∧
    Uniform parameters work generatedQFT ∧
    Uniform parameters work (fun q => dagger (generatedQFT q)) ∧
    ∃ K : ℝ, 0 < K ∧ ∃ d : ℕ, ∀ (n : ℕ) (δ : ℝ), 2 ≤ n → 0 < δ → δ ≤ 1/2 →
      let i := request n (accuracy δ)
      (work i:ℝ) ≤ K * ((n:ℝ)*Real.log n + Real.log (n/δ)^d) ∧
      ((generatedQFT i).length:ℝ) ≤ K * (n:ℝ)^2 * Real.sqrt n * Real.log (n/δ)^d ∧
      ((dagger (generatedQFT i)).length:ℝ) ≤ K * (n:ℝ)^2 * Real.sqrt n * Real.log (n/δ)^d ∧
      SmallQFT.Action n (work i) (generatedQFT i) δ := by
  obtain ⟨K,hK,d,h⟩ := bounds (built_correct directComponents_valid)
  refine ⟨request_fast,work_fast,generatedQFT_forward,generatedQFT_inverse,K,hK,d,?_⟩
  intro n δ hn hd hu
  obtain ⟨hw,hg,ha⟩ := h n δ hn hd hu
  exact ⟨hw,hg,by rw [dagger_cost]; exact hg,ha⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Step
section

/-! # Coset conversion, deleting or reinserting the last image -/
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
open Tableaux (FourierLabel)
variable {K M : ℕ → ℕ} {down : Bool}

def cosetAdd (z : ℕ) (down : Bool) := if down then (fun _ : ℕ => z+1) else fixedWord z 1
def cosetFee (w : ℕ) := (1+7*w)+(sumFee w+4*w)
def cosetOut (n w : ℕ) := moved (n+(1+7*w)+sumFee w)
def cosetRows (n z w : ℕ) (down : Bool) (X Y : ℕ → ℕ) :=
  concatAt (1+7*w) (compareRows n X Y)
    (concatAt (sumFee w) (sumRows (n+(1+7*w)) X (cosetAdd z down))
      (moveRows (n+(1+7*w)+sumFee w) (n+7*w) X (sumWord (n+(1+7*w)))))

theorem cosetAdd_safe (hz : z+2 ≤ n) (w : ℕ) (down : Bool) : Accepts n w (cosetAdd z down) := by
  cases down
  · exact (fixedWord_safe z 1 w).weaken hz
  · exact fun _ _ => by change z+1 < n; omega

theorem cosetAdd_run (hz : FixedPair v z) (w : ℕ) (down : Bool) :
    Stores v (cosetAdd z down) (if down then (-1 : BitVec w) else 1) := by
  cases down
  · exact const_stores hz 1 w
  · intro j hj
    change v (z+1) = (-1#w).getLsbD j
    rw [hz.2,BitVec.neg_one_eq_allOnes,BitVec.getLsbD_allOnes,decide_eq_true hj]

theorem coset_safe (hz : z+2 ≤ n) (hx : Accepts n w X) (hy : Accepts n w Y) (down : Bool) :
    Live n (cosetFee w) (cosetRows n z w down X Y) :=
  concat_safe (compare_safe hx hy)
    (concat_safe (sum_safe (hx.weaken (Nat.le_add_right _ _))
      (cosetAdd_safe (hz.trans (Nat.le_add_right _ _)) _ down))
      (move_safe (hx.weaken (by omega)) (sum_before _ _) (by omega)))

theorem coset_before (n w : ℕ) : Accepts (n+cosetFee w) w (cosetOut n w) := by
  rw [cosetFee,← Nat.add_assoc,← Nat.add_assoc]
  exact moved_before _ _

theorem coset_run {x y : ℕ} (hz : FixedPair v z) (hx : Encodes v w X x) (hy : Encodes v w Y y)
    (h₁ : x < 2^w) (h₂ : y < 2^w) (h : Runs n (cosetFee w) (cosetRows n z w down X Y) v) :
    Stores v (cosetOut n w) (if x < y then BitVec.ofNat w x
      else BitVec.ofNat w x + (if down then -1 else 1)) := by
  have ha : Stores v X (BitVec.ofNat w x) := by
    rw [stores_nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h₁]
    exact hx
  obtain ⟨hf,hg⟩ := concat_run h
  obtain ⟨hu,ht⟩ := concat_run hg
  have hm := move_stores ht ha (sum_run ha (cosetAdd_run hz w down) hu)
  simp only [compare_result hf hx hy h₁ h₂,decide_eq_true_eq] at hm
  exact hm

theorem coset_lower (d : Digit k) (j : Fin k) (hkw : k < 2^w)
    (hz : FixedPair v z) (hx : Encodes v w X (d.succAbove j).val) (hy : Encodes v w Y d.val)
    (h : Runs n (cosetFee w) (cosetRows n z w true X Y) v) :
    Encodes v w (cosetOut n w) j.val := by
  have hs := coset_run hz hx hy (by omega) (by omega) h
  have he : (if (d.succAbove j).val < d.val then BitVec.ofNat w (d.succAbove j).val
      else BitVec.ofNat w (d.succAbove j).val + (if true then -1 else 1)) = BitVec.ofNat w j.val := by
    by_cases hj : j.castSucc < d
    · rw [Fin.succAbove_of_castSucc_lt _ _ hj,Fin.val_castSucc,if_pos (show j.val < d.val from hj)]
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hj),Fin.val_succ]
      change ¬ j.val < d.val at hj
      rw [if_neg (by omega),BitVec.ofNat_add]
      simp
  rw [he,stores_nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j.val < 2^w)] at hs
  exact hs

theorem coset_raise (d : Digit k) (j : Fin k) (hkw : k < 2^w)
    (hz : FixedPair v z) (hx : Encodes v w X j.val) (hy : Encodes v w Y d.val)
    (h : Runs n (cosetFee w) (cosetRows n z w false X Y) v) :
    Encodes v w (cosetOut n w) (d.succAbove j).val := by
  have hs := coset_run hz hx hy (by omega) (by omega) h
  have he : (if j.val < d.val then BitVec.ofNat w j.val
      else BitVec.ofNat w j.val + (if false then -1 else 1)) = BitVec.ofNat w (d.succAbove j).val := by
    by_cases hj : j.castSucc < d
    · rw [Fin.succAbove_of_castSucc_lt _ _ hj,Fin.val_castSucc,if_pos (show j.val < d.val from hj)]
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hj),Fin.val_succ,
        if_neg (show ¬j.val < d.val from hj),BitVec.ofNat_add]
      rfl
  rw [he,stores_nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (d.succAbove j).val < 2^w)] at hs
  exact hs

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Bank
section

/-! # Deleting one image from every remaining column in parallel -/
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
open Tableaux (FourierLabel)
variable {K M : ℕ → ℕ} {down : Bool}

def cosetBatch (w k : ℕ) := 2+cosetFee w*k
def cosetBank (n w : ℕ) (down : Bool) (b : ℕ) (Y : ℕ → ℕ) :=
  concatAt 2 firstPair (tile (cosetFee w) (fun i =>
    cosetRows (n+2+cosetFee w*i) n w down (wordAt b w i) Y))
def cosetTaps (n w : ℕ) := fun i => cosetOut (n+2+cosetFee w*i) w

theorem cosetBank_safe (hb : b+k*w ≤ n) (hy : Accepts (n+2) w Y) (down : Bool) :
    Live n (cosetBatch w k) (cosetBank n w down b Y) := by
  apply concat_safe (firstPair_safe n)
  apply tile_safe
  intro j hj
  exact coset_safe (by omega) (((wordAt_before b k w) j hj).weaken (by omega))
    (hy.weaken (by omega)) down

theorem cosetTaps_before (n w k : ℕ) : Available (n+cosetBatch w k) k w (cosetTaps n w) := by
  intro i hi
  apply (coset_before _ _).weaken
  have h := Nat.mul_le_mul_left (cosetFee w) hi
  rw [Nat.mul_succ] at h
  unfold cosetBatch
  omega

theorem cosetAdd_fast (hl : Fast l) (down : Bool) :
    TableBits (fun q => cosetAdd (l q) down) := by
  cases down
  · exact fixedWord_fast hl (fast_const 1)
  · exact fun {_} _ => nplus hl (fast_const 1)

theorem cosetFee_fast (hl : Fast l) : Fast (fun q => cosetFee (l q)) :=
  nplus (nplus (fast_const 1) (nprod (fast_const 7) hl))
    (nplus (sumFee_fast hl) (nprod (fast_const 4) hl))

theorem cosetOut_fast (hl : Fast l) (he : Fast e) : TableBits (fun q => cosetOut (l q) (e q)) :=
  fun {_} hi => moved_fast (nplus (nplus hl
    (nplus (fast_const 1) (nprod (fast_const 7) he))) (sumFee_fast he)) hi

theorem cosetRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e)
    (down : Bool) (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => cosetRows (l q) (f q) (e q) down (S q) (T q)) := by
  intro j hj
  have hd := nplus (fast_const 1) (nprod (fast_const 7) he)
  have hb := nplus hl hd
  apply concat_fast (f:=fun q => compareRows (l q) (S q) (T q)) hd
    (fun {_} hi => compare_fast hl hs ht hi) _ hj
  intro r hr
  exact concat_fast (sumFee_fast he) (sumRows_fast hb hs (cosetAdd_fast hf down))
    (g:=fun q => moveRows (l q+(1+7*e q)+sumFee (e q)) (l q+7*e q)
      (S q) (sumWord (l q+(1+7*e q))))
    (fun {_} hi => move_fast (nplus hb (sumFee_fast he)) (nplus hl (nprod (fast_const 7) he))
      hs (sumWord_fast hb) hi) hr

theorem cosetBank_fast (hl : Fast l) (he : Fast e) (down : Bool) (hf : Fast f)
    (ht : TableBits T) :
    TableRows (fun q => cosetBank (l q) (e q) down (f q) (T q)) := by
  intro j hj
  apply concat_fast (fast_const 2) firstPair_fast _ hj
  intro r hr
  apply tile_fast (f:=fun q j => cosetRows (l q+2+cosetFee (e q)*j) (l q) (e q) down
    (wordAt (f q) (e q) j) (T q)) (cosetFee_fast he) hr
  intro i j hi hj
  exact cosetRows_fast (nplus (nplus hl (fast_const 2)) (nprod (cosetFee_fast he) hi)) hl he
    down (wordAt_fast hf he hi) ht hj

theorem cosetTaps_fast (hl : Fast l) (he : Fast e) :
    BinaryBank (fun q => cosetTaps (l q) (e q)) :=
  fun {_} hi => cosetOut_fast
    (nplus (nplus hl (fast_const 2)) (nprod (cosetFee_fast he) hi)) he

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Image
section

/-! # Ordered image lists and the physical split register -/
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

open LabelConversion (Packed)

def imageStore (w : ℕ) (g : Perm k) : Packed k (BitVec w) :=
  ⟨fun i => BitVec.ofNat w (g i).val⟩
def imageBits (w : ℕ) (g : Perm k) : Bits (k*w) := code (imageStore w g)
def splitBits (w : ℕ) (g : Perm (k+1)) : Bits (registers k+k*w) :=
  join (off (Errors.removeDigit k g).1) (imageBits w (Errors.removeDigit k g).2)

theorem as_nat_tap {x : ℕ} :
    Reads v X (code (BitVec.ofNat w x)) ↔ Encodes v w X x := by
  rw [← stores_code]
  unfold Stores Encodes
  simp only [BitVec.getLsbD_ofNat]
  constructor <;> intro h i hi <;> simpa only [decide_eq_true hi,Bool.true_and] using h i hi

theorem imageRead {g : Perm k} (h : AtBits v b (imageBits w g)) (i : Fin k) :
    Encodes v w (wordAt b w i.val) (g i).val :=
  as_nat_tap.mp (reads_packed_at (x:=imageStore w g) h i)

theorem imageBuild {g : Perm k} {A : DataBank}
    (h : ∀ i : Fin k, Encodes v w (A i.val) (g i).val) :
    Reads v (interleave w A) (imageBits w g) :=
  reads_packed (x:=imageStore w g) (fun i => as_nat_tap.mpr (h i))

theorem coset_head_fit (k : ℕ) : k < 2^bits k :=
  Nat.le_pow_clog (by decide : 1<2) (k+1)
theorem grow_digit (d : Digit k) (hz : FixedPair v z) (hd : Encodes v (bits k) X d.val) :
    Encodes v w (zeroHigh z (bits k) X) d.val := by
  intro i hi
  rw [zeroHigh]
  split
  · exact hd i ‹_›
  · rename_i hh
    exact hz.1.trans (Nat.testBit_lt_two_pow
      (d.isLt.trans_le ((coset_head_fit k).trans_le
        (Nat.pow_le_pow_right (by decide) (le_of_not_gt hh))))).symm

theorem coset_width (h : bits k ≤ w) : k < 2^w :=
  (coset_head_fit k).trans_le (Nat.pow_le_pow_right (by decide) h)

def lastImage (k w : ℕ) := wordAt 0 w k
def splitRows (k w : ℕ) := cosetBank ((k+1)*w) w true 0 (lastImage k w)
def splitTaps (k w : ℕ) :=
  joinAt (registers k) (joinAt (bits k) (lastImage k w) (fun _ => (k+1)*w))
    (interleave w (cosetTaps ((k+1)*w) w))

theorem splitRows_safe (k w : ℕ) :
    Live ((k+1)*w) (cosetBatch w k) (splitRows k w) := by
  apply cosetBank_safe (by rw [Nat.zero_add,Nat.succ_mul]; omega) _ true
  exact ((wordAt_before 0 (k+1) w) k (Nat.lt_succ_self _)).weaken (by omega)

theorem splitTaps_before (h : bits k ≤ w) :
    Accepts ((k+1)*w+cosetBatch w k) (registers k+k*w) (splitTaps k w) := by
  refine join_safe (join_safe ?_ ?_) (interleave_safe (cosetTaps_before _ _ _))
  · intro i hi
    exact ((wordAt_before 0 (k+1) w) k (Nat.lt_succ_self _) i (hi.trans_le h)).trans_le
      (by omega)
  · exact fun _ _ => by unfold cosetBatch; omega

theorem splitRows_run {g : Perm (k+1)} (h : bits k ≤ w)
    (hx : AtBits v 0 (imageBits w g))
    (hr : Runs ((k+1)*w) (cosetBatch w k) (splitRows k w) v) :
    Reads v (splitTaps k w) (splitBits w g) := by
  obtain ⟨hf,hg⟩ := concat_run hr
  have hz := firstPair_run hf
  have hd : Encodes v w (lastImage k w) (Errors.removeDigit k g).1.val := by
    rw [(Errors.removeDigit_spec g).1]
    exact imageRead hx (Fin.last k)
  have he : Reads v (lastImage k w) (code (Errors.removeDigit k g).1) :=
    (reads_word (fin_numbered _)).mpr (fun i hi => hd i (hi.trans_le h))
  have hb : Reads v (fun _ => (k+1)*w) (code false) := fun _ => hz.1
  refine (he.paired hb).joined (imageBuild ?_)
  intro i
  have hy := imageRead hx i.castSucc
  rw [(Errors.removeDigit_spec g).2 i,← (Errors.removeDigit_spec g).1] at hy
  exact coset_lower _ _ (coset_width h) hz hy hd (tile_run hg _ i.isLt)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Join
section

/-! # Reconstructing each image from the last digit and the recursive permutation -/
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

def reinsert (k w : ℕ) := zeroHigh (registers k+k*w) (bits k) id
def restoreRows (k w : ℕ) :=
  cosetBank (registers k+k*w) w false (registers k) (reinsert k w)
def mergeTaps (k w : ℕ) :=
  interleave w (fun i => if i<k then cosetTaps (registers k+k*w) w i else reinsert k w)

theorem reinsert_before (k w : ℕ) : Accepts (registers k+k*w+2) w (reinsert k w) :=
  zeroHigh_safe (by omega) ((seq_safe (bits k)).weaken (by unfold registers; omega)) w

theorem restoreRows_safe (k w : ℕ) :
    Live (registers k+k*w) (cosetBatch w k) (restoreRows k w) :=
  cosetBank_safe le_rfl (reinsert_before k w) false

theorem mergeTaps_before (k w : ℕ) :
    Accepts (registers k+k*w+cosetBatch w k) ((k+1)*w) (mergeTaps k w) := by
  apply interleave_safe
  intro j hj
  dsimp only
  split
  · exact cosetTaps_before _ _ _ j ‹_›
  · exact (reinsert_before k w).weaken (by unfold cosetBatch; omega)

theorem restoreRows_run {g : Perm (k+1)} (h : bits k ≤ w)
    (hx : AtBits v 0 (splitBits w g))
    (hr : Runs (registers k+k*w) (cosetBatch w k) (restoreRows k w) v) :
    Reads v (mergeTaps k w) (imageBits w g) := by
  obtain ⟨hf,hg⟩ := concat_run hr
  have hz := firstPair_run hf
  obtain ⟨ha,hb⟩ := at_join.mp hx
  rw [Nat.zero_add] at hb
  have hd : Encodes v w (reinsert k w) (g (Fin.last k)).val := by
    rw [← (Errors.removeDigit_spec g).1]
    exact grow_digit _ hz ((reads_word (fin_numbered _)).mp (reads_seq (at_pair.mp ha).1))
  apply imageBuild
  intro i
  cases i using Fin.lastCases with
  | last =>
    simp only [Fin.val_last,Nat.lt_irrefl,if_false]
    exact hd
  | cast i =>
    simp only [Fin.val_castSucc,if_pos i.isLt]
    rw [(Errors.removeDigit_spec g).2 i]
    exact coset_raise _ _ (coset_width h) hz (imageRead hb i) hd (tile_run hg _ i.isLt)

theorem imageSpan_fast (hl : Fast l) (he : Fast e) : Fast (fun q => (l q+1)*e q) :=
  nprod (nplus hl (fast_const 1)) he
theorem splitSpan_fast (hl : Fast l) (he : Fast e) : Fast (fun q => registers (l q)+l q*e q) :=
  nplus (registers_fast.comp hl) (nprod hl he)
theorem cosetBatch_fast (hl : Fast l) (he : Fast e) : Fast (fun q => cosetBatch (e q) (l q)) :=
  nplus (fast_const 2) (nprod (cosetFee_fast he) hl)

theorem splitRows_fast (hl : Fast l) (he : Fast e) :
    TableRows (fun q => splitRows (l q) (e q)) :=
  cosetBank_fast (imageSpan_fast hl he) he true (fast_const 0) (wordAt_fast (fast_const 0) he hl)

theorem splitTaps_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => splitTaps (l q) (e q)) :=
  joinAt_fast (registers_fast.comp hl)
    (joinAt_fast (bits_small.binary.comp hl) (wordAt_fast (fast_const 0) he hl)
      (fixedTap_fast (imageSpan_fast hl he)))
    (interleave_fast he (cosetTaps_fast (imageSpan_fast hl he) he))

theorem reinsert_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => reinsert (l q) (e q)) :=
  zeroHigh_fast (splitSpan_fast hl he) (bits_small.binary.comp hl) (S:=fun _ => id) (fun {_} hi => hi)

theorem restoreRows_fast (hl : Fast l) (he : Fast e) :
    TableRows (fun q => restoreRows (l q) (e q)) :=
  cosetBank_fast (splitSpan_fast hl he) he false (registers_fast.comp hl) (reinsert_fast hl he)

theorem mergeTaps_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => mergeTaps (l q) (e q)) := by
  apply interleave_fast he
  intro i hi j hj
  simp only [ite_apply]
  exact A2TM.choose (p:=fun q => i q < l q) (nat_lt.comp (hi.pair hl))
    (cosetTaps_fast (splitSpan_fast hl he) he hi hj) (reinsert_fast hl he hj)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Bridge
section

/-! # A reusable reversible change of register from two directed wire tables -/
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

structure WireRule (n m t : ℕ) where
  rows : ℕ → Step
  taps : ℕ → ℕ
  live : Live n t rows
  before : Accepts (n+t) m taps

def WireRule.Maps (r : WireRule n m t) (x : Bits n) (y : Bits m) :=
  ∀ v, AtBits v 0 x → Runs n t r.rows v → Reads v r.taps y

def WireRule.Printed (r : ∀ q, WireRule (l q) (e q) (f q)) :=
  TableRows (fun z : ℕ => (r z.unpair.1).rows) ∧ TableBits (fun z : ℕ => (r z.unpair.1).taps)

theorem ruleWin (hn : 0<n) (hm : 0<m) (hw : n+m+t < N) :
    Windows N 0 n n m (n+m) t :=
  ⟨hm,.inl (by omega),by omega,le_rfl,hw,by omega⟩

def wireGate (r : WireRule n m t) (hn : 0<n) (hm : 0<m) (hw : n+m+t < N) :=
  windowEmit (ruleWin hn hm hw) r.live r.before

def wireBridge (r : WireRule n m t) (s : WireRule m n t) (hn : 0<n) (hm : 0<m)
    (hw : n+m+t < N) :=
  frontBridge (show n+m ≤ N by omega) (wireGate r hn hm hw)
    (wireGate s hm hn (by omega))

theorem wireBridge_fee (r : WireRule n m t) (s : WireRule m n t) (hn : 0<n) (hm : 0<m)
    (hw : n+m+t < N) :
    let C := wireBridge r s hn hm hw
    1 ≤ C.length ∧ C.length ≤ 24*t+n+2*m := by
  dsimp only [wireBridge,wireGate]
  rw [bridge_length _ hn]
  have hr := window_cost (ruleWin hn hm hw) r.live r.before
  have hs := window_cost (ruleWin hm hn (show m+n+t < N by omega)) s.live s.before
  omega

theorem wireBridge_run {x : Bits n} {y : Bits m} {r : WireRule n m t} {s : WireRule m n t}
    (hn : 0<n) (hm : 0<m) (hw : n+m+t < N) (ha : n ≤ N) (hb : m ≤ N)
    (hr : r.Maps x y) (hs : s.Maps y x) :
    run (wireBridge r s hn hm hw) (ReachPad ha (ket x)) = ReachPad hb (ket y) :=
  clean_bridge (show n+m ≤ N by omega) hn ha hb hw.le (by omega : m+n+t ≤ N)
    (window_transfer (ruleWin hn hm hw) r.live r.before hr)
    (window_transfer (ruleWin hm hn (show m+n+t < N by omega)) s.live s.before hs)

theorem wireGate_print {r : ∀ q, WireRule (l q) (e q) (f q)}
    (hl : Fast l) (he : Fast e) (hf : Fast f) (hg : Fast g) (hr : WireRule.Printed r)
    (hn : ∀ q, 0<l q) (hm : ∀ q, 0<e q) (hw : ∀ q, l q+e q+f q < g q) :
    Uniform parameters g (fun q => wireGate (r q) (hn q) (hm q) (hw q)) :=
  window_print (R:=fun q => (r q).rows) (O:=fun q => (r q).taps)
    hg (fast_const 0) hl hl he (nplus hl he) hf (hr.1 TMPair.unpair.snd)
    (hr.2 (min_binary TMPair.unpair.snd (nat_sub.comp ((he.comp TMPair.unpair.fst).pair (fast_const 1)))))
    (fun q => ruleWin (hn q) (hm q) (hw q)) (fun q => (r q).live) (fun q => (r q).before)

theorem wireBridge_print {r : ∀ q, WireRule (l q) (e q) (f q)}
    {s : ∀ q, WireRule (e q) (l q) (f q)}
    (hl : Fast l) (he : Fast e) (hf : Fast f) (hg : Fast g) (hr : WireRule.Printed r)
    (hs : WireRule.Printed s) (hn : ∀ q, 0<l q) (hm : ∀ q, 0<e q)
    (hw : ∀ q, l q+e q+f q < g q) :
    Uniform parameters g (fun q => wireBridge (r q) (s q) (hn q) (hm q) (hw q)) :=
  uniform_frontBridge hg hl he (fun q => by have := hw q; omega) hn
    (wireGate_print hl he hf hg hr hn hm hw)
    (wireGate_print he hl hf hg hs hm hn (fun q => by have := hw q; omega))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Circuit
section

/-! # A printed reversible row of the image-to-coset encoder -/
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

def takeLast (h : bits k ≤ w) : WireRule ((k+1)*w) (registers k+k*w) (cosetBatch w k) :=
  ⟨splitRows k w,splitTaps k w,splitRows_safe k w,splitTaps_before h⟩
def putLast (k w : ℕ) : WireRule (registers k+k*w) ((k+1)*w) (cosetBatch w k) :=
  ⟨restoreRows k w,mergeTaps k w,restoreRows_safe k w,mergeTaps_before k w⟩

def splitRoom (n : ℕ) :=
  (n+1)*bits n + (registers n+n*bits n) + cosetBatch (bits n) n + 1

theorem splitRoom_fast : Fast splitRoom :=
  nplus (nplus (nplus (imageSpan_fast fast_id bits_small.binary)
    (splitSpan_fast fast_id bits_small.binary))
      (cosetBatch_fast fast_id bits_small.binary)) (fast_const 1)

theorem split_mono (h : k ≤ n) : bits k ≤ bits n :=
  Nat.clog_mono_right 2 (Nat.succ_le_succ h)
theorem splitRoom_bound (h : k ≤ n) :
    (k+1)*bits n + (registers k+k*bits n) + cosetBatch (bits n) k < splitRoom n := by
  apply Nat.lt_succ_of_le
  have he : registers k ≤ registers n := Nat.succ_le_succ (split_mono h)
  unfold cosetBatch
  gcongr

theorem coset_input_pos (hn : 0<n) (k : ℕ) : 0 < (k+1)*bits n := by
  have he := coset_head_fit n
  have hp : 0 < bits n := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,pow_zero] at he
    omega
  exact Nat.mul_pos (Nat.succ_pos _) hp

theorem coset_output_pos (k w : ℕ) : 0 < registers k+k*w := by unfold registers; omega

def peelGate (hn : 0<n) (h : k ≤ n) :=
  wireBridge (takeLast (split_mono h)) (putLast k (bits n))
    (coset_input_pos hn _) (coset_output_pos _ _) (splitRoom_bound h)

theorem peelGate_run (hn : 0<n) (h : k ≤ n)
    (ha : (k+1)*bits n ≤ splitRoom n) (hb : registers k+k*bits n ≤ splitRoom n) (g : Perm (k+1)) :
    run (peelGate hn h) (ReachPad ha (ket (imageBits (bits n) g))) =
      ReachPad hb (ket (splitBits (bits n) g)) :=
  wireBridge_run (r:=takeLast (split_mono h)) (s:=putLast k (bits n)) _ _ _ ha hb
    (fun _ hx hr => splitRows_run (split_mono h) hx hr)
    (fun _ hx hr => restoreRows_run (split_mono h) hx hr)

theorem peelGate_fee (hn : 0<n) (h : k ≤ n) :
    1 ≤ (peelGate hn h).length ∧ (peelGate hn h).length ≤ SmallConvert.rowCost n := by
  have hh := wireBridge_fee (takeLast (split_mono h)) (putLast k (bits n))
    (coset_input_pos hn _) (coset_output_pos _ _) (splitRoom_bound h)
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hu := splitRoom_bound h
  have : 24*cosetBatch (bits n) k+(k+1)*bits n+2*(registers k+k*bits n) ≤
      24*splitRoom n := by omega
  refine this.trans ?_
  change 24*splitRoom n ≤ 100000*(n+1)*(bits n+1)^3
  unfold splitRoom cosetBatch cosetFee sumFee registers
  ring_nf
  omega

theorem peelGate_print (hl : Fast l) (he : Fast e) (hn : ∀ q, 0<l q) (h : ∀ q, e q ≤ l q) :
    Uniform parameters (fun q => splitRoom (l q)) (fun q => peelGate (hn q) (h q)) := by
  have hb := bits_small.binary.comp hl
  have hi := he.comp TMPair.unpair.fst
  have hj := hb.comp TMPair.unpair.fst
  exact wireBridge_print (r:=fun q => takeLast (split_mono (h q)))
    (s:=fun q => putLast (e q) (bits (l q)))
    (imageSpan_fast he hb) (splitSpan_fast he hb) (cosetBatch_fast he hb) (splitRoom_fast.comp hl)
    ⟨splitRows_fast hi hj,splitTaps_fast hi hj⟩ ⟨restoreRows_fast hi hj,mergeTaps_fast hi hj⟩
    (fun q => coset_input_pos (hn q) _) (fun _ => coset_output_pos _ _)
    (fun q => splitRoom_bound (h q))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Pad
section

/-! # Padded lists, left-to-right concatenation and passive digits -/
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

open ShuffleLift (slot slot_run slot_ket)
open GridFlagAux Control

def basisPad (N : ℕ) (x : Bits n) := ket (Reach.zeroFill N x)

theorem basisPad_eq (h : n≤N) (x : Bits n) : basisPad N x = ReachPad h (ket x) :=
  (ReachPad_ket h x).symm

theorem basisPad_read {x : Bits n} {y : Bits m}
    (h : n=m) (e : AtBits (observe x) 0 y) (N : ℕ) : basisPad N x = basisPad N y := by
  subst m
  rw [read_ext e]

theorem basisPad_assoc (x : Bits n) (y : Bits m) (z : Bits k) (N : ℕ) :
    basisPad N (join (join x y) z) = basisPad N (join x (join y z)) := by
  apply basisPad_read (Nat.add_assoc n m k)
  have hh := read_all (join (join x y) z)
  simp only [at_join,Nat.zero_add] at hh ⊢
  exact ⟨hh.1.1,hh.1.2,hh.2⟩

theorem basisPad_empty (x : Bits n) (N : ℕ) :
    basisPad N (join (zeros 0) x) = basisPad N x := by
  apply basisPad_read (Nat.zero_add n)
  exact (at_join.mp (read_all (join (zeros 0) x))).2

theorem basisPad_trailing (x : Bits n) (m N : ℕ) :
    basisPad N (join x (zeros m)) = basisPad N x := by
  apply congrArg ket
  funext i
  by_cases hi : i.val < n
  · rw [Reach.zeroFill,dif_pos (by omega),Reach.zeroFill,dif_pos hi]
    exact NandCompiler.join_left _ _ ⟨_,hi⟩
  · rw [Reach.zeroFill,Reach.zeroFill,dif_neg hi]
    split
    · rename_i hj
      let j : Fin m := ⟨i.val-n,by omega⟩
      have he : (⟨i.val,hj⟩ : Fin (n+m)) = NandCompiler.right n m j :=
        Fin.ext (by change i.val=n+(i.val-n); omega)
      rw [he,NandCompiler.join_right]
      rfl
    · rfl

theorem carryWiden_run (c : Circuit k) (h : t+k ≤ N)
    (x : Bits n) (y : Bits m) (z : Bits t) (ha : n ≤ k) (hb : m ≤ k)
    (hc : run c (ReachPad ha (ket x)) = ReachPad hb (ket y)) :
    run (widen h (SchurControl.carry t c)) (basisPad N (join z x)) = basisPad N (join z y) := by
  have hl : ∀ (s : ℕ) (a : Bits s),
      slot (turn (flat t s)) z (ket a) = ket (join z a) := by
    intro s a
    rw [slot_ket,pack_turn]
    rfl
  rw [basisPad_eq ((Nat.add_le_add_left ha t).trans h),
    basisPad_eq ((Nat.add_le_add_left hb t).trans h),
    ← ReachPad_comp (Nat.add_le_add_left ha t) h,← ReachPad_comp (Nat.add_le_add_left hb t) h,
    widen_run,← hl,← hl,Reach.pad_front ha,Reach.pad_front hb,SchurControl.carry,
    slot_run,hc]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Chain
section

/-! # One ascending stream for all inverse coset conversions -/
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

open SmallDigits (size digits)
open SchurControl (carry)
variable {q j : ℕ}

def peelRoom (q : ℕ) := SmallDigits.size (degree q)+splitRoom (degree q)

theorem peelRoom_fast : Fast peelRoom :=
  nplus (size_fast.comp degree_fast) (splitRoom_fast.comp degree_fast)
theorem peelFits (q j : ℕ) : offset q j+splitRoom (degree q) ≤ peelRoom q :=
  Nat.add_le_add_right (Nat.sub_le _ _) _

theorem deg_pos (q : ℕ) : 0 < degree q := (by have := degree_ge q; omega)
theorem lev_le (q j : ℕ) : level q j ≤ degree q :=
  Nat.le_of_succ_le (level_lt _ _)

def unpeel (q j : ℕ) := widen (peelFits q j)
  (carry (offset q j) (dagger (peelGate (deg_pos q) (lev_le q j))))

def peel (q : ℕ) := dagger (rowRange (unpeel q) (count q))

theorem unpeel_fee (q j : ℕ) :
    1 ≤ (unpeel q j).length ∧ (unpeel q j).length ≤ SmallConvert.rowCost (degree q) := by
  rw [unpeel,widen_length,SchurControl.length,dagger_cost]
  exact peelGate_fee _ _

theorem peel_fee (q : ℕ) : (peel q).length ≤ degree q*SmallConvert.rowCost (degree q) := by
  rw [peel,dagger_cost]
  exact (rowRange_fee (U:=unpeel q) (k:=count q) (fun j => (unpeel_fee q j.val).2) _ le_rfl).trans
    (Nat.mul_le_mul_right _ (show count q ≤ degree q from Nat.le_succ _))

theorem peel_print : Uniform parameters peelRoom peel := by
  apply TMAdjoint.uniform_dagger (C:=rows unpeel count)
  apply uniform_range _ peelRoom_fast count_fast
  · exact fun q => row_length_lower _ (fun j => (unpeel_fee q j).1) _
  · have hu := peelGate_print (degree_fast.comp TMPair.unpair.fst) level_fast
      (fun z => deg_pos z.unpair.1) (fun z => lev_le z.unpair.1 z.unpair.2)
    exact widen_uniform (carry_uniform (TMAdjoint.uniform_dagger hu) offset_fast)
      (peelRoom_fast.comp TMPair.unpair.fst) (fun z => peelFits z.unpair.1 z.unpair.2)

theorem unpeel_row (q j : ℕ) (z : Bits t) (ht : t=offset q j) (g : Perm (level q j+1)) :
    run (unpeel q j) (basisPad (peelRoom q) (join z (splitBits (bits (degree q)) g))) =
      basisPad (peelRoom q) (join z (imageBits (bits (degree q)) g)) := by
  subst t
  have he := splitRoom_bound (lev_le q j)
  exact carryWiden_run _ (peelFits q j) _ _ z (by omega) (by omega)
    (undo_action (peelGate_run (deg_pos q) (lev_le q j) _ _ g))

theorem unpeel_at (hj : j < count q) (z : Bits t) (ht : t=offset q j) (g : Perm (j+2)) :
    run (unpeel q j) (basisPad (peelRoom q) (join z (splitBits (bits (degree q)) g))) =
      basisPad (peelRoom q) (join z (imageBits (bits (degree q)) g)) := by
  have hu := unpeel_row q j z ht
  rw [level_eq hj] at hu
  exact hu g

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Coset Action
section

/-! # The generated list implements the recursive coset code on every permutation -/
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

open SmallDigits (digits)
open SchurControl (carry)
variable {q j : ℕ}

theorem singleImage (w : ℕ) (g : Perm 1) : imageBits w g = zeros (1*w) := by
  funext i
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin 1 × Fin w ≃ Fin _).surjective i
  refine (SchurCode.pack_bit (fun i => code ((imageStore w g).data i)) i j).trans ?_
  change (BitVec.ofNat w (g i).val).getLsbD j.val = false
  simp

theorem coset_size_mono (hk : 1≤k) (h : k≤n) : SmallDigits.size k ≤ SmallDigits.size n := by
  induction n,h using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    cases i with
    | zero => omega
    | succ j => rw [SmallDigits.size]; exact ih.trans (Nat.le_add_left _ _)

theorem unpeel_range (hj : j ≤ count q) (z : Bits t) (ht : t=prewidth (degree q) (j+1))
    (g : Perm (j+1)) :
    run (rowRange (unpeel q) j) (basisPad (peelRoom q) (join z (digits (j+1) g))) =
      basisPad (peelRoom q) (join z (imageBits (bits (degree q)) g)) := by
  induction j generalizing t with
  | zero =>
    rw [singleImage,basisPad_trailing]
    exact basisPad_trailing z 0 _
  | succ j ih =>
    have hk : j+2 ≤ degree q := Nat.succ_le_succ hj
    have hsz := coset_size_mono (Nat.succ_pos _) hk
    have ha : t = offset q j := by
      rw [offset,level_eq hj]
      exact ht
    have hb : t+registers (j+1) = prewidth (degree q) (j+1) := by
      unfold prewidth at ht ⊢
      rw [SmallDigits.size] at ht hsz
      omega
    let d := off (Errors.removeDigit (j+1) g).1
    let f := (Errors.removeDigit (j+1) g).2
    have hu := ih (by omega) (join z d) hb f
    rw [basisPad_assoc,basisPad_assoc] at hu
    rw [rowRange,List.range_succ,List.flatMap_append,List.flatMap_singleton,run_append]
    change run (unpeel q j) (run (rowRange (unpeel q) j)
      (basisPad (peelRoom q) (join z (join d (digits (j+1) f))))) = _
    rw [hu]
    exact unpeel_at hj z ha g

theorem peel_run (q : ℕ) (g : Perm (degree q)) :
    run (peel q) (basisPad (peelRoom q) (imageBits (bits (degree q)) g)) =
      basisPad (peelRoom q) (digits (degree q) g) := by
  have h := unpeel_range (q:=q) le_rfl (zeros 0)
    (show 0=prewidth (degree q) (count q+1) from (Nat.sub_self _).symm) g
  rw [basisPad_empty,basisPad_empty] at h
  exact undo_action h

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Frame Wire
section

/-! # Addressing the common image and tableau records at arbitrary capacity -/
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

def recordFrame (h : k≤n) (p : Fin k → Fin 4 → Fin k) : FourierCode.Frame n :=
  ⟨⟨k,Nat.lt_succ_of_le h⟩,p⟩
def records (h : k≤n) (p : Fin k → Fin 4 → Fin k) : Bits (W n) :=
  FourierCode.pack n _ (fields (recordFrame h p))
def portField (n i j : ℕ) := wordAt 0 (bits n) (j+4*i+1)

theorem record_bit (h : k≤n) (p : Fin k → Fin 4 → Fin k)
    (i : Fin (n*4+1)) (j : Fin (bits n)) :
    records h p (finProdFinEquiv (i,j)) = (fields (recordFrame h p) i).val.testBit j.val := by
  apply FourierCode.at_bit
  change j.val+bits n*i.val = j.val+i.val*bits n
  rw [Nat.mul_comm]

theorem portField_safe {i₀ j₀ : ℕ} (hi : i₀<n) (hj : j₀<4) (h : w ≤ bits n) :
    Accepts (W n) w (portField n i₀ j₀) := by
  intro a ha
  exact ((wordAt_before 0 (n*4+1) (bits n)) (j₀+4*i₀+1) (by omega) _ (ha.trans_le h)).trans_le
    (by rw [Nat.zero_add]; exact le_rfl)

theorem portField_read {p : Fin k → Fin 4 → Fin k} {h : k≤n} (hw : w ≤ bits n)
    (hx : AtBits v 0 (records h p)) (i : Fin k) (j : Fin 4) :
    Encodes v w (portField n i.val j.val) (p i j).val := by
  intro l hl
  let a := Fin.castLE h i
  let b := (finProdFinEquiv (a,j)).succ
  have he := (hx (finProdFinEquiv (b,⟨l,hl.trans_le hw⟩))).trans
    (record_bit h p b ⟨l,hl.trans_le hw⟩)
  have hy : (fields (recordFrame h p) b).val = (p i j).val :=
    FourierCode.record (recordFrame h p) a j i.isLt
  rw [hy] at he
  change v (0+(l+bits n*(j.val+4*i.val+1))) = _ at he
  rw [Nat.add_comm l,← Nat.add_assoc] at he
  exact he

theorem portField_fast (hl : Fast l) (he : Fast e) (hf : Fast f) :
    TableBits (fun q => portField (l q) (e q) (f q)) :=
  wordAt_fast (fast_const 0) (bits_small.binary.comp hl)
    (nplus (nplus hf (nprod (fast_const 4) he)) (fast_const 1))

theorem recordSize_fast : Fast W :=
  nprod (nplus (nprod fast_id (fast_const 4)) (fast_const 1)) bits_small.binary

theorem records_read {p : Fin k → Fin 4 → Fin k} {h : k≤n} {A : DataBank}
    (ha : ∀ i : Fin (n*4+1), Encodes v (bits n) (A i.val) (fields (recordFrame h p) i).val) :
    Reads v (interleave (bits n) A) (records h p) := by
  intro i
  obtain ⟨⟨j,l⟩,rfl⟩ := (finProdFinEquiv : Fin (n*4+1) × Fin (bits n) ≃ Fin _).surjective i
  refine Eq.trans ?_ (record_bit h p j l).symm
  change v (interleave (bits n) A (l.val+bits n*j.val)) = _
  rw [Nat.add_comm,interleave_position _ _ _ l.isLt]
  exact ha j _ l.isLt

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Frame Write
section

/-! # Printing a padded packet from its length and four component vectors -/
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

def recordSlot (k z : ℕ) (D : ℕ → ℕ → ℕ → ℕ) (a : ℕ) :=
  if a=0 then fixedWord z k
  else if (a-1)/4 < k then D ((a-1)/4) ((a-1)%4) else fixedWord z 0

def recordTaps (n k z : ℕ) (D : ℕ → ℕ → ℕ → ℕ) :=
  interleave (bits n) (recordSlot k z D)

theorem recordTaps_safe (hd : ∀ i < k, ∀ j < 4, Accepts (z+2) (bits n) (D i j)) :
    Accepts (z+2) (W n) (recordTaps n k z D) := by
  apply interleave_safe (k:=n*4+1)
  intro i hi
  unfold recordSlot
  split
  · exact fixedWord_safe _ _ _
  · split
    · exact hd _ ‹_› _ (Nat.mod_lt _ (by decide))
    · exact fixedWord_safe _ _ _

theorem recordSlot_succ (k z : ℕ) (D : ℕ → ℕ → ℕ → ℕ) (i : Fin n) (j : Fin 4) :
    recordSlot k z D (finProdFinEquiv (i,j)).succ.val =
      if i.val < k then D i.val j.val else fixedWord z 0 := by
  change recordSlot k z D (j.val+4*i.val+1) = _
  rw [recordSlot,if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,
    Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt j.isLt,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]

theorem recordTaps_run {p : Fin k → Fin 4 → Fin k} (h : k≤n) (hz : FixedPair v z)
    (hd : ∀ i : Fin k, ∀ j : Fin 4, Encodes v (bits n) (D i.val j.val) (p i j).val) :
    Reads v (recordTaps n k z D) (records h p) := by
  apply records_read
  intro a
  cases a using Fin.cases with
  | zero => exact fixedWord_run hz k _
  | succ a =>
    obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin 4 ≃ Fin _).surjective a
    rw [recordSlot_succ]
    by_cases hi : i.val < k
    · rw [if_pos hi,FourierCode.record (recordFrame h p) i j hi]
      exact hd ⟨i.val,hi⟩ j
    · rw [if_neg hi,FourierCode.padding (recordFrame h p) i j (le_of_not_gt hi)]
      exact fixedWord_run hz 0 _

theorem recordTaps_fast {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hl : Fast l) (he : Fast e) (hf : Fast f)
    (ha : ∀ {i j : ℕ → ℕ}, Fast i → Fast j → TableBits (fun q => A q (i q) (j q))) :
    TableBits (fun q => recordTaps (l q) (e q) (f q) (A q)) := by
  apply interleave_fast (bits_small.binary.comp hl)
  intro i hi j hj
  simp only [recordSlot,ite_apply]
  have h₀ := nat_sub.comp (hi.pair (fast_const 1))
  have hd := TMDiv.nat_div.comp (h₀.pair (fast_const 4))
  have hm := TMDiv.nat_mod.comp (h₀.pair (fast_const 4))
  exact A2TM.choose (p:=fun q => i q = 0) (nat_eq.comp (hi.pair (fast_const 0)))
    (fixedWord_fast hf he hj)
    (A2TM.choose (p:=fun q => (i q - 1)/4 < e q) (nat_lt.comp (hd.pair he))
      (ha hd hm hj) (fixedWord_fast hf (fast_const 0) hj))

theorem zeroHigh_nat {x : ℕ} (hx : x < 2^w) (hz : FixedPair v z) (h : Encodes v w X x) (d : ℕ) :
    Encodes v d (zeroHigh z w X) x := by
  intro j hj
  rw [zeroHigh]
  split
  · exact h _ ‹_›
  · rename_i hh
    exact hz.1.trans (Nat.testBit_lt_two_pow
      (hx.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hh)))).symm

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Window Walk
section

/-! A segmented affine sweep. A cut selects the current seed word;
otherwise the previous inclusive value is inherited. A single input bit
is then added without overflow. Both exclusive and inclusive prefixes
remain addressable, including when the first or last segment is a singleton. -/
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.InteractionLayerWindow
open SmallUniform EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_sub)

def walkStep (w : ℕ) := 4*w + sumFee w
def walkCount (m w : ℕ) := walkStep w * m
def walkBase (n w i : ℕ) := n + walkStep w*i
def excl (n w i : ℕ) := moved (walkBase n w i)
def incl (n w i : ℕ) := sumWord (walkBase n w i + 4*w)
def prev (n z w i : ℕ) := if i=0 then fixedWord z 0 else incl n w (i-1)
def stepBit (z b : ℕ) := zeroHigh z 1 (fun _ => b)
def walkRows (n z w : ℕ) (C B : ℕ → ℕ) (S : DataBank) :=
  tile (walkStep w) (fun i =>
    concatAt (4*w) (moveRows (walkBase n w i) (C i) (S i) (prev n z w i))
      (sumRows (walkBase n w i + 4*w) (excl n w i) (stepBit z (B i))))

section
variable {n z w m b i x y : ℕ} {C B X Y : ℕ → ℕ} {S : DataBank} {v : ℕ → Bool}

theorem stepBit_run (hz : FixedPair v z) (b w : ℕ) :
    Encodes v w (stepBit z b) (if v b then 1 else 0) := by
  apply zeroHigh_nat (w:=1) (by split <;> decide) hz
  intro i hi
  rw [show i=0 by omega]
  cases v b <;> simp

theorem walk_add (hx : Encodes v w X x) (hy : Encodes v w Y y) (h : x+y < 2^w)
    (hr : Runs n (sumFee w) (sumRows n X Y) v) :
    Encodes v w (sumWord n) (x+y) := by
  have ha : Stores v X (BitVec.ofNat w x) := by
    rw [stores_nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact hx
  have hb : Stores v Y (BitVec.ofNat w y) := by
    rw [stores_nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact hy
  have hs := stores_nat.mp (sum_run ha hb hr)
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show x < 2^w by omega), Nat.mod_eq_of_lt (show y < 2^w by omega),
    Nat.mod_eq_of_lt h] at hs
  exact hs

theorem walk_next (n w i : ℕ) : walkBase n w (i+1) = walkBase n w i + walkStep w := by
  rw [walkBase, Nat.mul_succ, ← Nat.add_assoc]
  rfl

theorem incl_next (n w i : ℕ) :
    Accepts (walkBase n w (i+1)) w (incl n w i) := by
  rw [walk_next,walkStep,← Nat.add_assoc]
  exact sum_before _ _

theorem prev_before (hz : z+2 ≤ n) (w i : ℕ) :
    Accepts (walkBase n w i) w (prev n z w i) := by
  cases i with
  | zero =>
    rw [prev, if_pos rfl]
    exact (fixedWord_safe _ _ _).weaken (hz.trans (Nat.le_add_right _ _))
  | succ i =>
    rw [prev,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
    exact incl_next _ _ _

theorem walk_before (n m w : ℕ) :
    Available (n+walkCount m w) m w (excl n w) ∧
    Available (n+walkCount m w) m w (incl n w) := by
  have ht (i : ℕ) (hi : i < m) : walkBase n w (i+1) ≤ n+walkCount m w :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _
  constructor
  · intro i hi
    apply (moved_before (walkBase n w i) w).weaken
    refine le_trans ?_ (ht _ hi)
    rw [walk_next, walkStep]
    omega
  · exact fun i hi => (incl_next _ _ _).weaken (ht i hi)

theorem walk_safe (hz : z+2 ≤ n) (hc : ∀ i<m, C i < n) (hb : ∀ i<m, B i < n)
    (hs : Available n m w S) : Live n (walkCount m w) (walkRows n z w C B S) := by
  apply tile_safe
  intro i hi
  have ha : n ≤ walkBase n w i := Nat.le_add_right _ _
  exact concat_safe (move_safe ((hs i hi).weaken ha) (prev_before hz w i) ((hc i hi).trans_le ha))
    (sum_safe (moved_before _ _) (zeroHigh_safe (by omega) (w:=1)
      (fun _ _ => ((hb i hi).trans_le ha).trans_le (Nat.le_add_right _ _)) w))

theorem walk_run (hz : FixedPair v z) (hr : Runs n (walkCount m w) (walkRows n z w C B S) v)
    (s p t : Fin m → ℕ) (hs : ∀ i : Fin m, Encodes v w (S i.val) (s i))
    (ha : ∀ i : Fin m, t i = p i + (if v (B i.val) then 1 else 0))
    (ht : ∀ i, t i < 2^w) (hc : v (C 0) = true)
    (h₀ : ∀ i : Fin m, i.val = 0 → p i = s i)
    (hn : ∀ i j : Fin m, i.val+1 = j.val → p j = if v (C j.val) then s j else t i)
    (i : Fin m) :
    Encodes v w (excl n w i.val) (p i) ∧ Encodes v w (incl n w i.val) (t i) := by
  have step (j : Fin m) (x : ℕ) (hx : Encodes v w (prev n z w j.val) x)
      (hp : p j = if v (C j.val) then s j else x) :
      Encodes v w (excl n w j.val) (p j) ∧ Encodes v w (incl n w j.val) (t j) := by
    obtain ⟨hm,hu⟩ := concat_run (tile_run hr j.val j.isLt)
    have he : Encodes v w (excl n w j.val) (p j) := by
      rw [hp]
      exact move_result hm (hs j) hx
    refine ⟨he,?_⟩
    rw [ha j]
    exact walk_add he (stepBit_run hz _ _) ((ha j).symm.trans_lt (ht j)) hu
  rcases i with ⟨i,hi⟩
  induction i with
  | zero =>
    apply step _ 0
    · rw [prev,if_pos rfl]
      exact fixedWord_run hz _ _
    · rw [h₀ _ rfl, hc, if_pos rfl]
  | succ i ih =>
    let j : Fin m := ⟨i,by omega⟩
    refine step ⟨i+1,hi⟩ (t j) ?_ (hn j _ rfl)
    change Encodes v w (prev n z w (i+1)) (t j)
    rw [prev,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
    exact (ih j.isLt).2

end

section
variable {n z m w i b : ℕ → ℕ} {C B : ℕ → ℕ → ℕ} {S : ℕ → DataBank}

theorem walkStep_fast (hw : Fast w) : Fast (fun q => walkStep (w q)) :=
  nplus (nprod (fast_const 4) hw) (sumFee_fast hw)
theorem walkCount_fast (hm : Fast m) (hw : Fast w) :
    Fast (fun q => walkCount (m q) (w q)) := nprod (walkStep_fast hw) hm
theorem walkBase_fast (hn : Fast n) (hw : Fast w) (hi : Fast i) :
    Fast (fun q => walkBase (n q) (w q) (i q)) :=
  nplus hn (nprod (walkStep_fast hw) hi)
theorem excl_fast (hn : Fast n) (hw : Fast w) : BinaryBank (fun q => excl (n q) (w q)) :=
  fun {_} hi {_} hj => moved_fast (walkBase_fast hn hw hi) hj
theorem incl_fast (hn : Fast n) (hw : Fast w) : BinaryBank (fun q => incl (n q) (w q)) :=
  fun {_} hi => sumWord_fast (nplus (walkBase_fast hn hw hi) (nprod (fast_const 4) hw))
theorem prev_fast (hn : Fast n) (hz : Fast z) (hw : Fast w) (hi : Fast i) :
    TableBits (fun q => prev (n q) (z q) (w q) (i q)) := by
  intro j hj
  simp only [prev,ite_apply]
  exact fast_if_eq (z:=0) hi (fixedWord_fast hz (fast_const 0) hj)
    (incl_fast hn hw (nat_sub.comp (hi.pair (fast_const 1))) hj)
theorem stepBit_fast (hz : Fast z) (hb : Fast b) :
    TableBits (fun q => stepBit (z q) (b q)) :=
  zeroHigh_fast hz (fast_const 1) (fun {_} _ => hb)
theorem walkRows_fast (hn : Fast n) (hz : Fast z) (hw : Fast w)
    (hc : TableBits C) (hb : TableBits B) (hs : BinaryBank S) :
    TableRows (fun q => walkRows (n q) (z q) (w q) (C q) (B q) (S q)) := by
  intro i hi
  apply tile_fast (walkStep_fast hw) hi
  intro j r hj hr
  have ha := walkBase_fast hn hw hj
  exact concat_fast (nprod (fast_const 4) hw)
    (move_fast ha (hc hj) (hs hj) (prev_fast hn hz hw hj))
    (sumRows_fast (nplus ha (nprod (fast_const 4) hw)) (excl_fast hn hw hj)
      (stepBit_fast hz (hb hj))) hr

end
end FourierSchur.InteractionLayerWindow

end
end

-- Small Uniform Chronology Frame Input
section

/-! # Binary generation and exact conversion of the padded image-list register -/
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

def tapRule (h : Accepts (n+2) m X) : WireRule n m 2 :=
  ⟨firstPair,X,firstPair_safe _,h⟩

theorem tapRule_print {A : ℕ → ℕ → ℕ} (h : ∀ q, Accepts (l q+2) (e q) (A q))
    (ha : TableBits (fun z : ℕ => A z.unpair.1)) :
    WireRule.Printed (fun q => tapRule (h q)) := ⟨firstPair_fast,ha⟩

def imageCols (g : Perm k) (i : Fin k) (j : Fin 4) :=
  if j=0 then g i else ⟨0,Nat.zero_lt_of_lt i.isLt⟩
def readImages (n k : ℕ) := interleave (bits k) (fun i => portField n i 0)
def emitImage (k i j : ℕ) := if j=0 then
  zeroHigh (k*bits k) (bits k) (wordAt 0 (bits k) i) else fixedWord (k*bits k) 0
def emitImages (n k : ℕ) := recordTaps n k (k*bits k) (emitImage k)

theorem readImages_safe (h : k≤n) : Accepts (W n+2) (k*bits k) (readImages n k) := by
  apply interleave_safe
  intro i hi
  exact (portField_safe (hi.trans_le h) (by decide : 0<4) (split_mono h)).weaken (Nat.le_add_right _ _)

theorem emitImages_safe (n k : ℕ) : Accepts (k*bits k+2) (W n) (emitImages n k) := by
  apply recordTaps_safe
  intro i hi j hj
  unfold emitImage
  split
  · exact zeroHigh_safe (by omega)
      (((wordAt_before 0 k (bits k)) i hi).weaken (by omega)) _
  · exact fixedWord_safe _ _ _

theorem readImages_run (h : k≤n) (g : Perm k) :
    (tapRule (readImages_safe h)).Maps (records h (imageCols g)) (imageBits (bits k) g) := by
  intro v hx _
  change Reads v (readImages n k) _
  apply imageBuild
  intro i
  exact portField_read (split_mono h) hx i 0

theorem emitImages_run (h : k≤n) (g : Perm k) :
    (tapRule (emitImages_safe n k)).Maps (imageBits (bits k) g) (records h (imageCols g)) := by
  intro v hx hr
  have hz := firstPair_run hr
  apply recordTaps_run h hz
  intro i j
  by_cases hj : j=0
  · subst j
    exact grow_digit (g i).castSucc hz (imageRead hx i)
  · have he : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp only [emitImage,imageCols,if_neg he,if_neg hj]
    exact fixedWord_run hz 0 _

theorem imageSize_fast : Fast (fun k => k*bits k) := nprod fast_id bits_small.binary

theorem readImages_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => readImages (l q) (e q)) :=
  interleave_fast (bits_small.binary.comp he) (B:=fun q i => portField (l q) i 0)
    (fun {_} hi => portField_fast hl hi (fast_const 0))

theorem emitImages_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => emitImages (l q) (e q)) := by
  have hs := imageSize_fast.comp he
  have hb := bits_small.binary.comp he
  apply recordTaps_fast hl he hs
  intro i j hi hj b hb'
  simp only [emitImage,ite_apply]
  exact A2TM.choose (p:=fun q => j q = 0) (nat_eq.comp (hj.pair (fast_const 0)))
    (zeroHigh_fast hs hb (wordAt_fast (fast_const 0) hb hi) hb')
    (fixedWord_fast hs (fast_const 0) hb')

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Window Tally
section

/-! Prefix counts and group leaders for the actual stable permutation.
The second sweep reads the inclusive counts in reverse order and
broadcasts the final count of each equal-key segment to every member. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.InteractionLayerWindow
open SmallUniform A2TM EffectiveLibraryBits
open QueryScan (bits Input here perm pair before through freq)
open EffectiveLibraryBinary (nat_sub)

def reverseWords (m : ℕ) (Y : DataBank) : DataBank := fun i => Y (m-1-i)
def widenIndex (z m : ℕ) (J : DataBank) : DataBank :=
  fun i => zeroHigh z (SmallValid.bits (m+1)) (J i)

def namesRows (n z m : ℕ) (C : ℕ → ℕ) (J : DataBank) :=
  walkRows n z (bits m) C (fun _ => z) (widenIndex z m J)

def tallyCount (m : ℕ) := walkCount m (bits m) + walkCount m (bits m)
def tallyRows (n z m : ℕ) (C D B : ℕ → ℕ) :=
  concatAt (walkCount m (bits m)) (walkRows n z (bits m) C B (fun _ => fixedWord z 0))
    (walkRows (n+walkCount m (bits m)) z (bits m) D (fun _ => z)
      (reverseWords m (incl n (bits m))))
def totals (n m : ℕ) := reverseWords m (excl (n+walkCount m (bits m)) (bits m))

section
variable {n z m w a : ℕ} {C D B : ℕ → ℕ} {J Y : DataBank} {v : ℕ → Bool}

theorem reverseWords_safe (hy : Available n m w Y) : Available n m w (reverseWords m Y) :=
  fun i hi => hy (m-1-i) (by omega)

theorem reverseWords_at (Y : DataBank) (i : Fin m) :
    reverseWords m Y i.val = Y i.rev.val := by
  rw [reverseWords,show m-1-i.val = i.rev.val by rw [Fin.val_rev]; omega]

theorem names_safe (hz : z+2 ≤ n) (hc : ∀ i<m, C i < n)
    (hj : Available n m (SmallValid.bits (m+1)) J) :
    Live n (walkCount m (bits m)) (namesRows n z m C J) :=
  walk_safe hz hc (fun _ _ => (show z < n by omega))
    (fun i hi => zeroHigh_safe (by omega) (hj i hi) _)

theorem tally_safe (hz : z+2 ≤ n) (hc : ∀ i<m, C i < n) (hd : ∀ i<m, D i < n)
    (hb : ∀ i<m, B i < n) : Live n (tallyCount m) (tallyRows n z m C D B) := by
  have ha := Nat.le_add_right n (walkCount m (bits m))
  exact concat_safe (walk_safe hz hc hb (fun _ _ => (fixedWord_safe z 0 _).weaken hz))
    (walk_safe (hz.trans ha) (fun i hi => (hd i hi).trans_le ha)
      (fun _ _ => (show z < n by omega).trans_le ha)
      (reverseWords_safe (walk_before n m (bits m)).2))

theorem tally_before (n m : ℕ) :
    Available (n+tallyCount m) m (bits m) (excl n (bits m)) ∧
    Available (n+tallyCount m) m (bits m) (totals n m) := by
  rw [tallyCount, ← Nat.add_assoc]
  exact ⟨fun i hi => ((walk_before n m (bits m)).1 i hi).weaken (Nat.le_add_right _ _),
    reverseWords_safe (walk_before (n+walkCount m (bits m)) m (bits m)).1⟩

theorem tally_fits {t : ℕ} (ht : t ≤ m) : t < 2^bits m :=
  (show t < 2*m+1 by omega).trans_le (Nat.le_pow_clog (by decide) _)

theorem names_run (q : Input m a) (hz : FixedPair v z) (hc : v (C 0) = true)
    (hstep : ∀ i j : Fin m, i.val+1 = j.val → v (C j.val) = decide (here q i < here q j))
    (hj : ∀ i : Fin m, Encodes v (SmallValid.bits (m+1)) (J i.val) (perm q i).val)
    (hr : Runs n (walkCount m (bits m)) (namesRows n z m C J) v) (i : Fin m) :
    Encodes v (bits m) (excl n (bits m) i.val) (pair q (perm q i)).val := by
  refine (walk_run hz hr (fun j => (perm q j).val)
    (fun j => (pair q (perm q j)).val) (fun j => (pair q (perm q j)).val)
    ?_ ?_ ?_ hc ?_ ?_ i).1
  · intro j
    have he : (perm q j).val < 2^SmallValid.bits (m+1) :=
      (show (perm q j).val < m+1 by omega).trans_le (Nat.le_pow_clog (by decide) _)
    exact zeroHigh_nat he hz (hj j) _
  · intro j
    simp only [hz.1,Bool.false_eq_true,if_false,Nat.add_zero]
  · intro j
    exact tally_fits (pair q (perm q j)).isLt.le
  · intro j hj
    exact congrArg Fin.val (QueryScan.first_spec q (i:=j) (fun _ h => by omega)).1
  · intro j k hjk
    simp only [hstep j k hjk, decide_eq_true_eq, (QueryScan.piece q hjk).1, apply_ite Fin.val]

theorem tally_forward (q : Input m a) (b : Bool) (hz : FixedPair v z) (hc : v (C 0) = true)
    (hstep : ∀ i j : Fin m, i.val+1 = j.val → v (C j.val) = decide (here q i < here q j))
    (hb : ∀ i : Fin m, v (B i.val) = decide ((q (perm q i)).2 = b))
    (hr : Runs n (walkCount m (bits m))
      (walkRows n z (bits m) C B (fun _ => fixedWord z 0)) v) (i : Fin m) :
    Encodes v (bits m) (excl n (bits m) i.val) (before q (perm q i) b) ∧
    Encodes v (bits m) (incl n (bits m) i.val) (through q (perm q i) b) := by
  refine walk_run hz hr (fun _ => 0) (fun j => before q (perm q j) b)
    (fun j => through q (perm q j) b) (fun _ => fixedWord_run hz 0 _)
    ?_ (fun j => tally_fits (QueryScan.through_le q (perm q j) b)) hc ?_ ?_ i
  · intro j
    simp only [QueryScan.add,hb j,decide_eq_true_eq]
  · intro j hj
    exact (QueryScan.first_spec q (i:=j) (fun _ h => by omega)).2 b
  · intro j k hjk
    simp only [hstep j k hjk,decide_eq_true_eq]
    exact (QueryScan.piece q hjk).2.1 b

theorem tally_run (q : Input m a) (b : Bool) (hz : FixedPair v z)
    (hc : v (C 0) = true) (hd : v (D 0) = true)
    (hstep : ∀ i j : Fin m, i.val+1 = j.val → v (C j.val) = decide (here q i < here q j))
    (hback : ∀ i j : Fin m, i.val+1 = j.val →
      v (D j.val) = decide (here q j.rev < here q i.rev))
    (hb : ∀ i : Fin m, v (B i.val) = decide ((q (perm q i)).2 = b))
    (hr : Runs n (tallyCount m) (tallyRows n z m C D B) v) (i : Fin m) :
    Encodes v (bits m) (excl n (bits m) i.val) (before q (perm q i) b) ∧
    Encodes v (bits m) (totals n m i.val) (freq q (perm q i) b) := by
  obtain ⟨hf,hr'⟩ := concat_run hr
  have h := tally_forward q b hz hc hstep hb hf
  refine ⟨(h i).1,?_⟩
  have hrev (j : Fin m) :
      Encodes v (bits m) (excl (n+walkCount m (bits m)) (bits m) j.val)
        (freq q (perm q j.rev) b) := by
    refine (walk_run hz hr' (fun u => through q (perm q u.rev) b)
      (fun u => freq q (perm q u.rev) b) (fun u => freq q (perm q u.rev) b)
      ?_ ?_ (fun u => tally_fits (QueryScan.freq_le q _ b)) hd ?_ ?_ j).1
    · intro u
      rw [reverseWords_at]
      exact (h u.rev).2
    · intro u
      simp only [hz.1,Bool.false_eq_true,if_false,Nat.add_zero]
    · intro u hu
      exact QueryScan.last_spec q (i:=u.rev)
        (fun t ht => by rw [Fin.lt_def, Fin.val_rev] at ht; omega) b
    · intro u t hut
      simp only [hback u t hut,decide_eq_true_eq]
      exact (QueryScan.piece q (i:=t.rev) (j:=u.rev)
        (by rw [Fin.val_rev,Fin.val_rev]; omega)).2.2 b
  rw [totals,reverseWords_at]
  simpa only [Fin.rev_rev] using hrev i.rev

end

section
variable {n z m : ℕ → ℕ} {C D B : ℕ → ℕ → ℕ} {J Y : ℕ → DataBank}

theorem scanBits_fast (hm : Fast m) : Fast (fun q => bits (m q)) :=
  clog_fast.comp (nplus (nprod (fast_const 2) hm) (fast_const 1))

theorem reverseWords_fast (hm : Fast m) (hy : BinaryBank Y) :
    BinaryBank (fun q => reverseWords (m q) (Y q)) :=
  fun {_} hi => hy (nat_sub.comp ((nat_sub.comp (hm.pair (fast_const 1))).pair hi))

theorem widenIndex_fast (hz : Fast z) (hm : Fast m) (hj : BinaryBank J) :
    BinaryBank (fun q => widenIndex (z q) (m q) (J q)) :=
  fun {_} hi => zeroHigh_fast hz (clog_fast.comp (nplus hm (fast_const 1))) (hj hi)

theorem namesRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hc : TableBits C)
    (hj : BinaryBank J) : TableRows (fun q => namesRows (n q) (z q) (m q) (C q) (J q)) :=
  walkRows_fast hn hz (scanBits_fast hm) hc (fun {_} _ => hz) (widenIndex_fast hz hm hj)

theorem tallyCount_fast (hm : Fast m) : Fast (fun q => tallyCount (m q)) :=
  nplus (walkCount_fast hm (scanBits_fast hm)) (walkCount_fast hm (scanBits_fast hm))

theorem tallyRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hc : TableBits C)
    (hd : TableBits D) (hb : TableBits B) :
    TableRows (fun q => tallyRows (n q) (z q) (m q) (C q) (D q) (B q)) := by
  have hw := scanBits_fast hm
  have ht := walkCount_fast hm hw
  have hzero : BinaryBank (fun q => fun _ => fixedWord (z q) 0) :=
    fun {_} _ => fixedWord_fast hz (fast_const 0)
  have hz' : TableBits (fun q => fun _ => z q) := fun {_} _ => hz
  intro j hj
  exact concat_fast ht (walkRows_fast hn hz hw hc hb hzero)
    (walkRows_fast (nplus hn ht) hz hw hd hz' (reverseWords_fast hm (incl_fast hn hw))) hj

theorem totals_fast (hn : Fast n) (hm : Fast m) :
    BinaryBank (fun q => totals (n q) (m q)) :=
  reverseWords_fast hm (excl_fast (nplus hn (walkCount_fast hm (scanBits_fast hm))) (scanBits_fast hm))

end
end FourierSchur.InteractionLayerWindow

end
end

-- Row Halving Print Wires
section

/-! Algorithm 5.3, line 8. The packed physical layout orders letters by
their position and then little-endian bits. Two read tables resize both
words, preserving their length fields. A missing high bit reads a physical
zero, so this works in both directions on the common alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.RowHalvingPrint
open Model SmallUniform
open BitCircuit (width code)
open LabelConversion (Packed)
open HalfRoute (Side)
variable {M d j a z : ℕ} {v : ℕ → Bool}

abbrev headBits (M : ℕ) := Nat.clog 2 (M+1)
abbrev sideBits (M d : ℕ) := headBits M + M * Nat.clog 2 d
abbrev pairBits (M d : ℕ) := sideBits M d + sideBits M d

abbrev Block (M d : ℕ) := Fin (M+1) × Packed M (Fin d)
abbrev PairBlock (M d : ℕ) := Block M d × Block M d

def packedSide (x : Side M d) : Block M d := (x.1,⟨x.2⟩)
def packed (x : HalfRoute.Layout M d) : PairBlock M d :=
  (packedSide x.1,packedSide x.2)

def sideTaps (M d j z a : ℕ) : ℕ → ℕ :=
  joinAt (headBits M) (fun i => a+i)
    (interleave (Nat.clog 2 j)
      (fun i => zeroHigh z (Nat.clog 2 d) (wordAt (a+headBits M) (Nat.clog 2 d) i)))

def pairTaps (M d j : ℕ) : ℕ → ℕ :=
  joinAt (sideBits M j) (sideTaps M d j (pairBits M d) 0)
    (sideTaps M d j (pairBits M d) (sideBits M d))

theorem side_safe (h : a + sideBits M d ≤ z) (j : ℕ) :
    Accepts (z+2) (sideBits M j) (sideTaps M d j z a) := by
  apply join_safe ((seq_at a (headBits M)).weaken (by unfold sideBits at h; omega))
  apply interleave_safe
  intro i hi
  apply zeroHigh_safe (by omega)
  exact ((wordAt_before (a+headBits M) M (Nat.clog 2 d)) i hi).weaken
    (by unfold sideBits at h; omega)

theorem pair_safe (M d j : ℕ) : Accepts (pairBits M d+2) (pairBits M j) (pairTaps M d j) :=
  join_safe (side_safe (by unfold pairBits; omega) _) (side_safe le_rfl _)

theorem packed_digit (x : Fin M → Fin d)
    (h : AtBits v a (code (Packed.mk x))) (i : Fin M) :
    Encodes v (Nat.clog 2 d) (wordAt a (Nat.clog 2 d) i.val) (x i).val := by
  intro b hb
  let k : Fin (width (Fin d)) := ⟨b,hb⟩
  have hv := h (finProdFinEquiv (i,k))
  have e : a + (finProdFinEquiv (i,k)).val = wordAt a (Nat.clog 2 d) i.val b := by
    change a + (b + Nat.clog 2 d * i.val) = _
    unfold wordAt
    omega
  rw [e] at hv
  exact hv.trans ((SchurCode.pack_bit (fun i => code (x i)) i k).trans
    (fin_numbered (x i) k))

theorem read_side {x : Side M d} {y : Side M j}
    (hl : x.1 = y.1) (he : ∀ i, (x.2 i).val = (y.2 i).val)
    (hz : FixedPair v z) (h : AtBits v a (code (packedSide x))) :
    Reads v (sideTaps M d j z a) (code (packedSide y)) := by
  obtain ⟨h₁,h₂⟩ := at_pair.mp h
  change AtBits v a (code x.1) at h₁
  rw [hl] at h₁
  apply (reads_at h₁).paired
  apply reads_packed
  intro i
  apply (reads_word (fin_numbered (y.2 i))).mpr
  rw [← he i]
  exact zeroHigh_nat ((x.2 i).isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) d))
    hz (packed_digit x.2 h₂ i) _

def rule (M d j : ℕ) := tapRule (pair_safe M d j)

theorem read_pair {x : HalfRoute.Layout M d} {y : HalfRoute.Layout M j}
    (h₁ : x.1.1 = y.1.1) (h₂ : ∀ i, (x.1.2 i).val = (y.1.2 i).val)
    (h₃ : x.2.1 = y.2.1) (h₄ : ∀ i, (x.2.2 i).val = (y.2.2 i).val) :
    (rule M d j).Maps (code (packed x)) (code (packed y)) := by
  intro v hx hr
  have hz := firstPair_run hr
  obtain ⟨ha,hb⟩ := at_pair.mp hx
  rw [Nat.zero_add] at hb
  exact (read_side h₁ h₂ hz ha).paired (read_side h₃ h₄ hz hb)

end FourierSchur.RowHalvingPrint

end
end

-- Small Uniform Chronology Frame Label
section

/-! # Recovering both packed tableau paths from the four fields of each entry -/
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

def gatherPath (n k j : ℕ) :=
  interleave (rawStride k) (fun i => joinAt (SmallValid.bits k)
    (portField n i j) (portField n i (j+1)))
def gatherLabel (n k : ℕ) := joinAt (pathSpan k) (gatherPath n k 0) (gatherPath n k 2)

theorem coordBits_le (h : k≤n) : SmallValid.bits k ≤ bits n :=
  Nat.clog_mono_right 2 (Nat.le_succ_of_le h)
theorem gatherPath_safe (h : k≤n) (j : ℕ) (hj : j<3) :
    Accepts (W n+2) (pathSpan k) (gatherPath n k j) := by
  apply interleave_safe
  intro i hi
  exact (join_safe (portField_safe (hi.trans_le h) (by omega : j<4) (coordBits_le h))
    (portField_safe (hi.trans_le h) (by omega : j+1<4) (coordBits_le h))).weaken (Nat.le_add_right _ _)

theorem gatherLabel_safe (h : k≤n) : Accepts (W n+2) (labelBits k) (gatherLabel n k) :=
  join_safe (gatherPath_safe h 0 (by decide)) (gatherPath_safe h 2 (by decide))

theorem gatherPath_read {p : Fin k → Fin 4 → Fin k} {h : k≤n}
    (hx : AtBits v 0 (records h p)) (j : ℕ) (hj : j<3) (P : Path k)
    (hx₁ : ∀ i, p i ⟨j,by omega⟩ = (P.data i).1)
    (hx₂ : ∀ i, p i ⟨j+1,by omega⟩ = (P.data i).2) :
    Reads v (gatherPath n k j) (code P) := by
  apply reads_packed (x:=P)
  intro i
  have hf := portField_read (coordBits_le h) hx i ⟨j,by omega⟩
  have hg := portField_read (coordBits_le h) hx i ⟨j+1,by omega⟩
  rw [hx₁] at hf
  rw [hx₂] at hg
  exact ((reads_word (fin_numbered _)).mpr hf).paired ((reads_word (fin_numbered _)).mpr hg)

theorem gatherLabel_run (h : k≤n) (L : FourierLabel k) :
    (tapRule (gatherLabel_safe h)).Maps (records h (FourierCode.coords L)) (code (label L)) := by
  intro v hx _
  exact (gatherPath_read hx 0 (by decide) (label L).1 (fun _ => rfl) (fun _ => rfl)).paired
    (gatherPath_read hx 2 (by decide) (label L).2 (fun _ => rfl) (fun _ => rfl))

theorem gatherPath_fast (hl : Fast l) (he : Fast e) (j : ℕ) :
    TableBits (fun q => gatherPath (l q) (e q) j) := by
  apply interleave_fast (rawStride_fast.comp he)
  intro i hi
  exact joinAt_fast (index_fast.comp he)
    (portField_fast hl hi (fast_const j)) (portField_fast hl hi (fast_const (j+1)))

theorem gatherLabel_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => gatherLabel (l q) (e q)) :=
  joinAt_fast (pathSpan_fast.comp he) (gatherPath_fast hl he 0) (gatherPath_fast hl he 2)

end FourierSchur.SmallUniform

end
end
