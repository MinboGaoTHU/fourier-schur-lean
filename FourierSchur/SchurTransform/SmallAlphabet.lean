import FourierSchur.Uniformity.RefineSlotCircuit
import FourierSchur.Uniformity.PositiveElementaryUniform
import FourierSchur.Interactions.SharePulse
import FourierSchur.Uniformity.PositiveMatchSortCost
import FourierSchur.Uniformity.ReversibleEvaluation
import FourierSchur.Uniformity.PositiveCleanPrint
import FourierSchur.Uniformity.PositiveFetchMap
import FourierSchur.RowOperations.LastRow
import FourierSchur.Gaussian.CutoffCircuit
import FourierSchur.PulseCircuits.PortFullEncoded
import FourierSchur.Uniformity.PositiveVariableMiddlePrepare

-- Main Dag Binary
section

/-! Definition 2.1 for the evaluator with both precision and exponent width supplied in binary. The reversible output wires pay for expanding the precision internally. -/
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 6700
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.SmallUniform
open Model EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt)
open BitCircuit (code width)
open NandCompiler (join)
open ElementaryFixed (W C quant mul cmul ofNatWord)
open ElementarySize (IsPolynomial const index)
open LinearOccupationOracle (precision depth evaluator)
open LinearOccupationDAG (Aux Input)
open scoped Classical
namespace MainDag
variable {n m p k l i b κ : ℕ} {N M P K L B J : ℕ → ℕ}

open Model.Generation
open SmallEraseTM (parameters)
open PositiveElementary (gateRoom gridCircuit physical_fee physical_print physical_clean)

theorem polynomial_index {f : ℕ → ℕ} (hf : IsPolynomial f) (hk : Fast K) :
    Fast (fun q => f (K q)) := by
  obtain ⟨Q,hQ⟩ := hf
  simpa only [hQ,Function.comp_apply] using (polynomial_fast Q).comp hk

theorem count_binary (hk : Fast K) (hb : Fast B) :
    Fast (fun q => (mgEval (K q) (B q)).count) := by
  have hp := polynomial_index precision_cost hk
  have ht := polynomial_index timesC_cost hp
  have hs := polynomial_index scaled_cost hp
  have hg := nplus hs (polynomial_index (gauss_cost precision_cost depth_cost) hk)
  have ha := nplus (nplus (nplus (nplus hs (fast_const 4)) ht) hg) ht
  have hj := max_fast hb (nplus hk (fast_const 1))
  have hx := nplus (polynomial_index advance_cost hp) (nprod (fast_const 4) (polynomial_index span_cost hp))
  have he := nplus (fast_const 4) (nprod hx hj)
  exact nplus (nplus (nplus (nplus (fast_const 0) hg) ht) (nplus ha he)) ht

theorem input_binary (hk : Fast K) (hb : Fast B) :
    Fast (fun q => width (Input (2*K q) (B q) (precision (K q)))) := by
  have hn := nprod (fast_const 2) hk
  have hp := polynomial_index precision_cost hk
  have hw := polynomial_index width_cost hp
  exact nplus (nplus hn hn) (nplus hb (nplus hw (nplus hw hw)))

theorem output_binary (hk : Fast K) :
    Fast (fun q => width (C (precision (K q)))) :=
  polynomial_index (f:=span) (K:=fun q => precision (K q)) span_cost (polynomial_index precision_cost hk)

def room (κ b : ℕ) := gateRoom (mgEval κ b)
def gates (κ b : ℕ) : Circuit (room κ b) := gridCircuit (mgEval κ b)

theorem room_fast (hk : Fast K) (hb : Fast B) : Fast (fun q => room (K q) (B q)) := by
  have h := nplus (nplus (nplus (input_binary hk hb) (output_binary hk))
    (count_binary hk hb)) (fast_const 3)
  exact h

theorem gates_fast (hk : Fast K) (hb : Fast B) :
    Uniform parameters (fun q => room (K q) (B q)) (fun q => gates (K q) (B q)) := by
  apply uniform_unary (f:=K) (w:=fun q k => room k (B q)) (B:=fun q k => gates k (B q)) hk
  · intro q
    have h : K q ≤ span (precision (K q)) := by
      unfold span widthOf precision
      omega
    exact h.trans (physical_fee (mgEval (K q) (B q))).1
  exact physical_print (F:=fun q => mgEval (unaryValue q) (B q.unpair.1))
    (input_binary unaryValue_small.binary (hb.comp TMPair.unpair.fst))
    (output_binary unaryValue_small.binary)
    (mgEval_print_fast unaryValue_small (hb.comp TMPair.unpair.fst))

def CleanPair (F : BinaryMap n m) (X : Bits n) (Y : Bits m) :=
  run (gridCircuit F) (basisPad (gateRoom F) X) = basisPad (gateRoom F) (join X Y) ∧
  run (dagger (gridCircuit F)) (basisPad (gateRoom F) (join X Y)) = basisPad (gateRoom F) X

theorem clean_pair {F : BinaryMap n m} {X : Bits n} {Y : Bits m} (h : ComputesBits F X Y) :
    CleanPair F X Y := by
  refine ⟨physical_clean h,?_⟩
  rw [run_dagger,← physical_clean h,LinearIsometryEquiv.symm_apply_apply]

theorem gates_clean (x : Input (2*κ) b (precision κ)) :
    CleanPair (mgEval κ b) (code x) (code (evaluator κ b x)) :=
  clean_pair (mgEval_run κ b x)

end MainDag
end FourierSchur.SmallUniform

end
end

-- Main Dag Complete
section

/-! The same physical circuit has polynomial width, forward and reverse gate count, and exact action on every input code. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6700
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.SmallUniform
open Model EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt)
open BitCircuit (code width)
open NandCompiler (join)
open ElementaryFixed (W C quant mul cmul ofNatWord)
open ElementarySize (IsPolynomial const index)
open LinearOccupationOracle (precision depth evaluator)
open LinearOccupationDAG (Aux Input)
open scoped Classical
namespace MainDag
variable {n m p k l i b κ : ℕ} {N M P K L B J : ℕ → ℕ}

open Model.Generation
open SmallEraseTM (parameters)
open PositiveElementary (physical_fee)

def jointFee (κ : ℕ) :=
  let p := precision κ
  let g := mgEvalFee κ
  let m := span p
  lengthIn (2*κ) (κ+1) p + m + g + 3 + 2*(12*g+m)

theorem jointFee_cost : IsPolynomial jointFee := by
  have hn := (const 2).mul index
  have hw := substitute width_cost precision_cost
  have hm := hw.add hw
  have hg := mgEvalFee_cost
  have hi := (hn.add hn).add ((index.add (const 1)).add (hw.add hm))
  exact ((((hi.add hm).add hg).add (const 3))).add ((const 2).mul (((const 12).mul hg).add hm))

theorem joint_bound (hb : b ≤ κ+1) :
    room κ b + (gates κ b).length + (dagger (gates κ b)).length ≤ jointFee κ := by
  have hc : (gates κ b).length ≤ 12*mgEvalFee κ + span (precision κ) := by
    have h := (physical_fee (mgEval κ b)).2
    rw [mgEval_count _ _ hb] at h
    exact h
  have he : room κ b = lengthIn (2*κ) b (precision κ) + span (precision κ) + mgEvalFee κ + 3 := by
    unfold room PositiveElementary.gateRoom
    rw [mgEval_count _ _ hb]
    rfl
  rw [dagger_cost]
  have hi : lengthIn (2*κ) b (precision κ) ≤ lengthIn (2*κ) (κ+1) (precision κ) :=
    Nat.add_le_add_left (Nat.add_le_add_right hb _) _
  have hr := Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right hi (span (precision κ))) (mgEvalFee κ)) 3
  rw [Nat.add_assoc _ (gates κ b).length]
  exact Nat.add_le_add (he.trans_le hr) ((Nat.add_le_add hc hc).trans_eq (two_mul _).symm)

theorem generated (hk : Fast K) (hb : Fast B) :
    Fast (fun q => room (K q) (B q)) ∧
      Uniform parameters (fun q => room (K q) (B q)) (fun q => gates (K q) (B q)) ∧
      Uniform parameters (fun q => room (K q) (B q)) (fun q => dagger (gates (K q) (B q))) :=
  ⟨room_fast hk hb,gates_fast hk hb,TMAdjoint.uniform_dagger (gates_fast hk hb)⟩

end MainDag

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Oracle Pad
section

/-! # Probability and total error on arbitrarily many interleaved inert sites -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 1024
noncomputable section
namespace FourierSchur.SmallUniform
open scoped Classical
open Model (Bits)
open CBuildLists (Context)
open CBuildBase (Lane)
open CTwoSystem (precision)
open CTwoBase (diag side pos select corr guess)
open CBuildBand (u v)
open COneLaw (Lists)
open COneFlow (Prob val)
open COneTree (branch extend snoc branch_snoc)
open COneRotation (ideal)
open COneError (scale)
open COneLawPad (pad take lift pad_blank pad_at lift_pad lift_outside)
open Finset
variable {m n L r w k : ℕ}

def positivePad (e : Fin m ↪o Fin k) (p : Bits m → Fin m → Prob L) (z : Bits k)
    (i : Fin k) : Prob L :=
  if h : i ∈ Set.range e then p (take e z) h.choose else COneMasked.sure L

variable (e : Fin m ↪o Fin k)

theorem positivePad_at (p : Bits m → Fin m → Prob L) (z : Bits k) (j : Fin m) :
    positivePad e p z (e j) = p (take e z) j := by
  have h : e j ∈ Set.range e := ⟨j,rfl⟩
  rw [positivePad,dif_pos h,e.injective h.choose_spec]

theorem positivePad_blank (p : Bits m → Fin m → Prob L) (z : Bits k) (i : Fin k)
    (hi : i ∉ Set.range e) : positivePad e p z i = COneMasked.sure L :=
  dif_neg hi

theorem positivePad_valid (f : Bits m → ℝ) (z : Bits k) (i : Fin k)
    (hpos : 0 < ∑ y : Bits k with ∀ j < i, y j = z j, lift e f y) :
    COneLawPad.Valid e z i := by
  rw [COneLawPad.filtered] at hpos
  obtain ⟨y,hy⟩ := Finset.nonempty_of_sum_ne_zero hpos.ne'
  intro j hj hn
  exact ((mem_filter.mp hy).2 j hj).symm.trans (pad_blank e y j hn)

theorem positivePad_accurate (s : Lists m n) (hN : 32*n ≤ 2^L) :
    COneError.Accurate (lift e (COneLaw.Q s (2^L)))
      (positivePad e (positiveLoadedProbability L s)) := by
  intro z i hpos
  have hv := positivePad_valid e _ z i hpos
  change |COneFlow.val (positivePad e (positiveLoadedProbability L s) z i) - COneLawPad.chance (lift e (COneLaw.Q s (2^L))) z i| ≤ _
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    rw [COneLawPad.conditional_live e s _ z j hv,positivePad_at]
    exact positiveLoadedProbability_bound s hN _ j
  rw [COneLawPad.conditional_blank e s hN z i hi hv,positivePad_blank e _ _ _ hi,
    COneMasked.sure_val,sub_self,abs_zero]
  positivity

theorem positivePad_total (s : Lists m n) (hN : 32*n ≤ 2^L) (hk : k ≤ n) :
    ∑ z, ‖branch (fun y i => ideal (positivePad e (positiveLoadedProbability L s) y i)) k z -
      (Real.sqrt (lift e (COneLaw.P s) z) : ℂ)‖^2 ≤ (5*(n:ℝ)*scale L)^2 := by
  have hp : 0<2^L := by positivity
  apply COneError.total hk (COneLawPad.nonnegative e (COneLaw.Q_nonneg s hp))
    (COneLawPad.normalized e (COneLaw.Q_sum s _)) (positivePad_accurate e s hN)
    positiveIdeal_norm positiveIdeal_rotation
  rw [COne.scale_cast]
  exact COneLawPad.distance e s hp

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement Call
section

/-! # Simultaneous error allocation and the replacement Fourier block -/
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

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {N' e : ℕ → ℕ}
variable {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)} {coin : Bool}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

variable {v₀ v₁ : Bits (rfControl n a p)}

open StripLaw (agree pool fibre mem_fibre child pool_eq)
variable {μ : Shape n} {G : SSYT μ d} {T U : SYT μ} {l : Fin n}
  {A : Finset (Cell μ)}

open SchurSlice (W)
open FourierSchur.Uniform (Instance params)
variable {F : Circuit (W n+a)} {β : ℝ}

theorem rfCall_log (hn : 2≤n) (he : 0<ε) (hu : ε≤1/10) :
    1 ≤ Real.log (n/reciprocal ⌈1/ε⌉₊) ∧
    Real.log (n/reciprocal ⌈1/ε⌉₊) ≤ 8*Real.log (n/ε) := by
  obtain ⟨hq,hv,_⟩ := bchRequest_control he hu
  have hq' : (10:ℝ)≤⌈1/ε⌉₊ := by exact_mod_cast hq
  have hp : 0<reciprocal ⌈1/ε⌉₊ := by unfold reciprocal;positivity
  refine ⟨(Krovi.logarithm hn hp (hv.trans hu)).1,?_⟩
  apply le_trans _ (bchRequest_log hn he hu).2
  apply Real.log_le_log (by positivity)
  rw [reciprocal,one_div,div_inv_eq_mul]
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

theorem rfCall_error (he : 0<ε) (hu : ε≤1/10) :
    1/((6*⌈1/ε⌉₊:ℕ):ℝ)+reciprocal ⌈1/ε⌉₊/6 + 1/((6*⌈1/ε⌉₊:ℕ):ℝ) ≤ ε/2 := by
  rw [Nat.cast_mul,Nat.cast_ofNat,reciprocal]
  apply le_trans _ (div_le_div_of_nonneg_right (bchRequest_control he hu).2.1 (by norm_num : (0:ℝ)≤2))
  exact le_of_eq (by ring)

theorem rfCall_cost {A K x L : ℝ} {s : ℕ}
    (ha : 0<A) (hk : 0<K) (hx : 1≤x) (hl : 1≤L) :
    A*x^2*Real.sqrt x*L^s + K*x^3*L^5 ≤ (A+K)*x^3*L^(s+5) ∧
    (A+K)*x^3*L^(s+5) ≤ (A+K)*x^4*L^(s+5) := by
  have hx' := zero_lt_one.trans_le hx
  have hl' := zero_lt_one.trans_le hl
  have hr : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx'.le, by nlinarith⟩
  have hs : A*x^2*Real.sqrt x ≤ A*x^3 :=
    (mul_le_mul_of_nonneg_left hr (by positivity : 0≤A*x^2)).trans_eq (by ring)
  have h₁ := pow_le_pow_right₀ hl (Nat.le_add_right s 5)
  have h₂ := pow_le_pow_right₀ hl (Nat.le_add_left 5 s)
  constructor
  · exact (add_le_add (mul_le_mul hs h₁ (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_left h₂ (by positivity : 0≤K*x^3))).trans_eq (by ring)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (by decide : 3≤(4:ℕ))) (by positivity)) (by positivity)

theorem rfKrovi_clean (hn : 2≤n) (hd : 2≤d) (he : 0<ε) (hu : ε≤1/10)
    (hf : Krovi.Fourier n (frameExtra n (rfKeyQFT n ⌈1/ε⌉₊))
      (fullPacket hn (rfKeyQFT n ⌈1/ε⌉₊)) (reciprocal ⌈1/ε⌉₊/6)) :
    CleanImplements (rfKrovi hn d ⌈1/ε⌉₊) (Physical.Source n d) (Bridge.ideal n d) (ε/2) := by
  have hq := (bchRequest_control he hu).1
  have hc := rfFull_action hn hd (q:=6*⌈1/ε⌉₊) (by omega) hf
  intro x hx
  exact (hc x hx).trans (rfCall_error he hu)

theorem rfKrovi_packet :
    ∃ A : ℝ, 0<A ∧ ∃ s : ℕ, ∀ (n : ℕ) (ε : ℝ) (hn : 2≤n), 0<ε → ε≤1/10 →
      let t := ⌈1/ε⌉₊
      let i := rfKeyQFT n t
      let F := fullPacket hn i
      Krovi.Fourier n (frameExtra n i) F (reciprocal t/6) ∧
      (F.length:ℝ) ≤ A*(n:ℝ)^2*Real.sqrt n*Real.log (n/ε)^s := by
  obtain ⟨_,_,_,A,ha,s,h⟩ := comparisonQFT_uniform
  refine ⟨A*8^s,by positivity,s,?_⟩
  intro n ε hn he hu t i F
  obtain ⟨_,hf,hc⟩ := h n t hn (bchRequest_control he hu).1
  obtain ⟨hl,hL⟩ := rfCall_log hn he hu
  refine ⟨hf,?_⟩
  exact hc.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (zero_le_one.trans hl) hL s) (by positivity)).trans_eq (by ring))
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Refinement J Two
section

/-! # Lemma J.2 and the unnumbered cubic estimate with a uniformly printed Fourier call -/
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

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {N' e : ℕ → ℕ}
variable {j₁ i₁ : Fin (2^a)} {s₁ : Fin (2^p)} {coin : Bool}

open SmallErase (rounds tilt amplitude)
open GridAmplification (angle)
open Real (sin)

variable {v₀ v₁ : Bits (rfControl n a p)}

open StripLaw (agree pool fibre mem_fibre child pool_eq)
variable {μ : Shape n} {G : SSYT μ d} {T U : SYT μ} {l : Fin n}
  {A : Finset (Cell μ)}

open SchurSlice (W)
open FourierSchur.Uniform (Instance params)
variable {F : Circuit (W n+a)} {β : ℝ}

theorem rfCall_mono (he : 0<ε) (hu : ε≤1/10)
    (hf : Krovi.Fourier n a F (reciprocal ⌈1/ε⌉₊/6)) :
    Krovi.Fourier n a F (ε/6) := by
  intro x hx
  exact (hf x hx).trans (div_le_div_of_nonneg_right (bchRequest_control he hu).2.1 (by norm_num))

/-- A single machine and its adjoint on all triples.  The displayed circuit
has one Fourier call, with an explicit cubic overhead for the two surrounding
circuits. The two diamond estimates hold on the full input and output
supports, both with and without the workspace. -/
theorem lemma_J_2_generated (hβ : 0<β) :
    Uniform params rfProgramWidth rfProgram ∧
    Uniform params rfProgramWidth (fun x => dagger (rfProgram x)) ∧
    ∃ A K : ℝ, 0<A ∧ 0<K ∧ ∃ s : ℕ,
    ∀ (n d : ℕ) (ε : ℝ) (hn : 2≤n), 2≤d → (d:ℝ)≤(n:ℝ)^β → 0<ε → ε≤1/10 →
      let t := ⌈1/ε⌉₊
      let i := rfKeyQFT n t
      let F := fullPacket hn i
      let C := rfKrovi hn d t
      let L := Real.log (n/ε)
      HEq (rfProgram (n,d,t)) C ∧ C = rfFull d (6*t) F ∧
      Krovi.Fourier n (frameExtra n i) F (ε/6) ∧
      (F.length:ℝ) ≤ A*(n:ℝ)^2*Real.sqrt n*L^s ∧
      C.length = F.length+rfOverhead n d t ∧
      (rfOverhead n d t:ℝ) ≤ K*(n:ℝ)^3*L^5 ∧
      CleanImplements C (Physical.Source n d) (Bridge.ideal n d) (ε/2) ∧
      Krovi.Accurate n d (rfExtra n d t) C ε ∧
      (C.length:ℝ) ≤ (A+K)*(n:ℝ)^3*L^(s+5) ∧
      (C.length:ℝ) ≤ (A+K)*(n:ℝ)^4*L^(s+5) := by
  obtain ⟨A,ha,s,h⟩ := rfKrovi_packet
  have hk := rfBound_pos hβ
  refine ⟨rfProgram_uniform,rfProgram_inverse,A,rfBound β,ha,hk,s,?_⟩
  intro n d ε hn hd hD he hu t i F C L
  obtain ⟨hf,hg⟩ := h n ε hn he hu
  have hc := rfKrovi_clean hn hd he hu hf
  have ho := rfOverhead_rate hβ hn hd hD he hu
  have hl : C.length=F.length+rfOverhead n d t := rfKrovi_length hn d t
  refine ⟨rfProgram_eq hn hd t,rfl,rfCall_mono he hu hf,hg,hl,ho,hc,Krovi.accurate _ he.le hc,?_⟩
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1≤n)
  have h₂ := (Krovi.logarithm hn he hu).1
  obtain ⟨h₃,h₄⟩ := rfCall_cost (s:=s) ha hk h₁ h₂
  rw [hl,Nat.cast_add]
  have ht := (add_le_add hg ho).trans h₃
  exact ⟨ht,ht.trans h₄⟩
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Prefix Online
section

/-! # C.2. Explicit bit layout of the online controller and its strict prefix dependency -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open CBuildBase (Lane Scalar Power SiteInfo SlotState)
open CBuildLists (Context Half)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
open scoped Classical
variable {n m N w p q k a b t L i j r : ℕ}
variable {l e h f g u z : ℕ → ℕ}
variable {v : ℕ → Bool}
open COneLaw (Lists)
open COneFlow (Prob val)
open CTwoSystem (precision)
open CBuildLists (encoded)
open ElementarySize (IsPolynomial const index)
variable {i' : ∀ q, Fin (f q)}

abbrev ppWidth (L : ℕ) := pmWidth (positiveLanes L) (precision L)
abbrev ppBase (m L : ℕ) := m*positiveLoadedWidth L
abbrev ppRegister (m L : ℕ) := ppBase m L+ppWidth L
abbrev ppFrame (m L : ℕ) := ppBase m L+(ppWidth L+1)
abbrev ppLeft (s : Lists m n) (L : ℕ) (z : Bits m) (k : ℕ) : Bits (ppWidth L) :=
  pmBits (psLeft (positiveLoadedTable L s) z k)

theorem ppWidth_pos (L : ℕ) : 0<ppWidth L := pmWidth_pos (positiveLanes_pos L) _
theorem ppLoaded_pos (L : ℕ) : 0<positiveLoadedWidth L :=
  Nat.add_pos_left (ppWidth_pos L) _
theorem ppBase_pos (hm : 0<m) (L : ℕ) : 0<ppBase m L :=
  Nat.mul_pos hm (ppLoaded_pos L)

theorem ppLeft_initial (s : Lists m n) (L : ℕ) (z : Bits m) :
    ppLeft s L z 0 = zeros (ppWidth L) := by
  rw [ppLeft,psLeft,psBits_zero]

theorem ppLeft_prefix (T : psBand m r w) (x y : Bits m) (k : ℕ)
    (he : ∀ i : Fin m, i.val<k → x i=y i) :
    psLeft T x k = psLeft T y k := by
  induction k with
  | zero => rw [psLeft,psLeft]
  | succ k ih =>
    rw [psLeft,psLeft]
    split
    · rename_i h
      rw [ih (fun i hi => he i (Nat.lt_succ_of_lt hi)),he ⟨k,h⟩ (Nat.lt_succ_self k)]
    · rfl

theorem ppProbability_prefix (s : Lists m n) (L : ℕ) (x y : Bits m) (i : Fin m)
    (he : ∀ j : Fin m, j.val < i.val → x j=y j) :
    positiveLoadedProbability L s x i = positiveLoadedProbability L s y i := by
  unfold positiveLoadedProbability
  rw [ppLeft_prefix _ x y _ he]

def ppPick (i : Fin m) (L : ℕ) : BinaryMap (ppBase m L) (positiveLoadedWidth L) :=
  BinaryMap.entry (ppLoaded_pos L) i

def ppJoint (i : Fin m) (L : ℕ) :
    BinaryMap (ppRegister m L) (ppWidth L + positiveLoadedWidth L) :=
  (BinaryMap.snd (ppBase m L) (ppWidth_pos L)).pair
    ((ppPick i L).comp (BinaryMap.fst (ppBase_pos (Nat.zero_lt_of_lt i.isLt) L) (ppWidth L)))

def ppJudge (i : Fin m) (L : ℕ) : BinaryMap (ppRegister m L) (12*L+2) :=
  (psJudge L).comp (ppJoint i L)

theorem ppJudge_run (s : Lists m n) (L : ℕ) (z : Bits m) (i : Fin m) :
    ComputesBits (ppJudge i L) (join (psLoaded s L) (ppLeft s L z i.val))
      (code (positiveLoadedProbability L s z i)) :=
  (psCurrentMap_run (positiveLoadedTable L s) i L (positiveA L) (positiveB L)
    (psLeft (positiveLoadedTable L s) z i.val)).comp
   ((ComputesBits.snd (ppWidth_pos L) (psLoaded s L) (ppLeft s L z i.val)).pair
     ((ComputesBits.entry (ppLoaded_pos L) i (psSite (positiveLoadedTable L s))).comp
      (ComputesBits.fst (ppBase_pos (Nat.zero_lt_of_lt i.isLt) L) _ _)))

def ppExtend (i : Fin m) (L : ℕ) :
    BinaryMap (ppFrame m L) ((ppWidth L + positiveLoadedWidth L)+1) :=
  let right := BinaryMap.snd (ppBase m L) (Nat.succ_pos (ppWidth L))
  let state := (BinaryMap.fst (ppWidth_pos L) 1).comp right
  let site := (ppPick i L).comp (BinaryMap.fst (ppBase_pos (Nat.zero_lt_of_lt i.isLt) L) (ppWidth L+1))
  (state.pair site).pair ((BinaryMap.snd (ppWidth L) (Nat.succ_pos 0)).comp right)

def ppNext (i : Fin m) (L : ℕ) : BinaryMap (ppFrame m L) (ppWidth L) :=
  (psStore L).comp (ppExtend i L)

theorem ppNext_run (s : Lists m n) (L : ℕ) (z : Bits m) (i : Fin m) :
    ComputesBits (ppNext i L) (join (psLoaded s L) (join (ppLeft s L z i.val) (code (z i))))
      (ppLeft s L z (i.val+1)) := by
  have ht := ComputesBits.snd (Nat.succ_pos (ppWidth L)) (psLoaded s L)
    (join (ppLeft s L z i.val) (code (z i)))
  have hu := (ComputesBits.fst (ppWidth_pos L) (ppLeft s L z i.val) (code (z i))).comp ht
  have hv := (ComputesBits.snd (Nat.succ_pos 0) (ppLeft s L z i.val) (code (z i))).comp ht
  have hw := (ComputesBits.entry (ppLoaded_pos L) i (psSite (positiveLoadedTable L s))).comp
    (ComputesBits.fst (ppBase_pos (Nat.zero_lt_of_lt i.isLt) L) (psLoaded s L)
     (join (ppLeft s L z i.val) (code (z i))))
  have ha := (psAdvanceMap_run (positiveLanes_pos L) (positiveLoadedTable L s) i
    (psLeft (positiveLoadedTable L s) z i.val) (z i)).comp ((hu.pair hw).pair hv)
  have h : ppLeft s L z (i.val+1) = pmBits (psAdvance (positiveLoadedTable L s) i
      (psLeft (positiveLoadedTable L s) z i.val) (z i)) := by
    rw [ppLeft,psLeft,dif_pos i.isLt]
  rw [h]
  exact ha

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Prefix Init
section

/-! # Initializing the sequential controller, including the empty array -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open CBuildBase (Lane Scalar Power SiteInfo SlotState)
open CBuildLists (Context Half)
open CFourSlots (Code)
open CFourCoeff (Deg)
open SchurCode (pack)
open scoped Classical
variable {n m N w p q k a b t L i j r : ℕ}
variable {l e h f g u z : ℕ → ℕ}
variable {v : ℕ → Bool}
open COneLaw (Lists)
open COneFlow (Prob val)
open CTwoSystem (precision)
open CBuildLists (encoded)
open ElementarySize (IsPolynomial const index)
variable {i' : ∀ q, Fin (f q)}

theorem ppWidth_fast (hl : Fast l) : Fast (fun q => ppWidth (l q)) :=
  pmWidth_fast (positiveLanes_fast hl) (poPrecision_fast hl)

theorem ppBase_fast (hf : Fast f) (hl : Fast l) :
    Fast (fun q => ppBase (f q) (l q)) :=
  nprod hf (positiveLoadedWidth_fast hl)

theorem ppRegister_fast (hf : Fast f) (hl : Fast l) :
    Fast (fun q => ppRegister (f q) (l q)) :=
  nplus (ppBase_fast hf hl) (ppWidth_fast hl)

theorem ppFrame_fast (hf : Fast f) (hl : Fast l) :
    Fast (fun q => ppFrame (f q) (l q)) :=
  nplus (ppBase_fast hf hl) (nplus (ppWidth_fast hl) (fast_const 1))

def ppInit (m L : ℕ) : BinaryMap (ppBase m L) (ppRegister m L) where
  count := 2
  rows := firstPair
  out := joinAt (ppBase m L) id (fun _ => ppBase m L)
  pos := Nat.add_pos_right _ (ppWidth_pos L)
  safe := firstPair_safe _
  ready := join_safe ((seq_safe _).weaken (Nat.le_add_right ..)) (fun _ _ => by omega)

theorem ppInit_run (s : Lists m n) (L : ℕ) (z : Bits m) :
    ComputesBits (ppInit m L) (psLoaded s L) (join (psLoaded s L) (ppLeft s L z 0)) := by
  rw [ppLeft_initial]
  intro V hv hs
  have hz : Reads V (fun _ => ppBase m L) (zeros (ppWidth L)) :=
    fun _ => (firstPair_run hs).1
  exact Reads.joined (X:=id) (Y:=fun _ => ppBase m L) (x:=psLoaded s L)
    (y:=zeros (ppWidth L)) (reads_seq hv) hz

theorem ppConstant_fast (hf : Fast f) : TableBits (fun q _ => f q) :=
  fun {_} _ => hf

theorem ppInit_print (hf : Fast f) (hl : Fast l) :
    BinaryPrinted (fun q => ppInit (f q) (l q)) := by
  have hb := (ppBase_fast hf hl).comp TMPair.unpair.fst
  have hi : TableBits (fun _ : ℕ => id) := fun {_} hi => hi
  exact ⟨fast_const 2,firstPair_fast,
    joinAt_fast (B:=fun q : ℕ => fun _ => ppBase (f q.unpair.1) (l q.unpair.1)) hb hi
      (ppConstant_fast hb)⟩

def ppPrepare (hm : 0<m) (L : ℕ) : BinaryMap (m*positiveRawWidth L) (ppRegister m L) :=
  (ppInit m L).comp (positiveLoad hm L)

theorem ppPrepare_run (hm : 0<m) (s : Lists m n) (L : ℕ) (z : Bits m) :
    ComputesBits (ppPrepare hm L) (positiveInputBits (encoded s L))
      (join (psLoaded s L) (ppLeft s L z 0)) :=
  (ppInit_run s L z).comp (positiveLoad_run hm L s)

theorem ppPrepare_print (hf : Fast f) (hl : Small l) (hm : ∀ q, 0<f q) :
    BinaryPrinted (fun q => ppPrepare (hm q) (l q)) :=
  (ppInit_print hf hl.binary).comp (positiveLoad_print hf hl hm)
    (positiveInputWidth_fast hf hl.binary) (ppBase_fast hf hl.binary)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Five
section

/-! # Sharp physical error for the binary partition circuit -/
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

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

variable {α : Type} {b' m' N' : ℕ → ℕ}
open COneLaw (Lists P)
open CTwoSystem (precision)
open COneError (scale scale_pos)
open RefineCode (Keys order)

open ElementarySize (IsPolynomial const index)

open SchurSlice (W)
open FourierSchur.Uniform (Instance params)
variable {F : Circuit (W n+a)}

variable {B : Instance → ℕ} {U : ∀ x : Instance, Circuit (W x.1+B x)}

open GateBounds (short full narrow schur)
open FourierSchur.Uniform (generated statement)
open Recursion (weight)
variable {τ C₀ c₀ K : ℝ} {T₀ : ℕ → ℕ → ℝ}

open COneTree (branch)
open COneRotation (ideal)
open Finset (sum_congr)

/-- The model error uses (2+√2)n units. Reserving one further unit for
the physical rotations still leaves the full five-unit error budget. -/
theorem psLoaded_four (s : Lists m n) (hN : 32*n ≤ 2^L) :
    ∑ z, ‖branch (fun y i => ideal (positiveLoadedProbability L s y i)) m z -
      (Real.sqrt (COneLaw.P s z) : ℂ)‖^2 ≤ (4*(n:ℝ)*scale L)^2 := by
  have hp : 0<2^L := by positivity
  have h := scale_pos L
  have h₁ := COneError.approximate (COneLaw.Q_nonneg s hp) (COneLaw.Q_sum s _)
    (positiveLoadedProbability_accurate s hN) positiveIdeal_norm positiveIdeal_rotation
  have h₂ : ∑ z, ‖(Real.sqrt (COneLaw.Q s (2^L) z) : ℂ) - (Real.sqrt (COneLaw.P s z) : ℂ)‖^2 ≤
      ((n:ℝ)*scale L)^2 := by
    rw [COne.scale_cast]
    refine le_trans (le_of_eq (sum_congr rfl fun z _ => ?_)) (COneLaw.distance s hN hp)
    rw [norm_sub_rev,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine (COneError.triangle _ (by positivity) (by positivity) h₁ h₂).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ h.le
  have hs : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hmn : (m:ℝ) ≤ n := Nat.cast_le.mpr s.le
  nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) m)]

theorem psModel_error_four (s : Lists m n) (hN : 32*n ≤ 2^L) :
    ‖psVector (psEngineWidth m L) (psLoaded s L) (psBranches s L) -
      psVector (psEngineWidth m L) (psLoaded s L) (psIdeal s)‖ ≤ 4*(n:ℝ)*scale L := by
  have ht := scale_pos L
  apply le_of_sq_le_sq _ (by positivity)
  rw [psVector_distance (psEngine_fit m L)]
  have he : psAmplitude (positiveLoadedTable L s) L (positiveA L) (positiveB L) =
      fun y i => COneRotation.ideal (positiveLoadedProbability L s y i) :=
    funext fun y => funext fun i => funext fun f => positiveAmp_eq _ f
  rw [psBranches,he]
  exact psLoaded_four s hN

theorem psEngine_error_five (hm : 0<m) (s : Lists m n) (hN : 32*n ≤ 2^L) :
    ‖run (psEngine hm L) (basisPad _ (psLoaded s L)) -
      psVector (psEngineWidth m L) (psLoaded s L) (psIdeal s)‖ ≤ 5*(n:ℝ)*scale L := by
  obtain ⟨R,hr,hs⟩ := psBare_ok hm (psJudge_fit L) (psStore_fit L)
  have hh := hr _ _ (hs (positiveLoadedTable L s))
  rw [pcInput_norm,mul_one,show ((2:ℝ)^(6*L))⁻¹=scale L by
    rw [scale,Nat.mul_comm,pow_mul,inv_pow]] at hh

  refine (norm_sub_le_norm_sub_add_norm_sub _
    (psVector (psEngineWidth m L) (psLoaded s L) (psBranches s L)) _).trans
      ((add_le_add hh (psModel_error_four s hN)).trans ?_)
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr s.le) (scale_pos L).le
  linarith

theorem psEngine_conditional_five {E : α → Bits t} {s₀ : α → Lists m n}
    {D : BinaryMap t (m*positiveLoadedWidth L)}
    (ht : 0<t) (hm : 0<m) (h : psQuerySpace D m (psEngineWidth m L) ≤ N)
    (hE : Function.Injective E) (hd : ∀ j, ComputesBits D (E j) (psLoaded (s₀ j) L))
    (hN : 32*n≤2^L) :
    ∃ R : BlockFlow N, R.Implements (psQuery ht hm h (psEngine hm L)) (5*(n:ℝ)*scale L) ∧
    ∀ j, R.step (basisPad N (E j)) (psVector N (E j) (psIdeal (s₀ j))) := by
  have hs := scale_pos L
  exact psQuery_ok ht hm (psEngine_fit m L) h hE (by positivity) hd
    (fun j => psIdeal_norm (psEngine_fit m L) _ (s₀ j)) (fun j => psEngine_error_five hm (s₀ j) hN)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Raw List Core
section

/-! # Lemma C.1. Contiguous input records for the unmasked list sampler -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open BitCircuit (code Encoding)
open NandCompiler (join ket zeros)
open COneLaw (Lists P)
open CBuildBase (RawInput Tick)
open CBuildLists (encoded)
open COneError (scale)
open ElementarySize (IsPolynomial const index)
open scoped Classical
variable {m n L N : ℕ} {f l : ℕ → ℕ}

theorem psRawBits_injective :
    Function.Injective (positiveRawBits (L:=L)) := by
  intro x y e
  obtain ⟨ht,hb⟩ := COneCoherent.join_inj e
  obtain ⟨ha,hc⟩ := COneCoherent.join_inj ht
  obtain ⟨hd,he⟩ := COneCoherent.join_inj hb
  exact Prod.ext
    (funext fun b => by cases b; exact Encoding.inj ha; exact Encoding.inj hc)
    (funext fun b => by cases b; exact congrFun hd 0; exact congrFun he 0)

theorem psRawInput_injective :
    Function.Injective (positiveInputBits (m:=m) (L:=L)) := by
  intro x y e
  funext i
  exact psRawBits_injective (congrFun (SchurCode.pack_injective e) i)

/-- Two tick words followed by the two boundary flags, in increasing site order. -/
structure PSRawInput (m L : ℕ) where
  data : RawInput m L

instance : Encoding (PSRawInput m L) where
  width := m*positiveRawWidth L
  code x := positiveInputBits x.data
  inj := by
    rintro ⟨x⟩ ⟨y⟩ e
    exact congrArg PSRawInput.mk (psRawInput_injective e)

def psRawControl (L : ℕ) (s : Lists m n) : PSRawInput m L := ⟨encoded s L⟩

theorem psRawControl_injective (hN : 32*n≤2^L) :
    Function.Injective (psRawControl (m:=m) (n:=n) L) :=
  fun _ _ e => COne.encoded_injective hN (congrArg PSRawInput.data e)

def psRawRate (L : ℕ) :=
  positiveRawWidth L + positiveRawWidth L + positiveLoadedWidth L + 5 +
    positiveLoadFee L + psEngineFee L

def psRawListFee (L : ℕ) := 25*psRawRate L
def psRawListWidth (m L : ℕ) := m*psRawRate L

theorem psRawRate_poly : IsPolynomial psRawRate := by
  have ht := index.add (const 2)
  have hr : IsPolynomial positiveRawWidth := (ht.add ht).add (const 2)
  exact ((((hr.add hr).add positiveLoadedWidth_poly).add (const 5)).add positiveLoad_cost).add psEngine_cost

theorem psRawListFee_poly : IsPolynomial psRawListFee := (const 25).mul psRawRate_poly

theorem psRawListWidth_fast (hf : Fast f) (hl : Fast l) :
    Fast (fun q => psRawListWidth (f q) (l q)) := by
  obtain ⟨p,hp⟩ := psRawRate_poly
  have hr : Fast psRawRate := by rw [← funext hp]; exact polynomial_fast p
  exact nprod hf (hr.comp hl)

theorem psRawListWidth_fit (m L : ℕ) : m*positiveRawWidth L + m ≤ psRawListWidth m L := by
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (by unfold psRawRate; omega)

theorem psRawSpace (hm : 0<m) (L : ℕ) :
    psQuerySpace (positiveLoad hm L) m (psEngineWidth m L) + (psEngine hm L).length ≤
      psRawListWidth m L := by
  have ha := positiveLoad_bound hm L
  have hb := psEngine_bound hm L
  unfold psRawListWidth psRawRate psQuerySpace
  simp only [Nat.mul_add]
  omega

theorem psRawFit (hm : 0<m) (L : ℕ) :
    psQuerySpace (positiveLoad hm L) m (psEngineWidth m L) ≤ psRawListWidth m L :=
  (Nat.le_add_right ..).trans (psRawSpace hm L)

def psRawList (m L : ℕ) : Circuit (psRawListWidth m L) :=
  if hm : 0<m then psQuery (Nat.mul_pos hm (PS.raw_pos L)) hm (psRawFit hm L) (psEngine hm L)
  else []

theorem psRawList_cost (m L : ℕ) :
    psRawListWidth m L + (psRawList m L).length ≤ m*psRawListFee L := by
  have hh : m*psRawListFee L = 25*psRawListWidth m L := Nat.mul_left_comm m 25 _
  rw [hh,psRawList]
  split
  · rename_i hm
    have he := (psQuery_cost (Nat.mul_pos hm (PS.raw_pos L)) hm
      (psRawFit hm L) (psEngine hm L)).2
    have hs := psRawSpace hm L
    omega
  · simp only [List.length_nil]
    omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Raw List Action
section

/-! # Coherent forward and inverse laws on contiguous encodings, including the empty input -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open BitCircuit (code Encoding)
open NandCompiler (join ket zeros)
open COneLaw (Lists P)
open CBuildBase (RawInput Tick)
open CBuildLists (encoded)
open COneError (scale)
open ElementarySize (IsPolynomial const index)
open scoped Classical
variable {m n L N : ℕ} {f l : ℕ → ℕ}

def psRawColumns (m n L : ℕ) (R : BlockFlow (psRawListWidth m L)) : Prop :=
  ∀ s : Lists m n, R.step
    (basisPad (psRawListWidth m L) (positiveInputBits (encoded s L)))
    (psVector (psRawListWidth m L) (positiveInputBits (encoded s L)) (psIdeal s))

theorem psRaw_empty (s : Lists 0 n) (x : Bits m) (N : ℕ) :
    psVector N x (psIdeal s) = basisPad N x := by
  have hu {α : Type} [AddCommMonoid α] (z : Bits 0 → α) :
      ∑ i, z i = z (zeros 0) := by
    rw [Finset.sum_eq_single (zeros 0)]
    · exact fun i _ hi => (hi (Subsingleton.elim _ _)).elim
    · exact fun h => (h (Finset.mem_univ _)).elim
  have ht := (hu (P s)).symm.trans (COneLaw.P_sum s)
  rw [psVector,hu,psIdeal,ht,Real.sqrt_one,Complex.ofReal_one,one_smul,basisPad_trailing]

theorem psRawList_ok (m : ℕ) (hN : 32*n≤2^L) :
    ∃ R : BlockFlow (psRawListWidth m L), R.Implements (psRawList m L) (COne.epsilon n L) ∧
      psRawColumns m n L R := by
  rw [psRawList]
  split
  · rename_i hm
    exact psEngine_conditional_five (D:=positiveLoad hm L) (s₀:=id)
      (E:=fun s : Lists m n => positiveInputBits (encoded s L))
      (Nat.mul_pos hm (PS.raw_pos L)) hm (psRawFit hm L)
      (psRawInput_injective.comp (COne.encoded_injective hN))
      (positiveLoad_run hm L) hN
  · rename_i hm
    obtain rfl : m = 0 := by omega
    refine ⟨_,(BlockFlow.strict_ok []).mono (COne.epsilon_nonneg n L),?_⟩
    intro s
    rw [psRaw_empty]
    rfl

namespace PSRaw

def reverse (R : BlockFlow N) : BlockFlow N where
  step x y := R.step y x
  zero := R.zero
  add := fun h k => R.add h k
  scale := fun b _ _ h => R.scale b h
  norm := fun h => (R.norm h).symm

theorem reverse_ok {R : BlockFlow N} {U : Circuit N} {δ : ℝ}
    (h : R.Implements U δ) : (reverse R).Implements (dagger U) δ := by
  intro x y he
  change R.step y x at he
  rw [run_dagger,← (run U).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev,
    R.norm he]
  exact h y x he

end PSRaw

theorem psRawList_both (m : ℕ) (hN : 32*n≤2^L) :
    ∃ R : BlockFlow (psRawListWidth m L), R.Implements (psRawList m L) (COne.epsilon n L) ∧
      (PSRaw.reverse R).Implements (dagger (psRawList m L)) (COne.epsilon n L) ∧
      psRawColumns m n L R := by
  obtain ⟨R,hr,hs⟩ := psRawList_ok m hN
  exact ⟨R,hr,PSRaw.reverse_ok hr,hs⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Raw List Print
section

/-! # Binary printers, charging the unary precision work to the emitted gates -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open BitCircuit (code Encoding)
open NandCompiler (join ket zeros)
open COneLaw (Lists P)
open CBuildBase (RawInput Tick)
open CBuildLists (encoded)
open COneError (scale)
open ElementarySize (IsPolynomial const index)
open scoped Classical
variable {m n L N : ℕ} {f l : ℕ → ℕ}

namespace PSRaw

theorem length_lower (hm : 0<m) (L : ℕ) :
    L ≤ (psRawList m L).length := by
  let ht := Nat.mul_pos hm (PS.raw_pos L)
  have hb : m*positiveRawWidth L ≤
      (codec (psPre ht (positiveLoad hm L))
        (BinaryMap.fst ht (m*positiveLoadedWidth L))).length := by
    rw [codec,bridge_length _ ht]
    omega
  have hl : L ≤ m*positiveRawWidth L :=
    (show L ≤ positiveRawWidth L by unfold positiveRawWidth; omega).trans
      (Nat.le_mul_of_pos_left _ hm)
  rw [psRawList,dif_pos hm,psQuery,List.length_append,List.length_append,widen_length]
  exact (hl.trans hb).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

theorem small_print (hf : Fast f) (hl : Small l) (hm : ∀ q, 0<f q) :
    Uniform parameters (fun q => psRawListWidth (f q) (l q))
      (fun q => psRawList (f q) (l q)) := by
  simp only [psRawList,dif_pos (hm _)]
  exact psQuery_print (positiveInputWidth_fast hf hl.binary) hf
    (nprod hf (positiveLoadedWidth_fast hl.binary)) (psRawListWidth_fast hf hl.binary)
    (positiveLoad_print hf hl hm) (psEngine_print hf hl.binary hm)
    (fun q => Nat.mul_pos (hm q) (PS.raw_pos _)) hm (fun q => psRawFit (hm q) (l q))

theorem positive_print (hf : Fast f) (hl : Fast l) (hm : ∀ q, 0<f q) :
    Uniform parameters (fun q => psRawListWidth (f q) (l q))
      (fun q => psRawList (f q) (l q)) :=
  uniform_unary (w:=fun q L => psRawListWidth (f q) L)
    (B:=fun q L => psRawList (f q) L) hl (fun q => length_lower (hm q) (l q))
    (small_print (hf.comp TMPair.unpair.fst) unaryValue_small (fun q => hm q.unpair.1))

end PSRaw
end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Raw List Machine
section

/-! # A single forward and inverse generator, including width zero -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open BitCircuit (code Encoding)
open NandCompiler (join ket zeros)
open COneLaw (Lists P)
open CBuildBase (RawInput Tick)
open CBuildLists (encoded)
open COneError (scale)
open ElementarySize (IsPolynomial const index)
open scoped Classical
variable {m n L N : ℕ} {f l : ℕ → ℕ}

open Polynomial (X eval_X eval_add eval_C)

private theorem lengths_eq {a b c d : ℕ} (ha : a=c) (hb : b=d) :
    (psRawList a b).length = (psRawList c d).length := by subst c d; rfl

private theorem desc_eq {a b c d q : ℕ} {s : Tape} (ha : a=c) (hb : b=d) :
    (∃ ts : List Tape, List.Forall₂ (Describes q) (psRawList a b) ts ∧
      s = unsigned (psRawListWidth a b) ++ ts.flatten) →
    (∃ ts : List Tape, List.Forall₂ (Describes q) (psRawList c d) ts ∧
      s = unsigned (psRawListWidth c d) ++ ts.flatten) := by subst c d; exact id

theorem psRawList_print (hf : Fast f) (hl : Fast l) :
    Uniform parameters (fun q => psRawListWidth (f q) (l q)) (fun q => psRawList (f q) (l q)) := by
  let u := fun q => if 0<f q then f q else 1
  let p := fun q => if 0<f q then l q else 0
  let D := fun q => psRawList (f q) (l q)
  let A := fun q => psRawList (u q) (p q)
  have hb : Fast (fun q => decide (0<f q)) := nat_lt.comp ((fast_const 0).pair hf)
  have hu : Fast u := A2TM.choose (p:=fun q => 0<f q) hb hf (fast_const 1)
  have hp : Fast p := A2TM.choose (p:=fun q => 0<f q) hb hl (fast_const 0)
  have hm (q) : 0<u q := by unfold u; split <;> omega
  obtain ⟨y,hy,ht⟩ := (uniform_iff parameters A).mp (PSRaw.positive_print hu hp hm)
  have he : Writes (charge parameters D) (query parameters) y := by
    refine hy.reindex id (X+Polynomial.C (psRawList 1 0).length) ?_
    intro t
    rw [eval_add,eval_X,eval_C]
    simp only [charge,id]
    change (psRawList (u t.1) (p t.1)).length + _ + _ ≤ _
    by_cases hi : 0<f t.1
    · have h0 : (A t.1).length = (D t.1).length := lengths_eq (if_pos hi) (if_pos hi)
      change (A t.1).length + _ + _ ≤ _
      rw [h0]
      omega
    · have h0 : (A t.1).length = (psRawList 1 0).length := lengths_eq (if_neg hi) (if_neg hi)
      change (A t.1).length + _ + _ ≤ _
      rw [h0]
      omega
  have hz := (TMPlaceCore.fast_unsigned.comp (fast_const (α:=ℕ) 0)).apply
    (u:=Prod.fst) (binary_k D)
  have hpair := EffectiveLibraryInteger.tuple (f:=y) (g:=fun _ => unsigned 0) he hz
  have hs := EffectiveLibraryInteger.tuple (f:=fun t : ℕ × ℕ => decide (0<f t.1))
    (g:=fun t => (y t,unsigned 0)) (hb.apply (u:=Prod.fst) (binary_k D)) hpair
  have h := fast_id (α:=Bool × Tape × Tape)
  have ho := (h.fst.branch h.snd.fst h.snd.snd).apply
    (u:=fun t : ℕ × ℕ => (decide (0<f t.1),y t,unsigned 0)) hs
  apply (uniform_iff parameters D).mpr
  refine ⟨fun t => if decide (0<f t.1) then y t else unsigned 0,ho,?_⟩
  intro t
  by_cases hi : 0<f t.1
  · dsimp only
    rw [if_pos (decide_eq_true hi)]
    exact desc_eq (a:=u t.1) (b:=p t.1) (c:=f t.1) (d:=l t.1)
      (if_pos hi) (if_pos hi) (ht t)
  · have heq : f t.1 = 0 := by omega
    simp only [describes,D,decide_eq_true_eq,heq,psRawList,Nat.lt_irrefl,
      dite_false,psRawListWidth,Nat.zero_mul]
    exact ⟨[],.nil,by simp⟩

theorem psRawList_reverse_print (hf : Fast f) (hl : Fast l) :
    Uniform parameters (fun q => psRawListWidth (f q) (l q))
      (fun q => dagger (psRawList (f q) (l q))) :=
  TMAdjoint.uniform_dagger (psRawList_print hf hl)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Raw List
section

/-! # Lemma C.1 on arbitrary coherent lists with explicitly generated inverse circuit -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform

open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open BitCircuit (code Encoding)
open NandCompiler (join ket zeros)
open COneLaw (Lists P)
open CBuildBase (RawInput Tick)
open CBuildLists (encoded)
open COneError (scale)
open ElementarySize (IsPolynomial const index)
open scoped Classical
variable {m n L N : ℕ} {f l : ℕ → ℕ}

theorem lemma_C_1_generated :
    Uniform parameters (fun q : ℕ => psRawListWidth q.unpair.1 q.unpair.2)
      (fun q => psRawList q.unpair.1 q.unpair.2) ∧
    Uniform parameters (fun q : ℕ => psRawListWidth q.unpair.1 q.unpair.2)
      (fun q => dagger (psRawList q.unpair.1 q.unpair.2)) ∧
    IsPolynomial psRawListFee ∧
    (∀ m L, psRawListWidth m L + (psRawList m L).length ≤ m*psRawListFee L) ∧
    ∀ m n L, 32*n≤2^L → ∃ R : BlockFlow (psRawListWidth m L),
      R.Implements (psRawList m L) (COne.epsilon n L) ∧
      (PSRaw.reverse R).Implements (dagger (psRawList m L)) (COne.epsilon n L) ∧
      psRawColumns m n L R :=
  ⟨psRawList_print TMPair.unpair.fst TMPair.unpair.snd,
    psRawList_reverse_print TMPair.unpair.fst TMPair.unpair.snd,psRawListFee_poly,
    psRawList_cost,fun m _ _ hN => psRawList_both m hN⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Five Keys
section

/-! # The accumulated error for all routed key digits at either set of contents -/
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

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

variable {α : Type} {b' m' N' : ℕ → ℕ}
open COneLaw (Lists P)
open CTwoSystem (precision)
open COneError (scale scale_pos)
open RefineCode (Keys order)

open ElementarySize (IsPolynomial const index)

open SchurSlice (W)
open FourierSchur.Uniform (Instance params)
variable {F : Circuit (W n+a)}

variable {B : Instance → ℕ} {U : ∀ x : Instance, Circuit (W x.1+B x)}

open GateBounds (short full narrow schur)
open FourierSchur.Uniform (generated statement)
open Recursion (weight)
variable {τ C₀ c₀ K : ℝ} {T₀ : ℕ → ℕ → ℝ}

theorem psDigit_ok_five (hn : 2≤n) (d : ℕ) (hh : h≤4*L) (c : Bool)
    (hW : psLayerRoom n d L≤N) (hN : 32*n≤2^L) :
    ∃ R : BlockFlow N, R.Implements (psDigit hn d hh c hW) (5*(n:ℝ)*scale L) ∧
    ∀ (J : Tableau n d) (K : Keys n h), R.step (basisPad N (psSource J K))
      (psVector N (psSource J K) (psIdeal (RefineLists.lists (psOrderSites c J) K))) := by
  obtain ⟨R,hR,ht⟩ := psEngine_conditional_five
    (E:=fun x : Tableau n d × Keys n h => psSource x.1 x.2)
    (D:=psFetch hn d h L c)
    (s₀:=fun x : Tableau n d × Keys n h => RefineLists.lists (psOrderSites c x.1) x.2)
    (psSpan_pos hn d h) (Nat.lt_of_lt_of_le (by decide : 0<2) hn) ((psLayerRoom_query hn d hh c).trans hW)
    psSource_injective (fun x => psFetch_run hn c x.1 x.2 L) hN
  exact ⟨R,hR,fun J K => ht (J,K)⟩

theorem psLayer_ok_five (hn : 2≤n) (d : ℕ) (hh : h≤4*L) (c : Bool)
    (hW : psLayerRoom n d L≤N) (hN : 32*n≤2^L) :
    ∃ R : BlockFlow N, R.Implements (psLayer hn d hh c hW) (5*(n:ℝ)*scale L) ∧
    ∀ (J : Tableau n d) (K : Keys n h), R.step (basisPad N (psSource J K))
      (psAccumBranch N c J K) := by
  obtain ⟨R,hR,ht⟩ := psDigit_ok_five hn d hh c hW hN
  have hw := (psLayerRoom_append n d hh).trans hW
  let A := psAppendCodec n d h c hn hw
  refine ⟨_,(hR.append (BlockFlow.strict_ok A)).mono (by rw [add_zero]),?_⟩
  intro J K
  refine ⟨_,ht J K,?_⟩
  let e := Equiv.arrowCongr (order (psOrderSites c J) K).symm (Equiv.refl Bool)
  change run A (psVector _ _ _) = _
  rw [psVector,← Equiv.sum_comp e,map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [map_smul]
  exact congrArg (fun v => psIdeal (RefineLists.lists (psOrderSites c J) K) (e z) • v) (psAppendCodec_run hn c J K z hw)

theorem psKeysProgram_ok_five (hn : 2≤n) (d L : ℕ) (c : Bool) (hW : psLayerRoom n d L≤N)
    (hl : 32*n≤2^L) :
    ∃ R : BlockFlow N,
      R.Implements (psKeysProgram hn d L c hW) (↑(4*L:ℕ)*(5*(n:ℝ)*scale L)) ∧
      ∀ J : Tableau n d, R.step (basisPad N (decodeData J)) (psAccumState N (4*L) c J) := by
  apply psAccum_range c (psKeyRow hn d L c hW)
  intro h hh
  have he : psKeyRow hn d L c hW h = psLayer hn d hh.le c hW := by
    unfold psKeyRow
    congr 1
    exact min_eq_left hh.le
  rw [he]
  exact psLayer_ok_five hn d hh.le c hW hl

theorem psKeysProgram_close_five (hn : 2≤n) (d L : ℕ) (c : Bool) (hW : psLayerRoom n d L≤N)
    (hl : 32*n≤2^L) :
    psKeysClose n d (4*L) c (psKeysProgram hn d L c hW) (↑(4*L:ℕ)*(5*(n:ℝ)*scale L)) := by
  obtain ⟨R,hr,hs⟩ := psKeysProgram_ok_five hn d L c hW hl
  intro J
  simpa only [pcInput_norm,mul_one] using hr _ _ (hs J)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Positive Least
section

/-! # The least admissible power of two for every real precision -/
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

open NandCompiler (ket join zeros left right join_left join_right)
open BitCircuit (code)
open GridFlagAux Control ShuffleLift
open SchurControl (carry)
open SmallCycleControl (bits)
open Tableaux (Shape SSYT SYT Cell SchurLabel Word Refines content letters)
open scoped InnerProductSpace
variable {a b d w j r p q i h z : ℕ} {δ ε : ℝ}
variable {V X Y : ℕ → ℕ} {v : ℕ → Bool}
variable {n' d' a' p' t' h' : ℕ → ℕ}

open LabelConversion (Packed Tableau)
variable {L s e c : ℕ} {r' w' L' e' c' : ℕ → ℕ}

variable {α : Type} {b' m' N' : ℕ → ℕ}
open COneLaw (Lists P)
open CTwoSystem (precision)
open COneError (scale scale_pos)
open RefineCode (Keys order)

open ElementarySize (IsPolynomial const index)

open SchurSlice (W)
open FourierSchur.Uniform (Instance params)
variable {F : Circuit (W n+a)}

variable {B : Instance → ℕ} {U : ∀ x : Instance, Circuit (W x.1+B x)}

open GateBounds (short full narrow schur)
open FourierSchur.Uniform (generated statement)
open Recursion (weight)
variable {τ C₀ c₀ K : ℝ} {T₀ : ℕ → ℕ → ℝ}

/-- The integer request specifies the threshold for Algorithm 4.2 directly. -/
def psThreshold (n : ℕ) (ε : ℝ) := ⌈32*(n:ℝ)/ε⌉₊
def psLeast (q : ℕ) := Nat.clog 2 q

theorem psLeast_small {f : ℕ → ℕ} (h : Fast f) : Small (fun i => psLeast (f i)) := by
  have he (k : ℕ) : psLeast k = bits (k-1) := by
    change Nat.clog 2 k = Nat.clog 2 (k-1+1)
    cases k <;> simp
  simp only [he]
  exact bits_small.comp (nat_sub.comp (h.pair (fast_const 1)))

theorem psLeast_minimum (n : ℕ) (ε : ℝ) :
    IsLeast {N : ℕ | 32*(n:ℝ)/ε ≤ N ∧ ∃ j : ℕ, N = 2^j} (2^psLeast (psThreshold n ε)) := by
  have h (j : ℕ) : psLeast (psThreshold n ε)≤j ↔ 32*(n:ℝ)/ε ≤ ((2^j:ℕ):ℝ) := by
    rw [psLeast,Nat.clog_le_iff_le_pow (by decide),psThreshold,Nat.ceil_le]
  refine ⟨⟨(h _).mp le_rfl,_,rfl⟩,?_⟩
  rintro N ⟨hx,j,rfl⟩
  exact Nat.pow_le_pow_right (by decide) ((h j).mpr hx)

theorem psLeast_size (n : ℕ) (ε : ℝ) :
    32*(n:ℝ)/ε ≤ (2:ℝ)^psLeast (psThreshold n ε) := by
  exact_mod_cast (psLeast_minimum n ε).1.1

theorem psLeast_capacity (n : ℕ) (he : 0<ε) (hu : ε≤1/10) :
    32*n≤2^psLeast (psThreshold n ε) := by
  have hw := psLeast_size n ε
  have h : 32*(n:ℝ) ≤ 32*(n:ℝ)/ε :=
    le_div_self (by positivity) he (by linarith)
  exact_mod_cast h.trans hw

theorem psLeast_dominated (n : ℕ) (ε : ℝ) :
    psLeast (psThreshold n ε) ≤ psClock n (6*⌈1/ε⌉₊) := by
  apply le_trans _ (psExactClock_dominated n ⌈1/ε⌉₊)
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
  refine le_trans ?_ (psExactClock_size n ⌈1/ε⌉₊)
  rw [psThreshold,Nat.ceil_le,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  simpa only [←mul_div_assoc,mul_one] using
    mul_le_mul_of_nonneg_left (Nat.le_ceil (1/ε)) (by positivity : 0≤32*(n:ℝ))

theorem psThreshold_reciprocal (n q : ℕ) :
    psLeast (psThreshold n (1/(q:ℝ))) = psExactClock n q := by
  rw [psLeast,psThreshold,div_div_eq_mul_div,div_one,← Nat.cast_ofNat (n:=32),← Nat.cast_mul,← Nat.cast_mul,
    Nat.ceil_natCast]
  rfl

end FourierSchur.SmallUniform

end
end
