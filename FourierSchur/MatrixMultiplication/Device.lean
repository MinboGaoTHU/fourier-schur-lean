import FourierSchur.MatrixMultiplication.Supplied
import FourierSchur.ExteriorPowers.ExteriorFlowOrbitCharge
import FourierSchur.TensorPowers.SegmentBatch
import FourierSchur.Workspace.Rate
import FourierSchur.AlphabetCircuits.GridSurround
import FourierSchur.AlphabetCircuits.FanRequest
import FourierSchur.TensorPowers.Depth
import FourierSchur.TensorPowers.Diagonal
import FourierSchur.CollectiveSwaps.WideBranches
import FourierSchur.Workspace.PrintMass
import FourierSchur.CollectiveSwaps.WideOutput
import FourierSchur.CollectiveSwaps.Envelope
import FourierSchur.PulseCircuits.RegisterLoadingFrontTM
import FourierSchur.Recursion.Direct
import FourierSchur.TensorPowers.Rate
import FourierSchur.PulseGeneration.BookFineFullPhysical
import FourierSchur.ExteriorPowers.ExteriorTintClock
import FourierSchur.PulseGeneration.BookPulseStep

-- Main Horner Device
section

/-! The matrix product is fixed once for the exponent. Every other input,
including both word lengths and the reciprocal accuracy, is read in binary.
The clean reverse operation uses the adjoint of exactly the printed gates. -/
set_option autoImplicit false
set_option maxHeartbeats 281000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.MainHorner.Device

open Model Model.Generation EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
open ElementarySize (IsPolynomial)
open ShearGatesBudget (parameter)
open MainTensor (scale_one scale_dim cutoff cutoff_large cutoff_two cutoff_small scale_accuracy
  counts countSpan reverse_error)
open TensorCall (Sample controlled)
open DigitalPulse.Edge
open DigitalPulse.Edge.Binary (matrix result)
open OriginalAlphabet.Hot.Actual (pair_nat)
open scoped Classical ShearGatesPhysical

variable {L a p d q N : ℕ} {τ : ℝ} {l f u r g : ℕ → ℕ}

def key (L a p d q : ℕ) := Nat.pair L (Nat.pair a (Nat.pair p (Nat.pair d q)))
def len (x : ℕ) := x.unpair.1
def dim (x : ℕ) := max 2 x.unpair.2.unpair.1
def bits (x : ℕ) := max 1 x.unpair.2.unpair.2.unpair.1
def frac (x : ℕ) := min x.unpair.2.unpair.2.unpair.2.unpair.1 (bits x)
def goal (x : ℕ) := x.unpair.2.unpair.2.unpair.2.unpair.2

theorem key_fast (hL : Fast l) (ha : Fast f) (hp : Fast u) (hd : Fast r) (hq : Fast g) :
    Fast (fun i => key (l i) (f i) (u i) (r i) (g i)) :=
  pair_nat hL (pair_nat ha (pair_nat hp (pair_nat hd hq)))

theorem dim_pos (x : ℕ) : 2 ≤ dim x := le_max_left _ _
theorem bits_pos (x : ℕ) : 0 < bits x := le_max_left 1 _
theorem frac_le (x : ℕ) : frac x ≤ bits x := min_le_right _ _

theorem unpack (L : ℕ) (ha : 2 ≤ a) (hp : 0 < p) (hd : d ≤ p) (q : ℕ) :
    let x := key L a p d q
    len x = L ∧ dim x = a ∧ bits x = p ∧ frac x = d ∧ goal x = q := by
  simp [key,len,dim,bits,frac,goal,max_eq_right ha,max_eq_right (show 1 ≤ p from hp),min_eq_left hd]

def product (hτ : Rank.omega < τ) : MainShear.Family τ :=
  (Tables.product_exists hτ).choose

theorem product_table (hτ : Rank.omega < τ) :
    ∃ p q : ℕ, ∃ (hq : 0 < q) (hp : Rank.omega < (p:ℝ)/q),
      (p:ℝ)/q < τ ∧ ∀ n w (hn : 0 < n) (hw : 0 < w),
        (product hτ).low hn hw = (Tables.select p q hq hp).low hn hw :=
  (Tables.product_exists hτ).choose_spec

variable (F : MainShear.Family τ)

def wires (x : ℕ) :=
  shearWidth F mdDriver (dim_pos x) (bits_pos x)
    (cutoff_two (dim x) (goal x)) (len x) (frac x)

def gates (x : ℕ) : Circuit (wires F x) :=
  shear F mdDriver (dim_pos x) (bits_pos x)
    (cutoff_two (dim x) (goal x)) (len x) (frac x)

theorem fit (ha : 2 ≤ a) (q : ℕ) :
    LinearOccupationSort.bits (MainShearEnd.modes a) ≤ cutoff a q+1 :=
  MainShearEnd.bits_fit (MainHorner.dim_pos ha) (by norm_num : (0:ℝ) ≤ 1)
    (scale_one a q) (scale_dim a q) (cutoff_large a q)

theorem generated :
    Uniform parameters (wires F) (gates F) ∧
    Uniform parameters (wires F) (fun x => dagger (gates F x)) := by
  have hs := TMPair.unpair.snd
  have ht := TMPair.unpair.comp hs
  have hu := TMPair.unpair.comp ht.snd
  have hv := TMPair.unpair.comp hu.snd
  have ha : Fast dim := max_fast (fast_const 2) ht.fst
  have hp : Fast bits := max_fast (fast_const 1) hu.fst
  have hd : Fast frac := PositiveFixed.min_fast hv.fst hp
  have hq : Fast goal := hv.snd
  have H : Uniform parameters (wires F) (gates F) :=
    shear_binary F mdDriver (l:=len) TMPair.unpair.fst ha hp
      (cutoff_small ha hq) hd dim_pos bits_pos (fun x => cutoff_two (dim x) (goal x))
      (fun x => fit (dim_pos x) (goal x)) frac_le
  exact ⟨H,TMAdjoint.uniform_dagger H⟩

theorem controlled_print :
    Uniform parameters (fun x => wires F x + wires F x) (fun x => Echo.twin (gates F x)) ∧
    Uniform parameters (fun x => wires F x + wires F x+1)
      (fun x => Echo.Local.trigger (gates F x)) ∧
    Uniform parameters (fun x => wires F x + wires F x+1)
      (fun x => dagger (Echo.Local.trigger (gates F x))) ∧
    ∀ x, PulseSparsePlace.Controls (Echo.twin (gates F x)) (Echo.Local.trigger (gates F x)) ∧
      (Echo.twin (gates F x)).length = 2*(gates F x).length ∧
      (Echo.Local.trigger (gates F x)).length ≤ 30*(gates F x).length :=
  Echo.Local.compiler (generated F).1

def Correct (L a p d q : ℕ) (C : Circuit N) : Prop :=
  ∀ [NeZero L] (ha : 2 ≤ a),
    ∃ hs : result a p + countSpan L a ≤ N, ∀ w : Sample L a p d,
      let src := ReachPad hs (controlled matrix (counts ha ∘ w.src) w.weight)
      let dst := ReachPad hs (controlled matrix (counts ha ∘ w.dst) w.weight)
      ‖run C src - dst‖ ≤ 1/(q:ℝ) ∧ ‖run (dagger C) dst - src‖ ≤ 1/(q:ℝ)

attribute [local irreducible] len dim bits frac goal cutoff mdDriver
theorem correct_of_action {a p d q L : ℕ} (C : Circuit N) (ε : ℝ)
    (h : ∀ [NeZero L] (ha : 2 ≤ a), MainTensor.shearAction L p d ha C ε)
    (he : ε ≤ 1/(q:ℝ)) : Correct L a p d q C := by
  intro hL ha
  obtain ⟨hs,hS⟩ := h ha
  refine ⟨hs,fun w => ?_⟩
  have hx := (hS w).trans he
  exact ⟨hx,reverse_error C hx⟩

theorem exact_request (x : ℕ) (hl : len x ≤ (dim x)^2)
    (hq : 0 < goal x) :
    Correct (len x) (dim x) (bits x) (frac x) (goal x) (gates F x) := by
  refine correct_of_action (gates F x) _ ?_ (scale_accuracy (dim x) hq)
  intro hL ha
  unfold gates
  exact shear_ok F mdDriver ha (bits_pos x)
    (cutoff_two (dim x) (goal x)) (frac x) hl (by norm_num : (0:ℝ) ≤ 1)
    (scale_one (dim x) (goal x)) (scale_dim (dim x) (goal x))
    (cutoff_large (dim x) (goal x))

def Charged (τ : ℝ) (P : ℕ → ℕ) (a p q : ℕ) (C : Circuit N) : Prop :=
  ((N+C.length:ℕ):ℝ) ≤ (a:ℝ)^τ * (P (parameter a p (cutoff a q)):ℝ) ∧
  ((N+(dagger C).length:ℕ):ℝ) ≤ (a:ℝ)^τ * (P (parameter a p (cutoff a q)):ℝ)

theorem charge (hτ : Rank.omega < τ) :
    ∃ P, IsPolynomial P ∧ ∀ x, len x ≤ (dim x)^2 →
      Charged τ P (dim x) (bits x) (goal x) (gates F x) := by
  obtain ⟨P,hP,h⟩ := shear_cost F mdDriver hτ
  refine ⟨P,hP,fun x hl => ?_⟩
  have hc := h (dim x) (bits x) (cutoff (dim x) (goal x)) (len x) (frac x)
    (dim_pos x) (bits_pos x) (cutoff_two (dim x) (goal x)) hl
    (frac_le x) (fit (dim_pos x) (goal x))
  unfold Charged
  rw [dagger_cost]
  exact ⟨hc,hc⟩

theorem physical_for (hτ : Rank.omega < τ) :
    ∃ P, IsPolynomial P ∧ Uniform parameters (wires F) (gates F) ∧
      Uniform parameters (wires F) (fun x => dagger (gates F x)) ∧
      ∀ L a p d q, 0 < L → L ≤ a^2 → 2 ≤ a → 0 < p → d ≤ p → 0 < q →
        let C := gates F (key L a p d q)
        Correct L a p d q C ∧ Charged τ P a p q C := by
  obtain ⟨P,hP,h⟩ := charge F hτ
  obtain ⟨hf,hr⟩ := generated F
  refine ⟨P,hP,hf,hr,?_⟩
  intro L a p d q _ hl ha hp hd hq
  obtain ⟨e₁,e₂,e₃,e₄,e₅⟩ := unpack L ha hp hd q
  have deliver (x : ℕ) (j : len x = L) (i : dim x = a) (b : bits x = p)
      (k : frac x = d) (m : goal x = q) :
      Correct L a p d q (gates F x) ∧ Charged τ P a p q (gates F x) := by
    subst L a p d q
    exact ⟨exact_request F x hl hq,h x hl⟩
  exact deliver _ e₁ e₂ e₃ e₄ e₅

theorem physical_shear (hτ : Rank.omega < τ) :
    ∃ P, IsPolynomial P ∧ Uniform parameters (wires (product hτ)) (gates (product hτ)) ∧
      Uniform parameters (wires (product hτ)) (fun x => dagger (gates (product hτ) x)) ∧
      ∀ L a p d q, 0 < L → L ≤ a^2 → 2 ≤ a → 0 < p → d ≤ p → 0 < q →
        let C := gates (product hτ) (key L a p d q)
        Correct L a p d q C ∧ Charged τ P a p q C :=
  physical_for (product hτ) hτ

end FourierSchur.MainHorner.Device

end
end

-- Main Tensor Binary Device
section

/-! A single binary program of the compressed tensor schedule, with recycled
workspace. The key has six integer components as in Binary.answer. The
alphabet is clipped below at two for malformed inputs and the tolerance is
1/(q+1), so the running time is defined even for q = 0. -/
set_option autoImplicit false
set_option maxHeartbeats 252000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.MainTensor.Binary
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open ElementarySize (IsPolynomial)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
variable {τ : ℝ} (hτ : Rank.omega < τ)

def alphabet (z : ℕ) := max 2 (a z)
theorem letters (z : ℕ) : 2 ≤ alphabet z := le_max_left _ _
theorem word_bits (z : ℕ) : 0 < fractionAt (v z)+3 := by omega

def cols (z : ℕ) :=
  substitution (compact hτ) countDriver psRootExtra (letters z) (word_bits z)
    (fractionAt (v z)) (target (alphabet z) (s (τ-2) z) (v z)) (s (τ-2) z)

def program (z : ℕ) : Circuit (cols hτ z) :=
  substitute (compact hτ) countDriver psRoot (letters z) (word_bits z)
    (fractionAt (v z)) (target (alphabet z) (s (τ-2) z) (v z)) (s (τ-2) z)

def body (z : ℕ) :=
  substitute (compact hτ) countDriver omitted (letters z) (word_bits z)
    (fractionAt (v z)) (target (alphabet z) (s (τ-2) z) (v z)) (s (τ-2) z)

def queries (p : ℝ) (z : ℕ) := keys (alphabet z) (s p z) (v z)

theorem printed : Fast (cols hτ) ∧ Uniform parameters (cols hτ) (program hτ) ∧
    Uniform parameters (cols hτ) (fun z => dagger (program hτ z)) := by
  obtain ⟨ha,hs,hv,_⟩ := inputs (τ-2)
  have hk : Fast alphabet := max_fast (fast_const 2) ha
  have hd : Small (fun z => fractionAt (v z)) :=
    (((Small.const 5).mul hv).add (Small.const 1)).add
      (((Small.const 2).mul hv).add (Small.const 4))
  have hp := hd.add (Small.const 3)
  have hq := target_fast hk hs hv
  have hg := substitute_uniform (compact hτ) countDriver hk hp hd hq hs letters word_bits psRoot_uniform
  exact ⟨substitution_fast (compact hτ) countDriver (B:=psRootExtra)
    hk hp hd hq hs letters word_bits psRootExtra_fast,hg,TMAdjoint.uniform_dagger hg⟩

theorem accuracy (z : ℕ) :
    acts ((alphabet z)^2) (fractionAt (v z)+3) (fractionAt (v z)) (letters z)
      (program hτ z) (1/((q z:ℝ)+1)) := by
  refine acts_mono (substitute_at (compact hτ) countDriver (U:=psRoot) (letters z)
    (word_bits z) (fractionAt (v z)) (s (τ-2) z) (v z) ?_) (answer_error z)
  intro i hi
  have := target_large (alphabet z) (s (τ-2) z) (v z)
  exact psRoot_oracle _ _ _ (child_range hi).1 (letters z) (by omega)

attribute [local irreducible] a s v j Nat.unpair
theorem query_at (p : ℝ) (z : ℕ) (ha : 2 ≤ a z) :
    (answer p z).1 = (queries p z).length ∧
      (queries p z)[j z]? = (if j z < (answer p z).1 then some (answer p z).2 else none) := by
  rw [queries,alphabet,max_eq_right ha]
  exact ⟨(query_count (a z) (s p z) (v z)).symm,query_index (a z) (s p z) (v z) (j z)⟩

theorem price (z : ℕ) :
    (program hτ z).length =
      (body hτ z).length + ((queries (τ-2) z).map (fun x => (psRoot x).length)).sum :=
  gate_equation (compact hτ) countDriver psRoot (letters z) (word_bits z) (fractionAt (v z))
    (s (τ-2) z) (v z)

def bits (z : ℕ) := totalBits (clock (m z) (b z) (a z) (q z)) + 1

theorem room (z : ℕ) : Nat.clog 2 (alphabet z) ≤ bits z ∧ v z ≤ bits z := by
  have hv : v z ≤ bits z := (answer_size z).trans (Nat.le_succ _)
  refine ⟨?_,hv⟩
  unfold alphabet
  rcases le_total 2 (a z) with h | h
  · rw [max_eq_right h]
    exact (answer_depth z).1.trans hv
  · rw [max_eq_left h]
    exact (by decide : Nat.clog 2 2 ≤ 1).trans (Nat.succ_pos _)

theorem space :
    ∃ P : Polynomial ℕ, ∀ z, cols hτ z ≤ (alphabet z)^2 * P.eval (bits z) := by
  obtain ⟨P,h⟩ := compact_root (compact hτ) countDriver (compact_fit hτ)
  exact ⟨P,fun z => h (letters z) (s (τ-2) z) (room z).1 (room z).2⟩

theorem fees :
    ∃ P G, IsPolynomial P ∧ IsPolynomial G ∧ ∀ z,
      let n := alphabet z
      let h := s (τ-2) z
      ((program hτ z).length:ℝ) ≤
        (((n^2/max 1 h:ℕ):ℝ)+2) * ((n:ℝ)^τ * (P (bits z):ℝ)) +
        4 * (n:ℝ)^2 * ((min (max 1 h) (n^2):ℕ):ℝ)^3 * (G (bits z):ℝ) := by
  obtain ⟨P,hP,h⟩ := outside_cost (compact hτ) countDriver (dispatch_exponent hτ)
  obtain ⟨G,hG,g⟩ := root_table
  refine ⟨P,G,hP,hG,?_⟩
  intro z n t
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (by have : 2 ≤ n := letters z; omega : 1 ≤ n)
  rw [price,Nat.cast_add,Nat.cast_list_sum,List.map_map]
  refine add_le_add ((h (letters z) t (room z).1 (room z).2).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hn (min_le_left τ 3)) (Nat.cast_nonneg _)) (add_nonneg (Nat.cast_nonneg _) (by norm_num)))) ?_
  have he (x : pvParameter) : (psRoot x).length = (rootQFT x).length :=
    cast_length (psRootWidth x) (rootQFT x)
  simp only [Function.comp_def,he]
  exact (g t (room z).1 (room z).2).2

open SchurSlice (W)

theorem recursive_action {B : pvParameter → ℕ}
    (U : ∀ x : pvParameter, Circuit (W x.1+B x))
    {L M H X n : ℕ} (hm : 2 ≤ M) (hX : 2 ≤ X) (hL : Nat.clog 2 M ≤ L)
    (hn : 2 ≤ n) (hN : Nat.clog 2 n ≤ L)
    (hu : ∀ z ∈ keys n (binarySegment M H X) (depthBits L M),
      narrowAt z.1 (U z) ((2:ℝ)^depthBits L z.1)⁻¹) :
    let d := depthBits L M
    let t := binarySegment M H X
    acts (n^2) (fractionAt d+3) (fractionAt d) hn
      (substitute (compact hτ) countDriver (diagonal U) hn
        (by omega : 0 < fractionAt d+3) (fractionAt d) (target n t d) t) ((2:ℝ)^d)⁻¹ := by
  intro d t
  refine diagonal_acts (compact hτ) countDriver (U:=U) hn
    (by omega : 0 < fractionAt d+3) (fractionAt d) t d ?_
  intro i hi
  have hz : (i,i,3*target n t d) ∈ keys n t d := List.mem_map.mpr ⟨(i,i),hi,rfl⟩
  intro x y hxy hx
  exact (hu _ hz x y hxy hx).trans (child_error (w:=H) hm hX hL hN hz)

theorem exponential_action {B : pvParameter → ℕ}
    (U : ∀ x : pvParameter, Circuit (W x.1+B x))
    {A c : ℝ} {L n : ℕ} (hA : 0 ≤ A) (hL : 1 ≤ L) (hn : 2 ≤ n)
    (hN : (n:ℝ) ≤ Real.exp (c*L)) (t : ℕ)
    (hu : ∀ z ∈ keys n t (precisionRate A*L),
      narrowAt z.1 (U z) (Real.exp (-(A+increment c)*L))) :
    let d := precisionRate A*L
    acts (n^2) (fractionAt d+3) (fractionAt d) hn
      (substitute (compact hτ) countDriver (diagonal U) hn
        (by omega : 0 < fractionAt d+3) (fractionAt d) (target n t d) t) (Real.exp (-A*L)) := by
  intro d
  refine acts_mono (diagonal_acts (compact hτ) countDriver (U:=U) hn
    (by omega : 0 < fractionAt d+3) (fractionAt d) t d ?_) (precision_error hA L)
  intro i hi
  have hz : (i,i,3*target n t d) ∈ keys n t d := List.mem_map.mpr ⟨(i,i),hi,rfl⟩
  intro x y hxy hx
  exact (hu _ hz x y hxy hx).trans (segment_suffices hA hL hN t)

end FourierSchur.MainTensor.Binary

end
end

-- Main Tensor Pulse Exact
section

/-! Exact action, printability and Fourier charge of the same dense word
exposed to the pulse-slot installer by compactSource. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7100
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open ClockLift.Request (capacity)
open Fan.Request (depth)
open Device (cap)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open SmallEraseTM (parameters)
open ElementarySize (IsPolynomial)
variable {τ : ℝ} (hτ : Rank.omega < τ)

theorem compactSource_word (A a : ℝ) (z : ℕ) :
    (compactSource hτ).word A a z =
      MainInstall.Tensor.program (compact hτ) countDriver psRoot stride
        (compact_ready hτ).choose A a z := rfl

theorem compactSource_acts (A a : ℝ) (z : ℕ) :
    let d := depth A a z
    acts ((capacity z)^2) (fractionAt d+3) (fractionAt d) (cap z)
      ((compactSource hτ).word A a z) ((2:ℝ)^d)⁻¹ :=
  MainInstall.Tensor.acts (z:=z) (A:=A) (a:=a) (compact hτ) countDriver psRoot (compact_ready hτ).choose
    (MainInstall.Tensor.children_of_oracle psRoot psRoot_oracle stride z _)

theorem compactSource_binary (A a : ℝ) :
    Fast ((compactSource hτ).cols A a) ∧
    Uniform parameters ((compactSource hτ).cols A a) ((compactSource hτ).word A a) ∧
    Uniform parameters ((compactSource hτ).cols A a)
      (fun z => dagger ((compactSource hτ).word A a z)) :=
  ⟨(compactSource_fast hτ).size A a,(compactSource hτ).print A a,
    TMAdjoint.uniform_dagger ((compactSource hτ).print A a)⟩

def outerWord (z d : ℕ) :=
  MainInstall.Tensor.raw (compact hτ) countDriver omitted stride z d

def fourierCount (z d : ℕ) :=
  ((keys (capacity z) (stride z) d).map (fun q => (psRoot q).length)).sum

theorem compactSource_length (A a : ℝ) (z : ℕ) :
    let d := depth A a z
    ((compactSource hτ).word A a z).length =
      2*(d+1) + ((outerWord hτ z d).length + fourierCount z d) := by
  intro d
  refine (MainInstall.Tensor.length (compact hτ) countDriver psRoot (compact_ready hτ).choose stride A a z).trans ?_
  exact congrArg (2*(d+1) + ·) (gate_equation (compact hτ) countDriver psRoot
    (cap z) (MainInstall.Tensor.positive d) (fractionAt d) (stride z) d)

theorem compactSource_inverse_length (A a : ℝ) (z : ℕ) :
    let d := depth A a z
    (dagger ((compactSource hτ).word A a z)).length =
      2*(d+1) + ((outerWord hτ z d).length + fourierCount z d) := by
  intro d
  rw [pvDagger_length]
  exact compactSource_length hτ A a z

theorem compactSource_local_bound :
    ∃ G, IsPolynomial G ∧ ∀ z d,
      ((outerWord hτ z d).length:ℝ) ≤
        ((((capacity z)^2/max 1 (stride z):ℕ):ℝ)+2) *
          ((capacity z:ℝ)^τ * (G (MainInstall.Tensor.radius z d):ℝ)) := by
  obtain ⟨G,hG,h⟩ := outside_cost (compact hτ) countDriver (dispatch_exponent hτ)
  refine ⟨G,hG,?_⟩
  intro z d
  have hb : (1:ℝ) ≤ capacity z := by exact_mod_cast (by have := cap z; omega : 1 ≤ capacity z)
  have hu := h (v:=d) (R:=MainInstall.Tensor.radius z d) (cap z) (stride z)
    (le_max_right ..) (le_max_left ..)
  exact hu.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hb (min_le_left τ 3)) (Nat.cast_nonneg _))
    (add_nonneg (Nat.cast_nonneg _) (by norm_num)))

end FourierSchur.MainTensor

end
end

-- Main Tensor Actual
section

/-! A fixed installed device has a physical four-call profile and printed
execution at all capacities. Its local node supports the binary schedule
with the same token multiplicities. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainTensor
open Model QueryPhysical OriginalAlphabet OriginalAlphabet.ClockLift
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open TransformReduction (Machine)
open MainPhysical (whole exact_pool execution)
open ClockLift.Request (capacity)
open Fan.Request (depth)
open Device (cap)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)

theorem installed_node {τ : ℝ} (hτ : Rank.omega < τ) :
    let cpu := compactSource hτ
    let market := poolWith (engine:=cpu) 1 10 growthRate
    ∃ (V T : Machine) (G R : Polynomial ℕ) (t K e : ℕ),
      2 ≤ t ∧ InteractionLayerNext.Printed V ∧ exact_pool V market G R t K ∧
      EffectiveLibraryBits.Fast (fun q => (T q).1) ∧
      InteractionLayerNext.Layer61 V T t K e ∧ InteractionLayerNext.Rows52 V T t K e ∧
      execution V T K e ∧ whole V T market K e ∧ actual_cover V T market K e (τ-2) ∧
      ∀ (A a : ℝ) (z : ℕ),
        let d := depth A a z
        acts ((capacity z)^2) (fractionAt d+3) (fractionAt d) (cap z) (cpu.word A a z)
          ((2:ℝ)^d)⁻¹ ∧
        (cpu.word A a z).length =
          2*(d+1) + ((outerWord hτ z d).length + fourierCount z d) := by
  intro cpu market
  obtain ⟨V,T,G,R,t,K,e,ht,hv,hs,hf,hl,hr,hx,_,hw,hn⟩ := MainPhysical.tensor_network hτ
  have hp : 0 < τ-2 := by linarith [Rank.two_le_omega]
  exact ⟨V,T,G,R,t,K,e,ht,hv,hs,hf,hl,hr,hx,hw,cover_node hp hn,
    fun A a z => ⟨compactSource_acts hτ A a z,compactSource_length hτ A a z⟩⟩

end FourierSchur.MainTensor

end
end

-- Exterior Flow Widen Base
section

/-! With no recursive oracle, a polynomial-size swap printer is
available directly. Every generated subrequest is priced on the same word. -/
set_option autoImplicit false
set_option maxHeartbeats 252000
set_option maxRecDepth 6550
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange.Pad
open Model (Circuit)
open SmallUniform (index_fast max_fast)
open EffectiveLibraryBits EffectiveLibraryTime Computability
open OriginalAlphabet.GridPrinter (fmul)
open PulseSlot.Variable.Physical.Digit.Unified (Generated scale)
open ExteriorJoin (SwapAction)
open ExteriorMask (Family relax supply_paid)
open MainSwap (Hypothesis precision)
variable {τ : ℝ} {V : Family} {c : ℕ}

def writer (V : Family) (c z : ℕ) :=
  let b := (Nat.unpair z).1
  let q := (Nat.unpair z).2
  issue V c b (exponent b q) (precision b q)

theorem writer_print
    (hV : ∀ B T : ℕ → ℕ, Fast B → Fast T → Generated (fun z => V (B z) (T z))) (c : ℕ) :
    Generated (writer V c) := by
  have he : Fast (fun z => exponent (Nat.unpair z).1 (Nat.unpair z).2) :=
    index_fast.comp (max_fast TMPair.unpair.fst TMPair.unpair.snd)
  exact issue_print hV c TMPair.unpair.fst he (fmul (fast_const 16) he)

def Tariff (τ : ℝ) (V : Family) (c : ℕ) (P : Polynomial ℕ) :=
  ∀ b t : ℕ, 2 ≤ b → 1 ≤ t → (b:ℝ) ≤ Real.exp t →
    ((V b (2*t)).2.length:ℝ) ≤ (b:ℝ)^τ * (P.eval t:ℕ) ∧
    SwapAction (V b (2*t)).2 (c*(2*t)) (b^2) b (Real.exp (-((2*t:ℕ):ℝ)))

attribute [local irreducible] issue exponent precision Nat.unpair SwapAction
theorem hypothesis {P : Polynomial ℕ} (hτ : 0 ≤ τ) (hc : 32 ≤ c)
    (hV : ∀ B T : ℕ → ℕ, Fast B → Fast T → Generated (fun z => V (B z) (T z)))
    (h : Tariff τ V c P) :
    Hypothesis τ := by
  obtain ⟨C,d,hC,hl⟩ := logarithmic (tariff c P)
  refine ⟨fun z => (writer V c z).1,fun z => (writer V c z).2,C,d,hC,(writer_print hV c).2.1,?_⟩
  intro b q hb hq
  obtain ⟨ht,he,hε⟩ := range hb hq
  obtain ⟨hlen,hact⟩ := h b (exponent b q) hb ht he
  have hw : writer V c (Nat.pair b q) = issue V c b (exponent b q) (precision b q) := by
    unfold writer
    rw [Nat.unpair_pair]
  dsimp only
  rw [hw]
  refine ⟨(issue_length hτ (b:=b) (t:=exponent b q) (by omega) hlen _ _).trans
    (mul_le_mul_of_nonneg_left (hl _ _ hb hq) (by positivity)),?_⟩
  refine relax (issue_action (by omega) ht he (show 16*exponent b q ≤ precision b q by unfold precision exponent; exact le_rfl) ?_ hact) hε
  unfold precision exponent
  exact Nat.mul_le_mul (by omega : 16 ≤ c) (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))

theorem quintic : Hypothesis 5 := by
  obtain ⟨c,s,_,V,G,R,hc,_,hv,h⟩ := supply_paid
  let P := (G+2*(G+G*R)).comp (Polynomial.C (scale 4*s*2)*Polynomial.X)
  refine hypothesis (P:=P) (by norm_num) hc hv ?_
  intro b t hb ht he
  have hj : (b:ℝ) ≤ Real.exp (2*((2*t:ℕ):ℝ)) := by
    refine he.trans (Real.exp_le_exp.mpr ?_)
    push_cast
    linarith [show (0:ℝ) ≤ t by positivity]
  obtain ⟨_,ha,_,hl⟩ := h b (2*t) (by omega) (by omega) hj
  refine ⟨?_,ha⟩
  have hh : (V b (2*t)).2.length ≤ b^5 * P.eval t := by
    refine (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (hl.trans_eq ?_))
    simp only [P,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      Nat.mul_assoc]
    ring
  rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast] <;> exact_mod_cast hh

end FourierSchur.ExteriorFlow.Exchange.Pad

end
end

-- Exterior Flow Orbit Book
section

/-! The square-space family can also be used at the original
reciprocal-accuracy interface of Corollary I.2. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange
open Model (Circuit)
open SmallUniform (uniform_reindex)
open EffectiveLibraryBits EffectiveLibraryTime Computability
open MainSwap (Hypothesis price)
open PulseSlot.Variable.Physical.Digit.Unified (Generated)
variable {p q : ℝ}

theorem Book.mono (h : Book p) (hpq : p ≤ q) : Book q := by
  obtain ⟨C,d,P,w,D,hC,hw,hw₁,hD,hD',h,hs⟩ := h
  refine ⟨C,d,P,w,D,hC,hw,hw₁,hD,hD',?_,hs⟩
  intro b t hb ht he
  obtain ⟨hl,ha⟩ := h b t hb ht he
  exact ⟨hl.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hb : (1:ℝ) ≤ b) hpq)
    (by positivity)),ha⟩

theorem Book.hypothesis (h : Book p) (hp : 0 ≤ p) : Hypothesis p := by
  obtain ⟨C,d,_,w,D,hC,hw,_,hD,hD',h,_⟩ := h
  let V : ExteriorMask.Family := fun b t => ⟨w (Nat.pair b t), D (Nat.pair b t)⟩
  have hv : ∀ B T : ℕ → ℕ, Fast B → Fast T → Generated (fun z => V (B z) (T z)) := by
    intro B T hb ht
    have hf := TMPair.pair.comp (hb.pair ht)
    exact ⟨hw.comp hf,uniform_reindex hD hf,uniform_reindex hD' hf⟩
  let P : Polynomial ℕ := Polynomial.C ⌈C*2^d⌉₊ * Polynomial.X^d
  refine Pad.hypothesis (P:=P) hp (le_refl 32) hv ?_
  intro b t hb ht he
  have ht' : (t:ℝ) ≤ ((2*t:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
  obtain ⟨hl,ha⟩ := h b (2*t) (by omega) (by omega) (he.trans (Real.exp_le_exp.mpr ht'))
  refine ⟨hl.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)),ha⟩
  simp only [P,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

end FourierSchur.ExteriorFlow.Exchange

end
end

-- Main Space Print Controlled Batch
section

/-! A single output-sensitive printer for binary lists of controlled
calls. Only the semantic statement needs address and range conditions.
When the register is wide enough, the transcript retains both copies
of each occurrence and its primitive-gate rate is linear in volume. -/
set_option autoImplicit false
set_option maxHeartbeats 346000
set_option maxRecDepth 7400
noncomputable section
namespace FourierSchur.MainInstall.Batch
open Model Model.Generation QueryPhysical EffectiveLibraryBits
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
open PulseSlot.Variable.Physical.Digit.Unified.Switch
open LayerEquipment
open Sequencer (atIndex volume)
universe u
variable {V : ℕ → Σ n, Circuit n} {lib : Library} {N M d D G W r R : ℕ}
variable {off : ℕ → ℕ} {x : ℕ → Key}

def guarded (V : ℕ → Σ n, Circuit n) (N D : ℕ) (hn : 0<W)
    (r : ℕ) (off : ℕ → ℕ) (x : ℕ → Key) :=
  Sequencer.marked hn r off (fun j => pulse V N D (x j))

theorem guarded_printed (hv : Printed V) {f g w k : ℕ → ℕ}
    {a : ℕ → ℕ → ℕ} {y : ℕ → ℕ → Key}
    (hf : Fast f) (hg : Fast g) (hw : Fast w) (hn : ∀ q, 0<w q) (hk : Fast k)
    (ha : Fast (atIndex a)) (hy : Fast (atIndex y)) :
    Printed (fun q => ⟨w q,guarded V (f q) (g q) (hn q) (k q) (a q) (y q)⟩) := by
  have hu := TMPair.unpair.fst
  have ht := Switch.printed hv (hf.comp hu) hy.fst (hg.comp hu)
    hy.snd.fst hy.snd.snd.fst hy.snd.snd.snd
  exact Sequencer.marked_printed (F:=fun q j => pulse V (f q) (g q) (y q j))
    hw hn hk ha ht

theorem guarded_run (V : ℕ → Σ n, Circuit n) (N D : ℕ) (hn : 0<W)
    (r : ℕ) (off : ℕ → ℕ) (x : ℕ → Key) (z : Space W) :
    run (guarded V N D hn r off x) z = run (gates V N D W r off x) z :=
  Sequencer.marked_run hn r off _ z

theorem guarded_length (hn : 0<W) (hf : Fits V N D W r off x) :
    (guarded V N D hn r off x).length = total V N D ((List.range r).map x) + 2*r := by
  unfold guarded
  rw [Sequencer.marked_length]
  exact congrArg (· + 2*r) (length hf)

def mass (r : ℕ) (x : ℕ → Key) := volume r (fun j => (x j).1)

theorem pairs_sum (r : ℕ) (x : ℕ → Key) :
    (pairs r x).sum = 2*mass r x := Sequencer.twice_sum r _

theorem guarded_receipt (h : Installed V lib N M D G R (precisionAt 1 10 N))
    (hd : d≤D) (hn : 0<W) (hx : ∀ j<r, Valid M d (x j))
    (hf : Fits V N D W r off x) :
    ∃ g ≤ mass r x * (16*G+16),
    ∃ l : List ℕ, squares l ≤ 2*mass r x*G ∧
      InteractionLayerNext.Receipt V lib N M d D (max 1 ((M:ℝ)/D)*G)
        (guarded V N D hn r off x) (cost V N D r x + 2*r) g (pairs r x) l := by
  have hi : InteractionLayerNext.Installed V lib N M D G R (precisionAt 1 10 N) := h
  have hp : cost V N D r x + 2*r + (pairs r x).sum * G ≤ mass r x * (16*G+16) := by
    refine Sequencer.price_bound (K:=fun j => (x j).1) (w:=fun j => (base V N D (x j)).1)
      (r:=r) (G:=G) ?_
    intro j hj
    obtain ⟨hk,hk',hb,hb'⟩ := hx j hj
    exact ⟨hk,(h.2.2.2 _ _ hk hk' hb (hb'.trans hd)).1⟩
  obtain ⟨g,hg,l,hl,ht⟩ := Sequencer.marked_receipt hi hd hn off
    (fun j => pulse V N D (x j)) (fun j => paid V N D (x j))
    (fun j => [(x j).1,(x j).1]) hf (fun j hj => by
      obtain ⟨hk,hk',ha,ha'⟩ := hx j hj
      exact two_slots V N D (x j).2.2.1 (x j).2.2.2 hk hk' ha ha')
  exact ⟨g,hg.trans hp,l,by rw [← pairs_sum]; exact hl,ht⟩

end FourierSchur.MainInstall.Batch

end
end

-- Main Physical Application
section

/-! No supplied device is assumed at this entry. The literal slot
implementation is uniform, and the common retained-bus action is
established separately from generation of the enclosing bus. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.MainPhysical.Digital
open TransformReduction (Machine)
open InteractionLayerNext (Printed)

theorem application :
    ∃ (V : Machine) (t K : ℕ) (A : ℝ) (s : ℕ), 0 < A ∧ Printed V ∧ bank V t K A s ∧
    ∀ (B C p : ℝ) (u : ℕ), ∃ L₀ t' : ℕ, Coherent V B C p u L₀ t' := by
  obtain ⟨V,t,K,A,s,_,ha,hv,hb⟩ := physical_bank
  exact ⟨V,t,K,A,s,ha,hv,hb,family hb.hardware⟩

end FourierSchur.MainPhysical.Digital

end
end

-- Main Physical Direct
section

/-! Direct hardware results. There is no family of assumed subroutines in
these assertions. The exponent of the actual expanded hardware used here
is the direct one. The outer printer is a separate obligation. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.MainPhysical
open Model QueryPhysical
open TransformReduction (Machine)
open InteractionLayerGeneral (required Range)
open InteractionLayerNext (request Rows52 Layer61 Printed)
open EffectiveLibraryBits (Fast)
open scoped Classical

theorem physical_rows :
    ∃ (V T : Machine) (t K e : ℕ), Printed V ∧ Fast (fun q => (T q).1) ∧
      Layer61 V T t K e ∧ Rows52 V T t K e ∧ execution V T K e ∧
      ∀ A B : ℝ, 0 < A → rows_run V T t K e A B := by
  obtain ⟨V,T,t,K,e,A₁,s,ht,_,hv,hb,hf,_,hl,hr,hx⟩ := actual_device
  exact ⟨V,T,t,K,e,hv,hf,hl,hr,hx,rows_deploy hb.hardware ht hr⟩

theorem physical_basis :
    ∃ (V : Machine) (t : ℕ), Printed V ∧
    ∀ A C p : ℝ, ∃ (L₀ e : ℕ) (T : Machine), Fast (fun q => (T q).1) ∧
      0 < required A C p ∧
      ∀ L ≥ L₀, ∀ M d w D a b : ℕ, 0 < b →
        let h := -((a:ℝ)/b)
        Range C p L M d w D h →
        operative V t A C p L M d w D e h (T (request L M d w D a b)) := by
  obtain ⟨V,t,K,A,s,ht,_,hv,hb⟩ := physical_bank
  exact ⟨V,t,hv,basis hb.hardware ht⟩

open GateBounds Recursion

theorem fixed_schur (d : ℕ) (hd : 2 ≤ d) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, ∀ ε : ℝ,
      2 ≤ n → 0 < ε → ε ≤ 1/10 →
        (schur Main.data n d).both ((n:ℝ) * (C * Real.log (2*n/ε)^c)) ε := by
  obtain ⟨C,c,hC,hc,hb⟩ := direct_families
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  refine ⟨((bits d:ℝ) + (d:ℝ)^(3:ℝ)) * C,c,by positivity,hc,?_⟩
  intro n ε hn he he'
  obtain ⟨a,U,hU,hu⟩ := (hb n d 1 ε hn hd le_rfl he he').2.2.2
  refine ⟨a,U,hU.trans ?_,hu⟩
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log (2*n/ε) :=
    Real.log_nonneg ((le_div_iff₀ he).mpr (by linarith))
  unfold weight
  rw [show (5:ℝ)-2=3 by norm_num]
  have hh := Real.rpow_le_rpow (radius_nonneg n d)
    (show radius n d ≤ (d:ℝ) from min_le_left _ _) (show (0:ℝ) ≤ 3 by norm_num)
  exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hh (show 0 ≤ (n:ℝ) by positivity)))
    (show 0 ≤ C * Real.log (2*n/ε)^c by positivity)).trans_eq (by ring)

end FourierSchur.MainPhysical

end
end

-- Interaction Layer General Physical
section

/-! One bank at each precision serves every input length, alphabet,
and rational request. Its tensor occurrences accompany the same
physical transcript as the interpreted columns. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral.Broadcast
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open MainPhysical (interpret clock_fit bank physical_bank)
open RegisterBus.Schedule (Timing)
open PulseSlot.Variable.Physical.Digit PulseSlot.Variable.Physical.Digit.Unified
open DigitalPulse.Edge DigitalPulse.Edge.Series.Tests.Factors
open scoped Classical

variable {V B U : Family} {J K t t' s m : ℕ} {A C p σ : ℝ}

def Built (V T : Family) (A C p σ : ℝ) (s e t L₀ : ℕ) : Prop :=
  Printed V ∧ Printed T ∧ 0 < σ ∧ 0 < required A C p ∧
  ∀ L ≥ L₀,
    let H := scale A C p * L
    ∃ G R u : ℕ, G ≤ L^(2*t) ∧ R ≤ L^(2*t) ∧ Deploy.fractionAt u + 3 ≤ (s*scale A C p)*L ∧
    ∀ M d w D a b : ℕ, 0 < b →
      let z := -((a:ℝ)/b)
      let q := request L M d w D a b
      let rate := (max 1 M / D + 1)^3 * R
      Range C p L M d w D z →
      ∃ (lib : Library) (δ : ℝ), δ ≤ Real.exp (-required A C p*L) ∧
        Installed V lib H (max 1 M) D G rate δ ∧
        (∀ n j (F : Circuit n), lib n j F → TensorOccurrence j u F (Real.exp (-σ*H))) ∧
        Both V lib H M d w D L G rate e A z δ (T q) ∧
        Result V lib H M d w D L rate e A z (interpret T q) ∧
        Calls V lib H M d D G (M*L^e) δ (interpret T q)

theorem built (hV : Printed V) (hU : Printed U) (hσ : 0 < σ)
    (h : bank V t K σ s) (ht : t ≤ t')
    (hu : Tables V U ⌈p⌉₊ m t' J) (hm : 4 ≤ m) (A C : ℝ) :
    Built V (machineAt A C p m U) A C p σ s (exponentAt p m) t
      (max (startAt A C p J K) (scale A C p)) := by
  refine ⟨hV,printed hU A C p m,hσ,(precision A C p 1).1,?_⟩
  intro L hL H
  obtain ⟨hl,hs⟩ := max_le_iff.mp hL
  have hk : K ≤ L := by unfold startAt at hl; omega
  have h₁ : 1 ≤ L := by unfold startAt at hl; omega
  obtain ⟨hn,_,_,_,hr⟩ := clock A (sizeRate C) ⌈p⌉₊ L
  have hH : L ≤ H := hn.trans hr
  obtain ⟨G,R,u,hg,hR,he,hb⟩ := h H (hk.trans hH)
  have hpow : H^t ≤ L^(2*t) := by
    rw [pow_mul,sq]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right L hs) _
  refine ⟨G,R,u,hg.trans hpow,hR.trans hpow,?_,?_⟩
  · rw [Nat.mul_assoc]; exact he
  intro M d w D a b hb' z q rate hx
  obtain ⟨_,hM,hD⟩ := clock_fit hx h₁ A
  obtain ⟨hi,hf⟩ := hb (max 1 M) D (le_max_left 1 M) (hx.alphabet.trans hx.letters) hM hD
  have hg' := hg.trans (Nat.pow_le_pow_right (h₁.trans hH) ht)
  have hr' := receive hu hm hl hb' hx hg' hi
  refine ⟨_,_,?_,hi,hf,hr'.1.both,hr'.2⟩
  rw [(precision A C p L).2.1]
  exact hi.2.1

theorem loadAt.raise [Timing] (hb : loadAt B t J) (ht : t ≤ t') : loadAt B t' J := by
  intro N hn hN M d w D a b hM hd hj hw hc hsize hD
  obtain ⟨h₁,h₂⟩ := hb N hn hN M d w D a b hM hd hj hw hc hsize hD
  have h₀ := (QueryPulseThreshold.base hN).1
  have hp : 0 < multiplier Timing.power * N := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have he := lift_bound (M:=M) hp ht
  refine ⟨?_,h₂⟩
  intro i j r c l
  exact ⟨(h₁ i j r c l).1.trans he,(h₁ i j r c l).2.trans he⟩

theorem install (A C p : ℝ) (hp : Printed B)
    (hb : letI : Timing := ⟨⌈p⌉₊⟩; loadAt B t J) :
    ∃ (V T : Family) (σ : ℝ) (s e t₀ L₀ : ℕ), Built V T A C p σ s e t₀ L₀ := by
  letI : Timing := ⟨⌈p⌉₊⟩
  obtain ⟨V,t₀,K,σ,s,_,hσ,hV,h⟩ := physical_bank
  let t' := max 10 (max t t₀)
  have ht : t ≤ t' := by unfold t'; omega
  have ht' : t₀ ≤ t' := by unfold t'; omega
  have hb' : loadAt B t J := hb
  obtain ⟨u,_,hu,hT⟩ := installed_tables hV hp (le_max_left 10 _) (hb'.raise ht)
  refine ⟨V,_,σ,s,_,t₀,_,built (p:=p) hV hu hσ h ht' hT ?_ A C⟩
  unfold sizeCost
  omega

end FourierSchur.InteractionLayerGeneral.Broadcast

end
end

-- Exterior Join Sparse
section

/-! Two one-site directories on the occupied subspace of the two-bank register. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 970
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open SmallEraseTM (parameters)
open SmallUniform (Encodes)
open OriginalAlphabet.GroupFlat (state)
open DigitalPulse.Edge
open PulseSparse (Modes Requests Frame support codeQ stored)
open ExteriorHaar (Register)
open ExteriorDual
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {m w p K g i k l : ℕ}

theorem words_unique {n : ℕ} {a : ℕ → ℕ} {v : ℕ → Bool}
    {x y : RoutingRecord.Word n} (hx : Encodes v n a x.val) (hy : Encodes v n a y.val) :
    x=y := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<n
  · exact (hx j hj).symm.trans (hy j hj)
  have hn : 2^n ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hn),Nat.testBit_lt_two_pow (y.isLt.trans_le hn)]

def page (a : Frame p 1 m K) : Bits (Sparse.directoryBits m K p) :=
  state (Directory.prefixSize K p) (Directory.size m p 1) (Directory.work m K p 1)
    (OriginalAlphabet.GroupFlat.words (codeQ a.q)) (Directory.saved a) (fun _ => false)

theorem page_ket (a : Frame p 1 m K) : ket (page a) = Directory.start a := rfl

theorem page_inj : Function.Injective (page (p:=p) (m:=m) (K:=K)) := by
  intro a b h
  let v := OriginalAlphabet.GroupFlat.front (Directory.prefixSize K p)
    (Directory.size m p 1) (OriginalAlphabet.GroupFlat.words (codeQ a.q))
    (Directory.saved a)
  obtain ⟨ha,ua⟩ := Directory.read (q:=a.q) (t:=(stored a).1) (a:=false)
    (v:=v) (fun _ _ => rfl)
  have he (i : ℕ) (hi : i < Directory.inputs m K p 1) : v i =
      OriginalAlphabet.GroupFlat.front (Directory.prefixSize K p) (Directory.size m p 1)
        (OriginalAlphabet.GroupFlat.words (codeQ b.q)) (Directory.saved b) i := by
    have hx := congrFun h ((SmallUniform.straightBank
      (Directory.prefixSize K p+Directory.size m p 1) (Directory.size m p 1)
      (Directory.work m K p 1)).input ⟨i,hi⟩)
    rw [page,page,OriginalAlphabet.GroupFlat.at_front,OriginalAlphabet.GroupFlat.at_front] at hx
    exact hx
  obtain ⟨hb,ub⟩ := Directory.read (q:=b.q) (t:=(stored b).1) (a:=false) he
  apply PulseSparse.stored_inj
  apply Prod.ext
  · funext j
    exact Prod.ext (words_unique (ha j).1 (hb j).1) (words_unique (ha j).2 (hb j).2)
  exact funext fun j => words_unique (ua j) (ub j)

def storeBits (a : Frame p 1 m K) (X : Fin m → Bits w) :=
  join (page a) (Sparse.linearize X)

theorem store_ket (a : Frame p 1 m K) (X : Fin m → Bits w) :
    ket (storeBits a X) = Sparse.store a X := by
  rw [Sparse.store,← page_ket,ShuffleLift.slot_ket]
  rfl

theorem join_left_eq {n a : ℕ} {u v : Bits n} {x y : Bits a}
    (h : join u x=join v y) : u=v := by
  funext i
  exact (NandCompiler.join_left u x i).symm.trans
    ((congrFun h _).trans (NandCompiler.join_left v y i))
theorem join_right_eq {n a : ℕ} {u v : Bits n} {x y : Bits a}
    (h : join u x=join v y) : x=y := by
  funext i
  exact (NandCompiler.join_right u x i).symm.trans
    ((congrFun h _).trans (NandCompiler.join_right v y i))

def both (R : Bool → Requests p K) (X : Bool → Fin m → Bits w)
    (z : Archive p m) : Bits (Sparse.span m K p w + Sparse.span m K p w) :=
  join (storeBits (make R false z.val z.property) (X false))
    (storeBits (make R true z.val z.property) (X true))

theorem both_inj (R : Bool → Requests p K) (X : Bool → Fin m → Bits w) :
    Function.Injective (both R X) := by
  intro a b he
  apply Subtype.ext
  apply payloads_inj p
  funext side
  cases side
  · exact congrArg PulseSparse.Frame.x (page_inj (join_left_eq (join_left_eq he)))
  exact congrArg PulseSparse.Frame.x (page_inj (join_left_eq (join_right_eq he)))

open PulseSlot.Variable.Physical.Masked.Link (entered entrance data scratch)
open ExteriorTint.Masked (frame branch_norm register_norm)
variable {D a : ℕ}
abbrev viewWidth (D p m K w : ℕ) := PulseSlot.Variable.Physical.Masked.Link.data D p 0 + scratch D + (Sparse.span m K p w + Sparse.span m K p w)

def view (R : Bool → Requests p K) (X : Bool → Fin m → Bits w)
    (c : PulseSlot.Variable.Frame p 0 D k) (f : PulseSlot.Variable.Frame p 0 D l)
    (x : ExteriorHaar.W k l (2^p) 1) : Space (viewWidth D p m K w) :=
  ∑ z : Archive p m, ShuffleLift.slot (Control.flat _ _) (both R X z) (entered c f (x z.val))

def input (n : ℕ) (t : Bits a) (R : Bool → Requests p K) (X : Bool → Fin m → Bits w)
    (c : PulseSlot.Variable.Frame p 0 D k) (f : PulseSlot.Variable.Frame p 0 D l)
    (x : ExteriorHaar.W k l (2^p) 1) :=
  frame n t (view R X c f x)

theorem view_norm (R : Bool → Requests p K) (X : Bool → Fin m → Bits w)
    (c : PulseSlot.Variable.Frame p 0 D k) (f : PulseSlot.Variable.Frame p 0 D l)
    (x : ExteriorHaar.W k l (2^p) 1) (hx : Supported (p:=p) m x) :
    ‖view R X c f x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  erw [view,branch_norm _ (both_inj R X),PiLp.norm_sq_eq_of_L2]
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro z hz
    rw [hx z (fun h => hz ⟨⟨z,h⟩,rfl⟩),norm_zero]
    norm_num
  intro z
  erw [← PulseSlot.Variable.Physical.Masked.Link.entrance c f (x z.val),LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,register_norm]

end FourierSchur.ExteriorJoin.Indexed

end
end

-- Exterior Sparse Focus
section

/-! For a requested group, pinning the native exterior bit at the
first wire of its physical row leaves a packet independent of its
mode. Thus both modes and every word of the group have one common
spectator state in the unprepared, compressed storage. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.ExteriorJoin.Indexed
open Model
open NandCompiler (ket)
open PulseSparse (Frame Requests occupied domain selected key opened)
open ExteriorHaar (Register)
open ExteriorDual
open ExteriorDual.Sparse (active linearize linearize_read payload part store frame_row encodeFrame
    wire plug plug_bit packedWord packed_at packed_flip changeMode image written_words)
open Toffoli (flip_other)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open ElementaryFixed (quant)
open ShuffleLift (slot slot_ket)
open Control (pack pack_left pack_right)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {m p K k t N b w : ℕ}

def Focus (B : Frame p 1 m K) (i : Fin m) (F : Modes 1 → Frame p 1 m K) : Prop :=
  ∀ x, Same (F x) B ∧ payload (F x) i = (!x.val.testBit 0) ∧
    ∀ j, j ≠ i → (opened (F x)).2.1 j = (opened B).2.1 j

theorem focus_live {z : Register (2^p) 1} (hz : Fits m z) (q : Bool)
    (a : Fin (2^p)) (r : Requests p K) (ha : a ∈ occupied r)
    (hc : (domain (payloads z q) r).card ≤ m) :
    let B := make (fun _ => r) q z hz
    ∃ i : Fin m, selected B i = true ∧ ((opened B).2.1 i).1 = PulseSparse.key a ∧
      Focus B i (fun x => make (fun _ => r) q (edit z q a x) (fits_edit hz q a r ha hc x)) := by
  intro B
  obtain ⟨i,hi,hk,h⟩ := edit_row hz q a r ha hc
  refine ⟨i,hi,hk,fun x => ?_⟩
  obtain ⟨_,hs,_,hp,ho⟩ := h x
  exact ⟨hs,hp,ho⟩

def rest (hN : nativeWidth t N b ≤ w+1) (hK : 0<N) (hb : 1+1 ≤ b)
    (y : ℝ) (u : Letters k 1) : Bits (headBits t N+w) :=
  fun j => packedWord hN hb (quant t y) u 0 ((plug (wire hN hK hb)).symm j.succ)

theorem rest_at (hN : nativeWidth t N b ≤ w+1) (hK : 0<N) (hb : 1+1 ≤ b)
    (y : ℝ) (u : Letters k 1) (x : Modes 1) (j : Fin (headBits t N+w)) :
    packedWord hN hb (quant t y) u x ((plug (wire hN hK hb)).symm j.succ) =
      rest hN hK hb y u j := by
  have h : (plug (wire hN hK hb)).symm j.succ ≠ wire hN hK hb := by
    intro e
    have ht := congrArg (plug (wire hN hK hb)) e
    rw [Equiv.apply_symm_apply,plug_bit] at ht
    exact Fin.succ_ne_zero j ht
  have hx : x = 0 ∨ x = changeMode 0 := by fin_cases x <;> decide
  rcases hx with h₀ | h₁
  · rw [h₀]; rfl
  rw [h₁,← packed_flip hN hK hb,flip_other h]
  rfl

theorem pin_word (hN : nativeWidth t N b ≤ w+1) (hK : 0<N) (hb : 1+1 ≤ b)
    (y : ℝ) (u : Letters k 1) (x : Modes 1) :
    Sparse.pin (wire hN hK hb) (ket (packedWord hN hb (quant t y) u x)) =
      ket (Fin.cons (!x.val.testBit 0) (rest hN hK hb y u)) := by
  have h : Sparse.privateBits (wire hN hK hb) (packedWord hN hb (quant t y) u x) =
      rest hN hK hb y u := funext (rest_at hN hK hb y u x)
  rw [Sparse.pin_ket,packed_at hN hK hb,h]

theorem part_at (i : Fin m) (j : Fin (w+1)) : part i w (.inl j) = finProdFinEquiv (i,j) := by
  rw [part,OriginalAlphabet.Hot.bankLayout_at]
  rfl

def outsideRow (B : Frame p 1 m K) (X : Fin m → Bits w) (i : Fin m) :=
  fun j => linearize (ExteriorDual.Sparse.active B X) (part i w (.inr j))

variable {B : Frame p 1 m K} {i : Fin m} {F : Modes 1 → Frame p 1 m K}

theorem Focus.pack_row (h : Focus B i F) (X : Fin m → Bits w) (x : Modes 1) (v : Bits w) :
    pack (part i w) (outsideRow B X i) (Fin.cons (!x.val.testBit 0) v) =
      linearize (ExteriorDual.Sparse.active (F x) (Function.update X i v)) := by
  funext j
  obtain ⟨t,rfl⟩ := (part i w).surjective j
  cases t with
  | inl j =>
    rw [pack_left,part_at,linearize_read,ExteriorDual.Sparse.active,Function.update_self,(h x).2.1]
  | inr j =>
    rw [pack_right,outsideRow]
    obtain ⟨⟨a,l⟩,he⟩ := (finProdFinEquiv : Fin m × Fin (w+1) ≃ _).surjective (part i w (.inr j))
    have hn : a ≠ i := by
      intro ht
      subst a
      rw [← part_at] at he
      cases (part i w).injective he
    rw [← he,linearize_read,linearize_read,ExteriorDual.Sparse.active,ExteriorDual.Sparse.active,Function.update_of_ne hn,
      payload,payload,(h x).2.2 a hn]

theorem Focus.write (h : Focus B i F) (X : Fin m → Bits (headBits t N+w))
    (hN : nativeWidth t N b ≤ w+1) (hK : 0<N) (hb : 1+1 ≤ b)
    (y : ℝ) (u : Letters k 1) (x : Modes 1) :
    encodeFrame B (headBits t N+w)
      (slot (part i _) (outsideRow B X i)
        (Sparse.pin (wire hN hK hb) (ket (packedWord hN hb (quant t y) u x)))) =
    store (F x) (Function.update X i (rest hN hK hb y u)) := by
  rw [pin_word,slot_ket,h.pack_row]
  exact frame_row (h x).1 _

theorem Focus.write_sum (h : Focus B i F) (X : Fin m → Bits (headBits t N+w))
    (hN : nativeWidth t N b ≤ w+1) (hk : k ≤ N) (hK : 0<N) (hb : 1+1 ≤ b)
    (y : ℝ) (f : ExteriorDual.Vector k 1) :
    encodeFrame B (headBits t N+w)
      (slot (part i _) (outsideRow B X i) (image hN hk hK hb y f)) =
    ∑ u, ∑ x, f (u,Sparse.singleSet x) • store (F x) (Function.update X i (rest hN hK hb y u)) := by
  rw [image,written_words]
  simp only [map_sum,map_smul,h.write]

end FourierSchur.ExteriorJoin.Indexed

end
end
