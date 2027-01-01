import FourierSchur.PulseCircuits.RestrictFlip
import FourierSchur.AlphabetCircuits.ScheduleTM
import FourierSchur.AlphabetCircuits.GridSurround
import FourierSchur.RowOperations.RowsRealize
import FourierSchur.PulseGeneration.MatrixCell
import FourierSchur.PulseCircuits.TapePrinted
import FourierSchur.PulseCircuits.VariableVacuum
import FourierSchur.PulseCircuits.MaskedMachine

-- Pulse Slot Physical Guard
section

/-! A disabled request selects an empty bank, then allocates the full
output width. The inactive branch requires no wasted threshold gates. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open SmallEraseTM (parameters)
open OriginalAlphabet.VacuumGrid
variable {r N : ℕ → ℕ} {F : ∀ i, Circuit (N i)}

theorem size_fast : Fast size := by
  have hu := upper_fast.comp TMPair.unpair.fst
  have hb := small_field.binary.comp TMPair.unpair.fst
  exact fmul (fadd hu hu) (fadd (fadd hb (fast_const 1)) (fast_const 1))

theorem extend_uniform {M : ℕ → ℕ} (hM : Fast M)
    (he : ∀ i, N i ≤ M i) (hF : Generation.Uniform parameters N F) :
    Generation.Uniform parameters M (fun i => extendCircuit (he i) (F i)) :=
  Rewire.uniform hF (fun i => (Control.flat (N i) (M i-N i)).trans
      (finCongr (Nat.add_sub_of_le (he i)))) id (SmallUniform.binary_k F)
    _ hM (fun _ => rfl) (fun _ i => i) (fast_id (α:=ℕ × ℕ)).snd (fun _ _ => rfl)

def issuedList (f : ℕ → Bool) (he : ∀ i, size (r i) ≤ N i) (i : ℕ) : Circuit (N i) :=
  extendCircuit (he i) (if f i then program (r i) else [])

theorem issued_uniform (hN : Fast N) (hr : Fast r) {f : ℕ → Bool} (hf : Fast f)
    (he : ∀ i, size (r i) ≤ N i) :
    Generation.Uniform parameters N (issuedList f he) :=
  extend_uniform hN he (PulseAddress.guard_uniform hf (size_fast.comp hr)
    (SmallUniform.uniform_reindex uniform hr))

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Row
section

/-! Both orientations of the exact conjugation use the same requested
cutoff. The identity branch never pays for a tensor on a dummy word. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

def row (j : ℕ) (e : dataSize K K (digits p w) ≤ M) (f : Bool) (U : Circuit M) :=
  surround e (if f then phase p w K j else []) U

theorem row_bound (j : ℕ) (e : dataSize K K (digits p w) ≤ M) (f : Bool)
    {U : Circuit M} (hp : 1 ≤ p+w) (hb : budget Z d U q B) :
    budget Z d (row j e f U) q (2*Restrict.fee K p w+B) := by
  apply Visit.wrapped e _ hb
  split
  · exact fee K j hp
  exact Nat.zero_le _

theorem row_action (h : j ≤ 2^p*2^w) (e : dataSize K K (digits p w) ≤ M)
    (f : Bool) {U : Circuit M}
    (hu : ∀ x : inputs p w K, ‖x‖ = 1 →
      ‖defect U e (state x) (state (evolveAt true t x))‖ ≤ δ)
    (x : inputs p w K) (hx : ‖x‖ = 1) :
    ‖defect (row j e f U) e (state x) (state (step h (PulseAddress.Outer.label f) t x))‖ ≤ δ := by
  rw [row,surround_norm (le_refl _) e,ReachPad_self,ReachPad_self]
  cases f
  · rw [step,if_pos (show PulseAddress.Outer.label false = 0 from rfl)]
    exact hu x hx
  rw [step,if_neg (show PulseAddress.Outer.label true ≠ 0 by decide),if_pos rfl,
    physical_phase h,physical_phase h,twice]
  exact hu _ ((reflect_norm h x).trans hx)

theorem joined (e : n ≤ M) (U V : Circuit M) (x y z : Space n) :
    ‖defect (U ++ V) e x z‖ ≤ ‖defect U e x y‖ + ‖defect V e y z‖ := by
  rw [defect,run_append]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (Model.run V (ReachPad e y)) _).trans
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact le_rfl

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Restrict Linear
section

/-! Linearity and norm preservation of the actual two-mask data map.
Scale a digit estimate before using it on a coherent time register. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

variable {C : ℝ} {dual : Bool} {t : ℝ}
open OriginalAlphabet.Retained (value coherent_reference input)

def rawMap (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D) :
    Raw p w K j D →ₗᵢ[ℂ] Space (width (Pair p w K)) where
  toFun := data h hw hc
  map_add' x y := by
    unfold data encodeWords collect
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_add]
    exact congrArg (wordPart i) (map_add (pad _ _ (inside h) hw) (x i) (y i))
  map_smul' c x := by
    unfold data encodeWords collect
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_smul]
    exact congrArg (wordPart i) (map_smul (pad _ _ (inside h) hw) c (x i))
  norm_map' := data_norm h hw hc

theorem act_smul (dual : Bool) (t : ℝ) (c : ℂ) (x : Raw p w K j D) :
    act dual t (c • x) = c • act dual t x := by
  apply PiLp.ext
  intro i
  exact map_smul (Retained.evolution _ _ j D dual t) c (x i)

theorem act_null (dual : Bool) (t : ℝ) : act dual t (0 : Raw p w K j D) = 0 :=
  norm_eq_zero.mp ((act_norm dual t 0).trans norm_zero)

theorem relative {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hf : single Z d q B h hw hc dual t δ) :
    let f := rawMap h hw hc
    ∃ M, ∃ e : width (Pair p w K) ≤ M, ∃ V : Circuit M, budget Z d V q B ∧
      ∀ x, ‖defect V e (f x) (f (act dual t x))‖ ≤ ‖x‖*δ := by
  intro f
  obtain ⟨M,e,V,hV,hv⟩ := hf
  refine ⟨M,e,V,hV,fun x => ?_⟩
  by_cases hz : x = 0
  · simp [hz,act_null,defect]
  let c := (‖x‖:ℂ)⁻¹
  have he : ‖c‖ = ‖x‖⁻¹ := by simp [c]
  have hu : ‖c • x‖ = 1 := by rw [norm_smul,he,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hb : ‖defect V e (f (c • x)) (f (act dual t (c • x)))‖ ≤ δ := hv _ hu
  simp only [act_smul,defect,map_smul,← smul_sub,norm_smul,he] at hb
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hz)).mp hb

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Physical Scheduled
section

/-! Uniform composition at all the actual chronological indices of
the outer linear contraction word. The threshold is computed from
the request, and the pulse label from the index, in both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open SmallEraseTM (parameters)
open OriginalAlphabet.VacuumGrid
variable {r N : ℕ → ℕ} {F : ∀ i, Circuit (N i)}

open SmallUniform (indexed rows uniform_range)
variable {A a δ : ℝ} {E : ∀ x, ℕ → Circuit (N x)}

def level (z : ℕ) := All.L z.unpair.1

def test (z : ℕ) := PulseAddress.Outer.switch (level z.unpair.1) z.unpair.2

theorem level_fast : Fast level := All.L_fast.comp TMPair.unpair.fst
theorem test_fast : Fast test :=
  PulseAddress.Outer.fast_switch (level_fast.comp TMPair.unpair.fst) TMPair.unpair.snd

def protect (he : ∀ z, size z ≤ N z) (E : ∀ x, ℕ → Circuit (N x)) (z i : ℕ) :=
  VacuumGrid.surround (he z) (if PulseAddress.Outer.switch (level z) i then program z else []) (E z i)

theorem protect_uniform (hn : Fast N) (he : ∀ z, size z ≤ N z)
    (hE : Generation.Uniform parameters _ (indexed E)) :
    Generation.Uniform parameters _ (indexed (protect he E)) := by
  have h := issued_uniform (hn.comp TMPair.unpair.fst) TMPair.unpair.fst
    test_fast (fun z => he z.unpair.1)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append h hE) (TMAdjoint.uniform_dagger h)

def count (A a : ℝ) (z : ℕ) := PulseAddress.Outer.length (level z) A a

def allRows (A a : ℝ) (he : ∀ z, size z ≤ N z) (E : ∀ x, ℕ → Circuit (N x)) :=
  rows (protect he E) (count A a)

theorem generator (A a : ℝ) (hn : Fast N) (he : ∀ z, size z ≤ N z)
    (hE : Generation.Uniform parameters _ (indexed E)) (hl : ∀ z i, 0 < (E z i).length) :
    Generation.Uniform parameters N (allRows A a he E) ∧
    Generation.Uniform parameters N (fun z => dagger (allRows A a he E z)) := by
  have hc : Fast (count A a) := (PulseAddress.Outer.fast_length A a).comp level_fast
  have ht : Generation.Uniform parameters N (allRows A a he E) := by
    refine uniform_range (protect he E) hn hc ?_ (protect_uniform hn he hE)
    intro z
    rw [rows,List.length_flatMap]
    have hs : ∀ u : List ℕ, u.length ≤ (u.map (fun i => (protect he E z i).length)).sum := by
      intro u
      induction u with
      | nil => exact le_rfl
      | cons i u ih =>
        rw [List.length_cons,List.map_cons,List.sum_cons]
        have hx : 0 < (protect he E z i).length := by
          rw [protect,surround_length]
          exact Nat.lt_of_lt_of_le (hl z i) (Nat.le_add_left ..)
        omega
    simpa only [List.length_range,Function.comp_def] using hs (List.range (count A a z))
  exact ⟨ht,TMAdjoint.uniform_dagger ht⟩

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Word
section

/-! The error and marked-call count refer to the very same flatMap of
individual rows. Times may vary arbitrarily along the word. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

def transcript (f : ℕ → Bool) (t : ℕ → ℝ) (u : List ℕ) : Restrict.Program :=
  u.map fun i => (PulseAddress.Outer.label (f i), t i)

def runRows (j : ℕ) (e : dataSize K K (digits p w) ≤ M)
    (f : ℕ → Bool) (U : ℕ → Circuit M) (u : List ℕ) :=
  u.flatMap (fun i => row j e (f i) (U i))

theorem run_rows (h : j ≤ 2^p*2^w) (e : dataSize K K (digits p w) ≤ M)
    (f : ℕ → Bool) (t : ℕ → ℝ) (U : ℕ → Circuit M) (u : List ℕ)
    (hp : 1 ≤ p+w)
    (hb : ∀ i ∈ u, budget Z d (U i) q B)
    (hu : ∀ i ∈ u, ∀ x : inputs p w K, ‖x‖ = 1 →
      ‖defect (U i) e (state x) (state (evolveAt true (t i) x))‖ ≤ δ) :
    budget Z d (runRows j e f U u) (u.length*q) (u.length*(2*Restrict.fee K p w+B)) ∧
    ∀ x : inputs p w K, ‖x‖ = 1 → ‖defect (runRows j e f U u) e
      (state x) (state (Restrict.execute (K:=K) h (transcript f t u) x))‖ ≤ u.length*δ := by
  induction u with
  | nil =>
    refine ⟨by simpa [runRows] using Visit.ordinary Z d ([] : Circuit M),fun x _ => ?_⟩
    simp [defect,runRows,Model.run,transcript,Restrict.execute]
  | cons i u ih =>
    have hv := hu i (List.mem_cons_self ..)
    have hi := row_bound j e (f i) hp (hb i (List.mem_cons_self ..))
    obtain ⟨hg,hw⟩ := ih (fun l hl => hb l (List.mem_cons_of_mem _ hl))
      (fun l hl => hu l (List.mem_cons_of_mem _ hl))
    rw [List.length_cons,Nat.succ_mul,Nat.succ_mul,Nat.add_comm (u.length*q),
      Nat.add_comm (u.length*_),Nat.cast_succ,add_mul,one_mul,add_comm _ δ]
    simp only [runRows,List.flatMap_cons,transcript,List.map_cons,Restrict.execute]
    unfold runRows at hg hw
    unfold transcript at hw
    refine ⟨hi.join hg,fun x hx => ?_⟩
    let y := step h (PulseAddress.Outer.label (f i)) (t i) x
    exact (joined e (row j e (f i) (U i)) (runRows j e f U u) _ (state y) _).trans
      (add_le_add (row_action h e (f i) hv x hx)
        (hw y ((step_norm _ _ _ _).trans hx)))

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Rows
section

/-! The outer sequence is exactly the word of decoded labels and times. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open PulseAddress.Outer (time length_eq sequence_at)
variable {L : ℕ} {A a y : ℝ}

theorem transcript_eq (L : ℕ) (A a y : ℝ) :
    transcript (PulseAddress.Outer.switch L) (time L A a y)
      (List.range (PulseAddress.Outer.length L A a)) = sequence L A a y := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < PulseAddress.Outer.length L A a
  · rw [sequence_at A a y hi,transcript,List.getElem?_map,List.getElem?_eq_getElem
      (by simpa using hi : i < (List.range (PulseAddress.Outer.length L A a)).length),
      List.getElem_range]
    rfl
  rw [List.getElem?_eq_none (by simp only [transcript,List.length_map,List.length_range]; omega),
    List.getElem?_eq_none (by rw [length_eq]; omega)]

def gates (j : ℕ) (e : dataSize K K (digits p w) ≤ M)
    (L : ℕ) (A a : ℝ) (U : ℕ → Circuit M) :=
  runRows j e (PulseAddress.Outer.switch L) U (List.range (PulseAddress.Outer.length L A a))

theorem exact_rows (h : j ≤ 2^p*2^w) (e : dataSize K K (digits p w) ≤ M)
    (hp : 1 ≤ p+w) (U : ℕ → Circuit M)
    (hb : ∀ i < PulseAddress.Outer.length L A a, budget Z d (U i) q B)
    (hu : ∀ i < PulseAddress.Outer.length L A a, ∀ x : inputs p w K, ‖x‖ = 1 →
      ‖defect (U i) e (state x) (state (evolveAt true (time L A a y i) x))‖ ≤ δ) :
    let n := PulseAddress.Outer.length L A a
    budget Z d (gates j e L A a U) (n*q) (n*(2*Restrict.fee K p w+B)) ∧
    ∀ x : inputs p w K, ‖x‖ = 1 → ‖defect (gates j e L A a U) e
      (state x) (state (Restrict.execute (K:=K) h (sequence L A a y) x))‖ ≤ n*δ := by
  have H := run_rows h e (PulseAddress.Outer.switch L) (time L A a y) U
    (List.range (PulseAddress.Outer.length L A a)) hp
    (fun i hi => hb _ (List.mem_range.mp hi)) (fun i hi => hu _ (List.mem_range.mp hi))
  rw [List.length_range,transcript_eq] at H
  exact H

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Exact
section

/-! The printer emits the exact concatenated lists for which the
evolution and marked costs were proved, including inactive rows. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open SmallEraseTM (parameters)
open OriginalAlphabet.VacuumGrid
variable {r N : ℕ → ℕ} {F : ∀ i, Circuit (N i)}

variable {M : ℕ} {A a : ℝ} {E : ∀ x, ℕ → Circuit (N x)}

theorem guard_eq (h : m = n) (u : Circuit m) (v : Circuit n) (hu : HEq u v)
    (i : m ≤ M) (l : n ≤ M) (f : Bool) (V : Circuit M) :
    VacuumGrid.surround i (if f then u else []) V =
      VacuumGrid.surround l (if f then v else []) V := by
  subst n
  rw [eq_of_heq hu]

theorem size_eq (x j : ℕ) (hp : p+w = field x) :
    size (Nat.pair x j) = dataSize (upper x) (upper x) (digits p w) :=
  congrArg Threshold.Parity.size (issued x j hp)

theorem emitted (A a : ℝ) (he : ∀ z, size z ≤ N z) (E : ∀ x, ℕ → Circuit (N x))
    (x j : ℕ) (hp : p+w = field x)
    (e : dataSize (upper x) (upper x) (digits p w) ≤ N (Nat.pair x j)) :
    allRows A a he E (Nat.pair x j) =
      gates j e (All.L x) A a (E (Nat.pair x j)) := by
  have hl : level (Nat.pair x j) = All.L x := by rw [level,Nat.unpair_pair]
  rw [allRows,SmallUniform.rows,count,gates,runRows,hl]
  apply congrArg (fun g : ℕ → Circuit (N (Nat.pair x j)) =>
    (List.range (PulseAddress.Outer.length (All.L x) A a)).flatMap g)
  funext i
  rw [protect,row,hl]
  exact guard_eq (size_eq x j hp) _ _ (printed x j hp) _ _ _ _

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Empty
section

/-! The empty pair is a physical, normalized input of the original
alphabet problem. Each Hamiltonian vanishes on the entire empty sector. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

namespace Blank
open Tableaux WordCasimir Collective PaddedPhysical

variable [IsEmpty (Fin k)] [IsEmpty (Fin l)]

theorem fits (D : ℕ) (v : V k j) : SiteWidth.Width D v := by
  apply (SiteWidth.width_iff _ _).mpr
  intro U y i h
  simp [SiteWidth.count] at h

def origin (k l j D : ℕ) [IsEmpty (Fin k)] [IsEmpty (Fin l)] : Retained.State k l j D :=
  ⟨WithLp.toLp 2 (fun _ => 1),fun _ => fits _ _,fun _ => fits _ _⟩

omit [IsEmpty (Fin l)] in
theorem left (i b : Fin j) : fullEntries k l j false i b = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro u
  change vec k j (E k i b (HaarPair.first u.2 v)) u.1 = 0
  rw [kills_absent _ _ _ (fun _ _ z => isEmptyElim z),map_zero]
  rfl

theorem hamiltonian (dual : Bool) : fullHamiltonian k l j dual = 0 := by
  cases dual <;> simp [fullHamiltonian,contractSum,swapSum,left]

theorem unchanged (dual : Bool) (t : ℝ) (x : Retained.State k l j D) :
    Retained.evolution k l j D dual t x = x := by
  apply Subtype.ext
  rw [Retained.evolution,← full_evolution,hamiltonian]
  simp [QueryPrecision.evolution,ModeDecomposition.rotation]

theorem read (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (u : Words k l p w) :
    (pad k l (inside h) hw (origin k l j D)).val u = 1 := by
  let x : Tableaux.Word k j := fun i => isEmptyElim i
  let y : Tableaux.Word l j := fun i => isEmptyElim i
  change padJoint k l (inside h) (origin k l j D).val u = 1
  have he : u = (OriginalAlphabet.word k (inside h) x,OriginalAlphabet.word l (inside h) y) := Subsingleton.elim _ _
  rw [he,padJoint_read]
  rfl

end Blank

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Idle
section

/-! The off branch uses an actual level of the two words. Its all-zero
bits encode an empty pair, with both masks inactive at every site. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

namespace Blank
def length (K : ℕ) := (occupied (zeros K)).card
theorem len (K : ℕ) : length K = 0 := by simp [length,occupied,zeros]
local instance empty (K : ℕ) : IsEmpty (Fin (length K)) := by rw [len]; infer_instance

def source (p w K : ℕ) : Source p w K := fun _ => 0

def pair (p w K : ℕ) : Pair p w K :=
  ((zeros K,source p w K),(zeros K,source p w K))

def side (p w K : ℕ) : Sector p w K :=
  ⟨zeros K,(SiteWidth.wordEquiv (occupied (zeros K)) (source p w K)).1⟩

def address (p w K : ℕ) : Sectors p w K := (side p w K,side p w K)

def frame (p w K : ℕ) : Frame p w K (length K) :=
  .sites (zeros K) (side p w K).2

theorem unpack (u : Source p w (length K)) :
    (frame p w K).fill u = (zeros K,source p w K) := by
  let e := SiteWidth.wordEquiv (occupied (zeros K)) (d:=2*(2^p*2^w))
  have hv : u = (e (source p w K)).2 := Subsingleton.elim _ _
  change (zeros K,e.symm ((e (source p w K)).1,u)) = _
  rw [hv,Prod.mk.eta,Equiv.symm_apply_apply]

theorem read_bits (p w K : ℕ) :
    words (pair p w K) = zeros (dataSize K K (digits p w)) := by
  apply (pairIndex K K (digits_eq p w)).injective
  rw [words,Equiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    apply Fin.ext
    rw [pairIndex_left,letterIndex_val,merged]
    exact (SmallErase.number_empty _).symm
  · funext i
    apply Fin.ext
    rw [pairIndex_right,letterIndex_val,merged]
    exact (SmallErase.number_empty _).symm
end Blank

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Origin
section

/-! Construct a vector of the raw direct sum at the vacant address. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

namespace Blank
attribute [local instance] empty

def vacuum (p w K j D : ℕ) : Restrict.Raw p w K j D :=
  PiLp.single 2 (β:=Restrict.Block (p:=p) (w:=w) (K:=K) j D) (address p w K)
    (origin (length K) (length K) j D)

theorem here (p w K j D : ℕ) :
    vacuum p w K j D (address p w K) = origin (length K) (length K) j D :=
  PiLp.single_eq_same _ _ _

theorem away {i : Sectors p w K} (hi : i ≠ address p w K) (j D : ℕ) :
    vacuum p w K j D i = 0 := PiLp.single_eq_of_ne _ hi _

theorem fixed (p w K j D : ℕ) (dual : Bool) (t : ℝ) :
    act dual t (vacuum p w K j D) = vacuum p w K j D := by
  apply PiLp.ext
  intro i
  change Retained.evolution _ _ _ _ dual t (vacuum p w K j D i) = _
  by_cases hi : i = address p w K
  · subst i
    exact unchanged (k:=length K) (l:=length K) dual t _
  rw [away hi, map_zero]

theorem center_bit (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (K : ℕ) :
    registerPair (frame p w K) (frame p w K)
      (pad _ _ (inside h) hw (origin (length K) (length K) j D)) =
      ket (code (pair p w K)) := by
  let u : Words (length K) (length K) p w :=
    (fun i => isEmptyElim i,fun i => isEmptyElim i)
  rw [registerPair,Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · simp only [read,one_smul,paired,unpack,pair]
  · exact fun v _ ne => (ne (Subsingleton.elim _ _)).elim
end Blank

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Blank
section

/-! The same isometry is used for the raw output and a freshly
allocated data register. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

namespace Blank
attribute [local instance] empty

theorem encode (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D) :
    Restrict.data h hw hc (vacuum p w K j D) = ket (code (pair p w K)) := by
  unfold Restrict.data encodeWords collect
  rw [Finset.sum_eq_single_of_mem (address p w K) (Finset.mem_univ _)]
  · change registerPair (frame p w K) (frame p w K) (pad _ _ (inside h) hw
      (vacuum p w K j D (address p w K))) = _
    rw [here]
    exact center_bit h hw K
  intro i _ hi
  change wordPart i (pad _ _ (inside h) hw (vacuum p w K j D i)) = _
  rw [away hi,map_zero,map_zero]

theorem all_zero (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D) :
    state (embed h hw hc (vacuum p w K j D)) = ket (zeros _) := by
  change transport (wires K p w).symm (Restrict.data h hw hc _) = _
  rw [encode,transport_ket,Equiv.symm_symm,order,read_bits]

theorem unit (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D) :
    ‖vacuum p w K j D‖ = 1 := by
  rw [← Restrict.data_norm h hw hc,encode]
  simp [ket]
end Blank

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Flip
section

/-! A switch moves only the two equally sized data registers.
In particular its cost is independent of the workspace of the call. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Select
open Model Control GridFlagAux
open DigitalPulse.Edge
open NandCompiler (ket zeros)
open PulseCompact (beside)
open OriginalAlphabet.Retained (front)
open Visit (budget)
open scoped Classical Real
variable {n a b j k l m p s d q B : ℕ} {Z : Circuit s} {δ : ℝ}

def flip (n : ℕ) : UnitaryOn (n+n) :=
  (split (turn (flat n n))).trans (split (flat n n)).symm

theorem flip_block (x : Space (n+n)) (i : Bits n) :
    split (flat n n) (flip n x) i = split (turn (flat n n)) x i := by
  rw [flip,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]

theorem flip_at (v : Space (n+n)) (x y : Bits n) :
    flip n v (pack (flat n n) y x) = v (pack (flat n n) x y) := by
  rw [← split_pack,flip_block,split_pack,pack_turn]

theorem flip_twice (v : Space (n+n)) : flip n (flip n v) = v := by
  apply PiLp.ext
  intro z
  obtain ⟨y,x,rfl⟩ := pack_surj (flat n n) z
  rw [flip_at,flip_at]

theorem controls (h : 0 < n) (ψ : Space (n+n+1)) (v : Bits 1) :
    split (flat (n+n) 1) (run (Echo.exchange h) ψ) v =
      if v 0 then flip n (split (flat (n+n) 1) ψ v) else split (flat (n+n) 1) ψ v := by
  split
  next hv =>
    apply (split (flat n n)).injective
    apply PiLp.ext
    intro y
    rw [Echo.active h _ v hv,flip_block]
  next hv => exact Echo.inactive h ψ v hv

def firstTwo (n a : ℕ) := promote (flat n (n+a)) (flat n a)
def shift (n a : ℕ) : UnitaryOn (n+(n+a)) := Model.extend (firstTwo n a) (flip n)

theorem shift_at (ψ : Space (n+(n+a))) (x y : Bits n) (u : Bits a) :
    shift n a ψ (pack (flat n (n+a)) (pack (flat n a) u y) x) =
      ψ (pack (flat n (n+a)) (pack (flat n a) u x) y) := by
  rw [← pack_promote,← pack_promote,shift,firstTwo,← split_pack,extend_block,flip_at]
  rfl

theorem shift_twice (v : Space (n+(n+a))) : shift n a (shift n a v) = v := by
  apply (split (firstTwo n a)).injective
  apply PiLp.ext
  intro u
  rw [shift,extend_block,extend_block,flip_twice]

end FourierSchur.PulseSlot.Variable.Physical.Select

end
end

-- Pulse Slot Physical Spare
section

/-! An arbitrary superposition is interchanged with a fresh register,
leaving every workspace wire untouched. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Select
open Model Control GridFlagAux
open DigitalPulse.Edge
open NandCompiler (ket zeros)
open PulseCompact (beside)
open OriginalAlphabet.Retained (front)
open Visit (budget)
open scoped Classical Real
variable {n a b j k l m p s d q B : ℕ} {Z : Circuit s} {δ : ℝ}

theorem vacuum_at (x : Space n) (y : Bits m) (z : Bits n) :
    Model.clean n m x (pack (flat n m) y z) = if y = zeros m then x z else 0 := by
  rw [← split_pack,show split (flat n m) (Model.clean n m x) y =
    if y = zeros m then x else 0 from clean_block _ _]
  split <;> rfl

theorem shift_clean (x : Space n) (a : ℕ) :
    shift n a (Model.clean n (n+a) x) =
      CountLayout.embed (turn (flat n (n+a))) (Model.clean n a x) := by
  apply (split (turn (flat n (n+a)))).injective
  apply PiLp.ext
  intro y
  rw [CountLayout.block]
  change _ = if y = zeros n then _ else _
  apply PiLp.ext
  intro r
  obtain ⟨u,z,rfl⟩ := pack_surj (flat n a) r
  rw [split_pack,pack_turn,shift_at,vacuum_at]
  have he : pack (flat n a) u y = zeros (n+a) ↔ u = zeros a ∧ y = zeros n := by
    rw [← pack_zero (flat n a)]
    exact pack_eq ..
  simp only [he]
  by_cases hy : y = zeros n <;> simp [hy,vacuum_at]

theorem active_error (x y : Space n) (U : Circuit (n+a)) :
    ‖run (beside n U) (shift n a (Model.clean n (n+a) x)) -
      shift n a (Model.clean n (n+a) y)‖ =
      ‖run U (Model.clean n a x) - Model.clean n a y‖ := by
  rw [shift_clean,shift_clean,beside,CountLayout.active,← map_sub,LinearIsometry.norm_map]

theorem silent_error (x : Space n) (U : Circuit m) :
    ‖run (beside n U) (Model.clean n m x) - Model.clean n m x‖ =
      ‖x‖*‖run U (ket (zeros m)) - ket (zeros m)‖ := by
  have he : Model.clean n m x = CountVacuum.tensor x (ket (zeros m)) :=
    CountVacuum.supply x ([] : Circuit m)
  change ‖run (CountErase.high n U) _ - _‖ = _
  rw [CountVacuum.supply,he]
  exact CountVacuum.vacuum_norm _ _ _

end FourierSchur.PulseSlot.Variable.Physical.Select

end
end

-- Pulse Slot Physical Tap
section

/-! Select the data swap at a particular bit of the retained time word.
The inactive work wires are entirely outside the controlling permutation. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Select
open Model Control GridFlagAux
open DigitalPulse.Edge
open NandCompiler (ket zeros)
open PulseCompact (beside)
open OriginalAlphabet.Retained (front)
open Visit (budget)
open scoped Classical Real
variable {n a b j k l m p s d q B : ℕ} {Z : Circuit s} {δ : ℝ}

def layout (n a : ℕ) (i : Fin p) :=
  promote (nest (front p (n+(n+a))) (firstTwo n a))
    (bitLayout (flat a p (.inr i)))

def tap (hn : 0 < n) (a : ℕ) (i : Fin p) :=
  place (layout n a i) (Echo.exchange hn)

def flipIf (n a : ℕ) (b : Bool) : UnitaryOn (n+(n+a)) :=
  if b then shift n a else LinearIsometryEquiv.refl ℂ _

theorem cancel (b : Bool) (v : Space (n+(n+a))) :
    flipIf n a b (flipIf n a b v) = v := by
  cases b
  · rfl
  · exact shift_twice v

theorem tap_at (hn : 0 < n) (a : ℕ) (i : Fin p) (ψ : Space (p+(n+(n+a)))) (t : Bits p) :
    split (front p (n+(n+a))) (run (tap hn a i) ψ) t =
      flipIf n a (t i) (split (front p (n+(n+a))) ψ t) := by
  apply (split (firstTwo n a)).injective
  apply PiLp.ext
  intro u
  rw [← split_nest,tap,layout,promote_control _ _ _ true _ (controls hn),
    bitLayout_index,pack_right,split_nest,flipIf]
  split
  · rw [shift,extend_block]
  rfl

theorem untap_at (hn : 0 < n) (a : ℕ) (i : Fin p) (ψ : Space (p+(n+(n+a)))) (t : Bits p) :
    split (front p (n+(n+a))) (run (dagger (tap hn a i)) ψ) t =
      flipIf n a (t i) (split (front p (n+(n+a))) ψ t) := by
  have h := tap_at hn a i (run (dagger (tap hn a i)) ψ) t
  rw [run_dagger,LinearIsometryEquiv.apply_symm_apply] at h
  rw [run_dagger,h,cancel]

theorem tap_price (hn : 0 < n) (a : ℕ) (i : Fin p) : (tap hn a i).length = 7*n := by
  rw [tap,place_length,Echo.exchange_length]

end FourierSchur.PulseSlot.Variable.Physical.Select

end
end

-- Pulse Slot Physical Play
section

/-! A controlled digit uses exactly the original tensor leaves. Both
controlled swaps touch data wires only, and cost fourteen gates per bit. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Select
open Model Control GridFlagAux
open DigitalPulse.Edge
open NandCompiler (ket zeros)
open PulseCompact (beside)
open OriginalAlphabet.Retained (front)
open Visit (budget)
open scoped Classical Real
variable {n a b j k l m p s d q B : ℕ} {Z : Circuit s} {δ : ℝ}

def play (hn : 0 < n) (a : ℕ) (i : Fin p) (U : Circuit (n+a)) :=
  tap hn a i ++ place (front p (n+(n+a))) (beside n U) ++ dagger (tap hn a i)

def branch (n a : ℕ) (U : Circuit (n+a)) (b : Bool) : UnitaryOn (n+(n+a)) :=
  ((flipIf n a b).trans (run (beside n U))).trans (flipIf n a b)

theorem played (hn : 0 < n) (i : Fin p) (U : Circuit (n+a))
    (v : Space (p+(n+(n+a)))) (t : Bits p) :
    split (front p (n+(n+a))) (run (play hn a i U) v) t =
      branch n a U (t i) (split (front p (n+(n+a))) v t) := by
  rw [play,run_append,run_append,untap_at,place_run,tap_at]
  rfl

theorem play_price (hn : 0 < n) (i : Fin p) (U : Circuit (n+a)) :
    (play hn a i U).length = 14*n+U.length := by
  rw [play,List.length_append,List.length_append,dagger_cost,tap_price,
    place_length,beside,place_length]
  omega

theorem play_budget (hn : 0 < n) (i : Fin p) {U : Circuit (n+a)}
    (hb : budget Z d U q B) : budget Z d (play hn a i U) q (14*n+B) := by
  have hu : budget Z d (beside n U) q B := hb.embedded _
  have h := ((Visit.ordinary Z d (tap hn a i)).join
    (hu.embedded (front p (n+(n+a))))).join (Visit.ordinary Z d (dagger (tap hn a i)))
  rw [Nat.zero_add,Nat.add_zero,dagger_cost,tap_price] at h
  exact h.mono (by omega)

theorem on (x y : Space n) (U : Circuit (n+a)) :
    ‖branch n a U true (Model.clean n (n+a) x) - Model.clean n (n+a) y‖ =
      ‖run U (Model.clean n a x) - Model.clean n a y‖ := by
  rw [← (shift n a).norm_map,map_sub]
  change ‖shift n a (shift n a (run (beside n U) (shift n a _))) - _‖ = _
  rw [shift_twice,active_error]

theorem off (x : Space n) (U : Circuit (n+a)) :
    ‖branch n a U false (Model.clean n (n+a) x) - Model.clean n (n+a) x‖ =
      ‖x‖*‖run U (Model.clean n a (ket (zeros n))) - Model.clean n a (ket (zeros n))‖ := by
  rw [NandCompiler.clean_ket,show NandCompiler.join (zeros n) (zeros a) = zeros (n+a)
    from pack_zero (flat n a)]
  exact silent_error x U

end FourierSchur.PulseSlot.Variable.Physical.Select

end
end

-- Pulse Slot Physical Digits
section

/-! A common input encoding has a fixed, normalized vacuum word.
Both branches of each digit inherit exactly the same error coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Select
open Model Control GridFlagAux
open DigitalPulse.Edge
open NandCompiler (ket zeros)
open PulseCompact (beside)
open OriginalAlphabet.Retained (front)
open Visit (budget)
open scoped Classical Real
variable {n a b j k l m p s d q B : ℕ} {Z : Circuit s} {δ : ℝ}

open PulseCompact (defect)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def stage (hn : 0 < n) (a : ℕ) (U : Fin p → Circuit (n+a)) (is : List (Fin p)) :=
  is.flatMap fun i => play hn a i (U i)

noncomputable def serial (n a : ℕ) (U : Fin p → Circuit (n+a)) (t : Bits p) :
    List (Fin p) → UnitaryOn (n+(n+a))
  | [] => LinearIsometryEquiv.refl ℂ _
  | i::is => (branch n a (U i) (t i)).trans (serial n a U t is)

theorem stage_at (hn : 0 < n) (a : ℕ) (U : Fin p → Circuit (n+a)) (is : List (Fin p))
    (v : Space (p+(n+(n+a)))) (t : Bits p) :
    split (front p (n+(n+a))) (run (stage hn a U is) v) t =
      serial n a U t is (split (front p (n+(n+a))) v t) := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih =>
    change split _ (run (play hn a i (U i) ++ stage hn a U is) v) t = _
    rw [run_append,ih,played,serial]
    rfl

theorem stage_budget (hn : 0 < n) {U : Fin p → Circuit (n+a)}
    (hb : ∀ i, budget Z d (U i) q B) (is : List (Fin p)) :
    budget Z d (stage hn a U is) (is.length*q) (is.length*(14*n+B)) := by
  induction is with
  | nil => simpa [stage] using Visit.ordinary Z d ([] : Circuit (p+(n+(n+a))))
  | cons i is ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.succ_mul,Nat.add_comm (is.length*q),
      Nat.add_comm (is.length*_)]
    exact (play_budget hn i (hb i)).join ih

theorem stage_length (hn : 0 < n) (U : Fin p → Circuit (n+a)) (is : List (Fin p)) :
    (stage hn a U is).length = is.length*(14*n)+(is.map (fun i => (U i).length)).sum := by
  induction is with
  | nil => simp [stage]
  | cons i is ih =>
    change (play hn a i (U i) ++ stage hn a U is).length = _
    rw [List.length_append,play_price,ih,List.length_cons,
      List.map_cons,List.sum_cons]
    ring

end FourierSchur.PulseSlot.Variable.Physical.Select

end
end

-- Pulse Slot Physical Routing
section

/-! The retained time index and the two word lengths suffice to print
all addresses. No information about matrix entries is inspected. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Select
open Model Control GridFlagAux
open DigitalPulse.Edge
open NandCompiler (ket zeros)
open PulseCompact (beside)
open OriginalAlphabet.Retained (front)
open Visit (budget)
open scoped Classical Real
variable {n a b j k l m p s d q B : ℕ} {Z : Circuit s} {δ : ℝ}

open Model.Generation EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_eq)
open OriginalAlphabet.GridPrinter (fadd)
open SmallEraseTM (parameters)
open SmallUniform (indexed binary_k uniform_range)
open OriginalAlphabet
variable {N P W : ℕ → ℕ} {F : ∀ x, Circuit (N x + W x)}

def route (n p i j : ℕ) : ℕ := if j = n+n then i else p+j

theorem correct (i : Fin p) (j : Fin (n+n+1)) (a : ℕ) :
    route n p i.val j.val = (layout n a i (.inl j)).val := by
  obtain ⟨r,rfl⟩ := (flat (n+n) 1).surjective j
  cases r with
  | inl r =>
    change (if r.val = n+n then _ else _) = _
    rw [if_neg r.isLt.ne]
    obtain ⟨s,rfl⟩ := (flat n n).surjective r
    cases s <;> simp [layout,promote,nest,firstTwo,front,turn,flat,
      -finSumFinEquiv_apply_right,-finSumFinEquiv_apply_left] <;> rfl
  | inr r =>
    rw [Subsingleton.elim r 0]
    simp [route,layout,promote,nest,flat,bitLayout_index,front,turn]

theorem fast_route (hn : Fast N) (hp : Fast P) {I : ℕ → ℕ} (hi : Fast I) :
    Fast (fun z : ℕ × ℕ => route (N z.1) (P z.1) (I z.1) z.2) := by
  have hz := fast_id (α:=ℕ × ℕ)
  exact A2TM.choose (nat_eq.comp (hz.snd.pair ((fadd hn hn).comp hz.fst)))
    (hi.comp hz.fst) (fadd (hp.comp hz.fst) hz.snd)

theorem tap_uniform (hn : Fast N) (hp : Fast P) (hw : Fast W) {I : ∀ z, Fin (P z)}
    (hi : Fast (fun z => (I z).val)) (h : ∀ z, 0 < N z) :
    Uniform parameters (fun z => P z+(N z+(N z+W z))) (fun z => tap (h z) (W z) (I z)) := by
  have hc := Echo.uniform_exchange hn h
  exact Rewire.uniform hc (fun z => layout (N z) (W z) (I z)) id (binary_k _)
    _ (fadd hp (fadd hn (fadd hn hw))) (fun _ => rfl)
    (fun z => route (N z) (P z) (I z).val) (fast_route hn hp hi) (fun _ j => correct _ j _)

end FourierSchur.PulseSlot.Variable.Physical.Select

end
end

-- Pulse Slot Prepare Silent
section

/-! A zeroed copy of the design register disables every edge of the walk. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}

theorem silent_list {J : Type} (L : List J) (C : J → Circuit (b+a))
    (h : ∀ j ψ, split (flat b a) (run (C j) ψ) (zeros a) = split (flat b a) ψ (zeros a))
    (ψ : Space (b+a)) :
    split (flat b a) (run (L.flatMap C) ψ) (zeros a) = split (flat b a) ψ (zeros a) := by
  induction L generalizing ψ with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons,run_append,ih,h]

theorem silent (b n : ℕ) :
    Branches (fun _ : Unit => zeros (n*library.choices b)) (Hot.walk b n)
      (fun _ => run ([] : Circuit b)) := by
  intro ψ _
  apply silent_list
  intro i v
  apply silent_list
  intro j u
  rw [Hot.piece,Hot.trigger_action]
  rfl

theorem disabled (b n : ℕ) (dual : Bool) (ψ : Space (b+1+n*library.choices b)) :
    split (flat (b+1) _) (run (codedLetter (b:=b) (a:=n*library.choices b)
      (oriented dual (Hot.walk b n))) ψ) (zeros _) =
      split (flat (b+1) _) ψ (zeros _) := by
  have h := (silent b n).orient dual ψ ()
  cases dual <;> exact h

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Swap
section

/-! The high bit of each masked letter exchanges the design seed with a blank bank. The switch never touches the payload. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}

def routing (b a : ℕ) := promote (turn (flat (b+1) (a+a)))
  (bitLayout (flat b 1 (.inr 0)))

def swapper (b : ℕ) (ha : 0 < a) :=
  place (routing b a) (DigitalPulse.Edge.Echo.exchange ha)

def part (ψ : Space (b+1+(a+a))) (v : Bits 1) (x y : Bits a) :=
  split (flat b 1) (split (flat (b+1) (a+a)) ψ (pack (flat a a) y x)) v

theorem part_at (ψ : Space (b+1+(a+a))) (v : Bits 1) (x y : Bits a) (u : Bits b) :
    part ψ v x y u = split (turn (flat (b+1) (a+a))) ψ (pack (flat b 1) v u)
      (pack (flat a a) y x) := by
  rw [part,split_pack,split_pack,split_pack,pack_turn]

theorem swapper_part (ha : 0 < a) (ψ : Space (b+1+(a+a))) (v : Bits 1) (x y : Bits a) :
    part (run (swapper b ha) ψ) v x y = if v 0 then part ψ v y x else part ψ v x y := by
  apply PiLp.ext
  intro u
  rw [part_at,swapper,routing,promote_control _ _ _ true _ (Select.controls ha),
    bitLayout_index,pack_right]
  split
  · rw [Select.flip_at,part_at]
  · rw [part_at]

theorem unswapper_part (ha : 0 < a) (ψ : Space (b+1+(a+a))) (v : Bits 1) (x y : Bits a) :
    part (run (dagger (swapper b ha)) ψ) v x y =
      if v 0 then part ψ v y x else part ψ v x y := by
  rw [run_dagger]
  have h := fun r s => swapper_part ha ((run (swapper b ha)).symm ψ) v r s
  simp only [LinearIsometryEquiv.apply_symm_apply] at h
  cases hv : v 0 <;> simp only [hv,Bool.false_eq_true,if_false,if_true] at h ⊢
  · exact (h x y).symm
  · exact (h y x).symm

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Switch
section

/-! One coherent local switch. Only a zero seed can reach an unoccupied letter. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}

def active (b a : ℕ) := promote (flat b (a+a)) (flat a a)

def central (b a : ℕ) (C : Circuit (b+a)) :=
  place (QueryPhysical.wires (flat b 1) (a+a)) (place (active b a) C)

theorem central_part (C : Circuit (b+a)) (ψ : Space (b+1+(a+a)))
    (v : Bits 1) (x y : Bits a) :
    part (run (central b a C) ψ) v x y =
      split (flat b a) (run C (split (active b a)
        (split (QueryPhysical.wires (flat b 1) (a+a)) ψ v) y)) x := by
  rw [part,central,← QueryPhysical.split_wires,place_run,← split_promote,active,place_run]

theorem part_plain (ψ : Space (b+1+(a+a))) (v : Bits 1) (x y : Bits a) :
    part ψ v x y =
      split (flat b a) (split (active b a)
        (split (QueryPhysical.wires (flat b 1) (a+a)) ψ v) y) x := by
  rw [active,split_promote,QueryPhysical.split_wires]
  rfl

def branchKey (key : I → Bits a) (z : I) := pack (flat a a) (key z) (zeros a)

def toggle (b : ℕ) (ha : 0 < a) (C : Circuit (b+a)) :=
  swapper b ha ++ central b a C ++ dagger (swapper b ha)

theorem toggle_length (ha : 0 < a) (C : Circuit (b+a)) :
    (toggle b ha C).length = 14*a+C.length := by
  rw [toggle,List.length_append,List.length_append,dagger_cost,swapper,central,
    place_length,place_length,place_length,DigitalPulse.Edge.Echo.exchange_length]
  omega

theorem toggle_action (ha : 0 < a) {key : I → Bits a} {C : Circuit (b+a)}
    {D : I → Circuit b} {E : I → Circuit (b+1)}
    (hc : Branches key C (fun z => run (D z)))
    (hi : ∀ ψ, split (flat b a) (run C ψ) (zeros a) = split (flat b a) ψ (zeros a))
    (hd : ∀ z, PulseSparsePlace.Controls (D z) (E z)) :
    Branches (branchKey key) (toggle b ha C) (fun z => run (E z)) := by
  intro ψ z
  apply (split (flat b 1)).injective
  apply PiLp.ext
  intro v
  rw [hd z]
  change part (run (toggle b ha C) ψ) v (zeros a) (key z) =
    if v 0 then run (D z) (part ψ v (zeros a) (key z)) else part ψ v (zeros a) (key z)
  rw [toggle,run_append,run_append,unswapper_part]
  cases h : v 0
  · simp only [Bool.false_eq_true,if_false]
    rw [central_part,hi,← part_plain,swapper_part,if_neg (by simp [h])]
  · simp only [if_true]
    rw [central_part,hc,← part_plain,swapper_part,if_pos h]

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Sweep
section

/-! A shared seed acts on an ordered array of sites in one pass. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}

open GridTensorCore (Wires state)
open Hot (bankLayout batch)

def sweep {J : Type} (L : Wires (fun _ : J => b) n) (a : ℕ)
    (C : J → Circuit (b+a)) (r : List J) : Circuit (n+a) :=
  r.flatMap (fun j => place (QueryPhysical.wires (bankLayout L j) a) (C j))

theorem sweep_length {J : Type} (L : Wires (fun _ : J => b) n)
    (C : J → Circuit (b+a)) (r : List J) (d : ℕ) (hc : ∀ j, (C j).length = d) :
    (sweep L a C r).length = r.length*d := by
  apply Hot.flat_length
  intro j
  rw [place_length,hc]

theorem sweep_action {J : Type} (L : Wires (fun _ : J => b) n)
    {key : I → Bits a} {C : J → Circuit (b+a)} {D : I → J → Circuit b}
    (hc : ∀ j, Branches key (C j) (fun z => run (D z j))) (r : List J) :
    Branches key (sweep L a C r) (fun z => run (Hot.batch L (D z) r)) := by
  intro ψ z
  dsimp only [sweep,Hot.batch]
  induction r generalizing ψ with
  | nil => rfl
  | cons j r ih =>
    rw [List.flatMap_cons,List.flatMap_cons,run_append,run_append,ih,
      (hc j).place (bankLayout L j),run_place]

theorem sweep_tensor {J : Type} [Fintype J] (L : Wires (fun _ : J => b) n)
    (C : J → Circuit b) (r : List J) (hr : r.Nodup) (h : ∀ j, j ∈ r)
    (x y : Bits n) :
    run (Hot.batch L C r) (ket x) y = ∏ j, run (C j) (ket (GridTensorCore.read L x j))
      (GridTensorCore.read L y j) := by
  erw [← product_ket L x,Hot.batch_action L C r hr,GridTensorCore.state_at]
  simp only [h,if_true]

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Withdraw
section

/-! Transport a gate printer back across a layout with the same physical addresses. Only the data used in the emitted records is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open TMPlaceCore (fast_unsigned cat)
open SmallUniform (binary_k)
variable {B A N P W : ℕ → ℕ} {D : ℕ → Bool}

theorem withdraw_gate {t : (List Computability.Γ')} (e : Layout m n a) (he : ∀ i, i.val = (e (.inl i)).val)
    (g : Gate n) (h : Describes p (placeGate e g) t) : Describes p g t := by
  obtain ⟨M,hM,hT⟩ := h
  refine ⟨M,hM,hT.trans ?_⟩
  erw [TMMatrix.record_eq,TMMatrix.record_eq]
  have hg := Rewire.gate_wire e g id he
  rcases g.arity with h|h
  · erw [(TMParse.one_heading g h).1,(TMParse.one_heading (placeGate e g) h).1,
      ← hg 0 (by omega)]
    rfl
  · erw [TMParse.two_heading g h,TMParse.two_heading (placeGate e g) h,
      ← hg 0 (by omega),← hg 1 (by omega)]
    rfl

theorem withdraw_list {ts : List ((List Computability.Γ'))} (e : Layout m n a) (he : ∀ i, i.val = (e (.inl i)).val)
    (C : Circuit n) (h : List.Forall₂ (Describes p) (place e C) ts) :
    List.Forall₂ (Describes p) C ts := by
  induction C generalizing ts with
  | nil => exact (by cases h; exact .nil)
  | cons g c ih =>
    cases h with
    | cons h₁ h₂ => exact .cons (withdraw_gate e he g h₁) (ih h₂)

theorem withdraw (C : ∀ i, Circuit (N i)) (e : ∀ i, Layout (B i) (N i) (A i))
    (hn : ∀ i, B i = N i) (he : ∀ i j, j.val = (e i (.inl j)).val)
    (hu : Uniform parameters B (fun i => place (e i) (C i))) :
    Uniform parameters N C := by
  obtain ⟨y,hy,hs⟩ := (uniform_iff _ _).mp hu
  refine (uniform_iff _ _).mpr ⟨y,?_,?_⟩
  · have hw : EffectiveLibraryTime.charge parameters (fun i => place (e i) (C i)) =
        EffectiveLibraryTime.charge parameters C := by
      funext t
      rw [EffectiveLibraryTime.charge,EffectiveLibraryTime.charge,place_length]
    rw [hw] at hy
    exact hy
  intro t
  obtain ⟨ts,ht,hw⟩ := hs t
  rw [hn] at hw
  exact ⟨ts,withdraw_list (e _) (he _) (C _) ht,hw⟩

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end

-- Pulse Slot Prepare Single
section

/-! A single genuine design walk, by specializing the uniform two-word printer to one site. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Prepare
open Model Control GridFlagAux
open OriginalAlphabet
open RationalPair (library)
open NandCompiler (zeros ket join)
open DigitalPulse.Edge (Echo.exchange Echo.exchange_length)
open scoped Classical Matrix
variable {I : Type} {n p w K k l a b m s : ℕ}
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open TMPlaceCore (fast_unsigned cat)
open SmallUniform (binary_k)
variable {B A N P W : ℕ → ℕ} {D : ℕ → Bool}

def request (b n : ℕ) (d : Bool) : Hot.Basis.Input := (0,1,b,n,d)

theorem request_fast (hb : Fast B) (hn : Fast N) (hd : Fast D) :
    Fast (fun i => request (B i) (N i) (D i)) :=
  (fast_const 0).pair ((fast_const 1).pair (hb.pair (hn.pair hd)))

theorem pull {V : Hot.Basis.Input → ℕ} {C : ∀ i, Circuit (V i)}
    (hu : Uniform Hot.Basis.parameters V C) {F : ℕ → Hot.Basis.Input} (hf : Fast F) :
    Uniform parameters (fun i => V (F i)) (fun i => C (F i)) := by
  let r := fun s => unsigned (Hot.Basis.toNum (F (TMParse.number s))) ++ TMParse.rest s
  have hr : Poly r :=
    cat (fast_unsigned.comp ((Hot.Actual.fast_toNum.comp hf).comp TMParse.number_fast))
      TMParse.rest_fast
  refine uniform_pullback hu F parameters r hr ?_
  intro i q
  change r _ = Hot.Basis.Query (F i,q)
  unfold r
  rw [Hot.Basis.query_eq,SmallEraseTM.query_eq,TMParse.number_unsigned,TMParse.rest_unsigned]

abbrev seed (b n : ℕ) := n*library.choices b

def one (b n : ℕ) (d : Bool) : Circuit (b+1+seed b n) :=
  codedLetter (b:=b) (a:=seed b n) (oriented d (Hot.walk b n))

def isolate (b n : ℕ) :=
  QueryPhysical.wires (Hot.bankLayout (dataWires 0 1 b) (.inr 0)) (seed b n)

theorem single (b n : ℕ) (d : Bool) :
    Hot.Basis.program (request b n d) = place (isolate b n) (one b n d) := by
  have h : Hot.siteOrder 0 1 = [.inr 0] := by decide
  change Hot.change 0 1 b n d = _
  rw [Hot.change,h,List.flatMap_singleton]
  rfl

theorem isolated (j : Fin (b+1+seed b n)) : j.val = (isolate b n (.inl j)).val := by
  obtain ⟨i,rfl⟩ := (flat (b+1) (seed b n)).surjective j
  cases i with
  | inl i =>
    rw [isolate,Hot.wires_left,Hot.bankLayout_at]
    change i.val = i.val + (b+1)*0
    simp
  | inr i =>
    rw [isolate,Hot.wires_right]
    change b+1+i.val = (0+1)*(b+1)+i.val
    simp

theorem one_uniform (hb : Fast B) (hn : Fast N) (hd : Fast D) :
    Uniform parameters (fun i => B i+1+seed (B i) (N i))
      (fun i => one (B i) (N i) (D i)) := by
  have h := pull Hot.Basis.uniform (request_fast hb hn hd)
  apply withdraw _ (fun i => isolate (B i) (N i)) (fun i => ?_) (fun _ j => isolated j)
  · simp only [single] at h
    exact h
  · simp only [dataSize,zero_add,one_mul]

end FourierSchur.PulseSlot.Variable.Physical.Prepare

end
end
