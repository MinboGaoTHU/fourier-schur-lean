import FourierSchur.TensorPowers.SubstituteExact
import FourierSchur.CircuitAssembly.Dense11
import FourierSchur.AlphabetCircuits.ActiveKeysPaidLeft
import FourierSchur.MatrixMultiplication.Compact
import FourierSchur.Workspace.Rate
import FourierSchur.CircuitAssembly.Dense02
import FourierSchur.Workspace.Step

-- Main Tensor Diagonal
section

/-! Restrict a narrow recursive family to the exact square keys used by
the segments. A width bound equal to capacity contains every partition,
so the child for a height-restricted request needs no conversion gates. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open FourierSchur.Uniform (params)
open SchurSlice (W)
open RecursionNode (tensorCalls invoice)
open GateBounds (narrow all_width)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open ElementarySize (IsPolynomial)
open scoped Classical
variable {a p d s v i q b R : ℕ} {τ : ℝ} (F : Shears τ) (D : MainCount.Driver)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}

def square (x : pvParameter) : pvParameter := (x.1,x.1,x.2.2)
def diagonalWidth (B : pvParameter → ℕ) (x : pvParameter) := B (square x)
def diagonal (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (x : pvParameter) :
    Circuit (W x.1+diagonalWidth B x) := U (square x)

theorem diagonal_uniform (hu : Uniform params (fun x => W x.1+B x) U) :
    Uniform params (fun x => W x.1+diagonalWidth B x) (diagonal U) := by
  apply pvRepack
  exact pvReindex hu TMPair.unpair.fst TMPair.unpair.fst (TMPair.unpair.snd.comp TMPair.unpair.snd)

attribute [local irreducible] EffectiveLibraryBits.Fast
theorem diagonal_fast (hb : Fast (fun z => B (pvOpen z))) :
    Fast (fun z => diagonalWidth B (pvOpen z)) := by
  have he : Fast (fun z => pvEncode (square (pvOpen z))) :=
    TMPair.pair.comp (TMPair.unpair.fst.pair (TMPair.pair.comp
      (TMPair.unpair.fst.pair (TMPair.unpair.snd.comp TMPair.unpair.snd))))
  simpa only [diagonalWidth,pvOpen_encode] using hb.comp he

def narrowAt (i : ℕ) (C : Circuit (W i+b)) (δ : ℝ) : Prop :=
  ∀ x y : Space (W i), (narrow Main.data i i).valid x y → ‖x‖ = 1 →
    ‖run C (clean _ b x) - clean _ b y‖ ≤ δ

theorem diagonal_short {δ : ℝ} (a : ℕ) (hu : narrowAt i (U (i,i,q)) δ) :
    pvShort i a (diagonal U (i,a,q)) δ := by
  rintro x y ⟨r,_,hx,hy⟩
  exact hu x y ⟨r,fun l hl => (hl (all_width l)).elim,hx,hy⟩

theorem diagonal_oracle
    (hu : ∀ i q : ℕ, 2 ≤ i → 10 ≤ q → narrowAt i (U (i,i,q)) (1/(q:ℝ))) :
    pvOracle (diagonal U) :=
  fun i a q hi _ hq => diagonal_short (U:=U) a (hu i q hi hq)

theorem diagonal_acts (ha : 2 ≤ a) (hp : 0 < p) (d s v : ℕ)
    (hu : ∀ i, (i,i) ∈ tensorCalls (max 1 s) a →
      narrowAt i (U (i,i,3*target a s v)) (1/((3*target a s v:ℕ):ℝ))) :
    acts (a^2) p d ha (substitute F D (diagonal U) ha hp d (target a s v) s) ((2:ℝ)^v)⁻¹ :=
  substitute_at F D (U:=diagonal U) ha hp d s v fun i hi =>
    diagonal_short (U:=U) a (hu i hi)

def siteFee (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (x : pvParameter) : ℝ :=
  ((B x + (U x).length:ℕ):ℝ)

theorem sum_sites (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (a s v : ℕ) :
    invoice (fun i _ => childFee (diagonal U) a (target a s v) i)
      (tensorCalls (max 1 s) a) = ((keys a s v).map (siteFee U)).sum := by
  unfold invoice keys
  rw [List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun x hx => ?_
  simp only [Function.comp_apply,← square_mem hx]
  rfl

theorem diagonal_cost (hτ : Rank.omega < τ) :
    ∃ G, IsPolynomial G ∧
    ∀ {B : pvParameter → ℕ} (U : ∀ x : pvParameter, Circuit (W x.1+B x))
      {a v R : ℕ} (ha : 2 ≤ a) (s : ℕ), Nat.clog 2 a ≤ R → v ≤ R →
      ((substitution F D (diagonalWidth B) ha (by omega : 0 < fractionAt v+3)
          (fractionAt v) (target a s v) s +
        (substitute F D (diagonal U) ha (by omega : 0 < fractionAt v+3) (fractionAt v)
          (target a s v) s).length:ℕ):ℝ) ≤
        ((keys a s v).map (siteFee U)).sum +
          (((a^2/max 1 s:ℕ):ℝ)+2) * ((a:ℝ)^τ * (G R:ℝ)) := by
  obtain ⟨G,hG,h⟩ := calibrated_cost F D hτ
  refine ⟨G,hG,?_⟩
  intro B U a v R ha s hm hr
  rw [← sum_sites U]
  exact h (diagonal U) ha s hm hr

end FourierSchur.MainTensor

end
end

-- Main Tensor Installed
section

/-! End-to-end evaluation using the generated Fourier circuit, the physical
count encoder and the Horner shear. All these statements refer to one gate
list, including its inverse. The recursive bill retains the concrete Fourier
costs at the dispatched keys. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open RecursionNode (tensorCalls invoice)
open DigitalPulse.Edge.Dispatch.Coordinate.Inline (Valid)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open ElementarySize (IsPolynomial)
open scoped Classical
variable {a p d s v R : ℕ} {τ : ℝ} (hτ : Rank.omega < τ)
variable {H P E S V : ℕ → ℕ}

def installedWidth (ha : 2 ≤ a) (hp : 0 < p) (d s v : ℕ) :=
  substitution (physical hτ) countDriver psRootExtra ha hp d (target a s v) s

def installed (ha : 2 ≤ a) (hp : 0 < p) (d s v : ℕ) :
    Circuit (installedWidth hτ ha hp d s v) :=
  substitute (physical hτ) countDriver psRoot ha hp d (target a s v) s

theorem installed_acts (ha : 2 ≤ a) (hp : 0 < p) (d s v : ℕ) :
    acts (a^2) p d ha (installed hτ ha hp d s v) ((2:ℝ)^v)⁻¹ := by
  refine substitute_at (physical hτ) countDriver (U:=psRoot) ha hp d s v ?_
  intro i hi
  exact psRoot_oracle _ _ _ (child_range hi).1 ha (by have := target_large a s v; omega)

theorem installed_valid (ha : 2 ≤ a) (d s : ℕ) :
    Valid ha d (installed hτ ha (by omega : 0 < fractionAt d+3) (fractionAt d) s d)
      ((2:ℝ)^d)⁻¹ :=
  valid (installed_acts hτ ha (by omega : 0 < fractionAt d+3) (fractionAt d) s d)

theorem installed_print (hA : Fast H) (hP : Small P) (hD : Small E) (hS : Fast S)
    (hV : Small V) (ha : ∀ z, 2 ≤ H z) (hp : ∀ z, 0 < P z) :
    Fast (fun z => installedWidth hτ (ha z) (hp z) (E z) (S z) (V z)) ∧
    Uniform parameters (fun z => installedWidth hτ (ha z) (hp z) (E z) (S z) (V z))
      (fun z => installed hτ (ha z) (hp z) (E z) (S z) (V z)) ∧
    Uniform parameters (fun z => installedWidth hτ (ha z) (hp z) (E z) (S z) (V z))
      (fun z => dagger (installed hτ (ha z) (hp z) (E z) (S z) (V z))) := by
  have hq := target_fast hA hS hV
  have hg := substitute_uniform (physical hτ) countDriver hA hP hD hq hS ha hp psRoot_uniform
  exact ⟨substitution_fast (physical hτ) countDriver (B:=psRootExtra)
    hA hP hD hq hS ha hp psRootExtra_fast,hg,TMAdjoint.uniform_dagger hg⟩

theorem installed_price :
    ∃ G, IsPolynomial G ∧ ∀ {a v R : ℕ} (ha : 2 ≤ a) (s : ℕ),
      Nat.clog 2 a ≤ R → v ≤ R →
      ((installedWidth hτ ha (by omega : 0 < fractionAt v+3) (fractionAt v) s v +
        (installed hτ ha (by omega : 0 < fractionAt v+3) (fractionAt v) s v).length : ℕ):ℝ) ≤
        invoice (fun k _ => childFee psRoot a (target a s v) k) (tensorCalls (max 1 s) a) +
          (((a^2/max 1 s:ℕ):ℝ)+2) * ((a:ℝ)^τ * (G R:ℝ)) := by
  obtain ⟨G,hG,h⟩ := calibrated_cost (physical hτ) countDriver (dispatch_exponent hτ)
  refine ⟨G,hG,?_⟩
  intro a v R ha s hm hr
  have h₁ : (1:ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  exact (h psRoot ha s hm hr).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h₁ (min_le_left τ 3))
      (by positivity)) (by positivity)))

theorem single_letter_price :
    ∃ G, IsPolynomial G ∧ ∀ {a v R : ℕ} (ha : 2 ≤ a), Nat.clog 2 a ≤ R → v ≤ R →
      installedWidth hτ ha (by omega : 0 < fractionAt v+3) (fractionAt v) 1 v +
        (installed hτ ha (by omega : 0 < fractionAt v+3) (fractionAt v) 1 v).length ≤
          a^5 * G R := by
  obtain ⟨P,hP,h⟩ := fifth_bound (physical hτ) countDriver (dispatch_exponent hτ) (min_le_right τ 3)
  refine ⟨fun r => 2 * P r,(ElementarySize.const 2).mul hP,?_⟩
  intro a v R ha hm hr
  have hc : ∀ i, (i,i) ∈ tensorCalls (max 1 1) a →
      psRootExtra (i,a,3*target a 1 v) + (psRoot (i,a,3*target a 1 v)).length ≤ a^3*0 := by
    intro i hi
    have := child_range hi
    omega
  simpa only [installedWidth,installed,mul_zero,zero_add] using h psRoot ha 1 hm hr hc

end FourierSchur.MainTensor

end
end

-- Main Install Segment
section

/-! A binary printer for the full signed time segment. The temporary key used
inside this printer includes every precision bit. It is charged to one real
controlled invocation, present for every input, including malformed records. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.MainInstall.Segment
open Model Model.Generation EffectiveLibraryBits
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open OriginalAlphabet OriginalAlphabet.ClockLift
open ActiveKeys (step step_uniform step_trace step_min total total_fast)
open Fan.Request (depth depth_fast limit limit_fast level level_fast slots slots_fast slots_pos
  rank_fast input_fast)
open ClockLift.Request (capacity capacity_fast rounds rounds_fast rounds_pos)
open Rack (localBits groupBits)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open GridPrinter (fadd)
variable {M N Z I H O : ℕ → ℕ} {U : ∀ y, Circuit (N y)} {n : ℕ}
variable (A C a : ℝ) (dual : Bool)

def width (M : ℕ → ℕ) (z n : ℕ) :=
  total (limit z) (groupBits z) (localBits z) (M z) (Fan.Request.count A C a dual z)
    (slots z) (capacity z) (OriginalAlphabet.ClockLift.Request.rounds z) (depth A a z) (n+n)

def one (M : ℕ → ℕ) (z i : ℕ) (T : Circuit n) : Circuit (width A C a dual M z n) :=
  step (limit z) (groupBits z) (localBits z) (M z) (capacity z) (OriginalAlphabet.ClockLift.Request.rounds z) (depth A a z)
    (slots_pos z) (Series.atTime A C a dual (Fan.Request.input z) i)
    (Series.label A C a dual (Fan.Request.input z) i) (trigger T)

def slice (M : ℕ → ℕ) (z h o : ℕ) (T : Circuit n) : Circuit (width A C a dual M z n) :=
  (List.range (PulseAddress.total (level z))).flatMap
    (fun j => one A C a dual M z (ActiveKeys.base A a dual z h o+j) T)

def signed (M : ℕ → ℕ) (z h o : ℕ) (T : Circuit n) : Circuit (width A C a dual M z n) :=
  (List.range (Series.repeats A a (Fan.Request.input z))).flatMap
    (fun _ => slice A C a dual M z h o T)

def calls (z : ℕ) := Series.repeats A a (Fan.Request.input z) *
  (PulseAddress.total (level z) * (slots z * OriginalAlphabet.ClockLift.Request.rounds z))

theorem trace (M : ℕ → ℕ) (z h o : ℕ) (T : Circuit n) :
    Trace (trigger T) (signed A C a dual M z h o T) (calls A a z) := by
  refine Series.trace_range (D:=fun _ => slice A C a dual M z h o T) (fun _ => ?_) _
  refine Series.trace_range (D:=fun j => one A C a dual M z (ActiveKeys.base A a dual z h o+j) T)
    (fun j => ?_) _
  exact step_trace (limit z) (groupBits z) (localBits z) (M z) (capacity z) (OriginalAlphabet.ClockLift.Request.rounds z)
    (depth A a z) (slots_pos z) (Series.atTime A C a dual (Fan.Request.input z)
      (ActiveKeys.base A a dual z h o+j)) (Series.label A C a dual (Fan.Request.input z)
      (ActiveKeys.base A a dual z h o+j)) (trigger T)

theorem calls_pos (z : ℕ) : 1 ≤ calls A a z :=
  Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.mul_pos
    (PulseAddress.Bank.total_pos (L:=level z) (Nat.succ_pos _)) (Nat.mul_pos (slots_pos z) (rounds_pos z)))

attribute [local irreducible] EffectiveLibraryBits.Fast Series.atTime
theorem index_fast (hz : Fast Z) (hi : Fast I) :
    Fast (fun y => (Series.atTime A C a dual (Fan.Request.input (Z y)) (I y)).val) := by
  have aux (f : ℕ × ℕ → ℕ) (hf : Fast (fun q : ℕ => f q.unpair)) :
      Fast (fun i => f (Z i,I i)) := by
    have h := hf.comp (Hot.Actual.pair_nat hz hi)
    simpa only [Nat.unpair_pair] using h
  exact aux (fun r => (Series.atTime A C a dual (Fan.Request.input r.1) r.2).val)
    (Series.read_fast A C a dual)

theorem choice_fast (hz : Fast Z) (hi : Fast I) :
    Fast (fun y => Series.label A C a dual (Fan.Request.input (Z y)) (I y)) := by
  have h := (Dynamic.instruction_fast A C a dual).comp (Hot.Actual.pair_nat hz hi)
  simpa only [Dynamic.instruction,Nat.unpair_pair] using h

theorem width_fast (hm : Fast M) (hz : Fast Z) (hn : Fast N) (hu : Uniform parameters N U) :
    Fast (fun y => width A C a dual M (Z y) (N y)) :=
  total_fast (F:=fun y => trigger (U y)) (limit_fast.comp hz) (slots_fast.comp hz)
    (Rack.group_fast.comp hz) (Rack.local_fast.comp hz) (rank_fast.comp hz) (hm.comp hz)
    ((Fan.Request.count_fast A C a dual).comp hz) (capacity_fast.comp hz) (rounds_fast.comp hz)
    ((depth_fast A a).comp hz) (fadd hn hn) (fun y => rounds_pos (Z y)) (uniform_trigger hu)

theorem one_print (hm : Fast M) (hz : Fast Z) (hi : Fast I) (hn : Fast N)
    (hu : Uniform parameters N U) :
    Uniform parameters _ (fun y => one A C a dual M (Z y) (I y) (U y)) :=
  (step_uniform (N:=fun y => N y + N y) (F:=fun y => trigger (U y))
    (I:=fun y => Series.atTime A C a dual (Fan.Request.input (Z y)) (I y))
    (U:=fun y => Series.label A C a dual (Fan.Request.input (Z y)) (I y))
    (limit_fast.comp hz) (slots_fast.comp hz) (Rack.group_fast.comp hz) (Rack.local_fast.comp hz)
    (rank_fast.comp hz) (hm.comp hz) ((Fan.Request.count_fast A C a dual).comp hz)
    (capacity_fast.comp hz) (rounds_fast.comp hz) ((depth_fast A a).comp hz) (fadd hn hn)
    (fun y => slots_pos (Z y)) (fun y => rounds_pos (Z y)) (index_fast A C a dual hz hi)
    (uniform_trigger hu) (fun _ => Nat.succ_pos _) (fun y => Dynamic.depth_positive A a (Z y))
    (choice_fast A C a dual hz hi)).2.1

theorem one_pos (M : ℕ → ℕ) (z i : ℕ) (T : Circuit n) :
    1 ≤ (one A C a dual M z i T).length :=
  step_min (k:=limit z) (Nat.succ_pos _) (groupBits z) (localBits z) (M z) (capacity z)
    (OriginalAlphabet.ClockLift.Request.rounds z) (depth A a z) (slots_pos z) (Series.atTime A C a dual (Fan.Request.input z) i)
    (Series.label A C a dual (Fan.Request.input z) i) (trigger T)

theorem slice_length (M : ℕ → ℕ) (z h o : ℕ) (T : Circuit n) :
    PulseAddress.total (level z) ≤ (slice A C a dual M z h o T).length :=
  Series.expand_length (fun j => one A C a dual M z (ActiveKeys.base A a dual z h o+j) T)
    _ (fun j => one_pos A C a dual M z _ T)

theorem slice_print (hm : Fast M) (hz : Fast Z) (hh : Fast H) (ho : Fast O) (hn : Fast N)
    (hu : Uniform parameters N U) :
    Uniform parameters _ (fun y => slice A C a dual M (Z y) (H y) (O y) (U y)) := by
  refine uniform_range (fun y j => one A C a dual M (Z y)
    (ActiveKeys.base A a dual (Z y) (H y) (O y)+j) (U y)) (width_fast A C a dual hm hz hn hu)
    (PulseAddress.fast_total.comp (level_fast.comp hz))
    (fun y => slice_length A C a dual M (Z y) (H y) (O y) (U y)) ?_
  have hi := fadd ((ActiveKeys.base_fast A a dual hz hh ho).comp TMPair.unpair.fst) TMPair.unpair.snd
  exact one_print A C a dual hm (hz.comp TMPair.unpair.fst) hi (hn.comp TMPair.unpair.fst)
    (uniform_reindex hu TMPair.unpair.fst)

theorem signed_print (hm : Fast M) (hz : Fast Z) (hh : Fast H) (ho : Fast O) (hn : Fast N)
    (hu : Uniform parameters N U) :
    Uniform parameters _ (fun y => signed A C a dual M (Z y) (H y) (O y) (U y)) :=
  SmallAmplifyTM.uniform_copies (slice_print A C a dual hm hz hh ho hn hu)
    ((Series.repeat_fast A a).comp (input_fast.comp hz))
    (fun _ => Nat.pow_pos (Nat.succ_pos _))

open Meter (base count base_fast count_small)
variable {w : ℕ → ℕ → ℕ} {u : ∀ z d, Circuit (w z d)} {R : ℕ → ℕ}

theorem print (hm : Fast M) (hz : Fast Z) (hh : Fast H) (ho : Fast O) (hr : Fast R)
    (hw : Fast (fun y => w (base y) (count y)))
    (hu : Uniform parameters _ (fun y => u (base y) (count y))) :
    Uniform parameters _ (fun z =>
      let d := depth A a (Z z)
      signed A C a dual M (Z z) (H z) (O z) (Meter.pad (R z) d (u z d))) := by
  have hp := Meter.pad_uniform hw (hr.comp base_fast) count_small.binary hu
  have hn := fadd (SmallUniform.max_fast hw (hr.comp base_fast)) (fast_const 1)
  refine Meter.pull (u:=fun z d => signed A C a dual M (Z z) (H z) (O z)
    (Meter.pad (R z) d (u z d))) ((depth_fast A a).comp hz)
    (signed_print A C a dual hm (hz.comp base_fast) (hh.comp base_fast) (ho.comp base_fast) hn hp) ?_
  intro z
  let d := depth A a (Z z)
  refine le_trans ?_ (Rows.enough _ _ (calls_pos A a (Z z))
    (trace A C a dual M (Z z) (H z) (O z) (Meter.pad (R z) d (u z d))))
  rw [Meter.pad_length]
  change d ≤ _
  omega

end FourierSchur.MainInstall.Segment

end
end

-- Main Tensor Pulse
section

/-! An actual generated tensor device with the coarse pulse tariff.
The polynomial tape reserve is independent of the gate-count tariff.
The interval is computed from the binary fan request. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.MainTensor
open Model SmallUniform EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open ClockLift.Request (capacity capacity_fast)
open MainInstall (Source FastWidth Fits Fee)
open MainInstall.Tensor (source ChildCost Admissible children_of_oracle)
open scoped Classical
variable {τ : ℝ} (F : Shears τ) (D : MainCount.Driver)

def stride (z : ℕ) := Nat.sqrt (capacity z)

theorem stride_fast : Fast stride := TMPair.nat_sqrt.comp capacity_fast

theorem stride_cost : ∃ Q, ChildCost psRoot stride Q := by
  obtain ⟨Q,hQ⟩ := root_child_cost
  refine ⟨Q,?_⟩
  intro z d hd i hi
  have hm : Nat.clog 2 (capacity z) ≤ d :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hd
  exact hQ (v:=d) (s:=stride z) (Nat.sqrt_le' _) hm le_rfl hi

def pulse (P : Polynomial ℕ) : Source :=
  source F D psRoot P stride_fast psRootExtra_fast psRoot_uniform
    (children_of_oracle psRoot psRoot_oracle stride)

theorem pulse_fee (hτ : Rank.omega < τ) (ht : τ ≤ 3) (P : Polynomial ℕ) :
    Nonempty (Fee (pulse F D P)) := by
  obtain ⟨Q,hQ⟩ := stride_cost
  exact MainInstall.Tensor.coarse_fee F D psRoot hτ ht stride_fast
    psRootExtra_fast psRoot_uniform (children_of_oracle psRoot psRoot_oracle stride) P hQ

theorem compact_pulse (hτ : Rank.omega < τ) (ht : τ ≤ 3) (hF : F.Compact D) :
    ∃ P, FastWidth (pulse F D P) ∧ Fits (pulse F D P) ∧ Nonempty (Fee (pulse F D P)) := by
  obtain ⟨P,hP⟩ := compact_root F D hF
  have hw : Admissible F D psRootExtra stride P :=
    fun z d => hP (v:=d) (R:=MainInstall.Tensor.radius z d) (Device.cap z) (stride z)
      (le_max_right _ _) (le_max_left _ _)
  have h := children_of_oracle psRoot psRoot_oracle stride
  exact ⟨P,MainInstall.Tensor.source_fast F D psRoot stride_fast
      psRootExtra_fast psRoot_uniform h hw,
    MainInstall.Tensor.source_fits F D psRoot stride_fast psRootExtra_fast psRoot_uniform h hw,
    pulse_fee F D hτ ht P⟩

def pulseProgram (hτ : Rank.omega < τ) : Source := pulse (physical hτ) countDriver 0

theorem pulseProgram_fee (hτ : Rank.omega < τ) : Nonempty (Fee (pulseProgram hτ)) :=
  pulse_fee (physical hτ) countDriver (dispatch_exponent hτ) (min_le_right _ _) 0

end FourierSchur.MainTensor

end
end

-- Main Tensor Gate Count
section

/-! A bound for the physical gate count with a single sum of the lengths of
recursive programs. The caller's scratch registers are measured separately. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor
open Model SmallUniform
open SchurSlice (W)
open RecursionNode (tensorCalls invoice)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open ElementarySize (IsPolynomial)
open scoped Classical
variable {a p d s v q : ℕ} {τ : ℝ} (F : Shears τ) (D : MainCount.Driver)
variable {B : pvParameter → ℕ} (U : ∀ x : pvParameter, Circuit (W x.1+B x))

theorem omitted_free (a s q : ℕ) :
    invoice (fun i _ => childFee omitted a q i) (tensorCalls (max 1 s) a) = 0 := by
  rw [RecursionNode.invoice_tensor,Recursion.packed]
  simp [childFee,omitted,bare]

theorem lengths (ha : 2 ≤ a) (hp : 0 < p) (d s v : ℕ) :
    ((substitute F D (diagonal U) ha hp d (target a s v) s).length:ℝ) =
      ((substitute F D omitted ha hp d (target a s v) s).length:ℝ) +
        (((keys a s v).map (fun x => (U x).length)).sum:ℝ) := by
  rw [substitute_exact F D _ ha hp d (target_large a s v) s]
  congr 1
  unfold invoice keys
  rw [List.map_map,Nat.cast_list_sum,List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  rcases x with ⟨i,j⟩
  have he : i = j := square_mem hx
  subst j
  rfl

theorem gate_equation (ha : 2 ≤ a) (hp : 0 < p) (d s v : ℕ) :
    (substitute F D (diagonal U) ha hp d (target a s v) s).length =
      (substitute F D omitted ha hp d (target a s v) s).length +
        ((keys a s v).map (fun x => (U x).length)).sum := by
  exact_mod_cast lengths F D U ha hp d s v

theorem gate_equation_inverse (ha : 2 ≤ a) (hp : 0 < p) (d s v : ℕ) :
    (dagger (substitute F D (diagonal U) ha hp d (target a s v) s)).length =
      (dagger (substitute F D omitted ha hp d (target a s v) s)).length +
        ((keys a s v).map (fun x => (U x).length)).sum := by
  rw [pvDagger_length,pvDagger_length,gate_equation F D U ha hp d s v]

theorem outside_cost (hτ : Rank.omega < τ) :
    ∃ G, IsPolynomial G ∧ ∀ {a v R : ℕ} (ha : 2 ≤ a) (s : ℕ),
      Nat.clog 2 a ≤ R → v ≤ R →
      ((substitute F D omitted ha (by omega : 0 < fractionAt v+3)
        (fractionAt v) (target a s v) s).length:ℝ) ≤
        (((a^2/max 1 s:ℕ):ℝ)+2) * ((a:ℝ)^τ * (G R:ℝ)) := by
  obtain ⟨G,hG,h⟩ := calibrated_cost F D hτ
  refine ⟨G,hG,?_⟩
  intro a v R ha s hm hr
  have hz := h omitted ha s hm hr
  rw [omitted_free,zero_add] at hz
  exact (Nat.cast_le.mpr (Nat.le_add_left ..)).trans hz

theorem diagonal_gates (hτ : Rank.omega < τ) :
    ∃ G, IsPolynomial G ∧
    ∀ {B : pvParameter → ℕ} (U : ∀ x : pvParameter, Circuit (W x.1+B x))
      {a v R : ℕ} (ha : 2 ≤ a) (s : ℕ), Nat.clog 2 a ≤ R → v ≤ R →
      ((substitute F D (diagonal U) ha (by omega : 0 < fractionAt v+3)
        (fractionAt v) (target a s v) s).length:ℝ) ≤
        (((a^2/max 1 s:ℕ):ℝ)+2) * ((a:ℝ)^τ * (G R:ℝ)) +
        (((keys a s v).map (fun x => (U x).length)).sum:ℝ) := by
  obtain ⟨G,hG,h⟩ := outside_cost F D hτ
  refine ⟨G,hG,?_⟩
  intro B U a v R ha s hm hr
  rw [lengths]
  exact add_le_add (h ha s hm hr) le_rfl

end FourierSchur.MainTensor

end
end

-- Main Install Execution
section

/-! A concrete execution with the uniform capacity Fourier transform, fixed
matrix multiplication, and the count encoder and eraser on their actual wires.
The segment limit is a binary function of the fan request. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
noncomputable section
namespace FourierSchur.MainInstall.Execution
open Model Model.Generation EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open Fan.Request (level depth depth_fast slots)
open ClockLift.Request (capacity rounds)
open Device (cap)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open DigitalPulse.Edge.Echo (twin)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound controls)
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Guard (Trace inverted)
open SmallUniform (psRoot psRootExtra psRoot_uniform psRoot_oracle pvOpen)
open SmallEraseTM (parameters)
open MainTensor (physical countDriver psRootExtra_fast)
variable {τ A a : ℝ} (hτ : Rank.omega < τ) {S : ℕ → ℕ} {z : ℕ}

def program (S : ℕ → ℕ) (A a : ℝ) (z : ℕ) :=
  Tensor.program (physical hτ) countDriver psRoot S 0 A a z

theorem forward (hs : Fast S) (A a : ℝ) :
    Uniform parameters _ (program hτ S A a) :=
  Tensor.generated (physical hτ) countDriver psRoot 0 hs psRootExtra_fast psRoot_uniform A a

theorem both (hs : Fast S) (A a : ℝ) :
    Uniform parameters _ (program hτ S A a) ∧
    Uniform parameters _ (fun z => dagger (program hτ S A a z)) ∧
    Uniform parameters _ (fun z => trigger (program hτ S A a z)) ∧
    Uniform parameters _ (fun z => dagger (trigger (program hτ S A a z))) := by
  have hp := forward hτ hs A a
  have hc := DigitalPulse.Edge.Echo.Local.uniform_trigger hp
  exact ⟨hp,TMAdjoint.uniform_dagger hp,hc,TMAdjoint.uniform_dagger hc⟩

theorem cells (hs : Fast S) (A a : ℝ) :
    Uniform parameters _ (fun z => Rows.cell z (depth A a z) (program hτ S A a z)) ∧
    Uniform parameters _ (fun z => dagger (Rows.cell z (depth A a z) (program hτ S A a z))) := by
  have h := Rows.print_cell (u:=Tensor.raw (physical hτ) countDriver psRoot S)
    (depth_fast A a) (Tensor.allot_fast 0 A a)
    (Tensor.expanded_size (physical hτ) countDriver hs psRootExtra_fast)
    (Tensor.expanded_print (physical hτ) countDriver psRoot hs psRoot_uniform)
  exact ⟨h,TMAdjoint.uniform_dagger h⟩

def grouped (S : ℕ → ℕ) (A a : ℝ) (side : Bool) (z : ℕ) :=
  Rows.sheet side z (depth A a z) (program hτ S A a z)

theorem generated (hs : Fast S) (A a : ℝ) (side : Bool) :
    Uniform parameters _ (grouped hτ S A a side) ∧
    Uniform parameters _ (fun z => dagger (grouped hτ S A a side z)) := by
  have h := Rows.print_sheet (u:=Tensor.raw (physical hτ) countDriver psRoot S)
    side (depth_fast A a) (Tensor.allot_fast 0 A a)
    (Tensor.expanded_size (physical hτ) countDriver hs psRootExtra_fast)
    (Tensor.expanded_print (physical hτ) countDriver psRoot hs psRoot_uniform)
  exact ⟨h,TMAdjoint.uniform_dagger h⟩

theorem trace (S : ℕ → ℕ) (A a : ℝ) (side : Bool) (z : ℕ) :
    let T := trigger (program hτ S A a z)
    let C := grouped hτ S A a side z
    Trace T C (slots z * OriginalAlphabet.ClockLift.Request.rounds z) ∧ Trace (dagger T) (dagger C) (slots z * OriginalAlphabet.ClockLift.Request.rounds z) := by
  have h := Rows.sheet_trace side z (depth A a z) (program hτ S A a z)
  exact ⟨h,inverted h⟩

theorem acts (S : ℕ → ℕ) (A a : ℝ) (z : ℕ) :
    let d := depth A a z
    MainTensor.acts ((capacity z)^2) (fractionAt d+3) (fractionAt d) (cap z)
      (program hτ S A a z) ((2:ℝ)^d)⁻¹ :=
  Tensor.acts (physical hτ) countDriver psRoot 0
    (Tensor.children_of_oracle psRoot psRoot_oracle S z (depth A a z))

theorem promised (S : ℕ → ℕ) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (ClockLift.Request.target A a) (level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*level z)) :
    let T := program hτ S A a z
    PulseSparsePlace.Controls (twin T) (trigger T) ∧
    ClockLift.Request.guaranteed coeff A a z H.1 T :=
  ⟨controls _,Tensor.controlled (physical hτ) countDriver psRoot 0
    Coherent.coefficients ha hA H hD
    (Tensor.children_of_oracle psRoot psRoot_oracle S z (depth A a z))⟩

theorem count (S : ℕ → ℕ) (A a : ℝ) (side : Bool) (z : ℕ) :
    let d := depth A a z
    let T := Tensor.raw (physical hτ) countDriver psRoot S z d
    let C := grouped hτ S A a side z
    C.length = Rows.routing side z d + (slots z * OriginalAlphabet.ClockLift.Request.rounds z) * (trigger (program hτ S A a z)).length ∧
    (dagger C).length = C.length ∧
    C.length ≤ Rows.routing side z d + (slots z * OriginalAlphabet.ClockLift.Request.rounds z) * (30*(2*(d+1)+T.length)) := by
  intro d T C
  have e := Rows.sheet_count side z d (program hτ S A a z)
  refine ⟨e,dagger_cost _,e.trans_le (Nat.add_le_add le_rfl ?_)⟩
  apply Nat.mul_le_mul_left
  exact (trigger_bound (program hτ S A a z)).2.trans_eq (congrArg (30 * ·)
    (Tensor.length (physical hτ) countDriver psRoot 0 S A a z))

end FourierSchur.MainInstall.Execution

end
end

-- Main Tensor Compact
section

/-! Specialization to the recycled matrix multiplication workspace, with
the actual count preparation, erasure and four-call interval circuits. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.MainTensor
open MainInstall (Source FastWidth Fits Fee)
variable {τ : ℝ}

def recycled (F : MainSpace.Family τ) : Shears τ where
  shearWidth D {a p κ} ha hp hk l d := MainHorner.Compact.shearWidth F D ha hp hk l d
  shear D {a p κ} ha hp hk l d := MainHorner.Compact.shear F D ha hp hk l d
  shear_ok D {a p κ L} [NeZero L] {A c R} ha hp hk d hl hA hL hn he :=
    MainHorner.Compact.shear_ok F D ha hp hk d hl hA hL hn he
  shear_cost D hτ := MainHorner.Compact.shear_cost F D hτ
  shearWidth_fast D {l f u e r} hL hf hp hκ hd ha h₁ hk :=
    MainHorner.Compact.shearWidth_fast F D hL hf hp hκ hd ha h₁ hk
  shear_print D {l f u e r} hL hf hp hκ hd ha h₁ hk hv :=
    MainHorner.Compact.shear_print F D hL hf hp hκ hd ha h₁ hk hv

theorem recycled_compact (F : MainSpace.Family τ) (D : MainCount.Driver) :
    (recycled F).Compact D := MainHorner.Compact.shear_width_cost F D

theorem compact_exists (hτ : Rank.omega < τ) :
    ∃ (F : Shears τ) (D : MainCount.Driver), F.Compact D := by
  obtain ⟨M⟩ := MainSpace.uniform_product hτ
  exact ⟨recycled M, countDriver, recycled_compact M countDriver⟩

def compact (hτ : Rank.omega < τ) : Shears (min τ 3) :=
  recycled (Classical.choice (MainSpace.uniform_product (dispatch_exponent hτ)))

theorem compact_fit (hτ : Rank.omega < τ) : (compact hτ).Compact countDriver :=
  recycled_compact _ _

theorem compact_ready (hτ : Rank.omega < τ) :
    ∃ P, FastWidth (pulse (compact hτ) countDriver P) ∧
      Fits (pulse (compact hτ) countDriver P) ∧ Nonempty (Fee (pulse (compact hτ) countDriver P)) :=
  compact_pulse (compact hτ) countDriver (dispatch_exponent hτ) (min_le_right τ 3) (compact_fit hτ)

def compactSource (hτ : Rank.omega < τ) : Source :=
  pulse (compact hτ) countDriver (compact_ready hτ).choose

theorem compactSource_fast (hτ : Rank.omega < τ) : FastWidth (compactSource hτ) :=
  (compact_ready hτ).choose_spec.1

theorem compactSource_fits (hτ : Rank.omega < τ) : Fits (compactSource hτ) :=
  (compact_ready hτ).choose_spec.2.1

def compactSource_fee (hτ : Rank.omega < τ) : Fee (compactSource hτ) :=
  Classical.choice (compact_ready hτ).choose_spec.2.2

end FourierSchur.MainTensor

end
end

-- Main Install Signed
section

/-! A signed section 7 segment with the actual section 8 oracle, the same
physical trace in both directions and the expanded-key printer on binary data. -/
set_option autoImplicit false
set_option maxHeartbeats 142000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1400
noncomputable section
namespace FourierSchur.MainInstall.Execution
open Model Model.Generation EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open SmallUniform (psRoot psRootExtra psRoot_uniform psRoot_oracle uniform_reindex)
open SmallEraseTM (parameters)
open MainTensor (physical countDriver psRootExtra_fast)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Local (trigger)
variable {τ : ℝ} (hτ : Rank.omega < τ) {S Z H O M : ℕ → ℕ}

def implementation (hS : Fast S) : Source :=
  Tensor.source (physical hτ) countDriver psRoot 0 hS psRootExtra_fast psRoot_uniform
    (Tensor.children_of_oracle psRoot psRoot_oracle S)

def signed (S : ℕ → ℕ) (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z h o : ℕ) :=
  Segment.signed A C a dual M z h o (program hτ S A a z)

theorem signed_trace (S : ℕ → ℕ) (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z h o : ℕ) :
    let T := trigger (program hτ S A a z)
    let U := signed hτ S A C a dual M z h o
    Trace T U (Segment.calls A a z) ∧ Trace (dagger T) (dagger U) (Segment.calls A a z) := by
  have ht := Segment.trace A C a dual M z h o (program hτ S A a z)
  exact ⟨ht,inverted ht⟩

attribute [local irreducible] Tensor.rawWidth Tensor.raw
theorem signed_uniform (hS : Fast S) (A C a : ℝ) (dual : Bool) (hm : Fast M)
    (hz : Fast Z) (hh : Fast H) (ho : Fast O) :
    let U := fun z => signed hτ S A C a dual M (Z z) (H z) (O z)
    Uniform parameters _ U ∧ Uniform parameters _ (fun z => dagger (U z)) := by
  have hf := Hot.Actual.pair_nat (hz.comp Meter.base_fast) TMPair.unpair.snd
  have hw := (Tensor.expanded_size (physical hτ) countDriver hS psRootExtra_fast).comp hf
  have hu := uniform_reindex
    (Tensor.expanded_print (physical hτ) countDriver psRoot hS psRoot_uniform) hf
  let f := fun y : ℕ => Nat.pair (Z (Meter.base y)) y.unpair.2
  have h₁ : (fun y => Meter.base (f y)) = fun y => Z (Meter.base y) := by
    funext y
    simp only [f,Meter.base,Nat.unpair_pair]
  have h₂ : (fun y => Meter.count (f y)) = Meter.count := by
    funext y
    simp only [f,Meter.count,Nat.unpair_pair]
  have fixup (x y : ℕ → ℕ) (hx : x = fun y => Z (Meter.base y)) (hy : y = Meter.count)
      (w : ℕ → ℕ → ℕ) (u : ∀ i j, Circuit (w i j))
      (hw : Fast (fun z => w (x z) (y z)))
      (hu : Uniform parameters _ (fun z => u (x z) (y z))) :
      Fast (fun z => w (Z (Meter.base z)) (Meter.count z)) ∧
      Uniform parameters _ (fun z => u (Z (Meter.base z)) (Meter.count z)) := by
    subst x y
    exact ⟨hw,hu⟩
  have ⟨hw',hu'⟩ := fixup _ _ h₁ h₂
    (Tensor.rawWidth (physical hτ) countDriver psRootExtra S)
    (Tensor.raw (physical hτ) countDriver psRoot S) hw hu
  have hp := Segment.print A C a dual
    (w:=fun z d => Tensor.rawWidth (physical hτ) countDriver psRootExtra S (Z z) d)
    (u:=fun z d => Tensor.raw (physical hτ) countDriver psRoot S (Z z) d)
    hm hz hh ho ((Tensor.allot_fast 0 A a).comp hz) hw' hu'
  exact ⟨hp,TMAdjoint.uniform_dagger hp⟩

end FourierSchur.MainInstall.Execution

namespace FourierSchur.OriginalAlphabet.ActiveKeys
open MainInstall.Execution (implementation signed)
variable {τ : ℝ} (hτ : Rank.omega < τ) {S : ℕ → ℕ} (hS : EffectiveLibraryBits.Fast S)
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gatesWith)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

theorem segment_identity [E : MainInstall.Source] (A C a : ℝ) (dual : Bool)
    (M : ℕ → ℕ) (z h o : ℕ) :
    segmentWith (engine:=E) A C a dual M z h o =
    MainInstall.Segment.signed A C a dual M z h o (gatesWith A a z) := by
  rfl

theorem segment_transport {w b : ℕ} {U V : Circuit w} {X Y : I → Fin b → Space w}
    {δ : ℝ} (h : U = V) (hU : CircuitBound U X Y δ) : CircuitBound V X Y δ := by
  subst V
  exact hU

attribute [local irreducible] segmentWith MainInstall.Segment.signed packetWith
theorem source_segment [E : MainInstall.Source] (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (u : Bits (M z)) (L : Sector z k) (R : Sector z l)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hD₁ : 1 ≤ Fan.Request.dim z) (hC : 128*(a+1) ≤ C)
    (dist : Haar.Design (dimension z)) (x : I → States k l (2^groupBits z) (2^localBits z))
    (hd : dist.Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-(C*cut (Fan.Request.level z) countPower*Fan.Request.level z))))
    (hk : k ≤ dimension z * 2^localBits z) (hl : l ≤ dimension z * 2^localBits z)
    (hn : HasSum (fun i => ‖x i‖^2) 1) (hx : ∀ i, SetZero (x i))
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (o : Fin (All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z)))) :
    let y := Select.chosenTime A C a dual (Fan.Request.input z) t h o
    let Y := QueryPrecision.evolution (blockHamiltonian k l (dimension z) dual) (dimension z:ℕ) y
    let J := packetWith (engine:=E) A C a dual M z θ t he u L R dist
    CircuitBound (MainInstall.Segment.signed A C a dual M z h.val o.val (gatesWith A a z)) (fun i j => J (x i) j)
      (fun i j => J (Y (x i)) j) (Real.exp (-(Request.target A a)*Fan.Request.level z)) := by
  have hg := signedWith (engine:=E) (M:=M) (z:=z) (θ:=θ)
    hr hs t he u L R ha hA H hD hD₁ hC dist x hd hk hl hn hx h o
  have hg' := segment_transport (segment_identity (E:=E) A C a dual M z h.val o.val) hg
  exact hg'

theorem tensor_segment (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (u : Bits (M z)) (L : Sector z k) (R : Sector z l)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hD₁ : 1 ≤ Fan.Request.dim z) (hC : 128*(a+1) ≤ C)
    (dist : Haar.Design (dimension z)) (x : I → States k l (2^groupBits z) (2^localBits z))
    (hd : dist.Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-(C*cut (Fan.Request.level z) countPower*Fan.Request.level z))))
    (hk : k ≤ dimension z * 2^localBits z) (hl : l ≤ dimension z * 2^localBits z)
    (hn : HasSum (fun i => ‖x i‖^2) 1) (hx : ∀ i, SetZero (x i))
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (o : Fin (All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z)))) :
    let y := Select.chosenTime A C a dual (Fan.Request.input z) t h o
    let Y := QueryPrecision.evolution (blockHamiltonian k l (dimension z) dual) (dimension z:ℕ) y
    let J := packetWith (engine:=implementation hτ hS) A C a dual M z θ t he u L R dist
    CircuitBound (MainInstall.Execution.signed hτ S A C a dual M z h.val o.val) (fun i j => J (x i) j)
      (fun i j => J (Y (x i)) j) (Real.exp (-(Request.target A a)*Fan.Request.level z)) := by
  exact source_segment (E:=implementation hτ hS) (M:=M) (z:=z) (θ:=θ)
    hr hs t he u L R ha hA H hD hD₁ hC dist x hd hk hl hn hx h o

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Main Install Wide
section

/-! Cubic space for the existing Horner product. This estimate enables the
ordinary binary width printer for the entire dense clock, without assuming
a compact matrix multiply or a bound on the number of Fourier segments. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.MainInstall.Wide
open Model Model.Generation EffectiveLibraryBits
open SmallEraseTM (parameters)
open SmallUniform (psRoot psRootExtra psRoot_uniform psRoot_oracle fast_power polynomial_fast)
open MainTensor (physical countDriver psRootExtra_fast)
open OriginalAlphabet OriginalAlphabet.ClockLift
open Fan.Request (depth depth_fast)
open ClockLift.Request (capacity capacity_fast)
open Device (cap)
open GridPrinter (fadd fmul)
variable {τ : ℝ} (hτ : Rank.omega < τ) {S : ℕ → ℕ} (P : Polynomial ℕ)

def bound (P : Polynomial ℕ) (z d : ℕ) := (capacity z)^3 * P.eval (Tensor.radius z d)

theorem bound_fast (A a : ℝ) : Fast (fun z => bound P z (depth A a z)) :=
  fmul ((fast_power 3).comp capacity_fast) ((polynomial_fast P).comp
    (SmallUniform.max_fast (depth_fast A a) (PulseAddress.small_clog.binary.comp capacity_fast)))

def LayoutBound (P : Polynomial ℕ) :=
  ∀ S z d, Tensor.rawWidth (physical hτ) countDriver psRootExtra S z d ≤ bound P z d

theorem cubic : ∃ Q, LayoutBound hτ Q := by
  obtain ⟨G,hG,h⟩ := MainTensor.calibrated_width (physical hτ) countDriver
    (MainTensor.dispatch_exponent hτ)
  obtain ⟨Q,hQ⟩ := ((ElementarySize.const 8).mul MainTensor.rootSpaceFee_poly).add hG
  refine ⟨Q,fun S z d => ?_⟩
  let R := Tensor.radius z d
  have hm : Nat.clog 2 (capacity z) ≤ R := le_max_right ..
  have hd : d ≤ R := le_max_left ..
  have hb : 1 ≤ (capacity z:ℝ) := by exact_mod_cast (show 1 ≤ capacity z from le_trans (by decide) (cap z))
  have hs := h (B:=psRootExtra) (cap z) (S z) hm hd (fun _ hi => MainTensor.child_space hm hd hi)
  have he : (capacity z:ℝ)^(min τ 3) ≤ (capacity z:ℝ)^3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
  have hp : (capacity z:ℝ)^2 ≤ (capacity z:ℝ)^3 := pow_le_pow_right₀ hb (by decide)
  apply (Nat.cast_le (α:=ℝ)).mp
  refine hs.trans ?_
  change _ ≤ (((capacity z)^3 * Q.eval R:ℕ):ℝ)
  rw [hQ]
  push_cast
  calc
    _ ≤ 8 * ((capacity z:ℝ)^3 * MainTensor.rootSpaceFee R) + (capacity z:ℝ)^3 * G R :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))
        (by norm_num)) (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
    _ = _ := by ring

def width (S : ℕ → ℕ) (P : Polynomial ℕ) (A a : ℝ) (z : ℕ) :=
  Meter.span (Tensor.rawWidth (physical hτ) countDriver psRootExtra S z (depth A a z))
    (bound P z (depth A a z))

def program (S : ℕ → ℕ) (P : Polynomial ℕ) (A a : ℝ) (z : ℕ) : Circuit (width hτ S P A a z) :=
  Meter.pad (bound P z (depth A a z)) (depth A a z)
    (Tensor.raw (physical hτ) countDriver psRoot S z (depth A a z))

theorem width_eq (h : LayoutBound hτ P) (S : ℕ → ℕ) (A a : ℝ) (z : ℕ) :
    width hτ S P A a z = bound P z (depth A a z) + 1 := by
  rw [width,Meter.span,max_eq_right (h S z _)]

theorem fast (h : LayoutBound hτ P) (S : ℕ → ℕ) (A a : ℝ) : Fast (width hτ S P A a) := by
  rw [funext (width_eq hτ P h S A a)]
  exact fadd (bound_fast P A a) (fast_const 1)

theorem print (hs : Fast S) (A a : ℝ) :
    Uniform parameters _ (program hτ S P A a) :=
  Meter.print (u:=Tensor.raw (physical hτ) countDriver psRoot S)
    (w:=Tensor.rawWidth (physical hτ) countDriver psRootExtra S)
    (bound_fast P A a) (depth_fast A a)
    (Tensor.expanded_size (physical hτ) countDriver hs psRootExtra_fast)
    (Tensor.expanded_print (physical hτ) countDriver psRoot hs psRoot_uniform)

theorem length (S : ℕ → ℕ) (A a : ℝ) (z : ℕ) :
    (program hτ S P A a z).length = (Execution.program hτ S A a z).length := by
  exact (Meter.pad_length (bound P z (depth A a z)) (depth A a z)
    (Tensor.raw (physical hτ) countDriver psRoot S z (depth A a z))).trans
      (Tensor.length (physical hτ) countDriver psRoot 0 S A a z).symm

theorem action (S : ℕ → ℕ) (A a : ℝ) (z : ℕ) :
    let d := depth A a z
    let j := DigitalPulse.Edge.Series.Tests.Factors.Deploy.fractionAt d
    MainTensor.acts ((capacity z)^2) (j+3) j (cap z) (program hτ S P A a z) ((2:ℝ)^d)⁻¹ :=
  Meter.pad_acts _ _ (MainTensor.installed_acts hτ (cap z) (Tensor.positive (depth A a z))
    (DigitalPulse.Edge.Series.Tests.Factors.Deploy.fractionAt (depth A a z)) (S z) (depth A a z))

def engine (hs : Fast S) : Source where
  cols := width hτ S P
  word := program hτ S P
  reserve := 0
  print := print hτ P hs
  ok ha hA z hL := MainInstall.insert hL (Tensor.tolerance ha hA hL) (action hτ P S _ _ z)

theorem fast_engine (hs : Fast S) (h : LayoutBound hτ P) : FastWidth (engine hτ P hs) where
  size := fast hτ P h S

end FourierSchur.MainInstall.Wide

end
end
