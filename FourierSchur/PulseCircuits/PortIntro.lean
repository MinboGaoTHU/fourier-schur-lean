import FourierSchur.AlphabetCircuits.ActiveKeysAmplitude
import FourierSchur.PulseCircuits.RestrictRounding
import FourierSchur.AlphabetCircuits.ActiveKeysJoint
import FourierSchur.PulseCircuits.WireSides
import FourierSchur.PulseCircuits.WireRows
import FourierSchur.PulseGeneration.PathLabel

-- Pulse Slot Port Intro
section

/-! Restore the control wires of the occupied words, without changing the physical letter order. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

theorem restore (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Restrict.Fits p w K j D)
    (v : Restrict.Raw p w K j D) :
    Model.clean (dataWidth K p w) ((K+K)*1) (packet h hw hc v) =
      ∑ i, Masked.loaded K p w (wordPart i (wordsAt (Restrict.embed h hw hc v) i)) := by
  change Masked.loaded K p w (collect (wordsAt (Restrict.embed h hw hc v))) = _
  rw [collect,map_sum]

def point (t : Clocks A C z) (v : SourceSpace z j) : Family A C z j :=
  fun y => if y = t then v else 0

theorem collapse (t : Clocks A C z) (v : SourceSpace z j) :
    Real.sqrt (∑ y, ‖point (A:=A) (C:=C) (z:=z) t v y‖^2) = ‖v‖ := by
  rw [Finset.sum_eq_single t]
  · simp [point,Real.sqrt_sq (norm_nonneg _)]
  · intro y _ h
    simp [point,h]
  · simp

theorem advances (dual : Bool) (t : Clocks A C z) (v : SourceSpace z j) :
    evolveAll A C dual z (point t v) =
      point t (Restrict.act dual (PulseSlot.Signed.duration (Retained.Timed.precision A C (Fan.Request.input z)) t) v) := by
  funext y
  simp only [point,evolveAll]
  split
  · rename_i hy
    subst y
    rfl
  · exact Restrict.act_null _ _

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Masks
section

/-! Sum the original-alphabet frame embeddings over all occupation patterns before attaching the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

abbrev base (z : ℕ) := dataWidth (Fan.Request.limit z) (groupBits z) (localBits z)
abbrev flags (z : ℕ) := (Fan.Request.limit z + Fan.Request.limit z)*1
abbrev panel (z : ℕ) := Masked.total (Fan.Request.limit z) (groupBits z) (localBits z)
abbrev span (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :=
  widthPlus A C a dual M z w + annotations A C z
abbrev matchesDim (z j : ℕ) :=
  Restrict.Fits (groupBits z) (localBits z) (Fan.Request.limit z) j (Fan.Request.dim z)

def surface (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) (t : Clocks A C z) :
    Space (panel z) →ₗᵢ[ℂ] Space (widthPlus A C a dual M z w) :=
  (ReachPad (ActiveKeys.extra A C a dual M z w)).comp
    ((ReachPad (ActiveKeys.blank_room A C a dual M z)).comp
      (slot (flat (panel z) (ActiveKeys.spectator A C a dual M z))
        (join (zeros (M z)) (clockReady A C a dual (Fan.Request.input z) t))))

theorem masks (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) (t : Clocks A C z)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (hc : matchesDim z j) (x : Family A C z j) :
    (∑ i : Branches z, branchInput A C a dual M z w hj hw x (t,i)) =
    surface A C a dual M z w t (Model.clean (base z) (flags z) (packet hj hw hc (x t))) := by
  rw [restore hj hw hc (x t)]
  erw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [branchInput,ActiveKeys.encoded,ActiveKeys.fresh,ActiveKeys.bare,surface,
    wordPart,wordsAt,Restrict.embed]
  rfl

theorem isolate (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) (t : Clocks A C z)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (hc : matchesDim z j) (v : SourceSpace z j) :
    ActiveKeys.bundle A C a dual M z w hj hw (point t v) =
    Model.clean _ (annotations A C z)
      (surface A C a dual M z w t (Model.clean (base z) (flags z) (packet hj hw hc v))) := by
  unfold ActiveKeys.bundle
  rw [Fintype.sum_prod_type]
  simp_rw [masks A C a dual M z w _ hj hw hc]
  rw [Finset.sum_eq_single t]
  · simp only [point, if_true]
  · intro y _ h
    simp only [point,if_neg h,map_zero]
    exact map_zero _
  · simp

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Lift
section

/-! Insert a printed digital clock directly into its idle wires. The auxiliary register for the coherent mask labels stays empty. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua.Print (clockSpectator clockSpectator_action clockSpectator_length)
open Retained (Timed.clock)

theorem fitClock (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :
    panel z + ActiveKeys.spectator A C a dual M z ≤ span A C a dual M z w :=
  (ActiveKeys.blank_room A C a dual M z).trans
    ((ActiveKeys.extra A C a dual M z w).trans (Nat.le_add_right _ _))

theorem fitPanel (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :
    panel z ≤ span A C a dual M z w :=
  le_trans (Nat.le_add_right _ _) (fitClock A C a dual M z w)

theorem fitBase (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ) :
    base z ≤ span A C a dual M z w :=
  le_trans (Nat.le_add_right (base z) (flags z)) (fitPanel A C a dual M z w)

def load (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (V : Circuit (Retained.Timed.clock A C (Fan.Request.input z))) :
    Circuit (span A C a dual M z w) :=
  Vacua.fill (panel z) (fitClock A C a dual M z w) (clockSpectator A C a dual M z V)

theorem load_length (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    (V : Circuit (Retained.Timed.clock A C (Fan.Request.input z))) :
    (load A C a dual M z w V).length = V.length := by
  rw [load,Vacua.fill_length,clockSpectator_length]

theorem padded {l m n N b : ℕ} (h : m ≤ n) (g : n ≤ N)
    (lead : Space l →ₗᵢ[ℂ] Space m) (v : Space l) (u : m ≤ N+b) :
    ReachPad u (lead v) =
      Model.clean N b (((ReachPad g).comp ((ReachPad h).comp lead)) v) := by
  change ReachPad u (lead v) = Model.clean N b (ReachPad g (ReachPad h (lead v)))
  rw [← ReachPad_add,ReachPad_comp,ReachPad_comp]

theorem rise (a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    {t : Clocks A C z} {V : Circuit (Retained.Timed.clock A C (Fan.Request.input z))}
    (hv : run V (ket (zeros _)) = ket t) (v : Space (panel z)) :
    run (load A C a dual M z w V) (ReachPad (fitPanel A C a dual M z w) v) =
      Model.clean _ (annotations A C z) (surface A C a dual M z w t v) := by
  erw [load,Vacua.fill_run, clockSpectator_action a dual M z hv, withSeed_ket]
  exact padded (ActiveKeys.blank_room A C a dual M z) (ActiveKeys.extra A C a dual M z w)
    (slot (flat (panel z) (ActiveKeys.spectator A C a dual M z))
      (join (zeros (M z)) (clockReady A C a dual (Fan.Request.input z) t))) v (fitClock A C a dual M z w)

theorem attach (a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    {t : Clocks A C z} {V : Circuit (Retained.Timed.clock A C (Fan.Request.input z))}
    (hv : run V (ket (zeros _)) = ket t)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (hc : matchesDim z j) (v : SourceSpace z j) :
    run (load A C a dual M z w V)
      (ReachPad (fitBase A C a dual M z w) (packet hj hw hc v)) =
    ActiveKeys.bundle A C a dual M z w hj hw (point t v) := by
  erw [isolate A C a dual M z w t hj hw hc v,← rise a dual M z w hv]
  erw [← ReachPad_add,ReachPad_comp]

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Defect
section

/-! Uncompute the time bits after a signed digit on the entire occupied-word space. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open PulseCompact (defect)
open Retained (Timed.precision)
open PulseSlot.Signed (duration)

theorem pair_norm {m n : ℕ} (h : m ≤ n) (V U : Circuit n) (x y : Space m)
    (i o : Space n) (hi : run V (ReachPad h x) = i) (ho : run V (ReachPad h y) = o) :
    ‖defect (Interlock.close V U) h x y‖ = ‖run U i - o‖ ∧
    ‖defect (dagger (Interlock.close V U)) h y x‖ = ‖run (dagger U) o - i‖ := by
  have e : run (dagger V) o = ReachPad h y := by
    rw [← ho,run_dagger,LinearIsometryEquiv.symm_apply_apply]
  have g := Interlock.closed V U (ReachPad h x) o
  dsimp only at g
  rw [e,hi] at g
  exact g

theorem row_norm (a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z w : ℕ)
    {t : Clocks A C z} {V : Circuit (Retained.Timed.clock A C (Fan.Request.input z))}
    (hv : run V (ket (zeros _)) = ket t)
    (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (hc : matchesDim z j) (v : SourceSpace z j) (U : Circuit (span A C a dual M z w)) :
    let F := Interlock.close (load A C a dual M z w V) U
    let x := packet hj hw hc v
    let y := packet hj hw hc
      (Restrict.act dual (PulseSlot.Signed.duration (Retained.Timed.precision A C (Fan.Request.input z)) t) v)
    let h := fitBase A C a dual M z w
    let L := ActiveKeys.bundle A C a dual M z w hj hw
    let r := point t v
    let s := evolveAll A C dual z r
    ‖defect F h x y‖ = ‖run U (L r) - L s‖ ∧
    ‖defect (dagger F) h y x‖ = ‖run (dagger U) (L s) - L r‖ := by
  dsimp only
  rw [advances]
  with_reducible exact (pair_norm (fitBase A C a dual M z w)
    (load A C a dual M z w V) U _ _ _ _
    (attach a dual M z w hv hj hw hc v) (attach a dual M z w hv hj hw hc _))

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Generator
section

/-! One binary generator for every retained-time row, including preparation and erasure. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open SmallUniform (indexed uniform_reindex)
open Query.Wire (timeLoad timeWord)
open Retained (weight weight_bound)
open EffectiveLibraryBits EffectiveLibraryTime
variable {W B : ℕ → ℕ}
variable {U : ∀ z, Circuit (span A C a dual M z (W z))}

abbrev precision (A C : ℝ) (z : ℕ) :=
  Retained.Timed.precision A C (Fan.Request.input z)

theorem panel_fast : Fast panel :=
  Masked.total_fast Fan.Request.limit_fast Rack.group_fast Rack.local_fast

theorem span_fast (A C a : ℝ) (dual : Bool) (hm : Fast M) (hw : Fast W) :
    Fast (fun z => span A C a dual M z (W z)) :=
  fadd (ActiveKeys.widthPlus_fast A C a dual hm hw) (ActiveKeys.annotations_fast A C)

def write (A C a : ℝ) (dual : Bool) (M W B : ℕ → ℕ) (z i : ℕ) :=
  load A C a dual M z (W z) (timeLoad (precision A C z) (B z) i)

theorem write_uniform (A C a : ℝ) (dual : Bool) (hm : Fast M) (hw : Fast W) (hb : Fast B) :
    Uniform parameters _ (indexed (write A C a dual M W B)) := by
  have hz := TMPair.unpair.fst
  have hp := (Retained.Timed.precision_fast A C).comp Fan.Request.input_fast
  have hv := Query.Wire.load_uniform (hp.comp hz) (hb.comp hz) TMPair.unpair.snd
  have hs := Vacua.Print.clockSpectator_uniform (A:=A) (C:=C) a dual M hz (hm.comp hz)
    (V:=fun i => timeLoad (precision A C i.unpair.1) (B i.unpair.1) i.unpair.2) hv
  unfold indexed write load
  with_reducible exact (Vacua.fill_uniform (panel_fast.comp hz)
    ((span_fast A C a dual hm hw).comp hz)
    (fun i => fitClock A C a dual M i.unpair.1 (W i.unpair.1)) hs)

def row (A C a : ℝ) (dual : Bool) (M W B : ℕ → ℕ)
    (U : ∀ z, Circuit (span A C a dual M z (W z))) (z i : ℕ) :=
  Interlock.close (write A C a dual M W B z i) (U z)

theorem row_uniform (hm : Fast M) (hw : Fast W) (hb : Fast B) (hu : Uniform parameters _ U) :
    let R := row A C a dual M W B U
    Uniform parameters _ (indexed R) ∧
      Uniform parameters _ (indexed (fun z i => dagger (R z i))) := by
  intro R
  have hv := write_uniform A C a dual hm hw hb
  have hh := TMAdjoint.uniform_append
    (TMAdjoint.uniform_append hv (uniform_reindex hu TMPair.unpair.fst))
    (TMAdjoint.uniform_dagger hv)
  exact ⟨hh,TMAdjoint.uniform_dagger hh⟩

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Transport
section

/-! Relative error on a physical raw word for each binary weight, with the reverse gate list acting on the same evolved state. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open SmallUniform (indexed uniform_reindex)
open Query.Wire (timeLoad timeWord)
open Retained (weight weight_bound)
open EffectiveLibraryBits EffectiveLibraryTime
variable {W B : ℕ → ℕ}
variable {U : ∀ z, Circuit (span A C a dual M z (W z))}

open PulseCompact (defect)

theorem support (t : Clocks A C z) (v : SourceSpace z j)
    (h : |Signed.duration (precision A C z) t| ≤ 1) :
    ∀ y, point (A:=A) (C:=C) (z:=z) t v y ≠ 0 → |Signed.duration (precision A C z) y| ≤ 1 := by
  intro y hy
  by_cases he : y = t
  · exact he.symm ▸ h
  · exact (hy (if_neg he)).elim

theorem translate (hj : j ≤ dimension z) (hw : Fan.Request.dim z ≤ dimension z)
    (hc : matchesDim z j) (hb : B z ≤ precision A C z) (i : Fin (B z+2)) (v : SourceSpace z j)
    (δ : ℝ)
    (hg : ∀ x : Family A C z j,
      (∀ y, x y ≠ 0 → |Signed.duration (precision A C z) y| ≤ 1) →
      let L := ActiveKeys.bundle A C a dual M z (W z) hj hw
      let y := evolveAll A C dual z x
      let ε := Real.sqrt (∑ t, ‖x t‖^2) * δ
      ‖run (U z) (L x) - L y‖ ≤ ε ∧ ‖run (dagger (U z)) (L y) - L x‖ ≤ ε) :
    let F := row A C a dual M W B U z i.val
    let x := packet hj hw hc v
    let y := packet hj hw hc (Restrict.act dual (weight (B z) i) v)
    let h := fitBase A C a dual M z (W z)
    ‖defect F h x y‖ ≤ ‖v‖*δ ∧ ‖defect (dagger F) h y x‖ ≤ ‖v‖*δ := by
  let t : Clocks A C z := Query.Wire.timeWord (precision A C z) (B z) i.val
  have he : Signed.duration (precision A C z) t = weight (B z) i := Query.Wire.duration_weight hb i
  have ht : |Signed.duration (precision A C z) t| ≤ 1 := he.symm ▸ weight_bound (B z) i
  have hh := hg (point t v) (support (A:=A) (C:=C) (z:=z) t v ht)
  dsimp only at hh
  rw [collapse] at hh
  have eq := row_norm (A:=A) (C:=C) a dual M z (W z) (t:=t)
    (V:=timeLoad (precision A C z) (B z) i.val)
    (Query.Wire.load_run (precision A C z) (B z) i.val) hj hw hc v (U z)
  dsimp only at eq ⊢
  unfold precision at he
  rw [he] at eq
  unfold row write
  with_reducible exact (And.intro (eq.1.trans_le hh.1) (eq.2.trans_le hh.2))

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Machine
section

/-! Realize the two polarities on the original compact data wires, including the clean-up of every digit. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open SmallUniform (indexed uniform_reindex)
open Query.Wire (timeLoad timeWord)
open Retained (weight weight_bound)
open EffectiveLibraryBits EffectiveLibraryTime
variable {W B : ℕ → ℕ}
variable {U : ∀ z, Circuit (span A C a dual M z (W z))}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

def physical (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (T : ℕ → ℕ) (Z : ∀ c, Circuit (2*c+T c))
    (Q : Tape.Loader A (precisionFactor a) a dual) (J B : ℕ → ℕ) :=
  row A (precisionFactor a) a dual (memory a) (Vacua.Print.extra A a T) B
    (ActiveKeys.machine A (precisionFactor a) a dual ha₀ T Z Q J)

abbrev fits (A a : ℝ) (dual : Bool) (T : ℕ → ℕ) (z : ℕ) :=
  fitBase A (precisionFactor a) a dual (memory a) z (Vacua.Print.extra A a T z)

theorem legal (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Fan.Request.level z)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hj : j ≤ Fan.Request.dim z) : matchesDim z j :=
  Restrict.fit (K:=Fan.Request.limit z) (L:=Fan.Request.level z)
    (by unfold groupBits localBits Fan.Request.exponent; rfl)
    (by unfold localBits Fan.Request.exponent; rfl) hL ha hd hj

theorem physical_uniform (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader A (precisionFactor a) a dual)
    (ht : Fast T) (hz : Uniform parameters _ Z)
    (hq : Uniform GridPrinter.Request.parameters _ Q) (hj : Fast J) (hb : Fast B) :
    let V := physical A a dual ha₀ T Z Q J B
    Fast (ActiveKeys.machineWidth A (precisionFactor a) a dual T) ∧
      Uniform parameters _ (indexed V) ∧
      Uniform parameters _ (indexed (fun z i => dagger (V z i))) := by
  obtain ⟨hn,hu,_⟩ := ActiveKeys.machine_uniform ha₀ ht hz hq hj
  exact ⟨hn,row_uniform (A:=A) (C:=precisionFactor a) (a:=a) (dual:=dual)
    (Vacua.Print.memory_fast a) (Vacua.Print.extra_fast A a ht) hb hu⟩

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Wire Reframe
section

/-! Transport a concrete budget and defect statement to the exact width of an indexed row. Every change of index is an equality and the underlying list is unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open GridPrinter.Request (key parse_key Input)
open OriginalAlphabet.PulseAddress.Bank
open Hot.Actual (pair_nat)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
variable {u : ℝ} {dual : Bool} {z : ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level Fan.Request.limit

open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate relocate_uniform)
open Restrict (Fits Raw act)
open Retained (weight)
open Rack (groupBits localBits)
attribute [local irreducible] Rack.groupBits Rack.localBits Fan.Request.exponent

theorem reframe {K₀ p₀ w₀ D₀ j₀ b₀ t : ℕ}
    (ek : K₀ = K) (ep : p₀ = p) (ew : w₀ = w) (eD : D₀ = D) (ej : j₀ = j) (eb : b₀ = b)
    (e : dataWidth K p w + t = N)
    (hj : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (h : dataWidth K₀ p₀ w₀ ≤ N)
    (hj₀ : j₀ ≤ 2^p₀*2^w₀) (hw₀ : D₀ ≤ 2^p₀*2^w₀) (hc₀ : Fits p₀ w₀ K₀ j₀ D₀)
    (V : ℕ → Circuit N)
    (hp : ∀ i : Fin (b₀+2), Visit.budget Z d (V i.val) q B)
    (hv : ∀ (i : Fin (b₀+2)) (v : Restrict.Raw p₀ w₀ K₀ j₀ D₀),
      ‖defect (V i.val) h (packet hj₀ hw₀ hc₀ v)
        (packet hj₀ hw₀ hc₀ (act dual (weight b₀ i) v))‖ ≤ ‖v‖*δ) :
    valid (u:=t) (b:=b) Z d q B hj hw hc dual δ (fun i => relocate e.symm (V i.val)) := by
  subst K₀ p₀ w₀ D₀ j₀ b₀ N
  exact fun i => ⟨hp i,hv i⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Machine Params
section

/-! A single level threshold controls both the retained query driver and the embedded signed clock. Geometry is independent of occupied lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open GridPrinter.Request (key parse_key Input)
open OriginalAlphabet.PulseAddress.Bank
open Hot.Actual (pair_nat)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
variable {u : ℝ} {dual : Bool} {z : ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level Fan.Request.limit

open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate relocate_uniform)
open PulseGrid
open OriginalAlphabet.PulseAddress
open Visit.Printer
open WithBank (aim_le)
open HaarFinalParam (power)
variable {R₀ : Polynomial ℕ} {V₀ : ∀ c, Circuit (2*c+T c)}

def fanThreshold (A : ℝ) (r : ℕ) (u : ℝ) :=
  max (allSizes (budget A r) 1) (Vacua.threshold (fanAccuracy A r) u)

theorem fanAccuracy_pos (hA : 0 ≤ A) (r : ℕ) :
    0 < fanAccuracy A r := by
  have h := (request_pos (by linarith : 0 ≤ A+4) r).trans_le
    (aim_le (requested (A+4) r) (growth 1))
  unfold fanAccuracy budget
  exact add_pos (add_pos h (by norm_num)) (by norm_num)

theorem fan_lower (hl : fanThreshold A r u ≤ height z) :
    240 ≤ height z := (interaction_ready (max_le_iff.mp hl).1).1

theorem fan_clock (hl : fanThreshold A r u ≤ height z) :
    fanBits A r u z + 3 ≤ (height z)^2 := by
  have he := (Vacua.ready _ _ _ (max_le_iff.mp hl).2).2.2
  rw [fanBits,fan_input]
  exact Retained.Timed.precision_le (show 1 ≤ (fanInput z).2.2.1 from Nat.succ_pos _) he

theorem fanData_bounds (z : ℕ) :
    (Fan.Request.input (fan z)).1 ≤ Fan.Request.limit (fan z) ∧
    (Fan.Request.input (fan z)).2.1 ≤ Fan.Request.limit (fan z) := by
  rw [fan_input]
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem fan_params (hl : fanThreshold A r u ≤ height z)
    (hd : 1 ≤ ambient z) (hD : (ambient z:ℝ) ≤ Real.exp (u*height z))
    (hk : 2^field z.unpair.1 ≤ sites z) :
    240 ≤ (Fan.Request.input (fan z)).2.2.1 ∧
    Vacua.threshold (fanAccuracy A r) u ≤ Fan.Request.level (fan z) ∧
    (Fan.Request.dim (fan z):ℝ) ≤ Real.exp (u*Fan.Request.level (fan z)) ∧
    1 ≤ Fan.Request.dim (fan z) ∧ 2^Fan.Request.exponent (fan z) ≤ Fan.Request.limit (fan z) ∧
    cutoff z ≤ Fan.Request.dim (fan z) := by
  rw [fan_input,fan_level,fan_dim,fan_exponent,fan_limit]
  exact ⟨fan_lower hl,(max_le_iff.mp hl).2,hD,hd,hk,min_le_left _ _⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Machine
section

/-! Instantiate physical-order generation on exactly the two-polarity driver and any binary request, before the size threshold is checked. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

variable {lib : Library} {l : List ℕ} {ε H₀ : ℝ}
open OriginalAlphabet.Empty (Same)

variable {u : ℝ}
attribute [local irreducible] machineWork dataWidth live Query.spanSize

theorem machine_live (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (z : ℕ) :
    size (precision A r z) (sites z) (Nat.clog 2 (cutoff z)) ≤ machineSize A r u T z :=
  route_le (p:=high z) (w:=low z) (Nat.add_sub_of_le (bits_fit (cutoff_fits z))).symm
    (fits_size (precision A r z) (dataWidth (sites z) (high z) (low z))
      (fun i => machineWork A r u T i z))

def orderedMachine (hA : 0 ≤ A) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (V : machineRows A r u T)
    (z : ℕ) : Circuit (machineSize A r u T z) :=
  nativeOrder (j:=cutoff z) (machine_live A r u T z) (machineCircuit hA r u T V z)

theorem orderedMachine_uniform (hA : 0 ≤ A) {V : machineRows A r u T} (ht : Fast T)
    (hv : ∀ dual, Generation.Uniform parameters _ (SmallUniform.indexed (V dual))) :
    Generation.Uniform parameters (machineSize A r u T) (orderedMachine hA r u T V) ∧
    Generation.Uniform parameters (machineSize A r u T)
      (fun z => dagger (orderedMachine hA r u T V z)) :=
  generated_order (I:=precision A r) (J:=sites) (T:=cutoff) (S:=machineSize A r u T)
    (F:=machineCircuit hA r u T V) (precision_fast A r) (machineSize_fast A r u ht)
    (machine_live A r u T) (machineCircuit_uniform hA (V:=V) ht hv).1

theorem orderedMachine_paid (hA : 0 ≤ A) {V : machineRows A r u T} {z : ℕ}
    (h : arrived (machineCircuit hA r u T V z) (precision A r z) (sites z) (ambient z) (cutoff z) ε)
    (hf : Billed lib (machineCircuit hA r u T V z) g l)
    (hr : Billed lib (dagger (machineCircuit hA r u T V z)) g l) (hc : closesUnderWires lib) :
    let G := orderedMachine hA r u T V z
    G.length = (machineCircuit hA r u T V z).length ∧ Billed lib G g l ∧
      Billed lib (dagger G) g l ∧ nativeWorks G (precision A r z) (sites z) (cutoff z) (ambient z) ε :=
  h.native_paid hf hr hc

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Port Action
section

/-! Both directions of the stored digit act on the same physical packet, uniformly over masks and inactive letters. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open SmallUniform (indexed uniform_reindex)
open Query.Wire (timeLoad timeWord)
open Retained (weight weight_bound)
open EffectiveLibraryBits EffectiveLibraryTime
variable {W B : ℕ → ℕ}
variable {U : ∀ z, Circuit (span A C a dual M z (W z))}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

theorem physical_bound (A a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader A (precisionFactor a) a dual) (J B : ℕ → ℕ) (z : ℕ)
    (hQ : Tape.Runs A (precisionFactor a) a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c)))
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : Vacua.threshold A a ≤ Fan.Request.level z)
    (hd : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hd₁ : 1 ≤ Fan.Request.dim z)
    (hdense : 2^Fan.Request.exponent z ≤ Fan.Request.limit z)
    (hj : J z ≤ Fan.Request.dim z)
    (hb : B z ≤ precision A (precisionFactor a) z)
    (hc : matchesDim z (J z)) (i : Fin (B z+2)) (v : SourceSpace z (J z)) :
    let F := physical A a dual ha₀ T Z Q J B z i.val
    let E := packet (hj.trans (has_room z)) (has_room z) hc
    let y := Restrict.act dual (weight (B z) i) v
    let ε := ‖v‖ * Real.exp (-A*Fan.Request.level z)
    ‖defect F (fits A a dual T z) (E v) (E y)‖ ≤ ε ∧
    ‖defect (dagger F) (fits A a dual T z) (E y) (E v)‖ ≤ ε := by
  dsimp only [physical,fits]
  have h := ActiveKeys.machine_bound A a dual ha₀ Q J z hQ hz hA ha hL hd hd₁ hdense hj
  unfold ActiveKeys.assembly at h
  with_reducible exact (translate (A:=A) (C:=precisionFactor a) (a:=a) (dual:=dual)
    (M:=memory a) (W:=Vacua.Print.extra A a T)
    (U:=ActiveKeys.machine A (precisionFactor a) a dual ha₀ T Z Q J)
    (hj.trans (has_room z)) (has_room z) hc hb i v (Real.exp (-A*Fan.Request.level z)) h)

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Wire Machine Valid
section

/-! Transport at the public fan key. Width annotations stay in the machine workspace. The dimension proof and sector reindexing use only the parameter identities. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open GridPrinter.Request (key parse_key Input)
open OriginalAlphabet.PulseAddress.Bank
open Hot.Actual (pair_nat)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
variable {u : ℝ} {dual : Bool} {z : ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level Fan.Request.limit

open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate relocate_uniform)
open Restrict (Fits Raw act)
open Retained (weight)
open Rack (groupBits localBits)
attribute [local irreducible] Rack.groupBits Rack.localBits Fan.Request.exponent

theorem machineRow_valid (V : machineRows A r u T) (z : ℕ) (dual : Bool)
    (ej : j = cutoff z) (eb : b = supplyBits A r z)
    (hj : j ≤ Fan.Request.dim (fan z))
    (hc₀ : Fits (groupBits (fan z)) (localBits (fan z)) (Fan.Request.limit (fan z)) j
      (Fan.Request.dim (fan z)))
    (hc : Fits (high z) (low z) (sites z) (cutoff z) (ambient z))
    (h : dataWidth (Fan.Request.limit (fan z)) (groupBits (fan z)) (localBits (fan z)) ≤
      machineWidth A r u T dual z)
    (hp : ∀ i : Fin (b+2), Visit.budget Z d (V dual (fan z) i.val) q B)
    (hv : ∀ (i : Fin (b+2)) (v : ActiveKeys.SourceSpace (fan z) j),
      let E := packet (hj.trans (Vacua.has_room _)) (Vacua.has_room _) hc₀
      ‖defect (V dual (fan z) i.val) h (E v) (E (act dual (weight b i) v))‖ ≤ ‖v‖*δ) :
    valid (u:=machineWork A r u T dual z) (b:=supplyBits A r z) Z d q B
      (cutoff_fits z) (ambient_fits z) hc dual δ (fun i => machineRow A r u T V dual z i.val) := by
  unfold machineRow
  delta machineWidth
  have e := machine_split A r u T dual z
  unfold machineWidth at h e
  with_reducible exact (reframe (Z:=Z) (d:=d) (q:=q) (B:=B) (dual:=dual) (δ:=δ)
    (fan_limit z) (fan_group z) (fan_local z) (fan_dim z) ej eb
    e (cutoff_fits z) (ambient_fits z) hc h
    (hj.trans (Vacua.has_room _)) (Vacua.has_room _) hc₀ (V dual (fan z)) hp hv)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Machine Size
section

/-! The complete two-way driver, including both copies of the live payload and both annotation areas, fits a constant multiple of the two underlying allocations. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open GridPrinter.Request (key parse_key Input)
open OriginalAlphabet.PulseAddress.Bank
open Hot.Actual (pair_nat)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
variable {u : ℝ} {dual : Bool} {z : ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level Fan.Request.limit

open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate relocate_uniform)
open PulseGrid
open OriginalAlphabet.PulseAddress
open Visit.Printer
open WithBank (aim_le)
open HaarFinalParam (power)
variable {R₀ : Polynomial ℕ} {V₀ : ∀ c, Circuit (2*c+T c)}

theorem machineSize_eq (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (z : ℕ) :
    machineSize A r u T z =
      1+4*(fanData z+(2*precision A r z+4)) +
        machineWidth A r u T true z + machineWidth A r u T false z := by
  rw [← machine_split,← machine_split]
  unfold machineSize sizeAt Size live spanSize fanData
  ring

theorem annotation_fit (A : ℝ) (r : ℕ) (u : ℝ) (T : ℕ → ℕ) (dual : Bool) (z : ℕ) :
    fanData z + (2*fanBits A r u z+4) ≤ fanWidth A r u T dual z := by
  rw [← fan_annotations]
  exact ActiveKeys.annotations_le _ _ u dual (Vacua.Print.memory u) (fan z)
    (Vacua.Print.extra _ u T (fan z))

theorem machineSize_le (hA : 0 ≤ A) (hu : 0 ≤ u) (r : ℕ) (T : ℕ → ℕ) (z : ℕ) :
    machineSize A r u T z ≤ 7*fanWidth A r u T true z + 2*fanWidth A r u T false z := by
  rw [machineSize_eq]
  have hd := annotation_fit A r u T true z
  have hb := fanBits_strict hA hu r z
  have hp := machineWidth_bound A r u T true z
  have hn := machineWidth_bound A r u T false z
  omega

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrived Dictionary
section

/-! This certificate uses the generated list itself with one mathematical renaming of its external labels. The renaming adds no gates and does not alter their matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

variable {lib : Library} {l : List ℕ} {ε H₀ : ℝ}
open OriginalAlphabet.Empty (Same)

theorem native_width (b K j : ℕ) : nativeWidth b K j = wiresCount b K j :=
  Fin.equiv_iff_eq.mp ⟨dictionary b K j⟩

def reindexLabels (h : nativeWidth b K j ≤ N) : Equiv.Perm (Fin N) :=
  PulseRoutePlace.padWires (dictionary b K j) (N-nativeWidth b K j) (Nat.add_sub_of_le h)
    ((congrArg (· + (N-nativeWidth b K j)) (native_width b K j).symm).trans
      (Nat.add_sub_of_le h))

theorem nativeWorks.pad {F : Circuit N} (h : nativeWorks F b K j D ε) :
    nativeWidth b K j ≤ N := h.choose

theorem nativeWorks.as_logical {F : Circuit N} (h : nativeWorks F b K j D ε) :
    implements (relabel (reindexLabels h.pad) F) b K j D ε := by
  let hm : wiresCount b K j ≤ N := (native_width b K j).symm.trans_le h.pad
  refine ⟨hm,?_⟩
  intro x y hxy
  obtain ⟨x,rfl⟩ := (transport (dictionary b K j)).surjective x
  obtain ⟨y,rfl⟩ := (transport (dictionary b K j)).surjective y
  rw [route_reverse,reindexLabels,PulseRoutePlace.defect_norm _ _ _ _ h.pad,
    PulseRoutePlace.defect_norm _ _ _ _ h.pad,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  exact h.choose_spec x y hxy

theorem nativeWorks.compiles {F : Circuit N} (h : nativeWorks F b K j D ε)
    (hf : Billed lib F g l) (hc : closesUnderWires lib)
    (hw : N-wiresCount b K j ≤ B) (hg : g ≤ B)
    (hq : squares l ≤ B) (hl : ∀ t ∈ l, (t:ℝ) ≤ H₀) (he : ε ≤ δ) :
    Compiles lib (digitalStep b K j D) B H₀ δ :=
  (h.as_logical.weaken he).compiles (relabel_trace hc hf _) hw hg hq hl

theorem arrived.compiles_from_order {F : Circuit N} (h : arrived F b K D j ε)
    (hf : Billed lib F g l) (hr : Billed lib (dagger F) g l) (hc : closesUnderWires lib)
    (hw : N-wiresCount b K j ≤ B) (hg : g ≤ B)
    (hq : squares l ≤ B) (hl : ∀ t ∈ l, (t:ℝ) ≤ H₀) (he : ε ≤ δ) :
    Compiles lib (digitalStep b K j D) B H₀ δ := by
  obtain ⟨_,hf',_,he'⟩ := h.native_paid hf hr hc
  exact he'.compiles hf' hc hw hg hq hl he

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Port Charge
section

/-! Two ordinary preparations per digit. Marked tensor calls are inherited exactly, including for an externally controlled use. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open SmallUniform (indexed uniform_reindex)
open Query.Wire (timeLoad timeWord)
open Retained (weight weight_bound)
open EffectiveLibraryBits EffectiveLibraryTime
variable {W B : ℕ → ℕ}
variable {U : ∀ z, Circuit (span A C a dual M z (W z))}

open DigitalPulse.Edge.Guard (Trace primitive)
open DigitalPulse.Edge.Echo (twin)
open DigitalPulse.Edge.Echo.Local (trigger)

theorem write_cost (A C a : ℝ) (dual : Bool) (M W B : ℕ → ℕ) (z i : ℕ) :
    (write A C a dual M W B z i).length ≤ span A C a dual M z (W z) := by
  erw [write,load_length]
  have ht : 2*precision A C z+4 ≤ annotations A C z := Nat.le_add_left _ _
  exact (Query.Wire.load_length _ _ _).trans (ht.trans (Nat.le_add_left _ _))

theorem closed_trace {m n k : ℕ} {D : Circuit n} {V : Circuit m}
    (h : Trace D V k) (F : Circuit m) : Trace D (Interlock.close F V) k := by
  have e := ((primitive D F).join h).join (primitive D (dagger F))
  rw [Nat.zero_add,Nat.add_zero] at e
  exact e

theorem closed_cost {m n k K L : ℕ} {D : Circuit n} {V : Circuit m}
    (X F : Polynomial ℕ) (hm : m ≤ K*X.eval L)
    (h : V.length ≤ K*F.eval L + k*D.length)
    (R : Circuit m) (hr : R.length ≤ m) :
    (Interlock.close R V).length ≤ K*(X+F+X).eval L + k*D.length := by
  rw [Interlock.close_length _ _ rfl rfl,Polynomial.eval_add,Polynomial.eval_add,
    Nat.mul_add,Nat.mul_add]
  omega

theorem charged {n k K L : ℕ} {D : Circuit n} (X F : Polynomial ℕ)
    (hm : span A C a dual M z (W z) ≤ K*X.eval L)
    (ht : Trace (trigger D) (U z) k)
    (hf : (U z).length ≤ K*F.eval L+k*(trigger D).length) (B : ℕ → ℕ) (i : ℕ) :
    let V := row A C a dual M W B U z i
    let b := K*(X+F+X).eval L
    Visit.budget (trigger D) 0 V k b ∧
    Visit.budget (dagger (trigger D)) 0 (dagger V) k b ∧
    Visit.Paid (twin D) V k b := by
  exact ActiveKeys.trace_charged_le (closed_trace ht _)
    (closed_cost X F hm hf _ (write_cost A C a dual M W B z i))

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Wire Machine Terminal
section

/-! The annotated driver at a binary request. Both branches receive independent device and price data and yield a common reversible error estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open GridPrinter.Request (key parse_key Input)
open OriginalAlphabet.PulseAddress.Bank
open Hot.Actual (pair_nat)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
variable {u : ℝ} {dual : Bool} {z : ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level Fan.Request.limit

open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate relocate_uniform)
open Restrict (Fits Raw act)
open Retained (weight)
open Rack (groupBits localBits)
attribute [local irreducible] Rack.groupBits Rack.localBits Fan.Request.exponent
variable {o dep calls cost cols : Bool → ℕ} {device : ∀ i, Circuit (o i)}
variable {U : Bool → ℕ}

attribute [local irreducible] dataWidth spanSize live Query.combine encoded
attribute [local irreducible] machineWork fanAccuracy height sites high low
theorem machineTerminal (hA : 0 ≤ A)
    {V : machineRows A r u T} (hL : allSizes (budget A r) 1 ≤ height z)
    (hc : Restrict.Fits (high z) (low z) (sites z) (cutoff z) (ambient z))
    (hv : ∀ i, valid (u:=machineWork A r u T i z) (b:=supplyBits A r z)
      (device i) (dep i) (calls i) (cost i) (cutoff_fits z) (ambient_fits z) hc i
      (Real.exp (-(fanAccuracy A r)*height z)) (fun j => machineRow A r u T V i z j.val)) :
    let F := machineCircuit hA r u T V z
    sides device dep (sideCalls (precision A r z) calls)
      (sideFee (precision A r z) (fanData z) cost) F ∧
    arrived F (precision A r z) (sites z) (ambient z) (cutoff z)
      (Real.exp (-(budget A r)*height z)) := by
  dsimp only
  unfold machineCircuit output driver combined sizeAt fanData
  have hp : precision A r z < timePrecision (height z) (budget A r) 1 := precision_lt hA r z
  have he : tol (precision A r z) (Real.exp (-(fanAccuracy A r)*height z)) ≤
      Real.exp (-(budget A r)*height z) := by
    unfold fanAccuracy
    exact tolerated hp hL
  exact split_routed (U:=fun i => machineWork A r u T i z)
    (V:=fun i j => machineRow A r u T V i z j.val)
    (h:=cutoff_fits z) (hw:=ambient_fits z) (hc:=hc)
    (device:=device) (dep:=dep) (calls:=calls) (cost:=cost)
    (precision_lt hA r z).le (sites_pos z) (Real.exp_pos _).le he hv

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Machine Budget
section

/-! The workspace bound only needs a polynomial for the auxiliary one-coordinate widths. The bound is independent of the choice of row gates. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open GridPrinter.Request (key parse_key Input)
open OriginalAlphabet.PulseAddress.Bank
open Hot.Actual (pair_nat)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
variable {u : ℝ} {dual : Bool} {z : ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level Fan.Request.limit

open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate relocate_uniform)
open PulseGrid
open OriginalAlphabet.PulseAddress
open Visit.Printer
open WithBank (aim_le)
open HaarFinalParam (power)
variable {R₀ : Polynomial ℕ} {V₀ : ∀ c, Circuit (2*c+T c)}

open Vacua.Print (topRule volumeRule spaceFee registerRule)
attribute [local irreducible] topRule Vacua.Print.overhead

theorem trimSum {a b c t : ℕ} (h : a+b+c ≤ t) : a ≤ t := by omega

theorem fanWidth_le (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ u)
    (hl : fanThreshold A r u ≤ height z)
    (hd : 1 ≤ ambient z) (hD : (ambient z:ℝ) ≤ Real.exp (u * height z))
    (hK : (sites z:ℝ) ≤ Real.exp (u * height z))
    (hb : ∀ c, 2 ≤ c → T c ≤ R₀.eval c) (dual : Bool) :
    fanWidth A r u T dual z ≤ sites z * ((topRule (fanAccuracy A r) (Vacua.precisionFactor u) u dual +
      volumeRule * spaceFee (registerRule (fanAccuracy A r) u) +
      Vacua.Print.overhead (fanAccuracy A r) u R₀)).eval (height z) := by
  have hu : 0 ≤ u := le_trans (Nat.cast_nonneg _) ha
  have he := Vacua.stack (fanAccuracy A r) (Vacua.precisionFactor u) u dual hu
    (P:=R₀) (T:=T) (Z:=fun _ => []) (fanAccuracy_pos hA r) ha (fan z)
    (fanData_bounds z).1 (fanData_bounds z).2
    (by rw [fan_level]; exact fan_lower hl) (by rw [fan_dim]; exact hd)
    (by rw [fan_dim,fan_level]; exact hD) (by rw [fan_limit,fan_level]; exact hK)
    (fun c hc => hb c hc)
  rw [fan_limit,fan_level] at he
  dsimp only at he
  rw [fanWidth]
  exact trimSum he

theorem stackJoin {a b c : ℕ} {U V : Polynomial ℕ}
    (h : c ≤ 7*a+2*b) (hp : a ≤ K * U.eval L) (hn : b ≤ K * V.eval L) :
    c ≤ K * (7*U+2*V).eval L := by
  refine h.trans ((Nat.add_le_add
    (Nat.mul_le_mul_left 7 hp) (Nat.mul_le_mul_left 2 hn)).trans_eq ?_)
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat]
  ring

theorem machineSize_bound (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ u)
    (hl : fanThreshold A r u ≤ height z)
    (hd : 1 ≤ ambient z) (hD : (ambient z:ℝ) ≤ Real.exp (u * height z))
    (hK : (sites z:ℝ) ≤ Real.exp (u * height z))
    (hb : ∀ c, 2 ≤ c → T c ≤ R₀.eval c) :
    machineSize A r u T z ≤ sites z * (7*(topRule (fanAccuracy A r) (Vacua.precisionFactor u) u true +
      volumeRule * spaceFee (registerRule (fanAccuracy A r) u) +
      Vacua.Print.overhead (fanAccuracy A r) u R₀) + 2*(topRule (fanAccuracy A r) (Vacua.precisionFactor u) u false +
      volumeRule * spaceFee (registerRule (fanAccuracy A r) u) +
      Vacua.Print.overhead (fanAccuracy A r) u R₀)).eval (height z) := by
  have hu : 0 ≤ u := le_trans (Nat.cast_nonneg _) ha
  have h := fanWidth_le hA ha hl hd hD hK hb
  exact stackJoin (U:=(topRule (fanAccuracy A r) (Vacua.precisionFactor u) u true +
      volumeRule * spaceFee (registerRule (fanAccuracy A r) u) +
      Vacua.Print.overhead (fanAccuracy A r) u R₀)) (V:=(topRule (fanAccuracy A r) (Vacua.precisionFactor u) u false +
      volumeRule * spaceFee (registerRule (fanAccuracy A r) u) +
      Vacua.Print.overhead (fanAccuracy A r) u R₀))
    (L:=height z) (K:=sites z) (machineSize_le hA hu r T z) (h true) (h false)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Port Rates
section

/-! Explicit ordinary-gate polynomial and width for a fully packed digit. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open DigitalPulse.Edge.Guard (Trace)
open DigitalPulse.Edge.Echo (twin)
open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations machine machineWidth)
open Vacua.Print (volumeRule gateFee registerRule)
open ClockLift.Device (gates)
variable {P : Polynomial ℕ}

theorem payment (A C a : ℝ) (dual : Bool) (ha₀ : 0 ≤ a)
    (Q : Tape.Loader A C a dual) (J B : ℕ → ℕ) (z : ℕ)
    (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z)
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hK : (Fan.Request.limit z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hk : (Fan.Request.input z).1 ≤ Fan.Request.limit z)
    (hl : (Fan.Request.input z).2.1 ≤ Fan.Request.limit z)
    (hR : RationalPair.library.constant ≤ Fan.Request.level z)
    (ht : 80*(a+1)+1 ≤ Fan.Request.level z)
    (hq : Tape.Runs A C a dual (Fan.Request.input z) (Q (Fan.Request.input z)))
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    let K := Fan.Request.limit z
    let L := Fan.Request.level z
    let n := invocations A C a dual z
    let D := ClockLift.Device.gates A a z
    let Y := Vacua.Print.topRule A C a dual + volumeRule * Vacua.Print.spaceFee (registerRule A a) +
        Vacua.Print.overhead A a P
    let F := 12*Y + Series.tariff A C a dual*(2*ActiveKeys.parityRule + Y +
        (2:Polynomial ℕ)*Commands.polynomial A C a dual + volumeRule * gateFee (registerRule A a))
    let b := K * (2*Y+F+2*Y).eval L
    let V := row A C a dual (memory a) (Vacua.Print.extra A a T) B (machine A C a dual ha₀ T Z Q J) z
    machineWidth A C a dual T z ≤ K*((2:Polynomial ℕ)*Y).eval L ∧
      ∀ i, Visit.budget (trigger D) 0 (V i) n b ∧
        Visit.budget (dagger (trigger D)) 0 (dagger (V i)) n b ∧
        Visit.Paid (twin D) (V i) n b := by
  obtain ⟨hW,_,v,hv,hv₀,_⟩ := ActiveKeys.machine_fee A C a dual ha₀ Q J z hA ha hL hd hD hK
    hk hl hR ht hq hb
  have he := hv₀.trans_le (Nat.add_le_add_right hv _)
  dsimp only
  with_reducible refine ⟨hW,fun i => ?_⟩
  with_reducible exact (charged (z:=z) (D:=ClockLift.Device.gates A a z) (K:=Fan.Request.limit z)
    (L:=Fan.Request.level z) (k:=invocations A C a dual z) (A:=A) (C:=C) (a:=a) (dual:=dual) (M:=memory a)
    (W:=Vacua.Print.extra A a T) (U:=machine A C a dual ha₀ T Z Q J)
    _ _ hW
    (ActiveKeys.machine_trace A C a dual ha₀ T Z Q J z).1 he B i)

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Wire Machine Receipt
section

/-! Ordinary lengths, squared block charges and exact gate transcripts for the generated driver. If both signs share a device, both lists use its original library. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

variable {o dep calls cost cols : Bool → ℕ} {device : ∀ i, Circuit (o i)}
variable {U : Bool → ℕ}

theorem same_sides {F : Circuit N}
    (h : sides (o:=fun _ => s) (fun _ => Z) (fun _ => d) calls cost F) :
    Visit.budget Z d F (calls true+calls false) (cost true+cost false) := by
  obtain ⟨parts,rfl,hp⟩ := h
  exact (hp true).join (hp false)

theorem same_bill {F : Circuit N}
    (h : sides (o:=fun _ => s) (fun _ => Z) (fun _ => d)
      (sideCalls b calls) (sideFee b n cost) F) (a : ℕ) :
    ∃ g ≤ sideFee b n cost true + sideFee b n cost false,
      Billed (Visit.parts Z a d) F g (List.replicate (encounters b calls) a) ∧
      Billed (Visit.parts Z a d) (dagger F) g (List.replicate (encounters b calls) a) := by
  obtain ⟨g,hg,hp⟩ := same_sides h
  exact ⟨g,hg,Visit.both_paid a hp⟩

theorem sides_length {F : Circuit N}
    (h : sides device dep calls cost F)
    (hp : ∀ i, 22^(dep i)*(device i).length ≤ (cols i)^2*R) :
    F.length ≤ cost true+cost false+(calls true*(cols true)^2+calls false*(cols false)^2)*R := by
  obtain ⟨g,hg,hf,_⟩ := sides_bill h cols
  have he := QueryPhysical.priced (installedParts_priced hp) hf
  rw [transcript_weight] at he
  exact he.trans (Nat.add_le_add_right hg _)

theorem fee_sum (b n : ℕ) (cost : Bool → ℕ) :
    sideFee b n cost true + sideFee b n cost false =
      2*(14*live b n+1)+(b+3)*(28*n+cost true+cost false) := by
  unfold sideFee
  ring

theorem square_sum (b : ℕ) (calls cols : Bool → ℕ) :
    squares (transcript (sideCalls b calls) cols) =
      (b+3)*(calls true*(cols true)^2+calls false*(cols false)^2) := by
  rw [transcript_weight]
  unfold sideCalls
  ring

theorem sides_rate {F : Circuit N}
    (h : sides device dep (sideCalls b calls) (sideFee b n cost) F)
    (hp : ∀ i, 22^(dep i)*(device i).length ≤ (cols i)^2*R) :
    F.length ≤ 2*(14*live b n+1)+(b+3)*(28*n+cost true+cost false)+
      (b+3)*(calls true*(cols true)^2+calls false*(cols false)^2)*R := by
  have he := sides_length h hp
  rw [fee_sum,← transcript_weight,square_sum] at he
  exact he

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Port Fan
section

/-! Generate both signs of the full retained-time request by recovering the alphabet and precision from the binary input. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

abbrev Loaders (A : ℝ) (r : ℕ) (a : ℝ) :=
  ∀ dual, Tape.Loader (fanAccuracy A r) (precisionFactor a) a dual

def alphabet (z : ℕ) := (Fan.Request.input z).2.2.2.2
def fraction (A : ℝ) (r z : ℕ) :=
  timePrecision (Fan.Request.level z) (Query.Wire.budget A r) 1

theorem alphabet_fast : Fast alphabet := Fan.Request.input_fast.snd.snd.snd.snd
theorem fraction_fast (A : ℝ) (r : ℕ) : Fast (fraction A r) := by
  unfold fraction timePrecision QueryPrecision.bits
  exact fmul (fast_const _) Fan.Request.level_fast

theorem fan_fraction (A : ℝ) (r z : ℕ) : fraction A r (fan z) = supplyBits A r z := by
  rw [fraction,Query.Wire.fan_level]
  rfl

theorem fraction_room (ha : 0 ≤ a) (A : ℝ) (r z : ℕ) :
    fraction A r (fan z) ≤ precision (fanAccuracy A r) (precisionFactor a) (fan z) :=
  (fan_fraction A r z).trans_le (Query.Wire.fanBits_room ha A r z)

def devices (A : ℝ) (r : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (T : ℕ → ℕ) (Z : ∀ c, Circuit (2*c+T c)) (Q : Loaders A r a) : machineRows A r a T :=
  fun dual => physical (fanAccuracy A r) a dual ha T Z (Q dual) alphabet (fraction A r)

theorem devices_uniform (A : ℝ) (r : ℕ) (a : ℝ) (ha : 0 ≤ a)
    {Q : Loaders A r a} (ht : Fast T) (hz : Uniform parameters _ Z)
    (hq : ∀ d, Uniform GridPrinter.Request.parameters _ (Q d)) (d : Bool) :
    Uniform parameters _ (indexed (devices A r a ha T Z Q d)) :=
  (physical_uniform (fanAccuracy A r) a d ha (Q d) ht hz (hq d) alphabet_fast
    (fraction_fast A r)).2.1

theorem printed (hA : 0 ≤ A) (ha : 0 ≤ a)
    {Q : Loaders A r a} (ht : Fast T) (hz : Uniform parameters _ Z)
    (hq : ∀ d, Uniform GridPrinter.Request.parameters _ (Q d)) :
    let V := machineCircuit hA r a T (devices A r a ha T Z Q)
    Fast (machineSize A r a T) ∧ Uniform parameters _ V ∧
    Uniform parameters _ (fun z => dagger (V z)) :=
  ⟨Query.Wire.machineSize_fast A r a ht,Query.Wire.machineCircuit_uniform
    (V:=devices A r a ha T Z Q) hA ht (devices_uniform A r a ha ht hz hq)⟩

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Wire Machine Fee
section

/-! Polynomial gate fees for loading both polarities. The word and clock bounds are stated separately so the two sides may have different prices. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open GridPrinter.Request (key parse_key Input)
open OriginalAlphabet.PulseAddress.Bank
open Hot.Actual (pair_nat)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
variable {u : ℝ} {dual : Bool} {z : ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level Fan.Request.limit

open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate relocate_uniform)
open PulseGrid
open OriginalAlphabet.PulseAddress
open Visit.Printer
open WithBank (aim_le)
open HaarFinalParam (power)
variable {R₀ : Polynomial ℕ} {V₀ : ∀ c, Circuit (2*c+T c)}
variable {o dep calls cost cols : Bool → ℕ} {device : ∀ i, Circuit (o i)}
variable {U : Bool → ℕ}

open Polynomial (X eval_X eval_add eval_mul eval_pow eval_ofNat eval_one)
variable {P₀ P₁ : Bool → Polynomial ℕ}

def tableRule : Polynomial ℕ := 2*X^2
def payloadRule : Polynomial ℕ := 2*(X^2+2)
def halfRule (P₀ : Polynomial ℕ) : Polynomial ℕ :=
  14*(tableRule+payloadRule)+tableRule*(14*payloadRule+P₀)+1

theorem sideFee_limit (hk : 0 < K) (hb : 2*b+4 ≤ tableRule.eval L)
    (hn : n ≤ K*payloadRule.eval L) (P₀ : Bool → Polynomial ℕ) (i : Bool) :
    sideFee b n (fun i => K*(P₀ i).eval L) i ≤ K*(halfRule (P₀ i)).eval L := by
  have hx : live b n ≤ K*(tableRule.eval L + payloadRule.eval L) := by
    rw [live,Nat.mul_add]
    exact Nat.add_le_add (hb.trans (Nat.le_mul_of_pos_left _ hk)) hn
  have hp : 14*n+K*(P₀ i).eval L ≤ K*(14*payloadRule.eval L+(P₀ i).eval L) := by
    rw [Nat.mul_add,Nat.mul_left_comm K 14]
    exact Nat.add_le_add (Nat.mul_le_mul_left 14 hn) le_rfl
  have hc := Nat.mul_le_mul (show b+3 ≤ tableRule.eval L by omega) hp
  unfold sideFee
  refine (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 hx) hc)
    (show 1 ≤ K from hk)).trans_eq ?_
  simp only [halfRule,eval_add,eval_mul,eval_ofNat,eval_one]
  ring

theorem bothFees (hk : 0 < K) (hb : 2*b+4 ≤ tableRule.eval L)
    (hn : n ≤ K*payloadRule.eval L) (P₀ : Bool → Polynomial ℕ) :
    let cost := fun i => K*(P₀ i).eval L
    sideFee b n cost true + sideFee b n cost false ≤
      K*(halfRule (P₀ true) + halfRule (P₀ false)).eval L := by
  intro cost
  rw [eval_add,Nat.mul_add]
  exact Nat.add_le_add (sideFee_limit hk hb hn P₀ true) (sideFee_limit hk hb hn P₀ false)

theorem encounter_bound (hb : 2*b+4 ≤ tableRule.eval L)
    (hc : ∀ i, calls i * t^2 ≤ K*(P₁ i).eval L) :
    encounters b calls * t^2 ≤ K*(tableRule*(P₁ true+P₁ false)).eval L := by
  have h := Nat.mul_le_mul (show b+3 ≤ tableRule.eval L by omega)
    (Nat.add_le_add (hc true) (hc false))
  rw [encounters,← Nat.mul_add,Nat.mul_assoc,Nat.add_mul (calls true),eval_mul,eval_add,Nat.mul_left_comm K,
    Nat.mul_add K]
  exact h

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Port Threshold
section

/-! One pair of clock loaders valid at every large enough request. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

def floorLevel (A : ℝ) (r : ℕ) (a : ℝ) :=
  max (Query.Wire.fanThreshold A r a) (machineThreshold (fanAccuracy A r) a)

theorem threshold_fan (hl : floorLevel A r a ≤ height z) :
    machineThreshold (fanAccuracy A r) a ≤ Fan.Request.level (fan z) := by
  rw [fan_level]
  exact (max_le_iff.mp hl).2

theorem loaders (A : ℝ) (r : ℕ) (a : ℝ) :
    ∃ Q : Loaders A r a, (∀ d, Uniform GridPrinter.Request.parameters _ (Q d)) ∧
      ∀ z, floorLevel A r a ≤ height z → 1 ≤ ambient z → ∀ d,
      Tape.Runs (fanAccuracy A r) (precisionFactor a) a d (Fan.Request.input (fan z))
        (Q d (Fan.Request.input (fan z))) := by
  choose Q hq h using fun d => ActiveKeys.machine_supplier (fanAccuracy A r) (precisionFactor a) a d
  refine ⟨Q,hq,fun z hl hd d => h d (fan z) (threshold_fan hl) ?_⟩
  rw [fan_dim]
  exact hd

theorem alphabet_le (z : ℕ) : alphabet (fan z) ≤ Fan.Request.dim (fan z) := by
  rw [alphabet,fan_cutoff,fan_dim]
  exact min_le_left _ _

theorem source_fits (ha : (power countPower:ℝ) ≤ a) (hl : floorLevel A r a ≤ height z)
    (hd : (ambient z:ℝ) ≤ Real.exp (a*height z)) :
    matchesDim (fan z) (alphabet (fan z)) := by
  refine legal ha (machine_ready (threshold_fan hl)).2.1 ?_ (alphabet_le z)
  rw [fan_dim,fan_level]
  exact hd

theorem actual_fits (ha : (power countPower:ℝ) ≤ a) (hl : floorLevel A r a ≤ height z)
    (hd : (ambient z:ℝ) ≤ Real.exp (a*height z)) :
    Restrict.Fits (Query.Wire.high z) (Query.Wire.low z) (sites z) (cutoff z) (ambient z) := by
  have h := source_fits ha hl hd
  rw [matchesDim,alphabet,fan_cutoff,fan_dim,fan_limit,fan_group,fan_local] at h
  exact h

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Wire Machine Cells
section

/-! Actual tensor invocations on the public input. The square charge uses the local group size and the signed-time repetition count. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open GridPrinter.Request (key parse_key Input)
open OriginalAlphabet.PulseAddress.Bank
open Hot.Actual (pair_nat)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
variable {u : ℝ} {dual : Bool} {z : ℕ}
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.dim Fan.Request.level Fan.Request.limit

open SmallUniform (indexed uniform_reindex)
open ActiveKeys (relocate relocate_uniform)
open PulseGrid
open OriginalAlphabet.PulseAddress
open Visit.Printer
open WithBank (aim_le)
open HaarFinalParam (power)
variable {R₀ : Polynomial ℕ} {V₀ : ∀ c, Circuit (2*c+T c)}
variable {o dep calls cost cols : Bool → ℕ} {device : ∀ i, Circuit (o i)}
variable {U : Bool → ℕ}

open Polynomial (X eval_X eval_add eval_mul eval_pow eval_ofNat eval_one)
variable {P₀ P₁ : Bool → Polynomial ℕ}

theorem clock_limit (hA : 0 ≤ A) (hl : fanThreshold A r u ≤ height z) :
    2*precision A r z+4 ≤ tableRule.eval (height z) := by
  rw [tableRule,eval_mul,eval_ofNat,eval_pow,eval_X]
  exact clock_size (max_le_iff.mp hl).1 (precision_lt hA r z)

theorem payload_limit (ha : (power countPower:ℝ) ≤ u)
    (hl : 240 ≤ height z) (ht : 80*(u+1)+1 ≤ height z)
    (hD : (ambient z:ℝ) ≤ Real.exp (u * height z)) :
    fanData z ≤ sites z * payloadRule.eval (height z) := by
  have he : field z.unpair.1 ≤ (height z)^2 :=
    bits_upper (d:=ambient z) hl ha ht hD
  have hp : high z + low z = field z.unpair.1 := Nat.sub_add_cancel (min_le_left _ _)
  change (sites z+sites z)*(high z+low z+1+1) ≤ _
  rw [payloadRule,eval_mul,eval_ofNat,eval_add,eval_pow,eval_X,eval_ofNat,hp,
    ← two_mul,Nat.mul_left_comm (sites z) 2,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

def atFan (A : ℝ) (r : ℕ) (u : ℝ) (z : ℕ) (i : Bool) :=
  ActiveKeys.invocations (fanAccuracy A r) (Vacua.precisionFactor u) u i (fan z)

theorem fan_tensors (A : ℝ) (r : ℕ) (u : ℝ) (z : ℕ)
    (hl : 240 ≤ height z) (hd : 1 ≤ ambient z) (i : Bool) :
    atFan A r u z i * (2^low z)^2 ≤ sites z *
      (Series.totalPoly (fanAccuracy A r) (Vacua.precisionFactor u) u i).eval (height z) := by
  have he := ActiveKeys.tensors (fanAccuracy A r) (Vacua.precisionFactor u) u i (fan z)
    (by rw [fan_level]; exact hl) (by rw [fan_dim]; exact hd)
  rw [fan_local,fan_limit,fan_level] at he
  exact he

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Port Marked
section

/-! The number of calls and the cost outside those calls are independent of the time digit. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}

def calls (A : ℝ) (r : ℕ) (a : ℝ) (z : ℕ) (d : Bool) :=
  invocations (fanAccuracy A r) (precisionFactor a) a d (fan z)
def target (A : ℝ) (r : ℕ) (a : ℝ) (z : ℕ) :=
  trigger (ClockLift.Device.gates (fanAccuracy A r) a (fan z))

open Vacua.Print (volumeRule gateFee registerRule)
theorem marked (A : ℝ) (r : ℕ) (a : ℝ) (ha₀ : 0 ≤ a) (hA : 0 ≤ A)
    (ha : (power countPower:ℝ) ≤ a) (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    ∃ R : Bool → Polynomial ℕ, ∀ {Q : Loaders A r a} (z : ℕ),
    floorLevel A r a ≤ height z → 1 ≤ ambient z →
    (ambient z:ℝ) ≤ Real.exp (a*height z) → (sites z:ℝ) ≤ Real.exp (a*height z) →
    ∀ d, Tape.Runs (fanAccuracy A r) (precisionFactor a) a d (Fan.Request.input (fan z))
      (Q d (Fan.Request.input (fan z))) → ∀ i,
    Visit.budget (target A r a z) 0 (devices A r a ha₀ T Z Q d (fan z) i)
      (calls A r a z d) (sites z * (R d).eval (height z)) := by
  let R (dual : Bool) : Polynomial ℕ :=
    let A := fanAccuracy A r
    let C := precisionFactor a
    let Y := Vacua.Print.topRule A C a dual + volumeRule * Vacua.Print.spaceFee (registerRule A a) +
        Vacua.Print.overhead A a P
    let F := 12*Y + Series.tariff A C a dual*(2*ActiveKeys.parityRule + Y +
        (2:Polynomial ℕ)*Commands.polynomial A C a dual + volumeRule * gateFee (registerRule A a))
    2*Y+F+2*Y
  refine ⟨R,?_⟩
  intro Q z hl hd hD hK d hq i
  obtain ⟨_,hL,hR,ht⟩ := machine_ready (threshold_fan hl)
  obtain ⟨hk,hj⟩ := Query.Wire.fanData_bounds z
  have hp := payment (fanAccuracy A r) (precisionFactor a) a d ha₀ (Q d) alphabet
    (fraction A r) (fan z) (Query.Wire.fanAccuracy_pos hA r) ha hL
    (by rw [fan_dim]; exact hd) (by rw [fan_dim,fan_level]; exact hD)
    (by rw [fan_limit,fan_level]; exact hK) hk hj hR ht hq hb
  rw [← fan_limit,← fan_level]
  unfold calls target devices physical
  with_reducible exact (hp.2 i).1

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Valid
section

/-! Specialize to the requested register permutation and the digit family used by the Hecke driver. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}

theorem physical_valid (hA : 0 ≤ A) (ha₀ : 0 ≤ a) (ha : (power countPower:ℝ) ≤ a)
    (hl : floorLevel A r a ≤ height z) (hd : 1 ≤ ambient z)
    (hD : (ambient z:ℝ) ≤ Real.exp (a*height z))
    (hk : 2^Physical.field z.unpair.1 ≤ sites z) (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c)))
    (d : Bool) (hq : Tape.Runs (fanAccuracy A r) (precisionFactor a) a d (Fan.Request.input (fan z))
      (Q d (Fan.Request.input (fan z))))
    {b : ℕ} (hp : ∀ i, Visit.budget (target A r a z) 0 (devices A r a ha₀ T Z Q d (fan z) i)
      (calls A r a z d) b) :
    valid (u:=machineWork A r a T d z) (b:=supplyBits A r z)
      (target A r a z) 0 (calls A r a z d) b
      (Query.Wire.cutoff_fits z) (Query.Wire.ambient_fits z) (actual_fits ha hl hD) d
      (Real.exp (-(fanAccuracy A r)*height z))
      (fun i => machineRow A r a T (devices A r a ha₀ T Z Q) d z i.val) := by
  have hh : base (fan z) ≤ Query.Wire.machineWidth A r a T d z :=
    fits (fanAccuracy A r) a d T (fan z)
  refine Query.Wire.machineRow_valid (Z:=target A r a z) (d:=0) (q:=calls A r a z d) (B:=b)
    (devices A r a ha₀ T Z Q) z d (show alphabet (fan z) = cutoff z from fan_cutoff z)
    (fan_fraction A r z) (alphabet_le z) (source_fits ha hl hD) (actual_fits ha hl hD)
    hh (fun i => hp i.val) ?_
  intro i v
  have e := physical_bound (fanAccuracy A r) a d ha₀ (Q d) alphabet (fraction A r) (fan z)
    hq hz (Query.Wire.fanAccuracy_pos hA r) ha (machine_ready (threshold_fan hl)).1
    (by rw [fan_dim,fan_level]; exact hD) (by rw [fan_dim]; exact hd)
    (by rw [fan_limit,fan_exponent]; exact hk)
    (alphabet_le z) (fraction_room ha₀ A r z) (source_fits ha hl hD) i v
  dsimp only
  rw [← fan_level]
  unfold devices
  with_reducible exact e.1

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Combined
section

/-! Retained signed time and both mask polarities use the same physical device parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

def inUse (A : ℝ) (r : ℕ) (a : ℝ) (z : ℕ) :=
  sideCalls (Query.Wire.precision A r z) (calls A r a z)
def spent (A : ℝ) (r : ℕ) (z : ℕ) (R : Bool → Polynomial ℕ) :=
  sideFee (Query.Wire.precision A r z) (fanData z) (fun d => sites z*(R d).eval (height z))

theorem combined (hA : 0 ≤ A) (ha₀ : 0 ≤ a) (ha : (power countPower:ℝ) ≤ a)
    (hl : floorLevel A r a ≤ height z) (hd : 1 ≤ ambient z)
    (hD : (ambient z:ℝ) ≤ Real.exp (a*height z))
    (hk : 2^Physical.field z.unpair.1 ≤ sites z)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c)))
    (hq : ∀ d, Tape.Runs (fanAccuracy A r) (precisionFactor a) a d (Fan.Request.input (fan z))
      (Q d (Fan.Request.input (fan z))))
    {R : Bool → Polynomial ℕ}
    (hp : ∀ d i, Visit.budget (target A r a z) 0 (devices A r a ha₀ T Z Q d (fan z) i)
      (calls A r a z d) (sites z * (R d).eval (height z))) :
    let F := machineCircuit hA r a T (devices A r a ha₀ T Z Q) z
    Query.Wire.sides (fun _ => target A r a z) (fun _ => 0)
      (inUse A r a z) (spent A r z R) F ∧
    arrived F (Query.Wire.precision A r z) (sites z) (ambient z) (cutoff z)
      (Real.exp (-(Query.Wire.budget A r)*height z)) := by
  have hL : allSizes (Query.Wire.budget A r) 1 ≤ height z :=
    (max_le_iff.mp (max_le_iff.mp hl).1).1
  unfold inUse spent
  with_reducible exact (Query.Wire.machineTerminal
    (V:=devices A r a ha₀ T Z Q) (device:=fun _ => target A r a z) (dep:=fun _ => 0)
    (calls:=calls A r a z) (cost:=fun d => sites z*(R d).eval (height z))
    hA hL (actual_fits ha hl hD)
    (fun d => physical_valid hA ha₀ ha hl hd hD hk hz d (hq d) (hp d)))

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Square
section

/-! Price every call at its full device dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

def sizeCall (z : ℕ) := ClockLift.Request.capacity (fan z)
def uses (A : ℝ) (r : ℕ) (a : ℝ) (z : ℕ) :=
  Query.encounters (Query.Wire.precision A r z) (calls A r a z)
theorem singles (hl : floorLevel A r a ≤ height z) (hd : 1 ≤ ambient z) (d : Bool) :
    calls A r a z d * (sizeCall z)^2 ≤ sites z * (Series.totalPoly (fanAccuracy A r) (precisionFactor a) a d * ActiveKeys.countRule countPower).eval (height z) := by
  have h := ActiveKeys.machine_weight (fanAccuracy A r) (precisionFactor a) a d (fan z)
    (machine_ready (threshold_fan hl)).2.1 (by rw [fan_dim]; exact hd)
  rw [fan_limit,fan_level] at h
  exact h

theorem all_calls (hA : 0 ≤ A) (r : ℕ) (a : ℝ) :
    ∃ S : Polynomial ℕ, ∀ z, floorLevel A r a ≤ height z → 1 ≤ ambient z →
      uses A r a z * (sizeCall z)^2 ≤ sites z * S.eval (height z) := by
  let R : Bool → Polynomial ℕ := fun i => Series.totalPoly (fanAccuracy A r) (precisionFactor a) a i * ActiveKeys.countRule countPower
  refine ⟨Query.Wire.tableRule * (R true + R false),?_⟩
  intro z hl hd
  unfold uses
  with_reducible exact (Query.Wire.encounter_bound (calls:=calls A r a z) (t:=sizeCall z)
    (P₁:=R) (K:=sites z)
    (Query.Wire.clock_limit hA (max_le_iff.mp hl).1) (singles hl hd))

theorem max_call (hk : 2^Physical.field z.unpair.1 ≤ sites z) :
    ambient z * sizeCall z ≤ sites z * (ActiveKeys.radiusRule countPower).eval (height z) := by
  have h := (ActiveKeys.device_dense (fan z) (by rw [fan_limit,fan_exponent]; exact hk)).2
  rw [fan_dim,fan_limit,fan_level] at h
  exact h

theorem both_fees (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hl : floorLevel A r a ≤ height z)
    (hD : (ambient z:ℝ) ≤ Real.exp (a*height z)) (R : Bool → Polynomial ℕ) :
    spent A r z R true + spent A r z R false ≤
      sites z * (Query.Wire.halfRule (R true) + Query.Wire.halfRule (R false)).eval (height z) := by
  have h := machine_ready (threshold_fan hl)
  rw [fan_level] at h
  exact Query.Wire.bothFees (Query.Wire.sites_pos z)
    (Query.Wire.clock_limit hA (max_le_iff.mp hl).1)
    (Query.Wire.payload_limit ha h.2.1 h.2.2.2 hD) R

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Layout
section

/-! A single polynomial for all physical registers, including the retained clock, both polarities and the coherent mask labels. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (topRule spaceFee volumeRule registerRule)

theorem width (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c) :
    ∃ X : Polynomial ℕ, ∀ z, floorLevel A r a ≤ height z → 1 ≤ ambient z →
      (ambient z:ℝ) ≤ Real.exp (a*height z) → (sites z:ℝ) ≤ Real.exp (a*height z) →
      machineSize A r a T z ≤ sites z * X.eval (height z) := by
  refine ⟨7*(topRule (fanAccuracy A r) (precisionFactor a) a true +
    volumeRule * spaceFee (registerRule (fanAccuracy A r) a) +
    Vacua.Print.overhead (fanAccuracy A r) a P) + 2*(topRule (fanAccuracy A r) (precisionFactor a) a false +
    volumeRule * spaceFee (registerRule (fanAccuracy A r) a) +
    Vacua.Print.overhead (fanAccuracy A r) a P),?_⟩
  intro z hl hd hD hK
  have ht (c : ℕ) (hc : 2 ≤ c) : T c ≤ P.eval c :=
    (Nat.le_add_right _ _).trans (hb c hc)
  with_reducible exact (Query.Wire.machineSize_bound hA ha (max_le_iff.mp hl).1 hd hD hK ht)

theorem billed (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hl : floorLevel A r a ≤ height z)
    (hD : (ambient z:ℝ) ≤ Real.exp (a*height z))
    (R : Bool → Polynomial ℕ) {n : ℕ} {F : Circuit n}
    (hs : Query.Wire.sides (fun _ => target A r a z) (fun _ => 0)
      (inUse A r a z) (spent A r z R) F) :
    let l := List.replicate (uses A r a z) (sizeCall z)
    let lib := Visit.parts (target A r a z) (sizeCall z) 0
    ∃ g ≤ sites z * (Query.Wire.halfRule (R true)+Query.Wire.halfRule (R false)).eval (height z),
      QueryPhysical.Billed lib F g l ∧ QueryPhysical.Billed lib (dagger F) g l := by
  unfold inUse spent at hs
  obtain ⟨g,hg,hf,hr⟩ := Query.Wire.same_bill hs (sizeCall z)
  exact ⟨g,hg.trans (both_fees hA ha hl hD R),hf,hr⟩

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Dense
section

/-! Uniform signed collective requests with physical binary input, complete uncomputation and call transcript in the dense regime. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

theorem dense (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (ht : Fast T) (hu : Uniform parameters _ Z)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ∃ V : ∀ z, Circuit (machineSize A r a T z), ∃ X F S : Polynomial ℕ,
      Fast (machineSize A r a T) ∧ Uniform parameters _ V ∧
      Uniform parameters _ (fun z => dagger (V z)) ∧
      ∀ z, floorLevel A r a ≤ height z → 1 ≤ ambient z →
        (ambient z:ℝ) ≤ Real.exp (a*height z) → (sites z:ℝ) ≤ Real.exp (a*height z) →
        2^Physical.field z.unpair.1 ≤ sites z →
        let L := height z
        let K := sites z
        let b := sizeCall z
        let lib := Visit.parts (target A r a z) b 0
        let l := List.replicate (uses A r a z) b
        machineSize A r a T z ≤ K*X.eval L ∧
        ambient z * b ≤ K*(ActiveKeys.radiusRule countPower).eval L ∧
        QueryPhysical.squares l ≤ K*S.eval L ∧
        (∃ g ≤ K * F.eval L, QueryPhysical.Billed lib (V z) g l ∧
          QueryPhysical.Billed lib (dagger (V z)) g l) ∧
        arrived (V z) (Query.Wire.precision A r z) K (ambient z) (cutoff z)
          (Real.exp (-(Query.Wire.budget A r)*L)) := by
  have ha₀ : 0 ≤ a := le_trans (Nat.cast_nonneg _) ha
  obtain ⟨Q,hq,hr⟩ := loaders A r a
  obtain ⟨R,hR⟩ := marked A r a ha₀ hA ha hb
  obtain ⟨S,hS⟩ := all_calls hA r a
  obtain ⟨X,hX⟩ := width hA r ha hb
  obtain ⟨hw,hf,hi⟩ := printed hA ha₀ ht hu hq
  refine ⟨machineCircuit hA r a T (devices A r a ha₀ T Z Q),X,
    Query.Wire.halfRule (R true) + Query.Wire.halfRule (R false),S,hw,hf,hi,?_⟩
  intro z hl hd hD hK hk L K b lib l
  have hq₀ := hr z hl hd
  have hp := combined (Q:=Q) (R:=R) hA ha₀ ha hl hd hD hk hz hq₀
    (fun d => hR z hl hd hD hK d (hq₀ d))
  exact ⟨hX z hl hd hD hK,max_call hk,
    (Visit.parts_weight (uses A r a z) b).trans_le (hS z hl hd),billed hA ha hl hD R hp.1,hp.2⟩

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Price
section

/-! The actual tensor device price at the precision of the binary request. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

theorem digits_le (A a : ℝ) (z : ℕ) :
    depth A a z ≤ (registerRule A a).eval (Fan.Request.level z) := by
  rw [Vacua.Print.register_eval,Vacua.Print.addressDepth]
  omega

theorem target_bound (hA : 0 ≤ A) (ha : (power countPower:ℝ) ≤ a)
    (hl : floorLevel A r a ≤ height z)
    (hD : (ambient z:ℝ) ≤ Real.exp (a*height z))
    (hK : (sites z:ℝ) ≤ Real.exp (a*height z)) :
    (target A r a z).length ≤
      30*(64000000000000*(sizeCall z)^5*((registerRule (fanAccuracy A r) a).eval (height z))^3) := by
  have hm := (Vacua.Print.magnitude (z:=fan z) (Query.Wire.fanAccuracy_pos hA r) ha
    (machine_ready (threshold_fan hl)).2.1
    (by rw [fan_dim,fan_level]; exact hD) (by rw [fan_limit,fan_level]; exact hK)).2
  have hv := Deploy.Bill.bill (ClockLift.Device.cap (fan z))
    (Vacua.Print.precision_positive (fanAccuracy A r) a (fan z)) hm
  have he := (Nat.le_add_right _ _).trans hv
  have ht := digits_le (fanAccuracy A r) a (fan z)
  rw [fan_level] at ht
  unfold target sizeCall
  exact (trigger_bound _).2.trans (Nat.mul_le_mul_left 30
    (he.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 3))))

theorem short (hd : 1 ≤ ambient z) (hk : 2^Physical.field z.unpair.1 ≤ sites z)
    (h : sites z ≤ ambient z * u) :
    sizeCall z ≤ u * (ActiveKeys.radiusRule countPower).eval (height z) := by
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [← Nat.mul_assoc]
  exact (max_call hk).trans (Nat.mul_le_mul_right _ h)

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Scale
section

/-! A uniform library price for every request satisfying K ≤ D·u. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

theorem factor_price {s b d n m : ℕ} (ht : s ≤ 30*(64000000000000*b^5*d^3))
    (hb : b ≤ u*n) (hd : d ≤ m) :
    s ≤ b^2 * (u^3 * (30*(64000000000000*n^3*m^3))) := by
  refine ht.trans ?_
  calc
    _ = b^2 * (30*(64000000000000*b^3*d^3)) := by ring
    _ ≤ b^2 * (30*(64000000000000*(u*n)^3*m^3)) := by gcongr
    _ = _ := by ring

theorem factor_bill {s b L : ℕ} (R M : Polynomial ℕ) (G : Circuit s)
    (hG : G.length ≤ 30*(64000000000000*b^5*(M.eval L)^3))
    (hb : b ≤ u * R.eval L) :
    Priced (Visit.parts G b 0) (u^3 * (30*(64000000000000*R^3*M^3)).eval L) := by
  apply Visit.parts_priced
  rw [pow_zero,one_mul,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_mul,
    Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_pow]
  exact factor_price hG hb le_rfl

theorem uniform_price (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    ∃ R : Polynomial ℕ, ∀ z, floorLevel A r a ≤ height z → 1 ≤ ambient z →
      (ambient z:ℝ) ≤ Real.exp (a*height z) → (sites z:ℝ) ≤ Real.exp (a*height z) →
      2^Physical.field z.unpair.1 ≤ sites z → ∀ u, sites z ≤ ambient z * u →
      Priced (Visit.parts (target A r a z) (sizeCall z) 0) (u^3 * R.eval (height z)) := by
  refine ⟨30*(64000000000000*(ActiveKeys.radiusRule countPower)^3*
    (registerRule (fanAccuracy A r) a)^3),?_⟩
  intro z hl hd hD hK hk u hu
  with_reducible exact (factor_bill (ActiveKeys.radiusRule countPower)
    (registerRule (fanAccuracy A r) a) (target A r a z)
    (target_bound hA ha hl hD hK) (short hd hk hu))

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Total
section

/-! Total gate and workspace cost, including every occurrence of the installed device and its inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

open QueryPhysical (Library squares)

theorem price_sum {n k g L : ℕ} {lib : Library} {V : Circuit n} {l : List ℕ}
    (X F S R : Polynomial ℕ) (hu : 1 ≤ u)
    (hx : n ≤ k*X.eval L) (hg : g ≤ k*F.eval L) (hs : squares l ≤ k*S.eval L)
    (hr : Priced lib (u^3 * R.eval L)) (hv : Billed lib V g l) :
    n + V.length + (dagger V).length ≤ k * (u^3 * (X+2*(F+S*R)).eval L) := by
  have hu₁ : 1 ≤ u^3 := Nat.one_le_pow 3 u hu
  have hc := (QueryPhysical.priced hr hv).trans
    (Nat.add_le_add hg (Nat.mul_le_mul_right _ hs))
  rw [dagger_cost]
  refine (Nat.add_le_add (Nat.add_le_add hx hc) hc).trans ?_
  rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_add,
    Polynomial.eval_mul]
  calc
    _ ≤ k*X.eval L*u^3+(k*F.eval L*u^3+k*S.eval L*(u^3*R.eval L))+
        (k*F.eval L*u^3+k*S.eval L*(u^3*R.eval L)) := by
      have x := Nat.le_mul_of_pos_right (k*X.eval L) hu₁
      have f := Nat.le_mul_of_pos_right (k*F.eval L) hu₁
      exact Nat.add_le_add (Nat.add_le_add x (Nat.add_le_add_right f _)) (Nat.add_le_add_right f _)
    _ = _ := by ring

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Finished
section

/-! One circuit generator for all dense binary requests, with the compiled gate count in both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

theorem installed (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (ht : Fast T) (hu : Uniform parameters _ Z)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ∃ V : ∀ z, Circuit (machineSize A r a T z), ∃ F R : Polynomial ℕ,
      Fast (machineSize A r a T) ∧ Uniform parameters _ V ∧
      Uniform parameters _ (fun z => dagger (V z)) ∧
      ∀ z, floorLevel A r a ≤ height z → 1 ≤ ambient z →
        (ambient z:ℝ) ≤ Real.exp (a*height z) → (sites z:ℝ) ≤ Real.exp (a*height z) →
        2^Physical.field z.unpair.1 ≤ sites z →
        let L := height z
        let K := sites z
        let lib := Visit.parts (target A r a z) (sizeCall z) 0
        arrived (V z) (Query.Wire.precision A r z) K (ambient z) (cutoff z)
          (Real.exp (-(Query.Wire.budget A r)*L)) ∧
        ∀ u : ℕ, 1 ≤ u → K ≤ ambient z * u →
          Priced lib (u^3 * R.eval L) ∧
          machineSize A r a T z + (V z).length + (dagger (V z)).length ≤
            K * (u^3 * F.eval L) := by
  obtain ⟨V,X,G,S,hw,hf,hi,h⟩ := dense hA r ha ht hu hb hz
  obtain ⟨R,hR⟩ := uniform_price hA r ha
  refine ⟨V,X+2*(G+S*R),R,hw,hf,hi,?_⟩
  intro z hl hd hD hK hk L K lib
  obtain ⟨hx,_,hs,⟨g,hg,hc,_⟩,he⟩ := h z hl hd hD hK hk
  refine ⟨he,fun u hu he => ?_⟩
  have hp := hR z hl hd hD hK hk u he
  exact ⟨hp,price_sum X G S R hu hx hg hs hp hc⟩

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Budget
section

/-! Common polynomial in the three budgets and the largest-call condition in (7.1). -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

open QueryPhysical (squares)

theorem radius {K D b R G : ℕ} (hD : 1 ≤ D) (hb : D*b ≤ K*R) (hr : R ≤ G) :
    (b:ℝ) ≤ max 1 ((K:ℝ)/D)*G := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have he : (D:ℝ)*b ≤ (K:ℝ)*R := by exact_mod_cast hb
  calc
    _ ≤ ((K:ℝ)/D)*R := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hd).mpr
      rw [mul_comm]
      exact he
    _ ≤ _ := mul_le_mul (le_max_right _ _) (Nat.cast_le.mpr hr)
      (Nat.cast_nonneg _) (le_trans zero_le_one (le_max_left ..))

theorem enough {n g K L : ℕ} {l : List ℕ} (X F S R : Polynomial ℕ)
    (hx : n ≤ K*X.eval L) (hf : g ≤ K*F.eval L) (hs : squares l ≤ K*S.eval L) :
    let G := (X+F+S+R).eval L
    n ≤ K*G ∧ g ≤ K*G ∧ squares l ≤ K*G ∧ R.eval L ≤ G := by
  dsimp only
  simp only [Polynomial.eval_add,Nat.mul_add]
  omega

theorem letters (hd : 1 ≤ ambient z) (hk : 2^Physical.field z.unpair.1 ≤ sites z)
    {G : ℕ} (h : (ActiveKeys.radiusRule countPower).eval (height z) ≤ G)
    (q : ℕ) :
    ∀ b ∈ List.replicate q (sizeCall z), (b:ℝ) ≤ max 1 ((sites z:ℝ)/ambient z)*G := by
  intro b hb
  rw [(List.mem_replicate.mp hb).2]
  exact radius hd (max_call hk) h

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Menu
section

/-! One library for every admissible dense size and alphabet on a fixed request level. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

open QueryPhysical (Library squares)
variable {D L M₀ : ℕ}

def active (A : ℝ) (r : ℕ) (a : ℝ) (M₀ D L z : ℕ) : Prop :=
  height z = L ∧ ambient z = D ∧ sites z ≤ M₀ ∧ floorLevel A r a ≤ L ∧ 1 ≤ D ∧
  (D:ℝ) ≤ Real.exp (a*L) ∧ (M₀:ℝ) ≤ Real.exp (a*L) ∧
  2^Physical.field z.unpair.1 ≤ sites z

theorem inputs (h : active A r a M₀ D L z) :
    floorLevel A r a ≤ height z ∧ 1 ≤ ambient z ∧
    (ambient z:ℝ) ≤ Real.exp (a*height z) ∧ (sites z:ℝ) ≤ Real.exp (a*height z) ∧
    2^Physical.field z.unpair.1 ≤ sites z := by
  obtain ⟨rfl,rfl,hk,hl,hd,hD,hM,he⟩ := h
  exact ⟨hl,hd,hD,(Nat.cast_le.mpr hk).trans hM,he⟩

def menu (A : ℝ) (r : ℕ) (a : ℝ) (M₀ D L : ℕ) : Library :=
  fun n b U => ∃ z, active A r a M₀ D L z ∧ Visit.parts (target A r a z) (sizeCall z) 0 n b U

theorem transfer {n g : ℕ} {V : Circuit n} {l : List ℕ}
    (h : active A r a M₀ D L z)
    (hb : Billed (Visit.parts (target A r a z) (sizeCall z) 0) V g l) :
    Billed (menu A r a M₀ D L) V g l := by
  induction hb with
  | gates c => exact .gates c
  | call h₀ => exact .call ⟨z,h,h₀⟩
  | seq _ _ i j => exact .seq i j

theorem price_menu (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a) :
    ∃ R : Polynomial ℕ, ∀ M₀ D L u, M₀ ≤ D*u →
      Priced (menu A r a M₀ D L) (u^3 * R.eval L) := by
  obtain ⟨R,hR⟩ := uniform_price hA r ha
  refine ⟨R,?_⟩
  rintro M₀ D L u hu n b V ⟨z,h,hb⟩
  obtain ⟨hl,hd,hD,hK,hk⟩ := inputs h
  obtain ⟨rfl,rfl,hm,_⟩ := h
  exact hR z hl hd hD hK hk u (hm.trans hu) n b V hb

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Key
section

/-! Specialization of the binary physical input to all dense Hecke query sizes. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

open QueryPhysical (Library squares)
open GridPrinter.Request (key)
open QueryPulseThreshold (callBits)
variable {D L M₀ : ℕ}

def request (L K D j : ℕ) := Nat.pair (key (0,0,K,D,L-1)) j

attribute [local irreducible] HaarFinalParam.bits Physical.field

theorem encode (h₁ : 1 ≤ L) (hd : 1 ≤ D) (hk : 0 < K)
    (hk₀ : K ≤ M₀) (hj : j ≤ D)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hM : (M₀:ℝ) ≤ Real.exp (a*L))
    (hs : 2^HaarFinalParam.bits L countPower D ≤ K) (ht : floorLevel A r a ≤ L) :
    active A r a M₀ D L (request L K D j) := by
  let z := request L K D j
  obtain ⟨el,ed,ek,ej⟩ := Query.Wire.unpack_key h₁ hk hj
  have he : Physical.field z.unpair.1 = HaarFinalParam.bits L countPower D := by
    rw [← fan_exponent,Fan.Request.exponent,fan_level,fan_dim]
    unfold z request
    rw [el,ed]
  refine ⟨el,ed,ek.trans_le hk₀,ht,hd,hD,hM,?_⟩
  change 2^Physical.field z.unpair.1 ≤ sites z
  rw [he]
  exact hs.trans_eq ek.symm

theorem raw_width {z : ℕ} (h : active A r a M₀ D L z) :
    Query.Wire.precision A r z = callBits L (A+4+6) 1 r := by
  rw [Query.Wire.precision,h.1]

theorem decode {z N : ℕ} {V : Circuit N} (h : active A r a M₀ D L z)
    (e : arrived V (Query.Wire.precision A r z) (sites z) (ambient z) (cutoff z)
      (Real.exp (-(Query.Wire.budget A r)*height z))) :
    arrived V (callBits L (A+4+6) 1 r) (sites z) D (cutoff z)
      (Real.exp (-(Query.Wire.budget A r)*L)) := by
  rw [raw_width h,h.2.1,h.1] at e
  exact e

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Section
section

/-! Pass from the physical compact-order gate list to the digitalStep specification used by the Hecke basis change. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

open QueryPhysical (Library squares)
open GridPrinter.Request (key)
open QueryPulseThreshold (callBits)
variable {D L M₀ : ℕ}
open QueryPhysical (Compiles digitalStep)
variable {δ : ℝ}

theorem enroll {N B : ℕ} {H : ℝ} {spec : Space N → Space N → Prop}
    (h : active A r a M₀ D L z)
    (hc : Compiles (Visit.parts (target A r a z) (sizeCall z) 0) spec B H δ) :
    Compiles (menu A r a M₀ D L) spec B H δ := by
  obtain ⟨u,hu,U,g,hg,l,hs,hm,hb,he⟩ := hc
  exact ⟨u,hu,U,g,hg,l,hs,hm,transfer h hb,he⟩

theorem section_step {N g : ℕ} {U : Circuit N} (X F S : Polynomial ℕ)
    (h : active A r a M₀ D L z)
    (hx : N ≤ sites z * X.eval (height z)) (hg : g ≤ sites z * F.eval (height z))
    (hs : squares (List.replicate (uses A r a z) (sizeCall z)) ≤ sites z * S.eval (height z))
    (hf : Billed (Visit.parts (target A r a z) (sizeCall z) 0) U g
      (List.replicate (uses A r a z) (sizeCall z)))
    (hi : Billed (Visit.parts (target A r a z) (sizeCall z) 0) (dagger U) g
      (List.replicate (uses A r a z) (sizeCall z)))
    (he : arrived U (Query.Wire.precision A r z) (sites z) (ambient z) (cutoff z)
      (Real.exp (-(Query.Wire.budget A r)*height z))) :
    let G := (X+F+S+ActiveKeys.radiusRule countPower).eval L
    Compiles (menu A r a M₀ D L) (digitalStep (callBits L (A+4+6) 1 r) (sites z) (cutoff z) D)
      (sites z*G) (max 1 ((sites z:ℝ)/D)*G) (Real.exp (-(Query.Wire.budget A r)*L)) := by
  have e := decode h he
  obtain ⟨_,hd,_,_,hk⟩ := inputs h
  obtain ⟨hw,hf₀,hs₀,hm⟩ := enough X F S (ActiveKeys.radiusRule countPower) hx hg hs
  have ha := letters hd hk hm (uses A r a z)
  rw [h.1] at hw hf₀ hs₀
  rw [h.1,h.2.1] at ha
  exact enroll h (e.compile_parts hf hi ((Nat.sub_le _ _).trans hw) hf₀ hs₀ ha le_rfl)

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Slots
section

/-! One generated list per binary key and a common installed library for all dense keys at a level. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

open QueryPhysical (Library squares)
open GridPrinter.Request (key)
open QueryPulseThreshold (callBits)
variable {D L M₀ : ℕ}
open QueryPhysical (Compiles digitalStep)
attribute [local irreducible] HaarFinalParam.bits Physical.field

theorem slots (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (ht : Fast T) (hu : Uniform parameters _ Z)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ∃ V : ∀ z, Circuit (machineSize A r a T z), ∃ G R : Polynomial ℕ,
      Fast (machineSize A r a T) ∧ Uniform parameters _ V ∧
      Uniform parameters _ (fun z => dagger (V z)) ∧
      ∀ M₀ D L : ℕ, floorLevel A r a ≤ L → 1 ≤ D →
        (D:ℝ) ≤ Real.exp (a*L) → (M₀:ℝ) ≤ Real.exp (a*L) →
        let lib := menu A r a M₀ D L
        let b := callBits L (A+4+6) 1 r
        let ε := Real.exp (-(Query.Wire.budget A r)*L)
        (∀ u : ℕ, M₀ ≤ D*u → Priced lib (u^3*R.eval L)) ∧
        ∀ K j : ℕ, 0 < K → K ≤ M₀ → j ≤ D → 2^HaarFinalParam.bits L countPower D ≤ K →
        arrived (V (request L K D j)) b K D j ε ∧
        Compiles lib (digitalStep b K j D) (K*G.eval L) (max 1 ((K:ℝ)/D)*G.eval L) ε := by
  obtain ⟨V,X,F,S,hw,hf,hi,h⟩ := dense hA r ha ht hu hb hz
  obtain ⟨R,hR⟩ := price_menu hA r ha
  refine ⟨V,X+F+S+ActiveKeys.radiusRule countPower,R,hw,hf,hi,?_⟩
  intro M₀ D L hl hd hD hM lib b ε
  refine ⟨hR M₀ D L,?_⟩
  intro K j hk hm hj hs
  have h₁ : 1 ≤ L := (by decide : 1 ≤ 240).trans
    (machine_ready (max_le_iff.mp hl).2).2.1
  have ht₀ := encode h₁ hd hk hm hj hD hM hs hl
  obtain ⟨hl',hd',hD',hK',hk'⟩ := inputs ht₀
  obtain ⟨hx,_,hs₀,⟨g,hg,hu₀,hi₀⟩,he⟩ := h (request L K D j) hl' hd' hD' hK' hk'
  have hw₀ := section_step X F S ht₀ hx hg hs₀ hu₀ hi₀ he
  have hw₁ := decode ht₀ he
  have ek : sites (request L K D j) = K := (Query.Wire.unpack_key h₁ hk hj).2.2.1
  have ej : cutoff (request L K D j) = j := (Query.Wire.unpack_key h₁ hk hj).2.2.2
  rw [ek,ej] at hw₀ hw₁
  exact ⟨hw₁,hw₀⟩

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Ordered
section

/-! Generate the native header layout on the very same machine used to prove the digital step. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

open QueryPhysical (Library squares)
open GridPrinter.Request (key)
open QueryPulseThreshold (callBits)
variable {D L M₀ : ℕ}
open QueryPhysical (Compiles digitalStep)
open Query.Wire (nativeOrder nativeWorks generated_order machine_live parts_close closesUnderWires)
attribute [local irreducible] HaarFinalParam.bits Physical.field machineSize

theorem menu_closed (A : ℝ) (r : ℕ) (a : ℝ) (M₀ D L : ℕ) :
    closesUnderWires (menu A r a M₀ D L) := by
  rintro m t V ⟨z,h,hv⟩ e
  exact ⟨z,h,parts_close _ _ _ hv e⟩

theorem ordered (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (ht : Fast T) (hu : Uniform parameters _ Z)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ∃ V : ∀ z, Circuit (machineSize A r a T z), ∃ X F S : Polynomial ℕ,
      Fast (machineSize A r a T) ∧ Uniform parameters _ V ∧
      Uniform parameters _ (fun z => dagger (V z)) ∧
      ∀ z, floorLevel A r a ≤ height z → 1 ≤ ambient z →
        (ambient z:ℝ) ≤ Real.exp (a*height z) → (sites z:ℝ) ≤ Real.exp (a*height z) →
        2^Physical.field z.unpair.1 ≤ sites z →
        let L := height z
        let K := sites z
        let b := sizeCall z
        let lib := Visit.parts (target A r a z) b 0
        let l := List.replicate (uses A r a z) b
        machineSize A r a T z ≤ K*X.eval L ∧
        ambient z * b ≤ K*(ActiveKeys.radiusRule countPower).eval L ∧
        QueryPhysical.squares l ≤ K*S.eval L ∧
        (∃ g ≤ K * F.eval L, Billed lib (V z) g l ∧
          Billed lib (dagger (V z)) g l) ∧
        nativeWorks (V z) (Query.Wire.precision A r z) K (cutoff z) (ambient z)
          (Real.exp (-(Query.Wire.budget A r)*L)) := by
  obtain ⟨V,X,F,S,hw,hf,_,h⟩ := dense hA r ha ht hu hb hz
  have hh := generated_order (I:=Query.Wire.precision A r) (J:=sites) (T:=cutoff)
    (S:=machineSize A r a T) (F:=V) (Query.Wire.precision_fast A r)
    hw (machine_live A r a T) hf
  refine ⟨fun z => nativeOrder (j:=cutoff z) (machine_live A r a T z) (V z),
    X,F,S,hw,hh.1,hh.2,?_⟩
  intro z hl hd hD hK hk
  obtain ⟨h₁,h₂,h₃,⟨g,hg,hg₁,hg₂⟩,he⟩ := h z hl hd hD hK hk
  obtain ⟨_,hv,hi,hw'⟩ := he.native_paid hg₁ hg₂ (parts_close _ _ _)
  exact ⟨h₁,h₂,h₃,⟨g,hg,hv,hi⟩,hw'⟩

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Transcript
section

/-! For each native binary request, expose the ordinary gates, both chronological bills, the actual
external relation and its interpretation in the logical labels of Section 6. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

open QueryPhysical (Library squares)
open GridPrinter.Request (key)
open QueryPulseThreshold (callBits)
variable {D L M₀ : ℕ}
open QueryPhysical (Compiles digitalStep)
open Query.Wire (nativeOrder nativeWorks generated_order machine_live parts_close closesUnderWires)
attribute [local irreducible] HaarFinalParam.bits Physical.field machineSize

def recorded (lib : Library) {n : ℕ} (V : Circuit n) (b K j D G : ℕ) (ε : ℝ) (l : List ℕ) : Prop :=
  nativeWorks V b K j D ε ∧ n ≤ K*G ∧
  (∃ g ≤ K*G, Billed lib V g l ∧ Billed lib (dagger V) g l) ∧
  squares l ≤ K*G ∧ ∀ t ∈ l, (t:ℝ) ≤ max 1 ((K:ℝ)/D)*G

theorem recorded.compiles {n b G : ℕ} {lib : Library} {V : Circuit n} {ε : ℝ} {l : List ℕ}
    (h : recorded lib V b K j D G ε l) (hc : closesUnderWires lib) :
    Compiles lib (digitalStep b K j D) (K*G) (max 1 ((K:ℝ)/D)*G) ε := by
  obtain ⟨he,hw,⟨_,hg,hf,_⟩,hs,hm⟩ := h
  exact he.compiles hf hc ((Nat.sub_le _ _).trans hw) hg hs hm le_rfl

theorem recorded.total {n b : ℕ} {lib : Library} {V : Circuit n} {ε : ℝ} {l : List ℕ}
    {G R : Polynomial ℕ} (h : recorded lib V b K j D (G.eval L) ε l)
    (hu : 1 ≤ u) (hp : Priced lib (u^3 * R.eval L)) :
    n + V.length + (dagger V).length ≤ K * (u^3 * (G+2*(G+G*R)).eval L) := by
  obtain ⟨_,hw,⟨_,hg,hf,_⟩,hs,_⟩ := h
  exact price_sum G G G R hu hw hg hs hp hf

theorem record_step {n g : ℕ} {V : Circuit n} (X F S : Polynomial ℕ)
    (h : active A r a M₀ D L z)
    (hx : n ≤ sites z*X.eval (height z))
    (hg : g ≤ sites z*F.eval (height z))
    (hs : squares (List.replicate (uses A r a z) (sizeCall z)) ≤ sites z*S.eval (height z))
    (hf : Billed (Visit.parts (target A r a z) (sizeCall z) 0) V g
      (List.replicate (uses A r a z) (sizeCall z)))
    (hi : Billed (Visit.parts (target A r a z) (sizeCall z) 0) (dagger V) g
      (List.replicate (uses A r a z) (sizeCall z)))
    (he : nativeWorks V (Query.Wire.precision A r z) (sites z) (cutoff z) (ambient z)
      (Real.exp (-(Query.Wire.budget A r)*height z))) :
    recorded (menu A r a M₀ D L) V (callBits L (A+4+6) 1 r) (sites z) (cutoff z) D
      ((X+F+S+ActiveKeys.radiusRule countPower).eval L)
      (Real.exp (-(Query.Wire.budget A r)*L)) (List.replicate (uses A r a z) (sizeCall z)) := by
  obtain ⟨_,hd,_,_,hk⟩ := inputs h
  obtain ⟨hw,hg₀,hs₀,hm⟩ := enough X F S (ActiveKeys.radiusRule countPower) hx hg hs
  have ha := letters hd hk hm (uses A r a z)
  rw [h.1] at hw hg₀ hs₀
  rw [h.1,h.2.1] at ha
  rw [raw_width h,h.2.1,h.1] at he
  exact ⟨he,hw,⟨g,hg₀,transfer h hf,transfer h hi⟩,hs₀,ha⟩

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Native
section

/-! The shared menu, the decoded pulse call, its actual bill and the native physical list
all refer to the same binary machine. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

open QueryPhysical (Library squares)
open GridPrinter.Request (key)
open QueryPulseThreshold (callBits)
variable {D L M₀ : ℕ}
open QueryPhysical (Compiles digitalStep)
open Query.Wire (nativeOrder nativeWorks generated_order machine_live parts_close closesUnderWires)
attribute [local irreducible] HaarFinalParam.bits Physical.field machineSize

theorem native_slots (hA : 0 ≤ A) (r : ℕ) (ha : (power countPower:ℝ) ≤ a)
    (ht : Fast T) (hu : Uniform parameters _ Z)
    (hb : ∀ c, 2 ≤ c → T c + (Z c).length ≤ P.eval c)
    (hz : ∀ c, 2 ≤ c → ‖run (Z c) (ket (zeros (2*c+T c))) -
      Model.clean (2*c) (T c) (VacuumGrid.oneLine (2*c))‖ ≤ 5 * Grid.spacing (2^(2*c))) :
    ∃ V : ∀ z, Circuit (machineSize A r a T z), ∃ G R : Polynomial ℕ,
      Fast (machineSize A r a T) ∧ Uniform parameters _ V ∧
      Uniform parameters _ (fun z => dagger (V z)) ∧
      ∀ M₀ D L : ℕ, floorLevel A r a ≤ L → 1 ≤ D →
        (D:ℝ) ≤ Real.exp (a*L) → (M₀:ℝ) ≤ Real.exp (a*L) →
        let lib := menu A r a M₀ D L
        let b := callBits L (A+4+6) 1 r
        let ε := Real.exp (-(Query.Wire.budget A r)*L)
        (∀ u : ℕ, M₀ ≤ D*u → Priced lib (u^3*R.eval L)) ∧
        ∀ K j : ℕ, 0 < K → K ≤ M₀ → j ≤ D → 2^HaarFinalParam.bits L countPower D ≤ K →
        let z := request L K D j
        let G₀ := G.eval L
        recorded lib (V z) b K j D G₀ ε (List.replicate (uses A r a z) (sizeCall z)) ∧
        Compiles lib (digitalStep b K j D) (K*G₀) (max 1 ((K:ℝ)/D)*G₀) ε ∧
        ∀ u : ℕ, 1 ≤ u → M₀ ≤ D*u →
          machineSize A r a T z + (V z).length + (dagger (V z)).length ≤
            K * (u^3 * (G+2*(G+G*R)).eval L) := by
  obtain ⟨V,X,F,S,hw,hf,hi,h⟩ := ordered hA r ha ht hu hb hz
  obtain ⟨R,hR⟩ := price_menu hA r ha
  refine ⟨V,X+F+S+ActiveKeys.radiusRule countPower,R,hw,hf,hi,?_⟩
  intro M₀ D L hl hd hD hM lib b ε
  refine ⟨hR M₀ D L,?_⟩
  intro K j hk hm hj hs z G₀
  have h₁ : 1 ≤ L := (by decide : 1 ≤ 240).trans
    (machine_ready (max_le_iff.mp hl).2).2.1
  have ht₀ := encode h₁ hd hk hm hj hD hM hs hl
  obtain ⟨hl',hd',hD',hK',hk'⟩ := inputs ht₀
  obtain ⟨hx,_,hs₀,⟨g,hg,hu₀,hi₀⟩,he⟩ := h z hl' hd' hD' hK' hk'
  have hw₀ := record_step X F S ht₀ hx hg hs₀ hu₀ hi₀ he
  have ek : sites z = K := (Query.Wire.unpack_key h₁ hk hj).2.2.1
  have ej : cutoff z = j := (Query.Wire.unpack_key h₁ hk hj).2.2.2
  change recorded lib (V z) b (sites z) (cutoff z) D G₀ ε
    (List.replicate (uses A r a z) (sizeCall z)) at hw₀
  rw [ek,ej] at hw₀
  exact ⟨hw₀,hw₀.compiles (menu_closed A r a M₀ D L),
    fun u hu hm' => recorded.total (G:=X+F+S+ActiveKeys.radiusRule countPower) (R:=R)
      (L:=L) hw₀ hu (hR M₀ D L u hm')⟩

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Port Binary
section

/-! An arbitrary efficiently computable vector of level, size, ambient rank and alphabet
values may be supplied directly, without any gate or address tables. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open NandCompiler (zeros ket join)
open ShuffleLift (slot)
open scoped Classical
open Fan.Request (limit)
open Rack (groupBits localBits)
open ActiveKeys (widthPlus Sector dimension clockReady spectator annotations Clocks SourceSpace Family
  Branches branchInput bundle evolveAll)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
attribute [local irreducible] Nat.unpair Fan.Request.input Fan.Request.level Fan.Request.limit Fan.Request.dim Fan.Request.exponent Fan.Request.slots Commands.size Rack.groupBits Rack.localBits Fan.Request.depth ActiveKeys.extent Masked.loaded ReachPad ShuffleLift.slot
variable {A C a : ℝ} {dual : Bool} {M : ℕ → ℕ}
variable {z j w p K D : ℕ}

open Vacua (precisionFactor has_room)
open Vacua.Print (memory)
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
variable {T J : ℕ → ℕ} {Z : ∀ c, Circuit (2*c+T c)}

open Query.Wire (fan fanAccuracy fanInput height sites high low cutoff ambient supplyBits fanBits
  machineWork machineCircuit machineRow machineRows machineSize)
open EffectiveLibraryBits EffectiveLibraryTime
open SmallUniform (indexed)
variable {r : ℕ}

variable {Q : Loaders A r a}
open Query.Wire (fan_dim fan_level fan_limit fan_exponent fan_cutoff fan_local fan_group)
open ActiveKeys (machineThreshold machine_ready)

open DigitalPulse.Edge.Echo.Local (trigger)
open ActiveKeys (invocations)
variable {P : Polynomial ℕ}
open Query.Wire (arrived sideFee sideCalls sides fanData)
attribute [local irreducible] dataWidth machineWork Query.Wire.fanAccuracy height sites Query.Wire.high Query.Wire.low

open Vacua.Print (registerRule)
open Fan.Request (depth)
open DigitalPulse.Edge.Echo.Local (trigger trigger_bound)
open DigitalPulse.Edge.Series.Tests.Factors
open QueryPhysical (Priced Billed)
variable {u : ℕ}

open QueryPhysical (Library squares)
open GridPrinter.Request (key)
open QueryPulseThreshold (callBits)
variable {D L M₀ : ℕ}
open QueryPhysical (Compiles digitalStep)
open Query.Wire (nativeOrder nativeWorks generated_order machine_live parts_close closesUnderWires)
attribute [local irreducible] HaarFinalParam.bits Physical.field machineSize

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
open SmallUniform (uniform_reindex)
variable {N H D₀ J₀ S : ℕ → ℕ}

theorem request_fast (hl : Fast H) (hn : Fast N) (hd : Fast D₀) (hj : Fast J₀) :
    Fast (fun i => request (H i) (N i) (D₀ i) (J₀ i)) :=
  pair_nat (pair_nat (pair_nat (fast_const 0) (fast_const 0))
    (pair_nat (pair_nat hn hd) (nat_sub.comp (hl.pair (fast_const 1))))) hj

theorem generated_request {V : ∀ z, Circuit (S z)}
    (hs : Fast S) (hv : Uniform parameters _ V)
    (hl : Fast H) (hn : Fast N) (hd : Fast D₀) (hj : Fast J₀) :
    let z := fun i => request (H i) (N i) (D₀ i) (J₀ i)
    Fast (fun i => S (z i)) ∧ Uniform parameters _ (fun i => V (z i)) ∧
      Uniform parameters _ (fun i => dagger (V (z i))) := by
  have hz := request_fast hl hn hd hj
  exact ⟨hs.comp hz,uniform_reindex hv hz,TMAdjoint.uniform_dagger (uniform_reindex hv hz)⟩

theorem charge (A : ℝ) (r L : ℕ) :
    Real.exp (-(Query.Wire.budget A r)*L) ≤
      Real.exp (-QueryPulseThreshold.callExponent (A+4+6) 1 r * L) :=
  Query.session_charge (WithBank.aim_le (Query.requested (A+4) r) (growth 1)) L

theorem polynomial_rates (G R : Polynomial ℕ) :
    ∃ l t : ℕ, 2 ≤ t ∧ ∀ L ≥ l, 1 ≤ L ∧ G.eval L ≤ L^t ∧ R.eval L ≤ L^t := by
  let P := G + R
  refine ⟨max 1 (P.eval 1),P.natDegree+2,by omega,?_⟩
  intro L hl
  obtain ⟨hL,hp⟩ := max_le_iff.mp hl
  have he : P.eval L ≤ L^(P.natDegree+2) := by
    calc
      _ ≤ P.eval 1*L^P.natDegree := PulseGrid.polynomial_bound P hL
      _ ≤ L*L^P.natDegree := Nat.mul_le_mul_right _ hp
      _ = L^(P.natDegree+1) := (pow_succ' _ _).symm
      _ ≤ L^(P.natDegree+2) := Nat.pow_le_pow_right hL (by omega)
  rw [show P = G+R from rfl, Polynomial.eval_add] at he
  exact ⟨hL,(Nat.le_add_right _ _).trans he,(Nat.le_add_left _ _).trans he⟩

end FourierSchur.PulseSlot.Variable.Physical.Digit

end
end

-- Pulse Slot Bank Join Selection
section

/-! Binary selection between two circuits whose widths and lengths can
be unrelated. Only the chosen printer sees the actual request. The
inactive guard substitutes a fixed dummy request, so its cost is
bounded independently of the unprinted list. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 275000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open OriginalAlphabet
open QueryPhysical (Library Billed Priced Compiles digitalStep squares)
open QueryPulseThreshold (callBits)
open Query.Wire (fan sites height ambient cutoff)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
variable {W U : ℕ → ℕ} {S : ∀ z, Circuit (W z)} {F : ∀ z, Circuit (U z)}
variable {D M L r K j b n g H : ℕ} {A a ε : ℝ} {lib : Library}
attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.exponent

open SmallUniform (binary_k)
open Polynomial (X eval_X)

def select (t : Bool) {w u : ℕ} (s : Circuit w) (f : Circuit u) : Σ n, Circuit n :=
  if t then ⟨w,s⟩ else ⟨u,f⟩

theorem select_cost (t : Bool) {w u : ℕ} (s : Circuit w) (f : Circuit u) :
    (if t then s else []).length ≤ (select t s f).2.length ∧
    (if !t then f else []).length ≤ (select t s f).2.length := by
  cases t <;> simp [select]

theorem select_fast {t : ℕ → Bool} (h : Fast t) (hs : Fast W) (hf : Fast U)
    (S : ∀ z, Circuit (W z)) (F : ∀ z, Circuit (U z)) :
    Fast (fun z => (select (t z) (S z) (F z)).1) := by
  have he : (fun z => (select (t z) (S z) (F z)).1) =
      (fun z => if t z then W z else U z) := by
    funext z
    cases t z <;> rfl
  rw [he]
  exact h.branch hs hf

theorem select_uniform {t : ℕ → Bool} (h : Fast t) (hw : Fast W) (hu : Fast U)
    (hs : Uniform parameters _ S) (hf : Uniform parameters _ F) :
    Uniform parameters _ (fun z => (select (t z) (S z) (F z)).2) := by
  let V := fun z => (select (t z) (S z) (F z)).2
  obtain ⟨y,hy,h₁⟩ := (uniform_iff _ _).mp (PulseAddress.guard_uniform h hw hs)
  obtain ⟨z,hz,h₂⟩ := (uniform_iff _ _).mp (PulseAddress.guard_uniform h.not hu hf)
  have hY : Writes (EffectiveLibraryTime.charge parameters V) (query parameters) y := by
    refine hy.reindex id X ?_
    intro q
    rw [eval_X]
    exact Nat.add_le_add_right (Nat.add_le_add_right (select_cost (t q.1) (S q.1) (F q.1)).1 _) _
  have hZ : Writes (EffectiveLibraryTime.charge parameters V) (query parameters) z := by
    refine hz.reindex id X ?_
    intro q
    rw [eval_X]
    exact Nat.add_le_add_right (Nat.add_le_add_right (select_cost (t q.1) (S q.1) (F q.1)).2 _) _
  have hv := EffectiveLibraryInteger.tuple (f:=y) (g:=z) hY hZ
  have hb := h.apply (u:=Prod.fst) (binary_k V)
  have hp := EffectiveLibraryInteger.tuple (f:=fun q : ℕ × ℕ => t q.1)
    (g:=fun q => (y q,z q)) hb hv
  have hi := fast_id (α:=Bool × Generation.Tape × Generation.Tape)
  have ho := (hi.fst.branch hi.snd.fst hi.snd.snd).apply
    (u:=fun q : ℕ × ℕ => (t q.1,y q,z q)) hp
  apply (uniform_iff parameters V).mpr
  refine ⟨fun q => if t q.1 then y q else z q,ho,?_⟩
  intro q
  let good := fun (D : Σ n, Circuit n) (o : Generation.Tape) =>
    ∃ ts, List.Forall₂ (Describes q.2) D.2 ts ∧ o = unsigned D.1 ++ ts.flatten
  change good (select (t q.1) (S q.1) (F q.1)) (if t q.1 then y q else z q)
  by_cases ht : t q.1 = true
  · rw [select,if_pos ht,if_pos ht]
    simpa only [describes,good,PulseAddress.guard,ht,if_true] using h₁ q
  rw [select,if_neg ht,if_neg ht]
  have htf : t q.1 = false := Bool.eq_false_iff.mpr ht
  simpa only [describes,good,PulseAddress.guard,htf,Bool.not_false,if_true] using h₂ q

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Bank Join Request
section

/-! The branch bit is determined by the same binary request consumed by
both slot generators. Equality goes to the dense branch. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 275000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open OriginalAlphabet
open QueryPhysical (Library Billed Priced Compiles digitalStep squares)
open QueryPulseThreshold (callBits)
open Query.Wire (fan sites height ambient cutoff)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
variable {W U : ℕ → ℕ} {S : ∀ z, Circuit (W z)} {F : ∀ z, Circuit (U z)}
variable {D M L r K j b n g H : ℕ} {A a ε : ℝ} {lib : Library}
attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.exponent

open Query.Wire (sites_fast fan_fast fan_level fan_dim)
open EffectiveLibraryBinary (nat_lt)
open HaarFinalParam (bits)

def sparseKey (z : ℕ) : Bool := decide (sites z < 2^Fan.Request.exponent (fan z))

theorem sparseKey_fast : Fast sparseKey :=
  nat_lt.comp (sites_fast.pair (A2TMSqrt.power (Fan.Request.exponent_small.comp fan_fast)))

theorem sparse_request (hL : 1 ≤ L) (hk : 0 < K) (hj : j ≤ D) :
    sparseKey (request L K D j) = decide (K < 2^bits L countPower D) := by
  obtain ⟨hl,hd,hs,_⟩ := Query.Wire.unpack_key hL hk hj
  unfold sparseKey request Fan.Request.exponent
  rw [fan_level,fan_dim,hl,hd,hs]

def chosen (S : ∀ z, Circuit (W z)) (F : ∀ z, Circuit (U z)) (z : ℕ) : Σ n, Circuit n :=
  select (sparseKey z) (S z) (F z)

theorem choose_sparse (S : ∀ z, Circuit (W z)) (F : ∀ z, Circuit (U z))
    (hL : 1 ≤ L) (hk : 0 < K) (hj : j ≤ D) (ht : K < 2^bits L countPower D) :
    chosen S F (request L K D j) = ⟨_,S (request L K D j)⟩ := by
  rw [chosen,sparse_request hL hk hj,decide_eq_true ht]
  rfl

theorem choose_dense (S : ∀ z, Circuit (W z)) (F : ∀ z, Circuit (U z))
    (hL : 1 ≤ L) (hk : 0 < K) (hj : j ≤ D) (ht : 2^bits L countPower D ≤ K) :
    chosen S F (request L K D j) = ⟨_,F (request L K D j)⟩ := by
  rw [chosen,sparse_request hL hk hj,decide_eq_false (not_lt.mpr ht)]
  rfl

def Generated (V : ℕ → Σ n, Circuit n) : Prop :=
  Fast (fun z => (V z).1) ∧ Uniform parameters _ (fun z => (V z).2) ∧
    Uniform parameters _ (fun z => dagger (V z).2)

theorem choose_generated (hw : Fast W) (hu : Fast U)
    (hs : Uniform parameters _ S) (hf : Uniform parameters _ F) : Generated (chosen S F) := by
  have h := select_uniform sparseKey_fast hw hu hs hf
  exact ⟨select_fast sparseKey_fast hw hu S F,h,TMAdjoint.uniform_dagger h⟩

theorem pull {V : ℕ → Σ n, Circuit n} (hv : Generated V)
    {X Y D₀ J : ℕ → ℕ} (hx : Fast X) (hy : Fast Y) (hd : Fast D₀) (hj : Fast J) :
    Generated (fun z => V (request (X z) (Y z) (D₀ z) (J z))) :=
  generated_request hv.1 hv.2.1 hx hy hd hj

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Pulse Slot Bank Join Library
section

/-! Both physical menus contribute to one library. Relabelling preserves
the membership witness for the actual branch. The transcript transfer
neither adds a device call nor discards an inverse call. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 275000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open OriginalAlphabet
open QueryPhysical (Library Billed Priced Compiles digitalStep squares)
open QueryPulseThreshold (callBits)
open Query.Wire (fan sites height ambient cutoff)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
variable {W U : ℕ → ℕ} {S : ∀ z, Circuit (W z)} {F : ∀ z, Circuit (U z)}
variable {D M L r K j b n g H : ℕ} {A a ε : ℝ} {lib : Library}
attribute [local irreducible] Nat.unpair Fan.Request.level Fan.Request.dim Fan.Request.exponent

open Query.Wire (closesUnderWires)
variable {lib' : Library} {qs : List ℕ} {V : Circuit n} {G R R' : ℕ}

def combined (X Y : Library) : Library := fun m t c => X m t c ∨ Y m t c

def Includes (X Y : Library) := ∀ m t c, X m t c → Y m t c

theorem include_first (X Y : Library) : Includes X (combined X Y) :=
  fun _ _ _ h => Or.inl h

theorem include_last (X Y : Library) : Includes Y (combined X Y) :=
  fun _ _ _ h => Or.inr h

theorem combined_closed (hx : closesUnderWires lib) (hy : closesUnderWires lib') :
    closesUnderWires (combined lib lib') := by
  rintro m t v (h|h) e
  · exact Or.inl (hx h e)
  exact Or.inr (hy h e)

theorem combined_price (hx : Priced lib R) (hy : Priced lib' R') (hr : R ≤ H) (hr' : R' ≤ H) :
    Priced (combined lib lib') H := by
  rintro m t c (h|h)
  · exact (hx m t c h).trans (Nat.mul_le_mul_left _ hr)
  exact (hy m t c h).trans (Nat.mul_le_mul_left _ hr')

theorem combined_rate (X Y : Polynomial ℕ) (L u : ℕ) (hu : 1 ≤ u)
    (hx : Priced lib (X.eval L)) (hy : Priced lib' (u^3*Y.eval L)) :
    Priced (combined lib lib') (u^3*(X+Y).eval L) := by
  rw [Polynomial.eval_add]
  exact combined_price hx hy ((Nat.le_add_right _ _).trans
    (Nat.le_mul_of_pos_left _ (pow_pos hu 3))) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

theorem transfer_bill (hi : Includes lib lib') (hb : Billed lib V g qs) :
    Billed lib' V g qs := by
  induction hb with
  | gates c => exact .gates c
  | call h => exact .call (hi _ _ _ h)
  | seq _ _ ix iy => exact .seq ix iy

theorem transfer_record (hi : Includes lib lib') (hu : G ≤ H)
    (hv : recorded lib V b K j D G ε qs) : recorded lib' V b K j D H ε qs := by
  obtain ⟨he,hw,⟨c,hc,hf,hr⟩,hs,hm⟩ := hv
  have hh := Nat.mul_le_mul_left K hu
  refine ⟨he,hw.trans hh,⟨c,hc.trans hh,transfer_bill hi hf,transfer_bill hi hr⟩,
    hs.trans hh,fun t ht => (hm t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (le_trans zero_le_one (le_max_left ..))

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end
