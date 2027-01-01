import FourierSchur.AlphabetCircuits.RestoreDense
import FourierSchur.PulseGeneration.RouteStandalone
import FourierSchur.PulseGeneration.RouteSwitchUniform
import FourierSchur.AlphabetCircuits.SourceMachine
import FourierSchur.PulseCircuits.MaskedLinkLetter
import FourierSchur.PulseCircuits.MaskedLinkCode

-- Original Alphabet Interlock Application
section

/-! Explicit logical outputs for each summand of the real endpoint
state, with a single physical circuit on their superposition. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseRoute (Source)
variable {l : ℕ}

open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
open Device (gates)
variable {Z : Request → ℤ} {d : ℕ}

open Reassemble (Parts Board counts amplitude out reg dense lastLine)
open Unpack (plain table lower_bound)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Request (labels alphabet)
open ClockLift.Loss (observed)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {K : ℕ}

open SmallEraseTM (uniform_flat)
open Packet (Matrices)
variable {W : ∀ x, Circuit (Port.size A C a dual x)}

namespace Packet
variable {hL : 240 ≤ (Fan.Request.input z).2.2.1}
variable {hj : (Fan.Request.input z).2.2.2.2 ≤ (Fan.Request.input z).2.2.2.1}
variable {θ' : Times A C a dual (Fan.Request.input z)}

abbrev Branch (a : ℝ) (z : ℕ) := Bits (Opening.width a (Fan.Request.input z))
abbrev PointAt (z : ℕ) := Point (2^groupBits z) (2^localBits z)

def image (A C a : ℝ) (dual side : Bool) (z : ℕ)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (θ' : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (hk : population side z ≤ limit z) (he : slots z = 2^groupBits z)
    (b : Grid A a z) (v : PointAt z) (i : Branch a z) : Space (Rack.rawSize A C a dual side z) :=
  let q := term A C a dual z θ' t i
  q.output side (view he b) hL he (q.finalRows side hL hk he v)

def Verified {ι : Type} [Fintype ι] (V U : Circuit n) (i : Space n) (α : ι → ℂ)
    (x y : ι → Space n) (ok : ι → Prop) (d : ℝ) : Prop :=
  JointBound V U i α x y ∧ ∀ j, ok j → Two U (x j) (y j) d

theorem verify {ι : Type} [Fintype ι] (V U : Circuit n) (i : Space n) (α : ι → ℂ)
    (x y : ι → Space n) (ok : ι → Prop) (d : ℝ)
    (h : Model.run V i = joint α x) (hs : ∀ j, ok j → Two U (x j) (y j) d) :
    Verified V U i α x y ok d := ⟨joint_bound V U i α x y h,hs⟩

def Responds (Z : Request → ℤ) (A C a : ℝ) (dual flip side : Bool)
    (W : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ)
    (hL : 240 ≤ (Fan.Request.input z).2.2.1)
    (hj : (Fan.Request.input z).2.2.2.2 ≤ (Fan.Request.input z).2.2.2.1)
    (θ' : Times A C a dual (Fan.Request.input z))
    (hk : population side z ≤ limit z) (he : slots z = 2^groupBits z)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z)) : Prop :=
  ∀ (t : ClockInput A C (Fan.Request.input z)) (ψ : DataInput (Fan.Request.input z))
    (b : Grid A a z) (v : PointAt z), v ∈ box b →
    Verified (placePreparation A C a dual side W z) (slice Z A C a dual side z)
      (startState A C a dual side z (view he b) hj t ψ)
      (fun i => actual a dual flip (Fan.Request.input z) hL hj ψ i)
      (branches A C a dual side z (view he b) θ' t)
      (image A C a dual side z ((by decide : 1 ≤ 240).trans hL) θ' t hk he b v)
      (fun i => (term A C a dual z θ' t i).clear side ((by decide : 1 ≤ 240).trans hL) H he v)
      (amount A C a dual z)

theorem each {θ' : Times A C a dual (Fan.Request.input z)}
    (hs : Sent A C a dual flip (Fan.Request.input z) hL hj (W (Fan.Request.input z)) θ')
    (hk : population side z ≤ limit z) (he : slots z = 2^groupBits z)
    (hZ : Request.valid Z) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (t : ClockInput A C (Fan.Request.input z)) (b : Grid A a z) (v : PointAt z) (hv : v ∈ box b)
    (h : 1 ≤ (Fan.Request.input z).2.2.1) (i : Branch a z)
    (hc : (term A C a dual z θ' t i).clear side h H he v) :
    Two (slice Z A C a dual side z) (branches A C a dual side z (view he b) θ' t i)
      (image A C a dual side z h θ' t hk he b v i) (amount A C a dual z) := by
  have hi : (term A C a dual z θ' t i).legal := ⟨hs.1,hs.2.1⟩
  exact run_slice hk hi hZ ha hA H hD h he b v hv hc

theorem responds
    (hs : Sent A C a dual flip (Fan.Request.input z) hL hj (W (Fan.Request.input z)) θ')
    (hk : population side z ≤ limit z) (he : slots z = 2^groupBits z)
    (hZ : Request.valid Z) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z)) :
    Responds Z A C a dual flip side W z hL hj θ' hk he H := by
  intro t ψ b v hv
  exact verify (placePreparation A C a dual side W z) (slice Z A C a dual side z)
      (startState A C a dual side z (view he b) hj t ψ)
      (fun i => actual a dual flip (Fan.Request.input z) hL hj ψ i)
      (branches A C a dual side z (view he b) θ' t)
      (image A C a dual side z ((by decide : 1 ≤ 240).trans hL) θ' t hk he b v)
      (fun i => (term A C a dual z θ' t i).clear side ((by decide : 1 ≤ 240).trans hL) H he v)
      (amount A C a dual z)
      (enter (z:=z) (W:=W) hs side (view he b) t ψ)
      (each (W:=W) (z:=z) hs hk he hZ ha hA H hD t b v hv ((by decide : 1 ≤ 240).trans hL))

end Packet
end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Machine
section

/-! Binary five-parameter generator with at most one preparation and
one unpreparation, and the actual chronological tensor calls in between. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.OriginalAlphabet.Interlock
open Model Control NandCompiler
open Tape (attach)
open ShuffleLift (slot slot_ket)
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open SmallEraseTM (parameters)
open DigitalPulse.Edge.Guard (Trace)
open PulseRoutePlace (transport_ket relabel run_relabel relabel_length transport_apply)
open scoped Classical
variable {s n t m p a u v g b r c k w : ℕ} {S M N G T U V R : ℕ → ℕ}

open Window (along shift shift_val shift_fast)
open RowMove (combine join_order)
variable {e : Equiv.Perm (Fin s)} {f : Bits r → Bits s}

open Retained (front)
variable {P Q : Bits r → Space s}

open Retained ClockLift
open GridPrinter.Request (Input)
open Port (span)
open Fan (Planes bytes)
variable {A C a : ℝ} {dual flip side : Bool} {x : Input}
variable {θ : Fin (Tape.index A C a dual x) → ℝ}

open Fan.Request
open ClockLift.Request (population population_fast capacity capacity_fast)
open Rack (localBits groupBits command block)
variable {z : ℕ}

open GridTensorCore (read read_at)
open Hot (rows)
open PulseRoute (Source)
variable {l : ℕ}

open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
open Device (gates)
variable {Z : Request → ℤ} {d : ℕ}

open Reassemble (Parts Board counts amplitude out reg dense lastLine)
open Unpack (plain table lower_bound)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open Request (labels alphabet)
open ClockLift.Loss (observed)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open scoped _root_.Matrix
variable {K : ℕ}

open SmallEraseTM (uniform_flat)
open Packet (Matrices)
variable {W : ∀ x, Circuit (Port.size A C a dual x)}

open Packet (Sent Responds Times)

def certified (Z : Request → ℤ) (A C a : ℝ) (dual flip side : Bool)
    (W : ∀ x, Circuit (Port.size A C a dual x)) (P : Polynomial ℕ) (z : ℕ) : Prop :=
  let x := Fan.Request.input z
  let n := Series.uses A C a dual z
  charged Z A C a dual side W z ∧
    ∀ (hk : x.1 ≤ limit z) (hl : x.2.1 ≤ limit z),
      (power countPower:ℝ) ≤ a → 0 < A → 1 ≤ x.2.2.2.1 →
      (x.2.2.2.1:ℝ) ≤ Real.exp (a*x.2.2.1) → ∀ hL : 240 ≤ x.2.2.1,
      RationalPair.library.constant ≤ x.2.2.1 → 80*(a+1)+1 ≤ (x.2.2.1:ℝ) →
      ∀ hj : x.2.2.2.2 ≤ x.2.2.2.1,
      n * (rank z)^2 ≤ limit z * (Series.totalPoly A C a dual).eval (Fan.Request.level z) ∧
      (W x).length + (dagger (W x)).length ≤ limit z * P.eval x.2.2.1 ∧
      ∃ θ : Times A C a dual x, Sent A C a dual flip x hL hj (W x) θ ∧
        ∀ (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
          (he : 2^(Fan.Request.exponent z) ≤ limit z),
          Responds Z A C a dual flip side W z hL hj θ (Rack.counted side z hk hl) (Rack.dense he) H

theorem machine (A C a : ℝ) (dual flip : Bool) :
    ∃ (Z : Request → ℤ) (P : Polynomial ℕ) (W : ∀ x, Circuit (Port.size A C a dual x)),
      Fast Z ∧ Request.valid Z ∧ Generation.Uniform GridPrinter.Request.parameters _ W ∧
      ∀ side : Bool,
        let S := fun x => Rack.rawSize A C a dual side (Series.issue x)
        let U := fun x => session Z A C a dual side W (Series.issue x)
        Fast S ∧ Generation.Uniform GridPrinter.Request.parameters S U ∧
        Generation.Uniform GridPrinter.Request.parameters S (fun x => dagger (U x)) ∧
        ∀ x : Input, certified Z A C a dual flip side W P (Series.issue x) := by
  obtain ⟨Z,hZ,hv⟩ := Request.coefficients
  obtain ⟨P,W,hW,hh⟩ := Fan.Request.at_input A C a dual flip
  refine ⟨Z,P,W,hZ,hv,hW,?_⟩
  intro side
  obtain ⟨hw,hu,hi⟩ := session_uniform side hZ hW
  refine ⟨hw.comp Series.issue_fast,Series.specialize hu,Series.specialize hi,?_⟩
  intro x
  let z := Series.issue x
  refine ⟨pricing Z A C a dual side W z,?_⟩
  intro hk hl ha hA hd hD hL hR ht hj
  obtain ⟨hf,hp⟩ := hh (Fan.Request.input z) (limit z) hk hl (Nat.succ_pos _) ha hd hD hL hR ht hj
  obtain ⟨θ,hθ⟩ := Packet.sent hf
  have hL' := Fan.Request.level_eq z ((by decide : 1 ≤ 240).trans hL)
  have hc : 240 ≤ Fan.Request.level z := hL.trans hL'.ge
  have hc' : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z) := by rw [hL']; exact hD
  refine ⟨Series.bill A C a dual z hc hd,hp,θ,hθ,?_⟩
  intro H he
  exact Packet.responds (z:=z) (W:=W) hθ (Rack.counted side z hk hl) (Rack.dense he) hv ha hA H hc'

end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Dynamic Branch
section

/-! Selection by a binary-computable bit with output-sensitive costs.
Only the selected branch receives the actual request. The other
generator runs on a fixed dummy parameter, so the cost charged to
the unselected list is independent of the current word lengths. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.Dynamic
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open Polynomial (X eval_X eval_add eval_C)
open scoped Classical
variable {n m p w k r c j : ℕ}
variable {S W N P R M : ℕ → ℕ}

theorem either {C D : ∀ i, Circuit (W i)}
    (hw : Fast W) (hC : Uniform parameters W C) (hD : Uniform parameters W D)
    {f : ℕ → Bool} (hf : Fast f) :
    Uniform parameters W (fun i => if f i then C i else D i) := by
  have hc := PulseAddress.guard_uniform hf hw hC
  have hd := PulseAddress.guard_uniform (PulseAddress.flip_fast hf) hw hD
  have e : (fun i => if f i then C i else D i) =
      (fun i => PulseAddress.guard f C i ++ PulseAddress.guard (fun x => !(f x)) D i) := by
    funext i
    unfold PulseAddress.guard
    cases h : f i <;> simp [h]
  rw [e]
  exact TMAdjoint.uniform_append hc hd

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Address
section

/-! The actual chronological address determines the word, Walsh
orientation, oscillator basis and imaginary phase. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.Dynamic
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open Polynomial (X eval_X eval_add eval_C)
open scoped Classical
variable {n m p w k r c j : ℕ}
variable {S W N P R M : ℕ → ℕ}

open Retained ClockLift
open Interlock (Computed passive passive_uniform fusedMap fused_fast room bank bank_fast)
open Fan.Request
open Rack (localBits groupBits command block)
open ClockLift.Request (population population_fast capacity capacity_fast)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open Device (gates)
open GridPrinter (fadd fmul)
open PulseRoutePlace (relabel run_relabel relabel_length)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual flip side : Bool} {z : ℕ} {Z : Request → ℤ}

def instruction (A C a : ℝ) (dual : Bool) (q : ℕ) :=
  Series.label A C a dual (Fan.Request.input q.unpair.1) q.unpair.2

def address (A C a : ℝ) (dual : Bool) (q : ℕ) :=
  Nat.pair (Tape.request (Fan.Request.input q.unpair.1)) (Series.readAt A C a dual q).val

theorem address_fast (A C a : ℝ) (dual : Bool) :
    Fast (address A C a dual) :=
  Hot.Actual.pair_nat (Tape.request_fast.comp (input_fast.comp TMPair.unpair.fst))
    (Series.read_fast A C a dual)

theorem instruction_fast (A C a : ℝ) (dual : Bool) : Fast (instruction A C a dual) := by
  have h := (Commands.mode_fast (Tape.outer A a) a dual).comp (address_fast A C a dual)
  simp only [address,Nat.unpair_pair] at h
  exact h

theorem switch_fast (A C a : ℝ) (dual : Bool) :
    Fast (fun q => Commands.switch (Tape.outer A a) a dual
      (Tape.request (Fan.Request.input q.unpair.1)) (Series.readAt A C a dual q).val) := by
  have h := (Commands.switch_fast (Tape.outer A a) a dual).comp (address_fast A C a dual)
  simp only [address,Nat.unpair_pair] at h
  exact h

theorem through {E : ∀ i, Equiv.Perm (Fin (S i))} {f : ℕ → ℕ}
    (h : Computed S E) (hf : Fast f) :
    Computed (fun z => S (f z)) (fun z => E (f z)) := by
  obtain ⟨hs,g,hg,h⟩ := h
  have hi := fast_id (α:=ℕ × ℕ)
  exact ⟨hs.comp hf,fun z => g (f z),hg.comp ((hf.comp hi.fst).pair hi.snd),fun z => h (f z)⟩

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Item
section

/-! An indexed physical pulse. Release the sorted rows before the next
choice of word or change of basis, retaining the actual command table. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.Dynamic
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open Polynomial (X eval_X eval_add eval_C)
open scoped Classical
variable {n m p w k r c j : ℕ}
variable {S W N P R M : ℕ → ℕ}

open Retained ClockLift
open Interlock (Computed passive passive_uniform fusedMap fused_fast room bank bank_fast)
open Fan.Request
open Rack (localBits groupBits command block)
open ClockLift.Request (population population_fast capacity capacity_fast)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open Device (gates)
open GridPrinter (fadd fmul)
open PulseRoutePlace (relabel run_relabel relabel_length)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual flip side : Bool} {z : ℕ} {Z : Request → ℤ}

def body (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool) (z i : ℕ) :
    Circuit (command A C a dual z + slots z * block A a side z) :=
  Series.step Z A C a dual side (passive A C a dual) z (trigger (gates A a z)) i

def sorted (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool) (z i : ℕ) :
    Circuit (Rack.rawSize A C a dual side z) :=
  Window.execute (population side z) (slots z) (groupBits z) (localBits z)
    (capacity z) (command A C a dual z) (block A a side z) (Rack.room A a side z)
    (body Z A C a dual side z i)

def collected (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool) (z i : ℕ) :
    Circuit (Rack.rawSize A C a dual side z) :=
  Unpack.shell (command A C a dual z) (population side z) (slots z) (groupBits z)
    (localBits z) ((capacity z)^2) (slots z*block A a side z) (sorted Z A C a dual side z i)

def item (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool) (z i : ℕ) :
    Circuit (Rack.rawSize A C a dual side z) :=
  relabel (fusedMap A C a dual side z) (collected Z A C a dual side z i)

theorem sorted_uniform (A C a : ℝ) (dual side : Bool) (hZ : Fast Z) :
    Uniform parameters _ (indexed (sorted Z A C a dual side)) := by
  have hi := TMPair.unpair.fst
  have hf := uniform_trigger (Device.printed A a)
  have hu : Uniform parameters _ (indexed (body Z A C a dual side)) :=
    Series.printed (F:=fun z => trigger (gates A a z)) side hZ (Rack.workspace_fast A a)
      (passive_uniform A C a dual) hf
  exact (Window.compiler ((population_fast side).comp hi) (slots_fast.comp hi)
    (Rack.group_fast.comp hi) (Rack.local_fast.comp hi) (capacity_fast.comp hi)
    ((Rack.command_fast A C a dual).comp hi) ((Rack.block_fast hZ A a side).comp hi)
    (fun z => Rack.room A a side z.unpair.1) hu).2.1

theorem item_uniform (A C a : ℝ) (dual side : Bool) (hZ : Fast Z) :
    Uniform parameters _ (indexed (item Z A C a dual side)) := by
  have hi := TMPair.unpair.fst
  have hb : Fast (fun z => (capacity z)^2) := by
    simp only [sq]
    exact fmul capacity_fast capacity_fast
  have hu : Uniform parameters _ (indexed (collected Z A C a dual side)) :=
    (Unpack.shell_uniform ((Rack.command_fast A C a dual).comp hi)
      ((population_fast side).comp hi) (slots_fast.comp hi)
      (Rack.group_fast.comp hi) (Rack.local_fast.comp hi) (hb.comp hi)
      ((fmul slots_fast (Rack.block_fast hZ A a side)).comp hi)
      (fun z => slots_pos z.unpair.1) (sorted_uniform A C a dual side hZ)).2.1
  exact (through (fused_fast hZ A C a dual side) hi).generated hu

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Select
section

/-! Bring both words to a common register width. The actual indexed
instruction determines which of the two printed lists is executed. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.Dynamic
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open Polynomial (X eval_X eval_add eval_C)
open scoped Classical
variable {n m p w k r c j : ℕ}
variable {S W N P R M : ℕ → ℕ}

open Retained ClockLift
open Interlock (Computed passive passive_uniform fusedMap fused_fast room bank bank_fast)
open Fan.Request
open Rack (localBits groupBits command block)
open ClockLift.Request (population population_fast capacity capacity_fast)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open Device (gates)
open GridPrinter (fadd fmul)
open PulseRoutePlace (relabel run_relabel relabel_length)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual flip side : Bool} {z : ℕ} {Z : Request → ℤ}

open PulseGrid (extendCircuit extend_length extend_action)
open ClockLift.Request (labels alphabet)
variable {i t : ℕ}

def scratch (A a : ℝ) (z : ℕ) := bank A a false z + bank A a true z
def tape (A C a : ℝ) (dual : Bool) (z : ℕ) := command A C a dual z + scratch A a z

theorem scratch_fast (hZ : Fast Z) (A a : ℝ) : Fast (scratch A a) :=
  fadd (bank_fast hZ A a false) (bank_fast hZ A a true)

theorem tape_fast (hZ : Fast Z) (A C a : ℝ) (dual : Bool) : Fast (tape A C a dual) :=
  fadd (Rack.command_fast A C a dual) (scratch_fast hZ A a)

theorem fits (A C a : ℝ) (dual side : Bool) (z : ℕ) :
    Rack.rawSize A C a dual side z ≤ tape A C a dual z := by
  have h : bank A a side z ≤ scratch A a z := by
    cases side
    · exact Nat.le_add_right _ _
    exact Nat.le_add_left _ _
  exact Nat.add_le_add_left h _

theorem widen {F : ∀ i, Circuit (N i)} (hm : Fast M)
    (he : ∀ i, N i ≤ M i) (hF : Uniform parameters N F) :
    Uniform parameters M (fun i => extendCircuit (he i) (F i)) :=
  Rewire.uniform hF (fun i => (Control.flat (N i) (M i-N i)).trans
      (finCongr (Nat.add_sub_of_le (he i)))) id (SmallUniform.binary_k F)
    _ hm (fun _ => rfl) (fun _ i => i) (fast_id (α:=ℕ × ℕ)).snd (fun _ _ => rfl)

def target (A C a : ℝ) (dual : Bool) (z i : ℕ) :=
  (Series.label A C a dual (Fan.Request.input z) i).1

def onSide (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool) (z i : ℕ) :
    Circuit (tape A C a dual z) :=
  extendCircuit (fits A C a dual side z) (item Z A C a dual side z i)

def pick (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z i : ℕ) :
    Circuit (tape A C a dual z) :=
  onSide Z A C a dual (target A C a dual z i) z i

theorem onSide_uniform (hZ : Fast Z) (A C a : ℝ) (dual side : Bool) :
    Uniform parameters _ (indexed (onSide Z A C a dual side)) :=
  widen ((tape_fast hZ A C a dual).comp TMPair.unpair.fst)
    (fun z => fits A C a dual side z.unpair.1) (item_uniform A C a dual side hZ)

theorem pick_uniform (hZ : Fast Z) (A C a : ℝ) (dual : Bool) :
    Uniform parameters _ (indexed (pick Z A C a dual)) := by
  have e : indexed (pick Z A C a dual) =
      (fun z => if (instruction A C a dual z).1 then indexed (onSide Z A C a dual true) z
        else indexed (onSide Z A C a dual false) z) := by
    funext z
    change onSide Z A C a dual (instruction A C a dual z).1 z.unpair.1 z.unpair.2 = _
    cases (instruction A C a dual z).1 <;> rfl
  rw [e]
  exact either ((tape_fast hZ A C a dual).comp TMPair.unpair.fst)
    (onSide_uniform hZ A C a dual true) (onSide_uniform hZ A C a dual false)
    (instruction_fast A C a dual).fst

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Single
section

/-! Numerical law for the selected instant, with a freshly chosen
matrix register, word, and legitimate observation. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.Dynamic
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open Polynomial (X eval_X eval_add eval_C)
open scoped Classical
variable {n m p w k r c j : ℕ}
variable {S W N P R M : ℕ → ℕ}

open Retained ClockLift
open Interlock (Computed passive passive_uniform fusedMap fused_fast room bank bank_fast)
open Fan.Request
open Rack (localBits groupBits command block)
open ClockLift.Request (population population_fast capacity capacity_fast)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open Device (gates)
open GridPrinter (fadd fmul)
open PulseRoutePlace (relabel run_relabel relabel_length)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual flip side : Bool} {z : ℕ} {Z : Request → ℤ}

open PulseGrid (extendCircuit extend_length extend_action)
open ClockLift.Request (labels alphabet)
variable {i t : ℕ}

open Interlock (Packet Same Located atWord order)
open Interlock.Packet (view Grid Matrices Two PointAt Last Distance normalized_result)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
variable {q : Packet A C a dual (Fan.Request.input z)}

theorem one_range (U : Circuit n) : ((List.range 1).flatMap (fun _ => U)) = U := by simp

theorem timed (i : ℕ) (side : Bool) (hq : q.legal)
    (hZ : Request.valid Z) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z)) :
    Series.bound (Commands.size A C a dual (Fan.Request.input z))
      (Tape.index A C a dual (Fan.Request.input z))
      (slots z) (limit z) (labels side z) (alphabet z) (rank z) (capacity z)
      (Request.rounds z) (depth A a z) (Rack.workspace A a z)
      (body Z A C a dual side z i) (q.rawState (q.word side))
      dual (fun _ => Series.label A C a dual (Fan.Request.input z) i) (fun _ => q.tag i)
      1 (Request.groups z) (Request.room z H.1)
      (Request.error A a z) := by
  obtain ⟨h,hw⟩ := Request.calibrate hZ ha hA z H hD (gates A a z) (Device.solved ha hA z H.1)
  let _ : NeZero (rank z) := ⟨(Request.positive_rank z).ne'⟩
  let F := trigger (gates A a z)
  have hu := Series.latched Z (limit z) (labels side z) (alphabet z) (rank z)
    (capacity z) (Request.rounds z) (slots_pos z) hq.2 hq.1 q.time
    (Interlock.recorded A C a dual (Fan.Request.input z) q.times q.time (q.keyed (q.word side)))
    (Series.atTime A C a dual (Fan.Request.input z) i) F
  have hp := Series.propagate (h:=h) (U:=fun _ => body Z A C a dual side z i)
    (X:=q.rawState (q.word side)) (dual:=dual)
    (y:=fun _ => Series.label A C a dual (Fan.Request.input z) i) (t:=fun _ => q.tag i)
    hw (Real.exp_pos _).le (fun _ => hu) 1
  erw [one_range (body Z A C a dual side z i)] at hp
  exact hp

theorem addressed (i : ℕ) (starting : population side z ≤ limit z) (hq : q.legal)
    (hZ : Request.valid Z) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (e : slots z = 2^groupBits z) :
    Reassemble.holds (d₀:=Commands.size A C a dual (Fan.Request.input z))
      (n₀:=Tape.index A C a dual (Fan.Request.input z)) (c:=depth A a z)
      (u:=alphabet z) (j:=Request.rounds z) (N:=Rack.workspace A a z)
      (w:=localBits z) starting (Request.room z H.1) e
      (collected Z A C a dual side z i) (q.rawState (q.word side))
      dual (fun _ => Series.label A C a dual (Fan.Request.input z) i) (fun _ => q.tag i)
      1 (Request.error A a z) :=
  Reassemble.from_clock (d₀:=Commands.size A C a dual (Fan.Request.input z))
    (n₀:=Tape.index A C a dual (Fan.Request.input z)) (c:=depth A a z)
    (j:=Request.rounds z) (N:=Rack.workspace A a z) (w:=localBits z)
    starting (Rack.letters z) (Request.room z H.1) e
    (body Z A C a dual side z i)
    (q.rawState (q.word side)) (timed i side hq hZ ha hA H hD)

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Price
section

/-! Both branches count the same number of tensor calls. No price
for running the unselected side enters the binary request. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.Dynamic
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open Polynomial (X eval_X eval_add eval_C)
open scoped Classical
variable {n m p w k r c j : ℕ}
variable {S W N P R M : ℕ → ℕ}

open Retained ClockLift
open Interlock (Computed passive passive_uniform fusedMap fused_fast room bank bank_fast)
open Fan.Request
open Rack (localBits groupBits command block)
open ClockLift.Request (population population_fast capacity capacity_fast)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open Device (gates)
open GridPrinter (fadd fmul)
open PulseRoutePlace (relabel run_relabel relabel_length)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual flip side : Bool} {z : ℕ} {Z : Request → ℤ}

open PulseGrid (extendCircuit extend_length extend_action)
open ClockLift.Request (labels alphabet)
variable {i t : ℕ}

theorem body_calls (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool) (z i : ℕ) :
    Trace (trigger (gates A a z)) (body Z A C a dual side z i) (slots z * Request.rounds z) :=
  Cell.calls Z (Request.base A C a dual z) (slots z) (limit z) (labels side z) (alphabet z)
    (rank z) (capacity z) (Request.rounds z) (depth A a z)
    (Series.feed A C a dual (passive A C a dual) z i) (trigger (gates A a z))

theorem item_calls (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool) (z i : ℕ) :
    Trace (trigger (gates A a z)) (item Z A C a dual side z i) (slots z * Request.rounds z) := by
  have hs := Window.trace (groupBits z) (Rack.room A a side z) (body_calls Z A C a dual side z i)
  have hc := Unpack.shell_trace (s:=command A C a dual z) (k:=population side z)
    (m:=slots z) (p:=groupBits z) (w:=localBits z) (B:=(capacity z)^2)
    (n:=slots z * block A a side z) hs
  exact Trace.permute _ hc

theorem pick_calls (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z i : ℕ) :
    Trace (trigger (gates A a z)) (pick Z A C a dual z i) (slots z * Request.rounds z) :=
  Trace.atWires _ (item_calls Z A C a dual (target A C a dual z i) z i)

theorem shell_length {s B : ℕ} (U : Circuit (s+Unpack.bank k m p w B n)) :
    U.length ≤ (Unpack.shell s k m p w B n U).length := by
  rw [Unpack.shell,List.length_append,List.length_append,Unpack.price]
  omega

theorem minimum (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool) (z i : ℕ) :
    1 ≤ (onSide Z A C a dual side z i).length := by
  have hs : (sorted Z A C a dual side z i).length =
      2*(GroupFlat.circuit (population side z) (slots z) (groupBits z) (localBits z)
        ((capacity z)^2)).length + (body Z A C a dual side z i).length :=
    Window.count_gates (groupBits z) (Rack.room A a side z) _
  have h : 1 ≤ (body Z A C a dual side z i).length :=
    Series.lower Z A C a dual side (passive A C a dual) z (trigger (gates A a z)) i
  have ht : 1 ≤ (sorted Z A C a dual side z i).length := by rw [hs]; omega
  erw [onSide,extend_length,item,relabel_length]
  exact ht.trans (shell_length (s:=command A C a dual z) (k:=population side z)
    (m:=slots z) (p:=groupBits z) (w:=localBits z) (B:=(capacity z)^2)
    (n:=slots z * block A a side z) _)

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Slice
section

/-! Transfer the one-instant estimate to the shared endpoint data. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.Dynamic
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open Polynomial (X eval_X eval_add eval_C)
open scoped Classical
variable {n m p w k r c j : ℕ}
variable {S W N P R M : ℕ → ℕ}

open Retained ClockLift
open Interlock (Computed passive passive_uniform fusedMap fused_fast room bank bank_fast)
open Fan.Request
open Rack (localBits groupBits command block)
open ClockLift.Request (population population_fast capacity capacity_fast)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open Device (gates)
open GridPrinter (fadd fmul)
open PulseRoutePlace (relabel run_relabel relabel_length)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual flip side : Bool} {z : ℕ} {Z : Request → ℤ}

open PulseGrid (extendCircuit extend_length extend_action)
open ClockLift.Request (labels alphabet)
variable {i t : ℕ}

open Interlock (Packet Same Located atWord order)
open Interlock.Packet (view Grid Matrices Two PointAt Last Distance normalized_result)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
variable {q : Packet A C a dual (Fan.Request.input z)}

open Reassemble (lastLine)
def outcome (i : ℕ) (q : Packet A C a dual (Fan.Request.input z)) (side : Bool)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (hk : population side z ≤ limit z)
    (he : slots z = 2^groupBits z) (v : Point (2^groupBits z) (2^localBits z)) :
    Last A a side z :=
  lastLine (capacity z) (depth A a z) hk he (Interlock.payload side z hL q.data) dual
    (fun _ => Series.label A C a dual (Fan.Request.input z) i) (fun _ => q.tag i) v
    1

def legalAt (i : ℕ) (q : Packet A C a dual (Fan.Request.input z)) (side : Bool)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (he : slots z = 2^groupBits z) (v : Point (2^groupBits z) (2^localBits z)) :=
  Reassemble.valid (w:=localBits z) (Request.room z H.1) he (Interlock.payload side z hL q.data)
    (depth A a z) (Request.rounds z) 1
    dual (fun _ => Series.label A C a dual (Fan.Request.input z) i) (fun _ => q.tag i) v

theorem price (i : ℕ) (hk : population side z ≤ limit z) (hq : q.legal)
    (hZ : Request.valid Z) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (b : Grid A a z) (v : Point (2^groupBits z) (2^localBits z)) (hv : v ∈ box b)
    (hc : legalAt i q side hL H he v) :
    Distance (collected Z A C a dual side z i)
      (q.into side hL (view (A:=A) (a:=a) he b))
      (q.fromRows side hL (view (A:=A) (a:=a) he b) he (outcome i q side hL hk he v)) ≤
      ((1:ℕ):ℝ)*(slots z * Request.error A a z) := by
  exact normalized_result (d₀:=Commands.size A C a dual (Fan.Request.input z))
    (n₀:=Tape.index A C a dual (Fan.Request.input z)) (c:=depth A a z) (w:=localBits z)
    (j:=Request.rounds z) (N:=Rack.workspace A a z) (u:=alphabet z)
    (addressed i hk hq hZ ha hA H hD he) (Interlock.payload side z hL q.data)
    b v hv hc (q.unit_erased side (view (A:=A) (a:=a) he b) hL)

theorem identity (i : ℕ) (Z : Request → ℤ) (q : Packet A C a dual (Fan.Request.input z))
    (side : Bool) (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (b : Matrices A a z) (he : slots z = 2^groupBits z) (y : Last A a side z) :
    Same (collected Z A C a dual side z i)
      (item Z A C a dual side z i) (q.initial side b) (q.output side b hL he y)
      (q.into side hL b) (q.fromRows side hL b he y) := by
  have h : Located (atWord A C side z) (Interlock.order A C a dual z)
      (q.write side b) (fun i : Bits (Unpack.raw (population side z) (groupBits z) (localBits z)) =>
        Packet.inlet A C a dual z b (q.rawState (Interlock.patch (Interlock.beginAt side z) q.data i))) :=
    q.placed side hL b
  exact Located.aligned (k:=population side z) (p:=groupBits z) (w:=localBits z)
    (P:=q.write side b) h (capacity z) (block A a side z) he (Interlock.payload side z hL q.data) y
    (collected Z A C a dual side z i) (q.initial side b) (q.uncut side b hL)

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Shared
section

/-! Both choices begin at exactly the same command, word, and grid
register. There is only one physical workspace throughout the list. -/

set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.Dynamic
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open Polynomial (X eval_X eval_add eval_C)
open scoped Classical
variable {n m p w k r c j : ℕ}
variable {S W N P R M : ℕ → ℕ}

open Retained ClockLift
open Interlock (Computed passive passive_uniform fusedMap fused_fast room bank bank_fast)
open Fan.Request
open Rack (localBits groupBits command block)
open ClockLift.Request (population population_fast capacity capacity_fast)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open Device (gates)
open GridPrinter (fadd fmul)
open PulseRoutePlace (relabel run_relabel relabel_length)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual flip side : Bool} {z : ℕ} {Z : Request → ℤ}

open PulseGrid (extendCircuit extend_length extend_action)
open ClockLift.Request (labels alphabet)
variable {i t : ℕ}

open Interlock (Packet Same Located atWord order)
open Interlock.Packet (view Grid Matrices Two PointAt Last Distance normalized_result)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
variable {q : Packet A C a dual (Fan.Request.input z)}

open NandCompiler (ket zeros)
open Tape (attach)

theorem blank (x : Space n) (k : ℕ) :
    attach x (ket (zeros k)) = ReachPad (Nat.le_add_right n k) x := by
  rw [ReachPad_add]
  apply (split (front n k)).injective
  apply PiLp.ext
  intro b
  rw [Tape.attach_at,Tape.clean_at]

theorem grow (x : Space n) (h : n+k ≤ n+m) :
    ReachPad h (attach x (ket (zeros k))) = attach x (ket (zeros m)) := by
  rw [blank,blank,ReachPad_comp]

theorem longer (h : k ≤ n) {U : Circuit k} {x y : Space k} {ε : ℝ} (hu : Two U x y ε) :
    Two (extendCircuit h U) (ReachPad h x) (ReachPad h y) ε := by
  have hi : ‖Model.run (extendCircuit h U) (ReachPad h x)-ReachPad h y‖ ≤ ε := by
    rw [extend_action,← map_sub,LinearIsometry.norm_map]
    exact hu.1
  exact ⟨hi,(Interlock.opposite _ _ _).trans_le hi⟩

def state (q : Packet A C a dual (Fan.Request.input z)) (b : Matrices A a z) :
    Space (tape A C a dual z) :=
  attach (q.shown b q.data) (ket (zeros (scratch A a z)))

def Extends (h : k ≤ n) (x : Space k) (y : Space n) : Prop := ReachPad h x = y

theorem longer_at (h : k ≤ n) {U : Circuit k} {x y : Space k} {ε : ℝ} (hu : Two U x y ε)
    (i : Space n) (hi : Extends h x i) : Two (extendCircuit h U) i (ReachPad h y) ε := by
  rw [← show ReachPad h x = i from hi]
  exact longer h hu

theorem grows (x : Space n) (h : n+k ≤ n+m) :
    Extends h (attach x (ket (zeros k))) (attach x (ket (zeros m))) := grow x h

theorem same (q : Packet A C a dual (Fan.Request.input z)) (side : Bool) (b : Matrices A a z) :
    Extends (fits A C a dual side z) (q.initial side b) (state q b) := by
  exact grows (n:=command A C a dual z) (k:=bank A a side z) (m:=scratch A a z)
    (q.shown b q.data) (fits A C a dual side z)

def finalState (i : ℕ) (q : Packet A C a dual (Fan.Request.input z)) (side : Bool)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (hk : population side z ≤ limit z) (b : Grid A a z) (v : PointAt z) :
    Space (tape A C a dual z) :=
  ReachPad (fits A C a dual side z) (q.output side (view he b) hL he (outcome i q side hL hk he v))

theorem onSide_works (i : ℕ) (hk : population side z ≤ limit z) (hq : q.legal)
    (hZ : Request.valid Z) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (b : Grid A a z) (v : PointAt z) (hv : v ∈ box b)
    (hc : legalAt i q side hL H he v) :
    Two (onSide Z A C a dual side z i) (state q (view he b))
      (finalState i q side hL he hk b v) (((1:ℕ):ℝ)*(slots z*Request.error A a z)) := by
  have hi := identity i Z q side hL (view he b) he (outcome i q side hL hk he v)
  have hu := Packet.both hi (price i hk hq hZ ha hA H hD hL he b v hv hc)
  exact longer_at (fits A C a dual side z) hu (state q (view he b)) (same q side (view he b))

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Walsh
section

/-! Real Walsh rotation on the raw data already present in the
selected physical packet. No selected letter is supplied externally. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.Dynamic
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open Polynomial (X eval_X eval_add eval_C)
open scoped Classical
variable {n m p w k r c j : ℕ}
variable {S W N P R M : ℕ → ℕ}

open Retained ClockLift
open Interlock (Computed passive passive_uniform fusedMap fused_fast room bank bank_fast)
open Fan.Request
open Rack (localBits groupBits command block)
open ClockLift.Request (population population_fast capacity capacity_fast)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open Device (gates)
open GridPrinter (fadd fmul)
open PulseRoutePlace (relabel run_relabel relabel_length)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual flip side : Bool} {z : ℕ} {Z : Request → ℤ}

open PulseGrid (extendCircuit extend_length extend_action)
open ClockLift.Request (labels alphabet)
variable {i t : ℕ}

open Interlock (Packet Same Located atWord order)
open Interlock.Packet (view Grid Matrices Two PointAt Last Distance normalized_result)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
variable {q : Packet A C a dual (Fan.Request.input z)}

open NandCompiler (ket zeros)
open Tape (attach)
open Interlock (joinMap joinMap_eq entered replaced raw beginAt raw_fast at_fast)
open PulseCompact (beside)
open PulseRoute (Source)
open Unpack (plain)
open HighestWeight (powerMatrix)
variable {s : ℕ}

def walshTurn (e : Equiv.Perm (Fin s)) (t : ℕ) (h : Unpack.raw k p w ≤ n) (a : Bool) :=
  PulseRoutePlace.relabel (joinMap t h e) (beside s (extendCircuit h (DigitalPulse.Edge.Dispatch.Ma.gates k p w a)))

theorem turn_count (e : Equiv.Perm (Fin s)) (t : ℕ) (h : Unpack.raw k p w ≤ n) (a : Bool) :
    (walshTurn e t h a).length = k*(if a then p else 1) := by
  rw [walshTurn,relabel_length,beside,Control.place_length,extend_length,DigitalPulse.Edge.Dispatch.Ma.count]

theorem action (e : Equiv.Perm (Fin s)) (t : ℕ) (h : Unpack.raw k p w ≤ n)
    {P Q : Bits (Unpack.raw k p w) → Space s} (hf : Located t e P Q)
    (dual : Bool) (y : PulseChoice) (x : Source p w k) :
    Model.run (walshTurn e t h y.2.1) (entered n P (plain x)) =
      replaced n P (fun u => powerMatrix k (chosen (2^w) ⟨p,rfl⟩ dual y).change.val u x) plain := by
  let α : Source p w k → ℂ := fun u =>
    powerMatrix k (chosen (2^w) ⟨p,rfl⟩ dual y).change.val u x
  have hi : PulseRoutePlace.transport (joinMap t h e)
      (attach (Q (zeros _)) (ReachPad h (ket (plain x)))) = entered n P (plain x) := by
    rw [joinMap_eq hf.1]
    exact hf.out h _
  rw [← hi,walshTurn,run_relabel,Bridge.last,extend_action,DigitalPulse.Edge.Dispatch.Ma.apply_ket dual y]
  exact hf.output h α plain

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Walsh TM
section

/-! The Walsh orientation is read from the chronological request.
The chosen branch preserves the common tape layout. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 9700
noncomputable section
namespace FourierSchur.OriginalAlphabet.Dynamic
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open Polynomial (X eval_X eval_add eval_C)
open scoped Classical
variable {n m p w k r c j : ℕ}
variable {S W N P R M : ℕ → ℕ}

open Retained ClockLift
open Interlock (Computed passive passive_uniform fusedMap fused_fast room bank bank_fast)
open Fan.Request
open Rack (localBits groupBits command block)
open ClockLift.Request (population population_fast capacity capacity_fast)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open Device (gates)
open GridPrinter (fadd fmul)
open PulseRoutePlace (relabel run_relabel relabel_length)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual flip side : Bool} {z : ℕ} {Z : Request → ℤ}

open PulseGrid (extendCircuit extend_length extend_action)
open ClockLift.Request (labels alphabet)
variable {i t : ℕ}

open Interlock (Packet Same Located atWord order)
open Interlock.Packet (view Grid Matrices Two PointAt Last Distance normalized_result)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
variable {q : Packet A C a dual (Fan.Request.input z)}

open NandCompiler (ket zeros)
open Tape (attach)
open Interlock (joinMap joinMap_eq entered replaced raw beginAt raw_fast at_fast)
open PulseCompact (beside)
open PulseRoute (Source)
open Unpack (plain)
open HighestWeight (powerMatrix)
variable {s : ℕ}

theorem space (A a : ℝ) (side : Bool) (z : ℕ) :
    Unpack.raw (population side z) (groupBits z) (localBits z) ≤ scratch A a z := by
  apply (room A a side z).trans
  cases side
  · exact Nat.le_add_right _ _
  exact Nat.le_add_left _ _

def rotate (A C a : ℝ) (dual side : Bool) (z i : ℕ) : Circuit (tape A C a dual z) :=
  walshTurn (Interlock.order A C a dual z) (atWord A C side z) (space A a side z)
    (Series.label A C a dual (Fan.Request.input z) i).2.1

def orient (A C a : ℝ) (dual : Bool) (z i : ℕ) : Circuit (tape A C a dual z) :=
  rotate A C a dual (target A C a dual z i) z i

theorem generated {B T : ℕ → ℕ} {E : ∀ i, Equiv.Perm (Fin (S i))} {F : ℕ → Bool}
    (he : Computed S E) (ht : Fast T) (hk : Fast B) (hp : Fast P) (hw : Fast W)
    (hn : Fast N) (hf : Fast F) (h : ∀ i, Unpack.raw (B i) (P i) (W i) ≤ N i) :
    Uniform parameters _ (fun z => walshTurn (E z) (T z) (h z) (F z)) := by
  have hu := DigitalPulse.Edge.Dispatch.Ma.Print.uniform hk hp hw hf
  have hx := widen hn h hu
  have hh := RowMove.beside_uniform he.1 hn hx
  have hr : Fast (fun i => Unpack.raw (B i) (P i) (W i)) :=
    fmul hk (fadd (fadd hp hw) (fast_const 1))
  exact (he.grow ht hr hn h).generated hh

theorem rotate_uniform (hZ : Fast Z) (A C a : ℝ) (dual side : Bool) :
    Uniform parameters _ (indexed (rotate A C a dual side)) := by
  have hi := TMPair.unpair.fst
  have hg := generated (F:=fun z => (instruction A C a dual z).2.1) (through (Interlock.order_fast A C a dual) hi)
    ((at_fast A C side).comp hi) ((population_fast side).comp hi) (Rack.group_fast.comp hi)
    (Rack.local_fast.comp hi) ((scratch_fast hZ A a).comp hi)
    (instruction_fast A C a dual).snd.fst (fun z => space A a side z.unpair.1)
  unfold instruction at hg
  unfold indexed rotate
  exact hg

theorem orient_uniform (hZ : Fast Z) (A C a : ℝ) (dual : Bool) :
    Uniform parameters _ (indexed (orient A C a dual)) := by
  have e : indexed (orient A C a dual) =
      (fun z => if (instruction A C a dual z).1 then indexed (rotate A C a dual true) z
        else indexed (rotate A C a dual false) z) := by
    funext z
    change rotate A C a dual (instruction A C a dual z).1 z.unpair.1 z.unpair.2 = _
    cases (instruction A C a dual z).1 <;> rfl
  rw [e]
  exact either ((tape_fast hZ A C a dual).comp TMPair.unpair.fst)
    (rotate_uniform hZ A C a dual true) (rotate_uniform hZ A C a dual false)
    (instruction_fast A C a dual).fst

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Chain
section

/-! Chronological left/right selection and real letter-basis changes,
using the same measured register width and one retained endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.Dynamic
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open Polynomial (X eval_X eval_add eval_C)
open scoped Classical
variable {n m p w k r c j : ℕ}
variable {S W N P R M : ℕ → ℕ}

open Retained ClockLift
open Interlock (Computed passive passive_uniform fusedMap fused_fast room bank bank_fast)
open Fan.Request
open Rack (localBits groupBits command block)
open ClockLift.Request (population population_fast capacity capacity_fast)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open Device (gates)
open GridPrinter (fadd fmul)
open PulseRoutePlace (relabel run_relabel relabel_length)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual flip side : Bool} {z : ℕ} {Z : Request → ℤ}

open PulseGrid (extendCircuit extend_length extend_action)
open ClockLift.Request (labels alphabet)
variable {i t : ℕ}

open Interlock (Packet Same Located atWord order)
open Interlock.Packet (view Grid Matrices Two PointAt Last Distance normalized_result)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
variable {q : Packet A C a dual (Fan.Request.input z)}

open NandCompiler (ket zeros)
open Tape (attach)
open Interlock (joinMap joinMap_eq entered replaced raw beginAt raw_fast at_fast)
open PulseCompact (beside)
open PulseRoute (Source)
open Unpack (plain)
open HighestWeight (powerMatrix)
variable {s : ℕ}

def pulse (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z i : ℕ) : Circuit (tape A C a dual z) :=
  Interlock.close (orient A C a dual z i) (pick Z A C a dual z i)

theorem pulse_uniform (hZ : Fast Z) (A C a : ℝ) (dual : Bool) :
    Uniform parameters _ (indexed (pulse Z A C a dual)) := by
  have hs := orient_uniform hZ A C a dual
  have hu := pick_uniform hZ A C a dual
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hs hu) (TMAdjoint.uniform_dagger hs)

theorem pulse_calls (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z i : ℕ) :
    Trace (trigger (gates A a z)) (pulse Z A C a dual z i) (slots z * Request.rounds z) :=
  Interlock.marked _ (pick_calls Z A C a dual z i)

theorem pulse_length (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z i : ℕ) :
    1 ≤ (pulse Z A C a dual z i).length := by
  have hu : 1 ≤ (pick Z A C a dual z i).length :=
    minimum Z A C a dual (target A C a dual z i) z i
  rw [pulse,Interlock.close,List.length_append,List.length_append]
  exact hu.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

def sequence (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  (List.range (Series.steps A C a dual z)).flatMap (pulse Z A C a dual z)

theorem sequence_uniform (hZ : Fast Z) (A C a : ℝ) (dual : Bool) :
    Uniform parameters _ (sequence Z A C a dual) :=
  uniform_range (pulse Z A C a dual) (tape_fast hZ A C a dual)
    (Series.steps_fast A C a dual)
    (fun z => Series.expand_length _ _ (pulse_length Z A C a dual z))
    (pulse_uniform hZ A C a dual)

theorem sequence_calls (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z : ℕ) :
    Trace (trigger (gates A a z)) (sequence Z A C a dual z) (Series.uses A C a dual z) :=
  Series.trace_range (D:=pulse Z A C a dual z) (pulse_calls Z A C a dual z) _

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Rotate
section

/-! Entry formula on the prepared, unmeasured word. The opposite
word, both command tables, the seed and the sample registers stay fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.Dynamic
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open Polynomial (X eval_X eval_add eval_C)
open scoped Classical
variable {n m p w k r c j : ℕ}
variable {S W N P R M : ℕ → ℕ}

open Retained ClockLift
open Interlock (Computed passive passive_uniform fusedMap fused_fast room bank bank_fast)
open Fan.Request
open Rack (localBits groupBits command block)
open ClockLift.Request (population population_fast capacity capacity_fast)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open Device (gates)
open GridPrinter (fadd fmul)
open PulseRoutePlace (relabel run_relabel relabel_length)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual flip side : Bool} {z : ℕ} {Z : Request → ℤ}

open PulseGrid (extendCircuit extend_length extend_action)
open ClockLift.Request (labels alphabet)
variable {i t : ℕ}

open Interlock (Packet Same Located atWord order)
open Interlock.Packet (view Grid Matrices Two PointAt Last Distance normalized_result)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
variable {q : Packet A C a dual (Fan.Request.input z)}

open NandCompiler (ket zeros)
open Tape (attach)
open Interlock (joinMap joinMap_eq entered replaced raw beginAt raw_fast at_fast)
open PulseCompact (beside)
open PulseRoute (Source)
open Unpack (plain)
open HighestWeight (powerMatrix)
variable {s : ℕ}

abbrev Letters (side : Bool) (z : ℕ) := Source (groupBits z) (localBits z) (population side z)

def changeWord (q : Packet A C a dual (Fan.Request.input z)) (side : Bool)
    (u : Letters side z) : Packet A C a dual (Fan.Request.input z) :=
  (q.times,q.time,q.seed,Interlock.patch (beginAt side z) q.data (plain u))

theorem lawful (hq : q.legal) (side : Bool) (u : Letters side z) :
    (changeWord q side u).legal := hq

def coefficient (q : Packet A C a dual (Fan.Request.input z)) (side : Bool)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (i : ℕ) (u : Letters side z) :=
  powerMatrix (population side z)
    (chosen (g:=2^groupBits z) (2^localBits z) ⟨groupBits z,rfl⟩ dual
      (Series.label A C a dual (Fan.Request.input z) i)).change.val
    u (Interlock.payload side z hL q.data)

theorem packed (q : Packet A C a dual (Fan.Request.input z)) (side : Bool)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (b : Matrices A a z) :
    entered (scratch A a z) (q.write side b) (plain (Interlock.payload side z hL q.data)) =
      state q b := by
  unfold entered Packet.write state
  erw [Interlock.returned]
  rfl

theorem action_at (e : Equiv.Perm (Fin s)) (t : ℕ) (h : Unpack.raw k p w ≤ n)
    {P Q : Bits (Unpack.raw k p w) → Space s} (hf : Located t e P Q)
    (dual : Bool) (y : PulseChoice) (x : Source p w k)
    (v : Space (s+n)) (hv : entered n P (plain x) = v) :
    Model.run (walshTurn e t h y.2.1) v =
      Interlock.joint (fun u => powerMatrix k (chosen (2^w) ⟨p,rfl⟩ dual y).change.val u x)
        (fun u => entered n P (plain u)) := by
  subst v
  exact action e t h hf dual y x

theorem rotate_run (q : Packet A C a dual (Fan.Request.input z)) (side : Bool)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (b : Matrices A a z) (i : ℕ) :
    Model.run (rotate A C a dual side z i) (state q b) =
      Interlock.joint (coefficient q side hL i) (fun u => state (changeWord q side u) b) := by
  exact action_at (Interlock.order A C a dual z) (atWord A C side z) (space A a side z)
    (P:=q.write side b) (q.placed side hL b) dual (Series.label A C a dual (Fan.Request.input z) i)
    (Interlock.payload side z hL q.data)
    (state q b) (packed q side hL b)

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Result
section

/-! A single actual gate list effects the coherent Walsh change,
sorted evolution, inverse scatter and inverse change of basis. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.Dynamic
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open Polynomial (X eval_X eval_add eval_C)
open scoped Classical
variable {n m p w k r c j : ℕ}
variable {S W N P R M : ℕ → ℕ}

open Retained ClockLift
open Interlock (Computed passive passive_uniform fusedMap fused_fast room bank bank_fast)
open Fan.Request
open Rack (localBits groupBits command block)
open ClockLift.Request (population population_fast capacity capacity_fast)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open Device (gates)
open GridPrinter (fadd fmul)
open PulseRoutePlace (relabel run_relabel relabel_length)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual flip side : Bool} {z : ℕ} {Z : Request → ℤ}

open PulseGrid (extendCircuit extend_length extend_action)
open ClockLift.Request (labels alphabet)
variable {i t : ℕ}

open Interlock (Packet Same Located atWord order)
open Interlock.Packet (view Grid Matrices Two PointAt Last Distance normalized_result)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
variable {q : Packet A C a dual (Fan.Request.input z)}

open NandCompiler (ket zeros)
open Tape (attach)
open Interlock (joinMap joinMap_eq entered replaced raw beginAt raw_fast at_fast)
open PulseCompact (beside)
open PulseRoute (Source)
open Unpack (plain)
open HighestWeight (powerMatrix)
variable {s : ℕ}

def inputTerm (q : Packet A C a dual (Fan.Request.input z)) (side : Bool)
    (b : Matrices A a z) (u : Letters side z) := state (changeWord q side u) b

def outputTerm (i : ℕ) (q : Packet A C a dual (Fan.Request.input z)) (side : Bool)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (hk : population side z ≤ limit z) (b : Grid A a z) (v : PointAt z) (u : Letters side z) :=
  finalState i (changeWord q side u) side hL he hk b v

def works (Z : Request → ℤ) (i : ℕ) (q : Packet A C a dual (Fan.Request.input z))
    (side : Bool) (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (hk : population side z ≤ limit z)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (b : Grid A a z) (v : PointAt z) :=
  Packet.Verified (rotate A C a dual side z i) (onSide Z A C a dual side z i)
    (state q (view he b)) (coefficient q side hL i) (inputTerm q side (view he b))
    (outputTerm i q side hL he hk b v)
    (fun u => legalAt i (changeWord q side u) side hL H he v)
    (((1:ℕ):ℝ)*(slots z*Request.error A a z))

theorem works_side (i : ℕ) (hk : population side z ≤ limit z) (hq : q.legal)
    (hZ : Request.valid Z) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (b : Grid A a z) (v : PointAt z) (hv : v ∈ box b) :
    works Z i q side hL he hk H b v :=
  Packet.verify (rotate A C a dual side z i) (onSide Z A C a dual side z i)
    (state q (view he b)) (coefficient q side hL i) (inputTerm q side (view he b))
    (outputTerm i q side hL he hk b v)
    (fun u => legalAt i (changeWord q side u) side hL H he v)
    (((1:ℕ):ℝ)*(slots z*Request.error A a z)) (rotate_run q side hL (view he b) i)
    (fun u => onSide_works i hk (lawful hq side u) hZ ha hA H hD hL he b v hv)

theorem picks (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z i : ℕ) :
    let s := target A C a dual z i
    pulse Z A C a dual z i =
      Interlock.close (rotate A C a dual s z i) (onSide Z A C a dual s z i) := rfl

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Digital Pulse Edge TM Route Switch Lift
section

/-! A retained sample bank among arbitrary spectator registers and clean work wires. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

def owned (m g r c : ℕ) (u v : Bool) :=
  beside m (change g r c u v)

def lift (n : ℕ) (C : Circuit m) := place (flat m n) C

theorem lift_run (n : ℕ) (C : Circuit m) (x : Space m) :
    run (lift n C) (Model.clean m n x) = Model.clean m n (run C x) := by
  rw [lift,run_place]
  exact extend_clean _ _

theorem lift_width {M N : ℕ → ℕ} {C : ∀ z, Circuit (M z)}
    (hm : Fast M) (hn : Fast N) (h : Uniform parameters M C) :
    Uniform parameters (fun z => M z+N z) (fun z => lift (N z) (C z)) :=
  uniform_flat h N (fadd hm hn)

def point (z : Points g r (2*c)) (x : Space m) := slot (flat m (g*bytes r (2*c))) (field z) x

theorem carried (u v : Bool) (z : Points g r (2*c)) (x : Space m) :
    run (owned m g r c u v) (point z x) =
      ∑ t : Points g r (2*c), run (standard g r (2*c) u v) (ket (gridCode z)) (gridCode t)
        • point t x := by
  unfold owned point
  rw [← Select.attach_ket,Bridge.last,amplitude,Reassemble.distribute]
  simp only [Select.attach_ket]

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Switch Active
section

/-! Applying a change of quadrature directly on Active.input, without touching clock or routing records. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

abbrev width (m n g r c : ℕ) :=
  ClockLift.size (pre m n g c (bytes r (2*c))) g c (bytes r (2*c))

def installed (m n g r c : ℕ) (u v : Bool) : Circuit (width m n g r c) :=
  lift (g*(span (ticks c)+bytes r (2*c))) (lift 1
    (lift (g*(span c+bytes r (2*c))) (owned (m+n*span c) g r c u v)))

theorem active (m n : ℕ) (u v : Bool) (z : Points g r (2*c)) (x : Space (m+n*span c)) :
    run (installed m n g r c u v) (Active.input m n g r c (samples z) x) =
      ∑ t : Points g r (2*c), run (standard g r (2*c) u v) (ket (gridCode z)) (gridCode t)
        • Active.input m n g r c (samples t) x := by
  have h := carried u v z x
  unfold point field at h
  unfold installed Active.input ClockLift.inlet ClockLift.start Fan.start
  rw [lift_run,lift_run,lift_run,h]
  simp only [map_sum,map_smul]

theorem installed_cost (m n g r c : ℕ) (u v : Bool) :
    (installed m n g r c u v).length ≤ dim g r * ((2*c)^2+3*(2*c)+2) := by
  simp only [installed,lift,owned,beside,place_length]
  exact cost g r c u v

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Switch Active TM
section

/-! Both directions of the full retained clock and plane register have a Definition 2.1 generator. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

theorem installed_uniform (hm : Fast M') (hn : Fast N') (hg : Fast G) (hr : Fast R)
    (hc : Fast D) (hu : Fast U) (hv : Fast V)
    (hg₀ : ∀ z, 0 < G z) (hr₀ : ∀ z, 0 < R z) (hc₀ : ∀ z, 0 < D z) :
    let w := fun z => width (M' z) (N' z) (G z) (R z) (D z)
    let F := fun z => installed (M' z) (N' z) (G z) (R z) (D z) (U z) (V z)
    Fast w ∧ Uniform parameters w F ∧ Uniform parameters w (fun z => dagger (F z)) := by
  have hs := Port.span_fast hc
  have h₀ := fadd hm (fmul hn hs)
  have h₁ := fmul hg (fadd hs (fan_fast hr hc))
  have h₂ := fmul hg (fadd (span_long hc) (fan_fast hr hc))
  obtain ⟨hw,hf,_⟩ := printed hg hr hc hu hv hg₀ hr₀ hc₀
  have ha := RowMove.beside_uniform h₀ hw hf
  have hb := lift_width (fadd h₀ hw) h₁ ha
  have hz := fadd (fadd h₀ hw) h₁
  have ht := lift_width hz (fast_const 1) hb
  have he := lift_width (fadd hz (fast_const 1)) h₂ ht
  exact ⟨fadd (fadd hz (fast_const 1)) h₂,he,TMAdjoint.uniform_dagger he⟩

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys
section

/-! Query precisely the active half of the extended key space.
The high occupancy bit is set directly by the same binary machine
that generates all low address digits. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open PulseRoute (Source Symbol inner outer body mask)
open PulseSparse (Requests)
open Hot (rows)
open GridTensorCore (read read_at)
open scoped Classical
variable {k l m p w b s n i : ℕ}

open GroupFlat (header letters)
variable {j a : ℕ}

open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open PulseAddress (fdiv fmod)
open SmallEraseTM (parameters)
open PulseRoutePlace (relabel)
variable {K P M W N : ℕ → ℕ}

open GroupFlat (value words)
open PulseSparse (key codeQ)
open RoutingRecord (Word)

open PulseRoutePlace (transport_apply transport_ket relabel_length run_relabel)
open ShuffleLift (slot slot_ket)
open GroupFlat (room half)
variable {B : ℕ}

open SmallUniform (widen widen_uniform widen_length widen_run uniform_not bit_fast)
open PulseAddress.Clock (circuit xor_run)
open PulseRoute (allGroups)
open SignalCopy (loc loc_fast)
variable {S R : ℕ → ℕ}
open PulseSlot.Variable.Physical.Masked.Link (group group_value source requested)
open Unpack (raw used totals used_fast nonempty loader plain fits lower_bound bank)

def list (q : Requests p m) : Requests (p+1) m :=
  fun i => (q i).map (group true)

theorem unique {q : Requests p m} (h : PulseRoute.Unique q) : PulseRoute.Unique (list q) := by
  intro i j a hi hj
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hi
  obtain ⟨y,hy,he⟩ := Option.map_eq_some_iff.mp hj
  have hxy := (PulseSlot.Variable.Physical.Masked.Link.group_eq _ _ _ _).mp he
  rw [hxy.2] at hy
  exact h i j x hx hy

def table (p m : ℕ) (h : m = 2^p) := list (Unpack.table p m h)

theorem all_unique (h : m = 2^p) : PulseRoute.Unique (table p m h) := by
  apply unique
  subst m
  exact PulseRoute.all_unique p

def bit (k m p w i : ℕ) :=
  let u := raw k (p+1) w + k
  let j := i-u
  if i < u then false else (j/(p+2)+m).testBit (j%(p+2))

def labels (k m p w : ℕ) : Bits (used k m (p+1) w) := fun i => bit k m p w i.val

theorem code_val (h : m = 2^p) (i : Fin m) :
    (codeQ (table p m h) i).val = i.val + m := by
  change (group true (Fin.cast h i)).val = i.val + m
  rw [group_value]
  simp [h]

theorem literal (k m p w : ℕ) (h : m = 2^p) (i : Fin (used k m (p+1) w)) :
    labels k m p w i =
      if i.val < raw k (p+1) w+k then false
      else words (codeQ (table p m h)) (i.val-(raw k (p+1) w+k)) := by
  have hi := i.isLt.trans_eq (totals k m (p+1) w)
  rw [labels,bit]
  by_cases hh : i.val < raw k (p+1) w+k
  · simp only [if_pos hh]
  have hr : i.val-(raw k (p+1) w+k) < m*(p+1+1) := by omega
  simp only [if_neg hh,words,dif_pos hr]
  rw [code_val]

theorem bits_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (hn : Fast N) :
    Fast (fun z => bit (K z) (M z) (P z) (W z) (N z)) := by
  have hs := fadd (fmul hk (fadd (fadd (fadd hp (fast_const 1)) hw) (fast_const 1))) hk
  have hj := RawShuffle.difference hn hs
  have hv := fadd hp (fast_const 2)
  exact A2TM.choose (nat_lt.comp (hn.pair hs)) (fast_const false)
    (bit_fast.comp ((fadd (fdiv hj hv) hm).pair (fmod hj hv)))

theorem known (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (h : ∀ z, 1 ≤ M z) :
    Generation.Uniform parameters _
      (fun z => circuit (labels (K z) (M z) (P z) (W z))) := by
  have hu := used_fast hk hm (fadd hp (fast_const 1)) hw
  have hv := fun z => nonempty (K z) (M z) (P z+1) (W z) (h z)
  exact loader hu hv (bits_fast (hk.comp TMPair.unpair.fst) (hm.comp TMPair.unpair.fst)
    (hp.comp TMPair.unpair.fst) (hw.comp TMPair.unpair.fst) (loc_fast hv hu))

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Dynamic Grid
section

/-! Each chronological pulse selects its actual position or momentum
quadrature, acting only on the common oscillator wires. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.Dynamic
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open Polynomial (X eval_X eval_add eval_C)
open scoped Classical
variable {n m p w k r c j : ℕ}
variable {S W N P R M : ℕ → ℕ}

open Retained ClockLift
open Interlock (Computed passive passive_uniform fusedMap fused_fast room bank bank_fast)
open Fan.Request
open Rack (localBits groupBits command block)
open ClockLift.Request (population population_fast capacity capacity_fast)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open Device (gates)
open GridPrinter (fadd fmul)
open PulseRoutePlace (relabel run_relabel relabel_length)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual flip side : Bool} {z : ℕ} {Z : Request → ℤ}

open PulseGrid (extendCircuit extend_length extend_action)
open ClockLift.Request (labels alphabet)
variable {i t : ℕ}

open Interlock (Packet Same Located atWord order)
open Interlock.Packet (view Grid Matrices Two PointAt Last Distance normalized_result)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
variable {q : Packet A C a dual (Fan.Request.input z)}

open NandCompiler (ket zeros)
open Tape (attach)
open Interlock (joinMap joinMap_eq entered replaced raw beginAt raw_fast at_fast)
open PulseCompact (beside)
open PulseRoute (Source)
open Unpack (plain)
open HighestWeight (powerMatrix)
variable {s : ℕ}

open DigitalPulse.Edge
open PulseCompact (gridCode)
open GridPrinter.Request (Input)
open SmallEraseTM (uniform_flat)
open Interlock (loader loaded_once)
open Interlock.Packet (attachAll attach_sum)
variable {V : ∀ x, Circuit (Port.size A C a dual x)}

theorem depth_positive (A a : ℝ) (z : ℕ) : 0 < depth A a z :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

def quadrature (A C a : ℝ) (dual : Bool) (z i : ℕ) :=
  (Series.label A C a dual (Fan.Request.input z) i).2.2.1

def change (A C a : ℝ) (dual : Bool) (z i : ℕ) : Circuit (tape A C a dual z) :=
  Dispatch.Coordinate.lift (scratch A a z)
    (Dispatch.Coordinate.installed (prefixSize A C a dual z) (count A C a dual z) (slots z)
      (rank z) (depth A a z) false (quadrature A C a dual z i))

theorem change_uniform (hZ : Fast Z) (A C a : ℝ) (dual : Bool) :
    Uniform parameters _ (indexed (change A C a dual)) := by
  have hi := TMPair.unpair.fst
  have h := Dispatch.Coordinate.installed_uniform ((prefix_fast A C a dual).comp hi)
    ((count_fast A C a dual).comp hi) (slots_fast.comp hi) (rank_fast.comp hi)
    ((depth_fast A a).comp hi) (fast_const false)
    (instruction_fast A C a dual).snd.snd.fst (fun z => slots_pos z.unpair.1)
    (fun z => Request.positive_rank z.unpair.1) (fun z => depth_positive A a z.unpair.1)
  have hu := uniform_flat h.2.1 (fun z => scratch A a z.unpair.1) ((tape_fast hZ A C a dual).comp hi)
  unfold indexed change Dispatch.Coordinate.lift quadrature
  unfold instruction at hu
  exact hu

def priceGrid (A a : ℝ) (z : ℕ) :=
  let c := depth A a z
  Dispatch.Coordinate.dim (slots z) (rank z) * ((2*c)^2+3*(2*c)+2)

theorem raised (n : ℕ) (U : Circuit m) : (Dispatch.Coordinate.lift n U).length = U.length :=
  Control.place_length _ _

theorem change_cost (A C a : ℝ) (dual : Bool) (z i : ℕ) :
    (change A C a dual z i).length ≤ priceGrid A a z := by
  unfold change
  erw [raised]
  exact Dispatch.Coordinate.installed_cost _ _ _ _ _ _ _

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Digital Pulse Edge TM Route Switch Fiber
section

/-! Coordinate transforms seen by a fixed data amplitude of an entangled digital state. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def fiber (J : E →ₗᵢ[ℂ] Space n) (x : SamplesOn (Axis g r) (2^κ) E) (i : Bits n) :=
  ∑ z : Points g r κ, J (x z) i • ket (gridCode z)

theorem value (J : E →ₗᵢ[ℂ] Space n) (x : SamplesOn (Axis g r) (2^κ) E) (i : Bits n)
    (z : Points g r κ) :
    fiber J x i (gridCode z) = J (x z) i := by
  rw [fiber,BinaryQFT.sum_at]
  simp [PiLp.smul_apply,ket,(PulseCompact.grid_inj g r κ).eq_iff]

theorem forward_fiber (hκ : 0 < κ) (J : E →ₗᵢ[ℂ] Space n)
    (x : SamplesOn (Axis g r) (2^κ) E) (i : Bits n) :
    run (gridSequence κ (axesOrder g r)) (fiber J x i) =
      fiber J (gridDFTList (2^κ) E (axesOrder g r) x) i := by
  apply PiLp.ext
  intro b
  obtain ⟨z,rfl⟩ := PulseGrid.grid_surj g r κ b
  rw [value]
  exact PulseGrid.sequence_at hκ _ J x i (fiber J x i) (value J x i) z

theorem switch_fiber (hκ : 0 < κ) (J : E →ₗᵢ[ℂ] Space n)
    (u v : Bool) (x : SamplesOn (Axis g r) (2^κ) E) (i : Bits n) :
    run (standard g r κ u v) (fiber J x i) =
      fiber J (PulseGrid.switch (gridDFTList (2^κ) E (axesOrder g r)) u v x) i := by
  unfold standard PulseGrid.switch
  split_ifs
  · rfl
  · exact forward_fiber hκ J x i
  · rw [run_dagger]
    apply (run (gridSequence κ (axesOrder g r))).injective
    rw [LinearIsometryEquiv.apply_symm_apply,forward_fiber hκ,
      LinearIsometryEquiv.apply_symm_apply]

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Setup
section

/-! Generate all high-half queries on a zero workspace and prove
the exact resulting unsorted word-and-request state. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open PulseRoute (Source Symbol inner outer body mask)
open PulseSparse (Requests)
open Hot (rows)
open GridTensorCore (read read_at)
open scoped Classical
variable {k l m p w b s n i : ℕ}

open GroupFlat (header letters)
variable {j a : ℕ}

open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open PulseAddress (fdiv fmod)
open SmallEraseTM (parameters)
open PulseRoutePlace (relabel)
variable {K P M W N : ℕ → ℕ}

open GroupFlat (value words)
open PulseSparse (key codeQ)
open RoutingRecord (Word)

open PulseRoutePlace (transport_apply transport_ket relabel_length run_relabel)
open ShuffleLift (slot slot_ket)
open GroupFlat (room half)
variable {B : ℕ}

open SmallUniform (widen widen_uniform widen_length widen_run uniform_not bit_fast)
open PulseAddress.Clock (circuit xor_run)
open PulseRoute (allGroups)
open SignalCopy (loc loc_fast)
variable {S R : ℕ → ℕ}
open PulseSlot.Variable.Physical.Masked.Link (group group_value source requested)
open Unpack (raw used totals used_fast nonempty loader plain fits lower_bound bank)

open Unpack (raw_lt tape absent state wires positioned price tracked plain_uniform)
open Window (along)
open Tape (attach)
open DigitalPulse.Edge.Guard (Trace)

def setup (k m p w B n : ℕ) := widen (fits k m (p+1) w B n) (circuit (labels k m p w))

theorem core (h : m = 2^p) (x : Source (p+1) w k) :
    run (circuit (labels k m p w)) (ReachPad (raw_lt k m (p+1) w) (ket (plain x))) =
      ket (fun i : Fin (used k m (p+1) w) => tape (table p m h) x i.val) := by
  rw [ReachPad_ket,xor_run]
  apply congrArg ket
  funext i
  rw [literal _ _ _ _ h,tape]
  by_cases hi : i.val < raw k (p+1) w
  · rw [dif_pos hi,if_pos (show i.val < raw k (p+1) w+k by omega),if_pos hi,Bool.xor_false]
    rfl
  rw [dif_neg hi,if_neg hi,Bool.false_xor]

theorem setup_run (B n : ℕ) (h : m = 2^p) (x : Source (p+1) w k) :
    run (setup k m p w B n) (ReachPad (lower_bound k m (p+1) w B n) (ket (plain x))) =
      ket (state B n (table p m h) x) := by
  rw [setup,← ReachPad_comp (raw_lt k m (p+1) w) (fits k m (p+1) w B n),
    widen_run,core h,ReachPad_ket]
  apply congrArg ket
  funext i
  split
  · rfl
  rename_i hi
  exact (Unpack.absent _ _ (Nat.le_of_not_gt hi)).symm

theorem setup_cost (k m p w B n : ℕ) :
    (setup k m p w B n).length ≤ 2*used k m (p+1) w := by
  rw [setup,widen_length]
  exact (PulseAddress.Clock.length _).2

theorem setup_uniform (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W)
    (hb : Fast S) (hn : Fast N) (h : ∀ z, 1 ≤ M z) :
    Generation.Uniform parameters _
      (fun z => setup (K z) (M z) (P z) (W z) (S z) (N z)) :=
  widen_uniform (known hk hm hp hw h) (fadd (GroupFlat.room_fast hk hm (fadd hp (fast_const 1)) hw hb) hn)
    (fun i => fits (K i) (M i) (P i+1) (W i) (S i) (N i))

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Dynamic Run
section

/-! One actual circuit with changing oscillator quadrature, Walsh axis,
left/right word and clock address throughout chronological execution. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.Dynamic
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open Polynomial (X eval_X eval_add eval_C)
open scoped Classical
variable {n m p w k r c j : ℕ}
variable {S W N P R M : ℕ → ℕ}

open Retained ClockLift
open Interlock (Computed passive passive_uniform fusedMap fused_fast room bank bank_fast)
open Fan.Request
open Rack (localBits groupBits command block)
open ClockLift.Request (population population_fast capacity capacity_fast)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open Device (gates)
open GridPrinter (fadd fmul)
open PulseRoutePlace (relabel run_relabel relabel_length)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual flip side : Bool} {z : ℕ} {Z : Request → ℤ}

open PulseGrid (extendCircuit extend_length extend_action)
open ClockLift.Request (labels alphabet)
variable {i t : ℕ}

open Interlock (Packet Same Located atWord order)
open Interlock.Packet (view Grid Matrices Two PointAt Last Distance normalized_result)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
variable {q : Packet A C a dual (Fan.Request.input z)}

open NandCompiler (ket zeros)
open Tape (attach)
open Interlock (joinMap joinMap_eq entered replaced raw beginAt raw_fast at_fast)
open PulseCompact (beside)
open PulseRoute (Source)
open Unpack (plain)
open HighestWeight (powerMatrix)
variable {s : ℕ}

open PulseCompact (gridCode)
open GridPrinter.Request (Input)
open SmallEraseTM (uniform_flat)
open Interlock (loader loaded_once)
open Interlock.Packet (attachAll attach_sum)
variable {V : ∀ x, Circuit (Port.size A C a dual x)}

def unit (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z i : ℕ) :=
  Interlock.close (change A C a dual z i) (pulse Z A C a dual z i)

theorem unit_uniform (hZ : Fast Z) (A C a : ℝ) (dual : Bool) :
    Uniform parameters _ (indexed (unit Z A C a dual)) := by
  have hs := change_uniform hZ A C a dual
  have hu := pulse_uniform hZ A C a dual
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append hs hu) (TMAdjoint.uniform_dagger hs)

theorem unit_calls (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z i : ℕ) :
    Trace (trigger (gates A a z)) (unit Z A C a dual z i) (slots z * Request.rounds z) :=
  Interlock.marked _ (pulse_calls Z A C a dual z i)

theorem unit_length (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z i : ℕ) :
    1 ≤ (unit Z A C a dual z i).length := by
  rw [unit,Interlock.close,List.length_append,List.length_append]
  exact (pulse_length Z A C a dual z i).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

def program (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  (List.range (Series.steps A C a dual z)).flatMap (unit Z A C a dual z)

theorem program_uniform (hZ : Fast Z) (A C a : ℝ) (dual : Bool) :
    Uniform parameters _ (program Z A C a dual) :=
  uniform_range (unit Z A C a dual) (tape_fast hZ A C a dual)
    (Series.steps_fast A C a dual)
    (fun z => Series.expand_length _ _ (unit_length Z A C a dual z))
    (unit_uniform hZ A C a dual)

theorem program_calls (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z : ℕ) :
    Trace (trigger (gates A a z)) (program Z A C a dual z) (Series.uses A C a dual z) :=
  Series.trace_range (D:=unit Z A C a dual z) (unit_calls Z A C a dual z) _

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Motion
section

/-! The actual quadrature transform on the shared command/seed tape,
including its action on arbitrary coherent grid states. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.Dynamic
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open Polynomial (X eval_X eval_add eval_C)
open scoped Classical
variable {n m p w k r c j : ℕ}
variable {S W N P R M : ℕ → ℕ}

open Retained ClockLift
open Interlock (Computed passive passive_uniform fusedMap fused_fast room bank bank_fast)
open Fan.Request
open Rack (localBits groupBits command block)
open ClockLift.Request (population population_fast capacity capacity_fast)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open Device (gates)
open GridPrinter (fadd fmul)
open PulseRoutePlace (relabel run_relabel relabel_length)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual flip side : Bool} {z : ℕ} {Z : Request → ℤ}

open PulseGrid (extendCircuit extend_length extend_action)
open ClockLift.Request (labels alphabet)
variable {i t : ℕ}

open Interlock (Packet Same Located atWord order)
open Interlock.Packet (view Grid Matrices Two PointAt Last Distance normalized_result)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
variable {q : Packet A C a dual (Fan.Request.input z)}

open NandCompiler (ket zeros)
open Tape (attach)
open Interlock (joinMap joinMap_eq entered replaced raw beginAt raw_fast at_fast)
open PulseCompact (beside)
open PulseRoute (Source)
open Unpack (plain)
open HighestWeight (powerMatrix)
variable {s : ℕ}

open DigitalPulse.Edge
open PulseCompact (gridCode)
open GridPrinter.Request (Input)
open SmallEraseTM (uniform_flat)
open Interlock (loader loaded_once)
open Interlock.Packet (attachAll attach_sum)
variable {V : ∀ x, Circuit (Port.size A C a dual x)}

open Dispatch.Coordinate (Points standard installed active)
open Port (span)
variable {g : ℕ}

theorem translated (n : ℕ) (u v : Bool) (b : Points g r (2*c))
    (x : Space (m+p*span c)) :
    Model.run (Dispatch.Coordinate.lift n (installed m p g r c u v))
      (attachAll m p g r c n (samples b) x) =
      ∑ d : Points g r (2*c), Model.run (standard g r (2*c) u v) (ket (gridCode b)) (gridCode d)
        • attachAll m p g r c n (samples d) x := by
  simp only [Dispatch.Coordinate.lift,attachAll,Select.attach_ket,ShuffleLift.slot_run,
    active,map_sum,map_smul]

abbrev Positions (A a : ℝ) (z : ℕ) := Points (slots z) (rank z) (2*depth A a z)

def matrixEntry (A C a : ℝ) (dual : Bool) (z i : ℕ) (b d : Positions A a z) :=
  Model.run (standard (slots z) (rank z) (2*depth A a z) false (quadrature A C a dual z i))
    (ket (gridCode b)) (gridCode d)

theorem moved (q : Packet A C a dual (Fan.Request.input z)) (i : ℕ) (b : Positions A a z) :
    Model.run (change A C a dual z i) (state q (samples b)) =
      ∑ d, matrixEntry A C a dual z i b d • state q (samples d) := by
  unfold change state matrixEntry Packet.shown Packet.inlet
  have h := translated (m:=prefixSize A C a dual z) (p:=count A C a dual z)
    (scratch A a z) false (quadrature A C a dual z i) b (q.prepared q.data)
  unfold attachAll at h
  unfold prefixSize Fan.Request.count at h ⊢
  unfold tape Rack.command Request.base Request.lead prefixSize Fan.Request.count planesPerRow bitsPerRow Cell.head
  unfold Dispatch.Coordinate.width ClockLift.size at h
  exact h

theorem superposition {ι : Type} [Fintype ι]
    (U : Circuit n) (x : ι → Space n) (f : ι → ι → ℂ)
    (hu : ∀ b, Model.run U (x b) = ∑ d, f b d • x d) (β : ι → ℂ) :
    Model.run U (∑ b, β b • x b) = ∑ d, (∑ b, β b * f b d) • x d := by
  simp only [map_sum,map_smul,hu,Finset.smul_sum,mul_smul,Finset.sum_smul]
  exact Finset.sum_comm

theorem superposed (q : Packet A C a dual (Fan.Request.input z))
    (i : ℕ) (β : Positions A a z → ℂ) :
    Model.run (change A C a dual z i) (∑ b, β b • state q (samples b)) =
      ∑ d, (∑ b, β b * matrixEntry A C a dual z i b d) • state q (samples d) := by
  have h := superposition (ι:=Positions A a z) (change A C a dual z i)
    (fun b => state q (samples b)) (matrixEntry A C a dual z i) (moved q i) β
  exact h

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Digital Pulse Edge TM Route Switch Action
section

/-! Lift the sample-register action through any physical data encoding, with arbitrary entanglement. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def result (g r κ : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : Bool) := PulseGrid.switch (B:=SamplesOn (Axis g r) (2^κ) E) (gridDFTList (2^κ) E (axesOrder g r)) u v

theorem summed (hκ : 0 < κ) (J : E →ₗᵢ[ℂ] Space n) (u v : Bool)
    (x : SamplesOn (Axis g r) (2^κ) E) (i : Bits n) (t : Points g r κ) :
    (∑ z : Points g r κ,
      J (x z) i * run (standard g r κ u v) (ket (gridCode z)) (gridCode t)) =
      J (result g r κ E u v x t) i := by
  have h := (congrArg (fun y : Space (gridBits g r κ) => y (gridCode t))
    (switch_fiber hκ J u v x i)).trans (value J _ i t)
  dsimp only at h
  rw [fiber,map_sum,BinaryQFT.sum_at] at h
  simp only [map_smul,PiLp.smul_apply,smul_eq_mul] at h
  exact h

def Maps (F : Points g r κ → Space m) (u v : Bool) (C : Circuit m) : Prop :=
  ∀ z, run C (F z) =
    ∑ t : Points g r κ, run (standard g r κ u v) (ket (gridCode z)) (gridCode t) • F t

theorem action (hκ : 0 < κ) (J : E →ₗᵢ[ℂ] Space n)
    (u v : Bool) (x : SamplesOn (Axis g r) (2^κ) E) (i : Bits n)
    (F : Points g r κ → Space m) (C : Circuit m) (h : Maps F u v C) :
    run C (∑ z : Points g r κ, J (x z) i • F z) =
      ∑ t : Points g r κ, J (result g r κ E u v x t) i • F t := by
  unfold Maps at h
  simp only [map_sum,map_smul,h,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_smul,summed hκ]

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Shell
section

/-! Clean-query routing and inverse scattering for the occupied half.
Inactive letters retain all of their original bits. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open PulseRoute (Source Symbol inner outer body mask)
open PulseSparse (Requests)
open Hot (rows)
open GridTensorCore (read read_at)
open scoped Classical
variable {k l m p w b s n i : ℕ}

open GroupFlat (header letters)
variable {j a : ℕ}

open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open PulseAddress (fdiv fmod)
open SmallEraseTM (parameters)
open PulseRoutePlace (relabel)
variable {K P M W N : ℕ → ℕ}

open GroupFlat (value words)
open PulseSparse (key codeQ)
open RoutingRecord (Word)

open PulseRoutePlace (transport_apply transport_ket relabel_length run_relabel)
open ShuffleLift (slot slot_ket)
open GroupFlat (room half)
variable {B : ℕ}

open SmallUniform (widen widen_uniform widen_length widen_run uniform_not bit_fast)
open PulseAddress.Clock (circuit xor_run)
open PulseRoute (allGroups)
open SignalCopy (loc loc_fast)
variable {S R : ℕ → ℕ}
open PulseSlot.Variable.Physical.Masked.Link (group group_value source requested)
open Unpack (raw used totals used_fast nonempty loader plain fits lower_bound bank)

open Unpack (raw_lt tape absent state wires positioned price tracked plain_uniform)
open Window (along)
open Tape (attach)
open DigitalPulse.Edge.Guard (Trace)

def prepare (s k m p w B n : ℕ) := PulseCompact.beside s (setup k m p w B n)

def shell (s k m p w B n : ℕ) (U : Circuit (s+bank k m (p+1) w B n)) :=
  let P := prepare s k m p w B n
  P ++ Unpack.print s (fits k m (p+1) w B n) U ++ dagger P

def change (s k m p w B n : ℕ) :=
  (PulseRoutePlace.transport (along s (wires (fits k m (p+1) w B n)))).trans
    (run (prepare s k m p w B n)).symm

theorem on_state (h : m = 2^p) (x : Source (p+1) w k) (z : Space s) (B n : ℕ) :
    change s k m p w B n (Window.input n B (table p m h) x z) =
      attach z (ReachPad (lower_bound k m (p+1) w B n) (ket (plain x))) := by
  apply (run (prepare s k m p w B n)).injective
  rw [change,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply,
    positioned,prepare,ClockLift.Bridge.last,setup_run B n h]

theorem same_run (U : Circuit (s+bank k m (p+1) w B n)) (y : Space (s+bank k m (p+1) w B n)) :
    run (shell s k m p w B n U) (change s k m p w B n y) =
      change s k m p w B n (run U y) := by
  rw [shell,change,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,
    run_append,run_append,LinearIsometryEquiv.apply_symm_apply,Unpack.print,run_relabel,run_dagger]

theorem same_error (U : Circuit (s+bank k m (p+1) w B n)) (x y : Space (s+bank k m (p+1) w B n)) :
    let C := shell s k m p w B n U
    let f := change s k m p w B n
    ‖run C (f x)-f y‖ = ‖run U x-y‖ ∧ ‖run (dagger C) (f y)-f x‖ = ‖run U x-y‖ := by
  intro C f
  have h : ‖run C (f x)-f y‖ = ‖run U x-y‖ := by
    unfold C f
    rw [same_run,← map_sub,LinearIsometryEquiv.norm_map]
  refine ⟨h,?_⟩
  rw [run_dagger,← LinearIsometryEquiv.norm_map (run C) (_-_),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact h

theorem shell_price (U : Circuit (s+bank k m (p+1) w B n)) :
    (shell s k m p w B n U).length ≤ 4*used k m (p+1) w+U.length := by
  simp only [shell,List.length_append,dagger_cost,prepare,PulseCompact.beside,place_length,Unpack.price]
  have := setup_cost k m p w B n
  omega

theorem shell_trace {d l : ℕ} {F : Circuit d} {U : Circuit (s+bank k m (p+1) w B n)}
    (ht : Trace F U l) : Trace F (shell s k m p w B n U) l :=
  DigitalPulse.Edge.Guard.both_sides _ (tracked (fits k m (p+1) w B n) ht)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Dynamic Loader
section

/-! The common preparation and inverse are emitted once for the entire
binary-input program, with no per-pulse recompilation of the seed. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.Dynamic
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open Polynomial (X eval_X eval_add eval_C)
open scoped Classical
variable {n m p w k r c j : ℕ}
variable {S W N P R M : ℕ → ℕ}

open Retained ClockLift
open Interlock (Computed passive passive_uniform fusedMap fused_fast room bank bank_fast)
open Fan.Request
open Rack (localBits groupBits command block)
open ClockLift.Request (population population_fast capacity capacity_fast)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open Device (gates)
open GridPrinter (fadd fmul)
open PulseRoutePlace (relabel run_relabel relabel_length)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual flip side : Bool} {z : ℕ} {Z : Request → ℤ}

open PulseGrid (extendCircuit extend_length extend_action)
open ClockLift.Request (labels alphabet)
variable {i t : ℕ}

open Interlock (Packet Same Located atWord order)
open Interlock.Packet (view Grid Matrices Two PointAt Last Distance normalized_result)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
variable {q : Packet A C a dual (Fan.Request.input z)}

open NandCompiler (ket zeros)
open Tape (attach)
open Interlock (joinMap joinMap_eq entered replaced raw beginAt raw_fast at_fast)
open PulseCompact (beside)
open PulseRoute (Source)
open Unpack (plain)
open HighestWeight (powerMatrix)
variable {s : ℕ}

open PulseCompact (gridCode)
open GridPrinter.Request (Input)
open SmallEraseTM (uniform_flat)
open Interlock (loader loaded_once)
open Interlock.Packet (attachAll attach_sum)
variable {V : ∀ x, Circuit (Port.size A C a dual x)}

def load (A C a : ℝ) (dual : Bool) (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) :
    Circuit (tape A C a dual z) :=
  loader (slots z) (rank z) (depth A a z) (scratch A a z) (V (Fan.Request.input z))

theorem load_uniform (hZ : Fast Z)
    (hV : Generation.Uniform GridPrinter.Request.parameters _ V) :
    Generation.Uniform parameters _ (load A C a dual V) := by
  have h := Fan.Request.pull input_fast hV
  have hu := uniform_flat h (fun z => slots z*planesPerRow A a z) (Request.lead_fast A C a dual)
  have hb := fadd (Request.lead_fast A C a dual)
    (fmul slots_fast (fadd (bits_fast A a) (planes_fast A a)))
  have hd := uniform_flat hu (fun z => slots z*(bitsPerRow A a z+planesPerRow A a z)) hb
  have he := uniform_flat hd (fun _ => 1) (Request.base_fast A C a dual)
  have hh := uniform_flat he (fun z => slots z*Cell.head (rank z) (depth A a z)) (Rack.command_fast A C a dual)
  exact uniform_flat hh (scratch A a) (tape_fast hZ A C a dual)

def session (Z : Request → ℤ) (A C a : ℝ) (dual : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) :=
  Interlock.close (load A C a dual V z) (program Z A C a dual z)

theorem session_uniform (hZ : Fast Z)
    (hV : Generation.Uniform GridPrinter.Request.parameters _ V) :
    let U := session Z A C a dual V
    Uniform parameters _ U ∧ Uniform parameters _ (fun z => dagger (U z)) := by
  have hl := load_uniform hZ hV
  have hu := program_uniform hZ A C a dual
  have hw := TMAdjoint.uniform_append (TMAdjoint.uniform_append hl hu) (TMAdjoint.uniform_dagger hl)
  exact ⟨hw,TMAdjoint.uniform_dagger hw⟩

theorem session_calls (Z : Request → ℤ) (A C a : ℝ) (dual : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) :
    Trace (trigger (gates A a z)) (session Z A C a dual V z) (Series.uses A C a dual z) :=
  Interlock.marked _ (program_calls Z A C a dual z)

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Digital Pulse Edge TM Route Switch Words
section

/-! Every digital vector valued in the physical word space is handled coherently. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def wordState (F : PairWords k l g r → Points g r κ → Space m)
    (x : Digital (2^κ) k l g r) :=
  ∑ z, ∑ i, (x z).val i • F i z

theorem word_action (hκ : 0 < κ) (u v : Bool) (x : Digital (2^κ) k l g r)
    (F : PairWords k l g r → Points g r κ → Space m) (C : Circuit m)
    (h : ∀ i, Maps (F i) u v C) :
    run C (wordState F x) = wordState F (result g r κ (States k l g r) u v x) := by
  have hp (a : States k l g r) (i : PairWords k l g r) :
      jointData k l g r a (BitCircuit.code i) = a.val i := wordRegister_at _ _
  unfold wordState
  conv_lhs => arg 2; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh := action hκ (jointData k l g r) u v x (BitCircuit.code i) (F i) C (h i)
  simp only [hp] at hh
  exact hh

theorem active_words (m n : ℕ) (hc : 0 < c) (u v : Bool)
    (x : Digital (2^(2*c)) k l g r)
    (f : PairWords k l g r → Space (m+n*span c)) :
    let F := fun (i : PairWords k l g r) (z : Points g r (2*c)) =>
      Active.input m n g r c (samples z) (f i)
    run (installed m n g r c u v) (wordState F x) =
      wordState F (result g r (2*c) (States k l g r) u v x) :=
  word_action (by omega) u v x _ _ (fun i z => active m n u v z (f i))

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Printer
section

/-! Uniform generation for both directions including the high-half setup. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open PulseRoute (Source Symbol inner outer body mask)
open PulseSparse (Requests)
open Hot (rows)
open GridTensorCore (read read_at)
open scoped Classical
variable {k l m p w b s n i : ℕ}

open GroupFlat (header letters)
variable {j a : ℕ}

open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open EffectiveLibraryBinary (nat_lt)
open PulseAddress (fdiv fmod)
open SmallEraseTM (parameters)
open PulseRoutePlace (relabel)
variable {K P M W N : ℕ → ℕ}

open GroupFlat (value words)
open PulseSparse (key codeQ)
open RoutingRecord (Word)

open PulseRoutePlace (transport_apply transport_ket relabel_length run_relabel)
open ShuffleLift (slot slot_ket)
open GroupFlat (room half)
variable {B : ℕ}

open SmallUniform (widen widen_uniform widen_length widen_run uniform_not bit_fast)
open PulseAddress.Clock (circuit xor_run)
open PulseRoute (allGroups)
open SignalCopy (loc loc_fast)
variable {S R : ℕ → ℕ}
open PulseSlot.Variable.Physical.Masked.Link (group group_value source requested)
open Unpack (raw used totals used_fast nonempty loader plain fits lower_bound bank)

open Unpack (raw_lt tape absent state wires positioned price tracked plain_uniform)
open Window (along)
open Tape (attach)
open DigitalPulse.Edge.Guard (Trace)

variable (hs : Fast S) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W)
variable (hb : Fast R) (hn : Fast N) (h : ∀ z, 1 ≤ M z)
include hs hk hm hp hw hb hn h

theorem shell_uniform
    {U : ∀ z, Circuit (S z+bank (K z) (M z) (P z+1) (W z) (R z) (N z))}
    (hc : Generation.Uniform parameters _ U) :
    let width := fun z => S z+bank (K z) (M z) (P z+1) (W z) (R z) (N z)
    let D := fun z => shell (S z) (K z) (M z) (P z) (W z) (R z) (N z) (U z)
    Fast width ∧ Generation.Uniform parameters width D ∧
      Generation.Uniform parameters width (fun z => dagger (D z)) := by
  have hf := fadd (GroupFlat.room_fast hk hm (fadd hp (fast_const 1)) hw hb) hn
  have ha := RowMove.beside_uniform hs hf (setup_uniform hk hm hp hw hb hn h)
  have hu := plain_uniform hs hk hm (fadd hp (fast_const 1)) hw hb hn hc
  have hv := TMAdjoint.uniform_append (TMAdjoint.uniform_append ha hu)
    (TMAdjoint.uniform_dagger ha)
  exact ⟨fadd hs hf,hv,TMAdjoint.uniform_dagger hv⟩

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Masked Link Flip
section

/-! The circuit that routes occupied letters into the upper half of the group space, with no scratch. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (width code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open OriginalAlphabet.ClockLift (Stripe.merge Stripe.joined)
variable {N P W S : ℕ → ℕ} {A E : ℕ → Bool}

open OriginalAlphabet (dataSize dataWires pairIndex pairIndex_left pairIndex_right letterIndex)
open OriginalAlphabet (letterIndex_val)
open OriginalAlphabet.ClockLift

namespace Link
open PulseRoute (outer inner mask Source body)
open OriginalAlphabet.Unpack (raw plain)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)

def flip (K p w : ℕ) := bank (fun _ : Fin (K+K) => rotate (p+w))

theorem flip_price (K p w : ℕ) : (flip K p w).length = (K+K)*3 := by
  have h := length_bank (l:=3) (u:=3) (fun _ : Fin (K+K) => rotate (p+w))
    (fun _ => ⟨le_rfl,le_rfl⟩)
  exact le_antisymm h.2 h.1

theorem flip_run (x : Pair p w K) :
    run (flip K p w) (ket (words x)) = ket (packed x) := by
  let L := OriginalAlphabet.Hot.rows (K+K) (p+w+2)
  erw [← OriginalAlphabet.product_ket L (words x),flip,run_bank,
    ← OriginalAlphabet.product_ket L (packed x)]
  apply congrArg (GridTensorCore.state L)
  funext i
  obtain ⟨i,rfl⟩ := (flat K K).surjective i
  cases i with
  | inl i =>
    exact (congrArg (fun b => run (rotate (p+w)) (ket b)) (source_left x i)).trans
      ((assembled x.1 i).trans (congrArg ket (get_left x i).symm))
  | inr i =>
    exact (congrArg (fun b => run (rotate (p+w)) (ket b)) (source_right x i)).trans
      ((assembled x.2 i).trans (congrArg ket (get_right x i).symm))

theorem flip_inverse (x : Pair p w K) :
    run (dagger (flip K p w)) (ket (packed x)) = ket (words x) := by
  erw [← flip_run x,run_dagger,LinearIsometryEquiv.symm_apply_apply]
  rfl

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Original Alphabet Dynamic Start
section

/-! Exact start of the common-tape computation on all pure data states,
clock basis words and matrix samples, including the seed superposition. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.Dynamic
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open Polynomial (X eval_X eval_add eval_C)
open scoped Classical
variable {n m p w k r c j : ℕ}
variable {S W N P R M : ℕ → ℕ}

open Retained ClockLift
open Interlock (Computed passive passive_uniform fusedMap fused_fast room bank bank_fast)
open Fan.Request
open Rack (localBits groupBits command block)
open ClockLift.Request (population population_fast capacity capacity_fast)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open Device (gates)
open GridPrinter (fadd fmul)
open PulseRoutePlace (relabel run_relabel relabel_length)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual flip side : Bool} {z : ℕ} {Z : Request → ℤ}

open PulseGrid (extendCircuit extend_length extend_action)
open ClockLift.Request (labels alphabet)
variable {i t : ℕ}

open Interlock (Packet Same Located atWord order)
open Interlock.Packet (view Grid Matrices Two PointAt Last Distance normalized_result)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
variable {q : Packet A C a dual (Fan.Request.input z)}

open NandCompiler (ket zeros)
open Tape (attach)
open Interlock (joinMap joinMap_eq entered replaced raw beginAt raw_fast at_fast)
open PulseCompact (beside)
open PulseRoute (Source)
open Unpack (plain)
open HighestWeight (powerMatrix)
variable {s : ℕ}

open PulseCompact (gridCode)
open GridPrinter.Request (Input)
open SmallEraseTM (uniform_flat)
open Interlock (loader loaded_once)
open Interlock.Packet (attachAll attach_sum)
variable {V : ∀ x, Circuit (Port.size A C a dual x)}

open Interlock (joint)
open Interlock.Packet (Times ClockInput DataInput Sent source actual preparedState term)
variable {hL : 240 ≤ (Fan.Request.input z).2.2.1}
variable {hj : (Fan.Request.input z).2.2.2.2 ≤ (Fan.Request.input z).2.2.2.1}
variable {θ : Times A C a dual (Fan.Request.input z)}

def port (A C a : ℝ) (dual : Bool) (z : ℕ) (b : Matrices A a z)
    (w : Space (Port.size A C a dual (Fan.Request.input z))) :
    Space (tape A C a dual z) :=
  attachAll (prefixSize A C a dual z) (Fan.Request.count A C a dual z)
    (slots z) (rank z) (depth A a z) (scratch A a z) b w

theorem port_sum (A C a : ℝ) (dual : Bool) (z : ℕ) (b : Matrices A a z)
    {ι : Type} [Fintype ι] (α : ι → ℂ)
    (v : ι → Space (Port.size A C a dual (Fan.Request.input z))) :
    port A C a dual z b (∑ i, α i • v i) =
      ∑ i, α i • port A C a dual z b (v i) :=
  attach_sum (prefixSize A C a dual z) (Fan.Request.count A C a dual z)
    (slots z) (rank z) (depth A a z) (scratch A a z) b α v

theorem prepared (A C a : ℝ) (dual : Bool) (z : ℕ) (b : Matrices A a z)
    (V : ∀ x, Circuit (Port.size A C a dual x))
    (v : Space (Port.size A C a dual (Fan.Request.input z))) :
    Model.run (load A C a dual V z) (port A C a dual z b v) =
      port A C a dual z b (Model.run (V (Fan.Request.input z)) v) :=
  loaded_once (m:=prefixSize A C a dual z) (p:=Fan.Request.count A C a dual z)
    (scratch A a z) b (V (Fan.Request.input z)) v

def start (A C a : ℝ) (dual : Bool) (z : ℕ) (b : Matrices A a z)
    (hj : (Fan.Request.input z).2.2.2.2 ≤ (Fan.Request.input z).2.2.2.1)
    (t : ClockInput A C (Fan.Request.input z)) (v : DataInput (Fan.Request.input z)) :=
  port A C a dual z b (source A C a dual (Fan.Request.input z) hj t v)

def frame (A C a : ℝ) (dual : Bool) (z : ℕ) (b : Matrices A a z)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (u : Bits (Opening.width a (Fan.Request.input z))) :=
  state (term A C a dual z θ t u) b

theorem enters
    (h : Sent A C a dual flip (Fan.Request.input z) hL hj (V (Fan.Request.input z)) θ)
    (b : Matrices A a z) (t : ClockInput A C (Fan.Request.input z))
    (v : DataInput (Fan.Request.input z)) :
    let X := actual a dual flip (Fan.Request.input z) hL hj v
    Model.run (load A C a dual V z) (start A C a dual z b hj t v) =
      joint (fun i => X i) (frame A C a dual z b θ t) := by
  intro X
  unfold start
  rw [prepared,h.2.2]
  have he := Packet.dispatch (x:=Fan.Request.input z) (A:=A) (C:=C) (a:=a) (dual:=dual)
    (port A C a dual z b) (port_sum (ι:=Bits (Opening.width a (Fan.Request.input z))) A C a dual z b)
    θ t X
  exact he.trans (Packet.emit_joint (x:=Fan.Request.input z) (A:=A) (C:=C) (a:=a) (dual:=dual)
    (port A C a dual z b) θ t X)

end FourierSchur.OriginalAlphabet.Dynamic

end
end
