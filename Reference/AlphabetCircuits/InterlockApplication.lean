import Reference.AlphabetCircuits.RestoreDense
import Reference.PulseGeneration.RouteStandalone
import Reference.PulseGeneration.RouteSwitchUniform
import Reference.AlphabetCircuits.SourceMachine
import Reference.PulseCircuits.MaskedLinkLetter
import Reference.PulseCircuits.MaskedLinkCode

-- Original Alphabet Interlock Application
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Verified V U i α x y ok d := by sorry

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
      (image A C a dual side z h θ' t hk he b v i) (amount A C a dual z) := by sorry

theorem responds
    (hs : Sent A C a dual flip (Fan.Request.input z) hL hj (W (Fan.Request.input z)) θ')
    (hk : population side z ≤ limit z) (he : slots z = 2^groupBits z)
    (hZ : Request.valid Z) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z)) :
    Responds Z A C a dual flip side W z hL hj θ' hk he H := by sorry

end Packet
end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Interlock Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        ∀ x : Input, certified Z A C a dual flip side W P (Series.issue x) := by sorry

end FourierSchur.OriginalAlphabet.Interlock

end
end

-- Original Alphabet Dynamic Branch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Uniform parameters W (fun i => if f i then C i else D i) := by sorry

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (address A C a dual) := by sorry

theorem instruction_fast (A C a : ℝ) (dual : Bool) : Fast (instruction A C a dual) := by sorry

theorem switch_fast (A C a : ℝ) (dual : Bool) :
    Fast (fun q => Commands.switch (Tape.outer A a) a dual
      (Tape.request (Fan.Request.input q.unpair.1)) (Series.readAt A C a dual q).val) := by sorry

theorem through {E : ∀ i, Equiv.Perm (Fin (S i))} {f : ℕ → ℕ}
    (h : Computed S E) (hf : Fast f) :
    Computed (fun z => S (f z)) (fun z => E (f z)) := by sorry

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Item
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Uniform parameters _ (indexed (sorted Z A C a dual side)) := by sorry

theorem item_uniform (A C a : ℝ) (dual side : Bool) (hZ : Fast Z) :
    Uniform parameters _ (indexed (item Z A C a dual side)) := by sorry

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Select
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem scratch_fast (hZ : Fast Z) (A a : ℝ) : Fast (scratch A a) := by sorry

theorem tape_fast (hZ : Fast Z) (A C a : ℝ) (dual : Bool) : Fast (tape A C a dual) := by sorry

theorem fits (A C a : ℝ) (dual side : Bool) (z : ℕ) :
    Rack.rawSize A C a dual side z ≤ tape A C a dual z := by sorry

theorem widen {F : ∀ i, Circuit (N i)} (hm : Fast M)
    (he : ∀ i, N i ≤ M i) (hF : Uniform parameters N F) :
    Uniform parameters M (fun i => extendCircuit (he i) (F i)) := by sorry

def target (A C a : ℝ) (dual : Bool) (z i : ℕ) :=
  (Series.label A C a dual (Fan.Request.input z) i).1

def onSide (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool) (z i : ℕ) :
    Circuit (tape A C a dual z) :=
  extendCircuit (fits A C a dual side z) (item Z A C a dual side z i)

def pick (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z i : ℕ) :
    Circuit (tape A C a dual z) :=
  onSide Z A C a dual (target A C a dual z i) z i

theorem onSide_uniform (hZ : Fast Z) (A C a : ℝ) (dual side : Bool) :
    Uniform parameters _ (indexed (onSide Z A C a dual side)) := by sorry

theorem pick_uniform (hZ : Fast Z) (A C a : ℝ) (dual : Bool) :
    Uniform parameters _ (indexed (pick Z A C a dual)) := by sorry

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Single
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem one_range (U : Circuit n) : ((List.range 1).flatMap (fun _ => U)) = U := by sorry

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
      (Request.error A a z) := by sorry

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
      1 (Request.error A a z) := by sorry

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Trace (trigger (gates A a z)) (body Z A C a dual side z i) (slots z * Request.rounds z) := by sorry

theorem item_calls (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool) (z i : ℕ) :
    Trace (trigger (gates A a z)) (item Z A C a dual side z i) (slots z * Request.rounds z) := by sorry

theorem pick_calls (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z i : ℕ) :
    Trace (trigger (gates A a z)) (pick Z A C a dual z i) (slots z * Request.rounds z) := by sorry

theorem shell_length {s B : ℕ} (U : Circuit (s+Unpack.bank k m p w B n)) :
    U.length ≤ (Unpack.shell s k m p w B n U).length := by sorry

theorem minimum (Z : Request → ℤ) (A C a : ℝ) (dual side : Bool) (z i : ℕ) :
    1 ≤ (onSide Z A C a dual side z i).length := by sorry

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Slice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ((1:ℕ):ℝ)*(slots z * Request.error A a z) := by sorry

theorem identity (i : ℕ) (Z : Request → ℤ) (q : Packet A C a dual (Fan.Request.input z))
    (side : Bool) (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (b : Matrices A a z) (he : slots z = 2^groupBits z) (y : Last A a side z) :
    Same (collected Z A C a dual side z i)
      (item Z A C a dual side z i) (q.initial side b) (q.output side b hL he y)
      (q.into side hL b) (q.fromRows side hL b he y) := by sorry

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Shared
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    attach x (ket (zeros k)) = ReachPad (Nat.le_add_right n k) x := by sorry

theorem grow (x : Space n) (h : n+k ≤ n+m) :
    ReachPad h (attach x (ket (zeros k))) = attach x (ket (zeros m)) := by sorry

theorem longer (h : k ≤ n) {U : Circuit k} {x y : Space k} {ε : ℝ} (hu : Two U x y ε) :
    Two (extendCircuit h U) (ReachPad h x) (ReachPad h y) ε := by sorry

def state (q : Packet A C a dual (Fan.Request.input z)) (b : Matrices A a z) :
    Space (tape A C a dual z) :=
  attach (q.shown b q.data) (ket (zeros (scratch A a z)))

def Extends (h : k ≤ n) (x : Space k) (y : Space n) : Prop := ReachPad h x = y

theorem longer_at (h : k ≤ n) {U : Circuit k} {x y : Space k} {ε : ℝ} (hu : Two U x y ε)
    (i : Space n) (hi : Extends h x i) : Two (extendCircuit h U) i (ReachPad h y) ε := by sorry

theorem grows (x : Space n) (h : n+k ≤ n+m) :
    Extends h (attach x (ket (zeros k))) (attach x (ket (zeros m))) := by sorry

theorem same (q : Packet A C a dual (Fan.Request.input z)) (side : Bool) (b : Matrices A a z) :
    Extends (fits A C a dual side z) (q.initial side b) (state q b) := by sorry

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
      (finalState i q side hL he hk b v) (((1:ℕ):ℝ)*(slots z*Request.error A a z)) := by sorry

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Walsh
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (walshTurn e t h a).length = k*(if a then p else 1) := by sorry

theorem action (e : Equiv.Perm (Fin s)) (t : ℕ) (h : Unpack.raw k p w ≤ n)
    {P Q : Bits (Unpack.raw k p w) → Space s} (hf : Located t e P Q)
    (dual : Bool) (y : PulseChoice) (x : Source p w k) :
    Model.run (walshTurn e t h y.2.1) (entered n P (plain x)) =
      replaced n P (fun u => powerMatrix k (chosen (2^w) ⟨p,rfl⟩ dual y).change.val u x) plain := by sorry

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Walsh TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Unpack.raw (population side z) (groupBits z) (localBits z) ≤ scratch A a z := by sorry

def rotate (A C a : ℝ) (dual side : Bool) (z i : ℕ) : Circuit (tape A C a dual z) :=
  walshTurn (Interlock.order A C a dual z) (atWord A C side z) (space A a side z)
    (Series.label A C a dual (Fan.Request.input z) i).2.1

def orient (A C a : ℝ) (dual : Bool) (z i : ℕ) : Circuit (tape A C a dual z) :=
  rotate A C a dual (target A C a dual z i) z i

theorem generated {B T : ℕ → ℕ} {E : ∀ i, Equiv.Perm (Fin (S i))} {F : ℕ → Bool}
    (he : Computed S E) (ht : Fast T) (hk : Fast B) (hp : Fast P) (hw : Fast W)
    (hn : Fast N) (hf : Fast F) (h : ∀ i, Unpack.raw (B i) (P i) (W i) ≤ N i) :
    Uniform parameters _ (fun z => walshTurn (E z) (T z) (h z) (F z)) := by sorry

theorem rotate_uniform (hZ : Fast Z) (A C a : ℝ) (dual side : Bool) :
    Uniform parameters _ (indexed (rotate A C a dual side)) := by sorry

theorem orient_uniform (hZ : Fast Z) (A C a : ℝ) (dual : Bool) :
    Uniform parameters _ (indexed (orient A C a dual)) := by sorry

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Chain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Uniform parameters _ (indexed (pulse Z A C a dual)) := by sorry

theorem pulse_calls (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z i : ℕ) :
    Trace (trigger (gates A a z)) (pulse Z A C a dual z i) (slots z * Request.rounds z) := by sorry

theorem pulse_length (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z i : ℕ) :
    1 ≤ (pulse Z A C a dual z i).length := by sorry

def sequence (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  (List.range (Series.steps A C a dual z)).flatMap (pulse Z A C a dual z)

theorem sequence_uniform (hZ : Fast Z) (A C a : ℝ) (dual : Bool) :
    Uniform parameters _ (sequence Z A C a dual) := by sorry

theorem sequence_calls (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z : ℕ) :
    Trace (trigger (gates A a z)) (sequence Z A C a dual z) (Series.uses A C a dual z) := by sorry

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Rotate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (changeWord q side u).legal := by sorry

def coefficient (q : Packet A C a dual (Fan.Request.input z)) (side : Bool)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (i : ℕ) (u : Letters side z) :=
  powerMatrix (population side z)
    (chosen (g:=2^groupBits z) (2^localBits z) ⟨groupBits z,rfl⟩ dual
      (Series.label A C a dual (Fan.Request.input z) i)).change.val
    u (Interlock.payload side z hL q.data)

theorem packed (q : Packet A C a dual (Fan.Request.input z)) (side : Bool)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (b : Matrices A a z) :
    entered (scratch A a z) (q.write side b) (plain (Interlock.payload side z hL q.data)) =
      state q b := by sorry

theorem action_at (e : Equiv.Perm (Fin s)) (t : ℕ) (h : Unpack.raw k p w ≤ n)
    {P Q : Bits (Unpack.raw k p w) → Space s} (hf : Located t e P Q)
    (dual : Bool) (y : PulseChoice) (x : Source p w k)
    (v : Space (s+n)) (hv : entered n P (plain x) = v) :
    Model.run (walshTurn e t h y.2.1) v =
      Interlock.joint (fun u => powerMatrix k (chosen (2^w) ⟨p,rfl⟩ dual y).change.val u x)
        (fun u => entered n P (plain u)) := by sorry

theorem rotate_run (q : Packet A C a dual (Fan.Request.input z)) (side : Bool)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (b : Matrices A a z) (i : ℕ) :
    Model.run (rotate A C a dual side z i) (state q b) =
      Interlock.joint (coefficient q side hL i) (fun u => state (changeWord q side u) b) := by sorry

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    works Z i q side hL he hk H b v := by sorry

theorem picks (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z i : ℕ) :
    let s := target A C a dual z i
    pulse Z A C a dual z i =
      Interlock.close (rotate A C a dual s z i) (onSide Z A C a dual s z i) := by sorry

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Digital Pulse Edge TM Route Switch Lift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    run (lift n C) (Model.clean m n x) = Model.clean m n (run C x) := by sorry

theorem lift_width {M N : ℕ → ℕ} {C : ∀ z, Circuit (M z)}
    (hm : Fast M) (hn : Fast N) (h : Uniform parameters M C) :
    Uniform parameters (fun z => M z+N z) (fun z => lift (N z) (C z)) := by sorry

def point (z : Points g r (2*c)) (x : Space m) := slot (flat m (g*bytes r (2*c))) (field z) x

theorem carried (u v : Bool) (z : Points g r (2*c)) (x : Space m) :
    run (owned m g r c u v) (point z x) =
      ∑ t : Points g r (2*c), run (standard g r (2*c) u v) (ket (gridCode z)) (gridCode t)
        • point t x := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Switch Active
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        • Active.input m n g r c (samples t) x := by sorry

theorem installed_cost (m n g r c : ℕ) (u v : Bool) :
    (installed m n g r c u v).length ≤ dim g r * ((2*c)^2+3*(2*c)+2) := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Switch Active TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast w ∧ Uniform parameters w F ∧ Uniform parameters w (fun z => dagger (F z)) := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem unique {q : Requests p m} (h : PulseRoute.Unique q) : PulseRoute.Unique (list q) := by sorry

def table (p m : ℕ) (h : m = 2^p) := list (Unpack.table p m h)

theorem all_unique (h : m = 2^p) : PulseRoute.Unique (table p m h) := by sorry

def bit (k m p w i : ℕ) :=
  let u := raw k (p+1) w + k
  let j := i-u
  if i < u then false else (j/(p+2)+m).testBit (j%(p+2))

def labels (k m p w : ℕ) : Bits (used k m (p+1) w) := fun i => bit k m p w i.val

theorem code_val (h : m = 2^p) (i : Fin m) :
    (codeQ (table p m h) i).val = i.val + m := by sorry

theorem literal (k m p w : ℕ) (h : m = 2^p) (i : Fin (used k m (p+1) w)) :
    labels k m p w i =
      if i.val < raw k (p+1) w+k then false
      else words (codeQ (table p m h)) (i.val-(raw k (p+1) w+k)) := by sorry

theorem bits_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (hn : Fast N) :
    Fast (fun z => bit (K z) (M z) (P z) (W z) (N z)) := by sorry

theorem known (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W) (h : ∀ z, 1 ≤ M z) :
    Generation.Uniform parameters _
      (fun z => circuit (labels (K z) (M z) (P z) (W z))) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Dynamic Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem depth_positive (A a : ℝ) (z : ℕ) : 0 < depth A a z := by sorry

def quadrature (A C a : ℝ) (dual : Bool) (z i : ℕ) :=
  (Series.label A C a dual (Fan.Request.input z) i).2.2.1

def change (A C a : ℝ) (dual : Bool) (z i : ℕ) : Circuit (tape A C a dual z) :=
  Dispatch.Coordinate.lift (scratch A a z)
    (Dispatch.Coordinate.installed (prefixSize A C a dual z) (count A C a dual z) (slots z)
      (rank z) (depth A a z) false (quadrature A C a dual z i))

theorem change_uniform (hZ : Fast Z) (A C a : ℝ) (dual : Bool) :
    Uniform parameters _ (indexed (change A C a dual)) := by sorry

def priceGrid (A a : ℝ) (z : ℕ) :=
  let c := depth A a z
  Dispatch.Coordinate.dim (slots z) (rank z) * ((2*c)^2+3*(2*c)+2)

theorem raised (n : ℕ) (U : Circuit m) : (Dispatch.Coordinate.lift n U).length = U.length := by sorry

theorem change_cost (A C a : ℝ) (dual : Bool) (z i : ℕ) :
    (change A C a dual z i).length ≤ priceGrid A a z := by sorry

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Digital Pulse Edge TM Route Switch Fiber
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    fiber J x i (gridCode z) = J (x z) i := by sorry

theorem forward_fiber (hκ : 0 < κ) (J : E →ₗᵢ[ℂ] Space n)
    (x : SamplesOn (Axis g r) (2^κ) E) (i : Bits n) :
    run (gridSequence κ (axesOrder g r)) (fiber J x i) =
      fiber J (gridDFTList (2^κ) E (axesOrder g r) x) i := by sorry

theorem switch_fiber (hκ : 0 < κ) (J : E →ₗᵢ[ℂ] Space n)
    (u v : Bool) (x : SamplesOn (Axis g r) (2^κ) E) (i : Bits n) :
    run (standard g r κ u v) (fiber J x i) =
      fiber J (PulseGrid.switch (gridDFTList (2^κ) E (axesOrder g r)) u v x) i := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Setup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ket (fun i : Fin (used k m (p+1) w) => tape (table p m h) x i.val) := by sorry

theorem setup_run (B n : ℕ) (h : m = 2^p) (x : Source (p+1) w k) :
    run (setup k m p w B n) (ReachPad (lower_bound k m (p+1) w B n) (ket (plain x))) =
      ket (state B n (table p m h) x) := by sorry

theorem setup_cost (k m p w B n : ℕ) :
    (setup k m p w B n).length ≤ 2*used k m (p+1) w := by sorry

theorem setup_uniform (hk : Fast K) (hm : Fast M) (hp : Fast P) (hw : Fast W)
    (hb : Fast S) (hn : Fast N) (h : ∀ z, 1 ≤ M z) :
    Generation.Uniform parameters _
      (fun z => setup (K z) (M z) (P z) (W z) (S z) (N z)) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Dynamic Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Uniform parameters _ (indexed (unit Z A C a dual)) := by sorry

theorem unit_calls (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z i : ℕ) :
    Trace (trigger (gates A a z)) (unit Z A C a dual z i) (slots z * Request.rounds z) := by sorry

theorem unit_length (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z i : ℕ) :
    1 ≤ (unit Z A C a dual z i).length := by sorry

def program (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z : ℕ) :=
  (List.range (Series.steps A C a dual z)).flatMap (unit Z A C a dual z)

theorem program_uniform (hZ : Fast Z) (A C a : ℝ) (dual : Bool) :
    Uniform parameters _ (program Z A C a dual) := by sorry

theorem program_calls (Z : Request → ℤ) (A C a : ℝ) (dual : Bool) (z : ℕ) :
    Trace (trigger (gates A a z)) (program Z A C a dual z) (Series.uses A C a dual z) := by sorry

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Original Alphabet Dynamic Motion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        • attachAll m p g r c n (samples d) x := by sorry

abbrev Positions (A a : ℝ) (z : ℕ) := Points (slots z) (rank z) (2*depth A a z)

def matrixEntry (A C a : ℝ) (dual : Bool) (z i : ℕ) (b d : Positions A a z) :=
  Model.run (standard (slots z) (rank z) (2*depth A a z) false (quadrature A C a dual z i))
    (ket (gridCode b)) (gridCode d)

theorem moved (q : Packet A C a dual (Fan.Request.input z)) (i : ℕ) (b : Positions A a z) :
    Model.run (change A C a dual z i) (state q (samples b)) =
      ∑ d, matrixEntry A C a dual z i b d • state q (samples d) := by sorry

theorem superposition {ι : Type} [Fintype ι]
    (U : Circuit n) (x : ι → Space n) (f : ι → ι → ℂ)
    (hu : ∀ b, Model.run U (x b) = ∑ d, f b d • x d) (β : ι → ℂ) :
    Model.run U (∑ b, β b • x b) = ∑ d, (∑ b, β b * f b d) • x d := by sorry

theorem superposed (q : Packet A C a dual (Fan.Request.input z))
    (i : ℕ) (β : Positions A a z → ℂ) :
    Model.run (change A C a dual z i) (∑ b, β b • state q (samples b)) =
      ∑ d, (∑ b, β b * matrixEntry A C a dual z i b d) • state q (samples d) := by sorry

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Digital Pulse Edge TM Route Switch Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      J (result g r κ E u v x t) i := by sorry

def Maps (F : Points g r κ → Space m) (u v : Bool) (C : Circuit m) : Prop :=
  ∀ z, run C (F z) =
    ∑ t : Points g r κ, run (standard g r κ u v) (ket (gridCode z)) (gridCode t) • F t

theorem action (hκ : 0 < κ) (J : E →ₗᵢ[ℂ] Space n)
    (u v : Bool) (x : SamplesOn (Axis g r) (2^κ) E) (i : Bits n)
    (F : Points g r κ → Space m) (C : Circuit m) (h : Maps F u v C) :
    run C (∑ z : Points g r κ, J (x z) i • F z) =
      ∑ t : Points g r κ, J (result g r κ E u v x t) i • F t := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Shell
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      attach z (ReachPad (lower_bound k m (p+1) w B n) (ket (plain x))) := by sorry

theorem same_run (U : Circuit (s+bank k m (p+1) w B n)) (y : Space (s+bank k m (p+1) w B n)) :
    run (shell s k m p w B n U) (change s k m p w B n y) =
      change s k m p w B n (run U y) := by sorry

theorem same_error (U : Circuit (s+bank k m (p+1) w B n)) (x y : Space (s+bank k m (p+1) w B n)) :
    let C := shell s k m p w B n U
    let f := change s k m p w B n
    ‖run C (f x)-f y‖ = ‖run U x-y‖ ∧ ‖run (dagger C) (f y)-f x‖ = ‖run U x-y‖ := by sorry

theorem shell_price (U : Circuit (s+bank k m (p+1) w B n)) :
    (shell s k m p w B n U).length ≤ 4*used k m (p+1) w+U.length := by sorry

theorem shell_trace {d l : ℕ} {F : Circuit d} {U : Circuit (s+bank k m (p+1) w B n)}
    (ht : Trace F U l) : Trace F (shell s k m p w B n U) l := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Dynamic Loader
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Generation.Uniform parameters _ (load A C a dual V) := by sorry

def session (Z : Request → ℤ) (A C a : ℝ) (dual : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) :=
  Interlock.close (load A C a dual V z) (program Z A C a dual z)

theorem session_uniform (hZ : Fast Z)
    (hV : Generation.Uniform GridPrinter.Request.parameters _ V) :
    let U := session Z A C a dual V
    Uniform parameters _ U ∧ Uniform parameters _ (fun z => dagger (U z)) := by sorry

theorem session_calls (Z : Request → ℤ) (A C a : ℝ) (dual : Bool)
    (V : ∀ x, Circuit (Port.size A C a dual x)) (z : ℕ) :
    Trace (trigger (gates A a z)) (session Z A C a dual V z) (Series.uses A C a dual z) := by sorry

end FourierSchur.OriginalAlphabet.Dynamic

end
end

-- Digital Pulse Edge TM Route Switch Words
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    run C (wordState F x) = wordState F (result g r κ (States k l g r) u v x) := by sorry

theorem active_words (m n : ℕ) (hc : 0 < c) (u v : Bool)
    (x : Digital (2^(2*c)) k l g r)
    (f : PairWords k l g r → Space (m+n*span c)) :
    let F := fun (i : PairWords k l g r) (z : Points g r (2*c)) =>
      Active.input m n g r c (samples z) (f i)
    run (installed m n g r c u v) (wordState F x) =
      wordState F (result g r (2*c) (States k l g r) u v x) := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Printer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      Generation.Uniform parameters width (fun z => dagger (D z)) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Pulse Slot Masked Link Flip
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem flip_price (K p w : ℕ) : (flip K p w).length = (K+K)*3 := by sorry

theorem flip_run (x : Pair p w K) :
    run (flip K p w) (ket (words x)) = ket (packed x) := by sorry

theorem flip_inverse (x : Pair p w K) :
    run (dagger (flip K p w)) (ket (packed x)) = ket (words x) := by sorry

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Original Alphabet Dynamic Start
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ∑ i, α i • port A C a dual z b (v i) := by sorry

theorem prepared (A C a : ℝ) (dual : Bool) (z : ℕ) (b : Matrices A a z)
    (V : ∀ x, Circuit (Port.size A C a dual x))
    (v : Space (Port.size A C a dual (Fan.Request.input z))) :
    Model.run (load A C a dual V z) (port A C a dual z b v) =
      port A C a dual z b (Model.run (V (Fan.Request.input z)) v) := by sorry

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
      joint (fun i => X i) (frame A C a dual z b θ t) := by sorry

end FourierSchur.OriginalAlphabet.Dynamic

end
end
