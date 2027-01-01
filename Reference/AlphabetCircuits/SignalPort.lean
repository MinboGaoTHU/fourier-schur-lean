import Reference.AlphabetCircuits.ScheduleTM
import Reference.SparsePulses.SampleFull

-- Original Alphabet Signal Port
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Computing the signal and row widths directly from binary sizes

The input is a binary tuple (k,m,r,b,κ,τ,extra). The complete port
contains the time register, both sample blocks, the group length and
the word positions. The extra field only counts available idle wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.OriginalAlphabet.SignalCopy.Port
open Model Computability EffectiveLibraryBits EffectiveLibraryTime
open BitCircuit (width)
open PulseRoute (widthN)
open PulseSlot (Signals signalWire protectedRow)
open SmallEraseTM (parameters)
open GridPrinter (fadd fmul)
open Hot.Actual (fast_clog)

def pack (k m r b κ τ extra : ℕ) :=
  Nat.pair (Nat.pair (Nat.pair k m) (Nat.pair r b)) (Nat.pair (Nat.pair κ τ) extra)

def k (x : ℕ) := x.unpair.1.unpair.1.unpair.1
def m (x : ℕ) := x.unpair.1.unpair.1.unpair.2
def r (x : ℕ) := x.unpair.1.unpair.2.unpair.1
def b (x : ℕ) := x.unpair.1.unpair.2.unpair.2
def κ (x : ℕ) := x.unpair.2.unpair.1.unpair.1
def τ (x : ℕ) := x.unpair.2.unpair.1.unpair.2
def extra (x : ℕ) := x.unpair.2.unpair.2

theorem fields (k₀ m₀ r₀ b₀ κ₀ τ₀ a : ℕ) :
    let x := pack k₀ m₀ r₀ b₀ κ₀ τ₀ a
    (k x,m x,r x,b x,κ x,τ x,extra x) = (k₀,m₀,r₀,b₀,κ₀,τ₀,a) := by sorry

abbrev Payload (x : ℕ) :=
  PulseSlot.Port (2^widthN (k x+m x)) (2^(Nat.clog 2 (r x)+1)) (r x) (b x) (κ x) (τ x)

def signals (x : ℕ) := width (Signals (r x) (κ x) (τ x))
def total (x : ℕ) := width (Payload x) + extra x

theorem positive (x : ℕ) : 1 ≤ signals x := by sorry

theorem fits (x : ℕ) : width (Payload x) ≤ total x := by sorry

theorem room (x : ℕ) : signals x ≤ total x := by sorry

theorem signal_fast : Fast signals := by sorry

theorem total_fast : Fast total := by sorry

def gates (x : ℕ) := program (positive x) (room x)

theorem uniform : Generation.Uniform parameters (fun x => total x+signals x) gates := by sorry

theorem inverse_uniform :
    Generation.Uniform parameters (fun x => total x+signals x) (fun x => dagger (gates x)) := by sorry

def wrap (V : ∀ x, Circuit (total x)) (x : ℕ) := protect (positive x) (room x) (V x)

theorem wrap_uniform {V : ∀ x, Circuit (total x)} (h : Generation.Uniform parameters total V) :
    Generation.Uniform parameters (fun x => total x+signals x) (wrap V) := by sorry

theorem physical (x : ℕ) (V : Circuit (total x)) :
    (protect (positive x) (room x) V).length = V.length+2*signals x ∧
      protectedRow (signalWire (fits x)) V (protect (positive x) (room x) V) := by sorry

end FourierSchur.OriginalAlphabet.SignalCopy.Port

end
end
