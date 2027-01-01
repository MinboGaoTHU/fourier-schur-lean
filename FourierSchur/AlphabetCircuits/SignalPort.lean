import FourierSchur.AlphabetCircuits.ScheduleTM
import FourierSchur.SparsePulses.SampleFull

-- Original Alphabet Signal Port
section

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
    (k x,m x,r x,b x,κ x,τ x,extra x) = (k₀,m₀,r₀,b₀,κ₀,τ₀,a) := by
  simp [pack,k,m,r,b,κ,τ,extra]

abbrev Payload (x : ℕ) :=
  PulseSlot.Port (2^widthN (k x+m x)) (2^(Nat.clog 2 (r x)+1)) (r x) (b x) (κ x) (τ x)

def signals (x : ℕ) := width (Signals (r x) (κ x) (τ x))
def total (x : ℕ) := width (Payload x) + extra x

theorem positive (x : ℕ) : 1 ≤ signals x := by
  rw [signals,PulseGrid.signal_width]
  omega

theorem fits (x : ℕ) : width (Payload x) ≤ total x := Nat.le_add_right _ _

theorem room (x : ℕ) : signals x ≤ total x :=
  (Nat.le_add_right (signals x)
    (width (Fin (2^widthN (k x+m x)) × Tableaux.Word ((b x)^2) (2^(Nat.clog 2 (r x)+1))))).trans
      (fits x)

theorem signal_fast : Fast signals := by
  have hr : Fast r := (TMPair.unpair.comp (TMPair.unpair.comp TMPair.unpair.fst).snd).fst
  have ha := TMPair.unpair.comp (TMPair.unpair.comp TMPair.unpair.snd).fst
  have hs : Fast (fun x => τ x+6+4*((r x*r x)*κ x)) :=
    fadd (fadd ha.snd (fast_const 6)) (fmul (fast_const 4) (fmul (fmul hr hr) ha.fst))
  have he : signals = fun x => τ x+6+4*((r x*r x)*κ x) := by
    funext x
    rw [signals,PulseGrid.signal_width,sq]
  rw [he]
  exact hs

theorem total_fast : Fast total := by
  have h₁ := TMPair.unpair.comp (TMPair.unpair.comp TMPair.unpair.fst).fst
  have h₂ := TMPair.unpair.comp (TMPair.unpair.comp TMPair.unpair.fst).snd
  have h₃ := (TMPair.unpair.comp TMPair.unpair.snd).snd
  have hc : Fast (fun x => widthN (k x+m x)) :=
    fast_clog.comp (fadd (fadd h₁.fst h₁.snd) (fast_const 1))
  have hb : Fast (fun x => b x*b x*(Nat.clog 2 (r x)+1)) :=
    fmul (fmul h₂.snd h₂.snd) (fadd (fast_clog.comp h₂.fst) (fast_const 1))
  have he : total = fun x =>
      signals x + (widthN (k x+m x) + b x*b x*(Nat.clog 2 (r x)+1)) + extra x := by
    funext x
    unfold total Payload
    rw [PulseGrid.port_width,signals,PulseGrid.signal_width,
      Nat.clog_pow _ _ (by decide),Nat.clog_pow _ _ (by decide),sq (b x)]
  rw [he]
  exact fadd (fadd signal_fast (fadd hc hb)) h₃

def gates (x : ℕ) := program (positive x) (room x)

theorem uniform : Generation.Uniform parameters (fun x => total x+signals x) gates :=
  SignalCopy.uniform positive room signal_fast total_fast

theorem inverse_uniform :
    Generation.Uniform parameters (fun x => total x+signals x) (fun x => dagger (gates x)) :=
  TMAdjoint.uniform_dagger uniform

def wrap (V : ∀ x, Circuit (total x)) (x : ℕ) := protect (positive x) (room x) (V x)

theorem wrap_uniform {V : ∀ x, Circuit (total x)} (h : Generation.Uniform parameters total V) :
    Generation.Uniform parameters (fun x => total x+signals x) (wrap V) :=
  protect_uniform positive room signal_fast total_fast h

theorem physical (x : ℕ) (V : Circuit (total x)) :
    (protect (positive x) (room x) V).length = V.length+2*signals x ∧
      protectedRow (signalWire (fits x)) V (protect (positive x) (room x) V) :=
  ⟨protect_length _ _ _,exact_protection _ _ _⟩

end FourierSchur.OriginalAlphabet.SignalCopy.Port

end
end
